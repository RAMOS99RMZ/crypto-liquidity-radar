#!/usr/bin/env python3
"""
رادار شلال السيولة — Crypto Liquidity Radar  (ملف واحد)

    python radar.py run --dry-run     # تشغيلة تجريبية بدون تيليجرام
    python radar.py run               # تشغيلة حقيقية (GitHub Actions كل 10 دقائق)
    python radar.py selftest          # التحقق الذاتي من الكود + فحص المزوّدين
    python radar.py check             # فحص الاتصال وحساب ميزانية CoinGecko
    python radar.py backtest          # اختبار رجعي وحفظ knowledge.json (ارتباط العملات وانتقال السيولة)
    python radar.py test-telegram     # رسائل اختبار بشكل التنبيهات
    python radar.py stats             # إحصائيات التعلّم الذاتي
كل الإعدادات في config.yaml
"""
from __future__ import annotations

import argparse
import copy
import html
import json
import logging
import math
import os
import re
import sqlite3
import sys
import tempfile
import time
import traceback
import zlib
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Optional
from urllib.parse import urlparse

import numpy as np
import requests
import yaml

log = logging.getLogger("radar")


# ======================================================================
# models.py
# ======================================================================
FEATURES = ["sector", "breadth", "gap", "corr", "vol", "attention", "stable", "whale", "dex", "momo", "context", "rotation", "chain", "rs", "accum"]


def to_float(x) -> Optional[float]:
    """تحويل آمن إلى float (يعيد None لأي قيمة غير صالحة)."""
    try:
        if x is None:
            return None
        v = float(x)
        if v != v or v in (float("inf"), float("-inf")):
            return None
        return v
    except (TypeError, ValueError):
        return None


@dataclass
class Coin:
    id: str
    symbol: str
    name: str
    price: float
    mcap: float
    volume: float
    ch1h: Optional[float] = None
    ch24h: Optional[float] = None
    ch7d: Optional[float] = None
    spark: list = field(default_factory=list)
    live: bool = False      # تم تحديث السعر لحظياً من بورصة عامة
    xvol: float = 0.0       # حجم 24س في البورصة (USDT)
    age_h: float = 0.0      # عمر بيانات الكاش بالساعات

    @classmethod
    def from_api(cls, d) -> Optional["Coin"]:
        if not isinstance(d, dict):
            return None
        cid = d.get("id")
        price = to_float(d.get("current_price"))
        if not cid or not price or price <= 0:
            return None
        raw = (d.get("sparkline_in_7d") or {}).get("price") or []
        spark = [v for v in (to_float(x) for x in raw) if v is not None]
        ch24 = to_float(d.get("price_change_percentage_24h_in_currency"))
        if ch24 is None:
            ch24 = to_float(d.get("price_change_percentage_24h"))
        return cls(
            id=str(cid),
            symbol=str(d.get("symbol") or "").upper(),
            name=str(d.get("name") or cid),
            price=price,
            mcap=to_float(d.get("market_cap")) or 0.0,
            volume=to_float(d.get("total_volume")) or 0.0,
            ch1h=to_float(d.get("price_change_percentage_1h_in_currency")),
            ch24h=ch24,
            ch7d=to_float(d.get("price_change_percentage_7d_in_currency")),
            spark=spark,
        )


@dataclass
class Candidate:
    coin: Coin
    kinds: set = field(default_factory=set)
    sectors: list = field(default_factory=list)
    reasons: list = field(default_factory=list)  # [(priority, text)]
    features: dict = field(default_factory=dict)  # feature -> 0..1 or None (source unavailable)
    meta: dict = field(default_factory=dict)
    src: dict = field(default_factory=dict)  # price source for outcome tracking

    def merge(self, other: "Candidate") -> None:
        self.kinds |= other.kinds
        for s in other.sectors:
            if s not in self.sectors:
                self.sectors.append(s)
        seen = {t for _, t in self.reasons}
        for r in other.reasons:
            if r[1] not in seen:
                self.reasons.append(r)
        for k, v in other.features.items():
            a = self.features.get(k)
            if a is None:
                self.features[k] = v
            elif v is not None:
                self.features[k] = max(a, v)
        for k, v in other.meta.items():
            self.meta.setdefault(k, v)


# ======================================================================
# config.py
# ======================================================================
ENV_KEYS = [
    "TELEGRAM_BOT_TOKEN", "TELEGRAM_CHAT_ID", "COINGECKO_API_KEY", "COINGECKO_PLAN",
    "ETHERSCAN_API_KEY", "SOLANA_RPC_URL", "ANTHROPIC_API_KEY", "GH_TOKEN", "HELIUS_API_KEY", "UNLOCKS_URL",
]
ROOT = Path(__file__).resolve().parent
_MISSING = object()


def _clean_secret(v) -> str:
    """ينظف السر: مسافات وأسطر جديدة وعلامات اقتباس زائدة (خطأ شائع عند اللصق)."""
    return str(v or "").strip().strip("\"'").strip()


class Config:
    def __init__(self, settings: dict, env: dict | None = None):
        self.settings = settings
        self.sectors: dict = settings.get("sectors") or {}
        self.ecosystems: dict = settings.get("ecosystems") or {}
        self.whales: dict = settings.get("whales") or {}
        # أسرار GitHub غير المعرّفة تصل كنص فارغ -> نعتبرها None
        self.env = env if env is not None else {k: (_clean_secret(os.environ.get(k)) or None) for k in ENV_KEYS}
        sol, hk = self.env.get("SOLANA_RPC_URL"), self.env.get("HELIUS_API_KEY")
        if sol and not sol.lower().startswith("http"):  # وُضع المفتاح وحده بدل الرابط
            sol = "https://mainnet.helius-rpc.com/?api-key=" + sol
        if not sol and hk:
            sol = "https://mainnet.helius-rpc.com/?api-key=" + hk
        self.env["SOLANA_RPC_URL"] = sol

    def get(self, path: str, default=_MISSING):
        node = self.settings
        for part in path.split("."):
            if isinstance(node, dict) and part in node:
                node = node[part]
            elif default is _MISSING:
                raise KeyError(f"إعداد مفقود في config.yaml: {path}")
            else:
                return default
        return node


def load_config() -> Config:
    with open(ROOT / "config.yaml", encoding="utf-8") as f:
        return Config(yaml.safe_load(f) or {})


# ======================================================================
# http.py
# ======================================================================
log = logging.getLogger("radar.http")


def redact(path: str) -> str:
    """يخفي الأسرار من المسارات قبل تسجيلها (توكن تيليجرام داخل المسار)."""
    return re.sub(r"/bot[^/]+", "/bot***", path or "")


class Http:
    """عميل HTTP آمن: تحديد سرعة لكل مضيف + إعادة محاولة + لا يرمي استثناءات أبداً."""

    def __init__(self, timeout: float = 25.0, intervals: Optional[dict] = None):
        self.s = requests.Session()
        self.s.headers.update({"User-Agent": "crypto-liquidity-radar/1.0", "Accept": "application/json"})
        self.timeout = timeout
        self.intervals = intervals or {}
        self._last: dict = {}
        self._fails: dict = {}  # قاطع دائرة: إخفاقات متتالية لكل مضيف
        self._opened: set = set()

    MAX_HOST_FAILS = 3

    def _throttle(self, host: str) -> None:
        gap = self.intervals.get(host, 0.0)
        if gap:
            wait = self._last.get(host, 0.0) + gap - time.monotonic()
            if wait > 0:
                time.sleep(wait)
        self._last[host] = time.monotonic()

    @staticmethod
    def _retry_after(resp, default: float) -> float:
        try:
            return min(float(resp.headers.get("Retry-After", default)), 45.0)
        except (TypeError, ValueError):
            return min(default, 45.0)

    def request(self, method, url, params=None, headers=None, json_body=None, retries: int = 3, text: bool = False,
                quiet: bool = False):
        parsed = urlparse(url)
        host = parsed.netloc
        if self._fails.get(host, 0) >= self.MAX_HOST_FAILS:
            if host not in self._opened:
                self._opened.add(host)
                log.warning("تعطيل %s لبقية التشغيلة بعد إخفاقات متكررة", host)
            return None
        for attempt in range(retries):
            self._throttle(host)
            try:
                r = self.s.request(method, url, params=params, headers=headers, json=json_body, timeout=self.timeout)
            except requests.RequestException as exc:
                log.warning("network error %s (%s) attempt %d", host, exc.__class__.__name__, attempt + 1)
                time.sleep(1.5 * (attempt + 1))
                continue
            if r.status_code == 200:
                self._fails[host] = 0
                if text:
                    return r.text
                try:
                    return r.json()
                except ValueError:
                    log.warning("invalid JSON from %s%s", host, redact(parsed.path))
                    return None
            if r.status_code == 429:
                wait = self._retry_after(r, 15.0 * (attempt + 1))
                log.warning("429 from %s, sleeping %.0fs", host, wait)
                time.sleep(wait)
                continue
            if r.status_code >= 500:
                time.sleep(2.0 * (attempt + 1))
                continue
            self._fails[host] = 0  # الخادم حيّ (خطأ 4xx خاص بالطلب)
            body = r.text[:160].replace("\n", " ")
            body = "[صفحة حماية HTML: الموقع يحجب خوادم GitHub]" if body.lstrip().startswith("<") else redact(body)
            (log.debug if quiet else log.warning)("HTTP %s from %s%s %s", r.status_code, host, redact(parsed.path), body)
            return None
        self._fails[host] = self._fails.get(host, 0) + 1
        return None

    def get_text(self, url, params=None, headers=None, retries: int = 3):
        return self.request("GET", url, params=params, headers=headers, retries=retries, text=True)

    def get_json(self, url, params=None, headers=None, retries: int = 3, quiet: bool = False):
        return self.request("GET", url, params=params, headers=headers, retries=retries, quiet=quiet)

    def post_json(self, url, payload, headers=None, retries: int = 3, quiet: bool = False):
        return self.request("POST", url, json_body=payload, headers=headers, retries=retries, quiet=quiet)


# ======================================================================
# state.py
# ======================================================================
log = logging.getLogger("radar.state")


def default_state() -> dict:
    return {
        "version": 1,
        "seq": 0,
        "meta": {"runs": 0, "first_run_ts": None, "last_run_ts": None, "last_heartbeat": 0},
        "baselines": {"sector": {}, "coin": {}},
        "chains": {},
        "open": [],
        "closed": [],
        "cooldown": {},
        "model": None,
        "wallets": {"evm": {}, "sol": {}},
        "valid_categories": {"ts": 0, "ids": []},
        "mcache": {},
        "cg": {"tokens": 30.0, "ts": None, "month": "", "used": 0},
        "trend": {"ts": 0, "ids": []},
        "cg_fail": {},
        "px": {},
        "kl": {},
        "sh": {},
        "members": {"ts": 0, "sectors": {}, "eco": {}, "tags": {}},
        "snap": {"ts": 0, "rows": []},
        "news": {"ts": 0, "items": []},
        "protocols": {"ts": 0, "map": {}},
        "discovery": {},
        "warned": {},
        "last_error_ts": 0,
    }


class State:
    def __init__(self, path):
        self.path = Path(path)
        self.data = self._load()

    def _load(self) -> dict:
        base = default_state()
        if not self.path.exists():
            return base
        try:
            loaded = json.loads(self.path.read_text(encoding="utf-8"))
            if not isinstance(loaded, dict):
                raise ValueError("state is not an object")
            for k, v in loaded.items():
                base[k] = v
            for k, v in default_state().items():  # ضمان وجود كل المفاتيح
                base.setdefault(k, v)
            return base
        except Exception as exc:  # ملف تالف -> نبدأ من جديد مع نسخة احتياطية
            log.error("state corrupted (%s) - starting fresh", exc)
            try:
                self.path.replace(self.path.with_suffix(f".corrupt-{int(time.time())}"))
            except OSError:
                pass
            return default_state()

    def trim(self, now: float | None = None) -> None:
        d = self.data
        now = now or time.time()
        d["closed"] = d["closed"][-1500:]
        d["open"] = d["open"][-200:]
        d["cooldown"] = {k: v for k, v in d["cooldown"].items() if now - v < 7 * 86400}
        d["warned"] = {k: v for k, v in d.get("warned", {}).items() if now - v < 3 * 86400}

    def save(self) -> None:
        self.trim()
        if len(json.dumps(self.data, ensure_ascii=False, separators=(",", ":"))) > 9_000_000:  # حماية حجم الكاش
            for k in ("kl", "mcache", "px", "news"):
                self.data.pop(k, None)
            self.data.update({"mcache": {}, "px": {}, "news": {"ts": 0, "items": []}})
            log.warning("الحالة كبيرة جداً: تم تفريغ الكاش المؤقت")
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        os.replace(tmp, self.path)


# ======================================================================
# providers/coingecko.py
# ======================================================================
class CoinGecko:
    PUBLIC = "https://api.coingecko.com/api/v3"
    PRO = "https://pro-api.coingecko.com/api/v3"

    def __init__(self, http, api_key: Optional[str] = None, plan: str = "demo"):
        self.http = http
        self.calls = 0
        self.headers: dict = {}
        self.base = self.PUBLIC
        if api_key:
            if (plan or "demo").lower() == "pro":
                self.base = self.PRO
                self.headers["x-cg-pro-api-key"] = api_key
            else:
                self.headers["x-cg-demo-api-key"] = api_key

    def _get(self, path: str, params: Optional[dict] = None):
        self.calls += 1
        return self.http.get_json(self.base + path, params=params, headers=self.headers)

    def markets(self, category: Optional[str] = None, ids: Optional[list] = None, per_page: int = 60,
                sparkline: bool = True) -> list:
        params = {
            "vs_currency": "usd",
            "order": "market_cap_desc",
            "per_page": max(1, min(int(per_page), 250)),
            "page": 1,
            "sparkline": "true" if sparkline else "false",
            "price_change_percentage": "1h,24h,7d",
        }
        if category:
            params["category"] = category
        if ids:
            params["ids"] = ",".join(ids)
        data = self._get("/coins/markets", params)
        if not isinstance(data, list):
            return []
        out = []
        for row in data:
            c = Coin.from_api(row)
            if c:
                out.append(c)
        return out

    def prices(self, ids: list) -> dict:
        out: dict = {}
        for i in range(0, len(ids), 100):
            chunk = ids[i:i + 100]
            data = self._get("/simple/price", {"ids": ",".join(chunk), "vs_currencies": "usd"})
            if isinstance(data, dict):
                for cid, v in data.items():
                    p = to_float((v or {}).get("usd")) if isinstance(v, dict) else None
                    if p and p > 0:
                        out[cid] = p
        return out

    def trending(self) -> set:
        data = self._get("/search/trending")
        ids: set = set()
        if isinstance(data, dict):
            for row in data.get("coins") or []:
                item = (row or {}).get("item") or {}
                if item.get("id"):
                    ids.add(str(item["id"]))
        return ids

    def global_stats(self) -> Optional[dict]:
        d = self._get("/global")
        g = d.get("data") if isinstance(d, dict) else None
        if not isinstance(g, dict):
            return None
        mc = to_float((g.get("total_market_cap") or {}).get("usd"))
        return {"mcap": mc, "btc_dom": to_float((g.get("market_cap_percentage") or {}).get("btc")),
                "mcap_ch24": to_float(g.get("market_cap_change_percentage_24h_usd")),
                "vol24": to_float((g.get("total_volume") or {}).get("usd"))} if mc else None

    def category_ids(self) -> list:
        data = self._get("/coins/categories/list")
        if not isinstance(data, list):
            return []
        return [str(x["category_id"]) for x in data if isinstance(x, dict) and x.get("category_id")]


# ======================================================================
# providers/defillama.py
# ======================================================================
def norm_chain(name) -> str:
    n = str(name or "").strip().lower()
    return {"binance": "bsc", "bnb": "bsc", "bnb chain": "bsc"}.get(n, n)


class DefiLlama:
    CHAINS = "https://api.llama.fi/v2/chains"
    STABLES = "https://stablecoins.llama.fi/stablecoinchains"

    def __init__(self, http):
        self.http = http

    PRICES = "https://coins.llama.fi/prices/current/"

    def coin_prices(self, ids: list) -> dict:
        """أسعار حالية مجانية بلا مفتاح ولا سقف شهري، بمعرّفات CoinGecko نفسها: {id: price}"""
        out: dict = {}
        for i in range(0, len(ids), 60):
            keys = ",".join(f"coingecko:{x}" for x in ids[i:i + 60])
            d = self.http.get_json(self.PRICES + keys)
            coins = d.get("coins") if isinstance(d, dict) else None
            if isinstance(coins, dict):
                for k, v in coins.items():
                    p = to_float(v.get("price")) if isinstance(v, dict) else None
                    if p and p > 0 and str(k).startswith("coingecko:"):
                        out[str(k)[len("coingecko:"):]] = p
        return out

    def protocols(self) -> dict:
        """{map: {gecko_id | "sym:الرمز": معلومات}, rows: قائمة بروتوكولات} مجاناً وبلا مفتاح."""
        data = self.http.get_json("https://api.llama.fi/protocols")
        out: dict = {}
        rows: list = []
        for p in data if isinstance(data, list) else []:
            if not isinstance(p, dict):
                continue
            tvl = to_float(p.get("tvl"))
            if not tvl or tvl < 2e6:
                continue
            chains = [str(c) for c in (p.get("chains") or [])][:12]
            sym = str(p.get("symbol") or "").upper()
            sym = "" if sym in ("-", "") else sym
            info = {"tvl": tvl, "d1": to_float(p.get("change_1d")), "d7": to_float(p.get("change_7d")),
                    "cat": str(p.get("category") or ""), "chains": chains}
            keys = ([str(p["gecko_id"])] if p.get("gecko_id") else []) + (["sym:" + sym] if sym else [])
            for k in keys:
                if k not in out or tvl > out[k]["tvl"]:
                    out[k] = info
            if tvl >= 3e6:
                rows.append({"sym": sym, "cat": info["cat"], "chains": chains, "tvl": tvl, "d1": info["d1"], "d7": info["d7"]})
        rows.sort(key=lambda r: -r["tvl"])
        return {"map": out, "rows": rows[:1200]}

    def chains_tvl(self) -> dict:
        """{chain_norm: tvl_usd}"""
        data = self.http.get_json(self.CHAINS)
        out: dict = {}
        if isinstance(data, list):
            for row in data:
                if isinstance(row, dict) and row.get("name"):
                    v = to_float(row.get("tvl"))
                    if v is not None:
                        out[norm_chain(row["name"])] = v
        return out

    def stablecoin_supply(self) -> dict:
        """{chain_norm: إجمالي المعروض من العملات المستقرة بالدولار}"""
        data = self.http.get_json(self.STABLES)
        out: dict = {}
        if isinstance(data, list):
            for row in data:
                if not isinstance(row, dict) or not row.get("name"):
                    continue
                circ = row.get("totalCirculatingUSD")
                v = to_float(circ.get("peggedUSD")) if isinstance(circ, dict) else None
                if v is not None and v > 0:
                    out[norm_chain(row["name"])] = v
        return out


# ======================================================================
# providers/dexscreener.py
# ======================================================================
def summarize_pair(p) -> Optional[dict]:
    """يحوّل زوج DexScreener إلى قاموس مسطّح وآمن."""
    try:
        base = p.get("baseToken") or {}
        price = to_float(p.get("priceUsd"))
        if not base.get("address") or not price or price <= 0:
            return None
        liq = to_float((p.get("liquidity") or {}).get("usd")) or 0.0
        vol = p.get("volume") or {}
        tx = p.get("txns") or {}
        pc = p.get("priceChange") or {}
        h1 = tx.get("h1") or {}
        return {
            "chain": str(p.get("chainId") or "").lower(),
            "addr": str(base["address"]).lower(),
            "symbol": str(base.get("symbol") or "").upper(),
            "name": str(base.get("name") or ""),
            "price": price,
            "liq": liq,
            "vol_h1": to_float(vol.get("h1")) or 0.0,
            "vol_h24": to_float(vol.get("h24")) or 0.0,
            "buys_h1": int(to_float(h1.get("buys")) or 0),
            "sells_h1": int(to_float(h1.get("sells")) or 0),
            "ch_h1": to_float(pc.get("h1")),
            "ch_h24": to_float(pc.get("h24")),
            "mcap": to_float(p.get("marketCap")) or 0.0,
            "fdv": to_float(p.get("fdv")) or 0.0,
            "url": p.get("url") or "",
            "pair": str(p.get("pairAddress") or "").lower(),
            "created": to_float(p.get("pairCreatedAt")),
        }
    except (AttributeError, TypeError, ValueError):
        return None


def best_by_address(pairs: list) -> dict:
    """أعلى سيولة لكل عقد: {addr_lower: summary}"""
    out: dict = {}
    for p in pairs or []:
        s = summarize_pair(p)
        if s and (s["addr"] not in out or s["liq"] > out[s["addr"]]["liq"]):
            out[s["addr"]] = s
    return out


class DexScreener:
    BASE = "https://api.dexscreener.com"

    def __init__(self, http):
        self.http = http

    def search(self, query: str) -> list:
        d = self.http.get_json(f"{self.BASE}/latest/dex/search", params={"q": query})
        pairs = d.get("pairs") if isinstance(d, dict) else None
        return pairs if isinstance(pairs, list) else []

    def tokens(self, chain: str, addresses: list) -> list:
        if not addresses:
            return []
        d = self.http.get_json(f"{self.BASE}/tokens/v1/{chain}/{','.join(addresses[:30])}")
        return d if isinstance(d, list) else []


# ======================================================================
# providers/onchain.py
# ======================================================================
EVM_CHAIN_IDS = {
    "ethereum": 1,
    "base": 8453,
    "arbitrum": 42161,
    "bsc": 56,
    "polygon": 137,
    "optimism": 10,
    "avalanche": 43114,
}

SOL_STABLES = {"EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v", "Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB"}
TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"


class Etherscan:
    """Etherscan API V2: مفتاح واحد لعدة شبكات EVM (توفّر الشبكات يعتمد على خطتك)."""

    BASE = "https://api.etherscan.io/v2/api"

    def __init__(self, http, api_key: str):
        self.http = http
        self.key = api_key

    def check(self) -> tuple:
        """يتحقق من صلاحية المفتاح فعلياً: (ok, رسالة)."""
        d = self.http.get_json(self.BASE, params={"chainid": 1, "module": "stats", "action": "ethprice", "apikey": self.key},
                               retries=2, quiet=True)
        if not isinstance(d, dict):
            return False, "لا رد من api.etherscan.io"
        if str(d.get("status")) == "1":
            return True, f"ETH ≈ ${(d.get('result') or {}).get('ethusd', '?')}"
        return False, str(d.get("result") or d.get("message") or "مفتاح مرفوض")[:120]

    def block_by_time(self, chain_id: int, ts: int) -> Optional[int]:
        d = self.http.get_json(self.BASE, params={"chainid": chain_id, "module": "block", "action": "getblocknobytime",
                                                  "timestamp": int(ts), "closest": "before", "apikey": self.key})
        try:
            return int(d["result"])
        except (TypeError, KeyError, ValueError):
            return None

    def token_transfers(self, chain_id: int, address: Optional[str] = None,
                        contract: Optional[str] = None, offset: int = 100, startblock: Optional[int] = None,
                        endblock: Optional[int] = None, sort: str = "desc"):
        """قائمة تحويلات ERC-20. تعيد None عند الفشل و[] عند عدم وجود معاملات."""
        params = {
            "chainid": chain_id, "module": "account", "action": "tokentx",
            "page": 1, "offset": offset, "sort": sort, "apikey": self.key,
        }
        if startblock is not None:
            params["startblock"] = startblock
        if endblock is not None:
            params["endblock"] = endblock
        if address:
            params["address"] = address
        if contract:
            params["contractaddress"] = contract
        d = self.http.get_json(self.BASE, params=params)
        if not isinstance(d, dict):
            return None
        res = d.get("result")
        if isinstance(res, list):
            return res
        if "no transactions" in str(d.get("message", "")).lower():
            return []
        return None


class SolanaRPC:
    def __init__(self, http, url: Optional[str] = None):
        self.http = http
        self.url = url or "https://api.mainnet-beta.solana.com"

    def health(self) -> tuple:
        d = self.http.post_json(self.url, {"jsonrpc": "2.0", "id": 1, "method": "getHealth"}, retries=2, quiet=True)
        if isinstance(d, dict) and d.get("result") == "ok":
            return True, "getHealth: ok"
        if isinstance(d, dict) and d.get("error"):
            return False, str((d["error"] or {}).get("message", "خطأ RPC"))[:120]
        return False, "لا رد من عقدة سولانا (تحقق من الرابط/المفتاح)"

    def token_balances(self, owner: str):
        """{mint: amount} لكل حسابات التوكن لدى المحفظة. None عند الفشل."""
        payload = {
            "jsonrpc": "2.0", "id": 1, "method": "getTokenAccountsByOwner",
            "params": [owner, {"programId": TOKEN_PROGRAM}, {"encoding": "jsonParsed"}],
        }
        d = self.http.post_json(self.url, payload)
        try:
            values = d["result"]["value"]
        except (TypeError, KeyError):
            return None
        out: dict = {}
        for v in values:
            try:
                info = v["account"]["data"]["parsed"]["info"]
                amt = float(info["tokenAmount"].get("uiAmount") or 0.0)
                if amt > 0:
                    out[info["mint"]] = out.get(info["mint"], 0.0) + amt
            except (KeyError, TypeError, ValueError):
                continue
        return out


# ======================================================================
# providers/extra
# ======================================================================
class Exchanges:
    """بورصات عامة بلا مفتاح وبلا سقف شهري: أسعار لحظية + شموع + دفتر أوامر.

    تجرّب المصادر بالترتيب وتتذكر أول مصدر يعمل (Binance محجوبة من خوادم GitHub الأمريكية، لذا
    نبدأ بـ data-api.binance.vision ثم MEXC ثم Gate ثم KuCoin). الفشل لا يوقف الرادار.
    """

    SOURCES = {
        "binance_vision": {"base": "https://data-api.binance.vision", "style": "binance"},
        "mexc": {"base": "https://api.mexc.com", "style": "binance"},
        "gate": {"base": "https://api.gateio.ws/api/v4", "style": "gate"},
        "kucoin": {"base": "https://api.kucoin.com", "style": "kucoin"},
    }
    BAD = re.compile(r"(\d+[LS]|BULL|BEAR)$")
    OK_BASE = re.compile(r"^[A-Z0-9]{2,15}$")

    def __init__(self, http, order=None):
        self.http = http
        self.order = [o for o in (order or list(self.SOURCES)) if o in self.SOURCES]
        self.src: Optional[str] = None

    # ------------------------------------------------------------- أسعار لحظية لكل الأزواج
    def _add(self, out: dict, base: str, last, ch, qv, name: str) -> None:
        base = str(base).upper()
        if not self.OK_BASE.match(base) or self.BAD.search(base):
            return
        last, qv = to_float(last), to_float(qv)
        if not last or last <= 0 or not qv or qv <= 0:
            return
        if base in out and out[base]["qvol"] >= qv:
            return
        out[base] = {"price": last, "ch24": to_float(ch), "qvol": qv, "src": name}

    def _tickers_from(self, name: str) -> dict:
        cfg = self.SOURCES[name]
        out: dict = {}
        if cfg["style"] == "binance":
            rows = self.http.get_json(cfg["base"] + "/api/v3/ticker/24hr", retries=2)
            for r in rows if isinstance(rows, list) else []:
                sym = str(r.get("symbol", ""))
                if not sym.endswith("USDT"):
                    continue
                last, op = to_float(r.get("lastPrice")), to_float(r.get("openPrice"))
                ch = (last / op - 1.0) * 100.0 if last and op else None
                self._add(out, sym[:-4], last, ch, r.get("quoteVolume"), name)
        elif cfg["style"] == "gate":
            rows = self.http.get_json(cfg["base"] + "/spot/tickers", retries=2)
            for r in rows if isinstance(rows, list) else []:
                pair = str(r.get("currency_pair", ""))
                if pair.endswith("_USDT"):
                    self._add(out, pair[:-5], r.get("last"), r.get("change_percentage"), r.get("quote_volume"), name)
        elif cfg["style"] == "kucoin":
            d = self.http.get_json(cfg["base"] + "/api/v1/market/allTickers", retries=2)
            rows = ((d or {}).get("data") or {}).get("ticker") if isinstance(d, dict) else None
            for r in rows if isinstance(rows, list) else []:
                sym = str(r.get("symbol", ""))
                rate = to_float(r.get("changeRate"))
                if sym.endswith("-USDT"):
                    self._add(out, sym[:-5], r.get("last"), rate * 100.0 if rate is not None else None,
                              r.get("volValue"), name)
        return out

    def tickers(self) -> dict:
        names = ([self.src] if self.src else []) + [o for o in self.order if o != self.src]
        for name in names:
            try:
                data = self._tickers_from(name)
            except Exception as exc:
                log.warning("exchange %s tickers failed: %s", name, exc)
                continue
            if len(data) >= 50:
                self.src = name
                return data
        self.src = None
        return {}

    # ------------------------------------------------------------- شموع تاريخية
    def klines(self, base: str, limit: int = 500, pages: int = 1) -> list:
        """[[ts_ms, open, high, low, close, quote_vol], ...] تصاعدياً. يعيد [] عند الفشل."""
        names = ([self.src] if self.src else []) + [o for o in self.order if o != self.src]
        for name in names:
            try:
                rows = self._klines_from(name, base, limit, pages)
            except Exception as exc:
                log.warning("klines %s %s failed: %s", name, base, exc)
                continue
            if rows:
                return rows
        return []

    def _klines_from(self, name: str, base: str, limit: int, pages: int) -> list:
        cfg = self.SOURCES[name]
        out: list = []
        if cfg["style"] == "binance":
            per = 500 if name == "mexc" else 1000
            iv = "60m" if name == "mexc" else "1h"
            end = None
            for _ in range(max(1, pages)):
                params = {"symbol": base + "USDT", "interval": iv, "limit": min(limit, per)}
                if end:
                    params["endTime"] = end
                rows = self.http.get_json(cfg["base"] + "/api/v3/klines", params=params, retries=2)
                if not isinstance(rows, list) or not rows:
                    break
                chunk = []
                for r in rows:
                    try:
                        chunk.append([int(r[0]), float(r[1]), float(r[2]), float(r[3]), float(r[4]),
                                      float(r[7]) if len(r) > 7 else 0.0,
                                      float(r[10]) if len(r) > 10 else None])
                    except (TypeError, ValueError, IndexError):
                        continue
                if not chunk:
                    break
                out = chunk + out
                end = chunk[0][0] - 1
                if len(out) >= limit:
                    break
            return out[-limit:] if limit else out
        if cfg["style"] == "gate":
            rows = self.http.get_json(cfg["base"] + "/spot/candlesticks", retries=2,
                                      params={"currency_pair": f"{base}_USDT", "interval": "1h", "limit": min(limit, 1000)})
            for r in rows if isinstance(rows, list) else []:
                try:  # [ts, quote_vol, close, high, low, open, base_vol, closed]
                    out.append([int(float(r[0])) * 1000, float(r[5]), float(r[3]), float(r[4]), float(r[2]), float(r[1])])
                except (TypeError, ValueError, IndexError):
                    continue
            return out[-limit:]
        if cfg["style"] == "kucoin":
            d = self.http.get_json(cfg["base"] + "/api/v1/market/candles", retries=2,
                                   params={"type": "1hour", "symbol": f"{base}-USDT"})
            rows = d.get("data") if isinstance(d, dict) else None
            for r in reversed(rows) if isinstance(rows, list) else []:
                try:  # [time, open, close, high, low, volume, turnover] الأحدث أولاً
                    out.append([int(float(r[0])) * 1000, float(r[1]), float(r[3]), float(r[4]), float(r[2]), float(r[6])])
                except (TypeError, ValueError, IndexError):
                    continue
            return out[-limit:]
        return out

    # ------------------------------------------------------------- دفتر الأوامر
    def orderbook(self, base: str, limit: int = 100) -> Optional[dict]:
        names = ([self.src] if self.src else []) + [o for o in self.order if o != self.src]
        for name in names:
            try:
                book = self._book_from(name, base, limit)
            except Exception as exc:
                log.warning("orderbook %s %s failed: %s", name, base, exc)
                continue
            if book and book["asks"] and book["bids"]:
                return book
        return None

    def _book_from(self, name: str, base: str, limit: int) -> Optional[dict]:
        cfg = self.SOURCES[name]
        if cfg["style"] == "binance":
            d = self.http.get_json(cfg["base"] + "/api/v3/depth", params={"symbol": base + "USDT", "limit": limit}, retries=2)
        elif cfg["style"] == "gate":
            d = self.http.get_json(cfg["base"] + "/spot/order_book", retries=2,
                                   params={"currency_pair": f"{base}_USDT", "limit": limit})
        else:
            d = self.http.get_json(cfg["base"] + "/api/v1/market/orderbook/level2_100", params={"symbol": f"{base}-USDT"}, retries=2)
            d = d.get("data") if isinstance(d, dict) else None
        if not isinstance(d, dict):
            return None

        def norm(side):
            res = []
            for lv in d.get(side) or []:
                try:
                    p, q = float(lv[0]), float(lv[1])
                    if p > 0 and q > 0:
                        res.append((p, q))
                except (TypeError, ValueError, IndexError):
                    continue
            return res

        asks, bids = sorted(norm("asks")), sorted(norm("bids"), reverse=True)
        return {"asks": asks, "bids": bids}


EVM_CHAIN_IDS_FREE = {"ethereum", "arbitrum", "polygon"}  # شبكات يُرجَّح دعمها في خطة Etherscan المجانية
BLOCKSCOUT = {
    "ethereum": "https://eth.blockscout.com",
    "base": "https://base.blockscout.com",
    "optimism": "https://optimism.blockscout.com",
    "arbitrum": "https://arbitrum.blockscout.com",
    "polygon": "https://polygon.blockscout.com",
}


class Blockscout:
    """Blockscout العام (بلا مفتاح): بديل مجاني لـ Etherscan على Base/Optimism وغيرها."""

    def __init__(self, http):
        self.http = http

    @staticmethod
    def _ts(v) -> int:
        try:
            return int(datetime.fromisoformat(str(v).replace("Z", "+00:00")).timestamp())
        except (TypeError, ValueError):
            return 0

    def _norm(self, items) -> list:
        out = []
        for it in items or []:
            try:
                tok = it.get("token") or {}
                total = it.get("total") or {}
                if tok.get("type") not in (None, "ERC-20"):
                    continue
                addr = tok.get("address_hash") or tok.get("address")
                dec = total.get("decimals") if total.get("decimals") is not None else tok.get("decimals")
                out.append({
                    "hash": str(it.get("transaction_hash") or it.get("tx_hash") or ""),
                    "timeStamp": str(self._ts(it.get("timestamp"))),
                    "from": str((it.get("from") or {}).get("hash", "")),
                    "to": str((it.get("to") or {}).get("hash", "")),
                    "value": str(total.get("value", "0")),
                    "tokenDecimal": str(dec or 0),
                    "tokenSymbol": str(tok.get("symbol") or ""),
                    "contractAddress": str(addr or ""),
                })
            except (AttributeError, TypeError):
                continue
        return out

    def _get(self, chain: str, path: str, params=None):
        base = BLOCKSCOUT.get(chain)
        if not base:
            return None
        d = self.http.get_json(base + path, params=params, retries=2, quiet=True)
        return self._norm(d.get("items")) if isinstance(d, dict) and "items" in d else None

    def wallet_transfers(self, chain: str, address: str):
        return self._get(chain, f"/api/v2/addresses/{address}/token-transfers", {"type": "ERC-20"})

    def contract_transfers(self, chain: str, contract: str):
        return self._get(chain, f"/api/v2/tokens/{contract}/transfers")


RPC_URLS = {
    "ethereum": ["https://ethereum-rpc.publicnode.com", "https://eth.llamarpc.com"],
    "base": ["https://mainnet.base.org", "https://base-rpc.publicnode.com", "https://base.llamarpc.com", "https://1rpc.io/base",
             "https://base.drpc.org"],
    "optimism": ["https://mainnet.optimism.io", "https://optimism-rpc.publicnode.com"],
    "arbitrum": ["https://arb1.arbitrum.io/rpc", "https://arbitrum-one-rpc.publicnode.com"],
    "polygon": ["https://polygon-rpc.com", "https://polygon-bor-rpc.publicnode.com"],
    "bsc": ["https://bsc-dataseed.binance.org", "https://bsc-rpc.publicnode.com"],
    "avalanche": ["https://api.avax.network/ext/bc/C/rpc", "https://avalanche-c-chain-rpc.publicnode.com"],
}
BLOCK_TIME = {"ethereum": 12.0, "base": 2.0, "optimism": 2.0, "arbitrum": 0.26, "polygon": 2.1, "bsc": 0.75, "avalanche": 2.0}
TRANSFER_TOPIC = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"


class RpcTransfers:
    """بديل مجاني بلا مفتاح ولا حجب: تحويلات ERC-20 لمحفظة من سجلات eth_getLogs عبر RPC عامة (كل شبكات EVM)."""

    def __init__(self, http, overrides: Optional[dict] = None):
        self.http = http
        self._dec: dict = {}
        self.over = {k: v for k, v in (overrides or {}).items() if v}
        self.err: dict = {}

    def urls(self, chain: str) -> list:
        return ([self.over[chain]] if chain in self.over else []) + RPC_URLS.get(chain, [])

    def _call(self, chain: str, method: str, params: list):
        for url in self.urls(chain):
            d = self.http.post_json(url, {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}, retries=1, quiet=True)
            if isinstance(d, dict) and d.get("result") is not None and not d.get("error"):
                return d["result"]
            self.err[chain] = (str((d.get("error") or {}).get("message", "خطأ RPC"))[:90] if isinstance(d, dict) and d.get("error")
                               else "لا رد/محجوب")
        return None

    def _decimals(self, chain: str, token: str) -> int:
        k = (chain, token)
        if k not in self._dec:
            r = self._call(chain, "eth_call", [{"to": token, "data": "0x313ce567"}, "latest"])
            try:
                self._dec[k] = int(r, 16) if r and r != "0x" else 18
            except (TypeError, ValueError):
                self._dec[k] = 18
            if not 0 <= self._dec[k] <= 36:
                self._dec[k] = 18
        return self._dec[k]

    def token_window(self, chain: str, token: str, t0: float, t1: float, now: float, max_chunks: int = 12):
        """تحويلات توكن بين t0 وt1 عبر سجلات eth_getLogs (لاكتشاف أوائل المشترين على أي شبكة EVM بلا مفتاح)."""
        if chain not in RPC_URLS:
            return None
        try:
            latest = int(self._call(chain, "eth_blockNumber", []), 16)
        except (TypeError, ValueError):
            return None
        bt = BLOCK_TIME[chain]
        b0, b1 = latest - int((now - t0) / bt), latest - int((now - t1) / bt)
        if b1 < b0:
            return None
        frm, out = max(b0, b1 - 899 * max_chunks), []
        while frm <= b1:
            to = min(b1, frm + 899)
            logs = self._call(chain, "eth_getLogs", [{"fromBlock": hex(frm), "toBlock": hex(to), "address": token, "topics": [TRANSFER_TOPIC]}])
            if logs is None:
                return out or None
            for lg in logs:
                try:
                    tp = lg["topics"]
                    if len(tp) != 3:
                        continue
                    out.append({"hash": str(lg.get("transactionHash", "")), "from": "0x" + tp[1][-40:], "to": "0x" + tp[2][-40:],
                                "value": str(int(lg["data"], 16)), "tokenDecimal": str(self._decimals(chain, token.lower())),
                                "timeStamp": str(int(now - (latest - int(lg["blockNumber"], 16)) * bt)), "tokenSymbol": "",
                                "contractAddress": token.lower()})
                except (KeyError, TypeError, ValueError):
                    continue
            frm = to + 1
            if len(out) > 6000:
                break
        return out

    def wallet(self, chain: str, addr: str, since_ts: float, now: float):
        """تحويلات المحفظة (دخول وخروج) منذ since_ts بصيغة Etherscan. None عند الفشل."""
        if chain not in RPC_URLS:
            return None
        head = self._call(chain, "eth_blockNumber", [])
        try:
            latest = int(head, 16)
        except (TypeError, ValueError):
            return None
        bt = BLOCK_TIME[chain]
        span = min(int(max(now - since_ts, 60.0) / bt) + 30, 30000)
        pad = "0x" + "0" * 24 + addr.lower()[2:]
        out: list = []
        for topics in ([TRANSFER_TOPIC, None, pad], [TRANSFER_TOPIC, pad]):
            frm, chunk, retries = latest - span, 899, 0
            while frm <= latest:
                to = min(latest, frm + chunk)
                logs = self._call(chain, "eth_getLogs", [{"fromBlock": hex(frm), "toBlock": hex(to), "topics": topics}])
                if logs is None:
                    why = self.err.get(chain, "").lower()
                    if chunk > 60 and retries < 3 and any(w in why for w in ("range", "limit", "exceed", "too many", "block")):
                        chunk, retries = max(50, chunk // 4), retries + 1  # العقدة ترفض النطاق الكبير: نصغّره
                        continue
                    return None
                for lg in logs:
                    try:
                        tp = lg["topics"]
                        if len(tp) != 3:  # ERC-721 أو غيره
                            continue
                        tok = str(lg["address"]).lower()
                        blk = int(lg["blockNumber"], 16)
                        out.append({"hash": str(lg.get("transactionHash", "")), "timeStamp": str(int(now - (latest - blk) * bt)),
                                    "from": "0x" + tp[1][-40:],
                                    "to": "0x" + tp[2][-40:], "value": str(int(lg["data"], 16)),
                                    "tokenDecimal": str(self._decimals(chain, tok)), "tokenSymbol": "", "contractAddress": tok})
                    except (KeyError, TypeError, ValueError):
                        continue
                frm = to + 1
        return out


class Transfers:
    """واجهة موحدة: Etherscan (مفتاح) ← Blockscout ← RPC عامة (لا تُحجب) كخط أخير."""

    def __init__(self, eth, bs, rpc=None):
        self.eth, self.bs, self.rpc = eth, bs, rpc
        self.errors: dict = {}

    def supports(self, chain: str) -> bool:
        return bool((self.eth and chain in EVM_CHAIN_IDS_FREE) or (self.bs and chain in BLOCKSCOUT)
                    or (self.rpc and chain in RPC_URLS))

    def why(self, chain: str) -> str:
        """سبب فشل مصادر الشبكة (للتشخيص)."""
        return " · ".join(self.errors.get(chain, [])) or "غير معروف"

    def wallet(self, chain: str, addr: str, since_ts: Optional[float] = None, now: Optional[float] = None):
        r = self._wallet(chain, addr, since_ts, now)
        if r is None:
            rpc_err = (self.rpc.err.get(chain) if self.rpc else None)
            self.errors[chain] = [x for x in (
                "Etherscan: غير مدعوم/مرفوض" if self.eth and chain in EVM_CHAIN_IDS_FREE else ("Etherscan: بلا مفتاح/غير مدعوم" if chain not in EVM_CHAIN_IDS_FREE else None),
                "Blockscout: محجوب/لا رد" if chain in BLOCKSCOUT else None,
                f"RPC: {rpc_err}" if rpc_err else ("RPC: لا رد" if self.rpc and chain in RPC_URLS else None)) if x]
        return r

    def _wallet(self, chain: str, addr: str, since_ts: Optional[float] = None, now: Optional[float] = None):
        if self.eth and chain in EVM_CHAIN_IDS_FREE:
            r = self.eth.token_transfers(EVM_CHAIN_IDS[chain], address=addr)
            if r is not None:
                return r
        if self.bs and chain in BLOCKSCOUT:
            r = self.bs.wallet_transfers(chain, addr)
            if r is not None:
                return r
        if self.rpc and chain in RPC_URLS and since_ts is not None:
            return self.rpc.wallet(chain, addr, since_ts, now or time.time())
        return None

    def contract(self, chain: str, contract: str):
        if self.eth and chain in EVM_CHAIN_IDS_FREE:
            r = self.eth.token_transfers(EVM_CHAIN_IDS[chain], contract=contract)
            if r is not None:
                return r
        if self.bs and chain in BLOCKSCOUT:
            return self.bs.contract_transfers(chain, contract)
        return None


NEWS_FEEDS = [
    "https://www.coindesk.com/arc/outboundfeeds/rss/",
    "https://cointelegraph.com/rss",
    "https://decrypt.co/feed",
    "https://www.theblock.co/rss.xml",
]


class News:
    """عناوين أخبار الكريبتو من RSS عامة (بلا مفتاح)."""

    def __init__(self, http, feeds=None):
        self.http = http
        self.feeds = feeds or NEWS_FEEDS

    def fetch(self) -> list:
        items = []
        for url in self.feeds:
            txt = self.http.get_text(url, retries=2)
            if not txt or len(txt) > 3_000_000 or "<!ENTITY" in txt or "<!DOCTYPE" in txt[:400].replace("<!DOCTYPE html", ""):
                continue
            try:
                root = ET.fromstring(txt)
            except ET.ParseError:
                continue
            host = urlparse(url).netloc
            for it in root.iter("item"):
                title = (it.findtext("title") or "").strip()
                try:
                    ts = parsedate_to_datetime(it.findtext("pubDate") or "").timestamp()
                except (TypeError, ValueError):
                    ts = 0.0
                if title:
                    items.append({"t": title, "ts": ts, "src": host})
        return items

    @staticmethod
    def match(items: list, coin, hours: float, now: float) -> list:
        sym, name = coin.symbol, coin.name
        pats = []
        if len(sym) >= 3:
            pats.append(re.compile(r"(?<![A-Za-z0-9])\$?" + re.escape(sym) + r"(?![A-Za-z0-9])"))  # حساس لحالة الأحرف
        if len(name) >= 4:
            pats.append(re.compile(r"(?<![A-Za-z0-9])" + re.escape(name) + r"(?![A-Za-z0-9])", re.I))
        hits = []
        for it in items:
            if it["ts"] and now - it["ts"] > hours * 3600:
                continue
            if any(p.search(it["t"]) for p in pats):
                hits.append(it["t"])
        return hits[:3]


class LLMJudge:
    """مراجع اختياري بنموذج Claude (يلزم ANTHROPIC_API_KEY). يحكم على جودة الإشارة: go / caution / skip."""

    URL = "https://api.anthropic.com/v1/messages"
    SYSTEM = ("You are a strict risk reviewer for crypto trading signals produced by a quantitative radar. "
              "Given the data, answer ONLY with compact JSON: "
              '{"verdict":"go|caution|skip","confidence":0-100,"note":"<=140 chars, Arabic"}. '
              "Choose skip for likely scams, wash-traded or already-exhausted moves, caution for weak evidence.")

    def __init__(self, http, api_key: str, model: str):
        self.http, self.key, self.model = http, api_key, model

    @staticmethod
    def parse(text: str) -> Optional[dict]:
        m = re.search(r"\{.*\}", text or "", re.S)
        if not m:
            return None
        try:
            d = json.loads(m.group(0))
        except ValueError:
            return None
        v = str(d.get("verdict", "")).lower()
        if v not in ("go", "caution", "skip"):
            return None
        return {"verdict": v, "confidence": to_float(d.get("confidence")) or 50.0, "note": str(d.get("note", ""))[:160]}

    def review(self, summary: str) -> Optional[dict]:
        payload = {"model": self.model, "max_tokens": 300, "system": self.SYSTEM,
                   "messages": [{"role": "user", "content": summary[:6000]}]}
        d = self.http.post_json(self.URL, payload, headers={"x-api-key": self.key, "anthropic-version": "2023-06-01",
                                                            "content-type": "application/json"}, retries=2)
        try:
            return self.parse(d["content"][0]["text"])
        except (TypeError, KeyError, IndexError):
            return None


# ======================================================================
# providers/paprika
# ======================================================================
class Paprika:
    """مصدر بيانات مجاني بلا مفتاح (CoinPaprika: 20,000 طلب/شهر). طلب واحد لكل تشغيلة يعيد كل العملات.

    لا يوفّر sparkline، لذلك تُبنى الشموع الساعية من البورصات العامة (انظر Engine._attach_sparks)."""

    BASE = "https://api.coinpaprika.com/v1"
    bulk = True

    def __init__(self, http):
        self.http = http
        self.calls = 0
        self.last: dict = {}

    def _get(self, path: str, params: Optional[dict] = None):
        self.calls += 1
        return self.http.get_json(self.BASE + path, params=params, retries=2)

    @staticmethod
    def to_coin(t) -> Optional[Coin]:
        try:
            q = (t.get("quotes") or {}).get("USD") or {}
            price = to_float(q.get("price"))
            if not t.get("id") or not price or price <= 0:
                return None
            return Coin(id=str(t["id"]), symbol=str(t.get("symbol") or "").upper(), name=str(t.get("name") or t["id"]),
                        price=price, mcap=to_float(q.get("market_cap")) or 0.0, volume=to_float(q.get("volume_24h")) or 0.0,
                        ch1h=to_float(q.get("percent_change_1h")), ch24h=to_float(q.get("percent_change_24h")),
                        ch7d=to_float(q.get("percent_change_7d")))
        except (AttributeError, TypeError):
            return None

    def snapshot(self) -> list:
        d = self._get("/tickers", {"quotes": "USD", "limit": 2000})
        coins = [c for c in (self.to_coin(t) for t in d) if c] if isinstance(d, list) else []
        if coins:
            self.last = {c.id: c.price for c in coins}
        return coins

    def tags(self) -> list:
        """[{id, name, coins: [ids] | None}]"""
        d = self._get("/tags", {"additional_fields": "coins"})
        out = []
        for t in d if isinstance(d, list) else []:
            if isinstance(t, dict) and t.get("id"):
                coins = t.get("coins")
                out.append({"id": str(t["id"]), "name": str(t.get("name") or ""),
                            "coins": [str(x) for x in coins] if isinstance(coins, list) else None})
        return out

    def tag_coins(self, tag_id: str) -> list:
        d = self._get(f"/tags/{tag_id}", {"additional_fields": "coins"})
        coins = d.get("coins") if isinstance(d, dict) else None
        return [str(x) for x in coins] if isinstance(coins, list) else []

    # واجهة متوافقة مع CoinGecko للأجزاء المشتركة
    def prices(self, ids: list) -> dict:
        return {i: self.last[i] for i in ids if i in self.last}

    def trending(self) -> set:
        return set()

    def category_ids(self) -> list:
        return []

    def global_stats(self) -> Optional[dict]:
        d = self._get("/global")
        if not isinstance(d, dict) or not to_float(d.get("market_cap_usd")):
            return None
        return {"mcap": to_float(d["market_cap_usd"]), "btc_dom": to_float(d.get("bitcoin_dominance_percentage")),
                "mcap_ch24": to_float(d.get("market_cap_change_24h")), "vol24": to_float(d.get("volume_24h_usd"))}


def _toks(s: str) -> set:
    out = set()
    for t in re.split(r"[^a-z0-9]+", str(s).lower()):
        if t:
            out.add(t[:-1] if len(t) > 3 and t.endswith("s") else t)
    return out


def tag_matches(keywords: list, tag: dict) -> bool:
    """كلمة مفتاحية تطابق وسماً إذا كانت كل مفرداتها ضمن مفردات اسم/معرّف الوسم."""
    tt = _toks(tag["id"]) | _toks(tag["name"])
    return any(_toks(k) and _toks(k) <= tt for k in keywords)


# ======================================================================
# analytics.py
# ======================================================================
def clip(x, lo: float = 0.0, hi: float = 1.0) -> float:
    return max(lo, min(hi, float(x)))


def group_summary(coins: list) -> dict:
    ch24 = [c.ch24h for c in coins if c.ch24h is not None]
    ch1 = [c.ch1h for c in coins if c.ch1h is not None]
    ch7 = [c.ch7d for c in coins if c.ch7d is not None]
    mcap = sum(c.mcap for c in coins)
    vol = sum(c.volume for c in coins)
    return {
        "n": len(coins),
        "median_24h": float(np.median(ch24)) if ch24 else 0.0,
        "mean_24h": float(np.mean(ch24)) if ch24 else 0.0,
        "median_1h": float(np.median(ch1)) if ch1 else 0.0,
        "median_7d": float(np.median(ch7)) if ch7 else 0.0,
        "breadth": (sum(1 for x in ch24 if x > 0) / len(ch24)) if ch24 else 0.0,
        "turnover": (vol / mcap) if mcap > 0 else 0.0,
        "mcap": mcap,
        "volume": vol,
    }


def _log_returns(spark: list, n: int):
    if len(spark) < n + 1:
        return None
    a = np.asarray(spark[-(n + 1):], dtype=float)
    if not np.all(np.isfinite(a)) or np.any(a <= 0):
        return None
    return np.diff(np.log(a))


def correlation_profile(coins: list, max_len: int = 96, min_points: int = 49) -> dict:
    """مصفوفة الارتباط بين عملات السلة (عوائد ساعية من sparkline 7 أيام).

    لكل عملة: معامل الارتباط وBeta مقابل مؤشر السلة (بدون العملة نفسها)،
    مع تذبذب يومي مُقدَّر. كما يعيد عائد مؤشر السلة لآخر 6 و24 ساعة.
    """
    empty = {"avg_corr": None, "per_coin": {}, "idx_6h": None, "idx_24h": None, "ids": [], "matrix": None}
    cs = [c for c in coins if len(c.spark) >= min_points]
    if len(cs) < 4:
        return empty
    length = min(max_len, min(len(c.spark) for c in cs) - 1)
    rows, keep = [], []
    for c in cs:
        r = _log_returns(c.spark, length)
        if r is None or float(np.std(r)) <= 1e-12:
            continue
        rows.append(r)
        keep.append(c)
    if len(keep) < 4:
        return empty
    m = np.vstack(rows)
    k = len(keep)
    cmat = np.nan_to_num(np.corrcoef(m))
    avg = float(np.mean(cmat[np.triu_indices(k, 1)]))
    total = m.sum(axis=0)
    per: dict = {}
    for i, c in enumerate(keep):
        idx = (total - m[i]) / (k - 1)
        if float(np.std(idx)) <= 1e-12:
            corr = beta = 0.0
        else:
            corr = float(np.nan_to_num(np.corrcoef(m[i], idx)[0, 1]))
            beta = float(np.cov(m[i], idx)[0, 1] / np.var(idx, ddof=1))
        per[c.id] = {"corr": corr, "beta": beta, "vol": float(np.std(m[i]) * math.sqrt(24) * 100)}
    idx_all = m.mean(axis=0)

    def cum(h: int):
        return float(math.expm1(float(idx_all[-h:].sum())) * 100) if len(idx_all) >= h else None

    return {
        "avg_corr": avg, "per_coin": per, "idx_6h": cum(6), "idx_24h": cum(24),
        "ids": [c.id for c in keep], "matrix": cmat.tolist(),
    }


def find_laggards(coins: list, per_coin: dict, reference: float, min_gap: float, max_24h: float,
                  min_corr: float, max_7d_dump: float = -40.0) -> list:
    """عملات مرتبطة بالسلة لكنها لم تتحرك بعد (Lagging Assets)."""
    out = []
    for c in coins:
        if c.ch24h is None:
            continue
        p = per_coin.get(c.id)
        if not p:
            continue
        gap = reference - c.ch24h
        if gap < min_gap or p["corr"] < min_corr or c.ch24h > max_24h:
            continue
        if c.ch1h is not None and c.ch1h < -2.0:  # ما زالت تنزف
            continue
        if c.ch7d is not None and c.ch7d < max_7d_dump:  # منهارة
            continue
        out.append({"coin": c, "gap": gap, "corr": p["corr"], "beta": p["beta"], "vol": p["vol"]})
    out.sort(key=lambda x: x["gap"] * max(x["corr"], 0.0), reverse=True)
    return out


# ======================================================================
# targets
# ======================================================================
def swing_points(arr: list, w: int = 3, kind: str = "high") -> list:
    pts = []
    for i in range(w, len(arr) - w):
        seg = arr[i - w:i + w + 1]
        if (kind == "high" and arr[i] == max(seg)) or (kind == "low" and arr[i] == min(seg)):
            pts.append(arr[i])
    return pts


def cluster_levels(levels: list, tol: float = 0.012) -> list:
    out: list = []
    for v in sorted(levels):
        if out and abs(v / out[-1]["p"] - 1.0) <= tol:
            c = out[-1]
            c["p"] = (c["p"] * c["n"] + v) / (c["n"] + 1)
            c["n"] += 1
        else:
            out.append({"p": v, "n": 1})
    return out


def resistance_levels(price: float, spark: list, w: int = 3) -> list:
    """مقاومات فوق السعر من قمم 7 أيام، الأقرب أولاً."""
    if len(spark) < 2 * w + 3:
        return []
    highs = swing_points(spark, w, "high") + [max(spark)]
    return cluster_levels([h for h in highs if h > price * 1.01])


def support_levels(price: float, spark: list, w: int = 3) -> list:
    """دعوم تحت السعر، الأقرب (الأعلى) أولاً."""
    if len(spark) < 2 * w + 3:
        return []
    lows = swing_points(spark, w, "low") + [min(spark)]
    return sorted(cluster_levels([x for x in lows if x < price * 0.985]), key=lambda c: -c["p"])


def book_walls(levels: list, price: float, side: str, min_usd: float, band_pct: float) -> list:
    """تجمعات أوامر ضخمة (جدران) داخل نطاق band_pct% من أول مستوى في التجمع."""
    groups, cur = [], None
    for p, q in levels:
        usd = p * q
        if cur and abs(p / cur["start"] - 1.0) * 100.0 <= band_pct:
            cur["usd"] += usd
            cur["wp"] += p * usd
        else:
            if cur:
                groups.append(cur)
            cur = {"start": p, "usd": usd, "wp": p * usd}
    if cur:
        groups.append(cur)
    out = []
    for g in groups:
        if g["usd"] < min_usd:
            continue
        wp = g["wp"] / g["usd"]
        dist = (wp / price - 1.0) * 100.0
        if (side == "ask" and dist >= 0.3) or (side == "bid" and dist <= -0.3):
            out.append({"price": wp, "usd": g["usd"], "dist_pct": dist})
    return out


def absorb_price(asks: list, flow_usd: float) -> Optional[float]:
    """السعر الذي يبلغه شراء بقيمة flow_usd عند استهلاك أوامر البيع الظاهرة. None إذا فاق التدفق عمق الدفتر."""
    cum = 0.0
    for p, q in asks:
        cum += p * q
        if cum >= flow_usd:
            return p
    return None


def dex_push_price(price: float, liq_usd: float, flow_usd: float) -> float:
    """أثر شراء على مجمع AMM بصيغة x*y=k: السعر ∝ (Q+Δ)²/Q² حيث Q نصف السيولة."""
    q = max(liq_usd / 2.0, 1.0)
    return price * ((q + flow_usd) / q) ** 2


def estimate_flow(whale_usd: float, volume_ref: float, share: float) -> float:
    return max(float(whale_usd or 0.0), share * float(volume_ref or 0.0))


def vwap_stats(rows: list) -> Optional[dict]:
    """VWAP يومي (آخر 24 ساعة) وأسبوعي (كل النافذة) مع الانحراف المعياري الموزون بالحجم. rows: [ts,o,h,l,c,qv,tbq]."""
    clean = [r for r in rows if r[5] and r[5] > 0 and r[2] and r[3] and r[4]]
    if len(clean) < 30:
        return None

    def calc(sub: list) -> tuple:
        w = sum(r[5] for r in sub)
        tp = [(r[2] + r[3] + r[4]) / 3.0 for r in sub]
        vw = sum(t * r[5] for t, r in zip(tp, sub)) / w
        return vw, math.sqrt(sum(r[5] * (t - vw) ** 2 for t, r in zip(tp, sub)) / w)

    v24, s24 = calc(clean[-24:])
    v7, s7 = calc(clean)
    return {"vw24": v24, "sd24": s24, "vw7": v7, "sd7": s7}


def cvd_stats(rows: list) -> Optional[dict]:
    """CVD وضغط المشتري الفاعل (Taker Buy) من شموع Binance Vision: (2×شراء فاعل − الحجم) / الحجم."""
    last = rows[-24:]
    use = [r for r in last if len(r) > 6 and r[6] is not None and r[5] and r[5] > 0]
    if len(use) < 12 or len(use) < 0.8 * len(last):
        return None

    def f(sub: list) -> tuple:
        qv = sum(r[5] for r in sub)
        return ((sum(2.0 * r[6] - r[5] for r in sub) / qv, sum(r[6] for r in sub) / qv) if qv > 0 else (0.0, 0.5))

    c6, t6 = f(use[-6:])
    c24, t24 = f(use)
    return {"cvd6": c6, "tbr6": t6, "cvd24": c24, "tbr24": t24}


def build_plan(price: float, spark: list, dv: float, gap_pct: Optional[float], flow_usd: float, book: Optional[dict],
               liq_usd: float, wall_usd: float, tcfg: dict, rcfg: dict, mfe: Optional[dict] = None,
               vw: Optional[dict] = None) -> dict:
    """أهداف متدرجة مبنية على: مقاومات 7 أيام، جدران البيع، سدّ فجوة القطاع، امتصاص السيولة،
    وإحصاءات تاريخية. الوقف تحت أقرب دعم أو جدار شراء ضمن حدود المخاطرة."""
    min_t1, cap = float(tcfg["min_t1_pct"]), float(tcfg["max_target_pct"])
    res = resistance_levels(price, spark)
    sup = support_levels(price, spark)
    walls_up = walls_dn = []
    asks = (book or {}).get("asks") or []
    bids = (book or {}).get("bids") or []
    if asks:
        walls_up = book_walls(asks, price, "ask", wall_usd, tcfg["wall_band_pct"])
        walls_dn = book_walls(bids, price, "bid", wall_usd, tcfg["wall_band_pct"])

    cands: list = []
    for r in res[:4]:
        cands.append((r["p"] * 0.995, f"مقاومة 7 أيام (لُمست {r['n']}×)"))
    for w in walls_up[:3]:
        cands.append((w["price"] * 0.995, f"قبل جدار بيع {fmt_usd(w['usd'])}"))
    if gap_pct and gap_pct >= min_t1:
        cands.append((price * (1 + gap_pct / 100.0), "سدّ فجوة القطاع/الشبكة"))
    if flow_usd > 0:
        if asks:
            ap = absorb_price(asks, flow_usd)
            if ap:
                cands.append((ap, f"امتصاص تدفق ≈{fmt_usd(flow_usd)} لأوامر البيع"))
            elif liq_usd:
                cands.append((dex_push_price(price, liq_usd, flow_usd), f"تدفق ≈{fmt_usd(flow_usd)} يفوق عمق الدفتر"))
            else:
                cands.append((asks[-1][0] * 1.02, f"تدفق ≈{fmt_usd(flow_usd)} يفوق عمق الدفتر"))
        elif liq_usd:
            cands.append((dex_push_price(price, liq_usd, flow_usd), f"أثر تدفق ≈{fmt_usd(flow_usd)} على مجمع السيولة"))
    if mfe and mfe.get("p75"):
        cands.append((price * (1 + mfe["p75"] / 100.0), "ثلاثة أرباع الحالات المشابهة بلغته تاريخياً"))
    if vw:
        cands.append((vw["vw24"] + 2.0 * vw["sd24"], "VWAP يومي +2σ"))
        cands.append((vw["vw7"] + 2.0 * vw["sd7"], "VWAP أسبوعي +2σ"))
    cands.append((price * (1 + 1.5 * dv / 100.0), "تذبذب العملة اليومي"))

    # أول جدار بيع لا يستطيع التدفق ابتلاعه = سقف واقعي
    ceiling = None
    for w in sorted(walls_up, key=lambda x: x["price"]):
        if w["usd"] > flow_usd * 0.8:
            ceiling = w
            break
    pool = []
    for tp, basis in cands:
        pct = (tp / price - 1.0) * 100.0
        if pct < min_t1 or pct > cap:
            continue
        if ceiling and tp > ceiling["price"] * 0.997:
            continue
        pool.append((tp, basis))
    if ceiling and (ceiling["price"] * 0.995 / price - 1.0) * 100.0 >= min_t1:
        pool.append((ceiling["price"] * 0.995, f"سقف واقعي: جدار بيع {fmt_usd(ceiling['usd'])} لا يبتلعه التدفق"))
    pool.sort(key=lambda x: x[0])
    targets: list = []
    for tp, basis in pool:
        if targets and (tp / targets[-1]["price"] - 1.0) * 100.0 < 3.0:
            continue
        targets.append({"price": tp, "basis": basis})
        if len(targets) == 4:
            break
    if not targets:
        step = max(min_t1, dv)
        targets = [{"price": price * (1 + step / 100.0), "basis": "تذبذب العملة اليومي"}]
    while len(targets) < 2:
        nxt = targets[-1]["price"] * 1.06
        if ceiling and nxt > ceiling["price"] * 0.997:
            break
        targets.append({"price": nxt, "basis": "امتداد تدريجي"})
    for i, t in enumerate(targets, 1):
        t["k"] = i
        t["pct"] = (t["price"] / price - 1.0) * 100.0

    # الوقف: تحت أقرب دعم هيكلي ضمن الحدود، وإلا حسب التذبذب
    smin, smax = float(rcfg["stop_min"]), float(rcfg["stop_max"])
    stop_p, stop_basis = None, ""
    struct = [(s["p"] * 0.997, "تحت دعم 7 أيام") for s in sup[:3]]
    if vw:
        struct += [(vw["vw24"] - 1.0 * vw["sd24"], "تحت VWAP يومي −1σ"), (vw["vw7"] * 0.997, "تحت VWAP أسبوعي")]
    struct += [(w["price"] * 0.997, f"تحت جدار شراء {fmt_usd(w['usd'])}") for w in walls_dn[:2]]
    for sp, basis in sorted(struct, key=lambda x: -x[0]):
        pct = (1.0 - sp / price) * 100.0
        if smin <= pct <= smax:
            stop_p, stop_basis = sp, basis
            break
    if stop_p is None:
        pct = clip(float(tcfg["stop_atr_mult"]) * dv, smin, smax)
        stop_p, stop_basis = price * (1 - pct / 100.0), "حسب تذبذب العملة"
    stop_pct = (1.0 - stop_p / price) * 100.0
    return {"targets": targets, "stop": stop_p, "stop_pct": stop_pct, "stop_basis": stop_basis,
            "rr": [t["pct"] / stop_pct for t in targets], "walls_up": walls_up[:2], "walls_dn": walls_dn[:2],
            "ceiling": ceiling, "flow_usd": flow_usd, "has_book": bool(asks)}


# ======================================================================
# attention.py
# ======================================================================
class Attention:
    """زخم الانتباه: نسبة دوران السيولة (حجم/قيمة سوقية) الحالية إلى خط أساس يتعلّمه الرادار (EWMA).

    نسبة 4.0 تعني قفزة +300% فوق المعتاد. خط الأساس يحتاج ~ساعتين تشغيل ليصبح جاهزاً؛
    قبلها تعيد الدوال None ويتم تعويضها بمؤشر بديل.
    """

    def __init__(self, state_data: dict, cfg, now: float):
        self.b = state_data["baselines"]
        self.alpha = float(cfg.get("attention.alpha"))
        self.warm = int(cfg.get("attention.warmup_runs"))
        self.now = now

    def _obs(self, bucket: str, key: str, value: float, observe: bool = True):
        store = self.b.setdefault(bucket, {})
        rec = store.get(key)
        if not observe:  # بيانات من الكاش (غير جديدة): لا نحدّث خط الأساس، نعيد آخر نسبة محسوبة
            return rec.get("r") if rec else None
        if rec is None:
            store[key] = {"v": float(value), "n": 1, "ts": self.now}
            return None
        base = rec["v"]
        ratio = (value / base) if base > 0 else None
        capped = min(value, base * 2.0) if base > 0 else value  # لا نسمح للطفرة بإفساد خط الأساس
        rec["v"] = base * (1 - self.alpha) + capped * self.alpha
        rec["n"] += 1
        rec["ts"] = self.now
        rec["r"] = ratio if rec["n"] > self.warm else None
        return rec["r"]

    def sector(self, key: str, turnover: float, observe: bool = True, x: bool = False):
        if turnover is None or turnover <= 0:
            return None
        return self._obs("xsector" if x else "sector", key, turnover, observe)

    def coin(self, coin, observe: bool = True):
        if coin.live and coin.xvol > 0 and coin.mcap > 0:  # حجم البورصة اللحظي: يتجدد كل تشغيلة
            return self._obs("xcoin", coin.id, coin.xvol / coin.mcap, True)
        if not coin.mcap or coin.mcap <= 0 or coin.volume <= 0:
            return None
        return self._obs("coin", coin.id, coin.volume / coin.mcap, observe)

    def prune(self, max_age_days: float = 7.0) -> None:
        for bucket in self.b.values():
            for k in [k for k, r in bucket.items() if self.now - r.get("ts", 0) > max_age_days * 86400]:
                del bucket[k]


# ======================================================================
# brain.py
# ======================================================================
PRIOR = {
    "sector": 0.13, "breadth": 0.05, "gap": 0.12, "corr": 0.07, "vol": 0.09, "attention": 0.07, "stable": 0.06,
    "whale": 0.11, "dex": 0.04, "momo": 0.03, "context": 0.03, "rotation": 0.05, "chain": 0.06, "rs": 0.04, "accum": 0.05,
}
NEUTRAL = 0.3  # قيمة تعويضية لميزة غير متاحة داخل النموذج المتعلَّم


def _sigmoid(z: float) -> float:
    z = max(-30.0, min(30.0, z))
    return 1.0 / (1.0 + math.exp(-z))


class Brain:
    def __init__(self, cfg, state_data: dict):
        self.cfg = cfg
        self.state = state_data
        self.lc = cfg.get("learning")
        if not state_data.get("model"):
            state_data["model"] = {
                "theta": {k: 6.0 * PRIOR[k] for k in FEATURES},
                "theta0": {k: 6.0 * PRIOR[k] for k in FEATURES},
                "bias": -3.0, "bias0": -3.0, "n": 0,
            }
        self.m = state_data["model"]
        for k in FEATURES:  # ترحيل نماذج محفوظة من إصدارات أقدم
            self.m["theta"].setdefault(k, 6.0 * PRIOR[k])
            self.m["theta0"].setdefault(k, 6.0 * PRIOR[k])

    # ---- تسجيل أولي بالأوزان اليدوية: المصادر غير المتاحة تُخصم نصف وزنها فقط
    def prior(self, f: dict) -> float:
        num = avail = missing = 0.0
        for k, w in PRIOR.items():
            v = f.get(k)
            if v is None:
                missing += w
            else:
                num += w * clip(v)
                avail += w
        den = avail + 0.5 * missing
        return num / den if den > 0 else 0.0

    def _x(self, f: dict) -> dict:
        return {k: (clip(f[k]) if f.get(k) is not None else NEUTRAL) for k in FEATURES}

    def model_p(self, f: dict) -> float:
        x = self._x(f)
        return _sigmoid(self.m["bias"] + sum(self.m["theta"][k] * x[k] for k in FEATURES))

    def alpha(self) -> float:
        n = int(self.m["n"])
        if n < int(self.lc["min_samples"]):
            return 0.0
        return min(float(self.lc["max_alpha"]), n / (n + float(self.lc["alpha_k"])))

    def score(self, f: dict) -> float:
        a = self.alpha()
        p = self.prior(f)
        if a > 0:
            p = (1 - a) * p + a * self.model_p(f)
        return 100.0 * p

    # ---- التعلّم
    def learn(self, samples: list, weight: float = 1.0) -> int:
        """samples = [(features, y)] حيث y=1 نجاح و0 فشل. weight < 1 لعينات الظل (مرشحون لم تُفتح صفقاتهم)."""
        if not samples:
            return 0
        lr, l2 = float(self.lc["lr"]) * weight, float(self.lc["l2"])
        for _ in range(3):
            for f, y in samples:
                x = self._x(f)
                g = self.model_p(f) - float(y)
                for k in FEATURES:
                    reg = l2 * (self.m["theta"][k] - self.m["theta0"][k])  # شدّ نحو الأوزان الأولية
                    self.m["theta"][k] = max(-10.0, min(10.0, self.m["theta"][k] - lr * (g * x[k] + reg)))
                self.m["bias"] = max(-10.0, min(10.0, self.m["bias"] - lr * g))
        self.m["n"] += len(samples) * weight
        return len(samples)

    # ---- حد أدنى متكيّف مع نسبة النجاح الأخيرة
    def threshold(self) -> float:
        base = float(self.cfg.get("run.min_score"))
        recent = self.state["closed"][-int(self.lc["win_window"]):]
        if len(recent) < 10:
            return base
        wr = sum(1 for c in recent if c.get("y") == 1) / len(recent)
        if wr < 0.35:
            return base + min(10.0, (0.35 - wr) * 40.0)
        if wr > 0.60:
            return max(base - 5.0, base - (wr - 0.60) * 20.0)
        return base

    def win_rate(self, kind: str | None = None):
        rows = [c for c in self.state["closed"] if kind is None or kind in c.get("kinds", [])]
        if not rows:
            return None, 0
        return sum(1 for c in rows if c.get("y") == 1) / len(rows), len(rows)


# ======================================================================
# notifier
# ======================================================================
KIND_LABEL = {
    "whale": "🐋 تجميع حيتان",
    "bridge": "🌉 تدفق سيولة للشبكة",
    "waterfall": "🌊 شلال سيولة بيئي",
    "sector": "🔁 تدوير قطاعي",
    "chainsector": "🏗 تدفق فئة داخل شبكة",
    "rotation": "🔭 انتقال سيولة متوقع",
    "hl": "🐋 حيتان Hyperliquid",
}
KIND_ORDER = ["whale", "hl", "bridge", "waterfall", "chainsector", "rotation", "sector"]
NUM = ["①", "②", "③", "④", "⑤"]
LINE = "━━━━━━━━━━━━━━━━━━"


def fmt_price(p: float) -> str:
    if p >= 100:
        return f"{p:,.2f}"
    if p >= 1:
        return f"{p:.4f}"
    if p >= 0.01:
        return f"{p:.5f}"
    return f"{p:.8f}".rstrip("0")


def fmt_usd(x: float) -> str:
    if x >= 1e9:
        return f"${x / 1e9:.2f}B"
    if x >= 1e6:
        return f"${x / 1e6:.1f}M"
    if x >= 1e3:
        return f"${x / 1e3:.0f}K"
    return f"${x:.0f}"


def fmt_pct(x: Optional[float]) -> str:
    return "—" if x is None else f"{x:+.1f}%"


def now_label(tz_name: str) -> str:
    try:
        from zoneinfo import ZoneInfo
        return datetime.now(ZoneInfo(tz_name)).strftime("%H:%M")
    except Exception:
        return datetime.now(timezone.utc).strftime("%H:%M UTC")


def primary_kind(kinds) -> str:
    for k in KIND_ORDER:
        if k in kinds:
            return k
    return "sector"


def bar(score: float) -> str:
    n = max(0, min(10, round(score / 10.0)))
    return "▰" * n + "▱" * (10 - n)


def confidence_label(features: dict) -> str:
    n = sum(1 for k in ("whale", "stable", "dex", "attention", "vol", "context") if (features.get(k) or 0) >= 0.5)
    return "عالية" if n >= 3 else ("متوسطة" if n >= 2 else "منخفضة")


def format_signal(cand, score: float, plan: dict, tz: str, extra: Optional[dict] = None) -> str:
    extra = extra or {}
    c = cand.coin
    e = html.escape
    kinds = " · ".join(KIND_LABEL[k] for k in KIND_ORDER if k in cand.kinds) or KIND_LABEL["sector"]
    reasons = [t for _, t in sorted(cand.reasons, key=lambda r: r[0])][:5]
    L = [f"🟢 <b>إشارة شراء</b> · <b>#{e(c.symbol)}</b>  <i>{e(c.name)}</i>", LINE,
         f"🏷 <b>النوع:</b> {kinds}",
         f"🧭 <b>القطاع:</b> {e(' + '.join(cand.sectors[:2]) or '—')}",
         f"🔥 <b>القوة:</b> {bar(score)} <b>{score:.0f}/100</b>  ·  الثقة: <b>{confidence_label(cand.features)}</b>"]
    st = extra.get("state")
    if st:
        L.append(f"🧬 <b>الحالة:</b> {st} — {STATE_AR.get(st, '')}")
    g = extra.get("glob") or {}
    if g.get("score") is not None:
        arrow = {"ENTERING": "تدخل ↑", "EXITING": "تخرج ↓", "NEUTRAL": "محايدة"}.get(g.get("state"), "")
        L.append(f"🌍 <b>السيولة العالمية:</b> {g['score']:.0f}/100 ({arrow})")
    if extra.get("path"):
        L.append(f"🛤 <b>المسار:</b> {e(extra['path'])}")
    L += ["", "📌 <b>لماذا الآن؟</b>"]
    L += [f"{NUM[i]} {e(r)}" for i, r in enumerate(reasons)]
    dex = cand.meta.get("dex") or {}
    xr = extra.get("xratio")
    mk = [f"• السعر: <code>${fmt_price(c.price)}</code>  (1س {fmt_pct(c.ch1h)} · 24س {fmt_pct(c.ch24h)} · 7أ {fmt_pct(c.ch7d)})"]
    vol = c.xvol or c.volume
    mk.append(f"• القيمة السوقية: {fmt_usd(c.mcap) if c.mcap else '—'} · حجم 24س: {fmt_usd(vol)}"
              + (f" (×{xr:.1f} فوق المعتاد)" if xr else ""))
    if dex:
        tx = dex["buys_h1"] + dex["sells_h1"]
        mk.append(f"• سيولة DEX: {fmt_usd(dex['liq'])}" + (f" · ضغط الشراء {dex['buys_h1'] / tx * 100:.0f}% (1س)" if tx else ""))
    L += ["", "📊 <b>السوق</b>"] + mk
    ws = extra.get("whale_score")
    if ws and (ws["usd"] > 0 or ws["wallets"]):
        L.append(f"🐋 Whale Score: <b>{ws['score']:.0f}/100</b> ({ws['wallets']} محافظ · {fmt_usd(ws['usd'])})"
                 + (f" · صافي ذكي 24س {fmt_usd(extra['sm24'])}" if extra.get("sm24") else ""))
    q = extra.get("quality")
    if q:
        L.append(f"💧 جودة السيولة: <b>{q['score']:.0f}/100</b> — {e(' · '.join(q['notes'][:2]))}")
    m = extra.get("manip")
    if m and m["risk"] >= 20:
        L.append(f"⚠️ خطر تلاعب: <b>{m['risk']}/100</b> — {e(' · '.join(m['notes'][:2]) or 'مؤشرات ضعيفة')}")
    L += ["", "🎯 <b>الأهداف</b>  <i>(مبنية على المقاومات والسيولة)</i>"]
    for t in plan["targets"]:
        L.append(f"T{t['k']}  <code>${fmt_price(t['price'])}</code>  <b>{t['pct']:+.1f}%</b>  ← {e(t['basis'])}")
    L.append(f"🛑 <b>الوقف:</b> <code>${fmt_price(plan['stop'])}</code>  <b>−{plan['stop_pct']:.1f}%</b>  ← {e(plan['stop_basis'])}")
    L.append("⚖️ عائد/مخاطرة: " + " · ".join(f"T{t['k']} 1:{r:.1f}" for t, r in zip(plan["targets"], plan["rr"])))
    walls = []
    if plan["walls_up"]:
        w = plan["walls_up"][0]
        walls.append(f"🧱 جدار بيع ${fmt_price(w['price'])} (~{fmt_usd(w['usd'])}، {w['dist_pct']:+.1f}%)")
    if plan["walls_dn"]:
        w = plan["walls_dn"][0]
        walls.append(f"🛡 جدار شراء ${fmt_price(w['price'])} (~{fmt_usd(w['usd'])})")
    if walls:
        L.append(" · ".join(walls))
    if plan["flow_usd"]:
        L.append(f"💧 تدفق شراء مقدّر: {fmt_usd(plan['flow_usd'])}" + ("" if plan["has_book"] else " (بدون دفتر أوامر)"))
    at = extra.get("attrib")
    if at and (at["pos"] or at["neg"]):
        L += ["", "📐 <b>تفسير الدرجة</b>"]
        if at["pos"]:
            L.append("➕ " + " · ".join(f"{p:+.0f} {e(n)}" for n, p in at["pos"][:5]))
        if at["neg"]:
            L.append("➖ " + " · ".join(f"{p:+.0f} {e(n)}" for n, p in at["neg"][:4]))
    pr, bt = extra.get("prob"), extra.get("bt")
    if pr:
        L.append(f"📈 احتمال النجاح (T1 قبل الوقف): <b>≈{pr['p'] * 100:.0f}%</b> (من {pr['n']} صفقة مماثلة لك)")
    elif bt:
        L.append(f"📈 محاكاة القاعدة تاريخياً: نجاح {bt['win_rate'] * 100:.0f}% ({bt['n']} حالة) — الاحتمال الفعلي يُعايَر بعد 20 صفقة")
    hist = extra.get("history") or []
    if hist:
        L += ["", "📚 <b>تاريخياً</b>"] + [f"• {e(h)}" for h in hist[:3]]
    news = extra.get("news") or []
    if news:
        L += ["", "📰 <b>أخبار</b>"] + [f"• {e(n[:110])}" for n in news[:2]]
    if extra.get("llm"):
        L += ["", f"🤖 <b>المراجعة الذكية:</b> {e(extra['llm'])}"]
    foot = ["", f"⏱ {now_label(tz)}"]
    link = safe_url(cand.meta.get("url"))
    if link:
        foot[-1] += f" · <a href=\"{e(link, quote=True)}\">الرسم والسيولة</a>"
    foot.append("<i>⚠️ تقديرات إحصائية وليست نصيحة مالية — التزم بالوقف وأدر حجم المخاطرة.</i>")
    tail = "\n".join(foot)
    return safe_join(L, 3900 - len(tail) - 2) + "\n" + tail


STATE_EMO = {"DORMANT": "💤", "SEEDING": "🌱", "IGNITION": "🔥", "MARKUP": "🚀", "DISTRIBUTION": "🔻"}
LINE_S = "━━━━━━━━━━━━"


def _cut(t, n: int = 92) -> str:
    t = str(t)
    return t if len(t) <= n else t[: n - 1] + "…"


def format_signal_compact(cand, score: float, plan: dict, tz: str, extra: Optional[dict] = None) -> str:
    """تنبيه مختصر وأنيق بالعربية والإنجليزية: الفئة، منطقة الدخول، الأهداف، الوقف، ثم الأسباب والأرقام."""
    extra = extra or {}
    c, e = cand.coin, html.escape
    st = extra.get("state")
    tier = extra.get("tier", "A")
    tag = {"A": "🟢 STRONG · قوية", "B": "🟡 EARLY · مبكرة (نصف حجم)"}.get(tier, "🟢 SIGNAL")
    lo, hi = plan.get("entry", (c.price, c.price))
    L = [f"{tag}", f"<b>#{e(c.symbol)}</b> · {e(c.name[:24])}   🔥<b>{score:.0f}</b>", LINE_S,
         f"🧭 {e(cand.sectors[0] if cand.sectors else '—')}" + (f" · {STATE_EMO.get(st, '')} {STATE_AR.get(st, '')}" if st else ""),
         "",
         f"📍 <b>ENTRY · الدخول</b>  <code>${fmt_price(lo)}</code> – <code>${fmt_price(hi)}</code>",
         "🎯 <b>TARGETS · الأهداف</b>",
         "   " + " · ".join(f"T{t['k']} <code>${fmt_price(t['price'])}</code> <b>+{t['pct']:.0f}%</b>" for t in plan["targets"][:3]),
         f"🛑 <b>STOP · الوقف</b>  <code>${fmt_price(plan['stop'])}</code> <b>−{plan['stop_pct']:.1f}%</b>   ⚖️ " + " · ".join(f"1:{r:.1f}" for r in plan["rr"][:3]),
         "", "📌 <b>WHY · السبب</b>"]
    L += [f"• {e(_cut(t))}" for _, t in sorted(cand.reasons, key=lambda r: r[0])[:3]]
    mk = [f"24h {fmt_pct(c.ch24h)}"]
    if extra.get("xratio"):
        mk.append(f"Vol ×{extra['xratio']:.1f}")
    dex = cand.meta.get("dex")
    if dex:
        mk.append(f"Liq {fmt_usd(dex['liq'])}")
    ws = extra.get("whale_score")
    if ws and (ws["usd"] or ws["wallets"]):
        mk.append(f"🐋 {ws['score']:.0f}")
    if extra.get("quality"):
        mk.append(f"💧 {extra['quality']['score']:.0f}")
    if extra.get("manip") and extra["manip"]["risk"] >= 20:
        mk.append(f"⚠️ {extra['manip']['risk']}")
    L += ["", "📊 " + " · ".join(mk)]
    vw = extra.get("vwap")
    if vw:
        zz = extra.get("vw_z")
        L.append(f"〰️ VWAP 24h ${fmt_price(vw['vw24'])} · 7d ${fmt_price(vw['vw7'])}" + (f" · السعر {zz:+.1f}σ" if zz is not None else ""))
    cv = extra.get("cvd")
    if cv:
        L.append(f"📊 CVD 6h {cv['cvd6'] * 100:+.0f}% · مشترٍ فاعل {cv['tbr6'] * 100:.0f}%")
    if plan.get("entry_note"):
        L.append("⏳ " + plan["entry_note"])
    if extra.get("risk"):
        L.append(f"💼 <b>Risk · المخاطرة</b> {extra['risk']}% من المحفظة")
    walls = []
    if plan["walls_up"]:
        w = plan["walls_up"][0]
        walls.append(f"🧱 Sell wall ${fmt_price(w['price'])} (~{fmt_usd(w['usd'])})")
    if plan["walls_dn"]:
        w = plan["walls_dn"][0]
        walls.append(f"🛡 Buy wall ${fmt_price(w['price'])}")
    if walls:
        L.append(" · ".join(walls))
    if extra.get("evidence") and tier == "B":
        L.append("✔ " + e(" · ".join(extra["evidence"][:4])))
    at = extra.get("attrib")
    if at and (at["pos"] or at["neg"]):
        pos = " · ".join(f"{p:+.0f} {e(n)}" for n, p in at["pos"][:3])
        neg = " · ".join(f"{p:+.0f} {e(n)}" for n, p in at["neg"][:2])
        L.append("📐 " + pos + (f"  │  {neg}" if neg else ""))
    pr = extra.get("prob")
    if pr:
        L.append(f"📈 Win ≈{pr['p'] * 100:.0f}% ({pr['n']} similar)")
    if extra.get("llm"):
        L.append(f"🤖 {e(_cut(extra['llm'], 100))}")
    g = extra.get("glob") or {}
    foot = f"⏱ {now_label(tz)}"
    if g.get("score") is not None:
        foot = f"🌍 {g['score']:.0f}{ {'ENTERING': '↑', 'EXITING': '↓'}.get(g.get('state'), '') } · " + foot
    link = safe_url(cand.meta.get("url"))
    if link:
        foot += f" · <a href=\"{e(link, quote=True)}\">Chart</a>"
    tail = "\n".join(["", foot, "<i>⚠️ ليست نصيحة مالية — التزم بالوقف</i>"])
    return safe_join(L, 3900 - len(tail) - 2) + "\n" + tail


def _cut_words(t, n: int) -> str:
    """يقصّ عند حدود الكلمات حتى لا تنقطع الكلمة في منتصفها."""
    t = str(t)
    if len(t) <= n:
        return t
    return (t[:n].rsplit(" ", 1)[0] or t[:n]).rstrip(" —-·:(") + "…"


def format_signal_simple(cand, score: float, plan: dict, tz: str, extra: Optional[dict] = None) -> str:
    """رسالة صفقة بسيطة وواضحة: الدخول، الأهداف، الوقف، السبب."""
    extra = extra or {}
    c, e = cand.coin, html.escape
    tier = extra.get("tier", "A")
    lo, hi = plan.get("entry", (c.price, c.price))
    tag = "STRONG · قوية" if tier == "A" else "EARLY · دخول مبكر"
    reasons = [_cut_words(t, 90) for _, t in sorted(cand.reasons, key=lambda r: r[0])[:2]]
    L = [f"{'🟢' if tier == 'A' else '🟡'} <b>شراء #{e(c.symbol)}</b> · {e(c.name[:22])}  <i>{tag}</i>", LINE_S,
         f"📍 <b>الدخول</b>  <code>${fmt_price(lo)}</code> – <code>${fmt_price(hi)}</code>",
         "🎯 <b>الأهداف</b>  " + " · ".join(f"T{t['k']} <code>${fmt_price(t['price'])}</code> (+{t['pct']:.0f}%)" for t in plan["targets"][:3]),
         f"🛑 <b>الوقف</b>  <code>${fmt_price(plan['stop'])}</code> (−{plan['stop_pct']:.1f}%)"]
    if plan.get("entry_note"):
        L.append("⏳ " + plan["entry_note"])
    if reasons:
        L.append("💬 <b>السبب</b>")
        L += [f"• {e(x)}" for x in reasons]
    foot = "⚖️ " + " · ".join(f"1:{r:.1f}" for r in plan["rr"][:3])
    if extra.get("risk"):
        foot += f" · 💼 مخاطرة {extra['risk']}%" + (" (نصف حجم)" if tier == "B" else "")
    L += [foot, f"⏱ {now_label(tz)} · <i>ليست نصيحة مالية</i>"]
    return safe_join(L, 3900)


def format_mint(d1: float, rows: list, glob: dict, tz: str) -> str:
    L = ["💵 <b>ضخ سيولة دولارية جديد</b>", LINE, f"زاد المعروض من العملات المستقرة <b>{fmt_usd(d1)}</b> خلال 24 ساعة.",
         "", "📍 <b>أين استقر الدولار؟</b>"]
    tracked = 0.0
    for r in rows[:5]:
        tracked += r["usd"]
        pct = r.get("of_global")
        share = f"{pct * 100:.0f}% من الزيادة" if pct is not None else f"{r['share'] * 100:.0f}% من المتتبَّع"
        L.append(f"• {html.escape(str(r['chain']))}: +{fmt_usd(r['usd'])} ({share})")
    rest = d1 - tracked
    if rest > 0.05 * d1:
        L.append(f"• شبكات أخرى/غير متتبَّعة: +{fmt_usd(rest)}")
    if glob.get("score") is not None:
        L.append(f"\n🌍 السيولة العالمية: {glob['score']:.0f}/100")
    L += ["", f"⏱ {now_label(tz)}", "<i>إشارة مبكرة فقط: الشبكة التي تستقبل الدولار أولاً غالباً تتحرك أصولها لاحقاً. ليست توصية شراء.</i>"]
    return safe_join(L, 3900)


def safe_join(lines: list, limit: int) -> str:
    """يقصّ الرسالة عند حدود الأسطر فقط، حتى لا ينقطع وسم HTML فيرفضها تيليجرام."""
    out, size = [], 0
    for ln in lines:
        if size + len(ln) + 1 > limit:
            break
        out.append(ln)
        size += len(ln) + 1
    return "\n".join(out)


def safe_url(u) -> str:
    u = str(u or "")
    return u if u.startswith("https://") and len(u) < 400 else ""


def format_target_hit(pos: dict, t: dict, ret: float, stop_cur: float) -> str:
    return (f"🎯 <b>#{html.escape(pos['symbol'])}</b> حقق <b>T{t['k']}</b>  ({ret:+.1f}% من الدخول)\n"
            f"السعر الآن: <code>${fmt_price(pos['last'])}</code>\n"
            f"🛡 الوقف المتحرك: <code>${fmt_price(stop_cur)}</code>"
            + ("\n💡 فكّر بجني جزء من الربح وترك الباقي مع الوقف المتحرك." if t["k"] == 1 else ""))


def format_close(pos: dict, ret: float, reason: str, hours: float) -> str:
    icon = "✅" if pos["y"] == 1 else "❌"
    why = {"target": "تحققت كل الأهداف", "trail": "أُغلقت بالوقف المتحرك بربح", "stop": "ضُرب الوقف",
           "expired": "انتهت المهلة"}.get(reason, reason)
    return (f"{icon} <b>#{html.escape(pos['symbol'])}</b> — {why}\n"
            f"النتيجة: <b>{ret:+.1f}%</b> خلال {hours:.1f} ساعة · أعلى هدف: T{pos.get('hit', 0) or 0}"
            f" · دخول <code>${fmt_price(pos['entry'])}</code>")


def format_warning(sym: str, kind: str, lines: list, has_pos: bool, tz: str) -> str:
    title = {"dump": "تحذير تصريف محتمل", "climax": "ذروة صعود وانعكاس", "momentum": "ضعف الزخم",
             "cooling": "تبريد القطاع", "outflow": "خروج سيولة من الشبكة"}.get(kind, "تحذير")
    L = [f"🔴 <b>{title}</b> · <b>#{html.escape(sym)}</b>", LINE]
    L += [f"• {html.escape(x)}" for x in lines[:4]]
    L.append("")
    L.append("📍 <b>لديك صفقة مفتوحة عليها:</b> فكّر بجني الربح أو رفع الوقف." if has_pos
             else "👀 للمراقبة: تجنّب الدخول الجديد حتى يهدأ التصريف.")
    L.append(f"⏱ {now_label(tz)}")
    return "\n".join(L)


class Telegram:
    def __init__(self, http, token: str, chat_id: str):
        self.http = http
        self.url = f"https://api.telegram.org/bot{token}/sendMessage"
        self.chat_id = chat_id

    def send(self, text: str) -> bool:
        """يرسل HTML؛ وإن رفضه تيليجرام (وسم غير صالح) يعيد الإرسال نصاً عادياً حتى لا تضيع الإشارة."""
        payload = {"chat_id": self.chat_id, "text": text, "parse_mode": "HTML", "disable_web_page_preview": True}
        d = self.http.post_json(self.url, payload)
        if not (isinstance(d, dict) and d.get("ok")):
            plain = html.unescape(re.sub(r"<[^>]+>", "", text))
            d = self.http.post_json(self.url, {"chat_id": self.chat_id, "text": plain[:4000], "disable_web_page_preview": True})
        ok = bool(isinstance(d, dict) and d.get("ok"))
        if not ok:
            log.error("Telegram send failed")
        return ok


class ConsoleNotifier:
    """يُستخدم في الوضع التجريبي أو عند غياب بيانات تيليجرام: يطبع الرسالة في السجل."""

    def __init__(self):
        self.sent: list = []

    def send(self, text: str) -> bool:
        self.sent.append(text)
        print("\n----- [DRY-RUN] رسالة تيليجرام -----\n" + text + "\n------------------------------------")
        return True


# ======================================================================
# bots/sector_bot.py
# ======================================================================
def sector_analyze(sector_data: dict, cfg, att, fresh=None, know=None) -> tuple:
    """يعيد (stats لكل قطاع، قائمة مرشحين)."""
    sc = cfg.get("sector")
    stats: dict = {}
    cands: list = []
    for key, coins in sector_data.items():
        label = cfg.sectors[key].get("label", key)
        summ = group_summary(coins)
        prof = correlation_profile(coins)
        live = [c for c in coins if c.live and c.xvol > 0]
        if coins and len(live) / len(coins) >= 0.6:  # حجم البورصة اللحظي يتجدد كل تشغيلة
            xt = sum(c.xvol for c in live) / max(sum(c.mcap for c in live), 1.0)
            att_ratio = att.sector(f"sector:{key}", xt, observe=True, x=True)
        else:
            att_ratio = att.sector(f"sector:{key}", summ["turnover"], observe=(fresh is None or key in fresh))
        idx6, idx24 = prof["idx_6h"], prof["idx_24h"]
        ref = max(summ["median_24h"], idx24 if idx24 is not None else summ["median_24h"])
        heat = max(ref, 2.0 * idx6) if idx6 is not None else ref
        hot = heat >= sc["hot_heat"] and summ["breadth"] >= sc["min_breadth"]
        stats[key] = {"label": label, "heat": heat, "hot": hot, "att_ratio": att_ratio,
                      "avg_corr": prof["avg_corr"], "idx_6h": idx6, **summ}
        if hot and know is not None and know.followers(key):
            f0 = know.followers(key)[0]
            stats[key]["next"] = f0
            log.info("قطاع %s ساخن؛ تاريخياً تتبعه سيولة %s بعد ~%sس", key, f0["to"], f0["lag_h"])
        if not hot:
            continue
        laggards = find_laggards(coins, prof["per_coin"], ref, sc["laggard_gap"], sc["laggard_max_24h"],
                                   sc["min_corr"], sc["max_7d_dump"])
        for lg in laggards[:8]:
            coin = lg["coin"]
            cand = Candidate(coin=coin, kinds={"sector"}, sectors=[label], src={"src": "cg", "id": coin.id})
            cand.meta = {}
            rel = know.sector_rel(coin.symbol, key) if know is not None else None
            corr = lg["corr"] if not rel else 0.5 * lg["corr"] + 0.5 * max(rel["corr"], 0.0)  # مزج الحي بالتاريخي
            cand.features = {
                "sector": clip(heat / 12.0),
                "breadth": clip(summ["breadth"]),
                "gap": clip(lg["gap"] / 15.0),
                "corr": clip(corr),
                "momo": clip(max(coin.ch1h or 0.0, 0.0) / 3.0),
            }
            cand.reasons = [
                (3, f"🔥 قطاع {label} ساخن {heat:+.1f}% (اتساع {summ['breadth'] * 100:.0f}%) "
                    f"والعملة متأخرة {coin.ch24h:+.1f}%"),
                (7, f"🔗 ارتباط {lg['corr']:.2f} مع السلة ← احتمال لحاق"),
            ]
            if rel and rel.get("lag_h", 0) >= 1 and rel.get("lag_corr", 0) >= 0.2:
                cand.reasons.append((8, f"تاريخياً تلحق {label.split('·')[0].strip()} بعد ~{rel['lag_h']}س (ارتباط {rel['lag_corr']:.2f})"))
                cand.meta["history"] = [f"تلحق قطاعها عادةً بعد ~{rel['lag_h']} ساعة (ارتباط تاريخي {rel['lag_corr']:.2f})"]
            if att_ratio is not None and att_ratio >= 1.5:
                cand.reasons.append((4, f"📡 زخم انتباه القطاع {(att_ratio - 1) * 100:+.0f}% فوق المعتاد"))
            cand.meta = {"att_ratio": att_ratio, "daily_vol": lg["vol"], "sector_key": key, "gap_pct": lg["gap"],
                         "heat": heat, **({"history": cand.meta["history"]} if "history" in cand.meta else {})}
            cands.append(cand)
    return stats, cands


# ======================================================================
# bots/waterfall_bot.py
# ======================================================================
def _wf_n(x, default: float = -999.0) -> float:
    return default if x is None else x


def waterfall_detect(natives: dict, cfg, flows: dict, vr) -> list:
    """يحدد الشبكات التي انطلق شلالها. vr(coin) = نسبة حجم العملة إلى خط أساسها."""
    w = cfg.get("waterfall")
    out = []
    for key, eco in cfg.ecosystems.items():
        nid = eco.get("native_id") or eco.get("native")
        native = natives.get(nid) if nid else None
        flow = flows.get(norm_chain(eco.get("chain")))
        reasons: list = []
        strength = 0.0
        ratio = None
        if native is not None:
            ratio = vr(native)
            breakout = _wf_n(native.ch24h) >= w["native_24h"] or _wf_n(native.ch1h) >= w["native_1h"]
            vol_ok = ratio is None or ratio >= 1.15 or _wf_n(native.ch24h) >= 1.5 * w["native_24h"]
            if breakout and vol_ok:
                strength += max(_wf_n(native.ch24h, 0.0) / 10.0, _wf_n(native.ch1h, 0.0) / 4.0)
                if ratio:
                    strength += 0.3 * (ratio - 1.0)
                reasons.append(f"{native.symbol} {native.ch24h or 0:+.1f}% (24س) / {native.ch1h or 0:+.1f}% (1س)")
        if flow and flow.get("flag"):
            strength += 1.0 + (flow.get("score") or 0.0)
            reasons.append(f"تدفق مستقرات +${flow['d6_usd'] / 1e6:.0f}M إلى الشبكة خلال 6س")
        if reasons:
            out.append({"key": key, "eco": eco, "native": native, "native_ratio": ratio, "flow": flow,
                        "reasons": reasons, "strength": strength})
    out.sort(key=lambda t: t["strength"], reverse=True)
    return out[: int(w["max_triggers"])]


def waterfall_scan(trig: dict, coins: list, cfg, vr, know=None) -> list:
    """يفحص عملات النظام البيئي بحثاً عن الأصول المتأخرة (Lagging) أو "المستيقظة"."""
    w = cfg.get("waterfall")
    sc = cfg.get("sector")
    native = trig["native"]
    label = trig["eco"].get("label", trig["key"])
    coins = [c for c in coins if not (native is not None and c.id == native.id)]
    if len(coins) < 5:
        return []
    summ = group_summary(coins)
    prof = correlation_profile(coins)
    refs = [summ["median_24h"]]
    if prof["idx_24h"] is not None:
        refs.append(prof["idx_24h"])
    if native is not None and native.ch24h is not None:
        refs.append(0.6 * native.ch24h)
    ref = max(refs)
    flow_flag = bool(trig["flow"] and trig["flow"].get("flag"))

    picked: dict = {}
    for lg in find_laggards(coins, prof["per_coin"], ref, w["laggard_gap"], sc["laggard_max_24h"],
                              w["min_corr"], sc["max_7d_dump"])[:8]:
        picked[lg["coin"].id] = ("lag", lg["coin"], lg["gap"], lg["corr"], lg["vol"])
    if flow_flag:  # سيولة داخلة قبل الحركة: نبحث عن عملات بدأت تستيقظ
        for c in coins:
            if c.id in picked or c.ch24h is None or c.ch24h > sc["laggard_max_24h"]:
                continue
            r = vr(c)
            if r is not None and r >= 1.5 and (c.ch1h or 0.0) > 0.5:
                p = prof["per_coin"].get(c.id, {})
                picked[c.id] = ("wake", c, 0.0, max(p.get("corr", 0.4), 0.0), p.get("vol", 0.0))

    out = []
    for mode, coin, gap, corr, dvol in picked.values():
        cand = Candidate(coin=coin, kinds={"waterfall"}, sectors=[f"نظام {label}"],
                         src={"src": "cg", "id": coin.id})
        cand.features = {
            "sector": clip(max(ref, 0.0) / 12.0),
            "breadth": clip(summ["breadth"]),
            "gap": clip(gap / 15.0) if mode == "lag" else 0.3,
            "corr": clip(corr),
            "momo": clip(max(coin.ch1h or 0.0, 0.0) / 3.0),
        }
        head = " | ".join(trig["reasons"])
        tail = "لم تتحرك بعد" if mode == "lag" else "بدأت تستيقظ بحجم تداول مرتفع"
        cand.reasons = [(2, f"🌊 شلال {label}: {head} ← {coin.symbol} {tail} ({coin.ch24h:+.1f}%)")]
        cand.meta = {"att_ratio": trig["native_ratio"], "daily_vol": dvol, "chain": trig["eco"].get("chain"),
                     "eco_key": trig["key"], "gap_pct": gap if mode == "lag" else None, "heat": max(ref, 0.0)}
        er = know.eco(trig["key"]) if know is not None else None
        if er and er.get("events", 0) >= 3:
            cand.meta["history"] = [f"بعد اختراق عملة {label} الأم: متوسط حركة نظامها +{er['mean_fwd24_pct']:.1f}% خلال 24س "
                                    f"(قمته غالباً بعد ~{er['peak_h']}س، {er['events']} حالات)"]
        out.append(cand)
    return out


# ======================================================================
# bots/bridge_bot.py
# ======================================================================
"""بوت جسور العبور: يتتبع صافي تدفق العملات المستقرة (المعروض) إلى كل شبكة عبر الزمن.

ارتفاع المعروض المستقر على شبكة ما = سيولة دولارية تصل إليها (جسور/سك) قبل أن تتحول إلى شراء.
هذا تدفق مُجمَّع على مستوى الشبكة، وليس تتبعاً لمحفظة بعينها (المحافظ في whale_bot).
"""



def _bridge_at(hist: list, now: float, hours: float):
    """أقرب لقطة تاريخية لـ (الآن - hours) بشرط أن تكون كافية القِدم."""
    target = now - hours * 3600
    best = None
    for h in hist:
        if h[2] is None:
            continue
        if best is None or abs(h[0] - target) < abs(best[0] - target):
            best = h
    if best is None:
        return None
    if now - best[0] < hours * 3600 * 0.75 or abs(best[0] - target) > hours * 3600 * 0.35:
        return None
    return best


def _bridge_analyze(hist: list, now: float, cfg) -> dict:
    b = cfg.get("bridge")
    res = {"flag": False, "score": None, "d1_usd": None, "d6_usd": None, "pct6": None, "tvl_pct6": None}
    cur = next((h for h in reversed(hist) if h[2] is not None), None)
    if cur is None:
        return res
    r6 = _bridge_at(hist, now, 6)
    r1 = _bridge_at(hist, now, 1)
    if r1:
        res["d1_usd"] = cur[2] - r1[2]
    if r6 and r6[2] > 0:
        d6 = cur[2] - r6[2]
        pct6 = d6 / r6[2] * 100.0
        res.update(d6_usd=d6, pct6=pct6)
        if cur[1] is not None and r6[1]:
            res["tvl_pct6"] = (cur[1] / r6[1] - 1.0) * 100.0
        res["score"] = (0.5 * clip(d6 / 100e6) + 0.5 * clip(pct6 / 2.0)) if d6 > 0 else 0.0
        res["flag"] = d6 >= b["min_stable_inflow_usd_6h"] and pct6 >= b["min_stable_inflow_pct_6h"]
    return res


def bridge_update(state_data: dict, tvl: dict, stables: dict, now: float, cfg) -> dict:
    """يضيف لقطة جديدة للتاريخ ويعيد {chain_norm: flow}. نتتبع فقط شبكات ecosystems لتصغير الحالة."""
    chains = state_data.setdefault("chains", {})
    keep_s = float(cfg.get("bridge.history_hours")) * 3600
    tracked = {norm_chain(e.get("chain")) for e in cfg.ecosystems.values() if e.get("chain")}
    flows: dict = {}
    for name in tracked:
        if name not in tvl and name not in stables:
            continue
        rec = chains.setdefault(name, {"hist": []})
        rec["hist"].append([now, tvl.get(name), stables.get(name)])
        rec["hist"] = [h for h in rec["hist"] if now - h[0] <= keep_s][-400:]
        flows[name] = _bridge_analyze(rec["hist"], now, cfg)
    return flows


# ======================================================================
# bots/whale_bot.py
# ======================================================================
log = logging.getLogger("radar.whale")

EVM_ADDR = re.compile(r"^0x[0-9a-fA-F]{40}$")
SOL_ADDR = re.compile(r"^[1-9A-HJ-NP-Za-km-z]{32,44}$")


def valid_wallet(w: dict) -> bool:
    chain = str(w.get("chain", "")).lower()
    addr = str(w.get("address", ""))
    if chain == "solana":
        return bool(SOL_ADDR.match(addr))
    return chain in EVM_CHAIN_IDS and bool(EVM_ADDR.match(addr))

SKIP_SYMBOLS = {
    "USDT", "USDC", "DAI", "WETH", "WBTC", "WBNB", "USDE", "FDUSD", "TUSD", "USDS", "PYUSD", "STETH",
    "WSTETH", "CBBTC", "WAVAX", "WMATIC", "USD1", "SOL", "WSOL", "BUSD", "USDD", "FRAX", "LUSD",
}


LABELS_PATH = ROOT / "labels.json"


def load_labels(path=LABELS_PATH) -> dict:
    """قوائم عناوين موسومة (منصات، صناع سوق، راوترات DEX) من labels.json. غيابها لا يوقف الأداة."""
    try:
        d = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        d = {}
    return {k: {str(a).lower(): str(n) for a, n in (d.get(k) or {}).items()} for k in ("cex", "mm", "router")}


LABELS = load_labels()


class WhaleBot:
    def __init__(self, cfg, xfer, sol, dex, state_data: dict, extra_wallets=None, wallet_mult: Optional[dict] = None,
                 labels: Optional[dict] = None):
        self.cfg = cfg
        self.w = cfg.get("whales")
        self.xfer = xfer
        self.sol = sol
        self.dex = dex
        self.state = state_data
        self._warned_chains: set = set()
        self.checked = 0
        self.failed: list = []
        wl = cfg.whales or {}
        lab = labels if labels is not None else LABELS
        self.exchanges = {str(a).lower() for a in (wl.get("exchanges") or {}).values()} | set(lab["cex"])
        self.routers = set(lab["router"])
        self.mm = set(lab["mm"])
        raw = [x for x in (wl.get("wallets") or []) if isinstance(x, dict) and x.get("address")] + list(extra_wallets or [])
        self.wallets = []
        mult = wallet_mult or {}
        for x in raw:
            if valid_wallet(x):
                m = mult.get(str(x.get("label")), 1.0)  # وزن متعلَّم من أداء المحفظة الفعلي
                self.wallets.append(dict(x, weight=min(1.0, float(x.get("weight", 1.0)) * m)) if m != 1.0 else x)
            else:
                log.warning("محفظة بعنوان/شبكة غير صالحة تم تجاهلها: %s", x.get("label"))

    @property
    def enabled(self) -> bool:
        return bool(self.wallets)

    @property
    def can_check_flows(self) -> bool:
        return bool(self.xfer and self.exchanges and self.w.get("token_flow_check", True))

    # ------------------------------------------------------------------ المحافظ
    def scan_wallets(self, now: float) -> list:
        events: list = []
        for wal in self.wallets[: int(self.w["max_wallets"])]:
            try:
                chain = str(wal.get("chain", "")).lower()
                if chain == "solana" and self.sol:
                    events += self._scan_sol(wal)
                elif chain in EVM_CHAIN_IDS and self.xfer and self.xfer.supports(chain):
                    events += self._scan_evm(wal, chain, now)
                elif chain in EVM_CHAIN_IDS and chain not in self._warned_chains:
                    self._warned_chains.add(chain)
                    log.warning("شبكة %s غير مدعومة مجاناً: تم تجاهل محافظها", chain)
                    self.failed.append(f"{wal.get('label')}@{chain}")
            except Exception as exc:  # محفظة واحدة لا يجب أن تُسقط التشغيلة
                log.warning("wallet scan failed (%s): %s", wal.get("label"), exc)
        return events

    def _scan_evm(self, wal: dict, chain: str, now: float) -> list:
        """يميّز الشراء الفعلي (مبادلة عبر مجمع/راوتر/دفع مستقرة في المعاملة نفسها) عن التحويل الداخلي،
        ويستبعد تجميع صناع السوق (تبقى إيداعاتهم في المنصات كإنذار تصريف)."""
        addr = str(wal["address"]).lower()
        role = str(wal.get("role") or ("mm" if addr in self.mm else "whale")).lower()
        rec = self.state["wallets"]["evm"].setdefault(
            f"{chain}:{addr}", {"last_ts": now - self.w["first_run_lookback_min"] * 60})
        txs = self.xfer.wallet(chain, addr, rec["last_ts"], now)
        if txs is None:
            self.failed.append(f"{wal.get('label', addr[:8])}@{chain}")
            return []
        self.checked += 1
        last = rec["last_ts"]
        newest = last
        quote_out: set = set()
        agg: dict = {}
        for t in txs:
            try:
                ts = int(t["timeStamp"])
            except (KeyError, TypeError, ValueError):
                continue
            if ts <= last:
                continue
            newest = max(newest, ts)
            sym = str(t.get("tokenSymbol", "")).upper()
            frm, to = str(t.get("from", "")).lower(), str(t.get("to", "")).lower()
            h = str(t.get("hash", "")).lower()
            if sym in SKIP_SYMBOLS:
                if frm == addr and h:
                    quote_out.add(h)  # دفع بعملة مقابلة في هذه المعاملة = مؤشر مبادلة
                continue
            try:
                amt = int(t["value"]) / (10 ** int(t.get("tokenDecimal") or 0))
            except (KeyError, TypeError, ValueError):
                continue
            a = agg.setdefault(str(t.get("contractAddress", "")).lower(), {"ins": [], "outs": []})
            if to == addr:
                a["ins"].append((amt, frm, h))
            elif frm == addr:
                a["outs"].append((amt, to, h))
        rec["last_ts"] = newest
        if not agg:
            return []
        info = best_by_address(self.dex.tokens(chain, list(agg)[:30]))
        events, thr, w0 = [], self.w["min_usd"], float(wal.get("weight", 1.0))
        for c, a in agg.items():
            i = info.get(c)
            if not i or i["liq"] < self.w["min_liquidity"] or i["symbol"] in SKIP_SYMBOLS:
                continue
            p, pair = i["price"], i.get("pair") or ""

            def swapish(frm: str, h: str) -> bool:
                return h in quote_out or frm in self.routers or (bool(pair) and frm == pair)

            ex_out = sum(x for x, f, _ in a["ins"] if f in self.exchanges)
            buy = sum(x for x, f, h in a["ins"] if f not in self.exchanges and swapish(f, h))
            ex_in = sum(x for x, t_, _ in a["outs"] if t_ in self.exchanges)
            sold = sum(x for x, t_, _ in a["outs"] if t_ not in self.exchanges and (t_ == pair or t_ in self.routers))
            kind, usd, via = None, 0.0, ""
            if ex_in * p >= thr:
                kind, usd, via = "exchange_inflow", ex_in * p, "cex"
            elif role != "mm" and ex_out * p >= thr:
                kind, usd, via = "exchange_outflow", ex_out * p, "cex"
            elif role != "mm" and (buy - sold) * p >= thr:
                kind, usd, via = "accumulation", (buy - sold) * p, "swap"
            if kind:
                events.append({"chain": chain, "addr": c, "symbol": i["symbol"], "name": i["name"], "kind": kind, "usd": usd,
                               "wallet": wal.get("label", addr[:8]), "info": i, "weight": w0, "via": via, "role": role})
        return events

    def _scan_sol(self, wal: dict) -> list:
        """سولانا: زيادة الرصيد تُعدّ شراءً مؤكداً فقط إذا نقص رصيد المستقرات (USDC/USDT) بما يقابلها؛ وإلا يُخفَّض وزنها."""
        owner = str(wal["address"])
        role = str(wal.get("role") or "whale").lower()
        rec = self.state["wallets"]["sol"].setdefault(owner, {"bal": None})
        bal = self.sol.token_balances(owner)
        if bal is None:
            self.failed.append(f"{wal.get('label', owner[:6])}@solana")
            return []
        self.checked += 1
        prev = rec["bal"]
        rec["bal"] = bal
        if prev is None or role == "mm":  # أول تشغيلة: لقطة أساس فقط
            return []
        inc = {m: v - prev.get(m, 0.0) for m, v in bal.items() if v - prev.get(m, 0.0) > 0 and m not in SOL_STABLES}
        if not inc:
            return []
        info = best_by_address(self.dex.tokens("solana", list(inc)[:30]))
        events = []
        for mint, delta in inc.items():
            i = info.get(mint.lower())
            if not i or i["liq"] < self.w["min_liquidity"] or i["symbol"] in SKIP_SYMBOLS:
                continue
            usd = delta * i["price"]
            if usd >= self.w["min_usd"]:
                events.append({"chain": "solana", "addr": mint.lower(), "symbol": i["symbol"], "name": i["name"],
                               "kind": "accumulation", "usd": usd, "wallet": wal.get("label", owner[:6]), "info": i,
                               "weight": float(wal.get("weight", 1.0)), "via": "swap", "role": role})
        if events:
            spent = sum(prev.get(m, 0.0) - bal.get(m, 0.0) for m in SOL_STABLES)  # دولار صُرف
            total = sum(e["usd"] for e in events)
            if spent < 0.4 * total:  # لا دليل على الدفع بمستقرات: ربما تحويل أو دفع بـ SOL
                for e in events:
                    e["weight"] *= 0.3
                    e["via"] = "unconfirmed"
        return events

    # ------------------------------------------------------ تدفق المنصات لعقد عملة
    def token_exchange_flow(self, chain: str, contract: str, price: float, now: float,
                            window_min: int = 90) -> Optional[dict]:
        if not self.can_check_flows or not self.xfer.supports(chain):
            return None
        txs = self.xfer.contract(chain, contract)
        if txs is None:
            return None
        since = now - window_min * 60
        out = inn = 0.0
        for t in txs:
            try:
                if int(t["timeStamp"]) < since:
                    continue
                amt = int(t["value"]) / (10 ** int(t.get("tokenDecimal") or 0))
            except (KeyError, TypeError, ValueError):
                continue
            if str(t.get("from", "")).lower() in self.exchanges:
                out += amt
            if str(t.get("to", "")).lower() in self.exchanges:
                inn += amt
        return {"out_usd": out * price, "in_usd": inn * price}


# ======================================================================
# rotation
# ======================================================================
STAGE_LABEL = {
    "quiet": "هادئ", "leaders": "① قيادة (الكبار يتحركون أولاً)", "broadening": "② اتساع (السيولة تنزل للمتوسطة)",
    "late": "③ متأخرة (الصغار تلحق والكبار تتعب)", "cooling": "④ تبريد (السيولة تخرج)", "running": "جارٍ",
}


def _med(vals: list) -> Optional[float]:
    v = [x for x in vals if x is not None]
    return float(np.median(v)) if v else None


def tercile_stats(coins: list) -> dict:
    """ثلاثة مستويات حسب القيمة السوقية: كبار/متوسطة/صغار. يكشف أين تقف السيولة داخل القطاع."""
    cs = sorted((c for c in coins if c.mcap > 0), key=lambda c: -c.mcap)
    n = len(cs)
    if n < 6:
        return {}
    k = n // 3
    parts = {"large": cs[:k], "mid": cs[k:n - k], "small": cs[n - k:]}
    out = {}
    for name, g in parts.items():
        out[f"{name}24"] = _med([c.ch24h for c in g])
        out[f"{name}1"] = _med([c.ch1h for c in g])
    return out


def wave_stage(st: dict, hist: list) -> str:
    """مرحلة موجة القطاع: leaders → broadening → late → cooling (تدفق السيولة من الكبار إلى الصغار ثم خروجها)."""
    heat, br = st["heat"], st["breadth"]
    peak = max([h[1] for h in hist[-24:]] + [heat])
    if peak >= 5.0 and heat < 0.5 * peak and br < 0.5:
        return "cooling"
    if heat < 2.0 and peak < 4.0:
        return "quiet"
    L, M, S = st.get("large24"), st.get("mid24"), st.get("small24")
    if None in (L, M, S):
        return "running" if heat >= 3.0 and br >= 0.55 else "quiet"
    if L >= 3.0 and M < 2.0 and S < 2.0:
        return "leaders"
    if L >= 2.0 and M >= 2.0 and S < M - 1.0:
        return "broadening"
    l1 = st.get("large1")
    if S >= 3.0 and br >= 0.65 and l1 is not None and l1 < 0:
        return "late"
    return "running" if heat >= 3.0 and br >= 0.55 else "quiet"


def rotation_annotate(stats: dict, sector_data: dict, state_data: dict, now: float) -> None:
    """يضيف المراحل ويحدّث تاريخ القطاعات (لقطة كل ~30 دقيقة، آخر 36 ساعة)."""
    sh = state_data.setdefault("sh", {})
    for key, st in stats.items():
        st.update(tercile_stats(sector_data.get(key, [])))
        hist = sh.setdefault(key, [])
        st["stage"] = wave_stage(st, hist)
        if not hist or now - hist[-1][0] >= 1500:
            hist.append([now, round(st["heat"], 2), round(st["breadth"], 3), st.get("large24"), st.get("mid24"),
                         st.get("small24")])
            sh[key] = hist[-72:]
        st["hot_since_h"] = None
        for h in hist:  # منذ متى القطاع ساخن؟
            if h[1] >= 4.0:
                st["hot_since_h"] = (now - h[0]) / 3600.0
                break
    for k in [k for k in sh if k not in stats and not sh[k]]:
        del sh[k]


def rotation_forecast(stats: dict, know, cfg, now: float, native_hot: Optional[list] = None) -> list:
    """يتوقع القطاعات التي ستصلها السيولة قبل أن تتحرك.

    القائد قد يكون قطاعاً ساخناً أو عملة أم (ETH/SOL...) اخترقت. العلاقات من محرك Lead-Lag التاريخي
    (وقت التقدّم، نسبة الإصابة، الثقة) وإن غابت يُستخدم ترتيب افتراضي عام بثقة مخفّضة.
    """
    rc = cfg.get("rotation")
    if not rc["enabled"]:
        return []
    hot_heat = float(cfg.get("sector.hot_heat"))
    prior = {}
    for a, b in rc.get("prior_pairs") or []:
        prior.setdefault(a, []).append({"to": b, "lag_h": rc["prior_lag_h"], "strength": clip(rc["prior_corr"] / 0.35),
                                        "hit": None, "n": None, "excess": None, "src": "prior"})
    sources = []
    for a, sa in stats.items():
        if sa.get("stage") in ("leaders", "broadening", "late", "running") and sa["heat"] >= rc["min_source_heat"]:
            sources.append((a, sa, know.links(a) or prior.get(a, [])))
    for nh in native_hot or []:
        links = know.links("native:" + nh["sym"])
        if links:
            sources.append(("native:" + nh["sym"], {"heat": nh["ch24"], "stage": "running", "hot_since_h": None}, links))
    out: dict = {}
    for a, sa, links in sources:
        for lk in links:
            b = lk["to"]
            sb = stats.get(b)
            if not sb or sb.get("stage") not in ("quiet",) or sb["heat"] >= hot_heat:
                continue
            lag = float(lk["lag_h"])
            since = sa.get("hot_since_h")
            in_window = since is None or (rc["window_low"] * lag <= since <= rc["window_high"] * lag + 6.0)
            stage_w = {"leaders": 0.6, "broadening": 1.0, "late": 0.9, "running": 0.7}[sa["stage"]]
            conf = clip(sa["heat"] / 10.0) * lk["strength"] * stage_w * (1.0 if in_window else 0.55)
            if lk["src"] == "prior":
                conf *= 0.6  # افتراض عام أضعف من معرفة تاريخية
            cur = out.get(b)
            if cur is None or conf > cur["conf"]:
                out[b] = {"to": b, "from": a, "lag_h": lag, "corr": round(lk["strength"] * 0.35, 3), "src": lk["src"],
                          "conf": conf, "stage": sa["stage"], "from_heat": sa["heat"], "since_h": since,
                          "in_window": in_window, "hit": lk.get("hit"), "n": lk.get("n"), "excess": lk.get("excess")}
    rows = sorted(out.values(), key=lambda r: -r["conf"])
    return [r for r in rows if r["conf"] >= rc["min_conf"]]


def rotation_early(coins: list, sector_stats: dict, vr, cfg, limit: int) -> list:
    """عملات القطاع المتوقع وصول السيولة إليه والتي بدأت تستيقظ قبل الباقي (حجم أعلى، قوة نسبية، لم ترتفع بعد)."""
    cap = float(cfg.get("sector.laggard_max_24h"))
    med = sector_stats.get("median_24h", 0.0)
    rows = []
    for c in coins:
        if c.ch24h is None or c.ch24h > cap or (c.ch1h is not None and c.ch1h < -1.5):
            continue
        r = vr(c)
        rs = c.ch24h - med
        score = (0.0 if r is None else clip((r - 1.0) / 2.0)) * 0.5 + clip(rs / 4.0 + 0.5) * 0.3 \
            + clip(max(c.ch1h or 0.0, 0.0) / 2.0) * 0.2
        rows.append((score, c, r))
    rows.sort(key=lambda x: -x[0])
    return rows[:limit]


def format_rotation(fc: dict, label_from: str, label_to: str, picks: list, tz: str) -> str:
    e = html.escape
    src = "تاريخي من الاختبار الرجعي" if fc["src"] == "history" else "افتراض عام (شغّل backtest لدقة أعلى)"
    lo, hi = max(1.0, fc["lag_h"] * 0.5), fc["lag_h"] * 2.0
    L = ["🔭 <b>توقّع انتقال السيولة</b>", LINE,
         f"من: <b>{e(label_from)}</b>  ({STAGE_LABEL.get(fc['stage'], fc['stage'])} · {fc['from_heat']:+.1f}%)",
         f"إلى: <b>{e(label_to)}</b>  (ما زال هادئاً)",
         f"⏳ النافذة المتوقعة: بعد ~{lo:.0f}–{hi:.0f} ساعة  ·  الثقة: <b>{fc['conf'] * 100:.0f}%</b>",
         f"📚 المصدر: {src} (ارتباط {fc['corr']:.2f})"]
    if fc.get("hit") is not None:
        L.append(f"🎯 نسبة الإصابة التاريخية: {fc['hit'] * 100:.0f}% ({fc['n']} حالة) · متوسط الصعود الزائد +{fc['excess']:.1f}%")
    if fc.get("since_h") is not None:
        L.append(f"🕒 القطاع المصدر ساخن منذ ~{fc['since_h']:.0f} ساعة" + ("" if fc["in_window"] else " (خارج النافذة المعتادة)"))
    if picks:
        L += ["", "👀 <b>عملات للمراقبة المبكرة:</b>"]
        for c, r in picks:
            L.append(f"• <b>#{e(c.symbol)}</b>  1س {fmt_pct(c.ch1h)} · 24س {fmt_pct(c.ch24h)}" + (f" · حجم ×{r:.1f}" if r else ""))
    L += ["", f"⏱ {now_label(tz)}", "<i>توقّع احتمالي مبني على أنماط تاريخية، وليس إشارة شراء. انتظر تأكيد الحجم والسيولة.</i>"]
    return safe_join(L, 3900)


# ======================================================================
# engines
# ======================================================================
STATES = ["DORMANT", "SEEDING", "IGNITION", "MARKUP", "DISTRIBUTION"]
STATE_AR = {"DORMANT": "خامل", "SEEDING": "زرع السيولة (تجميع)", "IGNITION": "اشتعال", "MARKUP": "صعود مكتمل",
            "DISTRIBUTION": "تصريف"}
FEATURE_AR = {"sector": "سخونة القطاع", "breadth": "اتساع الصعود", "gap": "فجوة اللحاق", "corr": "الارتباط",
              "vol": "حجم التداول", "attention": "زخم الانتباه", "stable": "تدفق المستقرات", "whale": "الحيتان",
              "dex": "ضغط DEX", "momo": "الزخم اللحظي", "context": "TVL/أخبار", "rotation": "انتقال السيولة",
              "chain": "قوة الشبكة", "rs": "القوة النسبية", "accum": "التجميع الصامت"}


class Macro:
    """بيانات مجانية بلا مفتاح: المستقرات، حجم DEX، الرسوم والإيرادات، التمويل والفائدة المفتوحة، نشاط المطورين."""

    LLAMA = "https://api.llama.fi"
    STABLE = "https://stablecoins.llama.fi"
    HL = "https://api.hyperliquid.xyz/info"

    def __init__(self, http, gh_token: Optional[str] = None):
        self.http = http
        self.gh = {"Authorization": f"Bearer {gh_token}", "Accept": "application/vnd.github+json"} if gh_token else {}

    def stable_summary(self) -> Optional[dict]:
        d = self.http.get_json(self.STABLE + "/stablecoins", params={"includePrices": "false"})
        assets = d.get("peggedAssets") if isinstance(d, dict) else None
        if not isinstance(assets, list):
            return None
        tot = {"now": 0.0, "d1": 0.0, "d7": 0.0, "d30": 0.0}
        for a in assets:
            if not isinstance(a, dict) or a.get("pegType") != "peggedUSD":
                continue
            for k, f in (("now", "circulating"), ("d1", "circulatingPrevDay"), ("d7", "circulatingPrevWeek"),
                         ("d30", "circulatingPrevMonth")):
                v = a.get(f)
                tot[k] += (to_float(v.get("peggedUSD")) or 0.0) if isinstance(v, dict) else 0.0
        return tot if tot["now"] > 0 and tot["d7"] > 0 else None

    def stable_chart(self, chain: str) -> Optional[dict]:
        d = self.http.get_json(f"{self.STABLE}/stablecoincharts/{chain}")
        if not isinstance(d, list) or len(d) < 9:
            return None
        pts = []
        for r in d[-40:]:
            try:
                v = to_float((r.get("totalCirculatingUSD") or r.get("totalCirculating") or {}).get("peggedUSD"))
                if v:
                    pts.append((int(float(r["date"])), v))
            except (AttributeError, KeyError, TypeError, ValueError):
                continue
        if len(pts) < 9:
            return None
        now_v, d1, d7 = pts[-1][1], pts[-2][1], pts[-8][1]
        return {"now": now_v, "d1_usd": now_v - d1, "d1_pct": (now_v / d1 - 1) * 100.0,
                "d7_usd": now_v - d7, "d7_pct": (now_v / d7 - 1) * 100.0}

    def _overview(self, kind: str, chain: Optional[str], revenue: bool = False) -> Optional[dict]:
        path = f"/overview/{kind}" + (f"/{chain}" if chain else "")
        params = {"excludeTotalDataChart": "true", "excludeTotalDataChartBreakdown": "true"}
        if revenue:
            params["dataType"] = "dailyRevenue"
        d = self.http.get_json(self.LLAMA + path, params=params)
        if not isinstance(d, dict):
            return None
        prots = []
        for p in d.get("protocols") or []:
            if isinstance(p, dict) and to_float(p.get("total24h")):
                prots.append({"cat": str(p.get("category") or ""), "t24": to_float(p.get("total24h")) or 0.0,
                              "c7": to_float(p.get("change_7d")), "c1": to_float(p.get("change_1d"))})
        t24 = to_float(d.get("total24h"))
        if t24 is None and prots:  # بعض الاستجابات بلا مجاميع علوية: نحسبها من البروتوكولات
            t24 = sum(p["t24"] for p in prots)
        if t24 is None:
            return None

        def agg(top_key: str, row_key: str) -> Optional[float]:
            top = to_float(d.get(top_key))
            if top is not None:
                return top
            rows = [p for p in prots if p[row_key] is not None]
            tw = sum(p["t24"] for p in rows)
            return (sum(p["t24"] * max(-80.0, min(300.0, p[row_key])) for p in rows) / tw) if tw > 0 else None

        return {"t24": t24, "c1": agg("change_1d", "c1"), "c7": agg("change_7d", "c7"), "prots": prots[:300]}

    def open_interest(self):
        """الفائدة المفتوحة لمنصات العقود الآجلة اللامركزية من DefiLlama (مجاني، لا يُحجب)."""
        return self._overview("open-interest", None)

    def dex(self, chain=None):
        return self._overview("dexs", chain)

    def fees(self, chain=None):
        return self._overview("fees", chain)

    def revenue(self, chain=None):
        return self._overview("fees", chain, revenue=True)

    def _derivs_hl(self) -> dict:
        d = self.http.post_json(self.HL, {"type": "metaAndAssetCtxs"}, quiet=True)
        out: dict = {}
        try:
            uni, ctxs = d[0]["universe"], d[1]
            for u, c in zip(uni, ctxs):
                mark, oi, fr = to_float(c.get("markPx")), to_float(c.get("openInterest")), to_float(c.get("funding"))
                if mark and oi is not None and fr is not None:
                    name = str(u["name"]).upper()
                    name = name[1:] if name.startswith("K") and len(name) > 3 else name  # kPEPE ← 1000×PEPE
                    out[name] = {"funding": fr * 24 * 365 * 100.0, "oi_usd": oi * mark, "mark": mark, "src": "hl"}
        except (TypeError, KeyError, IndexError, AttributeError):
            return {}
        return out

    def _okx_oi(self) -> dict:
        d = self.http.get_json("https://www.okx.com/api/v5/public/open-interest", params={"instType": "SWAP"}, quiet=True, retries=2)
        out: dict = {}
        for r in (d or {}).get("data", []) if isinstance(d, dict) else []:
            try:
                inst = str(r["instId"])
                v = to_float(r.get("oiUsd"))
                if inst.endswith("-USDT-SWAP") and v:
                    out[inst.split("-")[0].upper()] = {"oi_usd": v}
            except (KeyError, TypeError):
                continue
        return out

    def _gate_futures(self) -> dict:
        tk = self.http.get_json("https://api.gateio.ws/api/v4/futures/usdt/tickers", quiet=True, retries=2)
        ct = self.http.get_json("https://api.gateio.ws/api/v4/futures/usdt/contracts", quiet=True, retries=2)
        if not isinstance(tk, list) or not isinstance(ct, list):
            return {}
        mult = {str(c.get("name")): to_float(c.get("quanto_multiplier")) for c in ct if isinstance(c, dict)}
        out: dict = {}
        for t in tk:
            try:
                name = str(t["contract"])
                if not name.endswith("_USDT"):
                    continue
                mark, size, fr, m = to_float(t.get("mark_price")), to_float(t.get("total_size")), to_float(t.get("funding_rate")), mult.get(name)
                out[name[:-5].upper()] = {"funding": fr * 3 * 365 * 100.0 if fr is not None else None,
                                          "oi_usd": size * m * mark if size and m and mark else None, "mark": mark, "src": "gate"}
            except (KeyError, TypeError):
                continue
        return out

    def derivs(self) -> dict:
        """{الرمز: {funding (سنوي %)، oi_usd، mark، src}}: Hyperliquid أولاً ثم OKX (فائدة مفتوحة) وGate (تمويل). كلها بلا مفتاح."""
        out = self._derivs_hl()
        for sym, v in self._okx_oi().items():
            if sym not in out:
                out[sym] = {"funding": None, "oi_usd": v["oi_usd"], "mark": None, "src": "okx"}
        for sym, v in self._gate_futures().items():
            if sym not in out:
                out[sym] = v
            elif out[sym].get("funding") is None and v.get("funding") is not None:
                out[sym]["funding"] = v["funding"]
        return out

    def longshort(self, base: str) -> Optional[float]:
        """نسبة حسابات Long/Short على OKX (>1 = لونغ أكثر). None عند الفشل."""
        d = self.http.get_json("https://www.okx.com/api/v5/rubik/stat/contracts/long-short-account-ratio",
                               params={"ccy": base, "period": "1H"}, quiet=True, retries=1)
        try:
            return float(d["data"][0][1])
        except (TypeError, KeyError, IndexError, ValueError):
            return None

    def commits(self, repo: str) -> Optional[dict]:
        d = self.http.get_json(f"https://api.github.com/repos/{repo}/stats/commit_activity", headers=self.gh or None,
                               quiet=True)
        if not isinstance(d, list) or len(d) < 8:
            return None
        w = [int(x.get("total", 0)) for x in d if isinstance(x, dict)]
        last, prev = sum(w[-4:]), sum(w[-8:-4])
        return {"last4": last, "prev4": prev, "growth": (last / prev - 1.0) if prev else (1.0 if last else 0.0)}


def _wavg(parts: list):
    """متوسط موزون يتجاهل المكوّنات غير المتاحة. يعيد (النتيجة 0-100 أو None، وزن المتاح)."""
    num = den = 0.0
    for w, v, _ in parts:
        if v is not None:
            num += w * clip(v)
            den += w
    return (100.0 * num / den if den > 0 else None), den


def global_liquidity(inp: dict, hist: list, now: float) -> dict:
    """GLOBAL LIQUIDITY SCORE (0-100): هل السيولة تدخل سوق الكريبتو أم تخرج منه؟"""
    parts, notes = [], []
    ss = inp.get("stable")
    if ss:
        g7, g1 = (ss["now"] / ss["d7"] - 1) * 100.0, (ss["now"] / ss["d1"] - 1) * 100.0 if ss.get("d1") else 0.0
        parts += [(0.25, (g7 + 0.2) / 1.0, f"المعروض المستقر {g7:+.2f}% (7 أيام)"),
                  (0.08, (g1 + 0.05) / 0.25, f"المستقرات {g1:+.2f}% (24س)")]
    g = inp.get("glob") or {}
    old = None
    for h in hist:
        if abs((now - h["ts"]) - 7 * 86400) < 14 * 3600 and (old is None or abs(now - h["ts"] - 7 * 86400) < abs(now - old["ts"] - 7 * 86400)):
            old = h
    if g.get("mcap"):
        ch7 = (g["mcap"] / old["mcap"] - 1) * 100.0 if old and old.get("mcap") else None
        ch24 = g.get("mcap_ch24")
        v = [x for x in ((ch7 + 5) / 15 * 0.6 if ch7 is not None else None, (ch24 + 2) / 6 * 0.4 if ch24 is not None else None) if x is not None]
        if v:
            parts.append((0.20, sum(v) / (0.6 * (ch7 is not None) + 0.4 * (ch24 is not None)),
                          f"القيمة السوقية الكلية {ch24 or 0:+.1f}% (24س)" + (f" · {ch7:+.1f}% (7أ)" if ch7 is not None else "")))
        if g.get("btc_dom") is not None and old and old.get("dom") is not None:
            dd = g["btc_dom"] - old["dom"]
            parts.append((0.12, 0.5 - dd / 4.0, f"هيمنة BTC {g['btc_dom']:.1f}% ({dd:+.1f} نقطة/7أ)" + (" — صديقة للألتات" if dd < 0 else " — ضاغطة على الألتات")))
    dx = inp.get("dex")
    if dx and dx.get("c7") is not None:
        parts.append((0.15, (dx["c7"] + 10) / 40.0, f"حجم DEX {dx['c7']:+.0f}% (7أ)"))
    de = inp.get("derivs") or {}
    fl = [de[k]["funding"] for k in ("BTC", "ETH") if k in de and de[k].get("funding") is not None]
    if fl:
        f = sum(fl) / len(fl)
        v = f / 10.0 if f <= 30 else 1.0 - (f - 30.0) / 60.0
        parts.append((0.10, v if f > -20 else 0.0, f"التمويل السنوي BTC/ETH {f:+.0f}%" + (" (محموم)" if f > 60 else "")))
    oi = (sum(x["oi_usd"] for x in de.values() if x.get("oi_usd")) if de else 0.0) or (inp.get("oi_total") or 0.0)
    if oi and old and old.get("oi"):
        c = (oi / old["oi"] - 1) * 100.0
        parts.append((0.10, (c + 10) / 30.0, f"الفائدة المفتوحة {c:+.0f}% (7أ)" + (" — رافعة مرتفعة" if c > 25 else "")))
    score, den = _wavg(parts)
    if score is None or den < 0.3:
        return {"score": None, "state": "UNKNOWN", "notes": [], "oi": oi}
    state = "ENTERING" if score >= 62 else ("EXITING" if score <= 42 else "NEUTRAL")
    return {"score": score, "state": state, "notes": [t for _, v, t in parts if v is not None], "oi": oi,
            "coverage": den}


def chain_flow_score(d: dict) -> dict:
    """CHAIN FLOW SCORE (0-100) لكل شبكة من: المستقرات، TVL، حجم DEX، الرسوم، الإيرادات، المطورين، الجسور."""
    st = d.get("stable") or {}
    parts = [
        (0.22, ((st["d7_pct"] + 0.5) / 4.0) if st.get("d7_pct") is not None else None, f"مستقرات {st.get('d7_pct', 0):+.1f}% (7أ)"),
        (0.08, ((st["d1_pct"] + 0.1) / 0.8) if st.get("d1_pct") is not None else None, f"مستقرات {st.get('d1_pct', 0):+.2f}% (24س)"),
        (0.18, ((d["tvl_d7"] + 3) / 20.0) if d.get("tvl_d7") is not None else None, f"TVL {d.get('tvl_d7') or 0:+.1f}% (7أ)"),
        (0.15, ((d["dex_c7"] + 10) / 50.0) if d.get("dex_c7") is not None else None, f"حجم DEX {d.get('dex_c7') or 0:+.0f}%"),
        (0.10, ((d["fees_c7"] + 10) / 50.0) if d.get("fees_c7") is not None else None, f"رسوم {d.get('fees_c7') or 0:+.0f}%"),
        (0.07, ((d["rev_c7"] + 10) / 50.0) if d.get("rev_c7") is not None else None, f"إيرادات {d.get('rev_c7') or 0:+.0f}%"),
        (0.05, ((d["dev_growth"] + 0.2) / 0.6) if d.get("dev_growth") is not None else None, f"مطورون {(d.get('dev_growth') or 0) * 100:+.0f}%"),
        (0.15, d.get("bridge"), "تدفق جسور/مستقرات لحظي"),
    ]
    score, den = _wavg(parts)
    return {"score": score, "coverage": den, "notes": [t for _, v, t in parts if v is not None]}


def stable_deployment(chart_by_chain: dict, total_d1_usd: Optional[float]) -> list:
    """أين يُنشر الدولار الجديد؟ نصيب كل شبكة من الزيادة اليومية الموجبة، مرتّباً."""
    pos = {k: v["d1_usd"] for k, v in chart_by_chain.items() if v and v.get("d1_usd") and v["d1_usd"] > 0}
    tot = sum(pos.values())
    if tot <= 0:
        return []
    rows = [{"chain": k, "usd": v, "share": v / tot} for k, v in pos.items()]
    rows.sort(key=lambda r: -r["usd"])
    for r in rows:
        r["of_global"] = (r["usd"] / total_d1_usd) if total_d1_usd and total_d1_usd > 0 else None
    return rows


def chain_sector_matrix(rows: list, fees_by_chain: dict) -> list:
    """SECTOR FLOW SCORE لكل (شبكة، فئة) من نمو TVL والرسوم لبروتوكولات الشبكة الواحدة."""
    groups: dict = {}
    for r in rows:
        if len(r["chains"]) != 1 or r["tvl"] < 3e6 or r["d7"] is None:
            continue
        g = groups.setdefault((r["chains"][0], r["cat"]), {"tvl": 0.0, "wg": 0.0, "n": 0, "syms": []})
        g["tvl"] += r["tvl"]
        g["wg"] += r["tvl"] * max(-50.0, min(200.0, r["d7"]))
        g["n"] += 1
        if r["sym"]:
            g["syms"].append((r["sym"], r["tvl"], r["d7"]))
    out = []
    for (chain, cat), g in groups.items():
        if g["n"] < 2 or not cat:
            continue
        g7 = g["wg"] / g["tvl"]
        fv, ft = None, ""
        fe = (fees_by_chain.get(norm_chain(chain)) or {}).get("prots") or []
        cp = [p for p in fe if p["cat"] == cat and p["c7"] is not None]
        if cp:
            tw = sum(p["t24"] for p in cp)
            fg = sum(p["t24"] * max(-80.0, min(300.0, p["c7"])) for p in cp) / tw if tw else None
            if fg is not None:
                fv, ft = (fg + 10) / 50.0, f"رسوم الفئة {fg:+.0f}%"
        score, _ = _wavg([(0.6, (g7 + 2) / 18.0, f"TVL {g7:+.1f}%"), (0.4, fv, ft)])
        out.append({"chain": chain, "cat": cat, "score": score, "g7": g7, "tvl": g["tvl"], "n": g["n"],
                    "fees_note": ft, "syms": sorted(g["syms"], key=lambda x: -x[1])[:8]})
    out.sort(key=lambda r: -r["score"])
    return out


def absorption_score(vol_ratio: Optional[float], ch1h: Optional[float], ch24h: Optional[float]) -> float:
    """امتصاص السيولة: حجم يتضخم بينما السعر لا يتحرك = تجميع صامت (احتمال انفجار لاحق)."""
    if vol_ratio is None or ch24h is None:
        return 0.0
    flat = clip(1.0 - abs(ch24h) / 6.0) * (1.0 if abs(ch1h or 0.0) < 1.5 else 0.5)
    return clip((vol_ratio - 1.0) / 1.5) * flat


def classify_state(ch24: float, ch1h: Optional[float], vol_ratio: Optional[float], whale_usd: float,
                   chain_score: Optional[float], dex: Optional[dict], whale_inflow: bool = False) -> str:
    """آلة الحالات: DORMANT → SEEDING → IGNITION → MARKUP → DISTRIBUTION."""
    r = vol_ratio if vol_ratio is not None else 1.0
    sells_dominate = False
    if dex:
        tx = dex["buys_h1"] + dex["sells_h1"]
        sells_dominate = tx >= 20 and dex["sells_h1"] > 1.25 * dex["buys_h1"]
    if ch24 >= 6 and (sells_dominate or whale_inflow or (ch1h is not None and ch1h <= -1.5 and r >= 1.8)):
        return "DISTRIBUTION"
    if ch24 >= 10 or (ch24 >= 6 and r >= 1.5):
        return "MARKUP"
    if r >= 1.5 and 1.5 <= ch24 < 6 and (ch1h or 0.0) > 0.4:
        return "IGNITION"
    if (r >= 1.3 or whale_usd > 0 or (chain_score or 0) >= 60) and ch24 < 3 and abs(ch1h or 0.0) < 1.5:
        return "SEEDING"
    return "DORMANT"


def relative_strength(ch24: Optional[float], ch7d: Optional[float], btc24: Optional[float], btc7d: Optional[float],
                      sector_med: Optional[float]) -> Optional[float]:
    parts = []
    if ch24 is not None and btc24 is not None:
        parts.append(clip((ch24 - btc24) / 8.0 + 0.5))
    if ch7d is not None and btc7d is not None:
        parts.append(clip((ch7d - btc7d) / 25.0 + 0.5))
    if ch24 is not None and sector_med is not None:
        parts.append(clip((ch24 - sector_med) / 10.0 + 0.5))
    return sum(parts) / len(parts) if parts else None


def liquidity_quality(book: Optional[dict], dex: Optional[dict], pools: int, mcap: float) -> Optional[dict]:
    """جودة السيولة 0-100: فارق السعر، عمق ±2%، عدد المجمعات، سيولة DEX نسبة للقيمة السوقية."""
    parts, notes = [], []
    if book and book.get("asks") and book.get("bids"):
        a0, b0 = book["asks"][0][0], book["bids"][0][0]
        spread = (a0 / b0 - 1.0) * 100.0
        mid = (a0 + b0) / 2.0
        depth = sum(p * q for p, q in book["asks"] if p <= mid * 1.02) + sum(p * q for p, q in book["bids"] if p >= mid * 0.98)
        parts += [(0.25, 1.0 - spread / 0.6, f"فارق {spread:.2f}%"), (0.35, depth / 150000.0, f"عمق ±2% ≈ {fmt_usd(depth)}")]
    if dex:
        parts.append((0.15, pools / 4.0, f"{pools} مجمع/مجمعات"))
        if mcap > 0:
            parts.append((0.15, dex["liq"] / (0.02 * mcap), f"سيولة DEX {fmt_usd(dex['liq'])}"))
    score, den = _wavg(parts)
    if score is None or den < 0.3:
        return None
    return {"score": score, "notes": [t for _, v, t in parts if v is not None]}


def manipulation_risk(coin, dex: Optional[dict], now: float) -> dict:
    """كاشف التلاعب (0-100): حجم وهمي، عملة حديثة قليلة السيولة، تضخم FDV، أنماط بوتات."""
    pts, notes = 0, []
    base = coin.xvol or coin.volume
    turnover = base / coin.mcap if coin.mcap > 0 else 0.0
    if turnover > 1.0:
        pts, notes = pts + 30, notes + [f"حجم/قيمة سوقية {turnover * 100:.0f}%"]
    elif turnover > 0.5:
        pts += 12
    if dex:
        if dex["liq"] > 0 and dex["vol_h24"] / dex["liq"] > 30:
            pts, notes = pts + 25, notes + ["حجم DEX يفوق السيولة 30 ضعفاً"]
        created = dex.get("created")
        if created and now - created / 1000.0 < 72 * 3600:
            pts, notes = pts + 25, notes + ["زوج تداول حديث (<72 ساعة)"]
        if dex["mcap"] > 0 and dex["fdv"] / dex["mcap"] > 5:
            pts, notes = pts + 15, notes + ["FDV يفوق القيمة المتداولة 5 أضعاف (تضخم مؤجل)"]
        tx = dex["buys_h1"] + dex["sells_h1"]
        if tx >= 50 and (dex["buys_h1"] / tx > 0.92 or dex["buys_h1"] / tx < 0.08):
            pts, notes = pts + 10, notes + ["نمط شراء/بيع أحادي الاتجاه (بوتات؟)"]
        if coin.mcap and coin.mcap < 1e7 and (coin.ch24h or 0) > 8 and dex["liq"] < 150000:
            pts, notes = pts + 20, notes + ["صعود حاد بسيولة ضعيفة"]
    return {"risk": min(100, pts), "notes": notes}


def whale_score(events: list, net_flow_usd: float, min_usd: float) -> dict:
    """WHALE SCORE (0-100): عدد المحافظ المجمّعة، قيمتها الموزونة، السحب من المنصات، غياب الإيداع."""
    acc = [e for e in events if e["kind"] in ("accumulation", "exchange_outflow")]
    inflow = [e for e in events if e["kind"] == "exchange_inflow" and e["usd"] >= min_usd]
    wallets = {e["wallet"] for e in acc}
    usd = sum(e["usd"] * e.get("weight", 1.0) for e in acc) + max(net_flow_usd, 0.0)
    parts = [(0.35, len(wallets) / 3.0, ""), (0.35, usd / 500000.0, ""),
             (0.15, 1.0 if any(e["kind"] == "exchange_outflow" for e in acc) or net_flow_usd >= min_usd else 0.0, ""),
             (0.15, 0.0 if inflow else 1.0, "")]
    score, _ = _wavg(parts)
    return {"score": score or 0.0, "wallets": len(wallets), "usd": usd, "inflow": bool(inflow)}


def narrative_velocity(st: dict, hist: list, news_now: int, news_prev: int, tvl_g7: Optional[float]) -> Optional[float]:
    """سرعة السردية (0-100): تسارع الانتباه، اتساع الصعود، الأخبار، ونمو TVL معاً."""
    parts = []
    ar = st.get("att_ratio")
    parts.append((0.3, (ar - 1.0) / 2.0 if ar is not None else None, ""))
    b6 = next((h for h in reversed(hist) if st.get("_now", 0) - h[0] >= 5 * 3600), None) if hist else None
    parts.append((0.25, ((st["breadth"] - b6[2]) / 0.3 + 0.5) if b6 else None, ""))
    parts.append((0.2, (news_now - news_prev + 2) / 6.0 if (news_now or news_prev) else None, ""))
    parts.append((0.25, (tvl_g7 + 2) / 18.0 if tvl_g7 is not None else None, ""))
    s, den = _wavg(parts)
    return s if den >= 0.4 else None


def contributions(prior_w: dict, f: dict) -> list:
    """مساهمة كل ميزة بالنقاط (نفس معادلة الدرجة الأولية) لشرح سبب الدرجة."""
    avail = sum(w for k, w in prior_w.items() if f.get(k) is not None)
    miss = sum(w for k, w in prior_w.items() if f.get(k) is None)
    den = avail + 0.5 * miss
    if den <= 0:
        return []
    rows = [(k, 100.0 * w * clip(f[k]) / den) for k, w in prior_w.items() if f.get(k) is not None]
    return sorted(rows, key=lambda x: -x[1])


def calibrated_probability(closed: list, score: float) -> Optional[dict]:
    """احتمال النجاح (T1 قبل الوقف) من صفقاتنا المغلقة ذات الدرجات المماثلة (تصحيح لابلاس). None قبل 20 صفقة."""
    rows = [(c["score"], c["y"]) for c in closed if c.get("score") is not None and c.get("y") in (0, 1)]
    if len(rows) < 20:
        return None
    near = [y for s, y in rows if abs(s - score) <= 8.0]
    if len(near) < 8:
        near = [y for s, y in rows if abs(s - score) <= 15.0]
    if len(near) < 8:
        near = [y for _, y in rows]
    return {"p": (sum(near) + 1.0) / (len(near) + 2.0), "n": len(near)}


# ======================================================================
# knowledge
# ======================================================================
KNOWLEDGE_PATH = ROOT / "knowledge.json"


class Knowledge:
    """معرفة محفوظة من الاختبار الرجعي: ارتباط العملات بقطاعاتها وتأخرها الزمني، ترتيب انتقال السيولة بين
    القطاعات، استجابة الأنظمة البيئية لاختراق عملتها الأم، وإحصاءات الصعود التاريخية."""

    def __init__(self, data: Optional[dict] = None):
        self.d = data or {}

    @classmethod
    def load(cls, path=KNOWLEDGE_PATH) -> "Knowledge":
        try:
            return cls(json.loads(Path(path).read_text(encoding="utf-8")))
        except (OSError, ValueError):
            return cls({})

    @property
    def ready(self) -> bool:
        return bool(self.d.get("relations"))

    def sector_rel(self, symbol: str, sector_key: str) -> Optional[dict]:
        return ((self.d.get("relations") or {}).get(symbol) or {}).get("sectors", {}).get(sector_key)

    def followers(self, sector_key: str) -> list:
        return (self.d.get("sector_flow") or {}).get(sector_key) or []

    def links(self, leader: str) -> list:
        """قائمة موحّدة بما يتبع القائد (قطاع بمفتاحه، أو عملة أم "native:SOL"): lag_h، strength 0-1، hit، n، excess."""
        ll = (self.d.get("lead_lag") or {}).get(leader if leader.startswith("native:") else f"sector:{leader}")
        if ll:
            return [{"to": e["to"].split(":", 1)[1], "lag_h": e["lag_h"], "strength": e["conf"], "hit": e.get("hit"),
                     "n": e.get("n"), "excess": e.get("excess_pct"), "src": "history"} for e in ll]
        return [{"to": f["to"], "lag_h": f["lag_h"], "strength": clip(f["corr"] / 0.35), "hit": None, "n": None,
                 "excess": None, "src": "history"} for f in self.followers(leader)] if not leader.startswith("native:") else []

    def eco(self, key: str) -> Optional[dict]:
        return (self.d.get("eco_response") or {}).get(key)

    def mfe(self) -> Optional[dict]:
        return (self.d.get("backtest") or {}).get("mfe_q")

    def tuned(self) -> Optional[dict]:
        return (self.d.get("backtest") or {}).get("tuned")


# ======================================================================= الاختبار الرجعي
def _nancorr(a, b, min_n: int = 60) -> float:
    m = np.isfinite(a) & np.isfinite(b)
    if m.sum() < min_n:
        return 0.0
    x, y = a[m], b[m]
    if float(np.std(x)) < 1e-12 or float(np.std(y)) < 1e-12:
        return 0.0
    return float(np.corrcoef(x, y)[0, 1])


def _align(series: dict):
    """يحاذي كل السلاسل على محور زمني واحد. يعيد (syms, C, H, L, Q)."""
    if not series:
        return [], None, None, None, None
    ref = max(series.values(), key=len)
    ts = [r[0] for r in ref]
    pos = {t: i for i, t in enumerate(ts)}
    syms = sorted(series)
    shape = (len(syms), len(ts))
    C, H, L, Q = (np.full(shape, np.nan) for _ in range(4))
    for si, s in enumerate(syms):
        for r in series[s]:
            j = pos.get(r[0])
            if j is not None:
                H[si, j], L[si, j], C[si, j], Q[si, j] = r[2], r[3], r[4], r[5]
    return syms, C, H, L, Q


def _simulate_group(Cm, Hm, Lm, syms, bt, rr: float, smin: float, smax: float) -> list:
    """محاكاة قاعدة تدوير القطاعات على بيانات تاريخية بأضعف العتبات؛ تُفلتر لاحقاً بالعتبات المختلفة."""
    events = []
    k, T = Cm.shape
    warm, win, hz = 96, 72, int(bt["horizon_hours"])
    last_t = {}
    for t in range(warm, T - 2):
        w = Cm[:, t - win:t + 1]
        valid = np.all(np.isfinite(w), axis=1)
        if valid.sum() < 6:
            continue
        ch24 = (Cm[:, t] / Cm[:, t - 24] - 1.0) * 100.0
        v24 = ch24[valid]
        med, breadth = float(np.median(v24)), float(np.mean(v24 > 0))
        rets = np.diff(np.log(w[valid]), axis=1)
        idx = rets.mean(axis=0)
        idx24 = (math.expm1(float(idx[-24:].sum()))) * 100.0
        idx6 = (math.expm1(float(idx[-6:].sum()))) * 100.0
        ref = max(med, idx24)
        heat = max(ref, 2.0 * idx6)
        if heat < 2.5 or breadth < 0.5:
            continue
        ids = np.where(valid)[0]
        m = len(ids)
        tot = rets.sum(axis=0)
        for j, i in enumerate(ids):
            gap = ref - float(ch24[i])
            if gap < 2.5 or ch24[i] > 7.0:
                continue
            ch1 = (Cm[i, t] / Cm[i, t - 1] - 1.0) * 100.0
            if ch1 < -2.0 or t - last_t.get(i, -999) < 12:
                continue
            loo = (tot - rets[j]) / (m - 1)
            if float(np.std(loo)) < 1e-12 or float(np.std(rets[j])) < 1e-12:
                continue
            corr = float(np.corrcoef(rets[j], loo)[0, 1])
            if not corr >= 0.3:
                continue
            fh, fl = Hm[i, t + 1:t + 1 + hz], Lm[i, t + 1:t + 1 + hz]
            if len(fh) < 12 or not np.all(np.isfinite(fh)) or not np.all(np.isfinite(fl)):
                continue
            entry = float(Cm[i, t])
            dv = float(np.std(rets[j]) * math.sqrt(24) * 100.0)
            stop = min(max(1.2 * dv, smin), smax)
            tgt = stop * rr
            R, win_flag, ret = None, 0, 0.0
            for a in range(len(fh)):
                if fl[a] <= entry * (1 - stop / 100.0):
                    R, win_flag, ret = -1.0, 0, -stop
                    break
                if fh[a] >= entry * (1 + tgt / 100.0):
                    R, win_flag, ret = rr, 1, tgt
                    break
            if R is None:
                end = Cm[i, min(t + hz, T - 1)]
                ret = (float(end) / entry - 1.0) * 100.0 if np.isfinite(end) else 0.0
                R = ret / stop
                win_flag = 1 if ret >= 0.4 * tgt else 0
            last_t[i] = t
            events.append({"sym": syms[i], "t": int(t), "heat": round(heat, 2), "breadth": round(breadth, 3),
                           "gap": round(gap, 2), "corr": round(corr, 3), "R": round(R, 3), "win": win_flag,
                           "mfe": round((float(np.max(fh)) / entry - 1.0) * 100.0, 2)})
    return events


def _tune(events: list, min_trades: int) -> dict:
    best, grid = None, []
    for hh in (3.0, 4.0, 5.0, 6.0, 8.0):
        for gg in (3.0, 4.0, 6.0, 8.0):
            sel = [e for e in events if e["heat"] >= hh and e["gap"] >= gg]
            if len(sel) < min_trades:
                continue
            exp = float(np.mean([e["R"] for e in sel]))
            row = {"hot_heat": hh, "laggard_gap": gg, "n": len(sel), "win_rate": round(float(np.mean([e["win"] for e in sel])), 3),
                   "expectancy_R": round(exp, 3)}
            grid.append(row)
            if best is None or exp > best["expectancy_R"]:
                best = row
    grid.sort(key=lambda r: -r["expectancy_R"])
    return {"best": best, "top": grid[:5]}


def run_backtest(cfg, cg, ex, say=print) -> dict:
    """يبني المعرفة: علاقات العملات، انتقال السيولة بين القطاعات، استجابة الأنظمة، ومحاكاة قاعدة التدوير."""
    bt = cfg.get("backtest")
    u = cfg.get("universe")
    rr, smin, smax = float(cfg.get("risk.rr")), float(cfg.get("risk.stop_min")), float(cfg.get("risk.stop_max"))
    groups: dict = {}
    natives: dict = {}
    for kind, items in (("sector", cfg.sectors), ("eco", cfg.ecosystems)):
        for key, it in items.items():
            coins = [c for c in cg.markets(category=it.get("category"), per_page=60, sparkline=False)
                     if c.mcap >= u["min_market_cap"] and not is_stable(c)]
            coins.sort(key=lambda c: c.volume, reverse=True)
            coins = coins[: int(bt["top_per_group"])]
            if len(coins) >= 5:
                groups[f"{kind}:{key}"] = [c.symbol for c in coins]
            say(f"  {kind}:{key:12s} {len(coins)} عملة")
    nat_ids = [e["native"] for e in cfg.ecosystems.values() if e.get("native")]
    for c in cg.markets(ids=nat_ids, per_page=max(1, len(nat_ids)), sparkline=False) if nat_ids else []:
        natives[c.id] = c.symbol
    need = sorted({s for g in groups.values() for s in g} | set(natives.values()) | {"BTC"})
    say(f"جلب شموع {len(need)} عملة من البورصة…")
    series = {}
    for s in need:
        rows = ex.klines(s, limit=int(bt["candles"]), pages=int(bt["pages"]))
        if len(rows) >= 200:
            series[s] = rows
    syms, C, H, L, Q = _align(series)
    if C is None or len(syms) < 20:
        say("❌ بيانات تاريخية غير كافية (تحقق من وصول البورصات: python radar.py check)")
        return {}
    with np.errstate(all="ignore"):
        R = np.diff(np.log(C), axis=1)
    sidx = {s: i for i, s in enumerate(syms)}
    T = C.shape[1]
    say(f"تمت المحاذاة: {len(syms)} عملة × {T} ساعة (~{T / 24:.0f} يوماً)")

    relations: dict = {}
    baskets: dict = {}
    for gkey, gs in groups.items():
        kind, key = gkey.split(":", 1)
        ids = [sidx[s] for s in gs if s in sidx]
        if len(ids) < 5:
            continue
        Rm = R[ids]
        fin = np.isfinite(Rm)
        S = np.nansum(Rm, axis=0)
        N = fin.sum(axis=0)
        baskets[gkey] = np.where(N > 0, S / np.maximum(N, 1), np.nan)
        for j, i in enumerate(ids):
            own = Rm[j]
            loo = (S - np.nan_to_num(own)) / np.maximum(N - np.isfinite(own), 1)
            c0 = _nancorr(own, loo)
            m = np.isfinite(own) & np.isfinite(loo)
            beta = float(np.cov(own[m], loo[m])[0, 1] / np.var(loo[m], ddof=1)) if m.sum() > 60 and np.var(loo[m]) > 0 else 0.0
            best_k, best_c = 0, c0
            for k in range(1, 13):
                ck = _nancorr(own[k:], loo[:-k])
                if ck > best_c + 0.01:
                    best_k, best_c = k, ck
            rec = relations.setdefault(syms[i], {})
            slot = rec.setdefault("sectors" if kind == "sector" else "eco", {})
            slot[key] = {"corr": round(c0, 3), "beta": round(beta, 2), "lag_h": best_k, "lag_corr": round(best_c, 3)}
    # انتقال السيولة بين القطاعات (ارتباط متأخر على مجاميع 3 ساعات)
    sector_flow: dict = {}
    smooth = {k: np.convolve(np.nan_to_num(v), np.ones(3), mode="same") for k, v in baskets.items() if k.startswith("sector:")}
    for a, va in smooth.items():
        rows = []
        for b, vb in smooth.items():
            if a == b:
                continue
            c0 = _nancorr(vb, va)
            bk, bc = 0, c0
            for k in range(1, 25):
                ck = _nancorr(vb[k:], va[:-k])
                if ck > bc:
                    bk, bc = k, ck
            if bk >= 1 and bc >= 0.15:
                rows.append({"to": b.split(":", 1)[1], "lag_h": bk, "corr": round(bc, 3)})
        rows.sort(key=lambda r: -r["corr"])
        sector_flow[a.split(":", 1)[1]] = rows[:3]
    # محرك Lead-Lag: دراسة أحداث؛ من يقود ومن يتبع، بعد كم ساعة، بأي نسبة إصابة
    lead_lag: dict = {}
    nodes: dict = {k: np.nan_to_num(v) for k, v in baskets.items() if k.startswith("sector:")}
    for sym in set(natives.values()) | {"BTC"}:
        if sym in sidx:
            nodes[f"native:{sym}"] = np.nan_to_num(R[sidx[sym]])
    HZ = 72
    thr_n = math.log1p(float(cfg.get("waterfall.native_24h")) / 100.0)
    thr_s = math.log1p(float(cfg.get("sector.hot_heat")) / 100.0)
    cums = {k: np.concatenate([[0.0], np.cumsum(v)]) for k, v in nodes.items()}
    hs = np.arange(1, HZ + 1)
    for lk, lv in nodes.items():
        r24 = np.convolve(lv, np.ones(24), mode="full")[: len(lv)]
        thr = thr_n if lk.startswith("native:") else thr_s
        ev, last = [], -999
        for t in range(24, len(lv) - HZ - 2):
            if r24[t] >= thr and t - last >= 24:
                ev.append(t)
                last = t
        if len(ev) < 4:
            continue
        ev = np.array(ev)
        allt = np.arange(24, len(lv) - HZ - 2, 6)
        edges = []
        for fk, cf in cums.items():
            if not fk.startswith("sector:") or fk == lk:
                continue
            curves = cf[ev[:, None] + 1 + hs[None, :]] - cf[ev + 1][:, None]
            base = (cf[allt[:, None] + 1 + hs[None, :]] - cf[allt + 1][:, None]).mean(axis=0)
            excess = curves.mean(axis=0) - base
            mx = float(np.max(excess[1:]))
            hb = next((h for h in range(2, HZ + 1) if excess[h - 1] >= 0.8 * mx), 2) if mx > 0 else 2
            ex = float(excess[hb - 1])
            hit = float(np.mean(curves[:, hb - 1] > base[hb - 1]))
            if hit >= 0.6 and ex * 100.0 >= 0.8:
                conf = clip(len(ev) / 12.0) * clip((hit - 0.5) / 0.3) * clip(ex * 100.0 / 3.0)
                edges.append({"to": fk, "lag_h": hb, "hit": round(hit, 2), "excess_pct": round(ex * 100.0, 2),
                              "n": int(len(ev)), "conf": round(conf, 3)})
        edges.sort(key=lambda e: -e["conf"])
        if edges:
            lead_lag[lk] = edges[:4]
    # استجابة الأنظمة البيئية لاختراق العملة الأم
    eco_resp: dict = {}
    thr = float(cfg.get("waterfall.native_24h"))
    for key, eco in cfg.ecosystems.items():
        nsym = natives.get(eco.get("native"))
        gs = [sidx[s] for s in groups.get(f"eco:{key}", []) if s in sidx and s != nsym]
        if not nsym or nsym not in sidx or len(gs) < 5:
            continue
        n = sidx[nsym]
        fwd24, peaks, last, base = [], [], -999, []
        for t in range(24, T - 49):
            rel = C[gs, t + 24] / C[gs, t] - 1.0
            if np.isfinite(rel).sum() >= 5:
                base.append(float(np.nanmedian(rel)))
            ret = C[n, t] / C[n, t - 24] - 1.0
            if not (ret * 100.0 >= thr) or t - last < 24:
                continue
            last = t
            curve = [float(np.nanmedian(C[gs, t + h] / C[gs, t] - 1.0)) for h in range(1, 49)]
            if np.all(np.isfinite(curve)):
                fwd24.append(curve[23])
                peaks.append(int(np.argmax(curve)) + 1)
        if fwd24:
            eco_resp[key] = {"events": len(fwd24), "mean_fwd24_pct": round(float(np.mean(fwd24)) * 100.0, 2),
                             "hit_rate": round(float(np.mean([x > 0 for x in fwd24])), 3),
                             "peak_h": int(np.median(peaks)),
                             "baseline_fwd24_pct": round(float(np.mean(base)) * 100.0, 2) if base else 0.0}
    # محاكاة قاعدة التدوير
    events = []
    for gkey, gs in groups.items():
        if not gkey.startswith("sector:"):
            continue
        ids = [sidx[s] for s in gs if s in sidx]
        if len(ids) >= 6:
            ev = _simulate_group(C[ids], H[ids], L[ids], [syms[i] for i in ids], bt, rr, smin, smax)
            for e in ev:
                e["sector"] = gkey.split(":", 1)[1]
            events += ev
    seen, uniq = set(), []
    for e in events:  # نفس العملة داخل نفس نافذة 12 ساعة تُحتسب مرة واحدة
        k = (e["sym"], e["t"] // 12)
        if k not in seen:
            seen.add(k)
            uniq.append(e)
    tuned = _tune(uniq, int(bt["min_trades"]))
    result = {"n_events": len(uniq),
              "win_rate": round(float(np.mean([e["win"] for e in uniq])), 3) if uniq else None,
              "expectancy_R": round(float(np.mean([e["R"] for e in uniq])), 3) if uniq else None,
              "grid_top": tuned["top"], "tuned": None, "mfe_q": None}
    if tuned["best"] and tuned["best"]["expectancy_R"] > 0:
        result["tuned"] = {"hot_heat": tuned["best"]["hot_heat"], "laggard_gap": tuned["best"]["laggard_gap"]}
        sel = [e for e in uniq if e["heat"] >= tuned["best"]["hot_heat"] and e["gap"] >= tuned["best"]["laggard_gap"]]
        mf = [e["mfe"] for e in sel if e["mfe"] > 0]
        if len(mf) >= 10:
            result["mfe_q"] = {q: round(float(np.percentile(mf, p)), 1) for q, p in (("p50", 50), ("p75", 75), ("p90", 90))}
    by_sector: dict = {}
    for e in uniq:
        by_sector.setdefault(e["sector"], []).append(e)
    result["by_sector"] = {k: {"n": len(v), "win_rate": round(float(np.mean([x["win"] for x in v])), 3),
                               "expectancy_R": round(float(np.mean([x["R"] for x in v])), 3)}
                           for k, v in by_sector.items() if len(v) >= 5}
    know = {"version": 2, "generated": int(time.time()), "interval": "1h", "hours": int(T), "coins": len(syms),
            "relations": relations, "sector_flow": sector_flow, "lead_lag": lead_lag, "eco_response": eco_resp, "backtest": result}
    return know


# ======================================================================
# quant
# ======================================================================
SCHEMA = """
CREATE TABLE IF NOT EXISTS runs(id INTEGER PRIMARY KEY, ts REAL, n_sectors INT, n_cands INT, n_signals INT,
    glob_score REAL, glob_state TEXT, live TEXT, threshold REAL, flex REAL, errors TEXT);
CREATE TABLE IF NOT EXISTS sector_scans(run_id INT, ts REAL, sector TEXT, heat REAL, breadth REAL, stage TEXT,
    att REAL, n INT, med24 REAL, large24 REAL, small24 REAL);
CREATE INDEX IF NOT EXISTS ix_ss ON sector_scans(sector, ts);
CREATE TABLE IF NOT EXISTS chain_scans(run_id INT, ts REAL, chain TEXT, score REAL, notes TEXT);
CREATE TABLE IF NOT EXISTS observations(id INTEGER PRIMARY KEY, run_id INT, ts REAL, coin_id TEXT, symbol TEXT,
    sector TEXT, chain TEXT, kind TEXT, tier TEXT, state TEXT, regime TEXT, stage TEXT, score REAL, price REAL,
    stop_pct REAL, tgt_pct REAL, features TEXT, evidence TEXT, opened INT, status TEXT, exit_ts REAL, ret REAL,
    mfe REAL, mae REAL, r REAL, y INT, hi REAL, lo REAL);
CREATE INDEX IF NOT EXISTS ix_obs ON observations(status, ts);
CREATE TABLE IF NOT EXISTS trades(id INTEGER PRIMARY KEY, ts_open REAL, ts_close REAL, symbol TEXT, coin_id TEXT,
    tier TEXT, size REAL, score REAL, entry REAL, stop REAL, targets TEXT, kinds TEXT, sector TEXT, chain TEXT,
    state TEXT, regime TEXT, evidence TEXT, hit INT, ret REAL, mfe REAL, mae REAL, reason TEXT, y INT, r REAL,
    postmortem TEXT);
CREATE TABLE IF NOT EXISTS wallet_events(id INTEGER PRIMARY KEY, ts REAL, wallet TEXT, chain TEXT, addr TEXT,
    symbol TEXT, kind TEXT, usd REAL, price REAL, ret24 REAL, label INT);
CREATE TABLE IF NOT EXISTS warnings(id INTEGER PRIMARY KEY, ts REAL, symbol TEXT, kind TEXT, detail TEXT);
CREATE TABLE IF NOT EXISTS rotations(id INTEGER PRIMARY KEY, ts REAL, src TEXT, dst TEXT, conf REAL, lag_h REAL,
    origin TEXT, heat0 REAL, heat_after REAL, checked INT);
CREATE TABLE IF NOT EXISTS lessons(dim TEXT, key TEXT, n REAL, wins REAL, exp_r REAL, adj REAL, ts REAL,
    PRIMARY KEY(dim, key));
CREATE TABLE IF NOT EXISTS hl_snapshots(run_id INT, ts REAL, coin TEXT, w_longs INT, w_shorts INT, w_net REAL,
    l_longs INT, l_shorts INT, l_net REAL);
CREATE INDEX IF NOT EXISTS ix_hls ON hl_snapshots(coin, ts);
"""


class RadarDB:
    """قاعدة SQLite تحفظ كل حركات الرادار: التشغيلات، مسح القطاعات والشبكات، المرشحين (ملاحظات الظل)، الصفقات،
    أحداث المحافظ، التحذيرات، توقعات الانتقال، والدروس المتعلَّمة. ملف واحد قابل للتنزيل والاستعلام بـ SQL."""

    def __init__(self, path: str = ":memory:"):
        self.path = path
        if path != ":memory:":
            Path(path).parent.mkdir(parents=True, exist_ok=True)
        self.con = sqlite3.connect(path, timeout=20)
        self.con.row_factory = sqlite3.Row
        self.con.executescript(SCHEMA)

    def x(self, sql: str, args=()):
        return self.con.execute(sql, args)

    def q(self, sql: str, args=()) -> list:
        return [dict(r) for r in self.con.execute(sql, args).fetchall()]

    def commit(self) -> None:
        self.con.commit()

    def close(self) -> None:
        try:
            self.con.commit()
            self.con.close()
        except sqlite3.Error:
            pass

    def prune(self, now: float, days: float = 30.0, obs_days: float = 120.0) -> None:
        cut, ocut = now - days * 86400, now - obs_days * 86400
        for t in ("sector_scans", "chain_scans", "runs", "warnings"):
            self.x(f"DELETE FROM {t} WHERE ts < ?", (cut,))
        self.x("DELETE FROM rotations WHERE ts < ? AND checked = 1", (cut,))
        self.x("DELETE FROM wallet_events WHERE ts < ? AND label IS NOT NULL", (ocut,))
        self.x("DELETE FROM observations WHERE ts < ? AND status != 'open'", (ocut,))
        self.con.commit()

    def counts(self) -> dict:
        return {t: self.q(f"SELECT COUNT(*) c FROM {t}")[0]["c"] for t in
                ("runs", "sector_scans", "observations", "trades", "wallet_events", "warnings", "rotations", "lessons")}


def barrier_label(entry: float, price: float, hi: float, lo: float, stop_pct: float, tgt_pct: float, age_h: float,
                  horizon_h: float, rr: float) -> Optional[dict]:
    """وسم الحاجز الثلاثي (López de Prado): هدف قبل وقف قبل انتهاء المهلة. None = ما زالت مفتوحة."""
    ret = (price / entry - 1.0) * 100.0
    if ret >= tgt_pct:
        return {"status": "win", "r": rr, "y": 1, "ret": ret}
    if ret <= -stop_pct:
        return {"status": "loss", "r": -1.0, "y": 0, "ret": ret}
    if age_h >= horizon_h:
        return {"status": "expired", "r": ret / stop_pct if stop_pct else 0.0, "y": 1 if ret >= 0.4 * tgt_pct else 0, "ret": ret}
    return None


def postmortem(pos: dict, ret: float, reason: str, age_h: float, glob_now: Optional[float], warned: bool) -> str:
    """تشخيص آلي لسبب النجاح/الفشل (قواعد صريحة) يُحفظ مع الصفقة ويغذّي التعلم."""
    mfe = (pos["hi"] / pos["entry"] - 1.0) * 100.0
    t1 = pos["targets"][0]["pct"] if pos.get("targets") else 5.0
    tags = []
    if reason in ("target", "trail") or pos.get("hit", 0) >= 1:
        tags.append(f"نجاح: بلغ T{pos.get('hit', 1)}" + (" وكل الأهداف" if reason == "target" else ""))
    if reason == "stop" and age_h < 2.0:
        tags.append("وقف سريع (<2س): دخول متأخر أو ضوضاء")
    if reason == "stop" and mfe >= 0.7 * t1:
        tags.append(f"قارب الهدف (+{mfe:.1f}%) ثم انعكس: فكّر بجني جزئي")
    if pos.get("state0") in ("MARKUP", "IGNITION") and reason == "stop":
        tags.append(f"دخل في حالة {pos['state0']} (متأخر في الموجة)")
    g0 = pos.get("glob0")
    if reason in ("stop", "expired") and g0 is not None and glob_now is not None and glob_now <= g0 - 10:
        tags.append(f"تدهورت السيولة العالمية {g0:.0f}→{glob_now:.0f}")
    if warned and reason in ("stop", "trail"):
        tags.append("سبقه تحذير تصريف")
    if reason == "expired" and not tags:
        tags.append("انتهت المهلة بلا زخم: السيولة لم تصل")
    return " | ".join(tags) or "بلا ملاحظة"


class Quant:
    """المحرك الكمي: يتعلم من كل ملاحظة وصفقة. يبني دروساً بإحصاء بيزي منكمش، ويعدّل الدرجة، ويعاير العتبات،
    ويقيّم المحافظ والتوقعات، ويقترح حجم المخاطرة."""

    DIMS = ("sector", "state", "regime", "stage", "kind", "chain", "evidence", "score_bucket")

    def __init__(self, db: RadarDB, cfg):
        self.db, self.cfg = db, cfg
        self.qc = cfg.get("quant")
        self.adj: dict = {}
        self.n_labeled = 0
        self.p_overall: Optional[float] = None

    # ------------------------------------------------------------------ دروس
    def refresh(self, now: float) -> None:
        rows = self.db.q("SELECT sector,state,regime,stage,kind,chain,evidence,score,r,y FROM observations "
                         "WHERE status IN ('win','loss','expired') ORDER BY ts DESC LIMIT 6000")
        self.n_labeled = len(rows)
        self.adj = {}
        if not rows:
            return
        self.p_overall = (sum(r["y"] for r in rows) + 1.0) / (len(rows) + 2.0)
        agg: dict = {}
        for r in rows:
            keys = [("sector", r["sector"]), ("state", r["state"]), ("regime", r["regime"]), ("stage", r["stage"]),
                    ("kind", r["kind"]), ("chain", r["chain"]), ("score_bucket", f"{int((r['score'] or 0) // 10) * 10}")]
            try:
                keys += [("evidence", t) for t in json.loads(r["evidence"] or "[]")]
            except ValueError:
                pass
            for dim, key in keys:
                if key in (None, "", "None"):
                    continue
                a = agg.setdefault((dim, str(key)), [0, 0, 0.0])
                a[0] += 1
                a[1] += r["y"]
                a[2] += r["r"] or 0.0
        k, cap, min_n = float(self.qc["shrink_k"]), float(self.qc["lesson_cap"]), int(self.qc["min_n"])
        out = []
        for (dim, key), (n, w, sr) in agg.items():
            p = (w + k * self.p_overall) / (n + k)
            adj = max(-cap, min(cap, (p - self.p_overall) * float(self.qc["adj_gain"]))) if n >= min_n else 0.0
            self.adj[(dim, key)] = (adj, n, w)
            out.append((dim, key, n, w, sr / n, adj, now))
        self.db.x("DELETE FROM lessons")
        self.db.con.executemany("INSERT INTO lessons VALUES(?,?,?,?,?,?,?)", out)
        self.db.commit()

    def adjust(self, cand, regime: Optional[str], stage: Optional[str]) -> list:
        """تعديلات الدرجة من الدروس (±cap لكل درس، ±qc.total_cap للمجموع). لا تُطبَّق قبل qc.min_total ملاحظة."""
        if not self.qc["apply_adjustments"] or self.n_labeled < int(self.qc["min_total"]):
            return []
        meta = cand.meta
        keys = [("sector", meta.get("sector_key")), ("state", meta.get("state")), ("regime", regime), ("stage", stage),
                ("kind", primary_kind(cand.kinds)), ("chain", meta.get("chain"))]
        ev = [("evidence", t) for t in meta.get("evidence", [])]
        found = [(d, str(k)) for d, k in keys if k] + [(d, str(k)) for d, k in ev]
        rows = [(d, k, *self.adj[(d, k)]) for d, k in found if (d, k) in self.adj and abs(self.adj[(d, k)][0]) >= 0.5]
        if not rows:
            return []
        tot = max(-float(self.qc["total_cap"]), min(float(self.qc["total_cap"]), sum(r[2] for r in rows)))
        top = sorted(rows, key=lambda r: -abs(r[2]))[:3]
        label = " + ".join(f"{r[0]}={r[1]} ({r[4]}/{r[3]})" for r in top)
        return [(f"درس: {label}", round(tot, 1))]

    # ------------------------------------------------------------------ معايرة العتبات
    def calibrate(self) -> Optional[dict]:
        rows = self.db.q("SELECT score,r,y FROM observations WHERE status IN ('win','loss','expired') AND score IS NOT NULL")
        if len(rows) < int(self.qc["calib_min"]):
            return None
        table = []
        for t in range(15, 80, 5):
            sel = [r for r in rows if r["score"] >= t]
            if len(sel) >= 10:
                table.append({"t": t, "n": len(sel), "win": sum(r["y"] for r in sel) / len(sel),
                              "exp": sum(r["r"] for r in sel) / len(sel)})
        flex = next((x["t"] for x in table if x["n"] >= 25 and x["exp"] >= 0.0), None)
        strict = next((x["t"] for x in table if flex is not None and x["t"] >= flex + 8 and x["n"] >= 15 and x["exp"] >= 0.2), None)
        res = {"table": table, "n": len(rows), "flex": None, "strict": None}
        if flex is not None:
            res["flex"] = float(max(25, min(50, flex)))
        if strict is not None:
            res["strict"] = float(max(40, min(70, strict)))
        return res

    # ------------------------------------------------------------------ محافظ ذكية
    def wallet_mults(self) -> dict:
        rows = self.db.q("SELECT wallet, COUNT(*) n, SUM(label) w FROM wallet_events WHERE label IS NOT NULL GROUP BY wallet")
        out = {}
        for r in rows:
            if r["n"] >= int(self.qc["wallet_min_n"]):
                p = (r["w"] + 1.5) / (r["n"] + 3.0)
                out[r["wallet"]] = round(max(0.4, min(1.4, 0.4 + 1.2 * p)), 2)
        return out

    # ------------------------------------------------------------------ حجم المخاطرة (كيلي مخفَّف)
    def risk_pct(self, tier: str, closed: list) -> float:
        base = 1.0 if tier == "A" else 0.5
        rows = [c for c in closed if c.get("y") in (0, 1) and c.get("ret") is not None]
        if len(rows) < 20:
            return base
        wins = [c["ret"] for c in rows if c["y"] == 1]
        loss = [abs(c["ret"]) for c in rows if c["y"] == 0] or [1.0]
        p, b = len(wins) / len(rows), (sum(wins) / max(len(wins), 1)) / max(sum(loss) / len(loss), 0.5)
        kelly = p - (1 - p) / b if b > 0 else 0.0
        return round(max(0.25, min(1.5, kelly / 4.0 * 100.0)) * (1.0 if tier == "A" else 0.5), 2)

    # ------------------------------------------------------------------ تقرير
    def report(self) -> dict:
        db = self.db
        obs = db.q("SELECT COUNT(*) n, SUM(y) w, AVG(r) er FROM observations WHERE status IN ('win','loss','expired')")[0]
        tr = db.q("SELECT COUNT(*) n, SUM(y) w, AVG(r) er FROM trades WHERE ts_close IS NOT NULL")[0]
        ranked = sorted(((d, k, v[1], v[2], v[0]) for (d, k), v in self.adj.items() if v[1] >= int(self.qc["min_n"]) and d != "score_bucket"),
                        key=lambda x: -(x[3] / x[2]) if x[2] else 0)
        best = [x for x in ranked if x[3] / x[2] > (self.p_overall or 0.4)][:3]
        worst = [x for x in ranked[::-1] if x[3] / x[2] < (self.p_overall or 0.4)][:3]
        rot = db.q("SELECT COUNT(*) n, SUM(CASE WHEN heat_after - heat0 >= 1.5 THEN 1 ELSE 0 END) h FROM rotations WHERE checked = 1")[0]
        wal = db.q("SELECT wallet, COUNT(*) n, SUM(label) w FROM wallet_events WHERE label IS NOT NULL GROUP BY wallet HAVING n >= 3 ORDER BY (w*1.0/n) DESC")
        return {"obs": obs, "trades": tr, "best": best, "worst": worst, "rot": rot, "wallets": wal[:4],
                "mults": self.wallet_mults(), "cal": self.calibrate(), "adj_n": sum(1 for v in self.adj.values() if abs(v[0]) >= 0.5),
                "counts": db.counts()}


def format_quant_report(rep: dict, tz: str) -> str:
    e = html.escape
    o, t = rep["obs"], rep["trades"]
    L = ["🧬 <b>QUANT REPORT · تقرير المحرك الكمي</b>", LINE_S, ""]
    n = o["n"] or 0
    L.append(f"📚 <b>Learning set · مجموعة التعلم</b>: {n} ملاحظة" + (f" · نجاح {o['w'] / n * 100:.0f}% · توقع {o['er']:+.2f}R" if n else ""))
    tn = t["n"] or 0
    L.append(f"💼 صفقات مُغلقة: {tn}" + (f" · نجاح {t['w'] / tn * 100:.0f}% · {t['er']:+.2f}R" if tn else ""))
    if rep["best"]:
        L.append("🏆 " + " · ".join(f"{e(d)}={e(k)} {w / n_ * 100:.0f}% ({n_})" for d, k, n_, w, _ in rep["best"]))
    if rep["worst"]:
        L.append("⚠️ " + " · ".join(f"{e(d)}={e(k)} {w / n_ * 100:.0f}% ({n_})" for d, k, n_, w, _ in rep["worst"]))
    cal = rep["cal"]
    if cal and (cal["flex"] or cal["strict"]):
        L.append(f"🎚 معايرة ذاتية: A≥{cal['strict'] or '—'} · B≥{cal['flex'] or '—'}  (من {cal['n']} ملاحظة)")
    elif n:
        L.append("🎚 المعايرة تنتظر المزيد من الملاحظات")
    if rep["wallets"]:
        L.append("🐋 " + " · ".join(f"{e(w['wallet'][:14])} {w['w'] / w['n'] * 100:.0f}% (n={w['n']})" for w in rep["wallets"]))
    r = rep["rot"]
    if r["n"]:
        L.append(f"🔭 توقعات الانتقال: {r['h'] or 0}/{r['n']} صحيحة")
    L.append(f"🧠 دروس مطبَّقة على الدرجة: {rep['adj_n']}")
    c = rep["counts"]
    L += ["", f"🗄 DB: {c['runs']} تشغيلة · {c['observations']} ملاحظة · {c['trades']} صفقة · {c['sector_scans']} مسح قطاع",
          f"⏱ {now_label(tz)}", "<i>⚠️ تعلّم إحصائي من عينات محدودة — لا يضمن أداءً مستقبلياً</i>"]
    return safe_join(L, 3900)


# ======================================================================
# engine
# ======================================================================
STABLE_SYMBOLS = {
    "USDT", "USDC", "DAI", "FDUSD", "TUSD", "USDE", "USDS", "PYUSD", "USDD", "BUSD", "SUSD", "FRAX",
    "LUSD", "USD0", "USD1", "GUSD", "USDP", "CRVUSD", "EURC", "EURT", "XAUT", "PAXG",
}


def is_stable(c: Coin) -> bool:
    if c.symbol in STABLE_SYMBOLS:
        return True
    return (0.97 < c.price < 1.03 and abs(c.ch24h or 0.0) < 0.6 and abs(c.ch7d or 0.0) < 1.0
            and c.mcap > 0 and c.volume / c.mcap > 0)  # ربط سعري ثابت بالدولار


def coin_to_row(c: Coin) -> dict:
    return {"id": c.id, "symbol": c.symbol, "name": c.name, "price": c.price, "mcap": c.mcap, "volume": c.volume,
            "ch1h": c.ch1h, "ch24h": c.ch24h, "ch7d": c.ch7d, "spark": [float(f"{x:.6g}") for x in c.spark]}


def row_to_coin(r) -> Optional[Coin]:
    try:
        return Coin(id=r["id"], symbol=r["symbol"], name=r["name"], price=float(r["price"]), mcap=float(r["mcap"]),
                    volume=float(r["volume"]), ch1h=r.get("ch1h"), ch24h=r.get("ch24h"), ch7d=r.get("ch7d"),
                    spark=list(r.get("spark") or []))
    except (KeyError, TypeError, ValueError):
        return None


class Budget:
    """ميزانية طلبات CoinGecko (الخطة المجانية Demo = 10,000 طلب/شهر): دلو رموز يمتلئ ببطء.

    كل طلب يستهلك رمزاً. عند نفاد الرموز يعمل الرادار على آخر بيانات محفوظة في الكاش بدل التوقف.
    """
    CAP = 40.0

    def __init__(self, state_data: dict, cfg, now: float, monthly: Optional[float] = None):
        b = state_data.setdefault("cg", {"tokens": 30.0, "ts": None, "month": "", "used": 0})
        self.b = b
        self.monthly = float(monthly if monthly is not None else cfg.get("coingecko.monthly_budget"))
        rate = self.monthly / (30.0 * 86400.0)
        if b.get("ts"):
            b["tokens"] = min(self.CAP, float(b.get("tokens", 0.0)) + max(0.0, now - b["ts"]) * rate)
        b["ts"] = now
        month = time.strftime("%Y-%m", time.gmtime(now))
        if b.get("month") != month:
            b["month"], b["used"] = month, 0

    def take(self, n: float = 1.0, force: bool = False) -> bool:
        """force=True للطلبات الأساسية الرخيصة (لقطة السوق، السيولة العالمية): تُنفَّذ حتى لو نفد الرصيد مؤقتاً."""
        if self.b["tokens"] >= n or force:
            self.b["tokens"] -= n
            self.b["used"] += int(n)
            return True
        return False


def estimate_paprika_usage(cfg) -> dict:
    month = 144 * 30 + 31 + 60  # لقطة كل تشغيلة + وسوم يومياً + هامش
    budget = float(cfg.get("paprika.monthly_budget"))
    return {"per_month": month, "budget": budget, "limit": 20000, "ok": month <= budget}


def estimate_cg_usage(cfg, live_ok: bool) -> dict:
    """حساب استهلاك CoinGecko الشهري المتوقع مقابل الحد المجاني (10,000)."""
    groups = len(cfg.sectors) + 1  # + العملات الأم
    minutes = float(cfg.get("coingecko.refresh_minutes_live" if live_ok else "coingecko.refresh_minutes_nolive"))
    refreshes_day = 1440.0 / max(minutes, 1.0)
    eco_day = min(len(cfg.ecosystems), int(cfg.get("waterfall.max_triggers"))) * refreshes_day * 0.15  # الأنظمة المفعَّلة فقط
    day = groups * refreshes_day + eco_day + 24.0 + 1.0  # + trending كل ساعة + قائمة الفئات
    month = day * 30.0
    budget = float(cfg.get("coingecko.monthly_budget"))
    return {"groups": groups, "per_day": round(day), "per_month": round(month), "budget": budget,
            "limit": 10000, "ok": month <= budget, "note": "الميزانية تضبط التوزيع تلقائياً؛ الفائض يعمل من الكاش"}


class HLWhales:
    """حيتان Hyperliquid (مجاني بلا مفتاح): محافظ **رابحة** (أعلى ربح 30 يوماً) و**خاسرة** (أكبر خسارة) ومراكزهما المفتوحة.
    الرابحون Long جماعياً = «اشترِ معهم» (بشرط سيولة داخلة)، والخاسرون يميلون Long = حذر، وإغلاق الرابحين = «اخرج معهم»."""

    LB = "https://stats-data.hyperliquid.xyz/Mainnet/leaderboard"
    INFO = "https://api.hyperliquid.xyz/info"

    def __init__(self, http, cfg, state_data: dict):
        self.http = http
        self.c = cfg.get("hl")
        self.st = state_data.setdefault("hl", {})
        for k, v in {"lb": [], "lbl": [], "lb_ts": 0, "pos": {}, "pos_ts": {}, "cursor": 0, "events": []}.items():
            self.st.setdefault(k, v)
        self.errors = 0

    def positions(self, addr: str) -> Optional[dict]:
        d = self.http.post_json(self.INFO, {"type": "clearinghouseState", "user": addr}, quiet=True, retries=1)
        if not isinstance(d, dict) or "assetPositions" not in d:
            return None
        out: dict = {}
        for ap in d.get("assetPositions") or []:
            try:
                p = ap["position"]
                szi, val = to_float(p.get("szi")), to_float(p.get("positionValue"))
                if szi and val:
                    out[str(p["coin"]).upper()] = val if szi > 0 else -val
            except (KeyError, TypeError):
                continue
        return out

    def leaderboard(self, now: float) -> None:
        st = self.st
        if now - st["lb_ts"] <= 86400 and st["lb"]:
            return
        d = self.http.get_json(self.LB, quiet=True, retries=1)
        rows = d.get("leaderboardRows") if isinstance(d, dict) else (d if isinstance(d, list) else None)
        win, lose = [], []
        for r in rows or []:
            try:
                addr = str(r["ethAddress"]).lower()
                perf = {k: v for k, v in (r.get("windowPerformances") or [])}
                pnl = to_float((perf.get("month") or {}).get("pnl")) or 0.0
                acct = to_float(r.get("accountValue")) or 0.0
            except (KeyError, TypeError, ValueError):
                continue
            if not EVM_ADDR.match(addr) or acct < float(self.c["min_account"]):
                continue
            if pnl >= float(self.c["min_pnl"]):
                win.append((pnl, addr))
            elif pnl <= -float(self.c["min_loss"]):
                lose.append((pnl, addr))
        win.sort(reverse=True)
        lose.sort()
        if win:
            st["lb"] = [a for _, a in win[: int(self.c["top_n"])]]
            st["lbl"] = [a for _, a in lose[: int(self.c["top_n_lose"])]]
            st["lb_ts"] = now

    def group(self, addr: str) -> str:
        return "w" if addr in self.st["lb"] else "l"

    def refresh(self, now: float, time_left: float = 300.0) -> None:
        st = self.st
        self.leaderboard(now)
        allw = st["lb"] + st["lbl"]
        if not allw:
            return
        k, cur = int(self.c["poll_per_run"]), st["cursor"] % len(allw)
        batch = [allw[(cur + i) % len(allw)] for i in range(min(k, len(allw)))]
        st["cursor"] = (cur + k) % len(allw)
        minpos, t0 = float(self.c["min_position"]), time.time()
        for addr in batch:
            if time.time() - t0 > min(60.0, time_left):
                break
            pos = self.positions(addr)
            if pos is None:
                self.errors += 1
                continue
            prev, grp = st["pos"].get(addr, {}), self.group(addr)
            for coin, usd in pos.items():
                p0 = prev.get(coin, 0.0)
                if abs(usd) >= minpos and (p0 == 0 or abs(usd) >= abs(p0) * 1.3) and (p0 == 0 or (usd > 0) == (p0 > 0)):
                    st["events"].append([now, coin, 1 if usd > 0 else -1, usd, "open", addr, grp])
            for coin, p0 in prev.items():
                if abs(p0) >= minpos and (coin not in pos or abs(pos[coin]) <= abs(p0) * 0.5):
                    st["events"].append([now, coin, 1 if p0 > 0 else -1, p0, "close", addr, grp])
            st["pos"][addr] = pos
            st["pos_ts"][addr] = now
        st["events"] = [e for e in st["events"] if now - e[0] <= 86400][-600:]
        keep = set(allw)
        for a in [a for a in st["pos"] if a not in keep]:
            st["pos"].pop(a, None)
            st["pos_ts"].pop(a, None)

    def _agg(self, now: float) -> dict:
        """تجميع مراكز كل عملة: الرابحون (w) والخاسرون (l)."""
        st, out = self.st, {}
        for addr, pos in st["pos"].items():
            if now - st["pos_ts"].get(addr, 0) > 3 * 3600:
                continue
            g = self.group(addr)
            for coin, v in pos.items():
                name = coin[1:] if coin.startswith("K") and len(coin) > 3 else coin
                a = out.setdefault(name, {"w_longs": 0, "w_shorts": 0, "w_net": 0.0, "l_longs": 0, "l_shorts": 0, "l_net": 0.0,
                                          "opens": 0, "closes": 0})
                a[f"{g}_longs"] += 1 if v > 0 else 0
                a[f"{g}_shorts"] += 1 if v < 0 else 0
                a[f"{g}_net"] += v
        for e in st["events"]:
            if now - e[0] >= 6 * 3600 or (len(e) > 6 and e[6] != "w") or e[2] != 1:
                continue
            name = e[1][1:] if e[1].startswith("K") and len(e[1]) > 3 else e[1]
            if name in out:
                out[name]["opens" if e[4] == "open" else "closes"] += 1
        return out

    def signal(self, symbol: str, now: float) -> Optional[dict]:
        a = self._agg(now).get(symbol.upper().lstrip("K") if symbol.upper().startswith("K") and len(symbol) > 3 else symbol.upper())
        if not a or not (a["w_longs"] or a["w_shorts"] or a["l_longs"] or a["l_shorts"] or a["opens"] or a["closes"]):
            return None
        return {"longs": a["w_longs"], "shorts": a["w_shorts"], "net": a["w_net"], "opens": a["opens"], "closes": a["closes"],
                "l_longs": a["l_longs"], "l_shorts": a["l_shorts"], "l_net": a["l_net"]}

    def ranking(self, now: float, top: int = 4) -> dict:
        """ترتيب العملات: أين يميل الرابحون Long/Short، وأين يميل الخاسرون، وما فُتح حديثاً."""
        agg = self._agg(now)
        mk = lambda key, flt, rev: sorted(((k, v) for k, v in agg.items() if flt(v)), key=key, reverse=rev)[:top]  # noqa: E731
        return {"long": mk(lambda kv: (kv[1]["w_longs"], kv[1]["w_net"]), lambda v: v["w_longs"] >= 2 and v["w_net"] > 0, True),
                "short": mk(lambda kv: (kv[1]["w_shorts"], -kv[1]["w_net"]), lambda v: v["w_shorts"] >= 2 and v["w_net"] < 0, True),
                "fresh": mk(lambda kv: kv[1]["opens"], lambda v: v["opens"] >= 1, True),
                "losers_long": mk(lambda kv: kv[1]["l_net"], lambda v: v["l_longs"] >= 2 and v["l_net"] > 0, True),
                "losers_short": mk(lambda kv: -kv[1]["l_net"], lambda v: v["l_shorts"] >= 2 and v["l_net"] < 0, True)}, agg


def flow_index(heat: float, att: Optional[float], breadth: Optional[float]) -> float:
    """مؤشر تدفق السيولة للقطاع: الحرارة + تسارع الانتباه + اتساع الصعود (يُقارن بين الفحوصات المتتالية)."""
    a = (att - 1.0) if att is not None else 0.0
    return float(heat) + 4.0 * max(-1.0, min(3.0, a)) + 3.0 * ((breadth if breadth is not None else 0.5) - 0.5)


def _streaks(vals: list, eps: float) -> tuple:
    """عدد الارتفاعات أو الانخفاضات المتتالية في ذيل السلسلة: (up, down)."""
    up = down = 0
    for i in range(len(vals) - 1, 0, -1):
        d = vals[i] - vals[i - 1]
        if d > eps and down == 0:
            up += 1
        elif d < -eps and up == 0:
            down += 1
        else:
            break
    return up, down


def _value_at(hist: list, now: float, hours: float) -> Optional[float]:
    """قيمة أقرب لقطة قبل ~hours ساعة (بتسامح 45% من المدة، لا أقل من 20 دقيقة)."""
    target, tol = now - hours * 3600, max(1200.0, hours * 3600 * 0.45)
    best = min(hist, key=lambda h: abs(h[0] - target), default=None)
    return best[1] if best and abs(best[0] - target) <= tol else None


class Trends:
    """يقارن الفحص الحالي بالفحوص السابقة المخزّنة في SQL: من يرتفع باستمرار؟ من يخرج منه المال؟"""

    def __init__(self, db, cfg):
        self.db, self.keep = db, int(cfg.get("report.history_scans"))
        self.sec: dict = {}
        self.chain: dict = {}

    def load(self, now: float) -> None:
        cut = now - 8 * 3600
        for r in self.db.q("SELECT sector, ts, heat, breadth, att FROM sector_scans WHERE ts >= ? ORDER BY ts", (cut,)):
            self.sec.setdefault(r["sector"], []).append((r["ts"], flow_index(r["heat"] or 0.0, r["att"], r["breadth"])))
        for r in self.db.q("SELECT chain, ts, score FROM chain_scans WHERE ts >= ? ORDER BY ts", (cut,)):
            if r["score"] is not None:
                self.chain.setdefault(r["chain"], []).append((r["ts"], float(r["score"])))

    @staticmethod
    def _trend(hist: list, now_val: float, now: float, eps: float) -> dict:
        hist = hist[-60:]
        vals = [v for _, v in hist] + [now_val]
        up, down = _streaks(vals, eps)
        h1, h3 = _value_at(hist, now, 1.0), _value_at(hist, now, 3.0)
        return {"n": len(vals), "d1": (now_val - vals[-2]) if len(vals) >= 2 else None,
                "d1h": (now_val - h1) if h1 is not None else None, "d3h": (now_val - h3) if h3 is not None else None,
                "up": up, "down": down}

    def sector(self, key: str, now_val: float, now: float) -> dict:
        return self._trend(self.sec.get(key, []), now_val, now, 0.2)

    def chain_trend(self, key: str, now_val: float, now: float) -> dict:
        return self._trend(self.chain.get(key, []), now_val, now, 0.5)


STATUS_ICON = {"INFLOW": "🟢", "NEW_IN": "🔵", "FLAT": "⚪", "NEW_OUT": "🟠", "OUTFLOW": "🔴", "NEW_DATA": "⚪"}
STATUS_AR = {"INFLOW": "سيولة داخلة باستمرار", "NEW_IN": "دخول سيولة جديد", "FLAT": "مستقر", "NEW_OUT": "بدأ الخروج",
             "OUTFLOW": "سيولة خارجة باستمرار", "NEW_DATA": "جارٍ جمع التاريخ"}
STAGE_W = {"leaders": 0.8, "broadening": 1.0, "running": 0.6, "quiet": 0.4, "late": 0.2, "cooling": 0.0}


def flow_status(t: dict, strong: float) -> str:
    """حالة التدفق من الاتجاه المقارن بين الفحوص: داخلة باستمرار / دخول جديد / مستقر / بدأ الخروج / خارجة باستمرار."""
    if t["n"] < 3:
        return "NEW_DATA"
    ref = t["d1h"] if t["d1h"] is not None else (t["d1"] or 0.0)
    if t["up"] >= 3 and ref > 0:
        return "INFLOW"
    if t["down"] >= 3 and ref < 0:
        return "OUTFLOW"
    if ref >= strong and t["up"] >= 1:
        return "NEW_IN"
    if ref <= -strong and t["down"] >= 1:
        return "NEW_OUT"
    return "FLAT"


def rank_sectors(stats: dict, trends: Trends, forecast: dict, now: float) -> list:
    """ترتيب القطاعات حسب الأقرب للصعود: زخم التدفق + استمراره + مرحلة الموجة + توقع الانتقال + تسارع الانتباه."""
    rows = []
    for key, st in stats.items():
        fi = flow_index(st["heat"], st.get("att_ratio"), st["breadth"])
        t = trends.sector(key, fi, now)
        ref = t["d1h"] if t["d1h"] is not None else (t["d1"] or 0.0)
        mom = max(-1.0, min(1.0, ref / 3.0))
        persist = max(-1.0, min(1.0, (t["up"] - t["down"]) / 4.0))
        att = clip(((st.get("att_ratio") or 1.0) - 1.0) / 2.0)
        fc = float(forecast.get(key, 0.0))
        score = 100.0 * (0.30 * (mom + 1) / 2 + 0.20 * (persist + 1) / 2 + 0.20 * STAGE_W.get(st.get("stage"), 0.4) + 0.20 * fc + 0.10 * att)
        rows.append({"key": key, "label": st["label"].split("·")[0].strip(), "score": score, "status": flow_status(t, 1.0),
                     "heat": st["heat"], "stage": st.get("stage"), "t": t, "fc": fc, "fi": fi})
    rows.sort(key=lambda r: -r["score"])
    return rows


def rank_chains(chainflow: dict, trends: Trends, deploy: list, now: float) -> list:
    shares = {str(d["chain"]).lower(): (d.get("of_global") if d.get("of_global") is not None else d["share"]) for d in deploy or []}
    rows = []
    for key, v in chainflow.items():
        t = trends.chain_trend(key, v["score"], now)
        ref = t["d1h"] if t["d1h"] is not None else (t["d1"] or 0.0)
        mom = max(-1.0, min(1.0, ref / 5.0))
        persist = max(-1.0, min(1.0, (t["up"] - t["down"]) / 4.0))
        sh = shares.get(str(v["label"]).lower(), 0.0)
        score = 100.0 * (0.50 * v["score"] / 100.0 + 0.25 * (mom + 1) / 2 + 0.15 * (persist + 1) / 2 + 0.10 * clip(sh * 2.0))
        rows.append({"key": key, "label": v["label"], "score": score, "level": v["score"], "status": flow_status(t, 3.0), "t": t})
    rows.sort(key=lambda r: -r["score"])
    return rows


class Services:
    """حاوية المزوّدين (تسهّل الاختبار بمزوّدين وهميين)."""

    NAMES = ("cg", "llama", "dex", "ex", "xfer", "sol", "news", "judge", "notifier", "know", "eth", "macro", "db", "http")

    def __init__(self, **kw):
        for k in self.NAMES:
            setattr(self, k, kw.get(k))


class Discovery:
    """اكتشاف محافظ ذكية تلقائياً: أوائل المشترين الكبار لعملات نجحت إشاراتنا عليها (أي شبكة EVM)؛ من يتكرر يُضاف للمراقبة."""

    def __init__(self, cfg, state_data: dict, eth, rpc=None):
        self.c = cfg.get("discovery")
        self.d = state_data.setdefault("discovery", {})
        self.eth, self.rpc = eth, rpc
        self.exchanges = {str(a).lower() for a in (cfg.whales.get("exchanges") or {}).values()} | set(LABELS["cex"]) | set(LABELS["router"])
        self.known = {str(w.get("address", "")).lower() for w in (cfg.whales.get("wallets") or [])} | set(LABELS["mm"])

    def on_win(self, pos: dict) -> int:
        ct = pos.get("contract")
        if not (self.c.get("enabled") and ct and ct.get("addr") and ct.get("chain")):
            return 0
        chain, t0, txs = ct["chain"], int(pos["ts"]), None
        if self.eth and chain == "ethereum":
            b0, b1 = self.eth.block_by_time(1, t0 - 3 * 3600), self.eth.block_by_time(1, t0)
            if b0 and b1:
                txs = self.eth.token_transfers(1, contract=ct["addr"], offset=300, startblock=b0, endblock=b1, sort="asc")
        if txs is None and self.rpc:
            txs = self.rpc.token_window(chain, ct["addr"], t0 - 3 * 3600, t0, time.time())
        if not txs:
            return 0
        net: dict = {}
        for t in txs:
            try:
                amt = int(t["value"]) / (10 ** int(t.get("tokenDecimal") or 0))
            except (KeyError, TypeError, ValueError):
                continue
            frm, to = str(t.get("from", "")).lower(), str(t.get("to", "")).lower()
            net[to] = net.get(to, 0.0) + amt
            net[frm] = net.get(frm, 0.0) - amt
        skip = {"0x" + "0" * 40, ct["addr"].lower(), str(ct.get("pair", "")).lower()} | self.exchanges | self.known
        added = 0
        for addr, amt in net.items():
            if addr in skip or not addr.startswith("0x") or amt <= 0 or amt * pos["entry"] < self.c["min_usd"]:
                continue
            rec = self.d.setdefault(addr, {"hits": 0, "tokens": [], "chain": chain})
            if pos["symbol"] not in rec["tokens"]:
                rec["tokens"].append(pos["symbol"])
                rec["hits"] += 1
                added += 1
        if len(self.d) > 400:  # حماية حجم الحالة
            for a in sorted(self.d, key=lambda x: self.d[x]["hits"])[: len(self.d) - 400]:
                del self.d[a]
        return added

    def wallets(self) -> list:
        good = [(a, r) for a, r in self.d.items() if r["hits"] >= int(self.c["min_hits"])]
        good.sort(key=lambda x: -x[1]["hits"])
        return [{"label": f"مكتشف ({'/'.join(r['tokens'][:2])})", "chain": r.get("chain", "ethereum"), "address": a,
                 "weight": float(self.c["weight"])} for a, r in good[: int(self.c["max_wallets"])]]


class Unlocks:
    """فتح التوكنات القريب (Unlocks): من config.yaml (unlocks:) أو رابط JSON خاص (UNLOCKS_URL) أو DefiLlama إن توفّر.
    لا يوجد مصدر مجاني مضمون؛ لذلك نقبل قائمتك الخاصة ونجرب DefiLlama بصمت."""

    @staticmethod
    def _ts(v) -> Optional[float]:
        if v is None:
            return None
        x = to_float(v)
        if x:
            return x / 1000.0 if x > 1e11 else x
        try:
            dt = datetime.fromisoformat(str(v).replace("Z", "+00:00"))
            return (dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)).timestamp()
        except ValueError:
            return None

    def __init__(self, http, cfg, url: Optional[str] = None):
        self.http, self.cfg, self.url = http, cfg, url

    def _rows(self, items) -> dict:
        out: dict = {}
        for it in items or []:
            try:
                sym, ts, pct = str(it["symbol"]).upper(), self._ts(it["date"]), to_float(it["pct"])
            except (KeyError, TypeError):
                continue
            if ts and pct:
                out[sym] = {"ts": ts, "pct": pct}
        return out

    def load(self, now: float, st: dict) -> dict:
        c = st.setdefault("unlocks", {"ts": 0, "map": {}})
        if now - c["ts"] < 12 * 3600 and c["map"]:
            return c["map"]
        m = self._rows(self.cfg.settings.get("unlocks"))
        if self.url:
            d = self.http.get_json(self.url, quiet=True, retries=1)
            m.update(self._rows(d if isinstance(d, list) else ((d or {}).get("unlocks") if isinstance(d, dict) else None)))
        d = self.http.get_json("https://api.llama.fi/emissions", quiet=True, retries=1)  # قد لا يتوفر مجاناً: يُتجاهل بصمت
        for it in d if isinstance(d, list) else []:
            try:
                ne = it.get("nextEvent")
                ne = ne[0] if isinstance(ne, list) and ne else ne
                ts, tok, price, mcap = self._ts(ne.get("date")), to_float(ne.get("toUnlock")), to_float(it.get("tPrice")), to_float(it.get("mcap"))
                sym = str(it.get("symbol") or "").upper()
                if sym and ts and tok and price and mcap and sym not in m:
                    m[sym] = {"ts": ts, "pct": tok * price / mcap * 100.0}
            except (AttributeError, TypeError, KeyError):
                continue
        c["ts"], c["map"] = now, m
        return m


def g_state(glob: Optional[dict]) -> Optional[str]:
    return (glob or {}).get("state")


class Engine:
    def __init__(self, cfg, state, svc, now_fn=time.time, dry_run: bool = False):
        self.cfg, self.state, self.s = cfg, state, svc
        self.now_fn, self.dry_run = now_fn, dry_run
        self.K = svc.know or Knowledge({})
        self.db = svc.db
        self.summary: dict = {"sectors": {}, "signals": [], "near_miss": [], "closed": 0, "errors": [], "warnings": [],
                              "triggers": []}
        self._vr_cache: dict = {}
        self.fresh_ids: set = set()
        self.fresh_keys: set = set()
        self.coin_index: dict = {}
        self.tickers: dict = {}
        self.live_ok = False
        self._ob_calls = 0
        self.deadline = time.time() + 600.0
        self.members: dict = {}
        self.byid: dict = {}
        self.protocols: dict = {}
        self.proto_rows: list = []
        self.ideas: list = []
        self.rank: dict = {"sectors": [], "chains": []}
        self.unlocks_map: dict = {}
        self._kl_calls = 0
        self._ls_calls = 0
        self.hl = None
        self.quant = None
        self.wallet_mult: dict = {}
        self.glob: dict = {}
        self.chain_scores: dict = {}
        self.chainflow: dict = {}
        self.deploy: list = []
        self.derivs: dict = {}
        self.chsec: list = []
        self.news_items: list = []
        self.stats: dict = {}

    def _reset(self) -> None:
        """يعيد تهيئة الحالة المؤقتة (للاستخدام خارج run() مثل الفحص والاختبار الرجعي)."""
        self.__init__(self.cfg, self.state, self.s, self.now_fn, self.dry_run)

    # ------------------------------------------------------------------ أدوات مساعدة
    def _stage(self, name: str, fn, default=None):
        """ينفّذ مرحلة؛ أي خطأ يُسجَّل ويُكمل الرادار بباقي المراحل."""
        try:
            return fn()
        except Exception as exc:
            log.exception("مرحلة %s فشلت", name)
            self.summary["errors"].append(f"{name}: {exc.__class__.__name__}: {exc}")
            return default

    def vr(self, coin: Coin) -> Optional[float]:
        if coin.id not in self._vr_cache:
            self._vr_cache[coin.id] = self.att.coin(coin, observe=coin.id in self.fresh_ids)
        return self._vr_cache[coin.id]

    def _universe(self, coins: list) -> list:
        u = self.cfg.get("universe")
        return [c for c in coins
                if c.mcap >= u["min_market_cap"] and c.volume >= u["min_volume_24h"] and not is_stable(c)]

    # ------------------------------------------------------------------ قاعدة البيانات والمحرك الكمي
    def _dbx(self, fn, *a):
        """عمليات SQL لا تُسقط التشغيلة أبداً."""
        if not self.db:
            return None
        try:
            return fn(*a)
        except Exception as exc:
            log.warning("DB: %s", exc)
            self.summary["errors"].append(f"db: {exc}")
            return None

    def _quant_start(self, now: float) -> None:
        d = self.state.data
        self.quant = Quant(self.db, self.cfg)
        q = self.quant
        q.refresh(now)
        qc = self.cfg.get("quant")
        if qc["auto_thresholds"]:
            cal = q.calibrate()
            if cal:
                d["quant"] = {"cal": cal, "ts": now}
            cal = (d.get("quant") or {}).get("cal")
            if cal:
                if cal.get("strict"):
                    self.cfg.settings["run"]["min_score"] = cal["strict"]
                if cal.get("flex"):
                    self.cfg.settings["run"]["flex_score"] = cal["flex"]
                log.info("معايرة ذاتية: A≥%s · B≥%s (من %d ملاحظة)", cal.get("strict"), cal.get("flex"), cal["n"])
        self.wallet_mult = q.wallet_mults()
        self._rot_eval(now)
        if now - d["meta"].get("last_prune", 0) > 86400:
            self.db.prune(now, float(qc["retention_days"]), float(qc["obs_days"]))
            d["meta"]["last_prune"] = now

    def _rot_eval(self, now: float) -> None:
        for r in self.db.q("SELECT id, dst FROM rotations WHERE checked = 0 AND ts < ?", (now - 24 * 3600,)):
            row = self.db.q("SELECT heat FROM sector_scans WHERE sector = ? ORDER BY ts DESC LIMIT 1", (r["dst"],))
            self.db.x("UPDATE rotations SET heat_after = ?, checked = 1 WHERE id = ?", (row[0]["heat"] if row else None, r["id"]))
        self.db.commit()

    def _db_rotation(self, fc: dict, stats: dict, now: float) -> None:
        b = fc["to"]
        if self.db.q("SELECT 1 FROM rotations WHERE src = ? AND dst = ? AND ts > ?", (fc["from"], b, now - 12 * 3600)):
            return
        self.db.x("INSERT INTO rotations VALUES(NULL,?,?,?,?,?,?,?,NULL,0)",
                  (now, fc["from"], b, fc["conf"], fc["lag_h"], fc["src"], stats.get(b, {}).get("heat")))

    def _db_wallet_events(self, events: list, now: float) -> None:
        for ev in events:
            if ev["kind"] not in ("accumulation", "exchange_outflow"):
                continue
            if self.db.q("SELECT 1 FROM wallet_events WHERE wallet = ? AND addr = ? AND ts > ?", (ev["wallet"], ev["addr"], now - 6 * 3600)):
                continue
            self.db.x("INSERT INTO wallet_events VALUES(NULL,?,?,?,?,?,?,?,?,NULL,NULL)",
                      (now, ev["wallet"], ev["chain"], ev["addr"], ev["symbol"], ev["kind"], ev["usd"], ev["info"]["price"]))
        self.db.commit()

    def _wallet_eval(self, now: float) -> None:
        """تقييم أحداث المحافظ بعد ~24 ساعة: هل ارتفع السعر؟ هذا ما يضبط وزن كل محفظة تلقائياً."""
        rows = self.db.q("SELECT id, chain, addr, price, ts FROM wallet_events WHERE label IS NULL AND ts < ? ORDER BY ts LIMIT 90",
                         (now - 20 * 3600,))
        by: dict = {}
        for r in rows:
            by.setdefault(r["chain"], []).append(r)
        for chain, lst in list(by.items())[:3]:
            info = best_by_address(self.s.dex.tokens(chain, sorted({r["addr"] for r in lst})[:30]))
            for r in lst:
                i = info.get(r["addr"])
                if i and r["price"]:
                    ret = (i["price"] / r["price"] - 1.0) * 100.0
                    self.db.x("UPDATE wallet_events SET ret24 = ?, label = ? WHERE id = ?", (ret, 1 if ret >= 2.0 else 0, r["id"]))
                elif now - r["ts"] > 72 * 3600:
                    self.db.x("UPDATE wallet_events SET label = -1 WHERE id = ?", (r["id"],))
        self.db.commit()

    def _obs_update(self, now: float) -> None:
        """يقيّم ملاحظات الظل (مرشحون لم تُفتح لهم صفقات) بالحاجز الثلاثي ويتعلم منها بوزن مخفّض."""
        qc, rr = self.cfg.get("quant"), float(self.cfg.get("risk.rr"))
        hz, samples = float(qc["shadow_horizon_h"]), []
        for o in self.db.q("SELECT * FROM observations WHERE status = 'open'"):
            age_h = (now - o["ts"]) / 3600.0
            tk = self.tickers.get(o["symbol"]) if self.tickers else None
            if not tk or not 0.6 <= tk["price"] / o["price"] <= 1.6:
                if age_h > hz * 2:
                    self.db.x("UPDATE observations SET status = 'void', exit_ts = ? WHERE id = ?", (now, o["id"]))
                continue
            p = tk["price"]
            hi, lo = max(o["hi"] or o["price"], p), min(o["lo"] or o["price"], p)
            lab = barrier_label(o["price"], p, hi, lo, o["stop_pct"], o["tgt_pct"], age_h, hz, rr)
            if lab is None:
                self.db.x("UPDATE observations SET hi = ?, lo = ? WHERE id = ?", (hi, lo, o["id"]))
                continue
            self.db.x("UPDATE observations SET status=?, exit_ts=?, ret=?, mfe=?, mae=?, r=?, y=?, hi=?, lo=? WHERE id=?",
                      (lab["status"], now, lab["ret"], (hi / o["price"] - 1) * 100, (lo / o["price"] - 1) * 100, lab["r"], lab["y"], hi, lo, o["id"]))
            if not o["opened"]:
                try:
                    samples.append((json.loads(o["features"]), lab["y"]))
                except ValueError:
                    pass
        self.db.commit()
        if samples:
            Brain(self.cfg, self.state.data).learn(samples, weight=float(qc["shadow_weight"]))
            log.info("تعلّم النموذج من %d ملاحظة ظل", len(samples))

    def _db_snapshot(self, now: float, scored: list) -> None:
        db, qc = self.db, self.cfg.get("quant")
        g = self.glob or {}
        rid = db.x("INSERT INTO runs VALUES(NULL,?,?,?,?,?,?,?,?,?,?)",
                   (now, len(self.stats), len(scored), len(self.summary["signals"]), g.get("score"), g.get("state"),
                    self.summary.get("live"), self.summary.get("threshold"), float(self.cfg.get("run.flex_score")),
                    "; ".join(self.summary["errors"])[:300])).lastrowid
        db.con.executemany("INSERT INTO sector_scans VALUES(?,?,?,?,?,?,?,?,?,?,?)",
                           [(rid, now, k, v["heat"], v["breadth"], v.get("stage"), v.get("att_ratio"), v["n"], v["median_24h"],
                             v.get("large24"), v.get("small24")) for k, v in self.stats.items()])
        db.con.executemany("INSERT INTO chain_scans VALUES(?,?,?,?,?)",
                           [(rid, now, k, v["score"], "; ".join(v["notes"][:4])) for k, v in self.chainflow.items()])
        opened = {x[1] for x in self.summary["signals"]}
        recent = {r["coin_id"] for r in db.q("SELECT coin_id FROM observations WHERE ts > ?", (now - float(qc["shadow_cooldown_h"]) * 3600,))}
        rc = self.cfg.get("risk")
        for s_, c in scored[: int(qc["shadow_top"])]:
            if c.coin.id in recent and c.coin.symbol not in opened:
                continue
            dv = c.meta.get("daily_vol") or rc["default_daily_vol"]
            stop = clip(1.2 * dv, float(rc["stop_min"]), float(rc["stop_max"]))
            st = self.stats.get(c.meta.get("sector_key") or "") or {}
            db.x("INSERT INTO observations VALUES(NULL,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'open',NULL,NULL,NULL,NULL,NULL,NULL,?,?)",
                 (rid, now, c.coin.id, c.coin.symbol, c.meta.get("sector_key") or (c.sectors[0] if c.sectors else None),
                  c.meta.get("chain"), primary_kind(c.kinds), c.meta.get("tier"), c.meta.get("state"), g.get("state"),
                  st.get("stage"), s_, c.coin.price, stop, stop * float(rc["rr"]),
                  json.dumps({k: (round(v, 3) if v is not None else None) for k, v in c.features.items()}),
                  json.dumps(c.meta.get("evidence", []), ensure_ascii=False), 1 if c.coin.symbol in opened else 0,
                  c.coin.price, c.coin.price))
        if self.hl:
            rk, agg = self.hl.ranking(now, top=1)
            top = sorted(agg.items(), key=lambda kv: -(kv[1]["w_longs"] + kv[1]["w_shorts"] + kv[1]["l_longs"] + kv[1]["l_shorts"]))[:15]
            db.con.executemany("INSERT INTO hl_snapshots VALUES(?,?,?,?,?,?,?,?,?)",
                               [(rid, now, k, v["w_longs"], v["w_shorts"], v["w_net"], v["l_longs"], v["l_shorts"], v["l_net"]) for k, v in top])
        db.commit()

    def _db_trade_open(self, pos: dict, c: Candidate) -> Optional[int]:
        g = self.glob or {}
        return self.db.x("INSERT INTO trades(ts_open, symbol, coin_id, tier, size, score, entry, stop, targets, kinds, sector, chain,"
                         " state, regime, evidence) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                         (pos["ts"], pos["symbol"], pos["coin_id"], pos["tier"], pos["size"], pos["score"], pos["entry"], pos["stop"],
                          json.dumps([t["price"] for t in pos["targets"]]), ",".join(pos["kinds"]),
                          pos.get("sector_key") or (pos["sectors"][0] if pos["sectors"] else None), pos.get("chain"),
                          c.meta.get("state"), g.get("state"), json.dumps(pos.get("evidence", []), ensure_ascii=False))).lastrowid

    def _db_trade_close(self, pos: dict, rec: dict, now: float) -> None:
        if pos.get("db"):
            r = rec["ret"] / pos["stop_pct"] if pos.get("stop_pct") else 0.0
            self.db.x("UPDATE trades SET ts_close=?, hit=?, ret=?, mfe=?, mae=?, reason=?, y=?, r=?, postmortem=? WHERE id=?",
                      (now, rec["hit"], rec["ret"], rec["mfe"], rec["mae"], rec["reason"], rec["y"], r, rec.get("pm"), pos["db"]))
            self.db.commit()

    def _send(self, text: str) -> bool:
        if self.db and text.startswith("🔴"):  # التحذيرات تُسجَّل في قاعدة البيانات
            m = re.search(r"#([A-Za-z0-9_$.-]+)", text)
            self._dbx(lambda: self.db.x("INSERT INTO warnings VALUES(NULL,?,?,?,?)", (self.now_fn(), m.group(1) if m else "?",
                                                                                       text.split("\n")[0][:60], text[:400])))
        try:
            return bool(self.s.notifier.send(text))
        except Exception as exc:
            log.error("notifier crashed: %s", exc)
            return False

    def _refresh_s(self) -> float:
        k = "coingecko.refresh_minutes_live" if self.live_ok else "coingecko.refresh_minutes_nolive"
        return float(self.cfg.get(k)) * 60

    def _max_age_s(self) -> float:
        k = "coingecko.max_cache_age_hours_live" if self.live_ok else "coingecko.max_cache_age_hours_nolive"
        return float(self.cfg.get(k)) * 3600

    def _cg_ok(self, key: str, now: float) -> bool:
        failed = self.state.data.setdefault("cg_fail", {})
        return now - failed.get(key, 0) >= float(self.cfg.get("coingecko.retry_after_fail_minutes")) * 60

    def _cg_fail(self, key: str, now: float) -> None:
        self.state.data.setdefault("cg_fail", {})[key] = now

    # ------------------------------------------------------------------ بيانات السوق (كاش + ميزانية + طبقة لحظية)
    def _valid_categories(self, now: float):
        vc = self.state.data["valid_categories"]
        if (now - vc.get("ts", 0) > 86400 or not vc.get("ids")) and self._cg_ok("categories", now) and self.budget.take():
            ids = self.s.cg.category_ids()
            if ids:
                vc["ts"], vc["ids"] = now, ids
            else:
                self._cg_fail("categories", now)
        return set(vc["ids"]) if vc.get("ids") else None

    def _get_rows(self, ck: str, fetch, now: float) -> list:
        cache = self.state.data["mcache"]
        ent = cache.get(ck)
        if (ent is None or now - ent["ts"] >= self._refresh_s()) and self._cg_ok(ck, now) and self.budget.take():
            coins = fetch()
            if coins:
                cache[ck] = {"ts": now, "coins": [coin_to_row(c) for c in coins]}
                self.fresh_keys.add(ck)
                self.fresh_ids |= {c.id for c in coins}
                return coins
            self._cg_fail(ck, now)
            log.warning("فشل تحديث %s -> استخدام الكاش", ck)
        ent = cache.get(ck)
        if not ent or now - ent["ts"] > self._max_age_s():
            return []
        out = []
        for r in ent["coins"]:
            c = row_to_coin(r)
            if c:
                c.age_h = (now - ent["ts"]) / 3600.0
                out.append(c)
        return out

    def _overlay(self, coins: list, now: float, seen: set) -> None:
        """يحدّث السعر والتغير 24س وحجم البورصة لحظياً، ويحسب تغير الساعة من لقطاتنا الخاصة."""
        if not self.tickers:
            return
        tol0 = float(self.cfg.get("live.match_tolerance"))
        keep_s = float(self.cfg.get("live.snapshot_hours")) * 3600
        px = self.state.data.setdefault("px", {})
        for c in coins:
            tk = self.tickers.get(c.symbol)
            if not tk or c.price <= 0:
                continue
            if abs(tk["price"] / c.price - 1.0) > min(0.6, tol0 + 0.012 * c.age_h):
                continue  # رمز مشترك لعملة مختلفة
            hist = px.get(c.id) or []
            c1 = None
            if hist:
                cand = min(hist, key=lambda h: abs((now - h[0]) - 3600))
                if 2400 <= now - cand[0] <= 6000 and cand[1] > 0:
                    c1 = (tk["price"] / cand[1] - 1.0) * 100.0
            c.price, c.live, c.xvol = tk["price"], True, tk["qvol"]
            c.ch1h = c1 if c1 is not None else (c.ch1h if c.age_h < 0.5 else None)
            if tk["ch24"] is not None:
                c.ch24h = tk["ch24"]
            self.coin_index[c.id] = c
            if c.id not in seen:
                seen.add(c.id)
                px[c.id] = [h for h in hist if now - h[0] <= keep_s] + [[now, tk["price"]]]

    def _load_market(self, now: float, valid) -> tuple:
        per_page = int(self.cfg.get("universe.per_page"))
        native_ids = [e["native"] for e in self.cfg.ecosystems.values() if e.get("native")]
        natives: dict = {}
        if native_ids:
            natives = {c.id: c for c in self._get_rows(
                "natives", lambda: self.s.cg.markets(ids=native_ids, per_page=len(native_ids), sparkline=False), now)}
        cache = self.state.data["mcache"]
        keys = []
        for key, sc in self.cfg.sectors.items():
            if valid is not None and sc.get("category") not in valid:
                log.warning("فئة CoinGecko غير صالحة وتم تجاهلها: %s (%s)", key, sc.get("category"))
                continue
            keys.append(key)
        keys.sort(key=lambda k: cache.get(f"s:{k}", {}).get("ts", 0))  # الأقدم بيانات أولاً
        sector_data: dict = {}
        for key in keys:
            cat = self.cfg.sectors[key].get("category")
            coins = self._universe(self._get_rows(
                f"s:{key}", lambda cat=cat: self.s.cg.markets(category=cat, per_page=per_page), now))
            if len(coins) >= 6:
                sector_data[key] = coins
            else:
                log.info("قطاع %s: بيانات غير كافية (%d)", key, len(coins))
        seen: set = set()
        self._overlay(list(natives.values()), now, seen)
        for coins in sector_data.values():
            self._overlay(coins, now, seen)
        return sector_data, natives

    def _trending(self, now: float) -> set:
        t = self.state.data["trend"]
        if (now - t.get("ts", 0) >= float(self.cfg.get("coingecko.trending_refresh_minutes")) * 60
                and self._cg_ok("trending", now) and self.budget.take()):
            ids = self.s.cg.trending()
            if ids:
                t["ts"], t["ids"] = now, sorted(ids)
            else:
                self._cg_fail("trending", now)
        return set(t.get("ids") or [])

    def _bridge_flows(self, now: float) -> dict:
        tvl = self.s.llama.chains_tvl()
        stables = self.s.llama.stablecoin_supply()
        if not tvl and not stables:
            return {}
        return bridge_update(self.state.data, tvl, stables, now, self.cfg)

    def _protocols(self, now: float) -> dict:
        p = self.state.data["protocols"]
        if now - p.get("ts", 0) >= 7200 and self._cg_ok("protocols", now):
            m = self.s.llama.protocols() or {}
            if m.get("map") or m.get("rows"):
                p["ts"], p["map"], p["rows"] = now, m.get("map", {}), m.get("rows", [])
            else:
                self._cg_fail("protocols", now)
        self.proto_rows = p.get("rows") or []
        return p.get("map") or {}

    def _news(self, now: float) -> list:
        if not self.s.news:
            return []
        n = self.state.data["news"]
        if now - n.get("ts", 0) >= 1800 and self._cg_ok("news", now):
            items = self.s.news.fetch()
            if items:
                items.sort(key=lambda x: -x["ts"])
                n["ts"], n["items"] = now, items[:300]
            else:
                self._cg_fail("news", now)
        return n.get("items") or []

    # ------------------------------------------------------------------ وضع المصدر المجاني (بلا مفتاح)
    @property
    def bulk(self) -> bool:
        return bool(getattr(self.s.cg, "bulk", False))

    def _time_left(self) -> float:
        return self.deadline - time.time()

    def _snapshot(self, now: float) -> list:
        """كل العملات بطلب واحد؛ عند الفشل نستخدم آخر لقطة محفوظة (≤ ساعتين)."""
        sn = self.state.data.setdefault("snap", {"ts": 0, "rows": []})
        coins: list = []
        if self._cg_ok("snapshot", now) and self.budget.take(force=True):
            coins = self.s.cg.snapshot()
            if coins:
                top = sorted(coins, key=lambda c: -c.mcap)[:1500]
                sn["ts"], sn["rows"] = now, [coin_to_row(c) for c in top]
                self.fresh_ids |= {c.id for c in coins}
                return coins
            self._cg_fail("snapshot", now)
        if now - sn.get("ts", 0) <= 7200:
            out = []
            for r in sn.get("rows", []):
                c = row_to_coin(r)
                if c:
                    c.age_h = (now - sn["ts"]) / 3600.0
                    out.append(c)
            return out
        return []

    def _membership(self, snap: list, now: float) -> dict:
        """عضوية القطاعات والأنظمة من وسوم CoinPaprika + فئات/شبكات DefiLlama (تُحدَّث يومياً)."""
        m = self.state.data.setdefault("members", {"ts": 0, "sectors": {}, "eco": {}, "tags": {}})
        if now - m.get("ts", 0) < 86400 and m.get("sectors") or not self._cg_ok("members", now):
            return m
        tags = self.s.cg.tags() if self.budget.take() else []
        if not tags:
            self._cg_fail("members", now)
            return m
        best: dict = {}
        for c in snap:
            if c.symbol not in best or c.mcap > best[c.symbol].mcap:
                best[c.symbol] = c
        proto = self.protocols or {}
        fetched = 0

        def ids_for(keywords: list, llama_cats: list, chain: Optional[str]) -> tuple:
            nonlocal fetched
            ids, used = set(), []
            for t in tags:
                if keywords and tag_matches(keywords, t):
                    coins = t["coins"]
                    if coins is None and fetched < 40 and self.budget.take():
                        coins, fetched = self.s.cg.tag_coins(t["id"]), fetched + 1
                    ids |= set(coins or [])
                    used.append(t["id"])
            for k, info in proto.items():
                if not k.startswith("sym:"):
                    continue
                hit = (llama_cats and info.get("cat") in llama_cats) or (chain and chain in (info.get("chains") or []))
                if hit and k[4:] in best:
                    ids.add(best[k[4:]].id)
            return sorted(ids), used

        for key, sc in self.cfg.sectors.items():
            m["sectors"][key], m["tags"][key] = ids_for(sc.get("tags") or [], sc.get("llama") or [], None)
        for key, e in self.cfg.ecosystems.items():
            m["eco"][key], m["tags"]["eco:" + key] = ids_for(e.get("tags") or [], [], e.get("chain"))
        m["ts"] = now
        return m

    def _group_coins(self, ids: list, byid: dict) -> list:
        u = self.cfg.get("universe")
        coins = [byid[i] for i in ids if i in byid]
        coins = [c for c in coins if c.mcap >= u["min_market_cap"] and c.volume >= u["min_volume_24h"] and not is_stable(c)]
        coins.sort(key=lambda c: -c.volume)
        return coins[: int(u["per_page"])]

    def _load_market_bulk(self, now: float) -> tuple:
        snap = self._snapshot(now)
        if not snap:
            return {}, {}
        byid = {c.id: c for c in snap}
        best: dict = {}
        for c in snap:
            if c.symbol not in best or c.mcap > best[c.symbol].mcap:
                best[c.symbol] = c
        natives: dict = {}
        for e in self.cfg.ecosystems.values():
            c = best.get(str(e.get("symbol") or "").upper())
            if c:
                e["native_id"] = c.id
                natives[c.id] = c
        mem = self._membership(snap, now)
        self.members = mem
        sector_data: dict = {}
        for key in self.cfg.sectors:
            coins = self._group_coins(mem.get("sectors", {}).get(key, []), byid)
            if len(coins) >= 6:
                sector_data[key] = coins
        seen: set = set()
        self._overlay(list(natives.values()), now, seen)
        for coins in sector_data.values():
            self._overlay(coins, now, seen)
        self.byid = byid
        return sector_data, natives

    def _attach_sparks(self, sector_data: dict, natives: dict, now: float) -> None:
        """يبني شموع 7 أيام (ساعية) من البورصات العامة للقطاعات الأسخن أولاً، ويحفظها مؤقتاً في الحالة."""
        kl = self.state.data.setdefault("kl", {})
        for sym in [k for k, v in kl.items() if now - v.get("ts", 0) > 3 * 86400]:
            del kl[sym]
        if not (self.live_ok and self.s.ex):
            return
        order = sorted(sector_data, key=lambda k: -(group_summary(sector_data[k])["median_24h"]))
        queue, seen = [], set()
        for key in order:
            for c in sector_data[key]:
                ent = kl.get(c.symbol)
                if c.symbol not in seen and c.symbol in self.tickers and (not ent or now - ent["ts"] > 12 * 3600):
                    seen.add(c.symbol)
                    queue.append(c.symbol)
        for _ in range(int(self.cfg.get("live.klines_per_run"))):
            if not queue or self._time_left() < 150:
                break
            sym = queue.pop(0)
            rows = self.s.ex.klines(sym, limit=170, pages=1)
            if len(rows) >= 60:
                kl[sym] = {"ts": now, "c": [float(f"{r[4]:.6g}") for r in rows]}
            else:
                kl[sym] = {"ts": now - 11 * 3600, "c": []}  # لا نعيد المحاولة قبل ساعة
        for coins in list(sector_data.values()) + [list(natives.values())]:
            for c in coins:
                ent = kl.get(c.symbol)
                if ent and len(ent["c"]) >= 49 and c.price > 0 and 0.65 <= ent["c"][-1] / c.price <= 1.55:
                    c.spark = ent["c"]

    def _eco_coins(self, t: dict, now: float) -> list:
        if self.bulk:
            return self._group_coins(self.members.get("eco", {}).get(t["key"], []), self.byid)
        cat = t["eco"].get("category")
        return self._universe(self._get_rows(
            f"e:{t['key']}", lambda: self.s.cg.markets(category=cat, per_page=int(self.cfg.get("universe.per_page"))), now))

    # ------------------------------------------------------------------ توقع انتقال السيولة
    def _rotation(self, sector_data: dict, stats: dict, now: float) -> list:
        rotation_annotate(stats, sector_data, self.state.data, now)
        if not self.cfg.get("rotation.enabled"):
            return []
        rc = self.cfg.get("rotation")
        warned = self.state.data["warned"]
        cands, sent = [], 0
        nh = []
        thr = float(self.cfg.get("waterfall.native_24h"))
        for sym in {"BTC", "ETH"} | {str(e.get("symbol")).upper() for e in self.cfg.ecosystems.values() if e.get("symbol")}:
            tk = self.tickers.get(sym) if self.tickers else None
            if tk and tk.get("ch24") is not None and tk["ch24"] >= thr:
                nh.append({"sym": sym, "ch24": tk["ch24"]})
        for fc in rotation_forecast(stats, self.K, self.cfg, now, native_hot=nh):
            lab_from = stats[fc["from"]]["label"] if fc["from"] in stats else fc["from"].replace("native:", "") + " (عملة أم)"
            self._dbx(self._db_rotation, fc, stats, now)
            b = fc["to"]
            picks = rotation_early(sector_data.get(b, []), stats[b], self.vr, self.cfg, int(rc["max_coins"]))
            if not picks:
                continue
            self.summary["rotation"] = self.summary.get("rotation", []) + [(fc["from"], b, round(fc["conf"], 2), fc["src"])]
            for score, coin, r in picks[:3]:
                cand = Candidate(coin=coin, kinds={"rotation"}, sectors=[stats[b]["label"]],
                                 src={"src": "cg", "id": coin.id})
                cand.features = {"sector": clip(fc["conf"]), "breadth": clip(stats[b]["breadth"]), "gap": 0.25,
                                 "corr": clip(fc["corr"] / 0.5), "momo": clip(max(coin.ch1h or 0.0, 0.0) / 3.0),
                                 "rotation": clip(fc["conf"] * (0.6 + 0.4 * score))}
                cand.reasons = [(1, f"🔭 توقّع انتقال سيولة من {lab_from.split('·')[0].strip()} "
                                    f"إلى {stats[b]['label'].split('·')[0].strip()} (ثقة {fc['conf'] * 100:.0f}%)")]
                cand.meta = {"att_ratio": stats[b].get("att_ratio"), "sector_key": b, "heat": stats[b]["heat"],
                             "history": [f"تاريخياً بعد ~{fc['lag_h']:.0f}س من سخونة {fc['from']} تتحرك {b} (ارتباط {fc['corr']:.2f})"]
                             if fc["src"] == "history" else None}
                if cand.meta["history"] is None:
                    del cand.meta["history"]
                cands.append(cand)
            key = f"rot:{fc['from']}>{b}"
            if sent < int(rc["max_alerts_per_run"]) and now - warned.get(key, 0) >= float(rc["cooldown_hours"]) * 3600:
                msg = format_rotation(fc, lab_from, stats[b]["label"], [(c, r) for _, c, r in picks],
                                      self.cfg.get("run.timezone"))
                if self._send(msg):
                    warned[key] = now
                    sent += 1
        return cands

    # ------------------------------------------------------------------ محركات السيولة الكلية والشبكات
    def _global_from_snapshot(self) -> Optional[dict]:
        coins = list(self.byid.values())
        tot = sum(c.mcap for c in coins)
        if tot <= 0:
            return None
        btc = max((c for c in coins if c.symbol == "BTC"), key=lambda c: c.mcap, default=None)
        return {"mcap": tot, "btc_dom": (btc.mcap / tot * 100.0) if btc else None,
                "mcap_ch24": sum(c.mcap * (c.ch24h or 0.0) for c in coins) / tot, "vol24": sum(c.volume for c in coins)}

    def _chain_tvl_growth(self) -> dict:
        agg: dict = {}
        for r in self.proto_rows:
            if len(r["chains"]) == 1 and r["d7"] is not None and r["tvl"] >= 3e6:
                a = agg.setdefault(norm_chain(r["chains"][0]), [0.0, 0.0])
                a[0] += r["tvl"] * max(-50.0, min(200.0, r["d7"]))
                a[1] += r["tvl"]
        return {k: v[0] / v[1] for k, v in agg.items() if v[1] > 0}

    def _chains_refresh(self, mc: dict, now: float) -> None:
        M = self.s.macro
        ch = mc.setdefault("chains", {})
        cc = self.cfg.get("chainflow")
        ttl, done = float(cc["refresh_hours"]) * 3600, 0
        for key in sorted(self.cfg.ecosystems, key=lambda k: ch.get(k, {}).get("ts", 0)):
            e = self.cfg.ecosystems[key]
            ent = ch.get(key)
            if ent and now - ent["ts"] < ttl:
                continue
            if done >= int(cc["max_per_run"]) or self._time_left() < 150:
                break
            if not self._cg_ok("chain:" + key, now):
                continue
            name = e.get("chain")
            slug = e.get("slug") or str(name).lower().replace(" ", "-")
            st = self._stage("stable_chart", lambda: M.stable_chart(name))
            dx = self._stage("dex_chain", lambda: M.dex(slug))
            fe = self._stage("fees_chain", lambda: M.fees(slug))
            rv = self._stage("rev_chain", lambda: M.revenue(slug))
            if not (st or dx or fe):
                self._cg_fail("chain:" + key, now)
                continue
            ch[key] = {"ts": now, "stable": st, "dex": {"c7": dx["c7"], "c1": dx["c1"], "t24": dx["t24"]} if dx else None,
                       "fees": {"c7": fe["c7"], "t24": fe["t24"], "prots": fe["prots"][:100]} if fe else None,
                       "rev": {"c7": rv["c7"]} if rv else None}
            done += 1
        repos = self.cfg.get("dev_repos", {}) or {}
        if now - mc.get("dev_ts", 0) >= 12 * 3600 and repos and self._time_left() > 200:
            dev = mc.setdefault("dev", {})
            for key, lst in repos.items():
                gs = [r["growth"] for r in (self._stage("commits", lambda repo=repo: M.commits(repo)) for repo in lst or []) if r]
                if gs:
                    dev[key] = sum(gs) / len(gs)
            mc["dev_ts"] = now

    def _macro(self, now: float) -> None:
        M = self.s.macro
        if not M or not self.cfg.get("macro.enabled"):
            return
        mc = self.state.data.setdefault("macro", {"ts": 0, "hist": [], "stable": None, "dex": None, "glob": None,
                                                  "chains": {}, "dev": {}, "dev_ts": 0})
        if self._time_left() > 120:
            self.derivs = self._stage("derivs", M.derivs, {}) or {}
            self._stage("oi_update", lambda: self._oi_update(now))
        if now - mc["ts"] >= float(self.cfg.get("macro.refresh_minutes")) * 60 and self._cg_ok("macro", now):
            mc["stable"] = self._stage("stable", M.stable_summary) or mc.get("stable")
            mc["dex"] = self._stage("dex_global", M.dex) or mc.get("dex")
            oi_l = self._stage("oi_llama", getattr(M, "open_interest", lambda: None))
            if oi_l and oi_l.get("t24"):
                mc["oi_llama"] = oi_l["t24"]
            g = None
            gs = getattr(self.s.cg, "global_stats", None)
            if gs and self.budget.take(force=True):
                g = self._stage("global", gs)
            g = g or self._global_from_snapshot()
            if g:
                mc["glob"] = g
                oi = sum(x["oi_usd"] for x in self.derivs.values() if x.get("oi_usd")) or (mc.get("oi_llama") or 0)
                mc["hist"] = [h for h in mc["hist"] if now - h["ts"] <= 9 * 86400][-220:] + [
                    {"ts": now, "mcap": g["mcap"], "dom": g.get("btc_dom"), "oi": oi or None}]
            elif not (mc["stable"] or mc["dex"]):
                self._cg_fail("macro", now)
            mc["ts"] = now
        self.glob = global_liquidity({"stable": mc.get("stable"), "glob": mc.get("glob"), "dex": mc.get("dex"),
                                      "derivs": self.derivs,
                                      "oi_total": (mc.get("oi_llama") or 0)}, mc["hist"], now)
        self._chains_refresh(mc, now)
        tvlg = self._chain_tvl_growth()
        self.chainflow, self.chain_scores, charts, fees = {}, {}, {}, {}
        for key, e in self.cfg.ecosystems.items():
            rec = mc["chains"].get(key) or {}
            cn = norm_chain(e.get("chain"))
            fl = self.flows.get(cn)
            res = chain_flow_score({"stable": rec.get("stable"), "tvl_d7": tvlg.get(cn),
                                    "dex_c7": (rec.get("dex") or {}).get("c7"), "fees_c7": (rec.get("fees") or {}).get("c7"),
                                    "rev_c7": (rec.get("rev") or {}).get("c7"), "dev_growth": mc.get("dev", {}).get(key),
                                    "bridge": fl.get("score") if fl else None})
            if res["score"] is not None and res["coverage"] >= 0.3:
                self.chainflow[key] = {**res, "label": e.get("label", key)}
                self.chain_scores[cn] = res["score"]
            if rec.get("stable"):
                charts[e.get("label", key)] = rec["stable"]
            if rec.get("fees"):
                fees[cn] = rec["fees"]
        ss = mc.get("stable") or {}
        self.deploy = stable_deployment(charts, (ss["now"] - ss["d1"]) if ss.get("d1") else None)
        self.chsec = chain_sector_matrix(self.proto_rows, fees)
        d1 = (ss["now"] - ss["d1"]) if ss.get("d1") else 0.0
        warned = self.state.data["warned"]
        if d1 >= float(self.cfg.get("macro.mint_alert_usd")) and self.deploy and now - warned.get("mint", 0) >= 24 * 3600:
            if self._send(format_mint(d1, self.deploy, self.glob, self.cfg.get("run.timezone"))):
                warned["mint"] = now

    def _chain_sector_cands(self, sector_data: dict, natives: dict) -> list:
        rc = self.cfg.get("chainflow")
        idx: dict = {}
        for coins in list(sector_data.values()) + [list(natives.values()), list(self.byid.values())]:
            for c in coins:
                if c.symbol not in idx or c.mcap > idx[c.symbol].mcap:
                    idx[c.symbol] = c
        cap = float(self.cfg.get("sector.laggard_max_24h"))
        out = []
        top = [r for r in self.chsec if r["score"] is not None and r["score"] >= rc["min_sector_score"]
               and r["g7"] >= rc["min_tvl_growth"]][: int(rc["max_groups"])]
        for g in top:
            for sym, tvl, d7 in g["syms"][:6]:
                coin = idx.get(sym)
                if not coin or coin.ch24h is None or coin.ch24h > cap or (coin.ch1h is not None and coin.ch1h < -1.5):
                    continue
                cn = norm_chain(g["chain"])
                cand = Candidate(coin=coin, kinds={"chainsector"}, sectors=[f"{g['chain']} · {g['cat']}"],
                                 src={"src": "cg", "id": coin.id})
                gap = max(0.0, 0.5 * min(d7, g["g7"]) - coin.ch24h)
                cand.features = {"sector": clip(g["g7"] / 15.0), "gap": clip(gap / 15.0),
                                 "momo": clip(max(coin.ch1h or 0.0, 0.0) / 3.0)}
                cand.reasons = [(2, f"🏗 {g['chain']} · {g['cat']}: TVL {g['g7']:+.1f}% (7أ)"
                                    + (f" · {g['fees_note']}" if g["fees_note"] else "") + " — السيولة تتجه لهذه الفئة"),
                                (7, f"TVL {sym} {d7:+.0f}% بينما سعره {coin.ch24h:+.1f}% (لم يلحق)")]
                cand.meta = {"chain": g["chain"], "gap_pct": gap or None, "heat": g["g7"], "chain_norm": cn,
                             "daily_vol": None}
                out.append(cand)
        return out

    def _path(self, c: Candidate) -> str:
        parts = []
        eco = c.meta.get("eco_key")
        if eco and eco in self.cfg.ecosystems:
            sym = self.cfg.ecosystems[eco].get("symbol")
            if sym:
                parts.append(f"{sym}↑")
        if c.meta.get("chain"):
            parts.append(str(c.meta["chain"]))
        if c.sectors:
            parts.append(c.sectors[0].split("·")[-1].strip().replace("نظام ", ""))
        parts.append("#" + c.coin.symbol)
        out = []
        for p in parts:
            if p and p not in out:
                out.append(p)
        return " ⟶ ".join(out)

    def _finalize(self, c: Candidate, now: float) -> None:
        """بعد فحص السلسلة: الحالة، التلاعب، التمويل، السيولة العالمية. تُسجَّل كتعديلات قابلة للتفسير."""
        coin, adj = c.coin, []
        dex = c.meta.get("dex")
        r = self.vr(coin) if c.src.get("src") == "cg" else None
        cn = norm_chain(c.meta.get("chain") or (dex or {}).get("chain") or "")
        cs = self.chain_scores.get(cn)
        if cs is not None and c.features.get("chain") is None:
            c.features["chain"] = clip(cs / 100.0)
        qc = self.cfg.get("quality")
        manip = manipulation_risk(coin, dex, now)
        c.meta["manip"] = manip
        if manip["risk"] >= qc["block_manip"]:
            c.meta["blocked"] = True
        elif manip["risk"] >= qc["warn_manip"]:
            adj.append(("خطر تلاعب", -8.0))
        st = classify_state(coin.ch24h or 0.0, coin.ch1h, r, c.meta.get("whale_usd", 0.0), cs, dex,
                            whale_inflow=bool(c.meta.get("whale_inflow")))
        c.meta["state"] = st
        if st == "DISTRIBUTION":
            c.meta["blocked"] = True
        else:
            pts = {"SEEDING": 4.0, "IGNITION": 3.0, "MARKUP": -6.0, "DORMANT": 0.0}[st]
            if pts:
                adj.append((f"حالة {st}", pts))
        fund = self.derivs.get(coin.symbol)
        if fund and fund.get("funding") is not None:
            c.meta["funding"] = fund["funding"]
            if fund["funding"] > float(qc["hot_funding"]):
                adj.append(("تمويل محموم", -4.0))
        self._deriv_signals(c, adj, now)
        self._hl_signal(c, adj, now)
        u = self.unlocks_map.get(coin.symbol)
        uc = self.cfg.get("unlock")
        if u and 0 <= u["ts"] - now <= float(uc["days"]) * 86400:
            c.meta["unlock"] = u
            days_left = (u["ts"] - now) / 86400.0
            if u["pct"] >= float(uc["block_pct"]):
                c.meta["blocked"] = True
                c.meta["why_blocked"] = f"فتح توكنات {u['pct']:.1f}% بعد {days_left:.0f} يوم"
                log.info("حُجبت %s: %s", coin.symbol, c.meta["why_blocked"])
            elif u["pct"] >= float(uc["warn_pct"]):
                adj.append((f"فتح توكنات {u['pct']:.1f}% بعد {days_left:.0f}ي", -5.0))
        g = self.glob.get("score")
        if g is not None:
            m = round((g - 50.0) / 50.0 * float(qc["macro_max"]), 1)
            if abs(m) >= 0.5:
                adj.append(("السيولة العالمية", m))
        c.features["accum"] = absorption_score(r, coin.ch1h, coin.ch24h) if r is not None else None
        self._klines_features(c, adj)
        ri = self._rank_info(c.meta.get("sector_key"))
        if ri and ri["status"] in ("INFLOW", "NEW_IN") and ri["score"] >= float(self.cfg.get("report.min_rank_score")):
            adj.append(("قطاع في صدارة الترتيب", float(self.cfg.get("report.rank_adj"))))
        c.meta["evidence"] = self._evidence(c)
        if self.quant:
            adj += self.quant.adjust(c, g_state(self.glob), (self.stats.get(c.meta.get("sector_key") or "") or {}).get("stage"))
        c.meta["adj"] = adj

    def _klines_features(self, c: Candidate, adj: list) -> None:
        """VWAP (يومي/أسبوعي) وCVD الحقيقي من شموع البورصة لأفضل المرشحين: يحسّنان نقطة الدخول والتجميع الحقيقي."""
        coin = c.coin
        if not (self.live_ok and self.s.ex and coin.symbol in self.tickers):
            return
        if self._kl_calls >= int(self.cfg.get("quality.klines_top")):
            return
        self._kl_calls += 1
        rows = self._stage("klines", lambda: self.s.ex.klines(coin.symbol, limit=170, pages=1))
        if not rows or len(rows) < 48:
            return
        vw, cv = vwap_stats(rows), cvd_stats(rows)
        c.meta["vw"], c.meta["cvd"] = vw, cv
        if vw and vw["sd24"] > 0:
            z = (coin.price - vw["vw24"]) / vw["sd24"]
            c.meta["vw_z"] = z
            if z >= 2.0:
                adj.append(("ممتد فوق VWAP", -4.0))
            elif z <= -0.5 and cv and cv["cvd6"] > 0.03:
                adj.append(("أسفل VWAP مع شراء فاعل", 2.0))
        if cv:
            if abs(coin.ch24h or 0.0) < 3.0 and cv["cvd6"] >= 0.06:
                c.features["accum"] = max(c.features.get("accum") or 0.0, clip(cv["cvd6"] / 0.15))
                adj.append(("CVD: تجميع حقيقي", 3.0))
                c.reasons.append((5, f"📈 CVD +{cv['cvd6'] * 100:.0f}% شراء فاعل مع سعر ثابت (تجميع حقيقي)"))
            elif (coin.ch24h or 0.0) >= 3.0 and cv["cvd6"] <= -0.08:
                adj.append(("ضغط بيع فاعل (CVD)", -4.0))
                c.meta["cvd_neg"] = True

    def _oi_update(self, now: float) -> None:
        oi = self.state.data.setdefault("oi", {})
        for sym, v in self.derivs.items():
            u = v.get("oi_usd")
            if u and u >= 3e6:
                h = oi.setdefault(sym, [])
                if not h or now - h[-1][0] >= 1500:
                    h.append([now, u])
                    oi[sym] = h[-60:]

    def _oi_chg(self, sym: str, hours: float, now: float) -> Optional[float]:
        h = self.state.data.get("oi", {}).get(sym)
        if not h or len(h) < 2:
            return None
        target = now - hours * 3600
        ref = min(h, key=lambda x: abs(x[0] - target))
        if abs(ref[0] - target) > hours * 3600 * 0.5 or ref[1] <= 0:
            return None
        return (h[-1][1] / ref[1] - 1.0) * 100.0

    def _deriv_signals(self, c: Candidate, adj: list, now: float) -> None:
        """العقود الآجلة: OI صاعد + سعر ثابت + تمويل هادئ = تجميع؛ OI يقفز + تمويل مرتفع + سعر صاعد = رافعة جماعية (تصريف)."""
        coin, qc = c.coin, self.cfg.get("quality")
        d = self.derivs.get(coin.symbol)
        if not d:
            return
        f, chg6 = d.get("funding"), self._oi_chg(coin.symbol, 6, now)
        ch24 = coin.ch24h or 0.0
        c.meta["deriv"] = {"funding": f, "oi_usd": d.get("oi_usd"), "oi_chg6": chg6}
        if chg6 is not None and chg6 >= 8.0 and ch24 <= 3.0 and (coin.ch1h or 0.0) >= -1.0 and (f is None or f <= 20.0):
            adj.append(("OI↑ مع سعر ثابت وتمويل هادئ", 3.0))
            c.features["accum"] = max(c.features.get("accum") or 0.0, 0.6)
            c.reasons.append((5, f"📊 الفائدة المفتوحة +{chg6:.0f}% (6س) والسعر ثابت وتمويل هادئ: تجميع آجل"))
        elif chg6 is not None and ch24 >= 5.0 and chg6 >= 15.0 and f is not None and f >= 50.0:
            adj.append(("رافعة جماعية (OI↑ + تمويل مرتفع)", -6.0))
            c.meta["lev_hot"] = True
        if self.s.macro and hasattr(self.s.macro, "longshort") and self._ls_calls < int(qc.get("ls_top", 4)) and self.live_ok:
            self._ls_calls += 1
            ratio = self._stage("longshort", lambda: self.s.macro.longshort(coin.symbol))
            if ratio:
                c.meta["deriv"]["ls"] = ratio
                if ratio >= 2.5:
                    adj.append(("لونغ مزدحم (Long/Short)", -3.0))
                elif ratio <= 0.8 and ch24 >= -1.0:
                    adj.append(("شورت مزدحم: وقود صعود محتمل", 2.0))

    def _hl_signal(self, c: Candidate, adj: list, now: float) -> None:
        hl = self.hl.signal(c.coin.symbol, now) if self.hl else None
        if not hl:
            return
        hc = self.cfg.get("hl")
        c.meta["hl"] = hl
        ml, mn = int(hc["min_long"]), float(hc["min_net"])
        if hl["longs"] >= ml and hl["net"] >= mn:
            c.features["whale"] = max(c.features.get("whale") or 0.0, clip(hl["net"] / 2_000_000.0))
            c.kinds.add("whale")
            c.reasons.append((0, f"🐋 Hyperliquid: {hl['longs']} من أفضل المتداولين ربحاً Long ({fmt_usd(hl['net'])})"
                                 + (f" · {hl['opens']} فتحوا حديثاً" if hl["opens"] else "")))
            adj.append(("حيتان Hyperliquid Long", 3.0))
        elif hl["shorts"] >= ml and hl["net"] <= -mn:
            adj.append(("حيتان Hyperliquid Short", -5.0))
            c.meta["hl_avoid"] = True
        if hl["l_net"] >= 3 * mn and hl["longs"] < ml:
            adj.append(("الخاسرون يميلون Long (حذر)", -3.0))
        elif hl["l_net"] <= -3 * mn and hl["shorts"] < ml:
            adj.append(("الخاسرون Short: وقود صعود محتمل", 2.0))

    LIQ_TAGS = {"قطاع ساخن", "شبكة قوية", "حجم مرتفع", "تجميع صامت", "ضغط شراء", "تدفق مستقرات", "قطاع متوقع صعوده",
                "سيولة الشبكة داخلة", "انتقال متوقع"}

    def _hl_gate(self, c: Candidate, ev: list) -> Optional[str]:
        """ربط حيتان Hyperliquid بسيولة الأداة: صفقة مدفوعة بالحيتان تُفتح فقط إن كانت سيولة تدخل، وإلا نتجنّب."""
        if c.meta.get("hl_avoid"):
            return "حيتان Hyperliquid رابحة تميل Short"
        if c.meta.get("hl_driven") and not any(t in self.LIQ_TAGS for t in ev):
            return "حيتان Hyperliquid Long لكن بلا سيولة داخلة تؤكدها"
        return None

    def _hl_candidates(self, sector_data: dict, natives: dict) -> list:
        """عملات يميل الرابحون Long عليها (أو فتحوا حديثاً): مرشحون للدخول المبكر إن أكدتهم سيولة الأداة."""
        if not self.hl:
            return []
        hc, now = self.cfg.get("hl"), self.now_fn()
        rk, agg = self.hl.ranking(now, top=8)
        idx: dict = {}
        for coins in list(sector_data.values()) + [list(natives.values()), list(self.byid.values())]:
            for c in coins:
                if c.symbol not in idx or c.mcap > idx[c.symbol].mcap:
                    idx[c.symbol] = c
        cap = float(self.cfg.get("gates.flex_max_24h"))
        out = []
        for sym, a in rk["long"] + [x for x in rk["fresh"] if x[0] not in {k for k, _ in rk["long"]}]:
            coin = idx.get(sym)
            if not coin or coin.ch24h is None or coin.ch24h > cap or (coin.ch1h is not None and coin.ch1h < -1.5):
                continue
            if not (a["w_longs"] >= int(hc["min_long"]) and (a["opens"] >= 1 or a["w_net"] >= float(hc["min_net"]))):
                continue
            cand = Candidate(coin=coin, kinds={"whale", "hl"}, sectors=["حيتان Hyperliquid"], src={"src": "cg", "id": coin.id})
            cand.features = {"whale": clip(a["w_net"] / 2_000_000.0), "momo": clip(max(coin.ch1h or 0.0, 0.0) / 3.0)}
            cand.reasons = [(0, f"🐋 Hyperliquid: {a['w_longs']} رابحين Long ({fmt_usd(a['w_net'])})"
                                + (f" · {a['opens']} فتحوا حديثاً" if a["opens"] else ""))]
            cand.meta = {"hl_driven": True, "daily_vol": None}
            out.append(cand)
        return out

    def _hl_lines(self) -> list:
        if not self.hl:
            return []
        rk, _ = self.hl.ranking(self.now_fn(), top=3)
        if not any(rk.values()):
            return []
        e = html.escape
        fmt = lambda lst, key: " · ".join(f"{e(k)} {v[key]}" for k, v in lst)  # noqa: E731
        L = ["", "🐋 <b>حيتان Hyperliquid</b> <i>(المحافظ الرابحة)</i>"]
        if rk["long"]:
            L.append("▲ Long: " + fmt(rk["long"], "w_longs"))
        if rk["short"]:
            L.append("▼ Short: " + fmt(rk["short"], "w_shorts"))
        if rk["fresh"]:
            L.append("🆕 فتحوا حديثاً: " + fmt(rk["fresh"], "opens"))
        if rk["losers_long"]:
            L.append("🪦 الخاسرون يميلون Long: " + " · ".join(e(k) for k, _ in rk["losers_long"]) + " ← حذر")
        if rk["losers_short"]:
            L.append("🪦 الخاسرون Short: " + " · ".join(e(k) for k, _ in rk["losers_short"]) + " ← قد يصعد")
        return L

    def _hl_exit(self, now: float) -> None:
        if not self.hl:
            return
        tz = self.cfg.get("run.timezone")
        for p in self.state.data["open"]:
            sig = self.hl.signal(p["symbol"], now)
            if sig and sig["closes"] >= int(self.cfg.get("hl.min_long")) and self._warn(f"hlx:{p['id']}", now):
                self._send(format_warning(p["symbol"], "dump", [f"{sig['closes']} من أفضل متداولي Hyperliquid أغلقوا/خفّضوا Long على {p['symbol']}",
                                                                 "الحيتان تخرج: فكّر بجني الربح"], True, tz))

    def _explain(self, c: Candidate, s: float) -> dict:
        pos = [(FEATURE_AR.get(k, k), p) for k, p in contributions(PRIOR, c.features)[:5] if p >= 1.0]
        adj = c.meta.get("adj", [])
        pos += [(n, p) for n, p in adj if p > 0]
        neg = [(n, p) for n, p in adj if p < 0]
        if c.meta.get("crowded"):
            neg.append(("عملة Trending (الجمهور سبقنا)", -float(self.cfg.get("attention.trending_penalty"))))
        if c.meta.get("late_stage"):
            neg.append((f"موجة القطاع {c.meta['late_stage']}", -4.0))
        bt = ((self.K.d.get("backtest") or {}).get("by_sector") or {}).get(c.meta.get("sector_key") or "")
        return {"attrib": {"pos": pos, "neg": neg}, "prob": calibrated_probability(self.state.data["closed"], s),
                "state": c.meta.get("state"), "glob": self.glob, "path": self._path(c), "quality": c.meta.get("quality"),
                "whale_score": c.meta.get("whale_score"), "manip": c.meta.get("manip"), "sm24": c.meta.get("sm24"),
                "vwap": c.meta.get("vw"), "vw_z": c.meta.get("vw_z"), "cvd": c.meta.get("cvd"),
                "bt": bt if bt and bt.get("n", 0) >= 10 else None}

    # ------------------------------------------------------------------ التشغيل
    def run(self) -> dict:
        now = self.now_fn()
        d = self.state.data
        d["meta"]["runs"] += 1
        d["meta"]["last_run_ts"] = now
        d["meta"]["first_run_ts"] = d["meta"].get("first_run_ts") or now
        self.att = Attention(d, self.cfg, now)
        self.att.prune()
        self.brain = Brain(self.cfg, d)
        self.deadline = time.time() + float(self.cfg.get("run.time_budget_sec"))
        self.budget = Budget(d, self.cfg, now, monthly=float(self.cfg.get("paprika.monthly_budget")) if self.bulk else None)
        self.members, self.byid = {}, {}
        self.discovery = Discovery(self.cfg, d, self.s.eth, getattr(self.s.xfer, "rpc", None))
        self.unlocks_map = (self._stage("unlocks", lambda: Unlocks(self.s.http, self.cfg, _clean_secret(os.environ.get("UNLOCKS_URL")) or None).load(now, d), {})
                            if self.s.http else {})
        if self.s.http and self.cfg.get("hl.enabled"):
            self.hl = HLWhales(self.s.http, self.cfg, d)
        if self.db:
            self._stage("quant", lambda: self._quant_start(now))
        self.whale = WhaleBot(self.cfg, self.s.xfer, self.s.sol, self.s.dex, d, extra_wallets=self.discovery.wallets(),
                              wallet_mult=self.wallet_mult)

        if self.s.ex and self.cfg.get("live.enabled"):
            self.tickers = self._stage("tickers", self.s.ex.tickers, {}) or {}
        self.live_ok = bool(self.tickers)
        self.summary["live"] = (self.s.ex.src if self.live_ok else None)

        self.protocols = self._stage("protocols", lambda: self._protocols(now), {})
        if self.hl:
            self._stage("hl", lambda: self.hl.refresh(now, self._time_left() - 120))
        valid = None if self.bulk else self._stage("categories", lambda: self._valid_categories(now))
        if self.bulk:
            sector_data, natives = self._stage("market", lambda: self._load_market_bulk(now), ({}, {}))
            self._stage("sparks", lambda: self._attach_sparks(sector_data, natives, now))
            trending = set()
        else:
            sector_data, natives = self._stage("market", lambda: self._load_market(now, valid), ({}, {}))
            trending = self._stage("trending", lambda: self._trending(now), set())
        flows = self._stage("bridge", lambda: self._bridge_flows(now), {})
        self.flows = flows
        self.news_items = self._stage("news", lambda: self._news(now), [])
        self._stage("macro", lambda: self._macro(now))

        self._stage("positions", lambda: self._track_positions(now))
        if self.db:
            self._stage("obs_update", lambda: self._dbx(self._obs_update, now))
            self._stage("wallet_eval", lambda: self._dbx(self._wallet_eval, now))

        fresh_sectors = {k[2:] for k in self.fresh_keys if k.startswith("s:")}
        stats, cands = self._stage("sector", lambda: sector_analyze(
            sector_data, self.cfg, self.att, fresh=fresh_sectors, know=self.K), ({}, []))
        self.summary["sectors"] = stats
        self.stats = stats
        cands += self._stage("rotation", lambda: self._rotation(sector_data, stats, now), [])
        cands += self._stage("chainsector", lambda: self._chain_sector_cands(sector_data, natives), [])
        cands += self._stage("hl_cands", lambda: self._hl_candidates(sector_data, natives), [])

        def waterfall():
            out = []
            triggers = waterfall_detect(natives, self.cfg, flows, self.vr)
            self.summary["triggers"] = [t["key"] for t in triggers]
            seen: set = set()
            for t in triggers:
                cat = t["eco"].get("category")
                if valid is not None and cat not in valid:
                    log.warning("فئة النظام البيئي غير صالحة: %s", cat)
                    continue
                coins = self._eco_coins(t, now)
                self._overlay(coins, now, seen)
                if self.bulk:
                    self._attach_sparks({t["key"]: coins}, {}, now)
                out += waterfall_scan(t, coins, self.cfg, self.vr, know=self.K)
            return out

        cands += self._stage("waterfall", waterfall, [])

        merged: dict = {}
        for c in cands:
            if c.coin.id in merged:
                merged[c.coin.id].merge(c)
            else:
                merged[c.coin.id] = c

        events = self._stage("whales", lambda: self.whale.scan_wallets(now) if self.whale.enabled else [], [])
        if self.db:
            self._dbx(self._db_wallet_events, events, now)
        self.summary["wallets"] = {"checked": self.whale.checked, "failed": list(self.whale.failed)}
        self._stage("distribution", lambda: self._distribution(now, events, flows))
        self._stage("hl_exit", lambda: self._hl_exit(now))
        self._stage("whale_only", lambda: self._add_whale_only(events, merged))

        for c in merged.values():
            self._stage("enrich", lambda c=c: self._enrich_basic(c, flows))
            base = "https://coinpaprika.com/coin/" if self.bulk else "https://www.coingecko.com/en/coins/"
            c.meta.setdefault("url", f"{base}{c.coin.id}" if c.src.get("src") == "cg" else c.meta.get("url", ""))

        eligible = [c for c in merged.values() if self._passes_gates(c, now)]
        eligible.sort(key=lambda c: self.brain.prior(c.features), reverse=True)
        top = eligible[: int(self.cfg.get("run.dex_confirm_top"))]
        for c in top:
            if self._time_left() < 40:  # لا نخاطر بتجاوز مهلة GitHub: نكتفي بما تم
                log.warning("اقتراب نفاد زمن التشغيلة: تخطي فحوص السلسلة المتبقية")
                break
            self._stage("onchain", lambda c=c: self._confirm_onchain(c, events, flows, now))
        for c in top:
            self._stage("finalize", lambda c=c: self._finalize(c, now))

        threshold = self.brain.threshold()
        scored = []
        for c in top:
            if c.meta.get("blocked"):
                log.info("حُجبت %s: %s", c.coin.symbol, (c.meta.get("manip") or {}).get("notes") or c.meta.get("state"))
                continue
            s = self.brain.score(c.features) + min(6.0, 3.0 * (len(c.kinds) - 1))
            if c.coin.id in trending:
                s -= float(self.cfg.get("attention.trending_penalty"))
                c.meta["crowded"] = True
            stage = (self.stats.get(c.meta.get("sector_key") or "") or {}).get("stage")
            if stage in ("leaders", "broadening"):
                s += 3.0  # السيولة في طريقها للنزول نحو الأصغر
                c.reasons.append((2, f"🌊 مرحلة الموجة: {STAGE_LABEL[stage]}"))
            elif stage in ("late", "cooling"):
                s -= 8.0 if stage == "cooling" else 4.0  # آخر الموجة: مخاطرة أعلى
                c.meta["late_stage"] = stage
            for _label, pts in c.meta.get("adj", []):
                s += pts
            scored.append((s, c))
        scored.sort(key=lambda x: x[0], reverse=True)
        self.summary["near_miss"] = [(round(s, 1), c.coin.symbol, sorted(c.kinds)) for s, c in scored[:6]]
        self.summary["threshold"] = round(threshold, 1)

        self._stage("rank", lambda: self._compute_rank(now))
        pending: list = []
        flex_floor = min(float(self.cfg.get("run.flex_score")), threshold - 8.0)
        need = int(self.cfg.get("run.flex_evidence"))
        quota = {"A": int(self.cfg.get("run.max_alerts_per_run")), "B": int(self.cfg.get("run.max_flex_per_run")),
                 "W": int(self.cfg.get("run.max_watch"))}
        opened = {"A": 0, "B": 0, "W": 0}
        judged = 0
        report_due = self._report_due(now)
        self.ideas = []
        for s, c in scored:
            ev = self._evidence(c)
            c.meta["evidence"] = ev
            c.meta["tier"] = None
            why = self._hl_gate(c, ev)
            if why:
                log.info("تجنّب %s: %s", c.coin.symbol, why)
                continue
            gate = c.meta.get("gate", "strict")
            state = c.meta.get("state")
            if s >= threshold and gate == "strict":
                tier = "A"
            elif ((s >= flex_floor and len(ev) >= need) or (s >= threshold and gate == "flex")) and state != "MARKUP":
                tier = "B"
            elif s >= float(self.cfg.get("run.watch_floor")):
                tier = "W"
            else:
                continue
            if opened[tier] >= quota[tier]:
                if tier == "A" and opened["B"] < quota["B"] and len(ev) >= need:
                    tier = "B"  # فائض الفئة A يهبط للمرنة بدل أن يضيع
                else:
                    continue
            if tier == "W" and not report_due:
                continue  # المراقبة تظهر في التقرير الدوري فقط
            plan = self._stage("plan", lambda c=c: self._plan(c, now))
            if not plan:
                continue
            extra = {"xratio": self.vr(c.coin) if c.coin.live else None, "history": c.meta.get("history"),
                     "news": c.meta.get("news"), "tier": tier, "evidence": ev, **self._explain(c, s),
                     "risk": self.quant.risk_pct(tier if tier != "W" else "B", d["closed"]) if self.quant else (1.0 if tier == "A" else 0.5)}
            if tier != "W" and self.s.judge and judged < int(self.cfg.get("context.llm.max_calls_per_run")):
                judged += 1
                verdict = self._stage("llm", lambda c=c, s=s, plan=plan: self.s.judge.review(self._llm_summary(c, s, plan)))
                if verdict:
                    if verdict["verdict"] == "skip":
                        log.info("LLM skip %s: %s", c.coin.symbol, verdict["note"])
                        continue
                    s += 4.0 if verdict["verdict"] == "go" else -8.0
                    extra["llm"] = f"{verdict['note']} ({verdict['verdict']}، ثقة {verdict['confidence']:.0f}%)"
                    if s < (threshold if tier == "A" else flex_floor):
                        continue
            idea = {"tier": tier, "score": s, "cand": c, "plan": plan, "extra": extra, "opened": False}
            if tier in ("A", "B"):
                style = str(self.cfg.get("run.message_style", "simple"))
                fmt = {"full": format_signal, "compact": format_signal_compact}.get(style, format_signal_simple)
                # لا نرسل الآن: التقرير أولاً (ويذكر صفقات هذا الفحص) ثم رسالة لكل عملة
                pending.append((idea, fmt(c, s, plan, self.cfg.get("run.timezone"), extra)))
                opened[tier] += 1
            else:
                opened["W"] += 1
            self.ideas.append(idea)
        self.summary["planned"] = [i["cand"].coin.symbol for i, _ in pending]
        self._stage("report", lambda: self._heartbeat(now, stats))
        for idea, text in pending:
            if self._send(text):  # فشل الإرسال = لا تُفتح الصفقة وتُعاد المحاولة في الفحص التالي
                c, s, tier = idea["cand"], idea["score"], idea["tier"]
                self._stage("register", lambda c=c, s=s, idea=idea, tier=tier: self._register(c, s, idea["plan"], now, tier))
                self.summary["signals"].append((round(s, 1), c.coin.symbol, tier))
                idea["opened"] = True
        self.summary["ideas"] = [(i["tier"], round(i["score"], 1), i["cand"].coin.symbol, i["opened"]) for i in self.ideas]
        if self.db:
            self._dbx(self._db_snapshot, now, scored)
            if self.quant and self.quant.n_labeled >= 20 and now - d["meta"].get("last_quant", 0) >= float(self.cfg.get("quant.report_hours")) * 3600:
                if self._send(format_quant_report(self.quant.report(), self.cfg.get("run.timezone"))):
                    d["meta"]["last_quant"] = now

        hot = any(x.get("hot") for x in stats.values())
        d["meta"]["last_full"] = now
        d["meta"]["quiet"] = bool(not d["open"] and not hot and (self.glob or {}).get("state") != "ENTERING")
        self._report_errors(now)
        self.summary["cg"] = {"fresh": len(self.fresh_keys), "tokens": round(d["cg"]["tokens"], 1),
                              "used_month": d["cg"]["used"], "budget": self.budget.monthly}
        return self.summary

    # ------------------------------------------------------------------ مراحل التحليل
    def _add_whale_only(self, events: list, merged: dict) -> None:
        gates = self.cfg.get("gates")
        for ev in events:
            if ev["kind"] == "exchange_inflow":
                continue
            i = ev["info"]
            cid = f"dex:{ev['chain']}:{ev['addr']}"
            if cid in merged or (i.get("ch_h24") or 0) > gates["max_coin_24h"]:
                continue
            mcap = i["mcap"] or i["fdv"]
            if mcap and mcap > self.cfg.get("universe.max_market_cap"):
                continue
            coin = Coin(id=cid, symbol=i["symbol"], name=i["name"] or i["symbol"], price=i["price"],
                        mcap=mcap or 0.0, volume=i["vol_h24"], ch1h=i.get("ch_h1"), ch24h=i.get("ch_h24"))
            cand = Candidate(coin=coin, kinds={"whale"}, sectors=[f"شبكة {ev['chain']}"],
                             src={"src": "dex", "chain": ev["chain"], "addr": ev["addr"]})
            cand.features = {"whale": clip(ev["usd"] * ev.get("weight", 1.0) / 500000.0)}
            cand.meta = {"dex": i, "url": i.get("url", ""), "whale_only": True, "chain": ev["chain"],
                         "daily_vol": None}
            merged[cid] = cand

    def _context(self, c: Candidate, now: float) -> Optional[float]:
        """سياق أساسي: تغيّر TVL للبروتوكول + ذكر العملة في الأخبار."""
        coin = c.coin
        score, got = 0.0, False
        p = (self.protocols.get(coin.id) or self.protocols.get("sym:" + coin.symbol)) if self.protocols else None
        if p:
            got = True
            d7 = p.get("d7") or 0.0
            if d7 >= 8.0:
                s = clip(d7 / 40.0)
                if coin.mcap and p["tvl"] > 0 and coin.mcap / p["tvl"] < 1.5:
                    s = min(1.0, s + 0.2)
                score = max(score, s)
                c.reasons.append((5, f"🏦 TVL البروتوكول {d7:+.0f}% خلال 7 أيام ({fmt_usd(p['tvl'])})"))
        if self.news_items:
            got = True
            hits = News.match(self.news_items, coin, float(self.cfg.get("context.news_hours")), now)
            if hits:
                score = max(score, clip(0.4 + 0.2 * len(hits)))
                c.meta["news"] = hits
                c.reasons.append((8, f"📰 ذُكرت في {len(hits)} خبر خلال 24س"))
        return score if got else None

    def _enrich_basic(self, c: Candidate, flows: dict) -> None:
        coin = c.coin
        now = self.now_fn()
        r = self.vr(coin) if c.src.get("src") == "cg" else None
        if r is not None:
            c.features["vol"] = clip((r - 1.0) / 2.0)
            if r >= 1.5:
                c.reasons.append((5, f"📈 حجم تداول {coin.symbol} ×{r:.1f} فوق معدلها"))
        else:
            vol = coin.xvol or coin.volume
            turnover = (vol / coin.mcap) if coin.mcap > 0 else 0.0
            c.features["vol"] = clip((turnover - 0.05) / 0.25)
        ar = c.meta.get("att_ratio")
        c.features["attention"] = clip((ar - 1.0) / 3.0) if ar is not None else None
        chain = c.meta.get("chain")
        flow = flows.get(norm_chain(chain)) if chain else None
        c.features["stable"] = flow["score"] if flow and flow.get("score") is not None else None
        if flow and flow.get("flag") and "waterfall" not in c.kinds:
            c.kinds.add("bridge")
        c.features.setdefault("whale", None)
        c.features.setdefault("dex", None)
        c.features["context"] = self._context(c, now)
        cn = norm_chain(c.meta.get("chain") or "")
        c.features["chain"] = clip(self.chain_scores[cn] / 100.0) if cn in self.chain_scores else None
        btc = self.tickers.get("BTC") if self.tickers else None
        btc_c = self.byid.get("btc-bitcoin") if self.byid else None
        c.features["rs"] = relative_strength(coin.ch24h, coin.ch7d, btc["ch24"] if btc else (btc_c.ch24h if btc_c else None),
                                             btc_c.ch7d if btc_c else None, (self.stats.get(c.meta.get("sector_key") or "") or {}).get("median_24h"))
        c.features.setdefault("accum", None)

    def _passes_gates(self, c: Candidate, now: float) -> bool:
        """بوابتان: صارمة (قبل الانفجار) ومرنة (لحاق بالسيولة مبكراً). الأولى تمنح فئة A والثانية فئة B."""
        g = self.cfg.get("gates")
        coin = c.coin
        if coin.mcap and coin.mcap > self.cfg.get("universe.max_market_cap"):
            return False
        if not coin.live and coin.age_h > 3.0 and not c.meta.get("dex") and not c.meta.get("whale_only"):
            c.meta["stale"] = True  # بيانات قديمة غير مؤكدة لحظياً: لا نخاطر بها
            return False
        ch24, ch1 = coin.ch24h, coin.ch1h
        if not ((ch24 is None or ch24 <= g["flex_max_24h"]) and (ch1 is None or ch1 <= g["flex_max_1h"])):
            return False
        strict = (ch24 is None or ch24 <= g["max_coin_24h"]) and (ch1 is None or ch1 <= g["max_coin_1h"])
        c.meta["gate"] = "strict" if strict else "flex"
        cd = self.state.data["cooldown"].get(coin.id)
        if cd and now - cd < float(self.cfg.get("run.cooldown_hours")) * 3600:
            return False
        return not any(p["coin_id"] == coin.id for p in self.state.data["open"])

    def _evidence(self, c: Candidate) -> list:
        """أدلة سيولة مستقلة تبرّر الدخول المبكر (الفئة B): كل دليل يُحسب مرة واحدة."""
        f, ev = c.features, []
        stage = (self.stats.get(c.meta.get("sector_key") or "") or {}).get("stage")
        if (f.get("sector") or 0) >= 0.3 and (f.get("breadth") or 0) >= 0.45 and stage in (None, "leaders", "broadening", "running"):
            ev.append("قطاع ساخن")
        if (f.get("chain") or 0) >= 0.6 or "chainsector" in c.kinds:
            ev.append("شبكة قوية")
        r = self._vr_cache.get(c.coin.id)
        if (r or 0) >= 1.5 or (f.get("vol") or 0) >= 0.5:
            ev.append("حجم مرتفع")
        if (f.get("whale") or 0) >= 0.3:
            ev.append("حيتان")
        if "rotation" in c.kinds:
            ev.append("انتقال متوقع")
        if (f.get("accum") or 0) >= 0.4 or c.meta.get("state") == "SEEDING":
            ev.append("تجميع صامت")
        if (f.get("dex") or 0) >= 0.6:
            ev.append("ضغط شراء")
        if (f.get("stable") or 0) >= 0.5:
            ev.append("تدفق مستقرات")
        ri = self._rank_info(c.meta.get("sector_key"))
        if ri and ri["status"] in ("INFLOW", "NEW_IN") and ri["score"] >= float(self.cfg.get("report.min_rank_score")):
            ev.append("قطاع متوقع صعوده")
        cn = norm_chain(c.meta.get("chain") or "")
        cr = next((r for r in self.rank.get("chains", [])[:2] if norm_chain(self.cfg.ecosystems.get(r["key"], {}).get("chain", "")) == cn), None)
        if cr and cr["status"] in ("INFLOW", "NEW_IN"):
            ev.append("سيولة الشبكة داخلة")
        return ev

    def _identify_dex(self, coin: Coin) -> Optional[dict]:
        dx = self.cfg.get("dex")
        best, pools = None, 0
        for p in self.s.dex.search(coin.symbol):
            s = summarize_pair(p)
            if not s or s["symbol"] != coin.symbol or s["liq"] < dx["min_liquidity"]:
                continue
            if coin.mcap > 0:
                ok = any(v > 0 and dx["identity_low"] <= v / coin.mcap <= dx["identity_high"] for v in (s["mcap"], s["fdv"]))
                if not ok:
                    continue
            pools += 1 if s["liq"] >= 50000 else 0
            if best is None or s["liq"] > best["liq"]:
                best = s
        if best is not None:
            best = {**best, "pools": max(1, pools)}
        return best

    def _confirm_onchain(self, c: Candidate, events: list, flows: dict, now: float) -> None:
        coin = c.coin
        dx = self.cfg.get("dex")
        info = c.meta.get("dex")
        if info is None and c.src.get("src") == "cg":
            try:
                info = self._identify_dex(coin)
            except Exception as exc:
                log.warning("dex identify failed %s: %s", coin.symbol, exc)
        key = None
        if info:
            c.meta["dex"] = info
            tx = info["buys_h1"] + info["sells_h1"]
            if tx >= dx["min_txns_h1"]:
                buy = info["buys_h1"] / tx
                accel = (info["vol_h1"] * 24.0 / info["vol_h24"]) if info["vol_h24"] > 0 else 1.0
                c.features["dex"] = 0.6 * clip((buy - 0.5) / 0.2) + 0.4 * clip((accel - 1.0) / 2.0)
                if buy >= 0.58:
                    c.reasons.append((6, f"🟢 ضغط شراء على DEX: {info['buys_h1']} شراء / {info['sells_h1']} بيع (1س)"))
            if not c.meta.get("chain"):
                c.meta["chain"] = info["chain"]
                flow = flows.get(norm_chain(info["chain"]))
                if flow and flow.get("score") is not None:
                    c.features["stable"] = flow["score"]
            key = (info["chain"], info["addr"])
        whale_usd, checked = 0.0, False
        if key:
            for ev in events:
                if (ev["chain"], ev["addr"]) != key:
                    continue
                checked = True
                if ev["kind"] == "exchange_inflow" and ev["usd"] >= self.cfg.get("whales.sell_block_usd"):
                    c.meta["blocked"] = True
                    log.info("blocked %s: whale exchange inflow %s", coin.symbol, ev["usd"])
                elif ev["kind"] in ("accumulation", "exchange_outflow"):
                    whale_usd += ev["usd"] * ev.get("weight", 1.0)
                    label = "سحب من المنصة" if ev["kind"] == "exchange_outflow" else "تجميع"
                    c.reasons.append((0, f"🐋 {ev['wallet']}: {label} {fmt_usd(ev['usd'])}"))
            if self.whale.can_check_flows and self.s.xfer.supports(info["chain"]):
                fl = self.whale.token_exchange_flow(info["chain"], info["addr"], info["price"], now)
                if fl is not None:
                    checked = True
                    net = fl["out_usd"] - fl["in_usd"]
                    if fl["in_usd"] >= self.cfg.get("whales.sell_block_usd") and fl["in_usd"] > 2 * fl["out_usd"]:
                        c.meta["blocked"] = True
                    elif net > 0:
                        whale_usd += net
                        if net >= self.cfg.get("whales.min_usd"):
                            c.reasons.append((0, f"🏦 صافي سحب من المنصات {fmt_usd(net)} (90 دقيقة)"))
        c.meta["whale_usd"] = whale_usd
        mine = [ev for ev in events if key and (ev["chain"], ev["addr"]) == key]
        c.meta["whale_inflow"] = any(ev["kind"] == "exchange_inflow" for ev in mine)
        if mine or whale_usd:
            sm = self.state.data.setdefault("sm", {})
            hist = [h for h in sm.get("%s:%s" % key, []) if now - h[0] <= 86400] if key else []
            for ev in mine:
                hist.append([now, ev["usd"] * ev.get("weight", 1.0) * (-1 if ev["kind"] == "exchange_inflow" else 1)])
            if key:
                sm["%s:%s" % key] = hist[-60:]
            c.meta["sm24"] = sum(h[1] for h in hist)
            c.meta["whale_score"] = whale_score(mine, whale_usd - sum(ev["usd"] * ev.get("weight", 1.0) for ev in mine
                                                                     if ev["kind"] in ("accumulation", "exchange_outflow")),
                                               float(self.cfg.get("whales.min_usd")))
        if checked or self.whale.enabled:
            c.features["whale"] = max(c.features.get("whale") or 0.0, clip(whale_usd / 500000.0))
            if c.features["whale"] >= 0.3:
                c.kinds.add("whale")

    # ------------------------------------------------------------------ الأهداف والوقف
    def _plan(self, c: Candidate, now: float) -> Optional[dict]:
        coin = c.coin
        tc, rc = self.cfg.get("targets"), self.cfg.get("risk")
        if not coin.live:  # بدون سعر بورصة لحظي: نحاول سعراً طازجاً من DexScreener/DefiLlama
            fp = self._fresh_price(c)
            if fp:
                coin.price = fp
        book = None
        if coin.live and self.s.ex and self._ob_calls < int(tc["orderbook_top"]):
            self._ob_calls += 1
            book = self._stage("orderbook", lambda: self.s.ex.orderbook(coin.symbol, int(tc["depth_limit"])))
        dex = c.meta.get("dex") or {}
        vol_ref = coin.xvol or coin.volume or dex.get("vol_h24", 0.0)
        flow = estimate_flow(c.meta.get("whale_usd", 0.0), vol_ref, float(tc["flow_share"]))
        wall_usd = max(float(tc["wall_min_usd"]), float(tc["wall_vs_volume"]) * vol_ref)
        dv = c.meta.get("daily_vol") or float(rc["default_daily_vol"])
        vw = c.meta.get("vw")
        plan = build_plan(coin.price, coin.spark, dv, c.meta.get("gap_pct"), flow, book, dex.get("liq", 0.0), wall_usd,
                          tc, rc, self.K.mfe(), vw=vw)
        lo = max(plan["stop"] * 1.01, coin.price * (1 - min(0.35 * plan["stop_pct"], 3.0) / 100.0))
        hi, note, z = coin.price * 1.003, None, c.meta.get("vw_z")
        if vw and z is not None and z > 0.8:  # السعر فوق VWAP بوضوح: أفضل دخول عند ارتداد نحوه لا مطاردة
            hi = min(hi, max(vw["vw24"] + 0.6 * vw["sd24"], coin.price * 0.985))
            lo = max(plan["stop"] * 1.01, hi * 0.985)
            note = "انتظر ارتداداً نحو VWAP"
        plan["entry"], plan["entry_note"] = (lo, hi), note
        c.meta["plan"] = plan
        if dex or book:
            c.meta["quality"] = liquidity_quality(book, dex or None, int(dex.get("pools", 1)) if dex else 0, coin.mcap)
            q = c.meta["quality"]
            if q and q["score"] < float(self.cfg.get("quality.min_quality")):
                c.meta.setdefault("adj", []).append(("جودة سيولة ضعيفة", -6.0))
        return plan

    def _fresh_price(self, c: Candidate) -> Optional[float]:
        cached = c.coin.price
        cands = []
        info = c.meta.get("dex")
        if info:
            cands.append(info.get("price"))
        if c.src.get("src") == "cg":
            try:
                cands.append(self.s.llama.coin_prices([c.coin.id]).get(c.coin.id))
            except Exception as exc:
                log.warning("fresh price failed: %s", exc)
        for p in cands:
            if p and cached > 0 and 0.8 <= p / cached <= 1.25:
                return float(p)
        return None

    def _llm_summary(self, c: Candidate, score: float, plan: dict) -> str:
        coin, dex = c.coin, c.meta.get("dex") or {}
        return json.dumps({
            "symbol": coin.symbol, "name": coin.name, "score": round(score), "kinds": sorted(c.kinds),
            "sector": c.sectors, "reasons": [t for _, t in sorted(c.reasons)][:6], "price": coin.price,
            "ch1h": coin.ch1h, "ch24h": coin.ch24h, "ch7d": coin.ch7d, "mcap": coin.mcap,
            "volume_24h": coin.xvol or coin.volume, "dex_liquidity": dex.get("liq"),
            "targets": [{"pct": round(t["pct"], 1), "basis": t["basis"]} for t in plan["targets"]],
            "stop_pct": round(plan["stop_pct"], 1), "news": c.meta.get("news") or [],
            "crowded": bool(c.meta.get("crowded"))}, ensure_ascii=False)

    def _register(self, c: Candidate, score: float, plan: dict, now: float, tier: str = "A") -> None:
        d = self.state.data
        d["seq"] += 1
        dex = c.meta.get("dex") or {}
        d["open"].append({
            "id": d["seq"], "coin_id": c.coin.id, "symbol": c.coin.symbol, "name": c.coin.name,
            "entry": c.coin.price, "last": c.coin.price, "ts": now, "kinds": sorted(c.kinds), "sectors": c.sectors,
            "score": score, "features": c.features,
            "targets": [{"k": t["k"], "price": t["price"], "pct": t["pct"], "basis": t["basis"], "hit": False}
                        for t in plan["targets"]],
            "stop": plan["stop"], "stop_cur": plan["stop"], "stop_pct": plan["stop_pct"], "hit": 0,
            "hi": c.coin.price, "lo": c.coin.price, "src": c.src, "miss": 0, "warned": 0,
            "tier": tier, "size": 1.0 if tier == "A" else 0.5, "evidence": c.meta.get("evidence", []),
            "sector_key": c.meta.get("sector_key"), "heat0": c.meta.get("heat0"), "chain": c.meta.get("chain"),
            "contract": ({"chain": dex["chain"], "addr": dex["addr"], "pair": dex.get("pair", "")} if dex else None),
        })
        d["cooldown"][c.coin.id] = now
        pos = d["open"][-1]
        pos["glob0"], pos["state0"] = (self.glob or {}).get("score"), c.meta.get("state")
        if self.db:
            pos["db"] = self._dbx(self._db_trade_open, pos, c)

    # ------------------------------------------------------------------ تتبع الصفقات المفتوحة
    def _prices_for(self, open_sigs: list) -> dict:
        out: dict = {}
        need = []
        for s in open_sigs:
            tk = self.tickers.get(s["symbol"])
            ref = s.get("last") or s["entry"]
            if tk and ref and 0.4 <= tk["price"] / ref <= 3.0:  # فلتر هوية: رمز مشترك لعملة أخرى يبعد عشرات الأضعاف
                out[s["id"]] = tk["price"]
            else:
                need.append(s)
        cg_ids = sorted({s["src"]["id"] for s in need if s["src"].get("src") == "cg"})
        got: dict = {}
        if cg_ids:
            try:
                got = self.s.llama.coin_prices(cg_ids)
            except Exception as exc:
                log.warning("llama prices failed: %s", exc)
            missing = [i for i in cg_ids if i not in got]
            if missing and self.budget.take():
                got = {**got, **self.s.cg.prices(missing)}
        by_chain: dict = {}
        for s in need:
            if s["src"].get("src") == "dex":
                by_chain.setdefault(s["src"]["chain"], set()).add(s["src"]["addr"])
        dexp: dict = {}
        for chain, addrs in by_chain.items():
            info = best_by_address(self.s.dex.tokens(chain, sorted(addrs)))
            dexp.update({(chain, a): i["price"] for a, i in info.items()})
        for s in need:
            p = got.get(s["src"]["id"]) if s["src"].get("src") == "cg" else dexp.get((s["src"].get("chain"), s["src"].get("addr")))
            if p:
                out[s["id"]] = p
        return out

    @staticmethod
    def _ensure_plan(s: dict) -> None:
        """ترحيل صفقات محفوظة بصيغة قديمة (هدف واحد)."""
        if "targets" not in s:
            s["targets"] = [{"k": 1, "price": s["entry"] * (1 + s.get("target_pct", 8.0) / 100.0),
                             "pct": s.get("target_pct", 8.0), "basis": "هدف قديم", "hit": False}]
            s["stop"] = s["stop_cur"] = s["entry"] * (1 - s.get("stop_pct", 6.0) / 100.0)
            s["hit"] = 0
            s.setdefault("warned", 0)
            s.setdefault("last", s["entry"])

    def _track_positions(self, now: float) -> None:
        d = self.state.data
        if not d["open"]:
            return
        risk, pc = self.cfg.get("risk"), self.cfg.get("positions")
        horizon, max_hold = float(risk["horizon_hours"]) * 3600, float(pc["max_hold_hours"]) * 3600
        prices = self._prices_for(d["open"])
        still, samples = [], []
        for s in d["open"]:
            self._ensure_plan(s)
            p = prices.get(s["id"])
            age = now - s["ts"]
            if p is None:
                s["miss"] = s.get("miss", 0) + 1
                if age <= max_hold * 1.5:
                    still.append(s)
                continue
            s["last"] = p
            s["hi"], s["lo"] = max(s["hi"], p), min(s["lo"], p)
            ret = (p / s["entry"] - 1.0) * 100.0
            for t in s["targets"]:
                if not t["hit"] and p >= t["price"]:
                    t["hit"] = True
                    s["hit"] = max(s["hit"], t["k"])
                    if pc["trail_after_t1"]:
                        s["stop_cur"] = max(s["stop_cur"], s["entry"] * 1.002 if t["k"] == 1 else s["targets"][t["k"] - 2]["price"])
                    self._send(format_target_hit(s, t, ret, s["stop_cur"]))
            reason = None
            if all(t["hit"] for t in s["targets"]):
                reason = "target"
            elif p <= s["stop_cur"]:
                reason = "trail" if s["hit"] else "stop"
            elif age >= (max_hold if s["hit"] else horizon):
                reason = "expired"
            if reason is None:
                still.append(s)
                continue
            t1 = s["targets"][0]["pct"]
            y = 1 if (s["hit"] >= 1 or (reason == "expired" and ret >= 0.4 * t1)) else 0
            rec = {"id": s["id"], "symbol": s["symbol"], "kinds": s["kinds"], "score": s["score"], "y": y,
                   "ret": round(ret, 2), "hit": s["hit"], "mfe": round((s["hi"] / s["entry"] - 1) * 100, 2),
                   "mae": round((s["lo"] / s["entry"] - 1) * 100, 2), "reason": reason,
                   "features": s["features"], "ts": s["ts"], "closed": now}
            warned = bool(self.db and self.db.q("SELECT 1 FROM warnings WHERE symbol = ? AND ts >= ? LIMIT 1", (s["symbol"], s["ts"])))
            rec["pm"] = postmortem(s, ret, reason, age / 3600.0, (self.glob or {}).get("score"), warned)
            if self.db:
                self._dbx(self._db_trade_close, s, rec, now)
            d["closed"].append(rec)
            samples.append((s["features"], y))
            self.summary["closed"] += 1
            if self.cfg.get("run.notify_outcomes"):
                self._send(format_close({**s, "y": y}, ret, reason, age / 3600.0))
            if y == 1:
                self._stage("discovery", lambda s=s: self.discovery.on_win(s))
        d["open"] = still
        if samples:
            log.info("تعلّم النموذج من %d صفقة مغلقة", Brain(self.cfg, d).learn(samples))

    # ------------------------------------------------------------------ كشف التصريف
    def _warn(self, key: str, now: float) -> bool:
        w = self.state.data.setdefault("warned", {})
        if now - w.get(key, 0) < float(self.cfg.get("distribution.warn_cooldown_hours")) * 3600:
            return False
        w[key] = now
        for k in [k for k, v in w.items() if now - v > 3 * 86400]:
            del w[k]
        return True

    def _distribution(self, now: float, events: list, flows: dict) -> None:
        dc = self.cfg.get("distribution")
        if not dc.get("enabled"):
            return
        tz = self.cfg.get("run.timezone")
        left = int(dc["max_warnings_per_run"])
        open_syms = {s["symbol"] for s in self.state.data["open"]}
        # أ) محافظ الحيتان تودع في المنصات
        for ev in events:
            if left <= 0:
                break
            if ev["kind"] == "exchange_inflow" and ev["usd"] >= dc["exchange_inflow_usd"] and self._warn(f"inf:{ev['chain']}:{ev['addr']}", now):
                lines = [f"{ev['wallet']} حوّلت {fmt_usd(ev['usd'])} من #{ev['symbol']} إلى منصة تداول",
                         "إيداع الحيتان في المنصات يسبق غالباً البيع",
                         f"السيولة في الحوض: {fmt_usd(ev['info']['liq'])}"]
                if self._send(format_warning(ev["symbol"], "dump", lines, ev["symbol"] in open_syms, tz)):
                    left -= 1
        # ب) صفقاتنا المفتوحة: ضعف الزخم / ذروة وانعكاس / خروج سيولة الشبكة / تبريد القطاع
        pc = self.cfg.get("positions")
        for s in self.state.data["open"]:
            if left <= 0:
                break
            p, hi, entry = s.get("last", s["entry"]), s["hi"], s["entry"]
            lines, kind = [], None
            dd = (1.0 - p / hi) * 100.0 if hi > 0 else 0.0
            if hi / entry - 1.0 >= 0.03 and dd >= float(pc["momentum_break_pct"]):
                kind = "momentum"
                lines.append(f"تراجع {dd:.1f}% عن قمة الصفقة ({fmt_price(hi)}) بعد صعود {(hi / entry - 1) * 100:.1f}%")
            coin = self.coin_index.get(s["coin_id"])
            if coin and (coin.ch24h or 0) >= dc["climax_24h"] and (coin.ch1h is not None and coin.ch1h <= dc["climax_pullback_1h"]):
                kind = "climax"
                lines.append(f"صعود 24س {coin.ch24h:+.1f}% ثم انعكاس {coin.ch1h:+.1f}% في ساعة")
            fl = flows.get(norm_chain(s.get("chain"))) if s.get("chain") else None
            if fl and fl.get("d6_usd") is not None and fl["d6_usd"] <= -float(self.cfg.get("bridge.min_stable_inflow_usd_6h")):
                kind = kind or "outflow"
                lines.append(f"خروج عملات مستقرة من الشبكة: {fmt_usd(-fl['d6_usd'])} خلال 6س")
            st = self.stats.get(s.get("sector_key")) if s.get("sector_key") else None
            if st and s.get("heat0") and st["heat"] < 0.4 * s["heat0"] and st["breadth"] < 0.45:
                kind = kind or "cooling"
                lines.append(f"القطاع يبرد: السخونة {st['heat']:+.1f}% بعد {s['heat0']:+.1f}% عند الدخول")
            if kind and self._warn(f"pos:{s['id']}:{kind}", now):
                lines.append(f"السعر الآن ${fmt_price(p)} ({(p / entry - 1) * 100:+.1f}% من دخولك)")
                if self._send(format_warning(s["symbol"], kind, lines, True, tz)):
                    left -= 1
        # ج) عملات أُشير لها مؤخراً (72س): ذروة وانعكاس
        recent = {cid for cid, ts in self.state.data["cooldown"].items() if now - ts <= 72 * 3600}
        for cid in recent:
            if left <= 0:
                break
            coin = self.coin_index.get(cid)
            if not coin or any(s["coin_id"] == cid for s in self.state.data["open"]):
                continue
            r = self.vr(coin)
            infl = any(ev["kind"] == "exchange_inflow" and ev["symbol"] == coin.symbol for ev in events)
            if classify_state(coin.ch24h or 0.0, coin.ch1h, r, 0.0, None, None, whale_inflow=infl) == "DISTRIBUTION" \
                    and not ((coin.ch24h or 0) >= dc["climax_24h"] and (r or 0) >= dc["climax_vol_ratio"]) \
                    and self._warn(f"dist:{cid}", now):
                if self._send(format_warning(coin.symbol, "dump", [
                        f"حالة DISTRIBUTION: صعود {coin.ch24h:+.1f}% (24س) مع " + ("إيداع حوت في منصة" if infl else f"انعكاس {coin.ch1h or 0:+.1f}% وحجم مرتفع"),
                        "السعر يرتفع لكن السيولة الذكية تخرج"], False, tz)):
                    left -= 1
                continue
            if ((coin.ch24h or 0) >= dc["climax_24h"] and coin.ch1h is not None and coin.ch1h <= dc["climax_pullback_1h"]
                    and (r or 0) >= dc["climax_vol_ratio"] and self._warn(f"climax:{cid}", now)):
                lines = [f"صعود 24س {coin.ch24h:+.1f}% ثم انعكاس {coin.ch1h:+.1f}% في ساعة",
                         f"حجم التداول ×{r:.1f} فوق المعتاد = احتمال تصريف عند القمة"]
                if self._send(format_warning(coin.symbol, "climax", lines, False, tz)):
                    left -= 1

    # ------------------------------------------------------------------ نبضة الحياة وتقرير الأخطاء
    def _report_due(self, now: float) -> bool:
        hrs = float(self.cfg.get("run.heartbeat_hours"))
        return hrs > 0 and bool(self.stats) and now - self.state.data["meta"].get("last_heartbeat", 0) >= hrs * 3600

    def _compute_rank(self, now: float) -> None:
        """يقارن الفحص الحالي بفحوص SQL السابقة ويرتّب القطاعات والشبكات حسب الأقرب للصعود."""
        self.rank = {"sectors": [], "chains": []}
        if not self.db or not self.stats:
            return
        tr = Trends(self.db, self.cfg)
        tr.load(now)
        fc = {r[1]: float(r[2]) for r in self.summary.get("rotation") or []}
        self.rank["sectors"] = rank_sectors(self.stats, tr, fc, now)
        self.rank["chains"] = rank_chains(self.chainflow, tr, self.deploy, now)

    def _rank_info(self, key: Optional[str]) -> Optional[dict]:
        return next((r for r in self.rank.get("sectors", []) if r["key"] == key), None) if key else None

    def _opinion(self) -> list:
        """رأيي: اتجاه السوق، الأرجح صعوداً أولاً، ما أتجنبه، وماذا يعني للصفقات."""
        e = html.escape
        g = self.glob or {}
        sc = g.get("score")
        if sc is None:
            bias, face, txt = "UNKNOWN", "⚪", "غير واضح"
        elif sc >= 62:
            bias, face, txt = "RISK-ON", "🟢", "داعم للمخاطرة"
        elif sc <= 42:
            bias, face, txt = "RISK-OFF", "🔴", "حذر"
        else:
            bias, face, txt = "NEUTRAL", "🟡", "محايد"
        secs = self.rank.get("sectors", [])
        up = [r for r in secs if r["status"] in ("INFLOW", "NEW_IN")][:2] or [r for r in secs if r["score"] >= 55][:2]
        out = [r for r in secs if r["status"] in ("OUTFLOW", "NEW_OUT")][:2]
        L = []
        if up:
            L.append("• الأرجح صعوداً أولاً: " + " ثم ".join(f"<b>{e(r['label'])}</b>" for r in up))
        else:
            L.append("• لا قطاع واضح الصعود الآن")
        if out:
            L.append("• أتجنّب: " + " · ".join(e(r["label"]) for r in out))
        ch = [r for r in self.rank.get("chains", []) if r["status"] in ("INFLOW", "NEW_IN")][:1]
        if ch:
            L.append(f"• الشبكة الأقوى: <b>{e(ch[0]['label'])}</b>")
        L.append({"RISK-OFF": "• السوق حذر: صفقات صغيرة ومبكرة فقط، بلا مطاردة", "RISK-ON": "• بيئة داعمة: ركّز على القطاعات الداخلة",
                  "NEUTRAL": "• بيئة محايدة: انتقائية وثقة بالدخول المبكر المؤكد"}.get(bias, "• البيانات قيد التجهيز"))
        return [f"{face} <b>{txt}</b>" + (f"  ·  سيولة عالمية {sc:.0f}/100" if sc is not None else "")] + L

    def _heartbeat(self, now: float, stats: dict) -> None:
        """تقرير الفحص: وضع السوق ← أين تتجه السيولة ← ترتيب القطاعات والشبكات ← حيتان Hyperliquid ← رأيي."""
        if not self._report_due(now):
            return
        e, meta = html.escape, self.state.data["meta"]
        secs, chs = self.rank.get("sectors", []), self.rank.get("chains", [])
        n_scans = max([r["t"]["n"] for r in secs] or [0])
        wr, n = self.brain.win_rate()
        L = [f"📡 <b>تقرير الرادار</b>  ·  {now_label(self.cfg.get('run.timezone'))}", LINE_S]
        L += self._opinion()[:1]
        heads = []
        if self.deploy:
            d0 = self.deploy[0]
            heads.append(f"{e(str(d0['chain']))} (دولار جديد {(d0.get('of_global') if d0.get('of_global') is not None else d0['share']) * 100:.0f}%)")
        for r in secs[:1]:
            if r["status"] in ("INFLOW", "NEW_IN") or r["score"] >= float(self.cfg.get("report.min_rank_score")):
                heads.append(f"{e(r['label'])}")
        L.append("💧 <b>السيولة تتجه إلى:</b> " + (" · ".join(heads) if heads else "لا اتجاه واضح بعد"))
        if n_scans < 3:
            L.append(f"<i>⏳ جارٍ جمع التاريخ ({n_scans} فحوصات): الترتيب يكتمل خلال ساعة</i>")
        top = int(self.cfg.get("report.top_sectors"))
        L += ["", f"🏆 <b>القطاعات (الأقرب للصعود)</b>  <i>فُحص {len(stats)}/{len(self.cfg.sectors)}</i>"]
        for k, r in enumerate(secs[:top]):
            t = r["t"]
            extra = ""
            if r["status"] == "INFLOW":
                extra = f" داخلة منذ {t['up']} فحوصات"
            elif r["status"] == "NEW_IN":
                extra = " دخول جديد"
            elif r["fc"] >= 0.25:
                extra = " متوقع بنمط تاريخي"
            L.append(f"{NUM[k]} {STATUS_ICON[r['status']]} <b>{e(r['label'])}</b>{extra}  <i>{r['heat']:+.1f}%</i>")
        out = [r for r in secs if r["status"] in ("OUTFLOW", "NEW_OUT")][:3]
        if out:
            L.append("🔻 <b>تخرج منها:</b> " + " · ".join(f"{e(r['label'])} ({r['t']['down']})" for r in out))
        if chs:
            L += ["", "⛓ <b>الشبكات</b>"]
            for k, r in enumerate(chs[: int(self.cfg.get("report.top_chains"))]):
                d1h = r["t"]["d1h"]
                L.append(f"{NUM[k]} {STATUS_ICON[r['status']]} <b>{e(r['label'])}</b> {r['level']:.0f}"
                         + (f" ({d1h:+.0f}/ساعة)" if d1h is not None and abs(d1h) >= 1 else ""))
            cout = [r for r in chs if r["status"] in ("OUTFLOW", "NEW_OUT")][:2]
            if cout:
                L.append("🔻 <b>تخرج منها:</b> " + " · ".join(e(r["label"]) for r in cout))
        L += self._hl_lines()
        prev = meta.get("last_rank") or {}
        cur = {r["key"]: r["status"] for r in secs}
        chg = []
        for r in secs:
            p = prev.get(r["key"])
            if p and p != r["status"] and r["status"] in ("INFLOW", "NEW_IN", "OUTFLOW", "NEW_OUT"):
                chg.append(("▲ " if r["status"] in ("INFLOW", "NEW_IN") else "▼ ") + f"{e(r['label'])}: {STATUS_AR[r['status']]}")
        if chg:
            L += ["", "🔄 <b>تغيّر منذ آخر تقرير:</b> " + " · ".join(chg[:3])]
        L += ["", "🧠 <b>رأيي</b>"] + self._opinion()[1:]
        near = [f"{e(sym)} {sc:.0f}" for sc, sym, _ in self.summary.get("near_miss", [])[:3]]
        planned = self.summary.get("planned") or []
        L.append("• " + (f"صفقات هذا الفحص: {len(planned)} (" + " · ".join(f"#{e(x)}" for x in planned) + ") ← التفاصيل في الرسائل التالية" if planned
                         else "لا صفقات مؤكدة الآن" + (f" · الأقرب: {' · '.join(near)}" if near else "")))
        op = self.state.data["open"]
        if op:
            L += ["", "📂 <b>مفتوحة:</b> " + " · ".join(
                f"#{e(p['symbol'])} {((p.get('last') or p['entry']) / p['entry'] - 1) * 100:+.1f}%" + (f" ✓T{p['hit']}" if p.get("hit") else "") for p in op[:4])]
        if n:
            L.append(f"📊 أُغلقت {n}" + (f" · نجاح {wr * 100:.0f}%" + (" (عينة صغيرة)" if n < 10 else "") if wr is not None else ""))
        L.append("<i>⚠️ ليست نصيحة مالية</i>")
        if self._send(safe_join(L, 3900)):
            meta["last_heartbeat"] = now
            meta["last_rank"] = cur
            meta["last_glob"] = (self.glob or {}).get("score")

    def _report_errors(self, now: float) -> None:
        errs = self.summary["errors"]
        if not errs or not self.cfg.get("run.notify_errors"):
            return
        d = self.state.data
        if now - d.get("last_error_ts", 0) < 6 * 3600:
            return
        if self._send("⚠️ <b>أخطاء في تشغيل الرادار</b>\n" + "\n".join(f"• {html.escape(e[:160])}" for e in errs[:5])):
            d["last_error_ts"] = now

    def write_step_summary(self) -> None:
        path = os.environ.get("GITHUB_STEP_SUMMARY")
        if not path:
            return
        try:
            with open(path, "a", encoding="utf-8") as f:
                f.write(f"### رادار السيولة — تشغيلة #{self.state.data['meta']['runs']}\n")
                f.write(f"- بيانات لحظية: {self.summary.get('live')} | الحد الأدنى: {self.summary.get('threshold')}\n")
                f.write(f"- إشارات: {self.summary['signals']}\n- أقرب المرشحين: {self.summary['near_miss']}\n")
                f.write(f"- قطاعات ساخنة: {[s['label'] for s in self.summary['sectors'].values() if s['hot']]}\n")
                f.write(f"- شبكات مُفعَّلة: {self.summary.get('triggers')}\n- CoinGecko: {self.summary.get('cg')}\n")
                if self.summary["errors"]:
                    f.write(f"- ⚠️ أخطاء: {self.summary['errors']}\n")
        except OSError:
            pass


# ======================================================================
# selftest
# ======================================================================
REQUIRED_KEYS = {
    "run": ["quiet_interval_minutes", "min_score", "max_alerts_per_run", "cooldown_hours", "timezone", "heartbeat_hours", "notify_outcomes",
            "notify_errors", "dex_confirm_top", "time_budget_sec", "flex_score", "flex_evidence", "max_flex_per_run", "watch_floor", "max_watch"],
    "universe": ["min_market_cap", "max_market_cap", "min_volume_24h", "per_page"],
    "gates": ["max_coin_24h", "max_coin_1h", "flex_max_24h", "flex_max_1h"],
    "live": ["enabled", "exchanges", "match_tolerance", "snapshot_hours", "klines_per_run"],
    "paprika": ["monthly_budget"],
    "macro": ["enabled", "refresh_minutes", "mint_alert_usd"],
    "quant": ["shadow_top", "shadow_cooldown_h", "shadow_horizon_h", "shadow_weight", "min_n", "min_total", "shrink_k", "adj_gain",
              "lesson_cap", "total_cap", "apply_adjustments", "auto_thresholds", "calib_min", "wallet_min_n", "report_hours",
              "retention_days", "obs_days"],
    "db": ["path"],
    "report": ["history_scans", "top_sectors", "top_chains", "min_rank_score", "rank_adj"],
    "unlock": ["days", "block_pct", "warn_pct"],
    "hl": ["enabled", "top_n", "top_n_lose", "min_loss", "min_account", "min_pnl", "poll_per_run", "min_position", "min_long", "min_net"],
    "chainflow": ["refresh_hours", "max_per_run", "min_sector_score", "min_tvl_growth", "max_groups"],
    "quality": ["klines_top", "ls_top", "min_quality", "warn_manip", "block_manip", "hot_funding", "macro_max"],
    "rotation": ["enabled", "min_source_heat", "min_conf", "window_low", "window_high", "max_alerts_per_run", "cooldown_hours",
                 "max_coins", "prior_lag_h", "prior_corr"],
    "sector": ["hot_heat", "min_breadth", "laggard_gap", "laggard_max_24h", "min_corr", "max_7d_dump"],
    "waterfall": ["native_24h", "native_1h", "max_triggers", "min_corr", "laggard_gap"],
    "attention": ["alpha", "warmup_runs", "trending_penalty"],
    "bridge": ["min_stable_inflow_usd_6h", "min_stable_inflow_pct_6h", "history_hours"],
    "targets": ["min_t1_pct", "max_target_pct", "wall_min_usd", "wall_vs_volume", "wall_band_pct", "depth_limit",
                "orderbook_top", "flow_share", "stop_atr_mult"],
    "risk": ["default_daily_vol", "stop_min", "stop_max", "rr", "horizon_hours"],
    "positions": ["trail_after_t1", "max_hold_hours", "momentum_break_pct"],
    "distribution": ["enabled", "warn_cooldown_hours", "max_warnings_per_run", "exchange_inflow_usd", "climax_24h",
                     "climax_pullback_1h", "climax_vol_ratio"],
    "whales": ["min_usd", "min_liquidity", "first_run_lookback_min", "max_wallets", "sell_block_usd", "token_flow_check"],
    "discovery": ["enabled", "min_usd", "min_hits", "max_wallets", "weight"],
    "context": ["news_hours"],
    "dex": ["min_liquidity", "identity_low", "identity_high", "min_txns_h1"],
    "learning": ["min_samples", "max_alpha", "alpha_k", "lr", "l2", "win_window"],
    "backtest": ["candles", "pages", "top_per_group", "horizon_hours", "min_trades", "apply_tuned"],
    "coingecko": ["monthly_budget", "refresh_minutes_live", "refresh_minutes_nolive", "max_cache_age_hours_live",
                  "max_cache_age_hours_nolive", "trending_refresh_minutes", "retry_after_fail_minutes"],
    "network": ["coingecko_interval_free", "coingecko_interval_key"],
}
SLUG = re.compile(r"^[a-z0-9][a-z0-9\-]*$")


def validate_config(cfg) -> tuple:
    """يفحص config.yaml: مفاتيح ناقصة، عناوين خاطئة، قيم غير منطقية. يعيد (أخطاء، تحذيرات)."""
    errors, warns = [], []
    for sec, keys in REQUIRED_KEYS.items():
        for k in keys:
            try:
                cfg.get(f"{sec}.{k}")
            except KeyError:
                errors.append(f"مفتاح ناقص: {sec}.{k}")
    for p in ("context.llm.model", "context.llm.max_calls_per_run"):
        try:
            cfg.get(p)
        except KeyError:
            errors.append(f"مفتاح ناقص: {p}")
    if not cfg.sectors:
        errors.append("قسم sectors فارغ")
    cats = {}
    for k, s in cfg.sectors.items():
        c = s.get("category") if isinstance(s, dict) else None
        if not c or not SLUG.match(str(c)):
            errors.append(f"قطاع {k}: category غير صالح ({c})")
        elif c in cats:
            warns.append(f"قطاع {k} يكرر فئة {cats[c]}")
        cats[c] = k
        if not s.get("label"):
            warns.append(f"قطاع {k} بلا label")
    for k, e in cfg.ecosystems.items():
        if not (e.get("category") and SLUG.match(str(e["category"]))) or not e.get("chain"):
            errors.append(f"نظام {k}: category/chain غير صالح")
    seen = set()
    for w in cfg.whales.get("wallets") or []:
        if not valid_wallet(w):
            errors.append(f"محفظة غير صالحة: {w.get('label')} {w.get('chain')} {w.get('address')}")
            continue
        key = (str(w["chain"]).lower(), str(w["address"]).lower())
        if key in seen:
            warns.append(f"محفظة مكررة: {w.get('label')}")
        seen.add(key)
        if not 0 <= float(w.get("weight", 1.0)) <= 1.0:
            errors.append(f"وزن خارج [0,1]: {w.get('label')}")
        if str(w.get("role", "whale")).lower() not in ("whale", "fund", "mm"):
            errors.append(f"دور محفظة غير معروف (whale/fund/mm): {w.get('label')}")
    for n, a in (cfg.whales.get("exchanges") or {}).items():
        if not EVM_ADDR.match(str(a)):
            errors.append(f"عنوان منصة غير صالح: {n}")
    try:
        bad = [x for x in cfg.get("live.exchanges") if x not in Exchanges.SOURCES]
        if bad:
            errors.append(f"live.exchanges مصادر غير معروفة: {bad}")
        if not 0 < float(cfg.get("run.min_score")) < 100:
            errors.append("run.min_score يجب أن يكون بين 0 و100")
        if float(cfg.get("coingecko.monthly_budget")) > 10000:
            warns.append("monthly_budget يتجاوز حد الخطة المجانية (10,000)")
        if float(cfg.get("targets.max_target_pct")) < float(cfg.get("targets.min_t1_pct")):
            errors.append("targets.max_target_pct أصغر من min_t1_pct")
    except (KeyError, TypeError, ValueError):
        pass
    return errors, warns


# ---------------------------------------------------------------------- بيانات اصطناعية وبدائل
def _st_spark(rng, factor, drift=0.0, n=168):
    r = factor + rng.normal(0, 0.004, n)
    r[-24:] += drift
    return list(np.exp(np.cumsum(r)) * 10.0)


def _st_row(cid, sym, sp, ch1, ch24, ch7, mcap=2e8, vol=2e7):
    return {"id": cid, "symbol": sym, "name": sym.title(), "current_price": sp[-1], "market_cap": mcap,
            "total_volume": vol, "price_change_percentage_1h_in_currency": ch1,
            "price_change_percentage_24h_in_currency": ch24, "price_change_percentage_7d_in_currency": ch7,
            "sparkline_in_7d": {"price": sp}}


def _st_hot(seed=1, prefix="r"):
    rng = np.random.default_rng(seed)
    f = rng.normal(0, 0.01, 168)
    rows = [_st_row(f"{prefix}{i}", f"{prefix.upper()}{i}", _st_spark(rng, f, 0.006), 0.4, 14 + rng.normal(0, 2), 10)
            for i in range(11)]
    rows.append(_st_row(f"{prefix}lag", "LAG", _st_spark(rng, f, 0.0), 0.8, -1.0, 2.0, mcap=8e7, vol=8e6))
    return rows


def _st_flat(seed, prefix):
    rng = np.random.default_rng(seed)
    f = rng.normal(0, 0.004, 168)
    return [_st_row(f"{prefix}{i}", f"{prefix.upper()}{i}", _st_spark(rng, f), 0.0, rng.normal(0, 1), 0.0)
            for i in range(10)]


class _FakeCG:
    def __init__(self, cats, natives=(), prices=None):
        self.cats, self.natives, self._prices, self.calls = cats, list(natives), prices or {}, 0

    def global_stats(self):
        return {"mcap": 2.3e12, "btc_dom": 54.0, "mcap_ch24": 2.0, "vol24": 9e10}

    def markets(self, category=None, ids=None, per_page=60, sparkline=True):
        self.calls += 1
        rows = self.cats.get(category, []) if category else [r for r in self.natives if r["id"] in (ids or [])]
        return [c for c in (Coin.from_api(r) for r in rows) if c]

    def prices(self, ids):
        self.calls += 1
        return {i: self._prices[i] for i in ids if i in self._prices}

    def trending(self):
        self.calls += 1
        return set()

    def category_ids(self):
        self.calls += 1
        return []


class _FakeLlama:
    def __init__(self, stables=None):
        self.stables = stables or {"ethereum": 1.6e11}

    def chains_tvl(self):
        return {"ethereum": 5e10}

    def stablecoin_supply(self):
        return dict(self.stables)

    def coin_prices(self, ids):
        return {}

    def protocols(self):
        return dict(getattr(self, "proto", {}) or {})


class _FakeMacro:
    """مزوّد ماكرو وهمي: مستقرات تنمو، حجم DEX يرتفع، تمويل معتدل."""

    def __init__(self, strong=True):
        self.strong = strong

    def stable_summary(self):
        k = 1.0 if self.strong else -1.0
        return {"now": 2.0e11 * (1 + 0.012 * k), "d1": 2.0e11 * (1 + 0.004 * k) - (7e8 if self.strong else 0), "d7": 2.0e11,
                "d30": 1.9e11}

    def dex(self, chain=None):
        return {"t24": 5e9, "c1": 3.0, "c7": 25.0 if self.strong else -20.0, "prots": []}

    def fees(self, chain=None):
        return {"t24": 2e6, "c1": 1.0, "c7": 30.0 if self.strong else -15.0,
                "prots": [{"cat": "Lending", "t24": 1e6, "c7": 40.0}, {"cat": "Dexs", "t24": 5e5, "c7": 10.0}]}

    def revenue(self, chain=None):
        return {"t24": 1e6, "c1": 1.0, "c7": 22.0 if self.strong else -10.0, "prots": []}

    def stable_chart(self, chain):
        up = 1.0 if self.strong else -1.0
        base = 5e9
        return {"now": base * (1 + 0.03 * up), "d1_usd": 3e8 * up, "d1_pct": 0.6 * up, "d7_usd": 1.5e8 * up, "d7_pct": 3.0 * up}

    def derivs(self):
        return {"BTC": {"funding": 12.0, "oi_usd": 3e10, "mark": 60000.0}, "ETH": {"funding": 9.0, "oi_usd": 1.5e10, "mark": 3000.0},
                "LAG": {"funding": 120.0, "oi_usd": 2e7, "mark": 1.0}}

    def commits(self, repo):
        return {"last4": 120, "prev4": 90, "growth": 0.33}

    def open_interest(self):
        return {"t24": 3.0e10, "c1": 1.0, "c7": 5.0, "prots": []}

    def longshort(self, base):
        return 1.2


class _FakeDex:
    def __init__(self, price, tokens=None):
        self.price, self._tokens = price, tokens or []

    def search(self, q):
        if q != "LAG":
            return []
        return [{"chainId": "ethereum", "pairAddress": "0xpair", "baseToken": {"address": "0xLAG", "symbol": "LAG", "name": "Lag"},
                 "priceUsd": str(self.price), "liquidity": {"usd": 600000}, "marketCap": 8e7, "fdv": 9e7,
                 "volume": {"h1": 400000, "h24": 3000000}, "txns": {"h1": {"buys": 70, "sells": 20}},
                 "priceChange": {"h1": 0.8, "h24": -1.0}, "url": "https://dexscreener.com/x"}]

    def tokens(self, chain, addrs):
        return list(self._tokens)


class _FakeEx:
    src = "fake"

    def __init__(self, tickers=None, book=None):
        self._t, self._book = tickers or {}, book

    def tickers(self):
        return dict(self._t)

    def orderbook(self, base, limit=100):
        return self._book

    def klines(self, base, limit=500, pages=1):
        n = min(int(limit) * max(1, int(pages)), 600)
        grp = zlib.crc32(base[:2].encode())
        f = np.random.default_rng(grp).normal(0, 0.012, n)
        idio = np.random.default_rng(zlib.crc32(base.encode())).normal(0, 0.006, n)
        c = 10.0 * np.exp(np.cumsum(f * 0.8 + idio))
        t0 = 1_700_000_000_000
        rows, prev = [], c[0]
        for i in range(n):
            rows.append([t0 + i * 3600_000, prev, c[i] * 1.004, c[i] * 0.996, c[i], 5e5])
            prev = c[i]
        return rows


class _FakeNotifier:
    def __init__(self):
        self.sent = []

    def send(self, text):
        self.sent.append(text)
        return True


class _FakeXfer:
    def __init__(self, wallet_txs=None, contract_txs=None):
        self.w, self.c = wallet_txs, contract_txs

    def supports(self, chain):
        return True

    def wallet(self, chain, addr, since_ts=None, now=None):
        return self.w

    def contract(self, chain, contract):
        return self.c


class _FakeHttp:
    def __init__(self, routes):
        self.routes = routes

    def _find(self, url):
        for k, v in self.routes.items():
            if k in url:
                return v
        return None

    def get_json(self, url, params=None, headers=None, retries=3, quiet=False):
        return self._find(url)

    def get_text(self, url, params=None, headers=None, retries=3, quiet=False):
        return self._find(url)

    def post_json(self, url, payload, headers=None, retries=3, quiet=False):
        return self._find(url)


NOW0 = 1_800_000_000.0


def _st_cfg(**over):
    base = load_config()
    cfg = Config(copy.deepcopy(base.settings), env={})
    cfg.settings["run"].update(min_score=44, heartbeat_hours=0, message_style="full")
    cfg.settings["coingecko"]["monthly_budget"] = 10 ** 9
    for sec, kv in over.items():
        cfg.settings[sec].update(kv)
    cfg.whales = cfg.settings["whales"]
    return cfg


def _st_cats():
    cats = {"real-world-assets-rwa": _st_hot(1)}
    for i, cat in enumerate(["zero-knowledge-zk", "artificial-intelligence", "depin", "layer-2"]):
        cats[cat] = _st_flat(10 + i, f"f{i}")
    return cats


def _st_tickers(rows, lag_price=None):
    t = {}
    for r in rows:
        c = Coin.from_api(r)
        t[c.symbol] = {"price": c.price, "ch24": c.ch24h, "qvol": c.volume * 0.3, "src": "fake"}
    if lag_price:
        t["LAG"]["price"] = lag_price
    return t


def _st_book(p):
    asks = [(p * (1 + 0.001 * (i + 1)), 30.0 / p) for i in range(40)]          # عمق خفيف ~ $30 لكل مستوى
    asks += [(p * (1.06 + 0.001 * i), 50000.0 / p) for i in range(5)]           # جدار بيع ≈ $250K عند +6%
    bids = [(p * (1 - 0.001 * (i + 1)), 30.0 / p) for i in range(40)]
    bids += [(p * (0.95 - 0.001 * i), 40000.0 / p) for i in range(5)]
    return {"asks": sorted(asks), "bids": sorted(bids, reverse=True)}


def _st_engine(tmp, cats=None, tickers=None, book=None, dex_price=None, now=NOW0, cfg=None, xfer=None, dex_tokens=None,
               state=None, judge=None, news=None, macro=None, proto=None, db=True):
    cfg = cfg or _st_cfg()
    state = state or State(Path(tmp) / "state.json")
    holder = {"t": now}
    rows = _st_hot(1)
    lag = Coin.from_api(rows[-1]).price
    svc = Services(cg=_FakeCG(cats if cats is not None else _st_cats()), llama=_FakeLlama(),
                   dex=_FakeDex(dex_price or lag, dex_tokens),
                   ex=_FakeEx(tickers if tickers is not None else _st_tickers(rows), book if book is not None else _st_book(lag)),
                   xfer=xfer, notifier=_FakeNotifier(), judge=judge, news=news, macro=macro,
                   db=RadarDB(":memory:") if db is True else db)
    if proto:
        svc.llama.proto = proto
    return Engine(cfg, state, svc, now_fn=lambda: holder["t"]), svc, state, holder


# ---------------------------------------------------------------------- الاختبارات
def _t_config():
    errs, _ = validate_config(load_config())
    assert not errs, errs
    broken = Config({"run": {}}, env={})
    assert validate_config(broken)[0], "يجب أن يكتشف الإعدادات الناقصة"


def _t_analytics():
    coins = [c for c in (Coin.from_api(r) for r in _st_hot(1)) if c]
    prof = correlation_profile(coins)
    assert prof["avg_corr"] > 0.5 and prof["idx_24h"] > 5 and prof["per_coin"]["rlag"]["corr"] > 0.5
    lags = find_laggards(coins, prof["per_coin"], group_summary(coins)["median_24h"], 4.0, 6.0, 0.4)
    assert [x["coin"].symbol for x in lags] == ["LAG"]


def _t_targets():
    p = 100.0
    spark = [100 + 8 * math.sin(i / 6.0) for i in range(168)]
    book = _st_book(p)
    tc, rc = load_config().get("targets"), load_config().get("risk")
    small = build_plan(p, spark, 6.0, 20.0, 100_000, book, 600_000, 160_000, tc, rc)
    big = build_plan(p, spark, 6.0, 20.0, 3_000_000, book, 600_000, 160_000, tc, rc)
    assert small["walls_up"] and 5.0 < small["walls_up"][0]["dist_pct"] < 7.0
    assert small["ceiling"] is not None and small["targets"][-1]["price"] < small["ceiling"]["price"]  # تدفق صغير: سقف عند الجدار
    assert big["ceiling"] is None and big["targets"][-1]["pct"] > small["targets"][-1]["pct"]          # تدفق ضخم: يبتلع الجدار
    for plan in (small, big):
        assert plan["stop"] < p and 0 < plan["stop_pct"] <= 12.0
        prices = [t["price"] for t in plan["targets"]]
        assert prices == sorted(prices) and all(t["pct"] <= tc["max_target_pct"] for t in plan["targets"])
    assert abs(absorb_price([(101, 1000), (102, 1000)], 150_000) - 102) < 1e-9
    assert dex_push_price(1.0, 100_000, 10_000) > 1.2 and absorb_price([(101, 10)], 1e6) is None
    only_dex = build_plan(p, [], 6.0, None, 50_000, None, 400_000, 40_000, tc, rc)
    assert only_dex["targets"] and not only_dex["has_book"]


def _t_pipeline(tmp):
    eng, svc, state, _ = _st_engine(tmp)
    summary = eng.run()
    assert summary["sectors"]["rwa"]["hot"] and not summary["errors"], summary["errors"]
    assert summary["live"] == "fake"
    msgs = [m for m in svc.notifier.sent if "إشارة شراء" in m and "LAG" in m]
    assert msgs, summary["near_miss"]
    m = msgs[0]
    for needle in ("لماذا الآن", "الأهداف", "T1", "T2", "الوقف", "عائد/مخاطرة", "جدار بيع", "السوق"):
        assert needle in m, needle
    assert len(m) < 4000
    pos = state.data["open"][0]
    assert pos["symbol"] == "LAG" and len(pos["targets"]) >= 2 and pos["stop"] < pos["entry"] < pos["targets"][0]["price"]
    t1 = pos["targets"][0]["pct"]
    assert 2.9 <= t1 <= 7.0, t1  # الهدف الأول قبل جدار البيع (+6%) وليس بعده


def _t_lifecycle(tmp):
    eng, svc, state, holder = _st_engine(tmp)
    eng.run()
    pos = state.data["open"][0]
    tick = _st_tickers(_st_hot(1))
    tick["LAG"]["price"] = pos["targets"][0]["price"] * 1.001
    holder["t"] += 600
    e2 = Engine(eng.cfg, state, Services(**{**svc.__dict__, "ex": _FakeEx(tick, None)}), now_fn=lambda: holder["t"])
    e2.run()
    pos = state.data["open"][0]
    assert pos["hit"] == 1 and pos["stop_cur"] >= pos["entry"], "بعد T1 ينتقل الوقف لنقطة الدخول"
    assert any("حقق" in m and "T1" in m for m in svc.notifier.sent)
    tick["LAG"]["price"] = pos["entry"] * 0.995
    holder["t"] += 600
    Engine(eng.cfg, state, Services(**{**svc.__dict__, "ex": _FakeEx(tick, None)}), now_fn=lambda: holder["t"]).run()
    assert not state.data["open"] and state.data["closed"][-1]["y"] == 1 and state.data["closed"][-1]["reason"] == "trail"
    assert state.data["model"]["n"] == 1 and any("✅" in m for m in svc.notifier.sent)


def _t_stop_loss(tmp):
    eng, svc, state, holder = _st_engine(tmp)
    eng.run()
    pos = state.data["open"][0]
    tick = _st_tickers(_st_hot(1))
    tick["LAG"]["price"] = pos["stop"] * 0.99
    holder["t"] += 600
    Engine(eng.cfg, state, Services(**{**svc.__dict__, "ex": _FakeEx(tick, None)}), now_fn=lambda: holder["t"]).run()
    assert state.data["closed"][-1]["y"] == 0 and state.data["closed"][-1]["reason"] == "stop"


def _t_distribution(tmp):
    cfg = _st_cfg()
    cfg.whales["wallets"] = [{"label": "DWF", "chain": "ethereum", "address": "0x" + "ab" * 20, "weight": 1.0}]
    cfg.whales["exchanges"] = {"Binance": "0x" + "cd" * 20}
    tx = [{"timeStamp": str(int(NOW0) - 60), "from": "0x" + "ab" * 20, "to": "0x" + "cd" * 20,
           "value": str(int(100_000 * 1e18)), "tokenDecimal": "18", "tokenSymbol": "TOK", "contractAddress": "0xTOK"}]
    pair = [{"chainId": "ethereum", "baseToken": {"address": "0xtok", "symbol": "TOK", "name": "Tok"}, "priceUsd": "2.0",
             "liquidity": {"usd": 900000}, "marketCap": 5e7, "fdv": 6e7, "volume": {}, "txns": {}, "priceChange": {}}]
    eng, svc, state, _ = _st_engine(tmp, cfg=cfg, xfer=_FakeXfer(tx), dex_tokens=pair)
    eng.run()
    w = [m for m in svc.notifier.sent if "تحذير تصريف" in m]
    assert w and "TOK" in w[0], svc.notifier.sent


def _t_position_warning(tmp):
    eng, svc, state, holder = _st_engine(tmp)
    eng.run()
    pos = state.data["open"][0]
    tick = _st_tickers(_st_hot(1))
    up = pos["entry"] * 1.04
    tick["LAG"]["price"] = up
    holder["t"] += 600
    e = Engine(eng.cfg, state, Services(**{**svc.__dict__, "ex": _FakeEx(tick, None)}), now_fn=lambda: holder["t"])
    e.run()
    tick["LAG"]["price"] = up * 0.95
    holder["t"] += 600
    Engine(eng.cfg, state, Services(**{**svc.__dict__, "ex": _FakeEx(tick, None)}), now_fn=lambda: holder["t"]).run()
    assert any("ضعف الزخم" in m for m in svc.notifier.sent), [m[:40] for m in svc.notifier.sent]


def _t_budget_cache(tmp):
    cats = _st_cats()
    eng, svc, state, holder = _st_engine(tmp, cats=cats, tickers={})  # بدون طبقة لحظية
    eng.run()
    calls = svc.cg.calls
    eng.cfg.settings["coingecko"]["monthly_budget"] = 1
    state.data["cg"]["tokens"] = 0.0
    holder["t"] += 4 * 3600
    s = Engine(eng.cfg, state, svc, now_fn=lambda: holder["t"]).run()
    assert svc.cg.calls == calls and s["sectors"]["rwa"]["hot"], "عند نفاد الميزانية يعمل من الكاش"
    cfg = load_config()
    est = estimate_cg_usage(cfg, True)
    assert est["per_month"] < 10000 and est["ok"], est
    st = {"cg": {"tokens": 0.0, "ts": NOW0, "month": "", "used": 0}}
    b = Budget(st, _st_cfg(coingecko={"monthly_budget": 9000}), NOW0 + 600)
    assert 1.9 < st["cg"]["tokens"] < 2.3 and b.take() and b.take() and not b.take()


def _t_live_overlay(tmp):
    rows = _st_hot(1)
    tick = _st_tickers(rows)
    tick["R0"]["price"] *= 3.0  # رمز مشترك لعملة مختلفة: يجب رفضه
    eng, svc, state, _ = _st_engine(tmp, tickers=tick)
    eng.run()
    c = eng.coin_index
    assert "r0" not in c and "rlag" in c and c["rlag"].live and c["rlag"].xvol > 0


def _t_brain():
    cfg = load_config()
    b = Brain(cfg, {"closed": []})
    rng = np.random.default_rng(0)
    samples = [({"whale": w, "sector": 0.5, "gap": 0.5}, int(w == 1.0)) for w in (float(rng.random() > 0.5) for _ in range(60))]
    d0 = b.model_p({"whale": 1.0}) - b.model_p({"whale": 0.0})
    for i in range(0, 60, 10):
        b.learn(samples[i:i + 10])
    assert b.model_p({"whale": 1.0}) - b.model_p({"whale": 0.0}) > d0 and b.alpha() > 0
    assert Brain(cfg, {"closed": [{"y": 0}] * 20}).threshold() > cfg.get("run.min_score")
    assert Brain(cfg, {"closed": [{"y": 1}] * 20}).threshold() < cfg.get("run.min_score")
    old = {"closed": [], "model": {"theta": {"sector": 1.0}, "theta0": {"sector": 1.0}, "bias": -3.0, "bias0": -3.0, "n": 0}}
    Brain(cfg, old).score({"sector": 0.5, "context": 0.4})  # ترحيل نموذج قديم لا يكسر


def _t_bridge():
    cfg = load_config()
    st = {"chains": {"ethereum": {"hist": [[NOW0 - 6 * 3600, 5e10, 1.0e11]]}}}
    f = bridge_update(st, {"ethereum": 5.1e10}, {"ethereum": 1.006e11}, NOW0, cfg)["ethereum"]
    assert f["flag"] and f["d6_usd"] > 3e7 and 0 < f["score"] <= 1
    assert bridge_update({}, {"ethereum": 5e10}, {"ethereum": 1e11}, NOW0, cfg)["ethereum"]["score"] is None


def _t_whale_bot():
    cfg = _st_cfg()
    cfg.whales["exchanges"] = {"Binance": "0x" + "cd" * 20}
    cfg.whales["wallets"] = [{"label": "MM", "chain": "ethereum", "address": "0x" + "ab" * 20, "weight": 0.5},
                             {"label": "bad", "chain": "ethereum", "address": "0x123"}]
    tx = [{"timeStamp": str(int(NOW0) - 60), "from": "0x" + "cd" * 20, "to": "0x" + "ab" * 20, "value": str(int(200000 * 1e18)),
           "tokenDecimal": "18", "tokenSymbol": "TOK", "contractAddress": "0xTOK"},
          {"timeStamp": str(int(NOW0) - 90), "from": "0xs", "to": "0x" + "ab" * 20, "value": "5", "tokenDecimal": "18",
           "tokenSymbol": "USDT", "contractAddress": "0xusdt"}]
    pair = [{"chainId": "ethereum", "baseToken": {"address": "0xtok", "symbol": "TOK", "name": "Tok"}, "priceUsd": "2.0",
             "liquidity": {"usd": 900000}, "marketCap": 5e7, "fdv": 6e7, "volume": {}, "txns": {}, "priceChange": {}}]
    wb = WhaleBot(cfg, _FakeXfer(tx, tx), None, _FakeDex(1.0, pair), {"wallets": {"evm": {}, "sol": {}}})
    assert len(wb.wallets) == 1
    ev = wb.scan_wallets(NOW0)
    assert len(ev) == 1 and ev[0]["kind"] == "exchange_outflow" and abs(ev[0]["usd"] - 400000) < 1 and ev[0]["weight"] == 0.5
    assert wb.scan_wallets(NOW0) == []
    fl = wb.token_exchange_flow("ethereum", "0xtok", 2.0, NOW0)
    assert abs(fl["out_usd"] - 400000) < 1


def _t_exchange_parsers():
    n = 60

    def rows_binance():
        return [{"symbol": f"C{i}USDT", "lastPrice": "2", "openPrice": "1.9", "quoteVolume": "1000000"} for i in range(n)] + \
               [{"symbol": "BTC3LUSDT", "lastPrice": "1", "openPrice": "1", "quoteVolume": "9"}, {"symbol": "ETHBTC", "lastPrice": "1"}]

    for name in ("binance_vision", "mexc"):
        ex = Exchanges(_FakeHttp({"ticker/24hr": rows_binance(),
                                   "klines": [[1700000000000 + i * 3600000, "1", "2", "0.5", "1.5", "10", 0, "15"] for i in range(3)],
                                   "depth": {"bids": [["1", "5"]], "asks": [["2", "3"]]}}), [name])
        t = ex.tickers()
        assert len(t) == n and abs(t["C0"]["ch24"] - 5.263) < 0.01 and "BTC3L" not in t and ex.src == name
        k = ex.klines("C0", limit=3)
        assert len(k) == 3 and k[0][4] == 1.5 and k[0][5] == 15.0
        assert ex.orderbook("C0")["asks"] == [(2.0, 3.0)]
    ex = Exchanges(_FakeHttp({"spot/tickers": [{"currency_pair": f"C{i}_USDT", "last": "2", "change_percentage": "3.5", "quote_volume": "1e6"} for i in range(n)],
                               "candlesticks": [[str(1700000000 + i * 3600), "15", "1.5", "2", "0.5", "1", "10", "true"] for i in range(3)],
                               "order_book": {"asks": [["2", "3"]], "bids": [["1", "5"]]}}), ["gate"])
    t = ex.tickers()
    assert len(t) == n and t["C1"]["ch24"] == 3.5
    k = ex.klines("C0", limit=3)
    assert k[0][1] == 1.0 and k[0][4] == 1.5 and k[0][5] == 15.0 and k[0][0] == 1700000000000
    ex = Exchanges(_FakeHttp({"allTickers": {"data": {"ticker": [{"symbol": f"C{i}-USDT", "last": "2", "changeRate": "0.035", "volValue": "1e6"} for i in range(n)]}},
                               "market/candles": {"data": [[str(1700007200 - i * 3600), "1", "1.5", "2", "0.5", "10", "15"] for i in range(3)]},
                               "level2_100": {"data": {"asks": [["2", "3"]], "bids": [["1", "5"]]}}}), ["kucoin"])
    t = ex.tickers()
    assert len(t) == n and abs(t["C0"]["ch24"] - 3.5) < 1e-9
    k = ex.klines("C0", limit=3)
    assert [r[0] for r in k] == sorted(r[0] for r in k) and k[0][4] == 1.5
    assert Exchanges(_FakeHttp({}), ["gate"]).tickers() == {}  # فشل كل المصادر لا يرمي استثناء


def _t_transfers_news_llm():
    bs = Blockscout(_FakeHttp({"token-transfers": {"items": [{
        "timestamp": "2026-10-01T10:00:00.000000Z", "from": {"hash": "0xa"}, "to": {"hash": "0xb"},
        "token": {"address_hash": "0xtok", "symbol": "TOK", "type": "ERC-20"}, "total": {"value": "1000000", "decimals": "6"}}]}}))
    r = bs.wallet_transfers("base", "0xb")
    assert r and r[0]["tokenSymbol"] == "TOK" and r[0]["tokenDecimal"] == "6" and int(r[0]["timeStamp"]) > 1_700_000_000
    assert Transfers(None, bs).supports("base") and not Transfers(None, bs).supports("bsc")
    rss = ("<rss><channel><item><title>Ondo Finance expands RWA with ONDO listing</title>"
           "<pubDate>Wed, 01 Oct 2026 10:00:00 GMT</pubDate></item><item><title>Unrelated news</title></item></channel></rss>")
    items = News(_FakeHttp({"feed": rss}), ["https://x/feed"]).fetch()
    assert len(items) == 2
    now = datetime(2026, 10, 1, 12, 0, tzinfo=timezone.utc).timestamp()
    hit = News.match(items, Coin("ondo", "ONDO", "Ondo Finance", 1, 1, 1), 24, now)
    assert len(hit) == 1
    p = LLMJudge.parse('```json\n{"verdict":"go","confidence":80,"note":"جيدة"}\n```')
    assert p["verdict"] == "go" and LLMJudge.parse("garbage") is None and LLMJudge.parse('{"verdict":"x"}') is None


def _t_llm_in_pipeline(tmp):
    class J:
        def review(self, s):
            assert "LAG" in s
            return {"verdict": "go", "confidence": 60.0, "note": "ملاحظة اختبار"}

    eng, svc, state, _ = _st_engine(tmp, judge=J())
    eng.run()
    m = [x for x in svc.notifier.sent if "إشارة شراء" in x]
    assert m and "المراجعة الذكية" in m[0] and "ملاحظة اختبار" in m[0]

    class Caution:
        def review(self, s):
            return {"verdict": "caution", "confidence": 60.0, "note": "ضعيف"}

    import tempfile as _tf
    engc, svcc, _, _ = _st_engine(_tf.mkdtemp(), judge=Caution())
    engc.run()  # 55 - 8 < 50 => يُرفض بعد المراجعة
    assert not [x for x in svcc.notifier.sent if "إشارة شراء" in x]

    class Skip:
        def review(self, s):
            return {"verdict": "skip", "confidence": 90.0, "note": "x"}

    eng2, svc2, _, _ = _st_engine(_tf.mkdtemp(), judge=Skip())
    eng2.run()
    assert not [x for x in svc2.notifier.sent if "إشارة شراء" in x]


def _t_discovery():
    class E:
        def block_by_time(self, cid, ts):
            return 100

        def token_transfers(self, cid, address=None, contract=None, offset=100, startblock=None, endblock=None, sort="desc"):
            amt = str(int(100_000 * 1e18))
            return [{"timeStamp": "1", "from": "0xpair", "to": "0x" + "11" * 20, "value": amt, "tokenDecimal": "18"},
                    {"timeStamp": "2", "from": "0x" + "11" * 20, "to": "0x" + "22" * 20, "value": str(int(60_000 * 1e18)), "tokenDecimal": "18"}]

    cfg = _st_cfg()
    d = {}
    disc = Discovery(cfg, d, E())
    pos = {"ts": NOW0, "entry": 1.0, "symbol": "AAA", "contract": {"chain": "ethereum", "addr": "0xtok", "pair": "0xpair"}}
    assert disc.on_win(pos) >= 1 and not disc.wallets()
    disc.on_win({**pos, "symbol": "BBB"})
    w = disc.wallets()
    assert w and all(x["chain"] == "ethereum" and valid_wallet(x) for x in w)


def _t_backtest():
    cfg = _st_cfg(backtest={"candles": 600, "pages": 1, "top_per_group": 10, "min_trades": 1})
    cfg.sectors = {"s1": {"label": "S1", "category": "cat-aa"}, "s2": {"label": "S2", "category": "cat-bb"},
                   "s3": {"label": "S3", "category": "cat-cc"}}
    cfg.ecosystems = {"e1": {"label": "E1", "native": "nat-dd", "category": "cat-dd", "chain": "X"}}

    class CG:
        def markets(self, category=None, ids=None, per_page=60, sparkline=True):
            if ids:
                return [Coin(i, "DDN", "N", 10.0, 1e9, 1e8) for i in ids]
            p = category.split("-")[1].upper()[:2]
            return [Coin(f"{p}{i}", f"{p}{i}", f"{p}{i}", 10.0, 1e8, 1e7 + i) for i in range(10)]

    k = run_backtest(cfg, CG(), _FakeEx(), say=lambda *_: None)
    assert k["relations"] and k["sector_flow"] and "backtest" in k and k["backtest"]["n_events"] >= 0
    rel = next(iter(k["relations"].values()))["sectors"]
    assert all(set(v) >= {"corr", "beta", "lag_h"} for v in rel.values())
    json.dumps(k)
    K = Knowledge(k)
    assert K.ready and K.mfe() is None or K.mfe()["p75"] > 0
    assert Knowledge({}).sector_rel("X", "y") is None and not Knowledge({}).ready


def _t_state(tmp):
    p = Path(tmp) / "bad.json"
    p.write_text("{not json", encoding="utf-8")
    s = State(p)
    assert s.data["meta"]["runs"] == 0
    s.save()
    assert json.loads(p.read_text(encoding="utf-8"))["version"] == 1


def _t_messages(tmp):
    coin = Coin("a", "A<B>", "Evil & Co", 0.000123, 1e7, 1e6, 1.0, -2.0, 3.0)
    cand = Candidate(coin=coin, kinds={"sector", "whale"}, sectors=["RWA"], reasons=[(3, "سبب <b>")], meta={"url": "https://x.io/?a=1&b=2"},
                     features={"whale": 0.9, "dex": 0.8, "vol": 0.7})
    plan = {"targets": [{"k": 1, "price": 0.00014, "pct": 14.0, "basis": "مقاومة"}, {"k": 2, "price": 0.0002, "pct": 62.0, "basis": "تدفق"}],
            "stop": 0.00011, "stop_pct": 10.6, "stop_basis": "دعم", "rr": [1.3, 5.8], "walls_up": [{"price": 0.00016, "usd": 90000, "dist_pct": 30.0}],
            "walls_dn": [], "flow_usd": 500000, "has_book": True}
    txt = format_signal(cand, 77.0, plan, "Europe/Istanbul", {"history": ["معلومة"], "llm": "ok"})
    assert "&lt;B&gt;" in txt and "Evil &amp; Co" in txt and "0.000123" in txt and "77/100" in txt and "▰▰▰▰▰▰▰▰▱▱" in txt
    assert len(txt) < 4000 and "الثقة: <b>عالية</b>" in txt
    assert "تحذير" in format_warning("A", "dump", ["x"], False, "UTC") and format_close({"symbol": "A", "y": 1, "entry": 1.0, "hit": 2}, 5.0, "trail", 3.0)


def _t_stablecoin():
    assert is_stable(Coin("usd-coin", "USDC", "USDC", 1.0, 3e10, 5e9, 0.0, 0.01, 0.0))
    assert is_stable(Coin("x", "XYZ", "Xyz", 1.001, 5e8, 5e7, 0.0, 0.1, 0.2))
    assert not is_stable(Coin("y", "REAL", "Real", 1.0, 5e8, 5e7, 3.0, 12.0, 30.0))


def _t_secrets(tmp):
    os.environ["TELEGRAM_BOT_TOKEN"], os.environ["TELEGRAM_CHAT_ID"] = " 123:abc \n", "   "
    try:
        cfg = Config({"sectors": {}, "ecosystems": {}, "whales": {}})
        assert cfg.env["TELEGRAM_BOT_TOKEN"] == "123:abc" and cfg.env["TELEGRAM_CHAT_ID"] is None
    finally:
        del os.environ["TELEGRAM_BOT_TOKEN"], os.environ["TELEGRAM_CHAT_ID"]


def _t_resilience(tmp):
    """مزوّد يرمي استثناءات في كل مكان: الرادار يكمل ويسجل الأخطاء بدل الانهيار."""
    class Boom:
        def __getattr__(self, name):
            def f(*a, **k):
                raise RuntimeError("boom")
            return f

    svc = Services(cg=Boom(), llama=Boom(), dex=Boom(), ex=Boom(), notifier=_FakeNotifier())
    eng = Engine(_st_cfg(), State(Path(tmp) / "r.json"), svc, now_fn=lambda: NOW0)
    s = eng.run()
    assert s["errors"] and s["signals"] == []


# ---------------------------------------------------------------------- اختبارات الوضع المجاني والتوقع
class _FakePaprika:
    bulk = True

    def __init__(self, rows, tag_ids):
        self.rows, self.tag_ids, self.calls = rows, tag_ids, 0

    def snapshot(self):
        self.calls += 1
        return [c for c in (Coin.from_api(r) for r in self.rows) if c]

    def tags(self):
        return [{"id": "real-world-assets", "name": "Real World Assets (RWA)", "coins": list(self.tag_ids)},
                {"id": "unrelated", "name": "Something else", "coins": ["x1"]}]

    def tag_coins(self, tag_id):
        return list(self.tag_ids)

    def prices(self, ids):
        return {}

    def trending(self):
        return set()

    def category_ids(self):
        return []


class _BulkEx(_FakeEx):
    def __init__(self, tickers, book, rows):
        super().__init__(tickers, book)
        self.by_sym = {r["symbol"].upper(): r["sparkline_in_7d"]["price"] for r in rows}

    def klines(self, base, limit=500, pages=1):
        sp = self.by_sym.get(base)
        if not sp:
            return []
        return [[1_700_000_000_000 + i * 3600_000, p, p * 1.003, p * 0.997, p, 5e5] for i, p in enumerate(sp)]


def _t_bulk_pipeline(tmp):
    rows = _st_hot(1)
    lag = Coin.from_api(rows[-1]).price
    cg = _FakePaprika(rows, [r["id"] for r in rows])
    ex = _BulkEx(_st_tickers(rows), _st_book(lag), rows)
    cfg = _st_cfg()
    svc = Services(cg=cg, llama=_FakeLlama(), dex=_FakeDex(lag), ex=ex, notifier=_FakeNotifier())
    eng = Engine(cfg, State(Path(tmp) / "s.json"), svc, now_fn=lambda: NOW0)
    s = eng.run()
    assert not s["errors"], s["errors"]
    assert s["sectors"]["rwa"]["hot"], list(s["sectors"])
    assert eng.state.data["kl"], "لم تُبنَ الشموع"
    assert [m for m in svc.notifier.sent if "LAG" in m and "إشارة شراء" in m], s["near_miss"]
    assert eng.budget.monthly == float(cfg.get("paprika.monthly_budget")) and cg.calls == 1
    eng2 = Engine(cfg, eng.state, svc, now_fn=lambda: NOW0 + 600)  # تشغيلة ثانية: عضوية القطاعات من الكاش
    eng2.run()
    assert cg.calls == 2


def _t_membership_tags():
    t = {"id": "real-world-assets", "name": "Real World Assets (RWA)"}
    assert tag_matches(["rwa"], t) and tag_matches(["real world"], t) and not tag_matches(["meme"], t)
    assert tag_matches(["zero knowledge", "zk"], {"id": "zk-rollups", "name": "ZK Rollups"})
    assert not tag_matches(["ai"], {"id": "chain", "name": "Main chain"})


def _t_rotation():
    cfg = _st_cfg()
    now = NOW0
    coins = []
    for i, ch in enumerate([8, 7, 6, 3, 2.5, 2, 1, 0.5, 0.2]):  # كبار يتحركون والصغار ما زالوا
        coins.append(Coin(f"c{i}", f"C{i}", f"C{i}", 1.0, 1e9 / (i + 1), 1e7, 0.2, ch, 1.0))
    tstat = tercile_stats(coins)
    assert tstat["large24"] > tstat["small24"] + 3
    st = {"heat": 6.0, "breadth": 0.8, **tstat}
    assert wave_stage(st, []) in ("leaders", "broadening")
    assert wave_stage({"heat": 6.0, "breadth": 0.7, "large24": 6.0, "mid24": 5.0, "small24": 4.5, "large1": -0.5}, []) == "late"
    assert wave_stage({"heat": 1.5, "breadth": 0.4, "large24": 0.0, "mid24": 0.0, "small24": 0.0}, [[0, 9.0, 0.8]]) == "cooling"
    stats = {"a": {"label": "A", "heat": 8.0, "breadth": 0.8, "stage": "broadening", "hot_since_h": 3.0},
             "b": {"label": "B", "heat": 0.5, "breadth": 0.5, "stage": "quiet"},
             "c": {"label": "C", "heat": 9.0, "breadth": 0.8, "stage": "running"}}
    know = Knowledge({"sector_flow": {"a": [{"to": "b", "lag_h": 6, "corr": 0.3}, {"to": "c", "lag_h": 4, "corr": 0.4}]}})
    fc = rotation_forecast(stats, know, cfg, now)
    assert [f["to"] for f in fc] == ["b"] and fc[0]["src"] == "history" and fc[0]["conf"] >= 0.25  # c ساخن أصلاً فلا يُتوقّع
    cfg2 = _st_cfg()
    cfg2.settings["rotation"]["prior_pairs"] = [["a", "b"]]
    stats["a"]["hot_since_h"] = 8.0  # داخل النافذة المعتادة (12س × [0.5 ، 2])
    fp = rotation_forecast(stats, Knowledge({}), cfg2, now)
    assert fp and fp[0]["src"] == "prior" and fp[0]["conf"] < fc[0]["conf"]
    msg = format_rotation(fc[0], "A", "B", [(coins[8], 1.8)], "UTC")
    assert "توقّع انتقال السيولة" in msg and "بعد ~3" in msg and len(msg) < 4000


def _t_rotation_pipeline(tmp):
    eng, svc, state, _ = _st_engine(tmp)
    eng.K = Knowledge({"sector_flow": {"rwa": [{"to": "zk", "lag_h": 6, "corr": 0.3}]}})
    s = eng.run()
    assert not s["errors"], s["errors"]
    assert [m for m in svc.notifier.sent if "توقّع انتقال السيولة" in m], (s.get("rotation"), {k: v.get("stage") for k, v in s["sectors"].items()})
    eng2 = Engine(eng.cfg, state, svc, now_fn=lambda: NOW0 + 600)
    eng2.K = eng.K
    eng2.run()
    assert sum("توقّع انتقال السيولة" in m for m in svc.notifier.sent) == 1, "تكرار التنبيه رغم فترة الانتظار"


def _t_hardening():
    assert redact("/bot123:ABC/sendMessage") == "/bot***/sendMessage"
    assert safe_url("https://x.io/a") and not safe_url("javascript:alert(1)") and not safe_url("http://x.io")
    lines = [f"<b>{i}</b> " + "ب" * 60 for i in range(100)]
    out = safe_join(lines, 3900)
    assert len(out) <= 3900 and out.count("<b>") == out.count("</b>")
    bomb = '<?xml version="1.0"?><!DOCTYPE x [<!ENTITY a "aaaa">]><rss><channel><item><title>&a;</title></item></channel></rss>'

    class H:
        def get_text(self, url, retries=2):
            return bomb

    assert News(H(), ["https://f.io/x"]).fetch() == []
    st = default_state()
    st["kl"] = {f"S{i}": {"ts": 0, "c": [1.0] * 168} for i in range(10)}
    assert "kl" in st


def _t_backtest_keyless(tmp):
    rows = _st_hot(1)
    cfg = _st_cfg(backtest={"candles": 170, "pages": 1, "top_per_group": 12, "min_trades": 1})
    cfg.sectors = {"rwa": cfg.sectors["rwa"]}
    cfg.ecosystems = {}
    svc = Services(cg=_FakePaprika(rows, [r["id"] for r in rows]), llama=_FakeLlama(), dex=_FakeDex(1.0),
                   ex=_BulkEx(_st_tickers(rows), None, rows), notifier=_FakeNotifier())
    eng, snap, mem = _bulk_context(cfg, svc)
    assert snap and len(mem["sectors"]["rwa"]) >= 6, mem["tags"]
    ad = _BulkAdapter(cfg, eng, snap, mem)
    got = ad.markets(category=cfg.sectors["rwa"]["category"])
    assert len(got) >= 6 and all(c.mcap >= 1e7 for c in got)


def _t_global_liquidity():
    now = NOW0
    hist = [{"ts": now - 7 * 86400, "mcap": 2.0e12, "dom": 56.0, "oi": 2.0e10}]
    inp = {"stable": {"now": 2.0e11 * 1.01, "d1": 2.0e11 * 1.004, "d7": 2.0e11}, "glob": {"mcap": 2.3e12, "btc_dom": 54.0, "mcap_ch24": 2.5},
           "dex": {"c7": 30.0}, "derivs": {"BTC": {"funding": 10.0, "oi_usd": 2.6e10}, "ETH": {"funding": 8.0, "oi_usd": 1.0e10}}}
    up = global_liquidity(inp, hist, now)
    assert up["state"] == "ENTERING" and up["score"] > 62 and len(up["notes"]) >= 5, up
    inp2 = {"stable": {"now": 2.0e11 * 0.99, "d1": 2.0e11 * 0.996, "d7": 2.0e11}, "glob": {"mcap": 1.8e12, "btc_dom": 58.0, "mcap_ch24": -4.0},
            "dex": {"c7": -30.0}, "derivs": {"BTC": {"funding": 90.0, "oi_usd": 4e10}}}
    dn = global_liquidity(inp2, hist, now)
    assert dn["state"] == "EXITING" and dn["score"] < up["score"], dn
    assert global_liquidity({}, [], now)["score"] is None


def _t_chain_engines():
    strong = chain_flow_score({"stable": {"d7_pct": 3.5, "d1_pct": 0.7}, "tvl_d7": 18.0, "dex_c7": 40.0, "fees_c7": 40.0,
                               "rev_c7": 35.0, "dev_growth": 0.4, "bridge": 0.8})
    weak = chain_flow_score({"stable": {"d7_pct": -1.0, "d1_pct": -0.2}, "tvl_d7": -6.0, "dex_c7": -25.0, "fees_c7": -20.0,
                             "rev_c7": -15.0, "dev_growth": -0.3, "bridge": 0.05})
    assert strong["score"] > 80 > 30 > weak["score"] and chain_flow_score({})["score"] is None
    dep = stable_deployment({"Solana": {"d1_usd": 6e8}, "Base": {"d1_usd": 3e8}, "Tron": {"d1_usd": -1e8}}, 1.2e9)
    assert [r["chain"] for r in dep] == ["Solana", "Base"] and abs(dep[0]["share"] - 2 / 3) < 1e-9 and abs(dep[0]["of_global"] - 0.5) < 1e-9
    rows = [{"sym": "AAA", "cat": "Lending", "chains": ["Solana"], "tvl": 5e7, "d1": 1.0, "d7": 30.0},
            {"sym": "BBB", "cat": "Lending", "chains": ["Solana"], "tvl": 4e7, "d1": 1.0, "d7": 24.0},
            {"sym": "CCC", "cat": "Dexs", "chains": ["Solana"], "tvl": 9e7, "d1": 0.0, "d7": -3.0},
            {"sym": "DDD", "cat": "Dexs", "chains": ["Solana"], "tvl": 6e7, "d1": 0.0, "d7": -1.0},
            {"sym": "EEE", "cat": "Dexs", "chains": ["Solana", "Base"], "tvl": 9e8, "d1": 0.0, "d7": 90.0}]
    m = chain_sector_matrix(rows, {"solana": {"prots": [{"cat": "Lending", "t24": 1e6, "c7": 50.0}]}})
    assert m[0]["cat"] == "Lending" and m[0]["score"] > 90 and m[-1]["score"] < 40, m
    assert absorption_score(2.5, 0.2, 0.5) > 0.8 > absorption_score(2.5, 3.0, 9.0) and absorption_score(None, 0, 0) == 0.0


def _t_state_machine():
    dx_sell = {"buys_h1": 20, "sells_h1": 60}
    assert classify_state(0.4, 0.1, 1.0, 0.0, None, None) == "DORMANT"
    assert classify_state(0.8, 0.2, 1.8, 0.0, None, None) == "SEEDING"
    assert classify_state(0.5, 0.0, 1.0, 200000.0, None, None) == "SEEDING"
    assert classify_state(3.0, 1.2, 2.0, 0.0, None, None) == "IGNITION"
    assert classify_state(12.0, 0.5, 1.2, 0.0, None, None) == "MARKUP"
    assert classify_state(9.0, 0.2, 1.2, 0.0, None, dx_sell) == "DISTRIBUTION"
    assert classify_state(8.0, 0.2, 1.2, 0.0, None, None, whale_inflow=True) == "DISTRIBUTION"
    assert relative_strength(5.0, 20.0, -2.0, 0.0, 1.0) > 0.7 > 0.3 > relative_strength(-6.0, -20.0, 2.0, 3.0, 2.0)


def _t_risk_engines():
    coin = Coin("x", "XXX", "Xxx", 1.0, 5e6, 2e7, 0.5, 14.0, 5.0, xvol=2e7)
    dex = {"liq": 80000.0, "vol_h24": 4e6, "created": (NOW0 - 3600) * 1000.0, "mcap": 5e6, "fdv": 4e7, "buys_h1": 98, "sells_h1": 2}
    mr = manipulation_risk(coin, dex, NOW0)
    assert mr["risk"] >= 65 and len(mr["notes"]) >= 4, mr
    healthy = Coin("y", "YYY", "Yyy", 1.0, 2e8, 1e7, 0.2, 1.0, 2.0)
    assert manipulation_risk(healthy, {"liq": 2e6, "vol_h24": 3e6, "created": None, "mcap": 2e8, "fdv": 2.5e8, "buys_h1": 60, "sells_h1": 55}, NOW0)["risk"] < 20
    book = {"asks": [(1.001 + i * 0.001, 50000.0) for i in range(30)], "bids": [(0.999 - i * 0.001, 50000.0) for i in range(30)]}
    q = liquidity_quality(book, {"liq": 1.2e6}, 4, 1e8)
    thin = liquidity_quality({"asks": [(1.05, 10.0)], "bids": [(0.9, 10.0)]}, {"liq": 5000.0}, 1, 1e8)
    assert q["score"] > 70 > 30 > thin["score"]
    ev = [{"kind": "accumulation", "wallet": "A", "usd": 300000.0, "weight": 1.0}, {"kind": "exchange_outflow", "wallet": "B", "usd": 250000.0, "weight": 0.7}]
    ws = whale_score(ev, 0.0, 100000.0)
    assert ws["score"] > 70 and ws["wallets"] == 2 and not ws["inflow"]
    assert whale_score(ev + [{"kind": "exchange_inflow", "wallet": "C", "usd": 400000.0, "weight": 1.0}], 0.0, 100000.0)["score"] < ws["score"]
    cl = [{"score": 60 + (i % 10), "y": 1 if i % 4 else 0} for i in range(30)]
    cp = calibrated_probability(cl, 63)
    assert cp and 0.5 < cp["p"] < 0.9 and calibrated_probability(cl[:10], 63) is None
    c = contributions(PRIOR, {"sector": 1.0, "whale": 0.5, "vol": None})
    assert c[0][0] == "sector" and c[0][1] > c[1][1] > 0


def _t_macro_pipeline(tmp):
    proto = {"map": {}, "rows": [{"sym": "LAG", "cat": "Lending", "chains": ["Solana"], "tvl": 5e7, "d1": 1.0, "d7": 30.0},
                                 {"sym": "R3", "cat": "Lending", "chains": ["Solana"], "tvl": 4e7, "d1": 1.0, "d7": 24.0}]}
    eng, svc, state, _ = _st_engine(tmp, macro=_FakeMacro(True), proto=proto)
    s = eng.run()
    assert not s["errors"], s["errors"]
    assert eng.glob["state"] == "ENTERING" and eng.glob["score"] > 62, eng.glob
    assert eng.chainflow and max(v["score"] for v in eng.chainflow.values()) > 70
    assert eng.deploy and eng.chsec, (eng.deploy, eng.chsec)
    assert [m for m in svc.notifier.sent if "ضخ سيولة دولارية" in m], "تنبيه الضخ لم يُرسل"
    sig = [m for m in svc.notifier.sent if "إشارة شراء" in m and "LAG" in m]
    assert sig, s["near_miss"]
    for part in ("السيولة العالمية", "تفسير الدرجة", "🧬", "المسار"):
        assert part in sig[0], part
    assert len(sig[0]) <= 4000 and "تحذير" not in sig[0].split("📐")[0]
    assert state.data["macro"]["hist"] and state.data["macro"]["chains"]
    eng2, svc2, _, _ = _st_engine(tmp + "_w", macro=_FakeMacro(False))
    eng2.run()
    assert eng2.glob["state"] == "EXITING" and eng2.glob["score"] < eng.glob["score"]


def _t_leadlag_backtest():
    rng = np.random.default_rng(7)
    T = 520
    fa = rng.normal(0, 0.004, T)
    for k in range(40, T - 90, 62):  # قفزات قطاع A: +2%/ساعة لـ 3 ساعات
        fa[k:k + 3] += 0.02
    fb = rng.normal(0, 0.004, T) + 0.9 * np.roll(fa, 5)  # القطاع B يتبع A بعد 5 ساعات
    fb[:5] = 0.0
    fbtc = rng.normal(0, 0.004, T)
    series = {}
    for grp, f in (("A", fa), ("B", fb)):
        for i in range(12):
            r = f + rng.normal(0, 0.003, T)
            series[f"{grp}{i}"] = 10 * np.exp(np.cumsum(r))
    series["BTC"] = 100 * np.exp(np.cumsum(fbtc))
    coins = {"cat-a": [Coin(f"a{i}", f"A{i}", f"A{i}", 2.5, 5e7, 1e7 + i, 0.5, 3.0, 5.0) for i in range(12)],
             "cat-b": [Coin(f"b{i}", f"B{i}", f"B{i}", 2.5, 5e7, 1e7 + i, 0.5, 3.0, 5.0) for i in range(12)]}

    class CG:
        def markets(self, category=None, ids=None, per_page=60, sparkline=False):
            return list(coins.get(category, []))

    class EX:
        def klines(self, base, limit=500, pages=1):
            c = series.get(base)
            if c is None:
                return []
            return [[1_700_000_000_000 + i * 3600_000, c[i], c[i] * 1.003, c[i] * 0.997, c[i], 5e5] for i in range(len(c))][-limit:]

    cfg = _st_cfg(backtest={"candles": 520, "pages": 1, "top_per_group": 12, "min_trades": 1})
    cfg.sectors = {"a": {"label": "A", "category": "cat-a"}, "b": {"label": "B", "category": "cat-b"}}
    cfg.ecosystems = {}
    know = run_backtest(cfg, CG(), EX(), say=lambda *a, **k: None)
    edges = know["lead_lag"].get("sector:a") or []
    top = [e for e in edges if e["to"] == "sector:b"]
    assert top and 2 <= top[0]["lag_h"] <= 9 and top[0]["hit"] >= 0.6 and top[0]["n"] >= 4, know["lead_lag"]
    kn = Knowledge(know)
    assert kn.links("a")[0]["to"] == "b" and kn.links("a")[0]["strength"] > 0
    stats = {"a": {"label": "A", "heat": 8.0, "breadth": 0.8, "stage": "broadening", "hot_since_h": 4.0},
             "b": {"label": "B", "heat": 0.5, "breadth": 0.5, "stage": "quiet"}}
    fc = rotation_forecast(stats, kn, _st_cfg(), NOW0)
    assert fc and fc[0]["to"] == "b" and fc[0]["hit"] >= 0.6 and fc[0]["n"] >= 4
    nat = Knowledge({"lead_lag": {"native:ETH": [{"to": "sector:b", "lag_h": 8, "hit": 0.7, "excess_pct": 2.0, "n": 9, "conf": 0.6}]}})
    fn = rotation_forecast({"b": stats["b"]}, nat, _st_cfg(), NOW0, native_hot=[{"sym": "ETH", "ch24": 6.0}])
    assert fn and fn[0]["from"] == "native:ETH" and "إصابة" in format_rotation(fn[0], "ETH", "B", [], "UTC")


def _t_compact_message(tmp):
    proto = {"map": {}, "rows": [{"sym": "LAG", "cat": "Lending", "chains": ["Solana"], "tvl": 5e7, "d1": 1.0, "d7": 30.0},
                                 {"sym": "R3", "cat": "Lending", "chains": ["Solana"], "tvl": 4e7, "d1": 1.0, "d7": 24.0}]}
    eng, svc, state, _ = _st_engine(tmp, macro=_FakeMacro(True), proto=proto)
    eng.cfg.settings["run"]["message_style"] = "compact"
    eng.cfg.settings["run"]["heartbeat_hours"] = 0
    s = eng.run()
    msgs = [m for m in svc.notifier.sent if "#LAG" in m and "ENTRY" in m]
    assert msgs, s["near_miss"]
    m = msgs[0]
    assert len(m) < 1500 and m.count("\n") <= 28, (len(m), m.count("\n"))
    for part in ("STRONG", "ENTRY · الدخول", "TARGETS · الأهداف", "STOP · الوقف", "WHY · السبب", "⚖️", "📊", "📐", "🌍", "ليست نصيحة مالية"):
        assert part in m, part
    assert m.count("<b>") == m.count("</b>") and m.count("<code>") == m.count("</code>") and "ضخ سيولة" not in m
    assert state.data["open"][0]["tier"] == "A" and state.data["open"][0]["size"] == 1.0


def _t_tiers_and_report(tmp):
    """الرادار المرن: ما لا يبلغ الحد الصارم لكن عنده أدلة سيولة يُفتح كفئة B بنصف حجم، والتقرير يحوي القطاعات والرأي والصفقات."""
    proto = {"map": {}, "rows": [{"sym": "LAG", "cat": "Lending", "chains": ["Solana"], "tvl": 5e7, "d1": 1.0, "d7": 30.0},
                                 {"sym": "R3", "cat": "Lending", "chains": ["Solana"], "tvl": 4e7, "d1": 1.0, "d7": 24.0}]}
    eng, svc, state, _ = _st_engine(tmp, macro=_FakeMacro(True), proto=proto)
    eng.cfg.settings["run"].update(message_style="compact", min_score=90, heartbeat_hours=3, flex_score=30, flex_evidence=2)
    s = eng.run()
    assert state.data["open"], s["near_miss"]
    pos = state.data["open"][0]
    assert pos["tier"] == "B" and pos["size"] == 0.5 and len(pos["evidence"]) >= 2, pos
    alert = [m for m in svc.notifier.sent if "EARLY" in m and "الدخول" in m]
    assert alert and "نصف حجم" in alert[0] and "الأهداف" in alert[0] and "الوقف" in alert[0]
    rep = [m for m in svc.notifier.sent if "تقرير الرادار" in m]
    assert rep, "التقرير لم يُرسل"
    r = rep[0]
    for part in ("تقرير الرادار", "القطاعات", "رأيي", "🧠", "💧"):
        assert part in r, part
    assert r.index("القطاعات") < r.index("رأيي") and len(r) < 2600, len(r)
    sent = svc.notifier.sent
    assert sent.index(r) < sent.index(alert[0]), "التقرير يجب أن يسبق رسائل الصفقات"
    eng.cfg.settings["run"].update(min_score=99, flex_score=95)  # لا أدلة كافية ولا درجة: لا فتح
    eng2, svc2, st2, _ = _st_engine(tmp + "_n", macro=_FakeMacro(True), proto=proto)
    eng2.cfg.settings["run"].update(min_score=99, flex_score=95, heartbeat_hours=3)
    eng2.run()
    assert not st2.data["open"]
    assert [m for m in svc2.notifier.sent if "تقرير الرادار" in m]


def _t_dry_run_isolated(tmp):
    eng, svc, state, _ = _st_engine(tmp)
    eng.dry_run = True
    state.save = lambda: None
    eng.run()
    assert not (Path(tmp) / "state.json").exists(), "الوضع التجريبي كتب الحالة"


def _t_secrets_and_doctor():
    rows = secret_rows({"TELEGRAM_BOT_TOKEN": "123456789:" + "A" * 35, "TELEGRAM_CHAT_ID": "-1001234567890",
                        "ETHERSCAN_API_KEY": "ABCDEFGHIJKLMNOPQRSTUVWXYZ012345", "SOLANA_RPC_URL": "https://mainnet.helius-rpc.com/?api-key=xyz"})
    st = {r[1]: r[0] for r in rows}
    assert st["سر TELEGRAM_BOT_TOKEN"] == st["سر TELEGRAM_CHAT_ID"] == st["سر ETHERSCAN_API_KEY"] == st["سر SOLANA_RPC_URL"] == "ok"
    assert st["سر COINGECKO_API_KEY"] == "info"
    assert "xyz" not in " ".join(r[2] for r in rows), "تسرّب سر في التقرير"
    bad = {r[1]: r for r in secret_rows({"TELEGRAM_BOT_TOKEN": "notatoken", "TELEGRAM_CHAT_ID": ""})}
    assert bad["سر TELEGRAM_BOT_TOKEN"][0] == "fail" and bad["سر TELEGRAM_CHAT_ID"][0] == "fail"
    assert "New repository secret" in bad["سر TELEGRAM_CHAT_ID"][2]
    # تنظيف: علامات اقتباس ومسافات، ومفتاح Helius وحده
    import os as _os
    old = {k: _os.environ.get(k) for k in ("SOLANA_RPC_URL", "HELIUS_API_KEY", "TELEGRAM_BOT_TOKEN")}
    try:
        _os.environ["SOLANA_RPC_URL"] = '  "abc123def"  '
        _os.environ["TELEGRAM_BOT_TOKEN"] = "'1:x'\n"
        _os.environ.pop("HELIUS_API_KEY", None)
        cc = Config({"sectors": {}, "ecosystems": {}, "whales": {}})
        assert cc.env["SOLANA_RPC_URL"] == "https://mainnet.helius-rpc.com/?api-key=abc123def" and cc.env["TELEGRAM_BOT_TOKEN"] == "1:x"
        _os.environ["SOLANA_RPC_URL"] = ""
        _os.environ["HELIUS_API_KEY"] = "kkk"
        assert Config({"sectors": {}, "ecosystems": {}, "whales": {}}).env["SOLANA_RPC_URL"].endswith("api-key=kkk")
    finally:
        for k, v in old.items():
            if v is None:
                _os.environ.pop(k, None)
            else:
                _os.environ[k] = v


def _t_rpc_transfers():
    addr = "0x" + "ab" * 20
    pad = "0x" + "0" * 24 + "ab" * 20
    other = "0x" + "0" * 24 + "cd" * 20
    tok = "0x" + "11" * 20
    calls = []

    class H:
        def post_json(self, url, payload, headers=None, retries=1, quiet=False):
            m, p = payload["method"], payload["params"]
            calls.append(m)
            if m == "eth_blockNumber":
                return {"result": hex(1_000_000)}
            if m == "eth_call":
                return {"result": hex(6)}
            if m == "eth_getLogs":
                t = p[0]["topics"]
                data = hex(2_500_000_000)  # 2500 وحدة بـ 6 خانات عشرية
                if len(t) == 3 and t[1] is None:   # دخول إلى المحفظة
                    return {"result": [{"address": tok, "topics": [TRANSFER_TOPIC, other, pad], "data": data,
                                         "blockNumber": hex(999_990)}, {"address": tok, "topics": [TRANSFER_TOPIC, other, pad, "0x1"], "data": "0x1",
                                                                       "blockNumber": hex(999_990)}]}
                return {"result": []}
            return {}

    rpc = RpcTransfers(H())
    out = rpc.wallet("base", addr, 1_000_000.0 - 600, 1_000_000.0)
    assert len(out) == 1 and out[0]["to"] == addr and out[0]["from"] == "0x" + "cd" * 20, out
    assert int(out[0]["value"]) / 10 ** int(out[0]["tokenDecimal"]) == 2500.0 and out[0]["contractAddress"] == tok
    assert abs(int(out[0]["timeStamp"]) - (1_000_000 - 10 * 2.0)) < 2  # الكتلة قبل 10 كتل × ثانيتان
    assert rpc.wallet("nochain", addr, 0.0, 1.0) is None
    tr = Transfers(None, None, rpc)
    assert tr.supports("base") and tr.wallet("base", addr, 999_000.0, 1_000_000.0)

    class Bad:
        def post_json(self, *a, **k):
            return None

    assert RpcTransfers(Bad()).wallet("base", addr, 0.0, 100.0) is None  # الفشل = None لا استثناء


def _t_mint_and_digest(tmp):
    msg = format_mint(1.14e9, [{"chain": "Ethereum", "usd": 3.6e8, "share": 0.99, "of_global": 0.32},
                               {"chain": "Base", "usd": 1.8e6, "share": 0.005, "of_global": 0.0016}], {"score": 36.0}, "UTC")
    assert "32% من الزيادة" in msg and "99%" not in msg and "شبكات أخرى" in msg and len(msg) < 1500
    eng, svc, state, _ = _st_engine(tmp, macro=_FakeMacro(True))
    eng.cfg.settings["run"]["heartbeat_hours"] = 6
    eng.run()
    d = [m for m in svc.notifier.sent if "تقرير الرادار" in m]
    assert d and "رأيي" in d[0] and len(d[0]) < 2600, svc.notifier.sent[:2]
    eng2 = Engine(eng.cfg, state, svc, now_fn=lambda: NOW0 + 600)
    eng2.run()
    assert sum("تقرير الرادار" in m for m in svc.notifier.sent) == 1, "التقرير تكرر قبل 6 ساعات"


def _t_telegram_fallback():
    sent = []

    class H:
        def post_json(self, url, payload, headers=None, retries=3, quiet=False):
            sent.append(payload)
            return {"ok": False} if payload.get("parse_mode") == "HTML" else {"ok": True}

    ok = Telegram(H(), "1:x", "5").send("<b>مرحبا</b> &amp; <i>اختبار</i>")
    assert ok and len(sent) == 2 and "parse_mode" not in sent[1] and sent[1]["text"] == "مرحبا & اختبار"


def _t_db_store(tmp):
    eng, svc, state, holder = _st_engine(tmp)
    eng.run()
    db = svc.db
    c = db.counts()
    assert c["runs"] == 1 and c["sector_scans"] >= 5 and c["observations"] >= 1 and c["trades"] == 1, c
    t = db.q("SELECT * FROM trades")[0]
    assert t["symbol"] == "LAG" and t["tier"] == "A" and t["ts_close"] is None and t["entry"] > 0 and json.loads(t["targets"])
    svc.ex._t["LAG"]["price"] *= 1.5  # الصعود يحقق كل الأهداف
    holder["t"] += 3600
    Engine(eng.cfg, state, svc, now_fn=lambda: holder["t"]).run()
    t = db.q("SELECT * FROM trades")[0]
    assert t["y"] == 1 and t["hit"] >= 1 and t["ret"] > 5 and "نجاح" in t["postmortem"] and t["ts_close"], t
    ob = db.q("SELECT * FROM observations WHERE symbol = 'LAG' ORDER BY id")[0]
    assert ob["status"] == "win" and ob["y"] == 1 and ob["opened"] == 1 and ob["r"] > 0, ob
    assert db.counts()["runs"] == 2 and state.data["closed"][0]["pm"]
    db.prune(holder["t"] + 200 * 86400)
    assert db.counts()["sector_scans"] == 0 and db.counts()["trades"] == 1  # الصفقات تبقى دائماً


def _t_shadow_learning(tmp):
    lab = barrier_label(100.0, 108.0, 108.0, 99.0, 5.0, 8.0, 3.0, 36.0, 1.8)
    assert lab["status"] == "win" and lab["y"] == 1 and lab["r"] == 1.8
    assert barrier_label(100.0, 94.0, 101.0, 94.0, 5.0, 8.0, 3.0, 36.0, 1.8)["status"] == "loss"
    assert barrier_label(100.0, 102.0, 103.0, 99.0, 5.0, 8.0, 40.0, 36.0, 1.8)["status"] == "expired"
    assert barrier_label(100.0, 101.0, 103.0, 99.0, 5.0, 8.0, 5.0, 36.0, 1.8) is None
    eng, svc, state, holder = _st_engine(tmp)
    eng.cfg.settings["run"].update(min_score=95, flex_score=94, watch_floor=99)  # لا فتح: الملاحظة «ظل» فقط
    eng.run()
    ob = svc.db.q("SELECT * FROM observations WHERE symbol = 'LAG'")
    assert ob and ob[0]["opened"] == 0 and not state.data["open"], ob
    n0 = state.data["model"]["n"]
    svc.ex._t["LAG"]["price"] *= 1.25
    holder["t"] += 1800
    Engine(eng.cfg, state, svc, now_fn=lambda: holder["t"]).run()
    ob = svc.db.q("SELECT * FROM observations WHERE symbol = 'LAG' ORDER BY id")[0]
    assert ob["status"] == "win" and ob["y"] == 1, ob
    assert abs(state.data["model"]["n"] - n0 - 0.3) < 1e-6, (n0, state.data["model"]["n"])  # تعلّم بوزن الظل 0.3


def _mk_obs(db, n, sector, y, score, state_="SEEDING", regime="NEUTRAL", ev=("حجم مرتفع",), ts=1.0):
    for _ in range(n):
        db.x("INSERT INTO observations(ts, coin_id, symbol, sector, kind, state, regime, stage, score, price, stop_pct, tgt_pct,"
             " features, evidence, opened, status, r, y, ret) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
             (ts, "c", "C", sector, "sector", state_, regime, "running", score, 1.0, 5.0, 9.0, "{}", json.dumps(list(ev), ensure_ascii=False),
              0, "win" if y else "loss", 1.8 if y else -1.0, y, 9.0 if y else -5.0))
    db.commit()


def _t_quant_lessons():
    db = RadarDB(":memory:")
    cfg = _st_cfg()
    _mk_obs(db, 14, "meme", 0, 28)
    _mk_obs(db, 2, "meme", 1, 28)
    _mk_obs(db, 13, "depin", 1, 62, ev=("حيتان",))
    _mk_obs(db, 3, "depin", 0, 62, ev=("حيتان",))
    _mk_obs(db, 20, "defi", 1, 50)
    _mk_obs(db, 20, "defi", 0, 50)
    q = Quant(db, cfg)
    q.refresh(NOW0)
    assert q.n_labeled == 72 and q.adj[("sector", "meme")][0] < -2 and q.adj[("sector", "depin")][0] > 2 and abs(q.adj[("sector", "defi")][0]) < 1.5
    assert db.q("SELECT COUNT(*) c FROM lessons")[0]["c"] > 5

    class Cd:
        kinds = {"sector"}
        meta = {"sector_key": "meme", "state": "SEEDING", "chain": None, "evidence": ["حجم مرتفع"]}
    bad = q.adjust(Cd(), "NEUTRAL", "running")
    assert bad and bad[0][1] < 0 and abs(bad[0][1]) <= 8 and "meme" in bad[0][0]
    Cd.meta = {"sector_key": "depin", "state": "SEEDING", "chain": None, "evidence": ["حيتان"]}
    assert q.adjust(Cd(), "NEUTRAL", "running")[0][1] > 0
    small = Quant(RadarDB(":memory:"), cfg)
    small.refresh(NOW0)
    assert small.adjust(Cd(), None, None) == [] and small.calibrate() is None  # لا دروس قبل بيانات كافية
    # المعايرة: النجاح يبدأ فوق درجة ~45
    db2 = RadarDB(":memory:")
    for sc in range(15, 76, 3):
        _mk_obs(db2, 3, "x", 1 if sc >= 45 else 0, sc)
    cal = Quant(db2, cfg).calibrate()
    assert cal and cal["flex"] and 25 <= cal["flex"] <= 50 and cal["strict"] and cal["strict"] >= cal["flex"] + 8, cal
    # محافظ: ترتفع أوزان الناجحة وتنخفض الفاشلة
    for i in range(6):
        db.x("INSERT INTO wallet_events(ts, wallet, chain, addr, symbol, kind, usd, price, ret24, label) VALUES(1,'GoodW','ethereum','a','T','accumulation',1,1,5,1)")
        db.x("INSERT INTO wallet_events(ts, wallet, chain, addr, symbol, kind, usd, price, ret24, label) VALUES(1,'BadW','ethereum','a','T','accumulation',1,1,-5,0)")
    db.commit()
    wm = q.wallet_mults()
    assert wm["GoodW"] > 1.0 > wm["BadW"] >= 0.4, wm
    closed = [{"y": 1, "ret": 8.0}] * 14 + [{"y": 0, "ret": -5.0}] * 6
    assert q.risk_pct("A", closed[:5]) == 1.0 and q.risk_pct("B", closed[:5]) == 0.5
    ra, rb = q.risk_pct("A", closed), q.risk_pct("B", closed)
    assert 0.25 <= ra <= 1.5 and abs(rb - ra * 0.5) < 0.02
    rep = q.report()
    msg = format_quant_report(rep, "UTC")
    assert "QUANT REPORT" in msg and "🏆" in msg and "⚠️" in msg and "🎚" not in msg or "🎚" in msg
    assert len(msg) < 2500 and msg.count("<b>") == msg.count("</b>")


def _t_postmortem():
    pos = {"entry": 100.0, "hi": 103.0, "targets": [{"pct": 5.0}], "hit": 0, "glob0": 60.0, "state0": "IGNITION"}
    t = postmortem(pos, -5.0, "stop", 1.0, 45.0, True)
    for part in ("وقف سريع", "IGNITION", "تدهورت السيولة", "تحذير تصريف"):
        assert part in t, (part, t)
    won = postmortem({"entry": 100.0, "hi": 120.0, "targets": [{"pct": 5.0}], "hit": 3}, 19.0, "target", 24.0, None, False)
    assert "نجاح" in won and "كل الأهداف" in won
    assert "انتهت المهلة" in postmortem({"entry": 100.0, "hi": 101.0, "targets": [{"pct": 5.0}], "hit": 0}, 0.5, "expired", 40.0, None, False)


def _t_report_concise(tmp):
    eng, svc, state, holder = _st_engine(tmp, macro=_FakeMacro(False))
    eng.cfg.settings["run"].update(heartbeat_hours=0.1, message_style="simple", min_score=30)
    eng.run()
    r = [m for m in svc.notifier.sent if "تقرير الرادار" in m]
    assert r and len(r[0]) < 2600 and r[0].count("\n") <= 40, (len(r[0]) if r else None)
    t = r[0]
    for part in ("القطاعات", "💧", "🧠", "رأيي", "ليست نصيحة مالية"):
        assert part in t, part
    assert t.count("<b>") == t.count("</b>")
    assert state.data["open"], "لم تُفتح صفقة"
    holder["t"] += 600
    Engine(eng.cfg, state, svc, now_fn=lambda: holder["t"]).run()
    second = [m for m in svc.notifier.sent if "تقرير الرادار" in m][-1]
    assert "📂" in second and "مفتوحة:" in second and "#LAG" in second, second   # الصفقة المفتوحة تظهر في التقرير التالي


def _t_sql_guard():
    assert safe_sql("SELECT * FROM trades") and safe_sql("  select count(*) from runs;") and safe_sql("WITH a AS (SELECT 1) SELECT * FROM a")
    for bad in ("DROP TABLE trades", "DELETE FROM runs", "SELECT 1; DROP TABLE runs", "UPDATE trades SET y=1", "PRAGMA writable_schema=1",
                "ATTACH DATABASE 'x' AS y"):
        assert not safe_sql(bad), bad


def _pair_info(addr, sym, price=2.0, pair=None, chain="ethereum"):
    return {"chainId": chain, "baseToken": {"address": addr, "symbol": sym, "name": sym}, "priceUsd": str(price),
            "liquidity": {"usd": 900000}, "marketCap": 5e7, "fdv": 6e7, "volume": {}, "txns": {}, "priceChange": {},
            "pairAddress": pair or ("0x" + "99" * 20)}


class _MultiDex:
    def __init__(self, infos):
        self.infos = infos

    def tokens(self, chain, addrs):
        return [self.infos.get(a) or self.infos[a.lower()] for a in addrs if a in self.infos or a.lower() in self.infos]

    def search(self, q):
        return []


class _TxXfer:
    def __init__(self, txs):
        self.txs = txs

    def supports(self, chain):
        return True

    def wallet(self, chain, addr, since_ts=None, now=None):
        return list(self.txs)

    def contract(self, chain, contract):
        return []


def _t_whale_classification():
    W, P = "0x" + "ab" * 20, "0x" + "99" * 20
    cex, router, eoa = "0x28c6c06298d514db089934071355e5743bf21d60", "0x7a250d5630b4cf539739df2c5dacb4c659f2488d", "0x" + "cd" * 20
    toks = {k: "0x" + f"{i + 1:02d}" * 20 for i, k in enumerate("ABCDEF")}
    now = 1_800_000_000

    def tx(sym_key, frm, to, amount, h, sym=None):
        return {"timeStamp": str(now - 60), "from": frm, "to": to, "value": str(int(amount * 10 ** 18)), "tokenDecimal": "18",
                "tokenSymbol": sym or sym_key, "contractAddress": toks[sym_key] if sym is None else "0x" + "fe" * 20, "hash": h}
    txs = [tx("A", P, W, 80000, "0xh1"),                     # شراء مباشر من المجمع
           tx("B", eoa, W, 100000, "0xh2"),                    # تحويل من محفظة أخرى: ليس شراءً
           tx("C", cex, W, 90000, "0xh3"),                     # سحب من منصة
           tx("D", eoa, W, 70000, "0xh4"),                     # شراء: دُفع USDC في المعاملة نفسها
           tx("D", W, "0x" + "ee" * 20, 150000, "0xh4", sym="USDC"),
           tx("E", router, W, 80000, "0xh5"), tx("E", W, router, 79500, "0xh6"),   # اشترى ثم باع تقريباً كله
           tx("F", W, cex, 90000, "0xh7")]                      # إيداع في منصة
    cfg = _st_cfg()
    infos = {a: _pair_info(a, k, 2.0, pair=P) for k, a in toks.items()}
    st = {"wallets": {"evm": {}, "sol": {}}}
    cfg.whales = {"exchanges": {}, "wallets": [{"label": "W", "chain": "ethereum", "address": W, "weight": 1.0}]}
    ev = {e["symbol"]: e for e in WhaleBot(cfg, _TxXfer(txs), None, _MultiDex(infos), st).scan_wallets(now - 30)}
    assert ev["A"]["kind"] == "accumulation" and ev["A"]["via"] == "swap" and abs(ev["A"]["usd"] - 160000) < 1
    assert "B" not in ev, "تحويل داخلي حُسب تجميعاً"
    assert ev["C"]["kind"] == "exchange_outflow" and ev["D"]["kind"] == "accumulation" and "E" not in ev
    assert ev["F"]["kind"] == "exchange_inflow"
    cfg.whales["wallets"][0]["role"] = "mm"   # صانع سوق: لا تجميع، لكن إيداع المنصة يبقى إنذاراً
    st2 = {"wallets": {"evm": {}, "sol": {}}}
    ev2 = {e["symbol"]: e["kind"] for e in WhaleBot(cfg, _TxXfer(txs), None, _MultiDex(infos), st2).scan_wallets(now - 30)}
    assert ev2 == {"F": "exchange_inflow"}, ev2
    lab = load_labels()
    assert len(lab["cex"]) > 300 and cex in lab["cex"] and router in lab["router"] and len(lab["mm"]) >= 5


class _SolRpc:
    def __init__(self, seq):
        self.seq = list(seq)

    def token_balances(self, owner):
        return dict(self.seq.pop(0))


def _t_solana_confirmation():
    mint = "So1Mint" + "1" * 30
    usdc = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"
    info = {mint.lower(): {"chainId": "solana", "baseToken": {"address": mint, "symbol": "NEWT", "name": "Newt"}, "priceUsd": "2.0",
                           "liquidity": {"usd": 900000}, "marketCap": 5e7, "fdv": 6e7, "volume": {}, "txns": {}, "priceChange": {},
                           "pairAddress": "p"}}
    cfg = _st_cfg()
    addr = "HwDkuDCUipJHHKodBBCjffFvrjhmd4iVVh7fq25fShvt"
    cfg.whales = {"exchanges": {}, "wallets": [{"label": "S", "chain": "solana", "address": addr, "weight": 1.0}]}
    dex = _MultiDex({mint.lower(): info[mint.lower()]})
    for seq, expect_via, expect_w in (([{usdc: 500000.0}, {usdc: 300000.0, mint: 100000.0}], "swap", 1.0),
                                       ([{usdc: 500000.0}, {usdc: 500000.0, mint: 100000.0}], "unconfirmed", 0.3)):
        st = {"wallets": {"evm": {}, "sol": {}}}
        wb = WhaleBot(cfg, None, _SolRpc(seq), dex, st)
        assert wb.scan_wallets(1.0) == []           # لقطة الأساس
        ev = wb.scan_wallets(2.0)
        assert len(ev) == 1 and ev[0]["via"] == expect_via and abs(ev[0]["weight"] - expect_w) < 1e-9, ev


def _t_vwap_cvd_plan():
    rows = []
    for i in range(170):
        p = 100.0 + (i % 5) * 0.2
        qv = 1e6
        tb = qv * (0.66 if i >= 164 else 0.5)    # آخر 6 ساعات: مشترٍ فاعل مهيمن
        rows.append([i * 3600000, p, p + 0.4, p - 0.4, p, qv, tb])
    vw, cv = vwap_stats(rows), cvd_stats(rows)
    assert abs(vw["vw24"] - 100.4) < 0.6 and vw["sd24"] > 0 and abs(vw["vw7"] - vw["vw24"]) < 1.0
    assert cv["cvd6"] > 0.25 and abs(cv["cvd24"]) < 0.12 and cv["tbr6"] > 0.6
    assert cvd_stats([r[:6] for r in rows]) is None and vwap_stats(rows[:10]) is None      # بلا بيانات المشتري الفاعل: لا CVD
    cfg = _st_cfg()
    spark = [100.0 + (i % 7) * 0.5 for i in range(168)]
    vwd = {"vw24": 100.0, "sd24": 2.0, "vw7": 94.0, "sd7": 3.0}
    plan = build_plan(100.0, spark, 5.0, 8.0, 100000.0, None, 600000.0, 40000.0, cfg.get("targets"), cfg.get("risk"), None, vw=vwd)
    assert any("VWAP" in t["basis"] for t in plan["targets"]) or any("VWAP" in plan["stop_basis"] for _ in [0]), plan
    assert "VWAP" in plan["stop_basis"] and plan["stop"] < 94.0, plan["stop_basis"]
    # مع cvd: تجميع حقيقي عندما يكون السعر ثابتاً
    eng, svc, state, _ = _st_engine(tempfile.mkdtemp())

    class Ex:
        def klines(self, base, limit=170, pages=1):
            return rows
    svc.ex = Ex()
    eng.s.ex = svc.ex
    eng.live_ok, eng.tickers = True, {"LAG": {"price": 100.2, "ch24": 0.5, "qvol": 1e6, "src": "x"}}
    coin = Coin("lag", "LAG", "Lag", 100.2, 5e7, 1e6, 0.1, 0.5, 1.0)
    cand = Candidate(coin=coin)
    adj: list = []
    eng._klines_features(cand, adj)
    assert any("CVD" in a[0] for a in adj) and (cand.features.get("accum") or 0) >= 0.4 and cand.meta["vw"], adj
    far = Coin("lag", "LAG", "Lag", 112.0, 5e7, 1e6, 0.1, 0.5, 1.0)
    c2 = Candidate(coin=far)
    eng._kl_calls = 0
    a2: list = []
    eng._klines_features(c2, a2)
    assert any("ممتد فوق VWAP" in a[0] for a in a2), a2


def _t_deriv_signals():
    eng, svc, state, _ = _st_engine(tempfile.mkdtemp())
    now = NOW0
    eng.live_ok = False
    state.data["oi"] = {"LAG": [[now - 6 * 3600, 1.5e7], [now - 1800, 2.0e7]], "HOT": [[now - 6 * 3600, 1.0e7], [now - 1800, 1.3e7]]}
    eng.derivs = {"LAG": {"funding": 5.0, "oi_usd": 2e7}, "HOT": {"funding": 90.0, "oi_usd": 1.3e7}}
    assert abs(eng._oi_chg("LAG", 6, now) - 33.3) < 1.0
    c = Candidate(coin=Coin("lag", "LAG", "Lag", 1.0, 5e7, 1e6, 0.2, 0.8, 1.0))
    a: list = []
    eng._deriv_signals(c, a, now)
    assert any("OI↑" in x[0] for x in a) and (c.features.get("accum") or 0) >= 0.6, a
    h = Candidate(coin=Coin("hot", "HOT", "Hot", 1.0, 5e7, 1e6, 1.0, 8.0, 5.0))
    b: list = []
    eng._deriv_signals(h, b, now)
    assert any("رافعة جماعية" in x[0] for x in b) and h.meta["lev_hot"], b
    m = Macro(_RawHttp({}), None)
    assert m._derivs_hl() == {}
    http = _RawHttp({"hl": [{"universe": [{"name": "BTC"}, {"name": "kPEPE"}]}, [{"markPx": "60000", "openInterest": "10", "funding": "0.0000125"},
                                                                                  {"markPx": "0.01", "openInterest": "1e9", "funding": "-0.00001"}]],
                     "okx": {"data": [{"instId": "ARB-USDT-SWAP", "oiUsd": "5e7"}, {"instId": "ARB-USD-SWAP", "oiUsd": "1"}]},
                     "gate_t": [{"contract": "SOL_USDT", "mark_price": "150", "total_size": "1000000", "funding_rate": "0.0001"}],
                     "gate_c": [{"name": "SOL_USDT", "quanto_multiplier": "1"}]})
    d = Macro(http, None).derivs()
    assert abs(d["BTC"]["funding"] - 10.95) < 0.05 and "PEPE" in d and d["ARB"]["oi_usd"] == 5e7 and abs(d["SOL"]["oi_usd"] - 1.5e8) < 1
    assert Macro(_RawHttp({}), None).derivs() == {}


class _RawHttp:
    """http وهمي يرد حسب المسار."""

    def __init__(self, data):
        self.data = data

    def get_json(self, url, params=None, headers=None, retries=3, quiet=False):
        if "okx.com" in url and "open-interest" in url:
            return self.data.get("okx")
        if "gateio" in url and "tickers" in url:
            return self.data.get("gate_t")
        if "gateio" in url and "contracts" in url:
            return self.data.get("gate_c")
        if "leaderboard" in url:
            return self.data.get("lb")
        if "stablecoincharts" in url:
            return self.data.get("sc")
        if "overview" in url:
            return self.data.get("ov")
        if "emissions" in url:
            return self.data.get("em")
        return None

    def get_text(self, *a, **k):
        return None

    def post_json(self, url, payload, headers=None, retries=3, quiet=False):
        if payload.get("type") == "metaAndAssetCtxs":
            return self.data.get("hl")
        if payload.get("type") == "clearinghouseState":
            f = self.data.get("pos")
            return f(payload["user"]) if f else None
        return None


def _t_hl_whales():
    addrs = ["0x" + f"{i:02x}" * 20 for i in range(1, 6)]
    lb = {"leaderboardRows": [{"ethAddress": a, "accountValue": "5000000",
                               "windowPerformances": [["day", {"pnl": "1"}], ["month", {"pnl": str(900000 - i * 1000)}]]}
                              for i, a in enumerate(addrs)] + [{"ethAddress": "0x" + "ff" * 20, "accountValue": "10",
                                                                  "windowPerformances": [["month", {"pnl": "-5"}]]}]}
    state = {"phase": 1}

    def pos(addr):
        usd = 800000.0 if state["phase"] == 1 else 100000.0
        return {"assetPositions": [{"position": {"coin": "ARB", "szi": "1000", "positionValue": str(usd)}},
                                   {"position": {"coin": "BTC", "szi": "-1", "positionValue": "300000"}}]}
    http = _RawHttp({"lb": lb, "pos": pos})
    cfg = _st_cfg()
    sd: dict = {}
    hl = HLWhales(http, cfg, sd)
    hl.refresh(NOW0)
    assert len(sd["hl"]["lb"]) == 5 and "0x" + "ff" * 20 not in sd["hl"]["lb"]      # فلتر الحجم والربح
    sig = hl.signal("ARB", NOW0)
    assert sig["longs"] == 5 and sig["net"] == 4_000_000.0 and sig["opens"] == 5
    assert hl.signal("BTC", NOW0)["shorts"] == 5 and hl.signal("DOGE", NOW0) is None
    eng, svc, st, holder = _st_engine(tempfile.mkdtemp())
    eng.hl = hl
    c = Candidate(coin=Coin("arb", "ARB", "Arbitrum", 1.0, 5e8, 1e7, 0.2, 0.5, 1.0))
    adj: list = []
    eng._hl_signal(c, adj, NOW0)
    assert "whale" in c.kinds and c.features["whale"] >= 1.0 and any("Hyperliquid" in x[0] for x in adj) and any("Hyperliquid" in t for _, t in c.reasons)
    # إغلاق الحيتان: تحذير لصفقة مفتوحة
    state["phase"] = 2
    hl.refresh(NOW0 + 1800)
    assert hl.signal("ARB", NOW0 + 1800)["closes"] == 5
    st.data["open"].append({"id": 9, "symbol": "ARB", "coin_id": "arb", "entry": 1.0, "ts": NOW0, "hi": 1.0, "last": 1.0, "hit": 0, "targets": [],
                            "stop_cur": 0.9, "src": {"src": "cg", "id": "arb"}, "kinds": [], "sectors": [], "features": {}, "score": 50,
                            "stop": 0.9, "stop_pct": 5.0, "tier": "A", "size": 1.0})
    eng._hl_exit(NOW0 + 1800)
    assert [m for m in svc.notifier.sent if "Hyperliquid" in m and "🔴" in m]
    assert HLWhales(_RawHttp({}), cfg, {}).positions("0x1") is None


def _t_unlocks_and_defillama_parsing():
    soon = datetime.fromtimestamp(NOW0 + 3 * 86400, timezone.utc).strftime("%Y-%m-%d")
    cfg = _st_cfg()
    cfg.settings["unlocks"] = [{"symbol": "LAG", "date": soon, "pct": 2.0}, {"symbol": "OLD", "date": "2020-01-01", "pct": 5.0}]
    um = Unlocks(_RawHttp({"em": [{"symbol": "ZZZ", "tPrice": 2.0, "mcap": 1e8, "nextEvent": {"date": NOW0 + 86400, "toUnlock": 1e6}}]}), cfg, None).load(NOW0, {})
    assert um["LAG"]["pct"] == 2.0 and abs(um["ZZZ"]["pct"] - 2.0) < 1e-6
    eng, svc, state, _ = _st_engine(tempfile.mkdtemp())
    eng.unlocks_map = um
    c = Candidate(coin=Coin("lag", "LAG", "Lag", 1.0, 5e7, 1e6, 0.1, 0.5, 1.0))
    eng.live_ok = False
    eng.quant = None
    eng.stats, eng.glob = {}, {}
    eng._reset_unlock_test = True
    adj: list = []
    # نفحص منطق الحجب مباشرة عبر _finalize (يحتاج الحد الأدنى من الحالة)
    eng.att = Attention(state.data, eng.cfg, NOW0)
    eng.budget = Budget(state.data, eng.cfg, NOW0)
    eng.chain_scores = {}
    eng.brain = Brain(eng.cfg, state.data)
    c.features = {"sector": 0.5}
    eng._finalize(c, NOW0)
    assert c.meta.get("blocked") and "فتح توكنات" in c.meta["why_blocked"], c.meta
    c2 = Candidate(coin=Coin("o", "OLD", "Old", 1.0, 5e7, 1e6, 0.1, 0.5, 1.0))
    c2.features = {"sector": 0.5}
    eng._finalize(c2, NOW0)
    assert not c2.meta.get("blocked")
    # تحليل DefiLlama: بدون مجاميع علوية، وبدون totalCirculatingUSD
    ov = Macro(_RawHttp({"ov": {"protocols": [{"category": "Dexs", "total24h": 100.0, "change_7d": 10.0, "change_1d": 1.0},
                                              {"category": "Lending", "total24h": 300.0, "change_7d": 30.0, "change_1d": 3.0}]}}), None).dex("solana")
    assert ov["t24"] == 400.0 and abs(ov["c7"] - 25.0) < 1e-6 and abs(ov["c1"] - 2.5) < 1e-6
    sc = [{"date": str(1_700_000_000 + i * 86400), "totalCirculating": {"peggedUSD": 1e9 * (1 + 0.01 * i)}} for i in range(12)]
    ch = Macro(_RawHttp({"sc": sc}), None).stable_chart("Solana")
    assert ch and ch["d1_pct"] > 0 and ch["d7_pct"] > ch["d1_pct"]
    assert Macro(_RawHttp({"ov": {"foo": 1}}), None).dex() is None


def _t_discovery_any_chain():
    cfg = _st_cfg()
    cfg.settings["discovery"].update(min_usd=50000, min_hits=2)
    buyer, other = "0x" + "b1" * 20, "0x" + "b2" * 20

    class Rpc:
        def token_window(self, chain, token, t0, t1, now):
            return [{"value": str(int(60000 * 1e18)), "tokenDecimal": "18", "from": "0x" + "99" * 20, "to": buyer},
                    {"value": str(int(1000 * 1e18)), "tokenDecimal": "18", "from": "0x" + "99" * 20, "to": other}]
    st: dict = {}
    d = Discovery(cfg, st, None, Rpc())
    pos = {"ts": NOW0, "entry": 1.0, "symbol": "AAA", "contract": {"chain": "base", "addr": "0x" + "a1" * 20, "pair": "0x" + "99" * 20}}
    assert d.on_win(pos) == 1 and d.wallets() == []      # مرة واحدة لا تكفي
    pos2 = dict(pos, symbol="BBB", contract={"chain": "base", "addr": "0x" + "a2" * 20, "pair": ""})
    assert d.on_win(pos2) == 1
    w = d.wallets()
    assert len(w) == 1 and w[0]["address"] == buyer and w[0]["chain"] == "base"
    assert d.on_win(dict(pos, contract=None)) == 0


def _t_rpc_token_window():
    tok, buyer = "0x" + "11" * 20, "0x" + "0" * 24 + "ab" * 20

    class H:
        def post_json(self, url, payload, headers=None, retries=1, quiet=False):
            m = payload["method"]
            if m == "eth_blockNumber":
                return {"result": hex(1_000_000)}
            if m == "eth_call":
                return {"result": hex(6)}
            if m == "eth_getLogs":
                f = payload["params"][0]
                assert f["address"] == tok and f["topics"] == [TRANSFER_TOPIC]
                if not int(f["fromBlock"], 16) <= 999_000 <= int(f["toBlock"], 16):
                    return {"result": []}
                return {"result": [{"address": tok, "topics": [TRANSFER_TOPIC, "0x" + "0" * 24 + "99" * 20, buyer], "data": hex(5_000_000),
                                    "blockNumber": hex(999_000), "transactionHash": "0xaa"}]}
            return {}
    out = RpcTransfers(H()).token_window("base", tok, 1_000_000.0 - 3 * 3600, 1_000_000.0 - 600, 1_000_000.0)
    assert len(out) == 1 and out[0]["to"].endswith("ab" * 20) and int(out[0]["value"]) == 5_000_000 and out[0]["tokenDecimal"] == "6"
    assert RpcTransfers(H()).token_window("nochain", tok, 0, 1, 2) is None


def _t_quiet_skip_and_null_edge():
    cfg = _st_cfg()
    cfg.settings["run"]["quiet_interval_minutes"] = 20
    d = default_state()
    d["meta"].update(quiet=True, last_full=NOW0 - 600)
    assert should_skip_quiet(cfg, d, NOW0, "schedule") and not should_skip_quiet(cfg, d, NOW0, "workflow_dispatch")
    d["open"].append({"id": 1})
    assert not should_skip_quiet(cfg, d, NOW0, "schedule")
    d["open"].clear()
    d["meta"]["last_full"] = NOW0 - 1300
    assert not should_skip_quiet(cfg, d, NOW0, "schedule")
    # اختبار الصفر: على بيانات عشوائية بحتة لا يجب أن تظهر ميزة إحصائية وهمية في محاكاة القاعدة
    rng = np.random.default_rng(11)
    R, n = [], 0
    for g in range(14):
        T, k = 900, 12
        f = rng.normal(0, 0.006, T)
        rets = f[None, :] + rng.normal(0, 0.008, (k, T))
        C = 10 * np.exp(np.cumsum(rets, axis=1))
        H, L = C * 1.004, C * 0.996
        ev = _simulate_group(C, H, L, [f"S{i}" for i in range(k)], {"horizon_hours": 36}, 1.8, 4.0, 12.0)
        R += [e["R"] for e in ev]
    assert len(R) >= 30, len(R)
    assert abs(float(np.mean(R))) < 0.3, (len(R), float(np.mean(R)))


def _t_trends_rank():
    db = RadarDB(":memory:")
    now = NOW0
    for i in range(8):
        ts = now - (8 - i) * 600
        for sec, heat in (("a", 1.0 + 0.8 * i), ("b", 6.0 - 0.8 * i), ("c", 2.0)):
            db.x("INSERT INTO sector_scans VALUES(1,?,?,?,?,?,?,?,?,?,?)", (ts, sec, heat, 0.6, "running", 1.0, 10, heat, None, None))
        db.x("INSERT INTO chain_scans VALUES(1,?,?,?,?)", (ts, "solana", 40.0 + 3 * i, ""))
        db.x("INSERT INTO chain_scans VALUES(1,?,?,?,?)", (ts, "base", 60.0 - 3 * i, ""))
    db.commit()
    tr = Trends(db, _st_cfg())
    tr.load(now)
    base = {"breadth": 0.6, "att_ratio": 1.0, "n": 10, "median_24h": 0.0}
    stats = {"a": dict(base, label="A · x", heat=7.0, stage="broadening"), "b": dict(base, label="B · x", heat=-0.2, stage="cooling"),
             "c": dict(base, label="C · x", heat=2.0, stage="quiet")}
    rows = rank_sectors(stats, tr, {}, now)
    by = {r["key"]: r for r in rows}
    assert rows[0]["key"] == "a" and by["a"]["status"] == "INFLOW" and by["a"]["t"]["up"] >= 3 and rows[-1]["key"] == "b", [(r["key"], r["status"], round(r["score"])) for r in rows]
    assert by["b"]["status"] == "OUTFLOW" and by["b"]["t"]["down"] >= 3 and by["c"]["status"] == "FLAT"
    ch = rank_chains({"solana": {"score": 64.0, "label": "Solana"}, "base": {"score": 36.0, "label": "Base"}}, tr,
                     [{"chain": "Solana", "share": 0.5, "of_global": None}], now)
    assert ch[0]["key"] == "solana" and ch[0]["status"] == "INFLOW" and ch[1]["status"] == "OUTFLOW"
    assert flow_status({"n": 2, "d1": 5.0, "d1h": 5.0, "up": 2, "down": 0}, 1.0) == "NEW_DATA"
    assert flow_status({"n": 6, "d1": 1.5, "d1h": 1.5, "up": 1, "down": 0}, 1.0) == "NEW_IN"
    assert flow_status({"n": 6, "d1": -1.5, "d1h": -1.5, "up": 0, "down": 1}, 1.0) == "NEW_OUT"
    assert flow_index(5.0, 2.0, 0.7) > flow_index(5.0, 1.0, 0.7) > flow_index(5.0, None, 0.4)
    assert Trends(RadarDB(":memory:"), _st_cfg()).sector("zz", 1.0, now)["n"] == 1   # بلا تاريخ: لا انهيار


def _t_simple_message():
    coin = Coin("x", "XYZ", "Xyz Token", 1.0, 5e7, 3e6, 0.5, -1.0, 3.0, live=True)
    cand = Candidate(coin=coin, kinds={"whale"}, sectors=["AI"], reasons=[(0, "🐋 تجميع حيتان $300K"), (3, "🔥 القطاع ساخن +5%"), (6, "ضغط شراء")])
    plan = {"targets": [{"k": 1, "price": 1.05, "pct": 5.0}, {"k": 2, "price": 1.1, "pct": 10.0}, {"k": 3, "price": 1.2, "pct": 20.0}],
            "stop": 0.95, "stop_pct": 5.0, "stop_basis": "x", "rr": [1.0, 2.0, 4.0], "walls_up": [], "walls_dn": [], "entry": (0.99, 1.003),
            "entry_note": None, "flow_usd": 0.0, "has_book": False}
    m = format_signal_simple(cand, 60.0, plan, "UTC", {"tier": "B", "risk": 0.5})
    for part in ("شراء #XYZ", "EARLY", "الدخول", "الأهداف", "T1", "T3", "الوقف", "نصف حجم", "ليست نصيحة مالية"):
        assert part in m, part
    assert m.count("\n") <= 13 and len(m) < 900 and "السبب" in m and m.count("<b>") == m.count("</b>") and "ENTRY" not in m
    a = format_signal_simple(cand, 70.0, plan, "UTC", {"tier": "A"})
    assert "STRONG" in a and "نصف حجم" not in a


def _t_report_before_alerts(tmp):
    proto = {"map": {}, "rows": [{"sym": "LAG", "cat": "Lending", "chains": ["Solana"], "tvl": 5e7, "d1": 1.0, "d7": 30.0},
                                 {"sym": "R3", "cat": "Lending", "chains": ["Solana"], "tvl": 4e7, "d1": 1.0, "d7": 24.0}]}
    eng, svc, state, holder = _st_engine(tmp, macro=_FakeMacro(True), proto=proto)
    eng.cfg.settings["run"].update(heartbeat_hours=0.1, message_style="simple")
    eng.run()
    sent = svc.notifier.sent
    rep = next(i for i, m in enumerate(sent) if "تقرير الرادار" in m)
    trade = next(i for i, m in enumerate(sent) if "شراء #LAG" in m)
    assert rep < trade, "التقرير أولاً ثم رسالة كل صفقة"
    assert "صفقات هذا الفحص: 1 (#LAG)" in sent[rep], sent[rep]        # التقرير يعرف صفقات الفحص نفسه
    assert state.data["open"] and state.data["open"][0]["symbol"] == "LAG"
    assert "جارٍ جمع التاريخ" in sent[rep]          # أول فحص: لا تاريخ بعد
    assert state.data["meta"]["last_rank"] and svc.db.counts()["sector_scans"] >= 5
    for k in range(1, 5):                            # فحوص لاحقة تبني التاريخ ويظهر الترتيب بالحالات
        holder["t"] += 600
        Engine(eng.cfg, state, svc, now_fn=lambda: holder["t"]).run()
    last = [m for m in sent if "تقرير الرادار" in m][-1]
    assert len([m for m in sent if "تقرير الرادار" in m]) == 5
    assert "جارٍ جمع التاريخ" not in last and "🏆" in last and "⛓" in last and "🧠" in last and len(last) < 2600, last


def _t_hl_rank_and_gate():
    win = ["0x" + f"{i:02x}" * 20 for i in range(1, 5)]
    lose = ["0x" + f"{i:02x}" * 20 for i in range(17, 20)]
    row = lambda a, pnl: {"ethAddress": a, "accountValue": "5000000", "windowPerformances": [["month", {"pnl": str(pnl)}]]}  # noqa: E731
    lb = {"leaderboardRows": [row(a, 900000 - i) for i, a in enumerate(win)] + [row(a, -900000 - i) for i, a in enumerate(lose)]
          + [row("0x" + "fe" * 20, 100.0)]}
    mk = lambda coin, usd: {"position": {"coin": coin, "szi": "1" if usd > 0 else "-1", "positionValue": str(abs(usd))}}  # noqa: E731

    def pos(addr):
        if addr in win:
            ps = [mk("ARB", 800000.0)] + ([mk("DOGE", -700000.0)] if addr != win[3] else [])
        else:
            ps = [mk("DOGE", 900000.0)]
        return {"assetPositions": ps}
    cfg, sd = _st_cfg(), {}
    hl = HLWhales(_RawHttp({"lb": lb, "pos": pos}), cfg, sd)
    hl.refresh(NOW0)
    assert len(sd["hl"]["lb"]) == 4 and len(sd["hl"]["lbl"]) == 3
    rk, agg = hl.ranking(NOW0)
    assert rk["long"][0][0] == "ARB" and agg["ARB"]["w_longs"] == 4 and rk["short"][0][0] == "DOGE" and rk["losers_long"][0][0] == "DOGE"
    assert rk["fresh"] and agg["ARB"]["opens"] == 4
    sg = hl.signal("DOGE", NOW0)
    assert sg["shorts"] == 3 and sg["l_longs"] == 3 and sg["net"] < 0 < sg["l_net"]
    eng, svc, state, _ = _st_engine(tempfile.mkdtemp())
    eng.hl, eng.now_fn = hl, lambda: NOW0
    text = "\n".join(eng._hl_lines())
    for part in ("حيتان Hyperliquid", "▲ Long: ARB 4", "▼ Short: DOGE 3", "الخاسرون يميلون Long: DOGE", "فتحوا حديثاً"):
        assert part in text, (part, text)
    arb = Coin("arb", "ARB", "Arbitrum", 1.0, 5e8, 1e7, 0.3, 1.0, 2.0, live=True)
    pumped = Coin("arb2", "ARB", "Pumped", 1.0, 1e8, 1e7, 0.3, 40.0, 2.0)
    cands = eng._hl_candidates({"l2": [arb]}, {})
    assert len(cands) == 1 and cands[0].coin.id == "arb" and cands[0].meta["hl_driven"] and "hl" in cands[0].kinds
    assert eng._hl_candidates({"x": [pumped]}, {}) == []                 # انفجرت فعلاً: لا دخول
    c = cands[0]
    assert eng._hl_gate(c, ["حيتان"]) and eng._hl_gate(c, ["حيتان", "حجم مرتفع"]) is None   # لا صفقة بلا سيولة داخلة
    d = Candidate(coin=Coin("doge", "DOGE", "Doge", 1.0, 5e8, 1e7, 0.3, 1.0, 2.0))
    adj: list = []
    eng._hl_signal(d, adj, NOW0)
    assert d.meta["hl_avoid"] and eng._hl_gate(d, ["حجم مرتفع"]) and any("Short" in a[0] for a in adj) and any("الخاسرون" in a[0] for a in adj)
    eng.stats, eng.glob, eng.chainflow = {}, {}, {}
    eng._db_snapshot(NOW0, [])
    rows = svc.db.q("SELECT coin, w_longs, w_shorts, l_longs FROM hl_snapshots ORDER BY coin")
    assert {r["coin"] for r in rows} >= {"ARB", "DOGE"} and next(r for r in rows if r["coin"] == "DOGE")["l_longs"] == 3


def run_offline_selftest(verbose: bool = True) -> tuple:
    import tempfile
    tmp = tempfile.mkdtemp()
    checks = [("الإعدادات (config.yaml)", _t_config, False), ("التحليل: الارتباط والعملات المتأخرة", _t_analytics, False),
              ("محرك الأهداف: مقاومات وجدران وسيولة", _t_targets, False), ("خط الإنتاج الكامل + رسالة تيليجرام", _t_pipeline, True),
              ("دورة حياة الصفقة: T1 ← وقف متحرك ← إغلاق", _t_lifecycle, True), ("إغلاق بالوقف وتعلّم", _t_stop_loss, True),
              ("كشف تصريف الحيتان (إيداع منصة)", _t_distribution, True), ("تحذير ضعف الزخم لصفقة مفتوحة", _t_position_warning, True),
              ("ميزانية CoinGecko والكاش", _t_budget_cache, True), ("الطبقة اللحظية ورفض الرموز المتضاربة", _t_live_overlay, True),
              ("العقل المتعلّم والحد المتكيّف", _t_brain, False), ("تدفق المستقرات (الجسور)", _t_bridge, False),
              ("بوت الحيتان", _t_whale_bot, False), ("قراءة ردود البورصات (4 مصادر)", _t_exchange_parsers, False),
              ("Blockscout والأخبار ومراجعة LLM", _t_transfers_news_llm, False), ("مراجعة LLM داخل الخط", _t_llm_in_pipeline, True),
              ("اكتشاف المحافظ الذكية", _t_discovery, False), ("الاختبار الرجعي وحفظ المعرفة", _t_backtest, False),
              ("الحالة التالفة", _t_state, True), ("تنسيق الرسائل وسلامة HTML", _t_messages, True),
              ("فلتر العملات المستقرة", _t_stablecoin, False), ("تنظيف الأسرار", _t_secrets, True),
              ("المرونة: انهيار كل المزوّدين", _t_resilience, True),
              ("الوضع المجاني بلا مفتاح (CoinPaprika + شموع البورصات)", _t_bulk_pipeline, True),
              ("مطابقة وسوم القطاعات", _t_membership_tags, False), ("مراحل الموجة وتوقع انتقال السيولة", _t_rotation, False),
              ("الاختبار الرجعي بالوضع المجاني", _t_backtest_keyless, True),
              ("السيولة العالمية (Global Liquidity Score)", _t_global_liquidity, False),
              ("قوة الشبكات + نشر الدولار + شبكة×فئة", _t_chain_engines, False),
              ("آلة الحالات + القوة النسبية + التجميع الصامت", _t_state_machine, False),
              ("التلاعب + جودة السيولة + Whale Score + الاحتمال", _t_risk_engines, False),
              ("محرك Lead-Lag (إصابة/وقت/ثقة)", _t_leadlag_backtest, False),
              ("المحركات الكلية داخل الخط الكامل + التفسير", _t_macro_pipeline, True),
              ("قاعدة SQL: تسجيل التشغيلات والصفقات والتقييم", _t_db_store, True),
              ("تعلّم الظل بالحاجز الثلاثي", _t_shadow_learning, True), ("المحرك الكمي: دروس ومعايرة ومحافظ ومخاطرة", _t_quant_lessons, False),
              ("التشخيص الآلي لأسباب النجاح/الفشل", _t_postmortem, False), ("التقرير الدوري المختصر", _t_report_concise, True),
              ("حماية استعلامات SQL", _t_sql_guard, False),
              ("التنبيه المختصر الأنيق", _t_compact_message, True), ("الرادار المرن A/B/Watch + التقرير", _t_tiers_and_report, True), ("عزل الوضع التجريبي عن الحالة", _t_dry_run_isolated, True),
              ("الأسرار والتنظيف وأداة doctor", _t_secrets_and_doctor, False), ("بديل RPC لمحافظ EVM (بلا حجب)", _t_rpc_transfers, False),
              ("رسالة الضخ والملخص الدوري", _t_mint_and_digest, True), ("تيليجرام: رجوع لنص عادي عند رفض HTML", _t_telegram_fallback, False),
              ("الحيتان: شراء حقيقي مقابل تحويل داخلي + صناع السوق + قوائم المنصات", _t_whale_classification, False),
              ("سولانا: تأكيد الشراء بنقص المستقرات", _t_solana_confirmation, False),
              ("VWAP وCVD ومنطقة الدخول والوقف", _t_vwap_cvd_plan, False),
              ("العقود الآجلة: OI/تمويل/رافعة من 3 مصادر", _t_deriv_signals, False),
              ("حيتان Hyperliquid: Long جماعي وإغلاق جماعي", _t_hl_whales, False),
              ("فتح التوكنات وتحليل DefiLlama المتسامح", _t_unlocks_and_defillama_parsing, False),
              ("اكتشاف المحافظ الذكية على أي شبكة (RPC)", _t_discovery_any_chain, False),
              ("سجلات التوكن عبر RPC", _t_rpc_token_window, False),
              ("تخطي السوق الهادئ + اختبار الصفر على بيانات عشوائية", _t_quiet_skip_and_null_edge, False),
              ("اتجاه القطاعات والشبكات بين الفحوص + الترتيب", _t_trends_rank, False),
              ("رسالة الصفقة البسيطة", _t_simple_message, False),
              ("التقرير أولاً ثم الصفقات + بناء التاريخ", _t_report_before_alerts, True),
              ("Hyperliquid: رابحون/خاسرون، ترتيب العملات، ربطها بالسيولة والتجنّب", _t_hl_rank_and_gate, False),
              ("توقع الانتقال داخل الخط الكامل بلا تكرار", _t_rotation_pipeline, True), ("التحصين الأمني (أسرار، HTML، XML)", _t_hardening, False)]
    passed, failed = 0, []
    for name, fn, needs_tmp in checks:
        sub = tempfile.mkdtemp(dir=tmp)
        try:
            logging.disable(logging.CRITICAL)
            fn(sub) if needs_tmp else fn()
            passed += 1
            if verbose:
                print(f"  ✅ {name}")
        except Exception as exc:
            failed.append((name, exc))
            if verbose:
                print(f"  ❌ {name}\n     {exc.__class__.__name__}: {str(exc)[:300]}")
                traceback.print_exc(limit=3, file=sys.stdout)
        finally:
            logging.disable(logging.NOTSET)
    return passed, failed


def run_live_checks(cfg, http) -> list:
    """فحوص اتصال حقيقية بالمزوّدين. تعيد [(الحالة, الاسم, تفصيل)] حيث الحالة ok / warn / fail."""
    env, out = cfg.env, []

    def add(status, name, detail=""):
        out.append((status, name, detail))

    prov = make_market_provider(cfg, http)
    ids = set()
    if getattr(prov, "bulk", False):
        snap = prov.snapshot()
        tags = prov.tags()
        add("ok" if len(snap) > 100 else "fail", "CoinPaprika (مجاني بلا مفتاح)",
            f"{len(snap)} عملة، {len(tags)} وسماً" if snap else "لا رد من api.coinpaprika.com")
    else:
        ids = set(prov.category_ids())
    if not getattr(prov, "bulk", False) and not ids:
        add("fail", "CoinGecko", "لا رد (مفتاح خاطئ أو 429؟ تأكد من COINGECKO_API_KEY)" if env.get("COINGECKO_API_KEY")
            else "لا رد — أضف COINGECKO_API_KEY أو اترك data_source: auto ليستخدم المصدر المجاني")
    elif not getattr(prov, "bulk", False):
        add("ok", "CoinGecko", f"{len(ids)} فئة" + ("" if env.get("COINGECKO_API_KEY") else " (بلا مفتاح: حدود ضيقة)"))
        bad = [f"{k}:{s['category']}" for k, s in cfg.sectors.items() if s["category"] not in ids]
        bad += [f"eco:{k}:{e['category']}" for k, e in cfg.ecosystems.items() if e["category"] not in ids]
        add("ok" if not bad else "warn", "فئات القطاعات", "كلها صالحة" if not bad else f"{len(bad)} غير صالحة وستُتجاهل: {', '.join(bad[:12])}")
    ex = Exchanges(http, cfg.get("live.exchanges"))
    t = ex.tickers()
    add("ok" if t else "fail", "بورصات (أسعار لحظية)", f"{ex.src}: {len(t)} زوج" if t else "كل المصادر فشلت — ستعمل الأداة بدون أسعار لحظية (بيانات أقدم وتغطية أقل)")
    if t:
        add("ok" if ex.klines("BTC", limit=50) else "warn", "بورصات (شموع للاختبار الرجعي)")
        add("ok" if ex.orderbook("BTC") else "warn", "بورصات (دفتر الأوامر للأهداف)")
    dl = DefiLlama(http)
    add("ok" if dl.chains_tvl() else "warn", "DefiLlama (TVL)")
    add("ok" if dl.stablecoin_supply() else "warn", "DefiLlama (مستقرات الشبكات)")
    add("ok" if dl.coin_prices(["bitcoin"]) else "warn", "DefiLlama (أسعار مجانية)")
    add("ok" if (dl.protocols() or {}).get("map") else "warn", "DefiLlama (بروتوكولات TVL)")
    add("ok" if DexScreener(http).search("SOL") else "warn", "DexScreener")
    wl = [w for w in cfg.whales.get("wallets") or [] if valid_wallet(w) and w["chain"] != "solana"]
    bs = Blockscout(http)
    probe = next((w for w in wl if w["chain"] in BLOCKSCOUT), None)
    if probe:
        r = bs.wallet_transfers(probe["chain"], probe["address"])
        add("ok" if r is not None else "warn", "Blockscout (محافظ مجاناً)", f"{probe['chain']}: {len(r or [])} تحويل")
    if env.get("ETHERSCAN_API_KEY") and wl:
        r = Etherscan(http, env["ETHERSCAN_API_KEY"]).token_transfers(1, address=next(w["address"] for w in wl if w["chain"] == "ethereum"))
        add("ok" if r is not None else "fail", "Etherscan", "المفتاح يعمل" if r is not None else "المفتاح مرفوض أو تجاوزت الحد")
    elif not env.get("ETHERSCAN_API_KEY"):
        add("warn", "Etherscan", "بلا مفتاح: ستُستخدم Blockscout فقط (اكتشاف المحافظ التلقائي معطّل)")
    if any(w.get("chain") == "solana" for w in cfg.whales.get("wallets") or []):
        d = http.post_json(env.get("SOLANA_RPC_URL") or "https://api.mainnet-beta.solana.com",
                           {"jsonrpc": "2.0", "id": 1, "method": "getVersion"}, retries=2)
        ok = isinstance(d, dict) and "result" in d
        add("ok" if ok else "warn", "Solana RPC" + (" (Helius)" if env.get("SOLANA_RPC_URL") else " (عام)"),
            "" if ok else "لا رد — أضف SOLANA_RPC_URL من Helius")
    news = News(http).fetch()
    add("ok" if news else "warn", "أخبار RSS", f"{len(news)} عنوان")
    tok = env.get("TELEGRAM_BOT_TOKEN")
    if tok:
        d = http.get_json(f"https://api.telegram.org/bot{tok}/getMe", retries=1)
        add("ok" if isinstance(d, dict) and d.get("ok") else "fail", "Telegram (التوكن)")
        add("ok" if env.get("TELEGRAM_CHAT_ID") else "fail", "Telegram (chat id)")
    else:
        add("fail", "Telegram", "TELEGRAM_BOT_TOKEN مفقود (Repository secrets)")
    add("ok" if env.get("ANTHROPIC_API_KEY") else "warn", "مراجعة LLM", "مفعّلة" if env.get("ANTHROPIC_API_KEY") else "اختيارية: بلا ANTHROPIC_API_KEY")
    M = Macro(http, cfg.env.get("GH_TOKEN"))
    ss = M.stable_summary()
    add("ok" if ss else "warn", "DefiLlama المستقرات (السيولة العالمية)", "" if ss else "لا رد؛ ستُتجاهل مكوّنات المستقرات")
    dx = M.dex()
    add("ok" if dx else "warn", "DefiLlama حجم DEX/الرسوم", "" if dx else "لا رد")
    de = M.derivs()
    add("ok" if de else "warn", "Hyperliquid (تمويل/فائدة مفتوحة)", f"{len(de)} عقد" if de else "لا رد (قد يُحجب من خوادم GitHub)")
    ch = M.stable_chart("Ethereum")
    add("ok" if ch else "warn", "DefiLlama مستقرات الشبكات", "" if ch else "لا رد")
    cm = M.commits("ethereum/go-ethereum")
    add("ok" if cm else "warn", "GitHub (نشاط المطورين)", "" if cm else "لا رد أو 202 (يُعاد لاحقاً؛ يلزم GH_TOKEN لحد أعلى)")
    add("ok" if len(LABELS["cex"]) > 100 else "warn", "labels.json (عناوين المنصات/صناع السوق/الراوترات)",
        f"{len(LABELS['cex'])} منصة · {len(LABELS['mm'])} صانع سوق · {len(LABELS['router'])} راوتر" if LABELS["cex"]
        else "الملف غير موجود: ارفع labels.json مع radar.py وإلا تُرى 4 عناوين منصات فقط")
    hl = HLWhales(http, cfg, {})
    hl.leaderboard(time.time())
    add("ok" if hl.st["lb"] else "warn", "Hyperliquid: لوحة المتصدرين (حيتان المراكز)",
        f"{len(hl.st['lb'])} متداولاً مؤهلاً" if hl.st["lb"] else "لا رد (قد يُحجب أو تغيّرت الصيغة): تُتجاهل هذه الميزة بلا ضرر")
    for name, fn in (("OKX: الفائدة المفتوحة", M._okx_oi), ("Gate: عقود آجلة (تمويل/OI)", M._gate_futures)):
        r = fn()
        add("ok" if r else "warn", name, f"{len(r)} عقد" if r else "لا رد (محجوب من خوادم GitHub؟): يُستغنى عنه")
    oi = M.open_interest()
    add("ok" if oi else "warn", "DefiLlama: الفائدة المفتوحة", f"${oi['t24'] / 1e9:.1f}B" if oi else "لا رد")
    return out


# ======================================================================
# cli
# ======================================================================
log = logging.getLogger("radar")
DEFAULT_STATE = os.environ.get("RADAR_STATE", ".radar_state/state.json")
HOST_INTERVALS = {"api.etherscan.io": 0.25, "api.dexscreener.com": 0.25, "api.mainnet-beta.solana.com": 1.0,
                  "data-api.binance.vision": 0.1, "api.mexc.com": 0.1, "api.gateio.ws": 0.1, "api.kucoin.com": 0.1,
                  "eth.blockscout.com": 0.4, "base.blockscout.com": 0.4, "optimism.blockscout.com": 0.4,
                  "arbitrum.blockscout.com": 0.4, "polygon.blockscout.com": 0.4, "coins.llama.fi": 0.2, "api.coinpaprika.com": 0.2, "api.llama.fi": 0.2, "stablecoins.llama.fi": 0.2,
                  "api.hyperliquid.xyz": 0.3, "api.github.com": 0.3}


def make_http(cfg) -> Http:
    interval = cfg.get("network.coingecko_interval_key" if cfg.env.get("COINGECKO_API_KEY")
                       else "network.coingecko_interval_free")
    return Http(intervals={**HOST_INTERVALS, "api.coingecko.com": interval, "pro-api.coingecko.com": interval})


def make_market_provider(cfg, http):
    """auto: CoinGecko إن وُجد مفتاح، وإلا CoinPaprika المجاني بلا مفتاح."""
    src = str(cfg.get("data_source")).lower()
    key = cfg.env.get("COINGECKO_API_KEY")
    if src == "coingecko" or (src == "auto" and key):
        return CoinGecko(http, key, cfg.env.get("COINGECKO_PLAN") or "demo")
    return Paprika(http)


def make_services(cfg, http, dry_run: bool = False, notifier=None) -> Services:
    env = cfg.env
    eth = Etherscan(http, env["ETHERSCAN_API_KEY"]) if env.get("ETHERSCAN_API_KEY") else None
    has_sol = any(str(w.get("chain")).lower() == "solana" for w in cfg.whales.get("wallets") or [])
    sol = SolanaRPC(http, env.get("SOLANA_RPC_URL")) if has_sol else None
    judge = None
    llm = cfg.get("context.llm")
    if env.get("ANTHROPIC_API_KEY") and str(llm.get("enabled", "auto")).lower() in ("auto", "true"):
        judge = LLMJudge(http, env["ANTHROPIC_API_KEY"], llm["model"])
    if notifier is None:
        token, chat = env.get("TELEGRAM_BOT_TOKEN"), env.get("TELEGRAM_CHAT_ID")
        if dry_run or not (token and chat):
            if not dry_run:
                missing = [k for k in ("TELEGRAM_BOT_TOKEN", "TELEGRAM_CHAT_ID") if not env.get(k)]
                log.warning("الأسرار المفقودة: %s -> وضع تجريبي (الرسائل تُطبع فقط). أضفها في Settings > Secrets and "
                            "variables > Actions > Repository secrets بنفس الاسم تماماً", ", ".join(missing))
            notifier = ConsoleNotifier()
        else:
            notifier = Telegram(http, token, chat)
        if token and ":" not in token:
            log.warning("TELEGRAM_BOT_TOKEN شكله غير صحيح (التوكن الصحيح يحوي نقطتين :)")
    return Services(cg=make_market_provider(cfg, http),
                    llama=DefiLlama(http), dex=DexScreener(http),
                    ex=Exchanges(http, cfg.get("live.exchanges")) if cfg.get("live.enabled") else None,
                    xfer=Transfers(eth, Blockscout(http), RpcTransfers(http, {c: _clean_secret(os.environ.get(f"RPC_URL_{c.upper()}")) for c in RPC_URLS})), eth=eth, sol=sol, news=News(http), judge=judge,
                    notifier=notifier, know=Knowledge.load(), macro=Macro(http, env.get("GH_TOKEN")), http=http,
                    db=RadarDB(":memory:" if dry_run else (_clean_secret(os.environ.get("RADAR_DB")) or str(cfg.get("db.path")))))


def capabilities(cfg, svc) -> list:
    env = cfg.env
    return [("أسعار لحظية (بورصات)", bool(svc.ex)), ("Etherscan", bool(svc.eth)), ("Blockscout (مجاني)", True),
            ("Helius/Solana", bool(svc.sol) and bool(env.get("SOLANA_RPC_URL"))), ("أخبار RSS", bool(svc.news)),
            ("مراجعة LLM", bool(svc.judge)), ("تيليجرام (إرسال حقيقي)", isinstance(svc.notifier, Telegram)),
            ("معرفة تاريخية", svc.know.ready),
            ("مصدر السوق", True if getattr(svc.cg, "bulk", False) else bool(env.get("COINGECKO_API_KEY")))]


def should_skip_quiet(cfg, d: dict, now: float, event: str) -> bool:
    """تشغيلة مجدولة هادئة: لا صفقات مفتوحة ولا قطاع ساخن ولا سيولة داخلة => نتخطاها حتى مرور quiet_interval_minutes."""
    qm = float(cfg.get("run.quiet_interval_minutes", 0) or 0)
    m = d["meta"]
    return bool(qm > 0 and event == "schedule" and m.get("quiet") and not d["open"] and now - m.get("last_full", 0) < qm * 60)


def cmd_run(args) -> int:
    cfg = load_config()
    errors, warns = validate_config(cfg)
    for w in warns:
        log.warning("config: %s", w)
    if errors:
        for e in errors:
            log.error("config: %s", e)
        log.error("أوقفت التشغيل: أصلح config.yaml (أو شغّل: python radar.py selftest)")
        return 2
    http = make_http(cfg)
    svc = make_services(cfg, http, dry_run=args.dry_run)
    log.info("القدرات: %s", " | ".join(f"{n} {'✓' if ok else '✗'}" for n, ok in capabilities(cfg, svc)))
    state = State(args.state)
    if not args.dry_run and should_skip_quiet(cfg, state.data, time.time(), os.environ.get("GITHUB_EVENT_NAME", "")):
        log.info("سوق هادئ: تخطّي هذه التشغيلة (التالية بعد %s دقيقة من آخر تشغيلة كاملة)", cfg.get("run.quiet_interval_minutes"))
        if svc.db:
            svc.db.close()
        return 0
    if args.dry_run:
        state.save = lambda: None  # التجريب لا يلوّث الحالة (كان يستهلك فترات الانتظار ويُسكت الرسائل الحقيقية)
        log.info("وضع تجريبي: لن تُرسل رسائل ولن تُحفظ الحالة")
    engine = Engine(cfg, state, svc, dry_run=args.dry_run)
    try:
        s = engine.run()
        log.info("تم: قطاعات=%d | إشارات=%s | تحذيرات=%s | أقرب=%s | حد=%s | أسعار=%s | أخطاء=%d", len(s["sectors"]),
                 s["signals"], s["warnings"], s["near_miss"][:3], s.get("threshold"), s.get("live"), len(s["errors"]))
        engine.write_step_summary()
        if (not args.dry_run and os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
                and isinstance(svc.notifier, Telegram)):  # تشغيل يدوي: نؤكد وصول الرسائل
            nm = s["near_miss"][:3]
            svc.notifier.send(safe_join([
                "✅ <b>تشغيلة يدوية ناجحة</b>", LINE,
                f"قطاعات: {len(s['sectors'])} · إشارات: {len(s['signals'])} · تحذيرات: {len(s['warnings'])} · أخطاء: {len(s['errors'])}",
                ("أقرب المرشحين: " + " · ".join(f"{sym} {sc:.0f}" for sc, sym, _ in nm) + f" (الحد {s.get('threshold')})") if nm
                else "لا مرشحين قريبين الآن (السوق هادئ أو البيانات قيد التجهيز)",
                "الإرسال إلى القناة يعمل ✔"], 3900))
        return 0
    finally:
        state.save()  # نحفظ الحالة حتى لو حدث خطأ متأخر (لا يعمل في الوضع التجريبي)
        if svc.db:
            svc.db.close()


def _print_live(rows: list) -> int:
    icon = {"ok": "✅", "warn": "⚠️ ", "fail": "❌", "info": "ℹ️ "}
    for status, name, detail in rows:
        print(f"  {icon[status]} {name}" + (f" — {detail}" if detail else ""))
    return sum(1 for r in rows if r[0] == "fail")


def cmd_check(args) -> int:
    cfg = load_config()
    http = make_http(cfg)
    print("— فحص الاتصال بالمزوّدين —")
    fails = _print_live(run_live_checks(cfg, http))
    svc = make_services(cfg, http, dry_run=True)
    if getattr(svc.cg, "bulk", False):
        u = estimate_paprika_usage(cfg)
        print(f"— حساب CoinPaprika (مجاني بلا مفتاح): ~{u['per_month']} طلب/شهر من {u['limit']} → {'آمن ✅' if u['ok'] else '⚠️'}")
        print("— عضوية القطاعات (الوسوم المطابقة وعدد العملات) —")
        eng, snap, mem = _bulk_context(cfg, svc)
        byid = {c.id: c for c in snap}
        empty = 0
        for k in cfg.sectors:
            n = len(eng._group_coins(mem["sectors"].get(k, []), byid))
            empty += n < 6
            print(f"  {'✅' if n >= 6 else '⚠️ '} {k:12s} {n:3d} عملة  وسوم: {', '.join(mem['tags'].get(k, [])[:4]) or '—'}")
        if empty:
            print(f"  ⚠️ {empty} قطاع بأقل من 6 عملات سيُتجاهل. عدّل كلمات tags/llama في config.yaml لهذه القطاعات.")
    else:
        for lv in (True, False):
            u = estimate_cg_usage(cfg, lv)
            print(f"— حساب CoinGecko ({'مع' if lv else 'بدون'} الطبقة اللحظية): ~{u['per_month']} طلب/شهر "
                  f"مقابل ميزانيتك {int(u['budget'])} والحد المجاني {u['limit']} → {'آمن ✅' if u['ok'] else 'يتجاوز؛ سيعمل من الكاش ⚠️'}")
    return 1 if fails else 0


def cmd_selftest(args) -> int:
    print("═══ التحقق الذاتي من الكود (بيانات اصطناعية، بلا إنترنت) ═══")
    cfg = load_config()
    errors, warns = validate_config(cfg)
    for w in warns:
        print(f"  ⚠️  {w}")
    for e in errors:
        print(f"  ❌ {e}")
    passed, failed = run_offline_selftest(verbose=True)
    total = passed + len(failed)
    print(f"\nالنتيجة: {passed}/{total} فحص ناجح" + ("  ✅ الكود سليم" if not failed and not errors else "  ❌ يوجد خلل"))
    code = 1 if (failed or errors) else 0
    u = estimate_paprika_usage(cfg)
    print(f"  📊 CoinPaprika (المصدر المجاني بلا مفتاح): ~{u['per_month']} طلب/شهر من {u['limit']} → {'آمن ✅' if u['ok'] else '⚠️'}")
    for lv in (True, False):
        u = estimate_cg_usage(cfg, lv)
        print(f"  📊 CoinGecko (إن أضفت مفتاحاً، {'مع' if lv else 'بدون'} الطبقة اللحظية): ~{u['per_month']} طلب/شهر | ميزانيتك "
              f"{int(u['budget'])} | الحد المجاني {u['limit']} → {'آمن ✅' if u['ok'] else 'سيعمل من الكاش ⚠️'}")
    if not args.offline:
        print("\n═══ فحوص الاتصال الحي (معلوماتية) ═══")
        fails = _print_live(run_live_checks(cfg, make_http(cfg)))
        if fails and args.strict:
            code = 1
        print("\nملاحظة: ❌ هنا تعني مزوّداً/سراً غير جاهز، وليس خللاً في الكود." if fails else "\nكل المزوّدين المطلوبين يعملون ✅")
    return code


def cmd_test_telegram(args) -> int:
    cfg = load_config()
    tok, chat = cfg.env.get("TELEGRAM_BOT_TOKEN"), cfg.env.get("TELEGRAM_CHAT_ID")
    if not (tok and chat):
        print("أضف TELEGRAM_BOT_TOKEN و TELEGRAM_CHAT_ID أولاً (Repository secrets)")
        return 1
    tg = Telegram(make_http(cfg), tok, chat)
    ok = tg.send("✅ <b>رادار السيولة</b> — اختبار الاتصال ناجح\nالرسائل التالية أمثلة لشكل التنبيهات (ليست إشارات حقيقية).")
    if ok:
        coin = Coin("demo", "DEMO", "Demo Token", 1.2345, 5e7, 3e6, 0.8, -1.2, 3.0, xvol=3.2e6, live=True)
        cand = Candidate(coin=coin, kinds={"whale", "waterfall", "sector"}, sectors=["مثال · RWA"],
                         meta={"url": "https://www.coingecko.com", "dex": {"liq": 6e5, "buys_h1": 70, "sells_h1": 20}},
                         features={"whale": 0.8, "stable": 0.5, "dex": 0.7, "attention": 0.6, "vol": 0.7},
                         reasons=[(0, "🐋 DWF Labs (مشتريات معلنة): تجميع $320K"),
                                  (2, "🌊 شلال Solana: SOL +9.0% (24س) ← DEMO لم تتحرك بعد (-1.2%)"),
                                  (3, "🔥 قطاع RWA ساخن +6.5% (اتساع 78%) والعملة متأخرة -1.2%"),
                                  (6, "🟢 ضغط شراء على DEX: 70 شراء / 20 بيع (1س)")])
        p = coin.price
        t = [{"k": 1, "price": p * 1.06, "pct": 6.0, "basis": "مقاومة 7 أيام (لُمست 2×)"},
             {"k": 2, "price": p * 1.17, "pct": 17.0, "basis": "سدّ فجوة القطاع/الشبكة"},
             {"k": 3, "price": p * 1.46, "pct": 46.0, "basis": "امتصاص تدفق ≈$320K لأوامر البيع"}]
        plan = {"targets": t, "stop": p * 0.94, "stop_pct": 6.0, "stop_basis": "تحت دعم 7 أيام", "rr": [1.0, 2.8, 7.7],
                "walls_up": [{"price": p * 1.07, "usd": 180000.0, "dist_pct": 7.0}],
                "walls_dn": [{"price": p * 0.96, "usd": 90000.0, "dist_pct": -4.0}], "ceiling": None,
                "flow_usd": 320000.0, "has_book": True}
        tz = cfg.get("run.timezone")
        sample = {"xratio": 2.1, "state": "SEEDING", "glob": {"score": 68.0, "state": "ENTERING"},
                  "attrib": {"pos": [("سخونة القطاع", 15.0), ("فجوة اللحاق", 12.0), ("الحيتان", 9.0)], "neg": [("تمويل محموم", -4.0)]},
                  "whale_score": {"score": 82.0, "wallets": 2, "usd": 320000.0}, "quality": {"score": 74.0, "notes": []}}
        tg.send(format_signal_compact(cand, 74.0, plan, tz, sample))
        tg.send(format_warning("DEMO", "dump", ["محفظة DWF Labs أودعت $410K من DEMO في منصة مركزية",
                                                "إيداع الحيتان في المنصات غالباً يسبق البيع"], True, tz))
    print("تم الإرسال" if ok else "فشل الإرسال: تحقق من التوكن والـ chat id (وأرسل /start للبوت أو أضف البوت مشرفاً في القناة)")
    return 0 if ok else 1


def _bulk_context(cfg, svc):
    """لقطة السوق وعضوية القطاعات في الوضع المجاني (للفحص والاختبار الرجعي)."""
    import tempfile
    st = State(os.path.join(tempfile.mkdtemp(), "radar_tmp.json"))
    eng = Engine(cfg, st, svc)
    eng._reset()
    now = time.time()
    eng.att, eng.budget = Attention(st.data, cfg, now), Budget(st.data, cfg, now, monthly=1e9)
    eng.protocols = eng._protocols(now)
    snap = eng._snapshot(now)
    mem = eng._membership(snap, now) if snap else {"sectors": {}, "eco": {}, "tags": {}}
    return eng, snap, mem


class _BulkAdapter:
    """يحاكي markets() الخاصة بـ CoinGecko فوق لقطة CoinPaprika (يستخدمه الاختبار الرجعي)."""

    def __init__(self, cfg, eng, snap, mem):
        self.cfg, self.eng, self.mem = cfg, eng, mem
        self.byid = {c.id: c for c in snap}
        self.best: dict = {}
        for c in snap:
            if c.symbol not in self.best or c.mcap > self.best[c.symbol].mcap:
                self.best[c.symbol] = c

    def markets(self, category=None, ids=None, per_page=60, sparkline=False):
        if category:
            for key, sc in self.cfg.sectors.items():
                if sc.get("category") == category:
                    return self.eng._group_coins(self.mem["sectors"].get(key, []), self.byid)[:per_page]
            for key, e in self.cfg.ecosystems.items():
                if e.get("category") == category:
                    return self.eng._group_coins(self.mem["eco"].get(key, []), self.byid)[:per_page]
            return []
        out = []
        for e in self.cfg.ecosystems.values():
            c = self.best.get(str(e.get("symbol") or "").upper())
            if c and e.get("native") in (ids or []):
                out.append(Coin(id=e["native"], symbol=c.symbol, name=c.name, price=c.price, mcap=c.mcap, volume=c.volume))
        return out


def cmd_backtest(args) -> int:
    cfg = load_config()
    http = make_http(cfg)
    svc = make_services(cfg, http, dry_run=True)
    if not svc.ex:
        print("❌ live.enabled=false: الاختبار الرجعي يحتاج البورصات العامة")
        return 1
    print("═══ الاختبار الرجعي: بناء معرفة الارتباط وانتقال السيولة ═══")
    provider = svc.cg
    if getattr(provider, "bulk", False):
        eng, snap, mem = _bulk_context(cfg, svc)
        if not snap:
            print("❌ تعذّر جلب لقطة السوق من CoinPaprika")
            return 1
        provider = _BulkAdapter(cfg, eng, snap, mem)
    know = run_backtest(cfg, provider, svc.ex)
    if not know:
        return 1
    Path(args.out).write_text(json.dumps(know, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    bt = know["backtest"]
    print(f"\n✅ حُفظت المعرفة في {args.out}: {len(know['relations'])} عملة، {know['hours']} ساعة")
    print(f"حالات محاكاة قاعدة التدوير: {bt['n_events']} | نسبة النجاح: {bt['win_rate']} | التوقع (R): {bt['expectancy_R']}")
    if bt.get("tuned"):
        print(f"العتبات المضبوطة: {bt['tuned']} | الصعود التاريخي: {bt.get('mfe_q')}")
    else:
        print("⚠️ لم يُثبت الاختبار ميزة إحصائية موجبة؛ أُبقيت عتباتك كما هي (هذه نتيجة صادقة وليست عطلاً)")
    for k, v in list(know.get("lead_lag", {}).items())[:8]:
        print(f"  {k} يقود: " + "، ".join(f"{r['to']} (~{r['lag_h']}س، إصابة {r['hit'] * 100:.0f}%، n={r['n']})" for r in v[:3]))
    if not know.get("lead_lag"):
        for k, v in list(know["sector_flow"].items())[:6]:
            if v:
                print(f"  بعد {k} غالباً: " + "، ".join(f"{r['to']} (~{r['lag_h']}س)" for r in v))
    return 0


def safe_sql(q: str) -> bool:
    """يسمح باستعلامات القراءة فقط (SELECT/WITH) وبعبارة واحدة."""
    t = q.strip().rstrip(";").strip()
    return bool(re.match(r"(?is)^(select|with)\b", t)) and ";" not in t and not re.search(r"(?i)\b(attach|pragma|insert|update|delete|drop|alter|create|replace|vacuum)\b", t)


def cmd_sql(args) -> int:
    """python radar.py sql "SELECT symbol, ret FROM trades ORDER BY id DESC LIMIT 10" — قراءة فقط."""
    cfg = load_config()
    path = _clean_secret(os.environ.get("RADAR_DB")) or str(cfg.get("db.path"))
    if not safe_sql(args.query):
        print("❌ مسموح فقط باستعلام SELECT واحد (قراءة فقط)")
        return 2
    if not Path(path).exists():
        print(f"❌ لا توجد قاعدة بيانات بعد: {path}")
        return 1
    con = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    con.row_factory = sqlite3.Row
    rows = con.execute(args.query).fetchall()
    for r in rows[: args.limit]:
        print(" | ".join(str(x) for x in tuple(r)))
    print(f"-- {min(len(rows), args.limit)}/{len(rows)} صف")
    return 0


def cmd_quant(args) -> int:
    cfg = load_config()
    path = _clean_secret(os.environ.get("RADAR_DB")) or str(cfg.get("db.path"))
    if not Path(path).exists():
        print(f"❌ لا توجد قاعدة بيانات بعد: {path} (شغّل run أولاً)")
        return 1
    db = RadarDB(path)
    q = Quant(db, cfg)
    q.refresh(time.time())
    msg = format_quant_report(q.report(), cfg.get("run.timezone"))
    print(html.unescape(re.sub(r"<[^>]+>", "", msg)))
    if args.send:
        tok, chat = cfg.env.get("TELEGRAM_BOT_TOKEN"), cfg.env.get("TELEGRAM_CHAT_ID")
        print("📨 أُرسل" if tok and chat and Telegram(make_http(cfg), tok, chat).send(msg) else "⚠️ تعذّر الإرسال")
    return 0


def cmd_stats(args) -> int:
    cfg = load_config()
    st = State(args.state)
    brain = Brain(cfg, st.data)
    wr, n = brain.win_rate()
    print(f"تشغيلات: {st.data['meta']['runs']} | صفقات مفتوحة: {len(st.data['open'])} | مُقيَّمة: {n}")
    if wr is not None:
        print(f"نسبة النجاح العامة: {wr * 100:.1f}%")
        for kind in ("whale", "bridge", "waterfall", "sector"):
            w, k = brain.win_rate(kind)
            if k:
                print(f"  {kind:10s} {w * 100:5.1f}%  ({k})")
    print(f"وزن النموذج المتعلَّم α = {brain.alpha():.2f} | الحد الأدنى الحالي = {brain.threshold():.1f}")
    print("أوزان النموذج:", {k: round(v, 2) for k, v in brain.m["theta"].items()})
    print(f"محافظ مكتشفة تلقائياً: {len(st.data.get('discovery', {}))} | استهلاك CoinGecko: {st.data['cg']['used']}")
    return 0


SECRET_RULES = [
    ("TELEGRAM_BOT_TOKEN", True, r"\d{6,}:[A-Za-z0-9_-]{30,}", "التوكن من @BotFather ويحوي نقطتين"),
    ("TELEGRAM_CHAT_ID", True, r"-?\d{5,}|@[A-Za-z0-9_]{4,}", "رقم المحادثة (للقنوات يبدأ غالباً بـ -100)"),
    ("COINGECKO_API_KEY", False, r"CG-[A-Za-z0-9]{10,}", "اختياري؛ يبدأ بـ CG-"),
    ("ETHERSCAN_API_KEY", False, r"[A-Za-z0-9]{28,40}", "اختياري؛ 32-34 حرفاً"),
    ("SOLANA_RPC_URL", False, r"https?://\S+", "اختياري؛ رابط Helius كامل https://mainnet.helius-rpc.com/?api-key=..."),
    ("ANTHROPIC_API_KEY", False, r"sk-ant-\S+", "اختياري (مدفوع)"),
]
WHERE = "أضفه في Settings ▸ Secrets and variables ▸ Actions ▸ تبويب Secrets ▸ New repository secret (وليس Variables ولا Environments) بنفس الاسم تماماً"


def secret_rows(env: dict) -> list:
    """فحص وجود وشكل كل سر دون كشف قيمته."""
    rows = []
    for name, required, pat, hint in SECRET_RULES:
        v = env.get(name)
        if not v:
            rows.append(("fail", f"سر {name}", f"غير موجود في بيئة التشغيل. {hint}. {WHERE}") if required
                        else ("info", f"سر {name}", f"غير مفعّل (اختياري). {hint}"))
            continue
        shown = urlparse(v).netloc if name == "SOLANA_RPC_URL" else (f"{v[:3]}…{v[-2:]}" if len(v) > 10 else "***")
        ok = bool(re.fullmatch(pat, v))
        rows.append(("ok" if ok else "fail", f"سر {name}", f"{shown} ({len(v)} حرفاً)" if ok else f"موجود لكن شكله غير صحيح ({shown}). {hint}"))
    return rows


def telegram_diag(http, token: str, chat: str) -> list:
    rows = []
    base = f"https://api.telegram.org/bot{token}"
    me = http.get_json(base + "/getMe", retries=2, quiet=True)
    if not (isinstance(me, dict) and me.get("ok")):
        return [("fail", "تيليجرام: التوكن", "مرفوض من تيليجرام (توكن خاطئ أو ملغى). أنشئ توكناً جديداً من @BotFather")]
    uname = (me.get("result") or {}).get("username", "?")
    rows.append(("ok", "تيليجرام: التوكن", f"البوت @{uname}"))
    ch = http.get_json(base + "/getChat", params={"chat_id": chat}, retries=2, quiet=True)
    if not (isinstance(ch, dict) and ch.get("ok")):
        rows.append(("fail", "تيليجرام: chat id", "تعذّر الوصول للمحادثة. للمحادثة الخاصة: أرسل /start للبوت. للقناة: أضف البوت مشرفاً "
                                                   "وتأكد أن المعرّف يبدأ بـ -100"))
        return rows
    info = ch["result"]
    kind = info.get("type")
    rows.append(("ok", "تيليجرام: chat id", f"{kind}: {info.get('title') or info.get('username') or info.get('first_name') or ''}"))
    if kind in ("channel", "supergroup", "group"):
        bid = (me.get("result") or {}).get("id")
        mem = http.get_json(base + "/getChatMember", params={"chat_id": chat, "user_id": bid}, retries=2, quiet=True)
        res = (mem or {}).get("result") if isinstance(mem, dict) else None
        if res and res.get("status") in ("administrator", "creator"):
            if kind == "channel" and res.get("can_post_messages") is False:
                rows.append(("fail", "تيليجرام: صلاحية النشر", "البوت مشرف لكن بلا صلاحية «نشر الرسائل». فعّلها له في القناة"))
            else:
                rows.append(("ok", "تيليجرام: صلاحية البوت", "مشرف"))
        else:
            rows.append(("fail", "تيليجرام: صلاحية البوت", "البوت ليس مشرفاً في القناة/المجموعة. أضفه مشرفاً"))
    return rows


def doctor_checks(cfg, http) -> list:
    """فحص شامل: الأسرار + صحة كل مفتاح فعلياً + المزوّدين + المحافظ."""
    env = cfg.env
    rows = secret_rows(env)
    if env.get("TELEGRAM_BOT_TOKEN") and env.get("TELEGRAM_CHAT_ID"):
        rows += telegram_diag(http, env["TELEGRAM_BOT_TOKEN"], env["TELEGRAM_CHAT_ID"])
    if env.get("ETHERSCAN_API_KEY"):
        ok, msg = Etherscan(http, env["ETHERSCAN_API_KEY"]).check()
        rows.append(("ok" if ok else "fail", "Etherscan: المفتاح", msg if ok else f"مرفوض: {msg}"))
        eth = Etherscan(http, env["ETHERSCAN_API_KEY"])
        t = eth.token_transfers(1, address="0x28c6c06298d514db089934071355e5743bf21d60", offset=1)
        rows.append(("ok" if t is not None else "warn", "Etherscan: تحويلات إيثريوم", "تعمل" if t is not None else "لم تُرجع بيانات (حد المعدل؟)"))
    if env.get("SOLANA_RPC_URL"):
        sol = SolanaRPC(http, env["SOLANA_RPC_URL"])
        ok, msg = sol.health()
        rows.append(("ok" if ok else "fail", "Helius/Solana: الاتصال", msg))
        if ok:
            wal = next((w for w in cfg.whales.get("wallets") or [] if str(w.get("chain")).lower() == "solana"), None)
            if wal:
                bal = sol.token_balances(str(wal["address"]))
                rows.append(("ok" if bal is not None else "fail", "Helius/Solana: قراءة محفظة",
                             f"{len(bal)} توكن" if bal is not None else "فشل getTokenAccountsByOwner (الخطة/المفتاح؟)"))
    svc = make_services(cfg, http, dry_run=True)
    wallets = [w for w in cfg.whales.get("wallets") or [] if valid_wallet(w)]
    wb = WhaleBot(cfg, svc.xfer, svc.sol, svc.dex, default_state())
    wb.wallets = wallets[:25]
    wb.scan_wallets(time.time())
    why = ""
    if wb.failed:
        chains = sorted({f.split("@")[-1] for f in wb.failed if "@" in f})
        why = " | ".join(f"{c}: {svc.xfer.why(c)}" for c in chains if c != "solana")
    rows.append(("ok" if wb.checked and not wb.failed else ("warn" if wb.checked else "fail"), "محافظ الحيتان",
                 f"{wb.checked} فُحصت" + (f" · تعذّر: {', '.join(wb.failed[:6])}" if wb.failed else "") + (f" ← السبب: {why}" if why else "")
                 + (" ← الحل: عطّل المحفظة في config.yaml أو أضف سر RPC_URL_BASE (انظر README)" if wb.failed else "")))
    return rows


def verdict(rows: list) -> tuple:
    n = {"ok": 0, "warn": 0, "fail": 0, "info": 0}
    for r in rows:
        n[r[0]] += 1
    return n


def cmd_doctor(args) -> int:
    """الفحص الشامل: إعدادات، أسرار، مفاتيح، مزوّدون، 35 فحصاً ذاتياً، ثم تشغيلة تجريبية كاملة، وتقرير لتيليجرام."""
    import tempfile
    t0 = time.time()
    cfg = load_config()
    http = make_http(cfg)
    rows: list = []
    errors, warns = validate_config(cfg)
    rows += [("fail", "config.yaml", e) for e in errors] + [("warn", "config.yaml", w) for w in warns]
    if not errors:
        rows.append(("ok", "config.yaml", f"{len(cfg.sectors)} قطاعاً · {len(cfg.ecosystems)} نظاماً · {len(cfg.whales.get('wallets') or [])} محفظة"))
    print("═══ 1) الأسرار والمفاتيح والمزوّدون ═══")
    live = doctor_checks(cfg, http)
    rows += live
    _print_live(live)
    print("\n═══ 2) التحقق الذاتي من الكود (بيانات اصطناعية) ═══")
    passed, failed = run_offline_selftest(verbose=False)
    rows.append(("ok" if not failed else "fail", "الفحوص الذاتية", f"{passed}/{passed + len(failed)} ناجحة" + ("" if not failed else " — فاشل: " + ", ".join(n for n, _ in failed))))
    print(f"  {passed}/{passed + len(failed)} فحص ناجح")
    print("\n═══ 3) تشغيلة تجريبية كاملة (بلا أي أثر على حالتك) ═══")

    class Cap:
        def __init__(self):
            self.sent: list = []

        def send(self, text):
            self.sent.append(text)
            return True

    cfg.settings["run"]["time_budget_sec"] = 240
    cfg.settings["live"]["klines_per_run"] = min(int(cfg.get("live.klines_per_run")), 25)
    cap = Cap()
    svc = make_services(cfg, http, dry_run=True, notifier=cap)
    log.info("القدرات: %s", " | ".join(f"{n} {'✓' if ok else '✗'}" for n, ok in capabilities(cfg, svc)))
    st = State(os.path.join(tempfile.mkdtemp(), "doctor.json"))
    s: dict = {}
    try:
        s = Engine(cfg, st, svc, dry_run=True).run()
        n_sec = len(s["sectors"])
        rows.append(("ok" if n_sec >= 5 else ("warn" if n_sec else "fail"), "تشغيلة تجريبية",
                     f"{n_sec} قطاعاً حُمّلت · أسعار لحظية: {s.get('live') or 'لا'} · إشارات {len(s['signals'])} · أخطاء داخلية {len(s['errors'])}"))
        for e in s["errors"][:5]:
            rows.append(("fail", "خطأ داخلي", e[:200]))
        if svc.db:
            cn = svc.db.counts()
            rows.append(("ok", "قاعدة SQL", f"{cn['sector_scans']} مسح قطاع · {cn['observations']} ملاحظة تعلّم · {cn['runs']} تشغيلة"))
        if s["near_miss"]:
            rows.append(("ok", "أقرب المرشحين", " · ".join(f"{sym} {sc:.0f}" for sc, sym, _ in s["near_miss"][:4]) + f" (الحد {s.get('threshold')})"))
    except Exception as exc:  # الفحص يجب ألا ينهار أبداً
        rows.append(("fail", "تشغيلة تجريبية", f"{exc.__class__.__name__}: {exc}"))
    print("\n═══ النتيجة ═══")
    n = verdict(rows)
    for status, name, detail in rows:
        if status in ("warn", "fail"):
            print(f"  {'❌' if status == 'fail' else '⚠️ '} {name}: {detail}")
    ok_all = n["fail"] == 0
    print(f"\n  ✅ {n['ok']}   ⚠️ {n['warn']}   ❌ {n['fail']}   ·  {time.time() - t0:.0f} ثانية")
    print("  " + ("كل شيء جاهز ✅" if ok_all else "يوجد ما يجب إصلاحه ❌ (التفاصيل أعلاه)"))
    # تقرير تيليجرام + ملخص GitHub
    token, chat = cfg.env.get("TELEGRAM_BOT_TOKEN"), cfg.env.get("TELEGRAM_CHAT_ID")
    lines = ["🩺 <b>تقرير فحص الرادار</b>", LINE, f"✅ {n['ok']}   ⚠️ {n['warn']}   ❌ {n['fail']}"]
    for status, name, detail in rows:
        if status in ("warn", "fail"):
            lines.append(f"{'❌' if status == 'fail' else '⚠️'} <b>{html.escape(name)}</b>: {html.escape(detail[:140])}")
    opt = [name.replace("سر ", "") for status, name, _ in rows if status == "info"]
    if opt:
        lines.append("ℹ️ اختياري غير مفعّل: " + html.escape(", ".join(opt)))
    lines.append("\n" + ("🟢 جاهز للعمل" if ok_all else "🔴 أصلح البنود ❌ ثم أعد الفحص"))
    if cap.sent:
        lines.append(f"(التشغيلة التجريبية ولّدت {len(cap.sent)} رسالة محجوزة لم تُرسل)")
    if token and chat:
        sent = Telegram(http, token, chat).send(safe_join(lines, 3900))
        print("  " + ("📨 أُرسل التقرير إلى تيليجرام" if sent else "⚠️ تعذّر إرسال التقرير إلى تيليجرام (راجع بنود تيليجرام أعلاه)"))
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        try:
            with open(path, "a", encoding="utf-8") as f:
                f.write("### 🩺 تقرير الفحص الشامل\n\n| الحالة | البند | التفاصيل |\n|---|---|---|\n")
                for status, name, detail in rows:
                    f.write(f"| {({'ok': '✅', 'warn': '⚠️', 'info': 'ℹ️'}).get(status, '❌')} | {name} | {detail[:200].replace('|', '/')} |\n")
        except OSError:
            pass
    return 0 if ok_all else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="radar", description="رادار شلال السيولة للكريبتو")
    ap.add_argument("--state", default=DEFAULT_STATE)
    sub = ap.add_subparsers(dest="cmd")
    r = sub.add_parser("run", help="تشغيلة واحدة (تستخدمها GitHub Actions)")
    r.add_argument("--dry-run", action="store_true", help="بدون إرسال تيليجرام")
    sub.add_parser("check", help="فحص الاتصال وحساب ميزانية CoinGecko")
    s = sub.add_parser("selftest", help="التحقق الذاتي من الكود + فحص المزوّدين")
    s.add_argument("--offline", action="store_true", help="بدون فحوص الإنترنت")
    s.add_argument("--strict", action="store_true", help="اعتبر فشل المزوّدين فشلاً")
    sub.add_parser("test-telegram", help="إرسال رسائل اختبار بشكل التنبيهات")
    b = sub.add_parser("backtest", help="الاختبار الرجعي وحفظ knowledge.json")
    b.add_argument("--out", default=str(KNOWLEDGE_PATH))
    sub.add_parser("stats", help="إحصائيات التعلّم الذاتي")
    qa = sub.add_parser("quant", help="تقرير المحرك الكمي: ما تعلّمه الرادار من ملاحظاته وصفقاته")
    qa.add_argument("--send", action="store_true", help="أرسل التقرير إلى تيليجرام")
    sq = sub.add_parser("sql", help="استعلام SELECT على قاعدة البيانات (قراءة فقط)")
    sq.add_argument("query")
    sq.add_argument("--limit", type=int, default=50)
    sub.add_parser("doctor", help="الفحص الشامل: الأسرار والمفاتيح والمزوّدون والكود وتشغيلة تجريبية + تقرير تيليجرام")
    args = ap.parse_args(argv)
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s", stream=sys.stdout)
    cmd = args.cmd or "run"
    if cmd == "run" and not hasattr(args, "dry_run"):
        args.dry_run = False
    handlers = {"run": cmd_run, "check": cmd_check, "selftest": cmd_selftest, "test-telegram": cmd_test_telegram,
                "backtest": cmd_backtest, "stats": cmd_stats, "doctor": cmd_doctor, "quant": cmd_quant, "sql": cmd_sql}
    return handlers[cmd](args)


if __name__ == "__main__":
    sys.exit(main())
