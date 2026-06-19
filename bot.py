import sys, os, asyncio, logging, copy, json, math, random
import tempfile, time, uuid, base64, hashlib, requests
from pathlib import Path
from threading import RLock
from typing import Any, Callable, Dict, TypeVar, Iterable
from datetime import datetime, timedelta
from dataclasses import dataclass
from PIL import Image, ImageDraw, ImageFilter, ImageFont
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, WebAppInfo
from telegram.ext import (
    Application, CommandHandler, CallbackQueryHandler,
    MessageHandler, ConversationHandler, ContextTypes, filters
)
from config import (
    BOT_TOKEN, ADMIN_IDS, PUBLIC_CHANNEL_ID, PRIVATE_CHANNEL_ID,
    SESSION_TIMEOUT_MINUTES, DB_FILE, BOT_USERNAME, VIP_CHANNEL_ID
)

_BASE = os.path.dirname(os.path.abspath(__file__))
os.chdir(_BASE)


# core/db.py



logger = logging.getLogger(__name__)
_lock = RLock()
T = TypeVar("T")

DEFAULT_DB: Dict[str, Any] = {
    "subscriptions": {},
    "tickets": {},
    "education": {},
    "signals": [],
    "users": {},
    "faq": [],
    "contests": [],
    "referralLinks": {},
    "admin_logs": [],
    "pending_payments": {},
    "settings": {
        "price": 0,
        "cardNumber": "",
        "cardHolder": "",
        "discountCodes": {"100": [], "50": [], "30": [], "20": [], "10": []},
        "rewardItems": [
            {"id": 1, "name": "کد تخفیف ۲۰٪ اشتراک", "points": 120, "discountPct": 20},
            {"id": 2, "name": "کد تخفیف ۱۰٪ اشتراک", "points": 60, "discountPct": 10},
            {"id": 3, "name": "بررسی سبک معاملاتی", "points": 30, "discountPct": 0},
        ],
        "levels": [
            {"name": "🥉 برنزی", "minPoints": 0},
            {"name": "🥈 نقره‌ای", "minPoints": 100},
            {"name": "🥇 طلایی", "minPoints": 200},
            {"name": "💎 الماسی", "minPoints": 500},
        ],
    },
}

def _deep_merge(base: dict, incoming: dict) -> dict:
    out = copy.deepcopy(base)
    for key, value in incoming.items():
        if isinstance(value, dict) and isinstance(out.get(key), dict):
            out[key] = _deep_merge(out[key], value)
        else:
            out[key] = value
    return out

def _path() -> Path:
    p = Path(DB_FILE)
    if not p.is_absolute():
        p = Path.cwd() / p
    return p

def load_db() -> dict:
    p = _path()
    if not p.exists():
        db = copy.deepcopy(DEFAULT_DB)
        save_db(db)
        return db
    try:
        with p.open("r", encoding="utf-8") as f:
            raw = json.load(f)
        if not isinstance(raw, dict):
            raise ValueError("Database root must be an object")
        return _deep_merge(DEFAULT_DB, raw)
    except Exception as exc:
        logger.exception("Database read failed: %s", exc)
        backup = p.with_suffix(p.suffix + ".corrupt")
        try:
            os.replace(p, backup)
        except OSError:
            pass
        db = copy.deepcopy(DEFAULT_DB)
        save_db(db)
        return db

def save_db(db: dict) -> None:
    p = _path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(p.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(db, f, ensure_ascii=False, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, p)

def with_db(fn: Callable[[dict], T]) -> T:
    with _lock:
        db = load_db()
        result = fn(db)
        save_db(db)
        return result


# core/audit.py


def add_admin_log(admin_id: int, action: str, details: str = "") -> None:
    def _write(db: dict) -> None:
        logs = db.setdefault("admin_logs", [])
        logs.append({
            "time": datetime.now().isoformat(),
            "admin": int(admin_id),
            "action": action,
            "details": details,
        })
        if len(logs) > 2000:
            del logs[:-1000]
    with_db(_write)


# core/levels.py

def get_level(points: int, db: dict) -> str:
    levels = sorted(
        db.get("settings", {}).get("levels", []),
        key=lambda item: int(item.get("minPoints", 0)),
    )
    current = "بدون سطح"
    for level in levels:
        if points >= int(level.get("minPoints", 0)):
            current = str(level.get("name", current))
    return current


# core/session.py



_sessions: Dict[str, Dict[str, Any]] = {}

SESS_FILE = "sessions.json"

# Derive a 32-byte key from BOT_TOKEN so no extra secret is needed.
def _get_key() -> bytes:
    token = os.getenv("BOT_TOKEN", "")
    return hashlib.sha256(token.encode()).digest()

def _xor_encrypt(data: bytes, key: bytes) -> bytes:
    return bytes(b ^ key[i % len(key)] for i, b in enumerate(data))

def _encrypt(payload: str) -> str:
    raw = payload.encode("utf-8")
    encrypted = _xor_encrypt(raw, _get_key())
    return base64.b64encode(encrypted).decode("ascii")

def _decrypt(token_str: str) -> str:
    encrypted = base64.b64decode(token_str.encode("ascii"))
    raw = _xor_encrypt(encrypted, _get_key())
    return raw.decode("utf-8")

def _load():
    global _sessions
    if os.path.exists(SESS_FILE):
        try:
            with open(SESS_FILE, "r", encoding="utf-8") as f:
                raw = json.load(f)
            # Support both encrypted (dict with "enc" key) and legacy plain formats
            if isinstance(raw, dict) and "enc" in raw:
                decrypted = _decrypt(raw["enc"])
                _sessions = json.loads(decrypted)
            elif isinstance(raw, dict):
                # Legacy plain-text — migrate on next save
                _sessions = raw
            else:
                _sessions = {}
        except Exception:
            _sessions = {}

def _save():
    try:
        payload = json.dumps(_sessions, ensure_ascii=False, default=str)
        encrypted = _encrypt(payload)
        with open(SESS_FILE, "w", encoding="utf-8") as f:
            json.dump({"enc": encrypted}, f)
    except Exception:
        pass

_load()

def get_session(user_id: int) -> dict:
    uid = str(user_id)
    if uid not in _sessions:
        _sessions[uid] = {"step": None, "data": {}, "ts": datetime.now().isoformat()}
    _sessions[uid]["ts"] = datetime.now().isoformat()
    _save()
    return _sessions[uid]

def clear_session(user_id: int) -> None:
    _sessions[str(user_id)] = {"step": None, "data": {}, "ts": datetime.now().isoformat()}
    _save()

def clean_old_sessions() -> int:
    cutoff = datetime.now() - timedelta(minutes=SESSION_TIMEOUT_MINUTES)
    stale = []
    for uid, s in _sessions.items():
        try:
            ts = datetime.fromisoformat(s.get("ts"))
            if ts < cutoff:
                stale.append(uid)
        except Exception:
            stale.append(uid)
    for uid in stale:
        _sessions.pop(uid, None)
    _save()
    return len(stale)


# modules/rewards.py


def add_reward(db: dict, name: str, points: int, discount_pct: int) -> dict:
    reward = {
        "id": int(time.time() * 1000),
        "name": name.strip(),
        "points": int(points),
        "discountPct": int(discount_pct),
    }
    db["settings"].setdefault("rewardItems", []).append(reward)
    return reward

def edit_reward(db: dict, reward_id: int, name: str, points: int, discount_pct: int) -> bool:
    for reward in db["settings"].setdefault("rewardItems", []):
        if int(reward.get("id", -1)) == int(reward_id):
            reward.update({
                "name": name.strip(),
                "points": int(points),
                "discountPct": int(discount_pct),
            })
            return True
    return False

def delete_reward(db: dict, reward_id: int) -> bool:
    items = db["settings"].setdefault("rewardItems", [])
    before = len(items)
    db["settings"]["rewardItems"] = [
        item for item in items if int(item.get("id", -1)) != int(reward_id)
    ]
    return len(db["settings"]["rewardItems"]) < before


# modules/calculator.py


@dataclass(frozen=True)
class InstrumentSpec:
    symbol: str
    contract_size: float
    min_lot: float = 0.01
    lot_step: float = 0.01
    max_lot: float = 100.0

PRESETS: Dict[str, InstrumentSpec] = {
    "XAUUSD": InstrumentSpec("XAUUSD", 100.0),
    "GOLD": InstrumentSpec("XAUUSD", 100.0),
    "XAGUSD": InstrumentSpec("XAGUSD", 5000.0),
    "SILVER": InstrumentSpec("XAGUSD", 5000.0),
}

def normalize_symbol(symbol: str) -> str:
    return "".join(ch for ch in symbol.upper().strip() if ch.isalnum())

def infer_spec(symbol: str) -> InstrumentSpec:
    symbol = normalize_symbol(symbol)
    if symbol in PRESETS:
        return PRESETS[symbol]
    if len(symbol) == 6 and symbol.isalpha():
        return InstrumentSpec(symbol, 100000.0)
    raise ValueError("نماد پشتیبانی نمی‌شود؛ برای CFD خاص باید اندازه قرارداد بروکر مشخص شود.")

def quote_to_usd_rate(symbol: str, current_price: float, cross_rate: float | None = None) -> float:
    symbol = normalize_symbol(symbol)
    if symbol in {"XAUUSD", "GOLD", "XAGUSD", "SILVER"}:
        return 1.0
    if len(symbol) != 6:
        raise ValueError("ساختار نماد نامعتبر است.")
    base, quote = symbol[:3], symbol[3:]
    if quote == "USD":
        return 1.0
    if base == "USD":
        if current_price <= 0:
            raise ValueError("قیمت فعلی باید مثبت باشد.")
        return 1.0 / current_price
    if cross_rate is None or cross_rate <= 0:
        raise ValueError("برای کراس‌ها نرخ تبدیل ارز مظنه به USD لازم است.")
    return cross_rate

def _floor_to_step(value: float, step: float) -> float:
    units = int(value / step)
    return round(units * step, 8)

def calculate_position_size(
    symbol: str,
    balance_usd: float,
    risk_percent: float,
    entry_price: float,
    stop_price: float,
    current_price: float,
    cross_rate: float | None = None,
    contract_size: float | None = None,
    min_lot: float = 0.01,
    lot_step: float = 0.01,
    max_lot: float = 100.0,
) -> dict:
    if balance_usd <= 0:
        raise ValueError("موجودی باید بیشتر از صفر باشد.")
    if not 0 < risk_percent <= 100:
        raise ValueError("ریسک باید بین صفر و ۱۰۰ باشد.")
    distance = abs(entry_price - stop_price)
    if distance <= 0:
        raise ValueError("فاصله ورود و حد ضرر باید بیشتر از صفر باشد.")

    spec = infer_spec(symbol)
    size = float(contract_size or spec.contract_size)
    q2usd = quote_to_usd_rate(spec.symbol, current_price, cross_rate)
    risk_amount = balance_usd * risk_percent / 100.0
    loss_per_lot = distance * size * q2usd
    if loss_per_lot <= 0:
        raise ValueError("زیان هر لات قابل محاسبه نیست.")

    raw_lot = risk_amount / loss_per_lot
    lot = _floor_to_step(raw_lot, lot_step)
    lot = min(lot, max_lot)
    below_minimum = lot < min_lot
    effective_lot = 0.0 if below_minimum else lot

    return {
        "symbol": spec.symbol,
        "risk_amount": risk_amount,
        "distance": distance,
        "contract_size": size,
        "quote_to_usd": q2usd,
        "loss_per_lot": loss_per_lot,
        "raw_lot": raw_lot,
        "lot": effective_lot,
        "below_minimum": below_minimum,
        "min_lot": min_lot,
        "lot_step": lot_step,
    }


# modules/contest.py



def get_active_contest(db: dict):
    return next((c for c in db.get("contests", []) if c.get("active")), None)


def start_contest(db: dict, symbol: str, duration_minutes: int = 1440,
                  question: str = "", photo_file_id: str | None = None) -> dict:
    if get_active_contest(db):
        raise ValueError("یک مسابقه فعال وجود دارد.")
    now = datetime.now()
    contest = {
        "id": f"c_{int(now.timestamp() * 1000)}",
        "symbol": symbol.upper().strip(),
        "active": True,
        "created_at": now.isoformat(),
        "ends_at": (now + timedelta(minutes=duration_minutes)).isoformat(),
        "participants": {},
        "final_price": None,
        "results": [],
        "question": (question or "").strip(),
        "photo_file_id": photo_file_id,
    }
    db.setdefault("contests", []).append(contest)
    return contest


def add_guess(db: dict, user_id: int, guess: float) -> str:
    contest = get_active_contest(db)
    if not contest:
        return "NO_ACTIVE"
    if datetime.fromisoformat(contest["ends_at"]) <= datetime.now():
        return "EXPIRED"
    uid = str(user_id)
    if uid in contest.setdefault("participants", {}):
        return "ALREADY"
    contest["participants"][uid] = {
        "guess": float(guess),
        "submitted_at": datetime.now().isoformat(),
    }
    return "OK"


def end_contest(db: dict, final_price: float) -> tuple[dict | None, list]:
    contest = get_active_contest(db)
    if not contest:
        return None, []

    contest["active"] = False
    contest["final_price"] = float(final_price)
    results = []
    for uid, payload in contest.get("participants", {}).items():
        guess = float(payload["guess"])
        results.append({
            "uid": uid,
            "guess": guess,
            "diff": abs(guess - final_price),
        })

    results.sort(key=lambda row: (row["diff"], row["guess"]))
    points = db.setdefault("user_points", {})
    if results:
        best_diff = results[0]["diff"]
        for index, row in enumerate(results, start=1):
            is_winner = row["diff"] == best_diff
            reward = 5 if is_winner else 0
            if reward:
                points[row["uid"]] = points.get(row["uid"], 0) + reward
            row["rank"] = index
            row["points"] = reward
            row["badge"] = "🥇" if is_winner else ""
    contest["results"] = results
    return contest, results


# modules/vip.py



def set_vip(user_id: str, days: int, invite_link: str = None):
    db = load_db()
    expire = (datetime.utcnow() + timedelta(days=int(days))).isoformat()

    vip_data = db.setdefault("vip_users", {})
    vip_data[str(user_id)] = {
        "expire": expire,
        "invite_link": invite_link
    }
    save_db(db)
    return vip_data[str(user_id)]


def is_vip(user_id: str):
    db = load_db()
    user = db.get("vip_users", {}).get(str(user_id))
    if not user:
        return False

    try:
        expire = datetime.fromisoformat(user["expire"])
        return datetime.utcnow() < expire
    except Exception:
        return False


def get_user(user_id: str):
    db = load_db()
    return db.get("vip_users", {}).get(str(user_id))


def remove_vip(user_id: str):
    db = load_db()
    vip_data = db.get("vip_users", {})
    if str(user_id) in vip_data:
        del vip_data[str(user_id)]
        save_db(db)


# modules/vip_subscription.py

import datetime

PRIVATE_CHANNEL_ID = None  # will use config if needed


def get_active_vips():
    db = load_db()
    return db.get('vip_orders', [])


async def check_expired_vips(bot, private_channel_id):
    db = load_db()
    changed = False
    now = datetime.datetime.utcnow()

    for order in db.get('vip_orders', []):
        if order.get('status') != 'approved':
            continue

        exp = order.get('expires_at')
        if not exp:
            continue

        exp_dt = datetime.datetime.fromisoformat(exp)

        if now > exp_dt:
            try:
                user_id = order.get('user_id')
                if user_id:
                    await bot.ban_chat_member(chat_id=private_channel_id, user_id=user_id)
                    await bot.unban_chat_member(chat_id=private_channel_id, user_id=user_id)
            except Exception:
                pass

            order['status'] = 'expired'
            changed = True

    if changed:
        save_db(db)


async def vip_scheduler(app, private_channel_id):
    while True:
        try:
            await check_expired_vips(app.bot, private_channel_id)
        except Exception:
            pass
        await asyncio.sleep(3600)  # هر 1 ساعت


# modules/signal_image.py




WIDTH = 1080


def _load_font(size: int, bold: bool = False):
    candidates = []
    if os.name == 'nt':
        win = os.environ.get('WINDIR', 'C:/Windows')
        candidates.extend([
            os.path.join(win, 'Fonts', 'arialbd.ttf' if bold else 'arial.ttf'),
            os.path.join(win, 'Fonts', 'segoeuib.ttf' if bold else 'segoeui.ttf'),
        ])
    else:
        candidates.extend([
            '/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf' if bold else '/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf',
            '/usr/share/fonts/truetype/liberation2/LiberationSans-Bold.ttf' if bold else '/usr/share/fonts/truetype/liberation2/LiberationSans-Regular.ttf',
        ])
    for path in candidates:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size=size)
            except Exception:
                pass
    return ImageFont.load_default()


def _format_symbol(symbol: str) -> str:
    clean = (symbol or '').strip().upper().replace('/', '')
    if len(clean) == 6:
        return f'{clean[:3]}/{clean[3:]}'
    if len(clean) == 7 and clean.startswith('X'):
        return f'{clean[:3]}/{clean[3:]}'
    if len(clean) == 8:
        return f'{clean[:4]}/{clean[4:]}'
    return (symbol or '').strip().upper()


def _hex_to_rgb(h: str):
    h = h.lstrip('#')
    return tuple(int(h[i:i+2], 16) for i in (0, 2, 4))


PURPLE = _hex_to_rgb('#8f4cff')
DEEP_PURPLE = _hex_to_rgb('#4e2df6')
CYAN = _hex_to_rgb('#39d6ff')
DEEP_CYAN = _hex_to_rgb('#008bff')
PINK = _hex_to_rgb('#ff48df')
GREEN = _hex_to_rgb('#39ff88')
RED = _hex_to_rgb('#ff4c6a')
SOFT_WHITE = (240, 247, 255)


def _rounded_panel(draw: ImageDraw.ImageDraw, box, outline, fill=(8, 18, 36, 210), radius=22, glow=True, width=2):
    x1, y1, x2, y2 = box
    if glow:
        for i in range(7):
            alpha = max(10, 75 - i * 10)
            c = outline + (alpha,)
            draw.rounded_rectangle((x1 - i, y1 - i, x2 + i, y2 + i), radius=radius + i, outline=c, width=1)
    draw.rounded_rectangle(box, radius=radius, fill=fill, outline=outline + (255,), width=width)


def _draw_gradient_background(img: Image.Image):
    width, height = img.size
    draw = ImageDraw.Draw(img, 'RGBA')
    top = (2, 6, 20)
    bottom = (8, 10, 30)
    for y in range(height):
        t = y / max(1, height - 1)
        fill = tuple(int(top[i] * (1 - t) + bottom[i] * t) for i in range(3)) + (255,)
        draw.line((0, y, width, y), fill=fill)

    # atmosphere glows
    glow = Image.new('RGBA', (width, height), (0, 0, 0, 0))
    gd = ImageDraw.Draw(glow, 'RGBA')
    gd.ellipse((-160, -100, 500, 420), fill=PURPLE + (65,))
    gd.ellipse((520, -120, width + 160, 440), fill=CYAN + (55,))
    gd.ellipse((-120, height - 500, 540, height + 180), fill=DEEP_CYAN + (30,))
    gd.ellipse((width - 520, height - 460, width + 120, height + 120), fill=PINK + (38,))
    glow = glow.filter(ImageFilter.GaussianBlur(70))
    img.alpha_composite(glow)


def _draw_vortex(img: Image.Image, center=(135, 300), max_radius=430):
    width, height = img.size
    overlay = Image.new('RGBA', (width, height), (0, 0, 0, 0))
    draw = ImageDraw.Draw(overlay, 'RGBA')
    cx, cy = center
    for i in range(140):
        radius = max_radius - i * 2.2
        start = 90 + i * 5.8
        end = start + 120 + i * 0.9
        col = PURPLE if i % 2 == 0 else CYAN
        alpha = max(18, 120 - i // 2)
        w = max(2, int(8 - i / 25))
        box = (cx - radius, cy - radius * 1.18, cx + radius * 0.78, cy + radius * 1.18)
        draw.arc(box, start=start, end=end, fill=col + (alpha,), width=w)
    # core
    draw.ellipse((cx - 45, cy - 45, cx + 45, cy + 45), fill=(8, 10, 28, 230), outline=SOFT_WHITE + (200,), width=2)
    overlay = overlay.filter(ImageFilter.GaussianBlur(1.2))
    img.alpha_composite(overlay)


def _draw_lightning(img: Image.Image, start, end, color, branches=2):
    width, height = img.size
    overlay = Image.new('RGBA', (width, height), (0, 0, 0, 0))
    draw = ImageDraw.Draw(overlay, 'RGBA')

    def bolt(a, b, alpha=255, width_main=4):
        x1, y1 = a
        x2, y2 = b
        pts = [a]
        steps = 8
        for i in range(1, steps):
            t = i / steps
            x = x1 + (x2 - x1) * t + random.randint(-25, 25)
            y = y1 + (y2 - y1) * t + random.randint(-18, 18)
            pts.append((x, y))
        pts.append(b)
        for w, al in ((12, 22), (8, 40), (width_main, alpha)):
            draw.line(pts, fill=color + (al,), width=w)
        for p in pts[1:-1:2]:
            r = 3
            draw.ellipse((p[0] - r, p[1] - r, p[0] + r, p[1] + r), fill=(255, 255, 255, min(255, alpha)))
        return pts

    pts = bolt(start, end, alpha=210, width_main=3)
    for _ in range(branches):
        mid = pts[random.randint(1, len(pts) - 2)]
        dest = (mid[0] + random.randint(-120, 120), mid[1] + random.randint(80, 200))
        bolt(mid, dest, alpha=140, width_main=2)
    overlay = overlay.filter(ImageFilter.GaussianBlur(0.6))
    img.alpha_composite(overlay)


def _draw_skyline(draw: ImageDraw.ImageDraw, width: int, height: int):
    base_y = height - 120
    for x in range(0, width, 42):
        h = random.randint(28, 110)
        if 340 < x < width - 340:
            h = random.randint(20, 60)
        color = (10, 18, 44, 170)
        draw.rectangle((x, base_y - h, x + random.randint(18, 32), base_y), fill=color)
    draw.rectangle((0, base_y, width, height), fill=(5, 10, 26, 205))


def _draw_small_badges(draw: ImageDraw.ImageDraw, box, label, color):
    x1, y1, _, y2 = box
    badge = (x1 + 12, y1 + 12, x1 + 86, y2 - 12)
    _rounded_panel(draw, badge, color, fill=(10, 18, 36, 220), radius=18, glow=True, width=2)
    font = _load_font(28, bold=True)
    txt = {
        'ENTRY': '⊕',
        'SL': '⛨',
        'RISK': '⚖',
    }.get(label, '◎')
    bb = draw.textbbox((0, 0), txt, font=font)
    tx = badge[0] + (badge[2] - badge[0] - (bb[2] - bb[0])) / 2
    ty = badge[1] + (badge[3] - badge[1] - (bb[3] - bb[1])) / 2 - 2
    draw.text((tx, ty), txt, font=font, fill=color)


def create_signal_image(symbol: str,
                        entry: str,
                        tp_values: Iterable[str],
                        sl: str,
                        signal_type: str = 'buy',
                        risk: str = '1',
                        channel_id: str = '@vordexfx') -> str:
    tps = [str(t).strip() for t in (tp_values or []) if str(t).strip()]
    signal_type = (signal_type or 'BUY').upper()
    if signal_type not in {'BUY', 'SELL'}:
        signal_type = 'BUY'
    risk_text = str(risk).strip()
    if '%' not in risk_text:
        risk_text += '%'

    rows = [('ENTRY', str(entry).strip())]
    rows.extend([(f'TP{i+1}', tp) for i, tp in enumerate(tps)])
    rows.extend([('SL', str(sl).strip()), ('RISK', risk_text)])

    top = 40
    header_h = 270
    pair_h = 118
    row_h = 92
    gap = 16
    footer_h = 132
    bottom_padding = 44
    height = top + header_h + pair_h + 28 + len(rows) * (row_h + gap) + footer_h + bottom_padding

    img = Image.new('RGBA', (WIDTH, height), (5, 8, 20, 255))
    _draw_gradient_background(img)
    _draw_vortex(img, center=(120, 300), max_radius=430)
    _draw_lightning(img, (900, 0), (1040, 260), CYAN, branches=3)
    _draw_lightning(img, (30, 200), (0, 520), PURPLE, branches=2)
    draw = ImageDraw.Draw(img, 'RGBA')
    _draw_skyline(draw, WIDTH, height)

    # frame
    _rounded_panel(draw, (14, 14, WIDTH - 14, height - 14), CYAN, fill=(0, 0, 0, 0), radius=36, glow=True, width=2)

    font_logo = _load_font(88, bold=True)
    font_sub = _load_font(34, bold=True)
    font_pair = _load_font(62, bold=True)
    font_pair_label = _load_font(26, bold=True)
    font_chip = _load_font(72, bold=True)
    font_label = _load_font(26, bold=True)
    font_value = _load_font(46, bold=True)
    font_channel = _load_font(54, bold=True)
    font_channel_small = _load_font(22, bold=True)

    left = 72
    right = WIDTH - 72

    # Header texts
    draw.text((110, 44), 'VORDEXFX', font=font_logo, fill=SOFT_WHITE, stroke_width=1, stroke_fill=(120, 210, 255))
    draw.text((270, 150), 'FOREX SIGNAL', font=font_sub, fill=SOFT_WHITE)
    draw.line((245, 170, 835, 170), fill=PURPLE + (170,), width=2)
    draw.line((245, 176, 835, 176), fill=CYAN + (170,), width=1)

    # top emblem
    draw.ellipse((470, 8, 610, 90), outline=PURPLE + (200,), width=3, fill=(9, 14, 35, 160))
    draw.text((519, 18), 'V', font=_load_font(50, bold=True), fill=SOFT_WHITE)

    # Pair and signal type boxes
    pair_box = (left + 40, top + 195, right - 290, top + 195 + pair_h)
    buy_box = (right - 250, top + 195, right, top + 195 + pair_h)
    _rounded_panel(draw, pair_box, PURPLE, fill=(10, 18, 38, 205), radius=22, glow=True, width=2)
    _rounded_panel(draw, buy_box, GREEN if signal_type == 'BUY' else RED,
                   fill=((16, 65, 28, 210) if signal_type == 'BUY' else (72, 16, 30, 210)), radius=22, glow=True, width=2)

    # simple currency icons
    draw.ellipse((pair_box[0] + 18, pair_box[1] + 16, pair_box[0] + 98, pair_box[1] + 96), fill=(14, 30, 130), outline=CYAN + (180,), width=2)
    draw.ellipse((pair_box[0] + 92, pair_box[1] + 16, pair_box[0] + 172, pair_box[1] + 96), fill=(180, 30, 40), outline=CYAN + (180,), width=2)
    draw.text((pair_box[0] + 38, pair_box[1] + 32), '€', font=_load_font(36, bold=True), fill=(255, 220, 80))
    draw.text((pair_box[0] + 119, pair_box[1] + 31), '$', font=_load_font(36, bold=True), fill=(255, 255, 255))
    draw.text((pair_box[0] + 192, pair_box[1] + 12), 'PAIR', font=font_pair_label, fill=CYAN)
    draw.text((pair_box[0] + 192, pair_box[1] + 38), _format_symbol(symbol), font=font_pair, fill=SOFT_WHITE)

    chip_text = 'BUY' if signal_type == 'BUY' else 'SELL'
    tb = draw.textbbox((0, 0), chip_text, font=font_chip)
    tx = buy_box[0] + (buy_box[2] - buy_box[0] - (tb[2] - tb[0])) / 2
    ty = buy_box[1] + (buy_box[3] - buy_box[1] - (tb[3] - tb[1])) / 2 - 6
    draw.text((tx, ty), chip_text, font=font_chip, fill=(240, 255, 240) if signal_type == 'BUY' else (255, 240, 240))
    # arrow
    draw.line((buy_box[0] + 45, buy_box[1] + 35, buy_box[0] + 95, buy_box[1] + 15), fill=GREEN if signal_type == 'BUY' else RED, width=5)
    draw.line((buy_box[0] + 95, buy_box[1] + 15, buy_box[0] + 116, buy_box[1] + 34), fill=GREEN if signal_type == 'BUY' else RED, width=5)
    draw.line((buy_box[0] + 95, buy_box[1] + 15, buy_box[0] + 96, buy_box[1] + 41), fill=GREEN if signal_type == 'BUY' else RED, width=5)

    # Rows
    y = top + 195 + pair_h + 24
    for label, value in rows:
        if label.startswith('TP'):
            outline = CYAN
            value_color = CYAN
        elif label == 'SL':
            outline = PINK
            value_color = RED
        elif label == 'RISK':
            outline = PURPLE
            value_color = (222, 120, 255)
        else:
            outline = DEEP_CYAN
            value_color = CYAN

        box = (left + 24, y, right - 24, y + row_h)
        _rounded_panel(draw, box, outline, fill=(8, 16, 34, 215), radius=20, glow=True, width=2)
        _draw_small_badges(draw, box, label, outline)

        mid = left + 650
        draw.line((mid, y + 18, mid, y + row_h - 18), fill=outline + (190,), width=2)
        label_text = {
            'ENTRY': 'ENTRY POINT',
            'SL': 'STOP LOSS',
            'RISK': 'RISK',
        }.get(label, f'TAKE PROFIT {label[2:]}' if label.startswith('TP') else label)
        draw.text((left + 140, y + 23), label_text, font=font_label, fill=SOFT_WHITE)
        vb = draw.textbbox((0, 0), str(value), font=font_value)
        vx = right - 62 - (vb[2] - vb[0])
        vy = y + (row_h - (vb[3] - vb[1])) / 2 - 5
        draw.text((vx, vy), str(value), font=font_value, fill=value_color)
        y += row_h + gap

    # footer / channel
    footer = (left + 10, y + 8, right - 10, y + 8 + footer_h)
    _rounded_panel(draw, footer, PURPLE, fill=(10, 18, 38, 220), radius=28, glow=True, width=2)
    draw.text((footer[0] + 300, footer[1] + 18), 'CHANNEL ID', font=font_channel_small, fill=CYAN)
    draw.text((footer[0] + 105, footer[1] + 42), channel_id, font=font_channel, fill=SOFT_WHITE)
    # arrows
    draw.text((footer[0] + 38, footer[1] + 56), '≪', font=_load_font(40, bold=True), fill=PURPLE)
    draw.text((footer[2] - 92, footer[1] + 56), '≫', font=_load_font(40, bold=True), fill=PURPLE)

    # Bottom emblem
    draw.ellipse((476, height - 88, 604, height + 40), fill=(10, 16, 44, 220), outline=CYAN + (180,), width=2)
    draw.text((526, height - 57), 'V', font=_load_font(44, bold=True), fill=SOFT_WHITE)

    # side candle accents
    for side in (0, WIDTH - 26):
        x0 = side + (10 if side == 0 else -10)
        for i in range(6):
            base_y = 560 + i * 80
            h = 26 + i * 8
            col = (255, 210, 70) if i % 2 == 0 else GREEN
            x = 18 if side == 0 else WIDTH - 36
            draw.line((x + 8, base_y - h - 10, x + 8, base_y + h + 10), fill=col + (210,), width=2)
            draw.rectangle((x, base_y - h, x + 16, base_y + h), fill=col + (120,), outline=col + (240,))

    # mild sharpen / blur blend
    img = img.filter(ImageFilter.GaussianBlur(0.1))

    fd, path = tempfile.mkstemp(prefix='vordex_signal_', suffix='.png')
    os.close(fd)
    img.convert('RGB').save(path, format='PNG', optimize=True)
    return path


# modules/signal.py




def create_signal(symbol, entry, tp, sl, signal_type="buy", risk=1.0):
    signal_type = (signal_type or 'buy').lower()
    side = "🟢 BUY" if signal_type == "buy" else "🔴 SELL"
    tp_list = tp if isinstance(tp, list) else [tp]
    tps = "\n".join(f"  🎯 TP{i+1}: `{t}`" for i, t in enumerate(tp_list))
    public_text = (
        f"╔═══ {side} SIGNAL ═══╗\n\n"
        f"📌 *{symbol}*\n\n"
        f"📍 Entry: `{entry}`\n"
        f"{tps}\n"
        f"🛑 SL: `{sl}`\n"
        f"⚡️ Risk: {risk}%\n\n"
        f"╚═══ @vordexfx ════════════╝"
    )
    vip_text = public_text
    image_path = create_signal_image(
        symbol=symbol,
        entry=entry,
        tp_values=tp_list,
        sl=sl,
        signal_type=signal_type,
        risk=str(risk),
        channel_id='@vordexfx',
    )
    return {"public": public_text, "vip": vip_text, "image_path": image_path}


async def send_signal(bot, signal: dict, target: str,
                      public_channel_id, private_channel_id) -> list[str]:
    errors = []
    targets = []
    if target in {"عمومی", "هر دو"}:
        targets.append(("عمومی", public_channel_id, signal["public"]))
    if target in {"خصوصی", "هر دو"}:
        targets.append(("خصوصی", private_channel_id, signal["vip"]))

    image_path = signal.get('image_path')
    for label, channel_id, text in targets:
        try:
            if image_path and os.path.exists(image_path):
                with open(image_path, 'rb') as photo:
                    await bot.send_photo(
                        chat_id=channel_id,
                        photo=photo,
                        caption=text,
                        parse_mode='Markdown',
                    )
            else:
                await bot.send_message(
                    chat_id=channel_id,
                    text=text,
                    parse_mode='Markdown',
                )
        except Exception as exc:
            errors.append(f"{label}: {exc}")

    if image_path and os.path.exists(image_path):
        try:
            os.remove(image_path)
        except Exception:
            pass

    return errors


# modules/league.py



def get_league(points):
    if points < 50:
        return "Bronze"
    elif points < 150:
        return "Silver"
    elif points < 300:
        return "Gold"
    else:
        return "Elite"


async def league(update, context):
    db = load_db()
    user = update.effective_user

    pts = db.get("user_points", {}).get(str(user.id), 0)
    lg = get_league(pts)

    await update.message.reply_text(f"🏆 Your League: {lg}\n💰 Points: {pts}")


# modules/leaderboard.py



def get_top10():
    db = load_db()
    points = db.get("user_points", {})
    sorted_users = sorted(points.items(), key=lambda x: x[1], reverse=True)
    return sorted_users[:10]


async def leaderboard(update, context):
    top = get_top10()

    text = "🏆 TOP 10 LEADERBOARD\n\n"
    rank = 1
    for user, pts in top:
        text += f"{rank}. {user} — {pts} pts\n"
        rank += 1

    await update.message.reply_text(text)


# modules/missions.py



async def missions(update, context):
    db = load_db()
    text = "🎯 MISSIONS\n\n"
    for m in db.get("missions", []):
        text += f"{m['id']}. {m['title']} (+{m['reward']})\n"

    await update.message.reply_text(text)


# modules/missions_admin.py



async def add_mission(update, context):
    raw = " ".join(context.args)
    if "|" not in raw:
        await update.message.reply_text("use: /addmission title|reward")
        return

    title, reward = raw.split("|")

    db = load_db()
    missions = db.get("missions", [])

    mid = len(missions) + 1
    missions.append({
        "id": mid,
        "title": title.strip(),
        "reward": int(reward),
        "active": True
    })

    db["missions"] = missions
    save_db(db)

    await update.message.reply_text(f"✅ Mission added: {title} (+{reward})")


async def list_missions(update, context):
    db = load_db()
    text = "🎯 MISSIONS\n\n"
    for m in db.get("missions", []):
        text += f"{m['id']}. {m['title']} (+{m['reward']})\n"
    await update.message.reply_text(text)


async def del_mission(update, context):
    mid = int(context.args[0])

    db = load_db()
    db["missions"] = [m for m in db.get("missions", []) if m["id"] != mid]
    save_db(db)

    await update.message.reply_text("🗑 Mission deleted")


# modules/discount_pro.py



def generate_code(percent):
    return f"OFF{percent}-{uuid.uuid4().hex[:6].upper()}"


# ADMIN: create code
async def create_code(update, context):
    db = load_db()
    if not context.args:
        await update.message.reply_text("use: /create_code 10")
        return

    percent = context.args[0]

    code = {
        "code": generate_code(percent),
        "percent": int(percent),
        "expires_at": (datetime.utcnow() + timedelta(days=30)).isoformat(),
        "used": False,
        "assigned_to": None
    }

    db.setdefault("discount_pools", {}).setdefault(percent, []).append(code)
    save_db(db)

    await update.message.reply_text(f"🎟 CODE CREATED:\n{code['code']}")


# ADMIN: send to user
async def send_code(update, context):
    db = load_db()
    if len(context.args) < 2:
        await update.message.reply_text("use: /send_code user_id 10")
        return

    user_id = int(context.args[0])
    percent = context.args[1]

    pool = db.get("discount_pools", {}).get(percent, [])
    if not pool:
        await update.message.reply_text("No codes available")
        return

    code = pool.pop(0)
    code["assigned_to"] = user_id

    db.setdefault("used_discount_codes", []).append(code)
    save_db(db)

    await update.message.reply_text("sent")


# APPLY IN ORDER
def apply_discount(price, code_obj):
    if not code_obj:
        return price
    return int(price - (price * code_obj["percent"] / 100))


# modules/referral_pro.py



def get_or_create_user(db, user_id):
    ur = db.setdefault("user_referrals", {})
    uid = str(user_id)

    if uid not in ur:
        code = uuid.uuid4().hex[:6].upper()
        ur[uid] = {
            "code": code,
            "invited": [],
            "points": 0,
            "vip_buy_count": 0
        }
    return ur[uid]


async def referral(update, context):
    db = load_db()
    user = update.effective_user

    data = get_or_create_user(db, user.id)

    text = (
        "REFERRAL SYSTEM\n\n"
        f"Your Code: {data['code']}\n"
        f"Invited: {len(data['invited'])}\n"
        f"Points: {data['points']}\n\n"
        "Link:\n"
        f"https://t.me/BOT_USERNAME?start={data['code']}"
    )

    save_db(db)
    await update.message.reply_text(text)


async def process_start(update, context):
    db = load_db()
    user = update.effective_user

    ur = db.setdefault("user_referrals", {})

    if context.args and len(context.args) > 0:
        code = context.args[0]

        for uid, data in ur.items():
            if data["code"] == code:
                if str(user.id) not in data["invited"]:
                    data["invited"].append(str(user.id))

                # every 5 invites = +2 points
                data["points"] = (len(data["invited"]) // 5) * 2

                save_db(db)
                break

    await update.message.reply_text("Welcome!")


def check_vip_reward(user_id):
    db = load_db()
    ur = db.get("user_referrals", {})
    for uid, data in ur.items():
        if uid == str(user_id):
            if data.get("vip_buy_count", 0) >= 2:
                return True
    return False


# modules/education_max.py



async def addlesson(update, context):
    if not context.args:
        await update.message.reply_text("use: /addlesson title|category|text|vip(0/1)")
        return

    raw = " ".join(context.args)
    parts = raw.split("|")

    db = load_db()
    lessons = db.setdefault("lessons", [])
    lessons.append({
        "id": len(lessons) + 1,
        "title": parts[0],
        "category": parts[1] if len(parts) > 1 else "general",
        "text": parts[2] if len(parts) > 2 else "",
        "vip": parts[3] if len(parts) > 3 else "0",
        "views": 0
    })
    save_db(db)
    await update.message.reply_text("✅ lesson added")


async def menu(update, context):
    db = load_db()
    cats = list(set([l["category"] for l in db.get("lessons", [])]))

    kb = [[InlineKeyboardButton(c, callback_data=f"cat_{c}")] for c in cats]
    await update.message.reply_text("📚 Education", reply_markup=InlineKeyboardMarkup(kb))


async def open_cat(update, context):
    q = update.callback_query
    await q.answer()

    db = load_db()
    cat = q.data.replace("cat_", "")

    items = [l for l in db.get("lessons", []) if l["category"] == cat]

    text = "📚 Lessons:\n\n"
    for i in items:
        text += f"{i['id']}. {i['title']} {'🔒VIP' if i['vip'] == '1' else ''}\n"

    await q.edit_message_text(text)


async def open_lesson(update, context):
    q = update.callback_query
    await q.answer()

    lid = int(q.data.split("_")[1])

    db = load_db()
    for l in db.get("lessons", []):
        if l["id"] == lid:
            l["views"] += 1
            save_db(db)
            await q.edit_message_text(f"📚 {l['title']}\n\n{l['text']}\n\n👁 {l['views']}")
            return


# modules/saas_full.py



def apply_discount(price, percent):
    return int(price - (price * percent / 100))


# BUY VIP (FULL SAAS FLOW)
async def buy_vip(update, context):
    db = load_db()
    user = update.effective_user

    settings = db["vip_settings"]

    coupon = context.args[0] if context.args else None
    price = settings["price"]

    discount_obj = None

    if coupon:
        for p in db["discount_pools"].values():
            for c in p:
                if c["code"] == coupon and not c.get("used"):
                    discount_obj = c
                    break

    final_price = price

    if discount_obj:
        final_price = apply_discount(price, discount_obj["percent"])
        discount_obj["used"] = True

    order = {
        "order_id": str(uuid.uuid4())[:8],
        "user_id": user.id,
        "price": final_price,
        "status": "pending",
        "coupon": coupon,
        "created_at": str(datetime.utcnow())
    }

    db.setdefault("vip_orders", []).append(order)
    save_db(db)

    await update.message.reply_text(
        f"💳 VIP ORDER\nID:{order['order_id']}\nPRICE:{final_price}"
    )


# APPROVE VIP + AUTO GRANT + EXPIRY
async def approve_vip(update, context):
    db = load_db()
    order_id = context.args[0]

    for o in db.get("vip_orders", []):
        if o["order_id"] == order_id:
            o["status"] = "approved"
            o["vip_active"] = True
            o["expires_at"] = str(datetime.utcnow() + timedelta(days=db["saas_config"]["auto_vip_days"]))
            save_db(db)

            # create one-time invite link
            try:
                link = await context.bot.create_chat_invite_link(
                    chat_id=PRIVATE_CHANNEL_ID,
                    member_limit=1
                )

                await context.bot.send_message(
                    o["user_id"],
                    f"✅ VIP فعال شد\n🔗 لینک ورود:\n{link.invite_link}"
                )
            except Exception:
                await context.bot.send_message(o["user_id"], "VIP فعال شد اما لینک ساخته نشد")

            await update.message.reply_text("DONE")
            return

    await update.message.reply_text("NOT FOUND")


# CHECK VIP
def is_vip(user_id):
    db = load_db()
    for o in db.get("vip_orders", []):
        if o["user_id"] == user_id and o.get("status") == "approved":
            return True
    return False


# modules/price_risk.py



def get_forex(base_cur="EUR", target="USD"):
    url = f"https://api.frankfurter.app/latest?from={base_cur}&to={target}"
    r = requests.get(url, timeout=10).json()
    return r["rates"][target]


def get_gold():
    url = "https://api.metals.live/v1/spot/gold"
    r = requests.get(url, timeout=10).json()
    return r[0]["price"]


async def price(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try:
        if not context.args:
            await update.message.reply_text("Use: /price XAUUSD or EURUSD")
            return
        s = context.args[0].upper()
        if "XAU" in s or "GOLD" in s:
            p = get_gold()
            await update.message.reply_text(f"GOLD: {p}")
        elif "EURUSD" in s:
            p = get_forex("EUR", "USD")
            await update.message.reply_text(f"EURUSD: {p}")
        elif "GBPUSD" in s:
            p = get_forex("GBP", "USD")
            await update.message.reply_text(f"GBPUSD: {p}")
        elif "USDJPY" in s:
            p = get_forex("USD", "JPY")
            await update.message.reply_text(f"USDJPY: {p}")
        else:
            await update.message.reply_text("Not supported")
    except Exception as e:
        await update.message.reply_text(f"Error: {e}")


async def risk(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try:
        b = float(context.args[0])
        r = float(context.args[1])
        sl = float(context.args[2])
        if sl <= 0:
            await update.message.reply_text("SL must be > 0")
            return
        risk_amount = b * (r / 100)
        lot = round(risk_amount / (sl * 10), 2)
        text = (
            f"RISK CALCULATOR\n\n"
            f"Balance: {b}\n"
            f"Risk%: {r}\n"
            f"SL: {sl}\n\n"
            f"Risk Amount: {risk_amount}\n"
            f"Lot: {lot}"
        )
        await update.message.reply_text(text)
    except Exception:
        await update.message.reply_text("Use: /risk balance risk% sl")


# modules/risk_calculator.py


SYMBOL_SPECS = {
    "XAUUSD": {"pip_value": 10.0, "contract": 100},
    "XAGUSD": {"pip_value": 50.0, "contract": 5000},
    "EURUSD": {"pip_value": 10.0, "contract": 100000},
    "GBPUSD": {"pip_value": 10.0, "contract": 100000},
    "USDJPY": {"pip_value": 9.09, "contract": 100000},
    "USDCHF": {"pip_value": 10.0, "contract": 100000},
    "AUDUSD": {"pip_value": 10.0, "contract": 100000},
    "NZDUSD": {"pip_value": 10.0, "contract": 100000},
    "USDCAD": {"pip_value": 7.69, "contract": 100000},
    "BTCUSD": {"pip_value": 1.0,  "contract": 1},
    "US100":  {"pip_value": 1.0,  "contract": 10},
    "US30":   {"pip_value": 1.0,  "contract": 10},
}


async def risk_calc(update, context):
    try:
        args = context.args
        if len(args) < 4:
            await update.message.reply_text(
                "استفاده: /risk موجودی درصد_ریسک حدضرر نماد\nمثال: /risk 1000 1 15 XAUUSD"
            )
            return

        balance  = float(args[0])
        risk_pct = float(args[1])
        sl_pips  = float(args[2])
        symbol   = args[3].upper()

        if sl_pips <= 0:
            await update.message.reply_text("❌ حد ضرر باید بیشتر از صفر باشد.")
            return

        spec = SYMBOL_SPECS.get(symbol)
        if not spec:
            await update.message.reply_text(
                f"❌ نماد {symbol} پشتیبانی نمی‌شود.\n\nنمادهای مجاز:\n"
                + ", ".join(SYMBOL_SPECS.keys())
            )
            return

        risk_amount = balance * risk_pct / 100
        pip_value   = spec["pip_value"]
        lot         = round(risk_amount / (sl_pips * pip_value), 2)

        text = (
            f"📊 ماشین‌حساب ریسک\n\n"
            f"💰 موجودی: {balance:,.0f} $\n"
            f"📉 ریسک: {risk_pct}% = {risk_amount:,.2f} $\n"
            f"📌 نماد: {symbol}\n"
            f"🛑 حد ضرر: {sl_pips} پیپ\n\n"
            f"🎯 حجم لات: {lot}"
        )

        await update.message.reply_text(text)

    except (ValueError, IndexError):
        await update.message.reply_text(
            "❌ خطا — استفاده: /risk موجودی درصد_ریسک حدضرر نماد"
        )


# modules/candle_game.py



async def submit_candle(update, context):
    db = load_db()
    user = update.effective_user

    guess = float(context.args[0])

    db.setdefault("candle_contest", {}).setdefault("answers", []).append({
        "user_id": user.id,
        "guess": guess
    })

    save_db(db)
    await update.message.reply_text("📊 Candle guess saved")


async def end_candle(update, context):
    db = load_db()
    close_price = float(context.args[0])

    answers = db.get("candle_contest", {}).get("answers", [])
    points = db.setdefault("user_points", {})

    ranked = []

    for a in answers:
        error = abs(a["guess"] - close_price)
        ranked.append((a["user_id"], error))

    ranked.sort(key=lambda x: x[1])

    for i, (uid, err) in enumerate(ranked[:50]):
        uid = str(uid)
        if i == 0:
            pts = 20
        elif i == 1:
            pts = 15
        elif i == 2:
            pts = 10
        elif i < 10:
            pts = 5
        else:
            pts = 1

        points[uid] = points.get(uid, 0) + pts

    save_db(db)
    await update.message.reply_text("🏁 Candle contest finished")


# modules/chart_game.py



async def submit_chart_answer(update, context):
    db = load_db()
    user = update.effective_user

    choice = context.args[0]

    db.setdefault("chart_contest", {}).setdefault("answers", []).append({
        "user_id": user.id,
        "choice": choice
    })

    save_db(db)
    await update.message.reply_text("✅ Answer submitted")


async def end_chart(update, context):
    db = load_db()
    correct = context.args[0]

    answers = db.get("chart_contest", {}).get("answers", [])
    points = db.setdefault("user_points", {})

    for a in answers:
        if a["choice"].upper() == correct.upper():
            uid = str(a["user_id"])
            points[uid] = points.get(uid, 0) + 5

    save_db(db)
    await update.message.reply_text("🏁 Chart contest ended")


# modules/admin_dashboard.py



async def admin_dashboard(update, context):
    db = load_db()
    signals = len(db.get("signals", []))
    broadcasts = len(db.get("broadcast_logs", []))
    discounts = sum(len(v) for v in db.get("discount_pools", {}).values())
    text = (
        "ADMIN DASHBOARD\n\n"
        f"Signals: {signals}\n"
        f"Broadcasts: {broadcasts}\n"
        f"Discount Codes: {discounts}\n\n"
        "SYSTEM: ACTIVE"
    )
    await update.message.reply_text(text)


# bot.py



# Force correct path so 'modules' and 'core' are always found
    sys.path.insert(0, _BASE)


logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

# ─── CONVERSATION STATES ──────────────────────────────────────────────────────
(
    # ادمین — سیگنال
    SIG_SYMBOL, SIG_ENTRY, SIG_TP, SIG_SL, SIG_RISK, SIG_TARGET,
    # ادمین — VIP settings
    VIP_FIELD,
    # ادمین — کد تخفیف
    DISC_PCT,
    # ادمین — ارسال کد به کاربر
    DISC_SEND_UID, DISC_SEND_PCT,
    # ادمین — درس
    LESSON_INPUT,
    # ادمین — مسابقه
    CONTEST_SYMBOL, CONTEST_PRICE_MEDIA, CONTEST_DUR,
    CONTEST_END_PRICE,
    CHART_START_INPUT,
    CHART_END_ANSWER,
    CANDLE_END_PRICE,
    # ادمین — مأموریت
    MISSION_INPUT,
    # ادمین — تمدید VIP
    VIP_EXT_UID, VIP_EXT_DAYS,
    # کاربر — خرید VIP
    BUY_COUPON, BUY_RECEIPT,
    # کاربر — ماشین‌حساب ریسک
    CALC_SYMBOL, CALC_BALANCE, CALC_RISK, CALC_ENTRY, CALC_SL,
    # کاربر — مسابقه
    GUESS_PRICE,
    CHART_GUESS,
    CANDLE_GUESS,
) = range(31)

# ─── HELPERS ─────────────────────────────────────────────────────────────────
def is_admin(uid): return int(uid) in ADMIN_IDS

def back_btn(cb): return [[InlineKeyboardButton("🔙 بازگشت", callback_data=cb)]]

async def edit(q, text, kb=None):
    markup = InlineKeyboardMarkup(kb) if kb else None
    try:
        await q.edit_message_text(text, reply_markup=markup, parse_mode="HTML")
    except Exception:
        pass

async def send(update, text, kb=None):
    markup = InlineKeyboardMarkup(kb) if kb else None
    await update.effective_message.reply_text(text, reply_markup=markup, parse_mode="HTML")


def contest_duration_kb():
    return [
        [InlineKeyboardButton("1 ساعت", callback_data="cdur_60"),
         InlineKeyboardButton("6 ساعت", callback_data="cdur_360"),
         InlineKeyboardButton("24 ساعت", callback_data="cdur_1440")],
        [InlineKeyboardButton("⏭ بدون عکس", callback_data="contest_price_media_skip")],
        back_btn("a_contest")[0],
    ]


async def ask_price_contest_duration(update_or_q, ctx: ContextTypes.DEFAULT_TYPE):
    text = "⏱ مدت مسابقه را انتخاب کن:"
    kb = contest_duration_kb()
    if hasattr(update_or_q, 'edit_message_text'):
        await edit(update_or_q, text, kb)
    else:
        await send(update_or_q, text, kb)
    return CONTEST_DUR

# ─── DB ───────────────────────────────────────────────────────────────────────

# ═════════════════════════════════════════════════════════════════════════════
# KEYBOARDS
# ═════════════════════════════════════════════════════════════════════════════
def main_menu_kb(is_admin_user=False):
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("💎 خرید اشتراک VIP", callback_data="u_vip"),
         InlineKeyboardButton("📚 آموزش", callback_data="u_edu")],
        [InlineKeyboardButton("🧮 ماشین‌حساب ریسک", callback_data="u_calc"),
         InlineKeyboardButton("💹 قیمت لحظه‌ای", callback_data="u_price")],
        [InlineKeyboardButton("🏆 امتیاز و لیگ من", callback_data="u_score"),
         InlineKeyboardButton("🎯 مسابقه‌ها", callback_data="u_contests")],
        [InlineKeyboardButton("👥 لینک معرف", callback_data="u_referral"),
         InlineKeyboardButton("🎁 فروشگاه جوایز", callback_data="u_rewards")],
        [InlineKeyboardButton("🎫 پشتیبانی", callback_data="u_support"),
         InlineKeyboardButton("❓ سوالات متداول", callback_data="u_faq")],
    ]
    if is_admin_user:
        kb.append([InlineKeyboardButton("🛠 پنل ادمین", callback_data="admin_home")])
    return kb

def admin_home_kb():
    return [
        [InlineKeyboardButton("📡 ارسال سیگنال", callback_data="a_signal"),
         InlineKeyboardButton("📥 پرداخت‌های معلق", callback_data="a_pending")],
        [InlineKeyboardButton("💳 تنظیمات VIP", callback_data="a_vip_settings"),
         InlineKeyboardButton("🎟 مدیریت تخفیف", callback_data="a_disc")],
        [InlineKeyboardButton("📚 مدیریت آموزش", callback_data="a_edu"),
         InlineKeyboardButton("🎯 مسابقه‌ها", callback_data="a_contest")],
        [InlineKeyboardButton("🎯 مأموریت‌ها", callback_data="a_missions"),
         InlineKeyboardButton("👑 تمدید VIP", callback_data="a_vip_ext")],
        [InlineKeyboardButton("📊 داشبورد", callback_data="a_dashboard"),
         InlineKeyboardButton("📜 لاگ ادمین", callback_data="a_logs")],
        [InlineKeyboardButton("🏆 لیدربورد", callback_data="a_leaderboard")],
        [InlineKeyboardButton("🔙 منوی اصلی", callback_data="home")],
    ]

# ═════════════════════════════════════════════════════════════════════════════
# START / HOME
# ═════════════════════════════════════════════════════════════════════════════
async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    # referral check
    if ctx.args:
        code = ctx.args[0]
        db = load_db()
        for ref_uid, data in db.get("user_referrals", {}).items():
            if data.get("code") == code and str(uid) not in data.get("invited", []):
                data.setdefault("invited", []).append(str(uid))
                data["points"] = (len(data["invited"]) // 5) * 2
                save_db(db)
                break

    kb = main_menu_kb(is_admin(uid))
    await send(update, "🏠 <b>خوش اومدی به VordexFX PRO</b>\nیه گزینه انتخاب کن:", kb)

async def home_callback(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid = q.from_user.id
    kb = main_menu_kb(is_admin(uid))
    await edit(q, "🏠 <b>منوی اصلی</b>", kb)
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# USER — VIP BUY FLOW
# ═════════════════════════════════════════════════════════════════════════════
async def u_vip(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    s = db.get("vip_settings", {})
    price = s.get("price", "—")
    card = s.get("card_number", "—")
    owner = s.get("owner_name", "—")
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("✅ دارم کوپن تخفیف", callback_data="buy_has_coupon"),
         InlineKeyboardButton("❌ کوپن ندارم", callback_data="buy_no_coupon")],
        back_btn("home")[0],
    ]
    await edit(q,
        f"💎 <b>اشتراک VIP</b>\n\n"
        f"💰 قیمت: <b>{price:,} تومان</b>\n"
        f"💳 شماره کارت: <code>{card}</code>\n"
        f"👤 به نام: <b>{owner}</b>\n\n"
        f"پس از واریز، فیش رو ارسال کن.",
        kb)

async def buy_has_coupon(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "🎟 کد کوپن خودت رو تایپ کن:", back_btn("u_vip"))
    return BUY_COUPON

async def buy_no_coupon(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["coupon"] = None
    await edit(q, "📸 عکس فیش واریزی رو ارسال کن:", back_btn("u_vip"))
    return BUY_RECEIPT

async def buy_coupon_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["coupon"] = update.message.text.strip()
    await send(update, "📸 حالا عکس فیش واریزی رو ارسال کن:")
    return BUY_RECEIPT

async def buy_receipt(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    db = load_db()
    coupon_code = ctx.user_data.get("coupon")
    price = db.get("vip_settings", {}).get("price", 0)
    discount_obj = None
    if coupon_code:
        for pool in db.get("discount_pools", {}).values():
            for c in pool:
                if c.get("code") == coupon_code and not c.get("used"):
                    discount_obj = c
                    break
            if discount_obj:
                break
    final_price = price
    if discount_obj:
        final_price = int(price - price * discount_obj["percent"] / 100)
        discount_obj["used"] = True

    order = {
        "order_id": str(uuid.uuid4())[:8],
        "user_id": user.id,
        "username": user.username or "",
        "price": final_price,
        "status": "pending",
        "coupon": coupon_code,
        "created_at": datetime.utcnow().isoformat(),
    }
    db.setdefault("vip_orders", []).append(order)
    save_db(db)

    for admin_id in ADMIN_IDS:
        try:
            if update.message.photo:
                await ctx.bot.forward_message(admin_id, user.id, update.message.message_id)
            text_to_admin = (
                f"💳 <b>سفارش جدید VIP</b>\n"
                f"👤 کاربر: @{user.username or 'بدون_یوزرنیم'} (<code>{user.id}</code>)\n"
                f"💰 مبلغ: <b>{final_price:,}</b>\n"
                f"🎟 کوپن: {coupon_code or '—'}\n"
                f"🆔 شناسه: <code>{order['order_id']}</code>"
            )
            kb_admin = [[
                InlineKeyboardButton("✅ تأیید", callback_data=f"ap_{order['order_id']}"),
                InlineKeyboardButton("❌ رد", callback_data=f"re_{order['order_id']}"),
            ]]
            await ctx.bot.send_message(
                chat_id=admin_id,
                text=text_to_admin,
                reply_markup=InlineKeyboardMarkup(kb_admin),
                parse_mode="HTML",
            )
        except Exception:
            pass

    await send(update, "✅ سفارشت ثبت شد! ادمین بررسی می‌کنه و بهت خبر می‌ده.", main_menu_kb(is_admin(user.id)))
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# USER — RISK CALCULATOR FLOW
# ═════════════════════════════════════════════════════════════════════════════
SYMBOLS_LIST = ["XAUUSD", "EURUSD", "GBPUSD", "USDJPY", "XAGUSD", "US100", "BTCUSD"]

async def u_calc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ] + [[InlineKeyboardButton(s, callback_data=f"calc_sym_{s}")] for s in SYMBOLS_LIST]
    kb += back_btn("home")
    await edit(q, "🧮 <b>ماشین‌حساب ریسک</b>\nنماد رو انتخاب کن:", kb)
    return CALC_SYMBOL

async def calc_sym(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["calc_symbol"] = q.data.replace("calc_sym_", "")
    await edit(q, f"💰 موجودی حسابت (به دلار) رو وارد کن:\nمثال: <code>1000</code>",
               back_btn("u_calc"))
    return CALC_BALANCE

async def calc_balance(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        ctx.user_data["calc_balance"] = float(update.message.text.strip())
        kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
            [InlineKeyboardButton("0.5%", callback_data="calc_risk_0.5"),
             InlineKeyboardButton("1%", callback_data="calc_risk_1"),
             InlineKeyboardButton("1.5%", callback_data="calc_risk_1.5"),
             InlineKeyboardButton("2%", callback_data="calc_risk_2")],
            [InlineKeyboardButton("2.5%", callback_data="calc_risk_2.5"),
             InlineKeyboardButton("3%", callback_data="calc_risk_3"),
             InlineKeyboardButton("5%", callback_data="calc_risk_5"),
             InlineKeyboardButton("✏️ دستی وارد کن", callback_data="calc_risk_manual")],
        ]
        await send(update, "📉 درصد ریسک رو انتخاب کن:", kb)
        return CALC_RISK
    except ValueError:
        await send(update, "❌ عدد معتبر وارد کن:")
        return CALC_BALANCE

async def calc_risk_btn(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    val = q.data.replace("calc_risk_", "")
    if val == "manual":
        await edit(q, "📉 درصد ریسک رو تایپ کن (مثال: 1.5):", back_btn("u_calc"))
        return CALC_RISK
    ctx.user_data["calc_risk"] = float(val)
    await edit(q, "📍 قیمت ورود (Entry) رو وارد کن:", back_btn("u_calc"))
    return CALC_ENTRY

async def calc_risk_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        ctx.user_data["calc_risk"] = float(update.message.text.strip())
        await send(update, "📍 قیمت ورود (Entry) رو وارد کن:")
        return CALC_ENTRY
    except ValueError:
        await send(update, "❌ عدد معتبر وارد کن:")
        return CALC_RISK

async def calc_entry(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        ctx.user_data["calc_entry"] = float(update.message.text.strip())
        await send(update, "🛑 قیمت حد ضرر (SL) رو وارد کن:")
        return CALC_SL
    except ValueError:
        await send(update, "❌ عدد معتبر وارد کن:")
        return CALC_ENTRY

async def calc_sl(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        sl = float(update.message.text.strip())
        d = ctx.user_data
        result = calculate_position_size(
            symbol=d["calc_symbol"],
            balance_usd=d["calc_balance"],
            risk_percent=d["calc_risk"],
            entry_price=d["calc_entry"],
            stop_price=sl,
            current_price=d["calc_entry"],
        )
        text = (
            f"📊 <b>نتیجه محاسبه</b>\n\n"
            f"📌 نماد: <b>{result['symbol']}</b>\n"
            f"💰 موجودی: <b>${d['calc_balance']:,.2f}</b>\n"
            f"📉 ریسک: <b>{d['calc_risk']}%</b> = <b>${result['risk_amount']:,.2f}</b>\n"
            f"📏 فاصله SL: <b>{result['distance']}</b>\n"
            f"📦 حجم معامله: <b>{result['lot']:.2f} Lot</b>\n"
        )
        if result["below_minimum"]:
            text += "\n⚠️ حجم کمتر از حداقل لات است!"
        kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
            [InlineKeyboardButton("🔁 محاسبه مجدد", callback_data="u_calc"),
             InlineKeyboardButton("🏠 خانه", callback_data="home")]
        ]
        await send(update, text, kb)
    except Exception as e:
        await send(update, f"❌ خطا: {e}\n\nدوباره تلاش کن.", [[InlineKeyboardButton("🔁 برگشت", callback_data="u_calc")]])
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# USER — PRICE
# ═════════════════════════════════════════════════════════════════════════════
async def u_price(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("🥇 GOLD", callback_data="price_XAUUSD"),
         InlineKeyboardButton("EUR/USD", callback_data="price_EURUSD"),
         InlineKeyboardButton("GBP/USD", callback_data="price_GBPUSD")],
        [InlineKeyboardButton("USD/JPY", callback_data="price_USDJPY")],
        back_btn("home")[0],
    ]
    await edit(q, "💹 نماد رو انتخاب کن:", kb)

async def price_fetch(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("⏳ در حال دریافت...")
    sym = q.data.replace("price_", "")
    try:
        if "XAU" in sym:
            r = requests.get("https://api.metals.live/v1/spot/gold", timeout=8).json()
            p = r[0]["price"]
        elif sym == "EURUSD":
            r = requests.get("https://api.frankfurter.app/latest?from=EUR&to=USD", timeout=8).json()
            p = r["rates"]["USD"]
        elif sym == "GBPUSD":
            r = requests.get("https://api.frankfurter.app/latest?from=GBP&to=USD", timeout=8).json()
            p = r["rates"]["USD"]
        elif sym == "USDJPY":
            r = requests.get("https://api.frankfurter.app/latest?from=USD&to=JPY", timeout=8).json()
            p = r["rates"]["JPY"]
        else:
            p = "نامشخص"
        text = f"💹 <b>{sym}</b>: <code>{p}</code>"
    except Exception as e:
        text = f"❌ خطا در دریافت قیمت: {e}"
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("🔄 تازه‌سازی", callback_data=f"price_{sym}"),
         InlineKeyboardButton("🔙 بازگشت", callback_data="u_price")]
    ]
    await edit(q, text, kb)

# ═════════════════════════════════════════════════════════════════════════════
# USER — SCORE / LEAGUE
# ═════════════════════════════════════════════════════════════════════════════
async def u_score(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    uid = str(q.from_user.id)
    db = load_db()
    pts = db.get("user_points", {}).get(uid, 0)
    level = get_level(pts, db)
    league = get_league(pts)
    text = (
        f"🏆 <b>امتیاز و لیگ تو</b>\n\n"
        f"⭐️ امتیاز: <b>{pts}</b>\n"
        f"🎖 سطح: <b>{level}</b>\n"
        f"🏅 لیگ: <b>{league}</b>"
    )
    await edit(q, text, back_btn("home"))

# ═════════════════════════════════════════════════════════════════════════════
# USER — CONTESTS MENU
# ═════════════════════════════════════════════════════════════════════════════
async def u_contests(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("🎯 مسابقه قیمت‌پیش‌بینی", callback_data="contest_price")],
        [InlineKeyboardButton("📊 مسابقه چارت", callback_data="contest_chart")],
        [InlineKeyboardButton("🕯 مسابقه کندل", callback_data="contest_candle")],
        back_btn("home")[0],
    ]
    await edit(q, "🎯 <b>مسابقه‌ها</b>\nانتخاب کن:", kb)

async def contest_price_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    c = get_active_contest(db)
    if not c:
        await edit(q, "❌ الان مسابقه‌ای فعال نیست.", back_btn("u_contests"))
        return ConversationHandler.END
    ends = datetime.fromisoformat(c["ends_at"]).strftime("%H:%M")
    custom_q = c.get("question", "").strip()
    caption = (
        f"🎯 <b>مسابقه قیمت‌پیش‌بینی</b>\n"
        f"{(custom_q + chr(10)) if custom_q else ''}"
        f"📌 نماد: <b>{c['symbol']}</b>\n"
        f"⏰ پایان: <b>{ends}</b>\n\n"
        f"🏆 نزدیک‌ترین جواب ۵ امتیاز می‌گیرد.\n"
        f"قیمت پیش‌بینی‌ات رو وارد کن:"
    )
    if c.get("photo_file_id"):
        await q.message.reply_photo(
            photo=c["photo_file_id"],
            caption=caption,
            reply_markup=InlineKeyboardMarkup(back_btn("u_contests")),
            parse_mode="HTML",
        )
        try:
            await edit(q, "📩 جزئیات مسابقه برات ارسال شد. حالا قیمت پیش‌بینی‌ات رو بفرست:", back_btn("u_contests"))
        except Exception:
            pass
    else:
        await edit(q, caption, back_btn("u_contests"))
    return GUESS_PRICE

async def contest_price_guess(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    db = load_db()
    try:
        guess = float(update.message.text.strip())
        result = add_guess(db, update.effective_user.id, guess)
        save_db(db)
        msgs = {
            "OK": f"✅ حدس <b>{guess}</b> ثبت شد!",
            "NO_ACTIVE": "❌ مسابقه‌ای فعال نیست.",
            "EXPIRED": "❌ مسابقه تموم شده.",
            "ALREADY": "⚠️ قبلاً ثبت کردی.",
        }
        await send(update, msgs.get(result, "خطا"), back_btn("u_contests"))
    except ValueError:
        await send(update, "❌ عدد معتبر وارد کن:")
        return GUESS_PRICE
    return ConversationHandler.END

async def contest_chart_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    ch = db.get("chart_contest", {})
    if not ch.get("active"):
        await edit(q, "❌ مسابقه چارتی فعال نیست.", back_btn("u_contests"))
        return ConversationHandler.END
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("📈 صعودی", callback_data="chart_guess_UP"),
         InlineKeyboardButton("📉 نزولی", callback_data="chart_guess_DOWN"),
         InlineKeyboardButton("➡️ خنثی", callback_data="chart_guess_FLAT")],
        back_btn("u_contests")[0],
    ]
    text = f"📊 <b>مسابقه چارت</b>\n{ch.get('question','جهت بعدی بازار؟')}\n\n✅ جواب درست ۵ امتیاز دارد."
    if ch.get("photo_file_id"):
        await q.message.reply_photo(
            photo=ch["photo_file_id"],
            caption=text,
            reply_markup=InlineKeyboardMarkup(kb),
            parse_mode="HTML",
        )
        try:
            await edit(q, "📩 سؤال و عکس مسابقه چارت برات ارسال شد.", back_btn("u_contests"))
        except Exception:
            pass
    else:
        await edit(q, text, kb)
    return CHART_GUESS

async def chart_guess_btn(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    choice = q.data.replace("chart_guess_", "")
    db = load_db()
    db.setdefault("chart_contest", {}).setdefault("answers", []).append(
        {"user_id": q.from_user.id, "choice": choice}
    )
    save_db(db)
    await edit(q, f"✅ جواب <b>{choice}</b> ثبت شد!", back_btn("u_contests"))
    return ConversationHandler.END

async def contest_candle_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    cn = db.get("candle_contest", {})
    if not cn.get("active"):
        await edit(q, "❌ مسابقه کندلی فعال نیست.", back_btn("u_contests"))
        return ConversationHandler.END
    await edit(q,
        f"🕯 <b>مسابقه کندل</b>\nقیمت بسته شدن کندل رو حدس بزن:",
        back_btn("u_contests"))
    return CANDLE_GUESS

async def candle_guess_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        guess = float(update.message.text.strip())
        db = load_db()
        db.setdefault("candle_contest", {}).setdefault("answers", []).append(
            {"user_id": update.effective_user.id, "guess": guess}
        )
        save_db(db)
        await send(update, f"✅ حدس <b>{guess}</b> ثبت شد!", back_btn("u_contests"))
    except ValueError:
        await send(update, "❌ عدد معتبر:")
        return CANDLE_GUESS
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# USER — REFERRAL
# ═════════════════════════════════════════════════════════════════════════════
async def u_referral(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    uid = str(q.from_user.id)
    db = load_db()
    ur = db.setdefault("user_referrals", {})
    if uid not in ur:
        ur[uid] = {"code": uuid.uuid4().hex[:6].upper(), "invited": [], "points": 0}
        save_db(db)
    data = ur[uid]
    link = f"https://t.me/{BOT_USERNAME}?start={data['code']}"
    text = (
        f"👥 <b>لینک معرف تو</b>\n\n"
        f"🔗 <code>{link}</code>\n\n"
        f"👤 تعداد دعوت‌شده: <b>{len(data['invited'])}</b>\n"
        f"⭐️ امتیاز رفرال: <b>{data['points']}</b>\n\n"
        f"<i>هر ۵ نفر دعوت = +۲ امتیاز</i>"
    )
    await edit(q, text, back_btn("home"))

# ═════════════════════════════════════════════════════════════════════════════
# USER — REWARDS
# ═════════════════════════════════════════════════════════════════════════════
async def u_rewards(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    uid = str(q.from_user.id)
    db = load_db()
    pts = db.get("user_points", {}).get(uid, 0)
    items = db.get("settings", {}).get("rewardItems", [])
    text = f"🎁 <b>فروشگاه جوایز</b>\n⭐️ امتیاز تو: <b>{pts}</b>\n\n"
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ]
    for item in items:
        can = "✅" if pts >= item["points"] else "🔒"
        kb.append([InlineKeyboardButton(
            f"{can} {item['name']} ({item['points']} امتیاز)",
            callback_data=f"redeem_{item['id']}"
        )])
    kb += back_btn("home")
    await edit(q, text, kb)

async def redeem_reward(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    rid = int(q.data.split("_")[1])
    uid = str(q.from_user.id)
    db = load_db()
    pts = db.get("user_points", {}).get(uid, 0)
    items = db.get("settings", {}).get("rewardItems", [])
    item = next((i for i in items if i["id"] == rid), None)
    if not item:
        await q.answer("❌ جایزه پیدا نشد"); return
    if pts < item["points"]:
        await q.answer(f"❌ امتیاز کافی نداری ({pts}/{item['points']})", show_alert=True); return
    db.setdefault("user_points", {})[uid] = pts - item["points"]
    save_db(db)
    await edit(q, f"✅ جایزه <b>{item['name']}</b> دریافت شد!\n\nادمین به‌زودی باهات تماس می‌گیره.", back_btn("u_rewards"))

# ═════════════════════════════════════════════════════════════════════════════
# USER — EDUCATION
# ═════════════════════════════════════════════════════════════════════════════
async def u_edu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    cats = list(set(l["category"] for l in db.get("lessons", [])))
    if not cats:
        await edit(q, "📚 هنوز درسی اضافه نشده.", back_btn("home")); return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ] + [[InlineKeyboardButton(f"📂 {c}", callback_data=f"edu_cat_{c}")] for c in cats]
    kb += back_btn("home")
    await edit(q, "📚 <b>کتابخانه آموزشی</b>\nدسته‌بندی رو انتخاب کن:", kb)

async def edu_cat(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    cat = q.data.replace("edu_cat_", "")
    uid = str(q.from_user.id)
    db = load_db()
    # check vip
    is_vip_user = any(
        o.get("user_id") == q.from_user.id and o.get("status") == "approved"
        for o in db.get("vip_orders", [])
    )
    lessons = [l for l in db.get("lessons", []) if l["category"] == cat]
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ]
    for l in lessons:
        lock = "🔒" if l.get("vip") == "1" and not is_vip_user else "📖"
        kb.append([InlineKeyboardButton(f"{lock} {l['title']}", callback_data=f"edu_lesson_{l['id']}")])
    kb += [[InlineKeyboardButton("🔙 دسته‌ها", callback_data="u_edu")]]
    await edit(q, f"📂 <b>{cat}</b>", kb)

async def edu_lesson(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    lid = int(q.data.split("_")[2])
    db = load_db()
    is_vip_user = any(
        o.get("user_id") == q.from_user.id and o.get("status") == "approved"
        for o in db.get("vip_orders", [])
    )
    for l in db.get("lessons", []):
        if l["id"] == lid:
            if l.get("vip") == "1" and not is_vip_user:
                await q.answer("🔒 این درس فقط برای VIP است!", show_alert=True); return
            l["views"] = l.get("views", 0) + 1
            save_db(db)
            cat = l.get("category", "")
            await edit(q,
                f"📖 <b>{l['title']}</b>\n\n{l['text']}\n\n👁 {l['views']} بازدید",
                [[InlineKeyboardButton("🔙 بازگشت", callback_data=f"edu_cat_{cat}")]])
            return

# ═════════════════════════════════════════════════════════════════════════════
# USER — SUPPORT / FAQ
# ═════════════════════════════════════════════════════════════════════════════
async def u_support(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q,
        "🎫 <b>پشتیبانی</b>\n\nمشکلت رو با @VordexFX_Support در میان بذار یا پیام مستقیم بده.",
        back_btn("home"))

async def u_faq(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    faqs = db.get("faq", [])
    if not faqs:
        await edit(q, "❓ هنوز سوالی اضافه نشده.", back_btn("home")); return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ] + [[InlineKeyboardButton(f"❓ {f['q']}", callback_data=f"faq_{i}")] for i, f in enumerate(faqs)]
    kb += back_btn("home")
    await edit(q, "❓ <b>سوالات متداول</b>", kb)

async def faq_answer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    idx = int(q.data.split("_")[1])
    db = load_db()
    faqs = db.get("faq", [])
    if idx < len(faqs):
        f = faqs[idx]
        await edit(q, f"❓ <b>{f['q']}</b>\n\n💬 {f['a']}", back_btn("u_faq"))

# ═════════════════════════════════════════════════════════════════════════════
# USER — LEADERBOARD
# ═════════════════════════════════════════════════════════════════════════════
async def u_leaderboard(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    pts = db.get("user_points", {})
    top = sorted(pts.items(), key=lambda x: x[1], reverse=True)[:10]
    medals = ["🥇","🥈","🥉"]
    text = "🏆 <b>لیدربورد TOP 10</b>\n\n"
    for i, (uid, p) in enumerate(top):
        m = medals[i] if i < 3 else f"{i+1}."
        text += f"{m} <code>{uid}</code> — <b>{p}</b> امتیاز\n"
    await edit(q, text, back_btn("home"))

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — APPROVE / REJECT PAYMENT
# ═════════════════════════════════════════════════════════════════════════════
async def admin_approve(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id):
        await q.answer("❌ دسترسی ندارید", show_alert=True); return
    order_id = q.data.replace("ap_", "")
    db = load_db()
    for o in db.get("vip_orders", []):
        if o["order_id"] == order_id:
            uid = o["user_id"]
            o["status"] = "approved"
            o["vip_active"] = True
            days = db.get("saas_config", {}).get("auto_vip_days", 30)
            expire = datetime.utcnow() + timedelta(days=days)
            o["expires_at"] = expire.isoformat()
            invite_url = None
            try:
                link = await ctx.bot.create_chat_invite_link(
                    chat_id=PRIVATE_CHANNEL_ID,
                    member_limit=1,
                )
                invite_url = getattr(link, "invite_link", None)
            except Exception:
                invite_url = None
            set_vip(str(uid), days, invite_url)
            save_db(db)
            try:
                await ctx.bot.send_message(
                    chat_id=uid,
                    text=(
                        f"👑 VIP شما فعال شد!\n"
                        f"⏳ مدت: {days} روز\n"
                        f"🔗 لینک ورود: {invite_url if invite_url else 'خطا در ساخت لینک'}"
                    ),
                )
            except Exception:
                pass
            await edit(q, f"✅ سفارش <code>{order_id}</code> تأیید شد.", back_btn("a_pending"))
            return
    await q.answer("❌ سفارش پیدا نشد", show_alert=True)

async def admin_reject(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id):
        await q.answer("❌ دسترسی ندارید", show_alert=True); return
    order_id = q.data.replace("re_", "")
    db = load_db()
    for o in db.get("vip_orders", []):
        if o["order_id"] == order_id:
            uid = o["user_id"]
            o["status"] = "rejected"
            save_db(db)
            try:
                await ctx.bot.send_message(
                    chat_id=uid,
                    text="❌ سفارش اشتراک شما توسط ادمین رد شد. برای پیگیری به پشتیبانی پیام بده.",
                )
            except Exception:
                pass
            await edit(q, f"❌ سفارش <code>{order_id}</code> رد شد.", back_btn("a_pending"))
            return
    await q.answer("❌ سفارش پیدا نشد", show_alert=True)

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — HOME
# ═════════════════════════════════════════════════════════════════════════════
async def admin_home(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id):
        await q.answer("❌ دسترسی ندارید", show_alert=True); return
    await edit(q, "🛠 <b>پنل ادمین</b>", admin_home_kb())

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — SIGNAL FLOW
# ═════════════════════════════════════════════════════════════════════════════
async def a_signal(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): await q.answer("❌", show_alert=True); return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ] + [[InlineKeyboardButton(s, callback_data=f"sig_sym_{s}")] for s in SYMBOLS_LIST]
    kb += back_btn("admin_home")
    await edit(q, "📡 <b>ارسال سیگنال</b>\nنماد رو انتخاب کن:", kb)
    return SIG_SYMBOL

async def sig_symbol(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["sig"] = {"symbol": q.data.replace("sig_sym_", "")}
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("🟢 BUY", callback_data="sig_type_buy"),
         InlineKeyboardButton("🔴 SELL", callback_data="sig_type_sell")]
    ]
    await edit(q, f"📌 نماد: <b>{ctx.user_data['sig']['symbol']}</b>\nنوع سیگنال:", kb)
    return SIG_ENTRY

async def sig_type(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["sig"]["type"] = q.data.replace("sig_type_", "")
    await edit(q, "📍 قیمت ورود (Entry) رو وارد کن:", back_btn("a_signal"))
    return SIG_ENTRY

async def sig_entry(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["sig"]["entry"] = update.message.text.strip()
    await send(update, "🎯 اهداف TP رو وارد کن (با کاما جدا کن):\nمثال: <code>1920, 1925, 1930</code>")
    return SIG_TP

async def sig_tp(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["sig"]["tp"] = [t.strip() for t in update.message.text.split(",")]
    await send(update, "🛑 حد ضرر (SL) رو وارد کن:")
    return SIG_SL

async def sig_sl(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["sig"]["sl"] = update.message.text.strip()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("0.5%", callback_data="sig_risk_0.5"),
         InlineKeyboardButton("1%", callback_data="sig_risk_1"),
         InlineKeyboardButton("2%", callback_data="sig_risk_2")],
        [InlineKeyboardButton("✏️ دستی", callback_data="sig_risk_manual")]
    ]
    await send(update, "⚡️ درصد ریسک:", kb)
    return SIG_RISK

async def sig_risk_btn(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    val = q.data.replace("sig_risk_", "")
    if val == "manual":
        await edit(q, "⚡️ درصد ریسک رو تایپ کن:"); return SIG_RISK
    ctx.user_data["sig"]["risk"] = val
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("📢 عمومی", callback_data="sig_target_عمومی"),
         InlineKeyboardButton("🔒 خصوصی", callback_data="sig_target_خصوصی"),
         InlineKeyboardButton("🔁 هر دو", callback_data="sig_target_هر دو")]
    ]
    await edit(q, "📤 ارسال به:", kb)
    return SIG_TARGET

async def sig_risk_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["sig"]["risk"] = update.message.text.strip()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("📢 عمومی", callback_data="sig_target_عمومی"),
         InlineKeyboardButton("🔒 خصوصی", callback_data="sig_target_خصوصی"),
         InlineKeyboardButton("🔁 هر دو", callback_data="sig_target_هر دو")]
    ]
    await send(update, "📤 ارسال به:", kb)
    return SIG_TARGET

async def sig_target(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    target = q.data.replace("sig_target_", "")
    s = ctx.user_data["sig"]
    signal = create_signal(s["symbol"], s["entry"], s["tp"], s["sl"], s.get("type","buy"), s.get("risk","1"))
    errors = await send_signal(ctx.bot, signal, target, PUBLIC_CHANNEL_ID, PRIVATE_CHANNEL_ID)
    if errors:
        await edit(q, f"⚠️ ارسال با خطا:\n" + "\n".join(errors), back_btn("admin_home"))
    else:
        await edit(q, "✅ سیگنال ارسال شد!", back_btn("admin_home"))
    add_admin_log(q.from_user.id, "send_signal", str(s))
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — VIP SETTINGS
# ═════════════════════════════════════════════════════════════════════════════
async def a_vip_settings(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    db = load_db()
    s = db.get("vip_settings", {})
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("💰 تغییر قیمت", callback_data="vip_set_price")],
        [InlineKeyboardButton("💳 تغییر شماره کارت", callback_data="vip_set_card")],
        [InlineKeyboardButton("👤 تغییر نام صاحب کارت", callback_data="vip_set_owner")],
        back_btn("admin_home")[0],
    ]
    await edit(q,
        f"💳 <b>تنظیمات VIP</b>\n\n"
        f"💰 قیمت: <b>{s.get('price',0):,}</b>\n"
        f"💳 کارت: <code>{s.get('card_number','—')}</code>\n"
        f"👤 نام: <b>{s.get('owner_name','—')}</b>",
        kb)
    return VIP_FIELD

async def vip_field_select(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    field = q.data.replace("vip_set_", "")
    ctx.user_data["vip_field"] = field
    labels = {"price": "💰 قیمت جدید (عدد):", "card": "💳 شماره کارت جدید:", "owner": "👤 نام صاحب کارت:"}
    await edit(q, labels.get(field, "مقدار جدید:"), back_btn("a_vip_settings"))
    return VIP_FIELD

async def vip_field_value(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    field = ctx.user_data.get("vip_field")
    val = update.message.text.strip()
    db = load_db()
    db.setdefault("vip_settings", {})
    if field == "price":
        db["vip_settings"]["price"] = int(val)
    elif field == "card":
        db["vip_settings"]["card_number"] = val
    elif field == "owner":
        db["vip_settings"]["owner_name"] = val
    save_db(db)
    await send(update, "✅ بروزرسانی شد!", back_btn("admin_home"))
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — DISCOUNT
# ═════════════════════════════════════════════════════════════════════════════
async def a_disc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("➕ ساخت کد جدید", callback_data="disc_create")],
        [InlineKeyboardButton("📋 لیست کدها", callback_data="disc_list")],
        [InlineKeyboardButton("📤 ارسال کد به کاربر", callback_data="disc_send")],
        back_btn("admin_home")[0],
    ]
    await edit(q, "🎟 <b>مدیریت کدهای تخفیف</b>", kb)

async def disc_create_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("10%", callback_data="disc_pct_10"),
         InlineKeyboardButton("20%", callback_data="disc_pct_20"),
         InlineKeyboardButton("30%", callback_data="disc_pct_30")],
        [InlineKeyboardButton("50%", callback_data="disc_pct_50"),
         InlineKeyboardButton("100%", callback_data="disc_pct_100")],
        back_btn("a_disc")[0],
    ]
    await edit(q, "🎟 درصد تخفیف رو انتخاب کن:", kb)
    return DISC_PCT

async def disc_pct_select(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    pct = int(q.data.replace("disc_pct_", ""))
    code = f"OFF{pct}-{uuid.uuid4().hex[:6].upper()}"
    db = load_db()
    db.setdefault("discount_pools", {}).setdefault(str(pct), []).append({
        "code": code, "percent": pct,
        "expires_at": (datetime.utcnow() + timedelta(days=30)).isoformat(),
        "used": False, "assigned_to": None
    })
    save_db(db)
    await edit(q, f"✅ کد ساخته شد:\n<code>{code}</code>", back_btn("a_disc"))
    return ConversationHandler.END

async def disc_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    text = "📋 <b>کدهای تخفیف فعال</b>\n\n"
    total = 0
    for pct, codes in db.get("discount_pools", {}).items():
        active = [c for c in codes if not c.get("used")]
        if active:
            text += f"<b>{pct}%</b> ({len(active)} کد):\n"
            for c in active[:3]:
                text += f"  <code>{c['code']}</code>\n"
            if len(active) > 3:
                text += f"  ... و {len(active)-3} کد دیگه\n"
            total += len(active)
    if not total:
        text += "هیچ کد فعالی وجود ندارد."
    await edit(q, text, back_btn("a_disc"))

async def disc_send_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "👤 آیدی عددی کاربر رو وارد کن:", back_btn("a_disc"))
    return DISC_SEND_UID

async def disc_send_uid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["disc_uid"] = update.message.text.strip()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("10%", callback_data="dsend_pct_10"),
         InlineKeyboardButton("20%", callback_data="dsend_pct_20"),
         InlineKeyboardButton("30%", callback_data="dsend_pct_30")],
        [InlineKeyboardButton("50%", callback_data="dsend_pct_50"),
         InlineKeyboardButton("100%", callback_data="dsend_pct_100")],
    ]
    await send(update, "🎟 درصد تخفیف:", kb)
    return DISC_SEND_PCT

async def disc_send_pct(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    pct = q.data.replace("dsend_pct_", "")
    uid = int(ctx.user_data["disc_uid"])
    db = load_db()
    pool = db.get("discount_pools", {}).get(pct, [])
    available = [c for c in pool if not c.get("used") and not c.get("assigned_to")]
    if not available:
        await edit(q, f"❌ کدی با {pct}% موجود نیست.", back_btn("a_disc"))
        return ConversationHandler.END
    code = available[0]
    code["assigned_to"] = uid
    save_db(db)
    try:
        await ctx.bot.send_message(
            chat_id=uid,
            text=(
                f"🎟 کد تخفیف ویژه برای شما ارسال شد!\n"
                f"درصد تخفیف: <b>{pct}%</b>\n"
                f"کد: <code>{code['code']}</code>"
            ),
            parse_mode="HTML",
        )
        await edit(q, f"✅ کد <code>{code['code']}</code> برای کاربر {uid} ارسال شد.", back_btn("a_disc"))
    except Exception as e:
        await edit(q, f"❌ خطا در ارسال: {e}", back_btn("a_disc"))
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — EDUCATION
# ═════════════════════════════════════════════════════════════════════════════
async def a_edu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("➕ افزودن درس جدید", callback_data="edu_add")],
        [InlineKeyboardButton("📋 لیست دروس", callback_data="edu_admin_list")],
        back_btn("admin_home")[0],
    ]
    await edit(q, "📚 <b>مدیریت آموزش</b>", kb)

async def edu_add_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q,
        "📚 درس رو با فرمت زیر ارسال کن:\n\n"
        "<code>عنوان | دسته‌بندی | متن درس | vip(1/0)</code>\n\n"
        "مثال:\n<code>پرایس اکشن | آموزش تکنیکال | متن درس... | 0</code>",
        back_btn("a_edu"))
    return LESSON_INPUT

async def edu_add_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    raw = update.message.text.strip()
    parts = [p.strip() for p in raw.split("|")]
    if len(parts) < 2:
        await send(update, "❌ فرمت اشتباه. دوباره امتحان کن:"); return LESSON_INPUT
    db = load_db()
    lesson = {
        "id": len(db.get("lessons", [])) + 1,
        "title": parts[0],
        "category": parts[1] if len(parts) > 1 else "general",
        "text": parts[2] if len(parts) > 2 else "",
        "vip": parts[3] if len(parts) > 3 else "0",
        "views": 0
    }
    db.setdefault("lessons", []).append(lesson)
    save_db(db)
    await send(update, f"✅ درس «{lesson['title']}» اضافه شد!", back_btn("admin_home"))
    return ConversationHandler.END

async def edu_admin_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    lessons = db.get("lessons", [])
    if not lessons:
        await edit(q, "📚 هیچ درسی ثبت نشده.", back_btn("a_edu")); return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ]
    for l in lessons[-20:]:
        vip_tag = " 🔒" if l.get("vip") == "1" else ""
        kb.append([InlineKeyboardButton(f"🗑 {l['title']}{vip_tag}", callback_data=f"edu_del_{l['id']}")])
    kb += back_btn("a_edu")
    await edit(q, "📋 <b>لیست دروس</b> (کلیک برای حذف):", kb)

async def edu_del(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    lid = int(q.data.split("_")[2])
    db = load_db()
    db["lessons"] = [l for l in db.get("lessons", []) if l["id"] != lid]
    save_db(db)
    await q.answer("🗑 درس حذف شد", show_alert=True)
    await edu_admin_list(update, ctx)

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — CONTEST
# ═════════════════════════════════════════════════════════════════════════════
async def a_contest(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("🚀 شروع مسابقه قیمت", callback_data="contest_start")],
        [InlineKeyboardButton("🏁 پایان مسابقه قیمت", callback_data="contest_end")],
        [InlineKeyboardButton("📊 شروع مسابقه چارت", callback_data="chart_start")],
        [InlineKeyboardButton("🏁 پایان مسابقه چارت", callback_data="chart_end")],
        [InlineKeyboardButton("🕯 شروع مسابقه کندل", callback_data="candle_start")],
        [InlineKeyboardButton("🏁 پایان مسابقه کندل", callback_data="candle_end")],
        back_btn("admin_home")[0],
    ]
    await edit(q, "🎯 <b>مدیریت مسابقه‌ها</b>", kb)

async def contest_start_sym(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ] + [[InlineKeyboardButton(s, callback_data=f"cstart_sym_{s}")] for s in SYMBOLS_LIST]
    await edit(q, "📌 نماد مسابقه قیمت را انتخاب کن:", kb)
    return CONTEST_SYMBOL

async def contest_start_sym_sel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["contest_sym"] = q.data.replace("cstart_sym_", "")
    await edit(
        q,
        "🖼 اگر می‌خواهی مسابقه قیمت همراه عکس ارسال شود، همین حالا عکس را همراه کپشن دلخواه بفرست.\nاگر عکس نمی‌خواهی روی «بدون عکس» بزن.",
        [
            [InlineKeyboardButton("⏭ بدون عکس", callback_data="contest_price_media_skip")],
            back_btn("a_contest")[0],
        ],
    )
    return CONTEST_PRICE_MEDIA

async def contest_price_media_skip(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["contest_price_photo"] = None
    ctx.user_data["contest_price_question"] = ""
    await edit(q, "⏱ مدت مسابقه را انتخاب کن:", [
        [InlineKeyboardButton("1 ساعت", callback_data="cdur_60"),
         InlineKeyboardButton("6 ساعت", callback_data="cdur_360"),
         InlineKeyboardButton("24 ساعت", callback_data="cdur_1440")],
        back_btn("a_contest")[0],
    ])
    return CONTEST_DUR

async def contest_price_media_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.message.photo:
        ctx.user_data["contest_price_photo"] = update.message.photo[-1].file_id
        ctx.user_data["contest_price_question"] = (update.message.caption or "").strip()
    else:
        ctx.user_data["contest_price_photo"] = None
        ctx.user_data["contest_price_question"] = update.message.text.strip()
    await send(update, "⏱ مدت مسابقه را انتخاب کن:", [
        [InlineKeyboardButton("1 ساعت", callback_data="cdur_60"),
         InlineKeyboardButton("6 ساعت", callback_data="cdur_360"),
         InlineKeyboardButton("24 ساعت", callback_data="cdur_1440")],
        back_btn("a_contest")[0],
    ])
    return CONTEST_DUR

async def contest_start_dur(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    dur = int(q.data.replace("cdur_", ""))
    db = load_db()
    try:
        c = start_contest(
            db,
            ctx.user_data["contest_sym"],
            dur,
            question=ctx.user_data.get("contest_price_question", ""),
            photo_file_id=ctx.user_data.get("contest_price_photo"),
        )
        save_db(db)
        await edit(
            q,
            f"✅ مسابقه قیمت <b>{c['symbol']}</b> شروع شد!\n⏰ پایان: {dur} دقیقه دیگه\n🏆 نزدیک‌ترین جواب درست ۵ امتیاز می‌گیرد.",
            back_btn("a_contest"),
        )
    except ValueError as e:
        await edit(q, f"❌ {e}", back_btn("a_contest"))
    return ConversationHandler.END

async def contest_end_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "💲 قیمت نهایی را وارد کن:", back_btn("a_contest"))
    return CONTEST_END_PRICE

async def contest_end_price(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        final = float(update.message.text.strip())
        db = load_db()
        contest, results = end_contest(db, final)
        save_db(db)
        if not contest:
            await send(update, "❌ مسابقه‌ای فعال نیست.")
            return ConversationHandler.END
        winners = [r for r in results if int(r.get("points", 0)) == 5]
        text = f"🏁 <b>مسابقه قیمت تموم شد!</b>\n\n💲 قیمت نهایی: <b>{final}</b>\n"
        if winners:
            text += f"🏆 تعداد برنده‌ها: <b>{len(winners)}</b> نفر (+5 امتیاز)\n\n"
            for idx, r in enumerate(winners[:10], start=1):
                text += f"{idx}. <code>{r['uid']}</code> — حدس: {r['guess']}\n"
        else:
            text += "هیچ برنده‌ای ثبت نشد."
        await send(update, text, back_btn("a_contest"))
    except ValueError:
        await send(update, "❌ عدد معتبر وارد کن:")
        return CONTEST_END_PRICE
    return ConversationHandler.END

async def chart_contest_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(
        q,
        "📊 سوال مسابقه چارت را بنویس یا یک عکس همراه با کپشن سؤال بفرست.\n🏆 جواب درست ۵ امتیاز دارد.",
        back_btn("a_contest"),
    )
    return CHART_START_INPUT

async def chart_contest_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    db = load_db()
    if update.message.photo:
        file_id = update.message.photo[-1].file_id
        question = (update.message.caption or "جهت بعدی بازار؟").strip()
        db["chart_contest"] = {"active": True, "question": question, "photo_file_id": file_id, "answers": []}
    else:
        question = update.message.text.strip()
        db["chart_contest"] = {"active": True, "question": question, "photo_file_id": None, "answers": []}
    save_db(db)
    await send(update, "✅ مسابقه چارت شروع شد!\n🖼 اگر عکس فرستاده باشی به همراه سؤال به کاربران نمایش داده می‌شود.", back_btn("a_contest"))
    return ConversationHandler.END

async def chart_contest_end(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "✅ جواب صحیح (UP/DOWN/FLAT) را وارد کن:", back_btn("a_contest"))
    return CHART_END_ANSWER

async def chart_end_answer(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    correct = update.message.text.strip().upper()
    db = load_db()
    answers = db.get("chart_contest", {}).get("answers", [])
    pts = db.setdefault("user_points", {})
    winners = 0
    seen = set()
    for a in answers:
        uid = str(a["user_id"])
        if uid in seen:
            continue
        seen.add(uid)
        if a["choice"].upper() == correct:
            pts[uid] = pts.get(uid, 0) + 5
            winners += 1
    db.setdefault("chart_contest", {})["active"] = False
    save_db(db)
    await send(update, f"🏁 مسابقه چارت تموم شد!\n✅ جواب: <b>{correct}</b>\n🏆 برندگان: <b>{winners}</b> نفر (+5 امتیاز)", back_btn("a_contest"))
    return ConversationHandler.END

async def candle_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    db = load_db()
    db["candle_contest"] = {"active": True, "answers": []}
    save_db(db)
    await edit(q, "✅ مسابقه کندل شروع شد!\nکاربران می‌تونن حدس بزنن.", back_btn("a_contest"))

async def candle_end_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "💲 قیمت بسته‌شدن کندل رو وارد کن:", back_btn("a_contest"))
    return CANDLE_END_PRICE

async def candle_end_price(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        close = float(update.message.text.strip())
        db = load_db()
        answers = db.get("candle_contest", {}).get("answers", [])
        pts = db.setdefault("user_points", {})
        ranked = sorted(answers, key=lambda a: abs(a["guess"] - close))
        reward_map = {0: 20, 1: 15, 2: 10}
        for i, a in enumerate(ranked):
            uid = str(a["user_id"])
            r = reward_map.get(i, 5 if i < 10 else 1)
            pts[uid] = pts.get(uid, 0) + r
        db["candle_contest"]["active"] = False
        save_db(db)
        text = f"🏁 مسابقه کندل تموم شد!\n💲 قیمت: <b>{close}</b>\n\n"
        medals = ["🥇","🥈","🥉"]
        for i, a in enumerate(ranked[:5]):
            r = reward_map.get(i, 5)
            m = medals[i] if i < 3 else f"{i+1}."
            text += f"{m} <code>{a['user_id']}</code> — حدس: {a['guess']} (+{r})\n"
        await send(update, text, back_btn("a_contest"))
    except ValueError:
        await send(update, "❌ عدد معتبر:"); return CANDLE_END_PRICE
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — MISSIONS
# ═════════════════════════════════════════════════════════════════════════════
async def a_missions(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    db = load_db()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("➕ مأموریت جدید", callback_data="mission_add")],
    ]
    for m in db.get("missions", []):
        kb.append([InlineKeyboardButton(f"🗑 {m['title']} (+{m['reward']})", callback_data=f"mission_del_{m['id']}")])
    kb += back_btn("admin_home")
    await edit(q, "🎯 <b>مأموریت‌ها</b>", kb)

async def mission_add_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await edit(q, "🎯 مأموریت رو با فرمت زیر بنویس:\n<code>عنوان | امتیاز</code>\n\nمثال:\n<code>برنده مسابقه شو | 50</code>",
               back_btn("a_missions"))
    return MISSION_INPUT

async def mission_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    raw = update.message.text.strip()
    if "|" not in raw:
        await send(update, "❌ فرمت اشتباه:"); return MISSION_INPUT
    title, reward = raw.split("|", 1)
    db = load_db()
    missions = db.get("missions", [])
    mid = max((m["id"] for m in missions), default=0) + 1
    missions.append({"id": mid, "title": title.strip(), "reward": int(reward.strip()), "active": True})
    db["missions"] = missions
    save_db(db)
    await send(update, f"✅ مأموریت «{title.strip()}» اضافه شد!", back_btn("admin_home"))
    return ConversationHandler.END

async def mission_del(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    mid = int(q.data.split("_")[2])
    db = load_db()
    db["missions"] = [m for m in db.get("missions", []) if m["id"] != mid]
    save_db(db)
    await q.answer("🗑 حذف شد", show_alert=True)
    await a_missions(update, ctx)

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — VIP EXTEND
# ═════════════════════════════════════════════════════════════════════════════
async def a_vip_ext(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("👤 تمدید یک کاربر", callback_data="vip_ext_one")],
        [InlineKeyboardButton("👥 تمدید همه کاربران", callback_data="vip_ext_all")],
        back_btn("admin_home")[0],
    ]
    await edit(q, "👑 <b>تمدید VIP</b>", kb)

async def vip_ext_one_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["vip_ext_mode"] = "one"
    await edit(q, "👤 آیدی عددی کاربر رو وارد کن:", back_btn("a_vip_ext"))
    return VIP_EXT_UID

async def vip_ext_all_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ctx.user_data["vip_ext_mode"] = "all"
    ctx.user_data["vip_ext_uid"] = None
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("7 روز", callback_data="vext_days_7"),
         InlineKeyboardButton("15 روز", callback_data="vext_days_15"),
         InlineKeyboardButton("30 روز", callback_data="vext_days_30")],
    ]
    await edit(q, "📅 چند روز تمدید شود؟", kb)
    return VIP_EXT_DAYS

async def vip_ext_uid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data["vip_ext_uid"] = update.message.text.strip()
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
        [InlineKeyboardButton("7 روز", callback_data="vext_days_7"),
         InlineKeyboardButton("15 روز", callback_data="vext_days_15"),
         InlineKeyboardButton("30 روز", callback_data="vext_days_30")],
    ]
    await send(update, "📅 چند روز تمدید شود؟", kb)
    return VIP_EXT_DAYS

async def vip_ext_days(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    days = int(q.data.replace("vext_days_", ""))

    mode = ctx.user_data.get("vip_ext_mode", "one")
    uid = ctx.user_data.get("vip_ext_uid")

    if mode == "all":
        db = load_db()
        vip_extend_all(db, days)
        save_db(db)
        await edit(q, f"✅ همه کاربران VIP {days} روز تمدید شدند.", back_btn("admin_home"))
        return ConversationHandler.END

    uid = int(uid)
    expire = datetime.utcnow() + timedelta(days=days)
    try:
        invite = await ctx.bot.create_chat_invite_link(
            chat_id=PRIVATE_CHANNEL_ID,
            member_limit=1,
            expire_date=expire,
        )
        link = invite.invite_link
    except Exception:
        link = None

    db = load_db()
    vip_extend_user(db, uid, days)
    save_db(db)

    try:
        await ctx.bot.send_message(
            chat_id=uid,
            text=(
                f"👑 VIP فعال شد!\n"
                f"⏳ مدت: {days} روز\n"
                f"🔗 لینک ورود: {link if link else 'خطا'}"
            ),
        )
    except Exception:
        pass

    await edit(q, f"✅ کاربر {uid} — {days} روز تمدید شد.", back_btn("admin_home"))
    return ConversationHandler.END

# ═════════════════════════════════════════════════════════════════════════════
# ADMIN — DASHBOARD / LOGS / LEADERBOARD / PENDING
# ═════════════════════════════════════════════════════════════════════════════
async def a_dashboard(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    db = load_db()
    signals = len(db.get("signals", []))
    broadcasts = len(db.get("broadcast_logs", []))
    discounts = sum(len(v) for v in db.get("discount_pools", {}).values())
    orders = db.get("vip_orders", [])
    pending = sum(1 for o in orders if o.get("status") == "pending")
    approved = sum(1 for o in orders if o.get("status") == "approved")
    users = len(db.get("user_points", {}))
    await edit(q,
        f"📊 <b>داشبورد ادمین</b>\n\n"
        f"👥 کاربران فعال: <b>{users}</b>\n"
        f"💎 VIP فعال: <b>{approved}</b>\n"
        f"⏳ پرداخت معلق: <b>{pending}</b>\n"
        f"📡 سیگنال‌ها: <b>{signals}</b>\n"
        f"📣 بردکست‌ها: <b>{broadcasts}</b>\n"
        f"🎟 کدهای تخفیف: <b>{discounts}</b>\n"
        f"🎯 مأموریت‌ها: <b>{len(db.get('missions',[]))}</b>\n"
        f"📚 دروس: <b>{len(db.get('lessons',[]))}</b>",
        back_btn("admin_home"))

async def a_logs(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    db = load_db()
    logs = db.get("admin_logs", [])[-10:]
    text = "📜 <b>آخرین لاگ‌های ادمین</b>\n\n"
    for l in reversed(logs):
        text += f"🕐 {l['time'][:16]} | {l['action']}\n"
    await edit(q, text or "هیچ لاگی وجود ندارد.", back_btn("admin_home"))

async def a_leaderboard(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    await u_leaderboard(update, ctx)

async def a_pending(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    if not is_admin(q.from_user.id): return
    db = load_db()
    pending = [o for o in db.get("vip_orders", []) if o.get("status") == "pending"]
    if not pending:
        await edit(q, "✅ هیچ پرداخت معلقی وجود ندارد.", back_btn("admin_home")); return
    kb = [
        [InlineKeyboardButton("🚀 ورود به اپ حرفه‌ای", web_app=WebAppInfo(url="https://YOUR-DOMAIN.com/webapp/"))],
    ]
    for o in pending:
        kb.append([
            InlineKeyboardButton(f"✅ تأیید {o['order_id']}", callback_data=f"ap_{o['order_id']}"),
            InlineKeyboardButton(f"❌ رد {o['order_id']}", callback_data=f"re_{o['order_id']}"),
        ])
    kb += back_btn("admin_home")
    text = f"📥 <b>{len(pending)} پرداخت معلق</b>\n\n"
    for o in pending:
        text += f"👤 <code>{o['user_id']}</code> | 💰 {o['price']:,} | 🎟 {o.get('coupon','—')}\n"
    await edit(q, text, kb)

# ═════════════════════════════════════════════════════════════════════════════
# VIP EXTEND HELPERS (referenced from main bot.py)
# ═════════════════════════════════════════════════════════════════════════════

def vip_extend_user(db, user_id, days):
    uid = str(user_id)
    now = datetime.now()
    db.setdefault("vip_users", {})
    if uid in db["vip_users"]:
        exp = datetime.fromisoformat(db["vip_users"][uid]["expire"])
        new_exp = exp + timedelta(days=days)
    else:
        new_exp = now + timedelta(days=days)
    db["vip_users"][uid] = {"start": now.isoformat(), "expire": new_exp.isoformat()}

def vip_extend_all(db, days):
    db.setdefault("vip_users", {})
    for uid in db["vip_users"]:
        exp = datetime.fromisoformat(db["vip_users"][uid]["expire"])
        db["vip_users"][uid]["expire"] = (exp + timedelta(days=days)).isoformat()

# ═════════════════════════════════════════════════════════════════════════════
# MAIN
# ═════════════════════════════════════════════════════════════════════════════

# ═══════════════════════════════════════════════════════
# ADMIN — CONTEST STATS PANEL
# ═══════════════════════════════════════════════════════

from collections import Counter


def build_contest_stats(db):
    stats = {}

    # Price contest
    contests = db.get("contests", [])
    active = next((c for c in contests if c.get("active")), None)

    if active:
        participants = active.get("participants", {})
        stats["price"] = {
            "count": len(participants),
            "symbol": active.get("symbol"),
            "avg_guess": (
                sum([p["guess"] for p in participants.values()]) / len(participants)
                if participants else 0
            ),
        }

    # Chart contest
    chart = db.get("chart_contest", {})
    if chart:
        answers = chart.get("answers", [])
        counter = Counter([a["choice"] for a in answers])
        stats["chart"] = {
            "total": len(answers),
            "up": counter.get("UP", 0),
            "down": counter.get("DOWN", 0),
            "flat": counter.get("FLAT", 0),
        }

    return stats


async def a_contest_stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()

    db = load_db()
    stats = build_contest_stats(db)

    text = "📊 <b>Contest Statistics Panel</b>\n\n"

    if "price" in stats:
        p = stats["price"]
        text += f"💰 Price Contest\n"
        text += f"👥 Participants: {p['count']}\n"
        text += f"📊 Avg Guess: {round(p['avg_guess'], 5)}\n\n"

    if "chart" in stats:
        c = stats["chart"]
        text += f"📈 Chart Contest\n"
        text += f"Total Votes: {c['total']}\n"
        text += f"UP: {c['up']} | DOWN: {c['down']} | FLAT: {c['flat']}\n"

    await ctx.bot.send_message(chat_id=q.message.chat.id, text=text, parse_mode="HTML")


def main():
    app = Application.builder().token(BOT_TOKEN).build()

    # ── Conversation: خرید VIP
    buy_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(buy_has_coupon, pattern="^buy_has_coupon$"),
                      CallbackQueryHandler(buy_no_coupon, pattern="^buy_no_coupon$")],
        states={
            BUY_COUPON: [MessageHandler(filters.TEXT & ~filters.COMMAND, buy_coupon_text)],
            BUY_RECEIPT: [MessageHandler(filters.PHOTO | filters.TEXT, buy_receipt)],
        },
        fallbacks=[CallbackQueryHandler(home_callback, pattern="^home$")],
        per_message=False,
    )

    # ── Conversation: ماشین‌حساب ریسک
    calc_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(u_calc, pattern="^u_calc$")],
        states={
            CALC_SYMBOL: [CallbackQueryHandler(calc_sym, pattern="^calc_sym_")],
            CALC_BALANCE: [MessageHandler(filters.TEXT & ~filters.COMMAND, calc_balance)],
            CALC_RISK: [
                CallbackQueryHandler(calc_risk_btn, pattern="^calc_risk_"),
                MessageHandler(filters.TEXT & ~filters.COMMAND, calc_risk_text),
            ],
            CALC_ENTRY: [MessageHandler(filters.TEXT & ~filters.COMMAND, calc_entry)],
            CALC_SL: [MessageHandler(filters.TEXT & ~filters.COMMAND, calc_sl)],
        },
        fallbacks=[CallbackQueryHandler(home_callback, pattern="^home$")],
        per_message=False,
    )

    # ── Conversation: سیگنال ادمین
    signal_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(a_signal, pattern="^a_signal$")],
        states={
            SIG_SYMBOL: [CallbackQueryHandler(sig_symbol, pattern="^sig_sym_")],
            SIG_ENTRY: [
                CallbackQueryHandler(sig_type, pattern="^sig_type_"),
                MessageHandler(filters.TEXT & ~filters.COMMAND, sig_entry),
            ],
            SIG_TP: [MessageHandler(filters.TEXT & ~filters.COMMAND, sig_tp)],
            SIG_SL: [MessageHandler(filters.TEXT & ~filters.COMMAND, sig_sl)],
            SIG_RISK: [
                CallbackQueryHandler(sig_risk_btn, pattern="^sig_risk_"),
                MessageHandler(filters.TEXT & ~filters.COMMAND, sig_risk_text),
            ],
            SIG_TARGET: [CallbackQueryHandler(sig_target, pattern="^sig_target_")],
        },
        fallbacks=[CallbackQueryHandler(admin_home, pattern="^admin_home$")],
        per_message=False,
    )

    # ── Conversation: VIP Settings ادمین
    vip_set_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(a_vip_settings, pattern="^a_vip_settings$")],
        states={
            VIP_FIELD: [
                CallbackQueryHandler(vip_field_select, pattern="^vip_set_"),
                MessageHandler(filters.TEXT & ~filters.COMMAND, vip_field_value),
            ],
        },
        fallbacks=[CallbackQueryHandler(admin_home, pattern="^admin_home$")],
        per_message=False,
    )

    # ── Conversation: Discount ادمین
    disc_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(disc_create_start, pattern="^disc_create$"),
                      CallbackQueryHandler(disc_send_start, pattern="^disc_send$")],
        states={
            DISC_PCT: [CallbackQueryHandler(disc_pct_select, pattern="^disc_pct_")],
            DISC_SEND_UID: [MessageHandler(filters.TEXT & ~filters.COMMAND, disc_send_uid)],
            DISC_SEND_PCT: [CallbackQueryHandler(disc_send_pct, pattern="^dsend_pct_")],
        },
        fallbacks=[CallbackQueryHandler(a_disc, pattern="^a_disc$")],
        per_message=False,
    )

    # ── Conversation: آموزش ادمین
    edu_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(edu_add_start, pattern="^edu_add$")],
        states={
            LESSON_INPUT: [MessageHandler(filters.TEXT & ~filters.COMMAND, edu_add_input)],
        },
        fallbacks=[CallbackQueryHandler(a_edu, pattern="^a_edu$")],
        per_message=False,
    )

    # ── Conversation: مسابقه ادمین
    contest_conv = ConversationHandler(
        entry_points=[
            CallbackQueryHandler(contest_start_sym, pattern="^contest_start$"),
            CallbackQueryHandler(contest_end_start, pattern="^contest_end$"),
            CallbackQueryHandler(chart_contest_start, pattern="^chart_start$"),
            CallbackQueryHandler(chart_contest_end, pattern="^chart_end$"),
            CallbackQueryHandler(candle_end_start, pattern="^candle_end$"),
        ],
        states={
            CONTEST_SYMBOL: [CallbackQueryHandler(contest_start_sym_sel, pattern="^cstart_sym_")],
            CONTEST_PRICE_MEDIA: [
                CallbackQueryHandler(contest_price_media_skip, pattern="^contest_price_media_skip$"),
                MessageHandler(filters.PHOTO | (filters.TEXT & ~filters.COMMAND), contest_price_media_input),
            ],
            CONTEST_DUR: [CallbackQueryHandler(contest_start_dur, pattern="^cdur_")],
            CONTEST_END_PRICE: [MessageHandler(filters.TEXT & ~filters.COMMAND, contest_end_price)],
            CHART_START_INPUT: [MessageHandler(filters.PHOTO | (filters.TEXT & ~filters.COMMAND), chart_contest_input)],
            CHART_END_ANSWER: [MessageHandler(filters.TEXT & ~filters.COMMAND, chart_end_answer)],
            CANDLE_END_PRICE: [MessageHandler(filters.TEXT & ~filters.COMMAND, candle_end_price)],
        },
        fallbacks=[CallbackQueryHandler(a_contest, pattern="^a_contest$")],
        per_message=False,
    )

    # ── Conversation: مأموریت ادمین
    mission_conv = ConversationHandler(
        entry_points=[CallbackQueryHandler(mission_add_start, pattern="^mission_add$")],
        states={
            MISSION_INPUT: [MessageHandler(filters.TEXT & ~filters.COMMAND, mission_input)],
        },
        fallbacks=[CallbackQueryHandler(a_missions, pattern="^a_missions$")],
        per_message=False,
    )

    # ── Conversation: تمدید VIP ادمین
    vip_ext_conv = ConversationHandler(
        entry_points=[
            CallbackQueryHandler(vip_ext_one_start, pattern="^vip_ext_one$"),
            CallbackQueryHandler(vip_ext_all_start, pattern="^vip_ext_all$"),
        ],
        states={
            VIP_EXT_UID: [MessageHandler(filters.TEXT & ~filters.COMMAND, vip_ext_uid)],
            VIP_EXT_DAYS: [CallbackQueryHandler(vip_ext_days, pattern="^vext_days_")],
        },
        fallbacks=[CallbackQueryHandler(a_vip_ext, pattern="^a_vip_ext$")],
        per_message=False,
    )

    # ── Conversation: مسابقه کاربر
    user_contest_conv = ConversationHandler(
        entry_points=[
            CallbackQueryHandler(contest_price_join, pattern="^contest_price$"),
            CallbackQueryHandler(contest_chart_join, pattern="^contest_chart$"),
            CallbackQueryHandler(contest_candle_join, pattern="^contest_candle$"),
        ],
        states={
            GUESS_PRICE: [MessageHandler(filters.TEXT & ~filters.COMMAND, contest_price_guess)],
            CHART_GUESS: [CallbackQueryHandler(chart_guess_btn, pattern="^chart_guess_")],
            CANDLE_GUESS: [MessageHandler(filters.TEXT & ~filters.COMMAND, candle_guess_text)],
        },
        fallbacks=[CallbackQueryHandler(u_contests, pattern="^u_contests$")],
        per_message=False,
    )

    # ── Register all handlers
    app.add_handler(CommandHandler("start", start))

    # Conversations (باید قبل از عام‌ها ثبت بشن)
    for conv in [buy_conv, calc_conv, signal_conv, vip_set_conv, disc_conv,
                 edu_conv, contest_conv, mission_conv, vip_ext_conv, user_contest_conv]:
        app.add_handler(conv)

    # Simple callbacks
    app.add_handler(CallbackQueryHandler(home_callback,      pattern="^home$"))
    app.add_handler(CallbackQueryHandler(admin_home,         pattern="^admin_home$"))
    app.add_handler(CallbackQueryHandler(u_vip,              pattern="^u_vip$"))
    app.add_handler(CallbackQueryHandler(u_edu,              pattern="^u_edu$"))
    app.add_handler(CallbackQueryHandler(u_price,            pattern="^u_price$"))
    app.add_handler(CallbackQueryHandler(price_fetch,        pattern="^price_"))
    app.add_handler(CallbackQueryHandler(u_score,            pattern="^u_score$"))
    app.add_handler(CallbackQueryHandler(u_contests,         pattern="^u_contests$"))
    app.add_handler(CallbackQueryHandler(u_referral,         pattern="^u_referral$"))
    app.add_handler(CallbackQueryHandler(u_rewards,          pattern="^u_rewards$"))
    app.add_handler(CallbackQueryHandler(redeem_reward,      pattern="^redeem_"))
    app.add_handler(CallbackQueryHandler(u_support,          pattern="^u_support$"))
    app.add_handler(CallbackQueryHandler(u_faq,              pattern="^u_faq$"))
    app.add_handler(CallbackQueryHandler(faq_answer,         pattern="^faq_"))
    app.add_handler(CallbackQueryHandler(u_leaderboard,      pattern="^u_leaderboard$"))
    app.add_handler(CallbackQueryHandler(edu_cat,            pattern="^edu_cat_"))
    app.add_handler(CallbackQueryHandler(edu_lesson,         pattern="^edu_lesson_"))
    app.add_handler(CallbackQueryHandler(admin_approve,      pattern="^ap_"))
    app.add_handler(CallbackQueryHandler(admin_reject,       pattern="^re_"))
    app.add_handler(CallbackQueryHandler(a_disc,             pattern="^a_disc$"))
    app.add_handler(CallbackQueryHandler(disc_list,          pattern="^disc_list$"))
    app.add_handler(CallbackQueryHandler(a_edu,              pattern="^a_edu$"))
    app.add_handler(CallbackQueryHandler(edu_admin_list,     pattern="^edu_admin_list$"))
    app.add_handler(CallbackQueryHandler(edu_del,            pattern="^edu_del_"))
    app.add_handler(CallbackQueryHandler(a_contest,          pattern="^a_contest$"))
    app.add_handler(CallbackQueryHandler(candle_start,       pattern="^candle_start$"))
    app.add_handler(CallbackQueryHandler(a_missions,         pattern="^a_missions$"))
    app.add_handler(CallbackQueryHandler(mission_del,        pattern="^mission_del_"))
    app.add_handler(CallbackQueryHandler(a_vip_ext,          pattern="^a_vip_ext$"))
    app.add_handler(CallbackQueryHandler(a_dashboard,        pattern="^a_dashboard$"))
    app.add_handler(CallbackQueryHandler(a_logs,             pattern="^a_logs$"))
    app.add_handler(CallbackQueryHandler(a_leaderboard,      pattern="^a_leaderboard$"))
    app.add_handler(CallbackQueryHandler(a_pending,          pattern="^a_pending$"))
    app.add_handler(CallbackQueryHandler(a_contest_stats,    pattern="^a_contest_stats$"))

    logger.info("🚀 VordexFX PRO Bot started!")


def main():
    app.run_polling(drop_pending_updates=True)

def safe_run():
    while True:
        try:
            main()
        except Exception as e:
            print("CRASH DETECTED:", e)
            time.sleep(5)

if __name__ == "__main__":
    safe_run()
