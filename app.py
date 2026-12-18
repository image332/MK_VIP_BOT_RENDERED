import sys, subprocess, importlib

def _ensure(import_name, pip_name):
    try:
        importlib.import_module(import_name)
    except ImportError:
        print(f"[BOOT] Installing missing package: {pip_name}", flush=True)
        subprocess.check_call([sys.executable, "-m", "pip", "install", "--upgrade", pip_name])
        importlib.invalidate_caches()

for _imp, _pip in [("psutil", "psutil"), ("aiogram", "aiogram>=3.33.0"),
                   ("aiohttp", "aiohttp"), ("dotenv", "python-dotenv"),
                   ("requests", "requests")]:
    _ensure(_imp, _pip)

import asyncio
import os
import sys
import logging
import subprocess
import psutil
import sqlite3
import hashlib
import json
import zipfile
import shutil
import html
import time
from datetime import datetime, timedelta
from aiogram import Bot, Dispatcher, types, F
from aiogram.filters import Command
from aiogram.types import InlineKeyboardMarkup, InlineKeyboardButton, FSInputFile, ReplyKeyboardMarkup, KeyboardButton
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.exceptions import TelegramBadRequest, TelegramRetryAfter
from aiohttp import web
import aiohttp
from pathlib import Path
from dotenv import load_dotenv

load_dotenv()

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

TOKEN = os.getenv('BOT_TOKEN')
OWNER_ID_STR = os.getenv('OWNER_ID')
ADMIN_ID_STR = os.getenv('ADMIN_ID')
YOUR_USERNAME = os.getenv('YOUR_USERNAME')
UPDATE_CHANNEL = os.getenv('UPDATE_CHANNEL')

if not TOKEN:
    logger.error("BOT_TOKEN not found in environment variables!")
    raise ValueError("BOT_TOKEN is required. Please set it in .env file or environment variables.")

if not OWNER_ID_STR or not ADMIN_ID_STR:
    logger.error("OWNER_ID or ADMIN_ID not found in environment variables!")
    raise ValueError("OWNER_ID and ADMIN_ID are required. Please set them in .env file.")

try:
    OWNER_ID = int(OWNER_ID_STR)
    ADMIN_ID = int(ADMIN_ID_STR)
except ValueError:
    logger.error("OWNER_ID or ADMIN_ID must be valid integers!")
    raise

YOUR_USERNAME = YOUR_USERNAME or '@OLD-STUDIO'
UPDATE_CHANNEL = UPDATE_CHANNEL or 'https://t.me/YourChannel'
YOUTUBE_CHANNEL = 'https://www.youtube.com/@py_bot_hosting_update'
CHANNEL_USERNAME = '@' + UPDATE_CHANNEL.rstrip('/').split('/')[-1]

BASE_DIR = Path(__file__).parent.absolute()
DATA_DIR = Path(os.getenv('DATA_DIR') or BASE_DIR)
UPLOAD_BOTS_DIR = DATA_DIR / 'upload_bots'
IROTECH_DIR = DATA_DIR / 'inf'
DATABASE_PATH = IROTECH_DIR / 'bot_data.db'

FREE_USER_LIMIT = 2
SUBSCRIBED_USER_LIMIT = 50
ADMIN_LIMIT = 999
OWNER_LIMIT = float('inf')

UPLOAD_BOTS_DIR.mkdir(parents=True, exist_ok=True)
IROTECH_DIR.mkdir(parents=True, exist_ok=True)

bot = Bot(token=TOKEN)
dp = Dispatcher(storage=MemoryStorage())
BOT_START_TIME = datetime.now()


# ── ALL REPLIES AS "REPLY" + QUOTE (blockquote) FORMAT ─────────────
# Every message the bot sends is (1) a reply to the message/button that
# triggered it and (2) wrapped in Telegram's "Quote" (blockquote) format.
import contextvars
from aiogram import BaseMiddleware
from aiogram.methods import (
    SendMessage, SendPhoto, SendDocument, SendVideo, SendAudio, SendAnimation,
    SendVoice, EditMessageText, EditMessageCaption,
)
from aiogram.types import ReplyParameters

_CTX_REPLY = contextvars.ContextVar("ctx_reply", default=None)  # (chat_id, message_id)

class ReplyContextMiddleware(BaseMiddleware):
    """Remember which message the bot is currently answering."""
    async def __call__(self, handler, event, data):
        msg = None
        if isinstance(event, types.Message):
            msg = event
        elif isinstance(event, types.CallbackQuery) and event.message:
            msg = event.message
        token = _CTX_REPLY.set((msg.chat.id, msg.message_id) if msg else None)
        try:
            return await handler(event, data)
        finally:
            _CTX_REPLY.reset(token)

def _to_quote(text, parse_mode):
    """Wrap text in <blockquote>. Plain text is HTML-escaped first."""
    if not text:
        return text
    if "<blockquote" in text:
        return text
    if parse_mode == "HTML":
        return f"<blockquote>{text}</blockquote>"
    return f"<blockquote>{html.escape(text)}</blockquote>"

_SEND_METHODS = (SendMessage, SendPhoto, SendDocument, SendVideo, SendAudio, SendAnimation, SendVoice)

async def quote_reply_session_middleware(make_request, bot_, method):
    try:
        # 1) text / caption -> Quote format
        if isinstance(method, (SendMessage, EditMessageText)):
            pm = method.parse_mode if isinstance(method.parse_mode, str) else None
            if method.text and pm in (None, "HTML"):
                method.text = _to_quote(method.text, pm)
                method.parse_mode = "HTML"
        elif isinstance(method, (SendPhoto, SendDocument, SendVideo, SendAudio, SendAnimation, SendVoice, EditMessageCaption)):
            pm = method.parse_mode if isinstance(method.parse_mode, str) else None
            if method.caption and pm in (None, "HTML"):
                method.caption = _to_quote(method.caption, pm)
                method.parse_mode = "HTML"

        # 2) send as a reply to the triggering message
        if isinstance(method, _SEND_METHODS) and not method.reply_parameters:
            ctx = _CTX_REPLY.get()
            if ctx and str(method.chat_id) == str(ctx[0]):
                method.reply_parameters = ReplyParameters(
                    message_id=ctx[1], allow_sending_without_reply=True
                )
    except Exception as e:
        logger.warning(f"quote/reply middleware skipped: {e}")
    return await make_request(bot_, method)

bot.session.middleware(quote_reply_session_middleware)
dp.message.outer_middleware(ReplyContextMiddleware())
dp.callback_query.outer_middleware(ReplyContextMiddleware())

# ── FORCE-SUBSCRIBE (Telegram channel join mandatory) ──────────────
from aiogram import BaseMiddleware

_SUB_CHECK_DISABLED_UNTIL = 0.0   # channel check pause (when bot is not admin in channel)
_SUB_CACHE = {}                    # user_id -> (is_member, expiry_ts)

async def is_subscribed(user_id: int) -> bool:
    """Live check on EVERY message/button press (no cache): a user who leaves is locked out at once."""
    if get_setting("force_join_enabled", "1") != "1":
        return True
    required_channel = get_setting("force_channel", CHANNEL_USERNAME)
    last_err = None
    for attempt in range(2):
        try:
            member = await asyncio.wait_for(
                bot.get_chat_member(chat_id=required_channel, user_id=user_id), timeout=8)
            if member.status in ('left', 'kicked'):
                return False
            if member.status == 'restricted' and not getattr(member, 'is_member', True):
                return False
            return True
        except Exception as e:
            last_err = e
            msg = str(e).lower()
            if any(k in msg for k in ("member list is inaccessible", "chat not found", "not enough rights", "forbidden", "chat_admin_required")):
                # Bot is not admin in the channel -> Telegram gives no way to check. Do not lock everybody out.
                logger.error(f"FORCE-JOIN CANNOT WORK: add the bot as ADMIN in {required_channel} ({e})")
                return True
            await asyncio.sleep(0.4)
    logger.warning(f"Subscription check failed twice, blocking for safety: {last_err}")
    return False

def get_join_keyboard():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📢 Join Channel", style="primary", url=(get_setting("force_channel", CHANNEL_USERNAME) if get_setting("force_channel", CHANNEL_USERNAME).startswith("https://") else "https://t.me/" + get_setting("force_channel", CHANNEL_USERNAME).lstrip("@")))],
        [InlineKeyboardButton(text="✅ I've Joined", callback_data="check_join", style="success")]
    ])

JOIN_LOCK_TEXT = """╔═══════════════════════╗
    🔒 <b>ACCESS LOCKED</b> 🔒
╚═══════════════════════╝

Bot use karne ke liye pehle hamara Telegram channel join karo 👇

Join karne ke baad <b>"✅ I've Joined"</b> button dabao."""

class ForceSubMiddleware(BaseMiddleware):
    async def __call__(self, handler, event, data):
        user = data.get("event_from_user")
        if user:
            is_join_callback = isinstance(event, types.CallbackQuery) and event.data == "check_join"
            if not is_join_callback and user.id != OWNER_ID and user.id != ADMIN_ID:
                if not await is_subscribed(user.id):
                    if isinstance(event, types.Message):
                        await event.answer(JOIN_LOCK_TEXT, reply_markup=get_join_keyboard(), parse_mode="HTML")
                    elif isinstance(event, types.CallbackQuery):
                        await event.answer("🔒 Channel join karo, phir use karo!", show_alert=True)
                        try:
                            await bot.send_message(user.id, JOIN_LOCK_TEXT, reply_markup=get_join_keyboard(), parse_mode="HTML")
                        except Exception:
                            pass
                    return
        return await handler(event, data)

dp.message.outer_middleware(ForceSubMiddleware())
dp.callback_query.outer_middleware(ForceSubMiddleware())

bot_scripts = {}
user_subscriptions = {}
user_files = {}
user_favorites = {}
banned_users = set()
active_users = set()
admin_ids = {ADMIN_ID, OWNER_ID}
bot_locked = False
admin_pending = {}

class LiveStatus:
    """Animated "server loading" message.
    Edits itself every few seconds (spinner + moving bar + elapsed time) while a slow
    task runs. new=True sends a fresh message, new=False animates an existing one.
    delete_on_exit=True removes the message when the task finishes."""
    FRAMES = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"]
    STEPS = ["Server is loading", "Preparing environment", "Still working, please wait",
             "Almost there"]

    def __init__(self, target, title, details="", new=True, delete_on_exit=True, interval=2.0):
        self.target, self.title, self.details = target, title, details
        self.new, self.delete_on_exit, self.interval = new, delete_on_exit, interval
        self.msg = None
        self._task = None
        self._start = 0.0

    def _render(self, tick):
        elapsed = int(asyncio.get_event_loop().time() - self._start)
        frame = self.FRAMES[tick % len(self.FRAMES)]
        pos = tick % 8
        bar = "".join("▓" if pos <= i < pos + 3 else "░" for i in range(10))
        step = self.STEPS[min(elapsed // 6, len(self.STEPS) - 1)]
        text = f"{frame} <b>{self.title}</b>\n\n"
        if self.details:
            text += f"{self.details}\n\n"
        text += f"{bar}\n⏱ {elapsed}s — {step}..."
        return text

    async def _loop(self):
        tick = 0
        while True:
            await asyncio.sleep(self.interval)
            tick += 1
            try:
                await self.msg.edit_text(self._render(tick), parse_mode="HTML")
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after)
            except (TelegramBadRequest, Exception):
                pass

    async def __aenter__(self):
        self._start = asyncio.get_event_loop().time()
        try:
            if self.new:
                self.msg = await self.target.answer(self._render(0), parse_mode="HTML")
            else:
                self.msg = self.target
                await self.msg.edit_text(self._render(0), parse_mode="HTML")
        except Exception as e:
            logger.warning(f"LiveStatus start failed: {e}")
            self.msg = self.msg or self.target
        self._task = asyncio.create_task(self._loop())
        return self

    async def __aexit__(self, exc_type, exc, tb):
        if self._task:
            self._task.cancel()
            try:
                await self._task
            except (asyncio.CancelledError, Exception):
                pass
        if self.delete_on_exit and self.new and self.msg:
            try:
                await self.msg.delete()
            except Exception:
                pass
        return False
bot_stats = {'total_uploads': 0, 'total_downloads': 0, 'total_runs': 0}
custom_limits = {}   # user_id -> file limit set by an admin (/setlimit, /addlimit)

def migrate_db():
    logger.info("Running database migrations...")
    try:
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        
        c.execute("PRAGMA table_info(user_files)")
        columns = [row[1] for row in c.fetchall()]
        if 'upload_date' not in columns:
            logger.info("Adding upload_date column to user_files table...")
            c.execute('ALTER TABLE user_files ADD COLUMN upload_date TEXT')
            logger.info("upload_date column added successfully.")
        
        c.execute("PRAGMA table_info(active_users)")
        columns = [row[1] for row in c.fetchall()]
        if 'join_date' not in columns:
            logger.info("Adding join_date column to active_users table...")
            c.execute('ALTER TABLE active_users ADD COLUMN join_date TEXT')
            logger.info("join_date column added successfully.")
        if 'last_active' not in columns:
            logger.info("Adding last_active column to active_users table...")
            c.execute('ALTER TABLE active_users ADD COLUMN last_active TEXT')
            logger.info("last_active column added successfully.")
        
        # premium users can have their own file limit; any user can get a custom limit from admin
        c.execute("PRAGMA table_info(subscriptions)")
        if 'file_limit' not in [row[1] for row in c.fetchall()]:
            c.execute('ALTER TABLE subscriptions ADD COLUMN file_limit INTEGER')
        c.execute('''CREATE TABLE IF NOT EXISTS user_limits
                     (user_id INTEGER PRIMARY KEY, file_limit INTEGER NOT NULL)''')
        # one time: old default free limit (5) -> new default (2). A value the admin changed is kept.
        c.execute("SELECT 1 FROM bot_settings WHERE setting_key='free_limit_v2'")
        if not c.fetchone():
            c.execute("UPDATE bot_settings SET setting_value='2' WHERE setting_key='free_limit' AND setting_value IN ('5','20')")
            c.execute("INSERT OR IGNORE INTO bot_settings (setting_key, setting_value) VALUES ('free_limit_v2','1')")
        
        conn.commit()
        conn.close()
        logger.info("Database migrations completed successfully.")
    except Exception as e:
        logger.error(f"Database migration error: {e}", exc_info=True)

def init_db():
    logger.info(f"Initializing database at: {DATABASE_PATH}")
    try:
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('''CREATE TABLE IF NOT EXISTS subscriptions
                     (user_id INTEGER PRIMARY KEY, expiry TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS user_files
                     (user_id INTEGER, file_name TEXT, file_type TEXT, upload_date TEXT,
                      PRIMARY KEY (user_id, file_name))''')
        c.execute('''CREATE TABLE IF NOT EXISTS active_users
                     (user_id INTEGER PRIMARY KEY, join_date TEXT, last_active TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS admins
                     (user_id INTEGER PRIMARY KEY)''')
        c.execute('''CREATE TABLE IF NOT EXISTS banned_users
                     (user_id INTEGER PRIMARY KEY, banned_date TEXT, reason TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS favorites
                     (user_id INTEGER, file_name TEXT, PRIMARY KEY (user_id, file_name))''')
        c.execute('''CREATE TABLE IF NOT EXISTS bot_stats
                     (stat_name TEXT PRIMARY KEY, stat_value INTEGER)''')
        
        c.execute('INSERT OR IGNORE INTO admins (user_id) VALUES (?)', (OWNER_ID,))
        if ADMIN_ID != OWNER_ID:
            c.execute('INSERT OR IGNORE INTO admins (user_id) VALUES (?)', (ADMIN_ID,))
        
        for stat in ['total_uploads', 'total_downloads', 'total_runs']:
            c.execute('INSERT OR IGNORE INTO bot_stats (stat_name, stat_value) VALUES (?, 0)', (stat,))
        
        c.execute('''CREATE TABLE IF NOT EXISTS bot_settings
                     (setting_key TEXT PRIMARY KEY, setting_value TEXT NOT NULL)''')
        defaults = {
            'welcome_text': '', 'free_limit': '2', 'premium_limit': '50',
            'force_channel': CHANNEL_USERNAME, 'force_join_enabled': '1',
            'welcome_photo_file_id': '', 'feature_upload': '1',
            'feature_search': '1', 'feature_run': '1', 'feature_stats': '1',
            'feature_help': '1'
        }
        for key, value in defaults.items():
            c.execute('INSERT OR IGNORE INTO bot_settings (setting_key, setting_value) VALUES (?, ?)', (key, value))
        conn.commit()
        conn.close()
        logger.info("Database initialized successfully.")
    except Exception as e:
        logger.error(f"Database initialization error: {e}", exc_info=True)

def load_data():
    logger.info("Loading data from database...")
    try:
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        
        c.execute('SELECT user_id, expiry, file_limit FROM subscriptions')
        for user_id, expiry, sub_limit in c.fetchall():
            try:
                user_subscriptions[user_id] = {'expiry': datetime.fromisoformat(expiry), 'limit': sub_limit}
            except ValueError:
                logger.warning(f"Invalid expiry date for user {user_id}")

        c.execute('SELECT user_id, file_limit FROM user_limits')
        custom_limits.update({u: l for u, l in c.fetchall()})
        
        c.execute('SELECT user_id, file_name, file_type FROM user_files')
        for user_id, file_name, file_type in c.fetchall():
            if user_id not in user_files:
                user_files[user_id] = []
            user_files[user_id].append((file_name, file_type))
        
        c.execute('SELECT user_id FROM active_users')
        active_users.update(user_id for (user_id,) in c.fetchall())
        
        c.execute('SELECT user_id FROM admins')
        admin_ids.update(user_id for (user_id,) in c.fetchall())
        
        c.execute('SELECT user_id FROM banned_users')
        banned_users.update(user_id for (user_id,) in c.fetchall())
        
        c.execute('SELECT user_id, file_name FROM favorites')
        for user_id, file_name in c.fetchall():
            if user_id not in user_favorites:
                user_favorites[user_id] = []
            user_favorites[user_id].append(file_name)
        
        c.execute('SELECT stat_name, stat_value FROM bot_stats')
        for stat_name, stat_value in c.fetchall():
            bot_stats[stat_name] = stat_value
        
        conn.close()
        logger.info(f"Data loaded: {len(active_users)} users, {len(banned_users)} banned, {len(admin_ids)} admins.")
    except Exception as e:
        logger.error(f"Error loading data: {e}", exc_info=True)

init_db()
migrate_db()
load_data()

def get_setting(key, default=""):
    try:
        with sqlite3.connect(DATABASE_PATH) as conn:
            row = conn.execute("SELECT setting_value FROM bot_settings WHERE setting_key=?", (key,)).fetchone()
            return row[0] if row else default
    except Exception:
        return default

def set_setting(key, value):
    with sqlite3.connect(DATABASE_PATH) as conn:
        conn.execute("INSERT INTO bot_settings(setting_key, setting_value) VALUES(?, ?) "
                     "ON CONFLICT(setting_key) DO UPDATE SET setting_value=excluded.setting_value",
                     (key, str(value)))
        conn.commit()

def user_is_premium(user_id):
    data = user_subscriptions.get(user_id)
    return bool(data and data.get("expiry") and data["expiry"] > datetime.now())

def get_reply_keyboard(user_id):
    rows = [
        [KeyboardButton(text="📤 Upload", style="success"), KeyboardButton(text="📁 My Files", style="primary")],
        [KeyboardButton(text="📊 My Stats", style="primary"), KeyboardButton(text="💎 Premium", style="success")],
        [KeyboardButton(text="ℹ️ Help", style="primary"), KeyboardButton(text="🏠 Main Menu", style="primary")]
    ]
    if user_id in admin_ids:
        rows.append([KeyboardButton(text="👑 Admin Panel", style="primary")])
    return ReplyKeyboardMarkup(keyboard=rows, resize_keyboard=True, is_persistent=True)

def feature_enabled(name):
    return get_setting("feature_" + name, "1") == "1"

def get_user_file_limit(user_id):
    if user_id in admin_ids:
        return ADMIN_LIMIT
    if user_id in custom_limits:                      # admin gave this user a personal limit
        return custom_limits[user_id]
    if user_is_premium(user_id):
        sub_limit = user_subscriptions[user_id].get('limit')
        if sub_limit is not None:                     # limit chosen when premium was added
            return sub_limit
    key = "premium_limit" if user_is_premium(user_id) else "free_limit"
    fallback = SUBSCRIBED_USER_LIMIT if user_is_premium(user_id) else FREE_USER_LIMIT
    try:
        return max(0, int(get_setting(key, str(fallback))))
    except ValueError:
        return fallback

def format_limit(limit):
    return "Unlimited ♾️" if limit == float('inf') else f"{limit} files"

def get_main_keyboard(user_id):
    rows = []
    if feature_enabled("upload"):
        rows.append([InlineKeyboardButton(text="📤 Upload File", callback_data="upload_file", style="success")])
    rows.append([InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
                 InlineKeyboardButton(text="⭐ Favorites", callback_data="my_favorites", style="primary")])
    if feature_enabled("search"):
        rows.append([InlineKeyboardButton(text="🔍 Search", callback_data="search_files", style="primary")])
    if feature_enabled("stats"):
        rows.append([InlineKeyboardButton(text="📊 My Stats", callback_data="statistics", style="primary"),
                     InlineKeyboardButton(text="⚡ Bot Speed", callback_data="bot_speed", style="primary")])
    rows.append([InlineKeyboardButton(text="💎 Premium", callback_data="get_premium", style="success"),
                 InlineKeyboardButton(text="ℹ️ Help", callback_data="help_info", style="primary")])
    rows.append([InlineKeyboardButton(text="📢 Updates", url=UPDATE_CHANNEL, style="primary")])
    rows.append([InlineKeyboardButton(text="💬 Contact", url=f"https://t.me/{YOUR_USERNAME.replace('@', '')}", style="success")])
    if user_id in admin_ids:
        rows.append([InlineKeyboardButton(text="👑 Admin Console", callback_data="admin_panel", style="primary")])
    return InlineKeyboardMarkup(inline_keyboard=rows)

def get_admin_panel_keyboard():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="⚙️ Bot Settings", callback_data="admin_settings", style="primary")],
        [InlineKeyboardButton(text="👥 Users & Analytics", callback_data="admin_total_users", style="primary")],
        [InlineKeyboardButton(text="💎 Premium Management", callback_data="admin_premium_users", style="primary")],
        [InlineKeyboardButton(text="📁 File Statistics", callback_data="admin_total_files", style="primary")],
        [InlineKeyboardButton(text="🚀 Running Scripts", callback_data="admin_running_scripts", style="primary")],
        [InlineKeyboardButton(text="🖥️ System Status", callback_data="admin_system_status", style="primary")],
        [InlineKeyboardButton(text="📢 Broadcast", callback_data="broadcast", style="primary")],
        [InlineKeyboardButton(text="🔒 Lock / Unlock Bot", callback_data="lock_bot", style="danger")],
        [InlineKeyboardButton(text="📝 Logs", callback_data="admin_view_logs", style="primary")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])

def build_welcome_text(user_id: int, full_name: str) -> str:
    safe_name = html.escape(full_name or "there")
    custom = get_setting("welcome_text", "").strip()
    if custom:
        return custom.replace("{name}", safe_name).replace("{id}", str(user_id)).replace(
            "{limit}", format_limit(get_user_file_limit(user_id)))
    premium = user_is_premium(user_id)
    feature_lines = []
    if feature_enabled("upload"): feature_lines.append("📤 Upload Python, JavaScript & ZIP files")
    if feature_enabled("run"): feature_lines.append("▶️ Run and manage your scripts")
    if feature_enabled("search"): feature_lines.append("🔎 Search your files")
    if feature_enabled("stats"): feature_lines.append("📊 View account statistics")
    if feature_enabled("help"): feature_lines.append("🛟 Help and support")
    return f"""<b>✦━━━━━━━━━━━━━━━━━━✦</b>
<b>       🚀 THE BOT HOSTER</b>
<i>       Your personal script workspace</i>
<b>✦━━━━━━━━━━━━━━━━━━✦</b>

Welcome, <b>{safe_name}</b>! 👋

┌ <b>YOUR ACCOUNT</b>
│ 🆔 ID: <code>{user_id}</code>
│ 💼 Plan: <b>{"💎 PREMIUM" if premium else "FREE"}</b>
│ 📦 File limit: <b>{format_limit(get_user_file_limit(user_id))}</b>
│ 📁 Your files: <b>{len(user_files.get(user_id, []))}</b>
└

<b>⚡ AVAILABLE FEATURES</b>
{chr(10).join(feature_lines)}

Choose an option from the menu below.
<b>✦━━━━━━━━━━━━━━━━━━✦</b>
<i>Fast • Simple • Secure</i>"""

@dp.message(Command("start"))
async def cmd_start(message: types.Message):
    user_id = message.from_user.id
    
    if user_id in banned_users:
        await message.answer("🚫 <b>You are banned from using this bot!</b>\n\nContact admin for more info.", parse_mode="HTML")
        return
    
    active_users.add(user_id)
    
    try:
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        now = datetime.now().isoformat()
        c.execute('INSERT OR REPLACE INTO active_users (user_id, join_date, last_active) VALUES (?, ?, ?)', 
                  (user_id, now, now))
        conn.commit()
        conn.close()
    except Exception as e:
        logger.error(f"Error saving active user: {e}")
    
    welcome_text = build_welcome_text(user_id, message.from_user.full_name)
    photo_id = get_setting("welcome_photo_file_id", "")
    if photo_id:
        try:
            await message.answer_photo(photo_id, caption=welcome_text, reply_markup=get_main_keyboard(user_id), parse_mode="HTML")
            await message.answer("Quick menu is ready 👇", reply_markup=get_reply_keyboard(user_id))
            return
        except Exception as e:
            logger.warning("Welcome photo failed: %s", e)
    await message.answer(welcome_text, reply_markup=get_main_keyboard(user_id), parse_mode="HTML")
    await message.answer("Quick menu is ready 👇", reply_markup=get_reply_keyboard(user_id))

@dp.callback_query(F.data == "check_join")
async def callback_check_join(callback: types.CallbackQuery):
    if await is_subscribed(callback.from_user.id):
        await callback.answer("✅ Verified! Welcome 🎉", show_alert=True)
        welcome_text = build_welcome_text(callback.from_user.id, callback.from_user.full_name)
        await bot.send_message(callback.from_user.id, welcome_text, reply_markup=get_main_keyboard(callback.from_user.id), parse_mode="HTML")
        await bot.send_message(callback.from_user.id, "Quick menu is ready 👇", reply_markup=get_reply_keyboard(callback.from_user.id))
    else:
        await callback.answer("❌ Abhi tak join nahi kiya! Pehle channel join karo.", show_alert=True)

@dp.callback_query(F.data == "back_to_main")
async def callback_back_to_main(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    
    welcome_text = f"""
╔═══════════════════════╗
    🏠 <b>MAIN MENU</b> 🏠
╚═══════════════════════╝

👤 <b>User:</b> {callback.from_user.full_name}
🆔 <b>ID:</b> <code>{user_id}</code>
📦 <b>Files:</b> {len(user_files.get(user_id, []))} (Unlimited ♾️)

Use buttons below to navigate 👇
"""
    await callback.message.edit_text(welcome_text, reply_markup=get_main_keyboard(user_id), parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "upload_file")
async def callback_upload_file(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if not feature_enabled("upload") and user_id not in admin_ids:
        await callback.answer("Upload is currently disabled by admin.", show_alert=True)
        return
    
    if bot_locked and user_id not in admin_ids:
        await callback.answer("🔒 Bot is locked for maintenance!", show_alert=True)
        return
    
    current_files = len(user_files.get(user_id, []))
    limit = get_user_file_limit(user_id)
    
    upload_text = f"""
╔═══════════════════════╗
    📤 <b>UPLOAD FILES</b> 📤
╚═══════════════════════╝

📊 <b>Current Usage:</b> {current_files}/{format_limit(limit)} files

📝 <b>Supported Formats:</b>
🐍 Python (.py)
🟨 JavaScript (.js)
📦 ZIP Archives (.zip)

━━━━━━━━━━━━━━━━━━━━
<b>💡 How to Upload:</b>

1️⃣ Send your file to the bot
2️⃣ Wait for upload confirmation
3️⃣ File will be saved automatically

⚡ <b>Upload limit:</b> {limit} files
🔥 <b>Quick & Easy!</b>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(upload_text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "check_files")
async def callback_check_files(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    files = user_files.get(user_id, [])
    
    if not files:
        text = """
╔═══════════════════════╗
    📁 <b>MY FILES</b> 📁
╚═══════════════════════╝

📭 <b>No files found!</b>

Upload your first file to get started! 🚀
"""
        back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="📤 Upload File", callback_data="upload_file", style="success")],
            [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
        ])
    else:
        text = f"""
╔═══════════════════════╗
    📁 <b>MY FILES ({len(files)})</b> 📁
╚═══════════════════════╝

"""
        buttons = []
        for i, (file_name, file_type) in enumerate(files, 1):
            icon = "🐍" if file_type == "py" else "🟨" if file_type == "js" else "📦"
            text += f"{i}. {icon} <code>{file_name}</code>\n"
            
            is_favorite = file_name in user_favorites.get(user_id, [])
            star = "⭐" if is_favorite else "☆"
            
            buttons.append([
                InlineKeyboardButton(text=f"▶️ Run {file_name[:15]}", callback_data=f"run_script:{file_name}", style="success"),
                InlineKeyboardButton(text=f"{star}", callback_data=f"toggle_fav:{file_name}", style="success")
            ])
            buttons.append([
                InlineKeyboardButton(text=f"ℹ️ Info {file_name[:15]}", callback_data=f"file_info:{file_name}", style="primary"),
                InlineKeyboardButton(text=f"🗑️ Delete", callback_data=f"ask_delete:{file_name}", style="danger")
            ])
        
        buttons.append([InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")])
        back_keyboard = InlineKeyboardMarkup(inline_keyboard=buttons)
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "my_favorites")
async def callback_my_favorites(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    favorites = user_favorites.get(user_id, [])
    
    if not favorites:
        text = """
╔═══════════════════════╗
    ⭐ <b>FAVORITES</b> ⭐
╚═══════════════════════╝

💭 No favorite files yet!

Add files to favorites for quick access! 🚀
"""
        buttons = [[InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]]
    else:
        text = f"""
╔═══════════════════════╗
    ⭐ <b>FAVORITES ({len(favorites)})</b> ⭐
╚═══════════════════════╝

"""
        buttons = []
        for i, file_name in enumerate(favorites, 1):
            text += f"{i}. ⭐ <code>{file_name}</code>\n"
            buttons.append([
                InlineKeyboardButton(text=f"▶️ {file_name[:20]}", callback_data=f"run_script:{file_name}", style="success"),
                InlineKeyboardButton(text=f"❌", callback_data=f"toggle_fav:{file_name}", style="danger")
            ])
        
        buttons.append([InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")])
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=buttons)
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "search_files")
async def callback_search_files(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if not feature_enabled("search") and user_id not in admin_ids:
        await callback.answer("Search is currently disabled by admin.", show_alert=True)
        return
    files = user_files.get(user_id, [])
    
    text = f"""
╔═══════════════════════╗
    🔍 <b>SEARCH FILES</b> 🔍
╚═══════════════════════╝

📊 <b>Total Files:</b> {len(files)}

<b>File Types:</b>
🐍 Python: {sum(1 for f in files if f[1] == 'py')}
🟨 JavaScript: {sum(1 for f in files if f[1] == 'js')}
📦 ZIP: {sum(1 for f in files if f[1] == 'zip')}

━━━━━━━━━━━━━━━━━━━━
To search, use:
<code>/search filename</code>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📁 View All Files", callback_data="check_files", style="primary")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "bot_speed")
async def callback_bot_speed(callback: types.CallbackQuery):
    start_time = datetime.now()
    await callback.answer("⚡ Testing...")
    end_time = datetime.now()
    speed = (end_time - start_time).total_seconds() * 1000
    
    if speed < 100:
        status = "🟢 Excellent"
        emoji = "🚀"
    elif speed < 300:
        status = "🟡 Good"
        emoji = "⚡"
    else:
        status = "🔴 Slow"
        emoji = "🐌"
    
    text = f"""
╔═══════════════════════╗
    ⚡ <b>SPEED TEST</b> ⚡
╚═══════════════════════╝

{emoji} <b>Response Time:</b> {speed:.2f}ms
📊 <b>Status:</b> {status}

🖥️ <b>Server Info:</b>
• CPU: {psutil.cpu_percent()}%
• Memory: {psutil.virtual_memory().percent}%
• Uptime: Online ✅

✨ Bot is running smoothly!
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔄 Test Again", callback_data="bot_speed", style="primary"),
         InlineKeyboardButton(text="🏠 Home", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")

@dp.callback_query(F.data == "statistics")
async def callback_statistics(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if not feature_enabled("stats") and user_id not in admin_ids:
        await callback.answer("Statistics are currently disabled by admin.", show_alert=True)
        return
    
    user_file_count = len(user_files.get(user_id, []))
    user_fav_count = len(user_favorites.get(user_id, []))
    limit = get_user_file_limit(user_id)
    is_premium = user_id in user_subscriptions
    
    text = f"""
╔═══════════════════════╗
    📊 <b>YOUR STATISTICS</b> 📊
╚═══════════════════════╝

👤 <b>User:</b> {callback.from_user.full_name}
🆔 <b>ID:</b> <code>{user_id}</code>

━━━━━━━━━━━━━━━━━━━━
📦 <b>FILE STATISTICS:</b>

📁 Total Files: {user_file_count} (Unlimited ♾️)
⭐ Favorites: {user_fav_count}
💎 Account: Free 🆓 (Unlimited ♾️)
🚀 Running: {sum(1 for k in bot_scripts if k.startswith(f"{user_id}_"))}

━━━━━━━━━━━━━━━━━━━━
📈 <b>USAGE:</b>

📤 Uploads: {bot_stats.get('total_uploads', 0)}
📥 Downloads: {bot_stats.get('total_downloads', 0)}
▶️ Script Runs: {bot_stats.get('total_runs', 0)}

{'✅ Bot Status: Active' if not bot_locked else '🔒 Bot: Maintenance'}
"""
    
    if user_id in admin_ids:
        text += f"\n━━━━━━━━━━━━━━━━━━━━\n👑 <b>ADMIN STATS:</b>\n"
        text += f"👥 Total Users: {len(active_users)}\n"
        text += f"📁 Total Files: {sum(len(files) for files in user_files.values())}\n"
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "help_info")
async def callback_help_info(callback: types.CallbackQuery):
    text = """
╔═══════════════════════╗
    ℹ️ <b>HELP & INFO</b> ℹ️
╚═══════════════════════╝

<b>🎯 HOW TO USE:</b>

1️⃣ <b>Upload Files:</b>
   • Click 'Upload File'
   • Send your .py, .js, or .zip file
   • File will be saved automatically

2️⃣ <b>Run Scripts:</b>
   • Go to 'My Files'
   • Click 'Run' on any file
   • Monitor script execution

3️⃣ <b>Manage Files:</b>
   • View all files in 'My Files'
   • Add to favorites with ⭐
   • Delete unwanted files

4️⃣ <b>Search:</b>
   • Use /search [filename]
   • Quick file lookup

━━━━━━━━━━━━━━━━━━━━
<b>💡 COMMANDS:</b>

/start - Start the bot
/help - Show this help
/search - Search files
/stats - Your statistics
/premium - Premium info

<b>Need help? Contact owner! 💬</b>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎯 Features", callback_data="all_features", style="primary")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "all_features")
async def callback_all_features(callback: types.CallbackQuery):
    text = """
╔═══════════════════════╗
    🎯 <b>ALL FEATURES</b> 🎯
╚═══════════════════════╝

<b>✨ FREE USER FEATURES (12+):</b>

1. 📤 Upload Files (Python, JS, ZIP)
2. 📁 View & Manage Files
3. ⭐ Add to Favorites
4. 🔍 Search Files by Name
5. ▶️ Run Python Scripts
6. ▶️ Run JavaScript Scripts
7. 🛑 Stop Running Scripts
8. 📊 View Your Statistics
9. ⚡ Bot Speed Test
10. 📥 Download Your Files
11. 💾 View File Information
12. ℹ️ Help & Support
13. 🎯 Feature Discovery

━━━━━━━━━━━━━━━━━━━━
<b>💎 PREMIUM FEATURES:</b>

• 50 file upload limit (vs 20)
• Priority support
• Advanced analytics
• Faster processing
• Premium badge

━━━━━━━━━━━━━━━━━━━━
<b>🔥 Upgrade to Premium!</b>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="💎 Get Premium", callback_data="get_premium", style="success")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "get_premium")
async def callback_get_premium(callback: types.CallbackQuery):
    text = """
╔═══════════════════════╗
    💎 <b>PREMIUM PLAN</b> 💎
╚═══════════════════════╝

<b>✨ PREMIUM BENEFITS:</b>

📦 50 File Upload Limit
⚡ Priority Processing
🚀 Faster Response Time
📊 Advanced Analytics
💬 Priority Support
⭐ Premium Badge
🎯 Exclusive Features

━━━━━━━━━━━━━━━━━━━━
<b>💰 PRICING:</b>

1 Month: $5
3 Months: $12 (Save 20%)
1 Year: $40 (Save 33%)

━━━━━━━━━━━━━━━━━━━━
<b>Contact owner to upgrade! 💬</b>
"""
    text = text.replace("50 File Upload Limit", f"{get_setting('premium_limit', '50')} File Upload Limit")
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="💬 Contact Owner", url=f"https://t.me/{YOUR_USERNAME.replace('@', '')}", style="success")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_panel")
async def callback_admin_panel(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    
    if user_id not in admin_ids:
        await callback.answer("❌ Admin access required!", show_alert=True)
        return
    
    text = """
╔═══════════════════════╗
    👑 <b>ADMIN PANEL</b> 👑
╚═══════════════════════╝

Select an option below 👇
"""
    
    await callback.message.edit_text(text, reply_markup=get_admin_panel_keyboard(), parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_settings")
async def callback_admin_settings(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("Admin only", show_alert=True)
        return
    text = f"""<b>⚙️ BOT CONTROL CENTER</b>

<b>Current configuration</b>
• Free upload limit: <code>{get_setting('free_limit', '2')}</code>
• Premium upload limit: <code>{get_setting('premium_limit', '50')}</code>
• Force join: <b>{'ON' if get_setting('force_join_enabled', '1') == '1' else 'OFF'}</b>
• Required channel: <code>{html.escape(get_setting('force_channel', CHANNEL_USERNAME))}</code>
• Welcome photo: <b>{'Set' if get_setting('welcome_photo_file_id', '') else 'Not set'}</b>

Choose a setting to edit. Changes are saved permanently."""
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✍️ Edit Welcome Message", callback_data="cfg_welcome", style="primary")],
        [InlineKeyboardButton(text="🖼 Set Welcome Photo", callback_data="cfg_photo", style="primary")],
        [InlineKeyboardButton(text="🆓 Free User Limit", callback_data="cfg_free", style="primary")],
        [InlineKeyboardButton(text="💎 Premium User Limit", callback_data="cfg_premium", style="primary")],
        [InlineKeyboardButton(text="📢 Force-Join Channel", callback_data="cfg_channel", style="primary")],
        [InlineKeyboardButton(text="🔐 Toggle Force Join", callback_data="cfg_force_toggle", style="primary")],
        [InlineKeyboardButton(text="🧩 Feature Switches", callback_data="cfg_features", style="primary")],
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    await callback.message.edit_text(text, reply_markup=kb, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data.in_({"cfg_welcome", "cfg_photo", "cfg_free", "cfg_premium", "cfg_channel"}))
async def callback_config_prompt(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("Admin only", show_alert=True)
        return
    prompts = {
        "cfg_welcome": ("welcome_text", "Send the new welcome message. Placeholders: {name}, {id}, {limit}. Send /cancel to keep the current value."),
        "cfg_photo": ("welcome_photo", "Send the photo you want to use on /start. Send /cancel to cancel."),
        "cfg_free": ("free_limit", "Send the FREE user's maximum file count as a whole number."),
        "cfg_premium": ("premium_limit", "Send the PREMIUM user's maximum file count as a whole number."),
        "cfg_channel": ("force_channel", "Send the required channel username (example: @YourChannel) or public channel link.")
    }
    key, prompt = prompts[callback.data]
    admin_pending[callback.from_user.id] = key
    await callback.message.answer("🛠 <b>ADMIN SETUP</b>\n\n" + prompt, parse_mode="HTML")
    await callback.answer("Waiting for your message")

@dp.callback_query(F.data == "cfg_force_toggle")
async def callback_toggle_force_join(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("Admin only", show_alert=True)
        return
    value = "0" if get_setting("force_join_enabled", "1") == "1" else "1"
    set_setting("force_join_enabled", value)
    _SUB_CACHE.clear()
    await callback.answer("Force join " + ("enabled" if value == "1" else "disabled"), show_alert=True)
    await callback_admin_settings(callback)

@dp.callback_query(F.data == "cfg_features")
async def callback_feature_settings(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("Admin only", show_alert=True)
        return
    names = [("upload", "📤 Upload"), ("search", "🔎 Search"), ("run", "▶️ Run Scripts"),
             ("stats", "📊 Statistics"), ("help", "🛟 Help")]
    rows = []
    for key, label in names:
        state = get_setting("feature_" + key, "1") == "1"
        rows.append([InlineKeyboardButton(text=f"{'🟢' if state else '🔴'} {label}", callback_data=f"cfg_toggle:{key}", style=("success" if state else "danger"))])
    rows.append([InlineKeyboardButton(text="🔙 Settings", callback_data="admin_settings", style="primary")])
    await callback.message.edit_text("<b>🧩 FEATURE SWITCHES</b>\nTap to enable or disable a feature.", reply_markup=InlineKeyboardMarkup(inline_keyboard=rows), parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data.startswith("cfg_toggle:"))
async def callback_toggle_feature(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("Admin only", show_alert=True)
        return
    key = callback.data.split(":", 1)[1]
    if key not in {"upload", "search", "run", "stats", "help"}:
        await callback.answer("Unknown feature", show_alert=True)
        return
    value = "0" if feature_enabled(key) else "1"
    set_setting("feature_" + key, value)
    await callback_feature_settings(callback)

@dp.callback_query(F.data == "admin_bot_uptime")
async def callback_admin_bot_uptime(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if user_id not in admin_ids:
        await callback.answer("❌ Admin access required!", show_alert=True)
        return

    delta = datetime.now() - BOT_START_TIME
    days = delta.days
    hours, rem = divmod(delta.seconds, 3600)
    minutes, seconds = divmod(rem, 60)

    text = f"""╔═══════════════════════╗
    ⏱️ <b>BOT UPTIME</b> ⏱️
╚═══════════════════════╝

🟢 <b>Status:</b> Running
📅 <b>Started:</b> {BOT_START_TIME.strftime('%d %b %Y, %I:%M %p')}
⏳ <b>Uptime:</b> {days}d {hours}h {minutes}m {seconds}s"""

    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Back", callback_data="admin_panel", style="primary")]
    ])
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_total_users_simple")
async def callback_admin_total_users_simple(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if user_id not in admin_ids:
        await callback.answer("❌ Admin access required!", show_alert=True)
        return

    total_users = len(active_users)
    total_active_scripts = len(bot_scripts)

    text = f"""╔═══════════════════════╗
    👥 <b>TOTAL USERS</b> 👥
╚═══════════════════════╝

👤 <b>Total Users:</b> {total_users}
▶️ <b>Currently Running Scripts:</b> {total_active_scripts}"""

    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Back", callback_data="admin_panel", style="primary")]
    ])
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data.startswith("toggle_fav:"))
async def callback_toggle_favorite(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    
    if user_id not in user_favorites:
        user_favorites[user_id] = []
    
    try:
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        
        if file_name in user_favorites[user_id]:
            user_favorites[user_id].remove(file_name)
            c.execute('DELETE FROM favorites WHERE user_id = ? AND file_name = ?', (user_id, file_name))
            await callback.answer("❌ Removed from favorites!", show_alert=True)
        else:
            user_favorites[user_id].append(file_name)
            c.execute('INSERT OR IGNORE INTO favorites (user_id, file_name) VALUES (?, ?)', (user_id, file_name))
            await callback.answer("⭐ Added to favorites!", show_alert=True)
        
        conn.commit()
        conn.close()
        
        await callback_check_files(callback)
        
    except Exception as e:
        logger.error(f"Error toggling favorite: {e}")
        await callback.answer(f"❌ Error: {str(e)}", show_alert=True)

@dp.callback_query(F.data.startswith("file_info:"))
async def callback_file_info(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    
    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    file_path = user_folder / file_name
    
    if not file_path.exists():
        await callback.answer("❌ File not found!", show_alert=True)
        return
    
    file_size = file_path.stat().st_size
    file_size_mb = file_size / (1024 * 1024)
    file_ext = file_path.suffix
    modified_time = datetime.fromtimestamp(file_path.stat().st_mtime)
    
    is_favorite = file_name in user_favorites.get(user_id, [])
    _reap_dead_scripts()
    is_running = f"{user_id}_{file_name}" in bot_scripts
    
    text = f"""
╔═══════════════════════╗
    ℹ️ <b>FILE INFO</b> ℹ️
╚═══════════════════════╝

📄 <b>Name:</b> <code>{file_name}</code>

📦 <b>Type:</b> {file_ext.upper()} File
💾 <b>Size:</b> {file_size_mb:.2f} MB ({file_size} bytes)
📅 <b>Modified:</b> {modified_time.strftime('%Y-%m-%d %H:%M')}
⭐ <b>Favorite:</b> {'Yes ✨' if is_favorite else 'No'}
⚙️ <b>Status:</b> {'🟢 Running' if is_running else '⚪ Not running'}

🔐 <b>MD5:</b> <code>{hashlib.md5(file_path.read_bytes()).hexdigest()[:16]}...</code>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="▶️ Run", callback_data=f"run_script:{file_name}", style="success"),
         InlineKeyboardButton(text="🛑 Stop", callback_data=f"stop_file:{file_name}", style="danger"),
         InlineKeyboardButton(text="🗑️ Delete", callback_data=f"ask_delete:{file_name}", style="danger")],
        [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
         InlineKeyboardButton(text="🏠 Home", callback_data="back_to_main", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.message(F.document)
async def handle_document(message: types.Message):
    user_id = message.from_user.id
    if not feature_enabled("upload") and user_id not in admin_ids:
        await message.answer("⛔ Uploading is disabled by the administrator.")
        return
    
    if user_id in banned_users:
        await message.answer("🚫 You are banned from using this bot!")
        return
    
    if bot_locked and user_id not in admin_ids:
        await message.answer("🔒 Bot is currently locked!")
        return
    
    document = message.document
    file_name = document.file_name
    file_ext = os.path.splitext(file_name)[1].lower()
    
    if file_ext not in ['.py', '.js', '.zip']:
        await message.answer("❌ Only .py, .js, and .zip files are supported!")
        return
    
    current_files = len(user_files.get(user_id, []))
    limit = get_user_file_limit(user_id)
    
    if current_files >= limit:
        await message.answer(
            f"❌ <b>Upload limit reached!</b> ({current_files}/{limit})\n\n"
            f"Your plan allows {limit} file(s). Delete an old file, or contact the admin "
            f"{YOUR_USERNAME} to increase your limit or get 💎 Premium.", parse_mode="HTML")
        return
    
    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    user_folder.mkdir(exist_ok=True)
    
    # Same file name uploaded again (e.g. every bot called bot.py)?
    # Keep the old one running and save the new one under a fresh name: bot_2.py, bot_3.py ...
    original_name = file_name
    existing = {n for n, _ in user_files.get(user_id, [])}
    if (user_folder / file_name).exists() or file_name in existing:
        stem, ext = os.path.splitext(original_name)
        n = 2
        while (user_folder / f"{stem}_{n}{ext}").exists() or f"{stem}_{n}{ext}" in existing:
            n += 1
        file_name = f"{stem}_{n}{ext}"

    file_path = user_folder / file_name
    
    try:
        file_size_kb = document.file_size / 1024
        
        status_msg = await message.answer(
            f"📤 <b>Preparing upload...</b>\n\n"
            f"📄 File: <code>{file_name}</code>\n"
            + (f"ℹ️ Same name already exists, saved as <code>{file_name}</code>\n" if file_name != original_name else "")
            + f"💾 Size: {file_size_kb:.2f} KB\n\n"
            f"▓░░░░░░░░░ 0%",
            parse_mode="HTML"
        )
        
        await asyncio.sleep(0.3)
        await status_msg.edit_text(
            f"📥 <b>Downloading...</b>\n\n"
            f"📄 File: <code>{file_name}</code>\n"
            f"💾 Size: {file_size_kb:.2f} KB\n\n"
            f"▓▓▓░░░░░░░ 30%",
            parse_mode="HTML"
        )
        
        async with LiveStatus(status_msg, "Downloading your file", 
                              f"📄 File: <code>{file_name}</code>\n💾 Size: {file_size_kb:.2f} KB",
                              new=False, delete_on_exit=False):
            await bot.download(document, destination=file_path)
        
        await status_msg.edit_text(
            f"💾 <b>Saving to database...</b>\n\n"
            f"📄 File: <code>{file_name}</code>\n"
            f"💾 Size: {file_size_kb:.2f} KB\n\n"
            f"▓▓▓▓▓▓▓░░░ 70%",
            parse_mode="HTML"
        )
        
        if user_id not in user_files:
            user_files[user_id] = []
        
        user_files[user_id].append((file_name, file_ext[1:]))
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        now = datetime.now().isoformat()
        c.execute('INSERT OR REPLACE INTO user_files (user_id, file_name, file_type, upload_date) VALUES (?, ?, ?, ?)',
                  (user_id, file_name, file_ext[1:], now))
        c.execute('UPDATE bot_stats SET stat_value = stat_value + 1 WHERE stat_name = ?', ('total_uploads',))
        conn.commit()
        conn.close()
        
        bot_stats['total_uploads'] = bot_stats.get('total_uploads', 0) + 1
        
        await status_msg.edit_text(
            f"✅ <b>Finalizing...</b>\n\n"
            f"📄 File: <code>{file_name}</code>\n"
            f"💾 Size: {file_size_kb:.2f} KB\n\n"
            f"▓▓▓▓▓▓▓▓▓▓ 100%",
            parse_mode="HTML"
        )
        
        await asyncio.sleep(0.5)
        
        if file_ext == '.zip':
            keyboard = InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="📦 Extract ZIP", callback_data=f"extract_zip:{file_name}", style="success"),
                 InlineKeyboardButton(text="⭐ Add Favorite", callback_data=f"toggle_fav:{file_name}", style="success")],
                [InlineKeyboardButton(text="ℹ️ File Info", callback_data=f"file_info:{file_name}", style="primary"),
                 InlineKeyboardButton(text="🗑️ Delete", callback_data=f"ask_delete:{file_name}", style="danger")],
                [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
                 InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
            ])
        else:
            keyboard = InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="▶️ Run Now", callback_data=f"run_script:{file_name}", style="success"),
                 InlineKeyboardButton(text="⭐ Add Favorite", callback_data=f"toggle_fav:{file_name}", style="success")],
                [InlineKeyboardButton(text="ℹ️ File Info", callback_data=f"file_info:{file_name}", style="primary"),
                 InlineKeyboardButton(text="🗑️ Delete", callback_data=f"ask_delete:{file_name}", style="danger")],
                [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
                 InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
            ])
        
        await status_msg.edit_text(
            f"""
╔═══════════════════════╗
    ✅ <b>UPLOAD SUCCESS!</b> ✅
╚═══════════════════════╝

📄 <b>File:</b> <code>{file_name}</code>
📦 <b>Type:</b> {file_ext[1:].upper()}
💾 <b>Size:</b> {document.file_size / 1024:.2f} KB
📊 <b>Usage:</b> {current_files + 1}/{format_limit(limit)} files

🎉 File uploaded successfully!
""",
            reply_markup=keyboard,
            parse_mode="HTML"
        )
    except Exception as e:
        logger.error(f"Error uploading file: {e}")
        await message.answer(f"❌ Upload failed: {str(e)}")

import ast
import importlib.util

# import name -> pip package name (when they differ)
IMPORT_TO_PIP = {
    "telebot": "pyTelegramBotAPI", "PIL": "pillow", "bs4": "beautifulsoup4",
    "cv2": "opencv-python-headless", "yaml": "pyyaml", "dotenv": "python-dotenv",
    "telegram": "python-telegram-bot", "sklearn": "scikit-learn", "Crypto": "pycryptodome",
    "dateutil": "python-dateutil", "serial": "pyserial", "jwt": "pyjwt", "fitz": "pymupdf",
    "google": "google-api-python-client", "discord": "discord.py", "pyrogram": "pyrogram tgcrypto",
    "telethon": "telethon", "flask_cors": "flask-cors", "socks": "pysocks", "lxml": "lxml",
    "firebase_admin": "firebase-admin", "yt_dlp": "yt-dlp", "speech_recognition": "SpeechRecognition",
}

def _find_missing_packages(file_path: Path, folder: Path):
    """Read the script's imports and return pip packages that are not installed yet."""
    try:
        tree = ast.parse(file_path.read_text(encoding="utf-8", errors="replace"))
    except Exception:
        return []
    mods = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                mods.add(a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            mods.add(node.module.split(".")[0])
    local = {x.stem for x in folder.glob("*.py")} | {x.name for x in folder.iterdir() if x.is_dir()}
    missing = []
    for m in sorted(mods):
        if m in sys.stdlib_module_names or m in local:
            continue
        try:
            found = importlib.util.find_spec(m) is not None
        except Exception:
            found = False
        if not found:
            missing.extend(IMPORT_TO_PIP.get(m, m).split())
    return missing

def _install_dependencies(file_path: Path, folder: Path, log_file):
    """Blocking: install requirements.txt + auto-detected missing packages. Run in a thread."""
    importlib.invalidate_caches()
    base = [sys.executable, "-m", "pip", "install", "--no-input", "--disable-pip-version-check"]
    req = folder / "requirements.txt"
    try:
        if req.exists():
            marker = folder / ".req_installed"
            req_hash = hashlib.md5(req.read_bytes()).hexdigest()
            if marker.exists() and marker.read_text().strip() == req_hash:
                log_file.write("[HOST] requirements.txt already installed - skipped\n"); log_file.flush()
            else:
                log_file.write("[HOST] Installing requirements.txt ...\n"); log_file.flush()
                r = subprocess.run(base + ["-r", str(req)], stdout=log_file, stderr=log_file, timeout=600)
                if r.returncode == 0:
                    marker.write_text(req_hash)
        missing = _find_missing_packages(file_path, folder)
        if missing:
            log_file.write(f"[HOST] Installing missing packages: {' '.join(missing)}\n"); log_file.flush()
            subprocess.run(base + missing, stdout=log_file, stderr=log_file, timeout=600)
        importlib.invalidate_caches()
    except Exception as e:
        log_file.write(f"[HOST] Dependency install problem: {e}\n"); log_file.flush()

def _clean_child_env():
    """Hosted scripts must NOT inherit the host bot's secrets (token clash / leak)."""
    env = os.environ.copy()
    for k in ("BOT_TOKEN", "OWNER_ID", "ADMIN_ID", "UPDATE_CHANNEL", "YOUR_USERNAME"):
        env.pop(k, None)
    env["PYTHONUNBUFFERED"] = "1"
    return env

def _kill_process_tree(process, timeout=1):
    """Blocking: SIGKILL the script and ALL its children at once, then wait until they are really dead."""
    import signal
    procs = []
    try:
        parent = psutil.Process(process.pid)
        procs = parent.children(recursive=True) + [parent]
    except psutil.NoSuchProcess:
        pass
    # whole process group first (script was started with start_new_session=True)
    try:
        os.killpg(os.getpgid(process.pid), signal.SIGKILL)
    except Exception:
        pass
    for pr in procs:
        try:
            pr.kill()
        except psutil.NoSuchProcess:
            pass
        except Exception:
            pass
    try:
        psutil.wait_procs(procs, timeout=timeout)
    except Exception:
        pass
    try:
        process.wait(timeout=timeout)
    except Exception:
        pass

async def _stop_script_now(script_key):
    """Remove from the running list immediately, then hard-kill. Returns True if something was running."""
    info = bot_scripts.pop(script_key, None)
    if not info:
        return False
    lf = info.get('log_file')
    try:
        if lf and not lf.closed:
            lf.close()
    except Exception:
        pass
    await asyncio.to_thread(_kill_process_tree, info['process'])
    return True

def _reap_dead_scripts():
    """Remove finished/crashed scripts so they can be started again."""
    for key in list(bot_scripts.keys()):
        info = bot_scripts[key]
        if info['process'].poll() is not None:
            lf = info.get('log_file')
            try:
                if lf and not lf.closed:
                    lf.close()
            except Exception:
                pass
            del bot_scripts[key]

@dp.callback_query(F.data.startswith("run_script:"))
async def callback_run_script(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    if not feature_enabled("run") and user_id not in admin_ids:
        await callback.answer("Script running is currently disabled by admin.", show_alert=True)
        return
    file_name = callback.data.split(":", 1)[1]

    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    file_path = user_folder / file_name

    if not file_path.exists():
        await callback.answer("❌ File not found!", show_alert=True)
        return

    _reap_dead_scripts()
    script_key = f"{user_id}_{file_name}"

    if script_key in bot_scripts:
        await callback.answer("⚠️ Already running - stop it first, then try again.")
        await callback.message.answer(
            f"⚠️ <b>This script is already running.</b>\n📄 <code>{html.escape(file_name)}</code>\n\n"
            "Please <b>stop it first</b>, then try again.\n\n"
            "<b>Why?</b> Starting the same script twice makes two copies run at the same time. "
            "They fight each other — for example, two copies of a Telegram bot using the same token "
            "give a <i>\"Conflict: terminated by other getUpdates request\"</i> error, send duplicate "
            "replies, and clash on files or ports. Stopping the old one first makes sure only one "
            "fresh copy runs.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="🛑 Stop Script", callback_data=f"stop_file:{file_name}", style="danger"),
                 InlineKeyboardButton(text="📋 View Output", callback_data=f"view_log:{file_name}", style="primary")]]),
            parse_mode="HTML")
        return

    file_ext = file_path.suffix.lower()
    if file_ext not in ('.py', '.js'):
        await callback.answer("❌ Cannot run this file type!", show_alert=True)
        return

    await callback.answer("⏳ Starting... (installing needed packages, wait a bit)")

    try:
        log_file_path = user_folder / f"{file_path.stem}.log"
        log_file = open(log_file_path, 'w', encoding='utf-8', errors='replace')

        if file_ext == '.py':
            async with LiveStatus(callback.message, "Server loading",
                                  f"📄 <code>{file_name}</code>\n📦 Installing required packages"):
                await asyncio.to_thread(_install_dependencies, file_path, user_folder, log_file)
            cmd = [sys.executable, "-u", str(file_path)]
        else:
            cmd = ['node', str(file_path)]

        try:
            process = subprocess.Popen(
                cmd, cwd=str(user_folder), stdout=log_file, stderr=subprocess.STDOUT,
                env=_clean_child_env(), start_new_session=True
            )
        except FileNotFoundError:
            log_file.close()
            await callback.message.answer("❌ Node.js is not installed on this server, so .js files cannot run. Use a .py file.")
            return

        bot_scripts[script_key] = {
            'process': process,
            'file_name': file_name,
            'script_owner_id': user_id,
            'start_time': datetime.now(),
            'user_folder': str(user_folder),
            'type': file_ext[1:],
            'log_file': log_file
        }

        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('UPDATE bot_stats SET stat_value = stat_value + 1 WHERE stat_name = ?', ('total_runs',))
        conn.commit()
        conn.close()
        bot_stats['total_runs'] = bot_stats.get('total_runs', 0) + 1

        keyboard = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="🛑 Stop Script", callback_data=f"stop_script:{script_key}", style="danger")],
            [InlineKeyboardButton(text="📋 View Output", callback_data=f"view_log:{file_name}", style="primary")],
            [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
             InlineKeyboardButton(text="🏠 Home", callback_data="back_to_main", style="primary")]
        ])

        await callback.message.answer(
            f"✅ <b>Script started!</b> (PID: {process.pid})\n📄 <code>{file_name}</code>\n\n"
            f"Check <b>View Output</b> after a few seconds to see if it is running or crashed.",
            reply_markup=keyboard, parse_mode="HTML"
        )

        # crash check after 5 seconds -> tell the user immediately
        await asyncio.sleep(5)
        if process.poll() is not None:
            _reap_dead_scripts()
            try:
                tail = log_file_path.read_text(errors='replace').strip()[-1500:] or "(no output)"
            except Exception:
                tail = "(log unreadable)"
            await callback.message.answer(
                f"❌ <b>Script stopped (exit code {process.returncode})</b>\n\n<pre>{html.escape(tail)}</pre>",
                parse_mode="HTML"
            )

    except Exception as e:
        logger.error(f"Error running script: {e}")
        await callback.message.answer(f"❌ Error: {str(e)}")

@dp.callback_query(F.data.startswith("view_log:"))
async def callback_view_log(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    file_stem = Path(file_name).stem
    log_path = user_folder / f"{file_stem}.log"

    if not log_path.exists():
        await callback.answer("❌ Koi log nahi mila. Pehle script run karo.", show_alert=True)
        return

    try:
        content = log_path.read_text(errors='replace').strip()
        script_key = f"{user_id}_{file_name}"
        _reap_dead_scripts()
        running_note = "🟢 Status: Running" if script_key in bot_scripts else "🔴 Status: Stopped/Exited"

        if not content:
            content = "(Abhi tak koi output nahi — script chup-chaap chal rahi hai)"
        elif len(content) > 3500:
            content = "...(truncated)...\n" + content[-3500:]

        text = f"""╔═══════════════════════╗
    📋 <b>SCRIPT OUTPUT</b> 📋
╚═══════════════════════╝

📄 <b>File:</b> <code>{file_name}</code>
{running_note}

<pre>{html.escape(content)}</pre>"""

        back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="🔄 Refresh", callback_data=f"view_log:{file_name}", style="primary")],
            [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary")]
        ])
        await callback.message.answer(text, reply_markup=back_keyboard, parse_mode="HTML")
        await callback.answer()
    except Exception as e:
        await callback.answer(f"❌ Log read error: {str(e)}", show_alert=True)

@dp.callback_query(F.data.startswith("stop_script:"))
async def callback_stop_script(callback: types.CallbackQuery):
    script_key = callback.data.split(":", 1)[1]
    info = bot_scripts.get(script_key)

    if not info:
        await callback.answer("❌ Script not found or already stopped!", show_alert=True)
        return
    if info.get('script_owner_id') != callback.from_user.id and callback.from_user.id not in admin_ids:
        await callback.answer("❌ This is not your script!", show_alert=True)
        return

    try:
        await _stop_script_now(script_key)
        await callback.answer("✅ Script stopped successfully!", show_alert=True)

        if callback.from_user.id in admin_ids:
            await callback.message.edit_text("🛑 Script stopped!", parse_mode="HTML")
        else:
            await callback_back_to_main(callback)

    except Exception as e:
        logger.error(f"Error stopping script: {e}")
        await callback.answer(f"❌ Error: {str(e)}", show_alert=True)

@dp.callback_query(F.data.startswith("stop_file:"))
async def callback_stop_file(callback: types.CallbackQuery):
    """🛑 Stop button on the File Info screen."""
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    script_key = f"{user_id}_{file_name}"
    _reap_dead_scripts()
    if script_key not in bot_scripts:
        await callback.answer("ℹ️ This script is not running.", show_alert=True)
        return
    try:
        await _stop_script_now(script_key)
        # refresh the File Info screen (also answers the button press) - status shows "Not running"
        await callback_file_info(callback.model_copy(update={"data": f"file_info:{file_name}"}))
    except Exception as e:
        logger.error(f"Error stopping script: {e}")
        await callback.answer(f"❌ Error: {str(e)}", show_alert=True)

@dp.callback_query(F.data.startswith("extract_zip:"))
async def callback_extract_zip(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    
    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    zip_path = user_folder / file_name
    
    if not zip_path.exists():
        await callback.answer("❌ ZIP file not found!", show_alert=True)
        return
    
    if not zipfile.is_zipfile(zip_path):
        await callback.answer("❌ Invalid ZIP file!", show_alert=True)
        return
    
    try:
        status_text = f"""
╔═══════════════════════╗
    📦 <b>EXTRACTING ZIP</b> 📦
╚═══════════════════════╝

📄 File: <code>{file_name}</code>
⏳ Status: <b>Extracting...</b>

Please wait...
"""
        await callback.message.edit_text(status_text, parse_mode="HTML")
        
        with zipfile.ZipFile(zip_path, 'r') as zip_ref:
            all_files = [n for n in zip_ref.namelist() if not n.startswith('__MACOSX')]
            # strip a single common top-level folder so files land directly in user_folder
            tops = {n.split('/')[0] for n in all_files if n.strip('/')}
            strip = (len(tops) == 1 and all(('/' in n) for n in all_files if n.strip('/') and not n.endswith('/'))
                     and not any(t.lower().endswith(('.py', '.js')) for t in tops))
            for member in zip_ref.infolist():
                if member.filename.startswith('__MACOSX') or member.is_dir():
                    continue
                rel = member.filename.split('/', 1)[1] if strip else member.filename
                if not rel:
                    continue
                dest = (user_folder / rel).resolve()
                if not str(dest).startswith(str(user_folder.resolve())):
                    continue  # zip-slip protection
                dest.parent.mkdir(parents=True, exist_ok=True)
                with zip_ref.open(member) as src, open(dest, 'wb') as out:
                    out.write(src.read())
            if strip:
                all_files = [n.split('/', 1)[1] for n in all_files if '/' in n.strip('/') and not n.endswith('/')]
        
        registered_files = []
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        now = datetime.now().isoformat()
        
        for extracted_file in all_files:
            if extracted_file.endswith('/'):
                continue
            
            file_path = Path(extracted_file)
            file_ext = file_path.suffix.lower()
            
            if file_ext in ['.py', '.js']:
                just_name = file_path.name
                
                # Agar file kisi subfolder mein extract hui hai, use root user_folder mein move karo
                # taaki baad mein run karte waqt file mil jaye (registration sirf naam track karta hai)
                extracted_full_path = user_folder / extracted_file
                target_path = user_folder / just_name
                if extracted_full_path.exists() and extracted_full_path != target_path:
                    if not target_path.exists():
                        shutil.copy2(extracted_full_path, target_path)
                        just_name = target_path.name
                    else:
                        # Naam already exist karta hai to unique bana do (overwrite se bachne ke liye)
                        stem, suf = target_path.stem, target_path.suffix
                        counter = 1
                        new_target = user_folder / f"{stem}_{counter}{suf}"
                        while new_target.exists():
                            counter += 1
                            new_target = user_folder / f"{stem}_{counter}{suf}"
                        shutil.copy2(extracted_full_path, new_target)
                        just_name = new_target.name
                
                if user_id not in user_files:
                    user_files[user_id] = []
                
                user_files[user_id].append((just_name, file_ext[1:]))
                
                c.execute('INSERT OR REPLACE INTO user_files (user_id, file_name, file_type, upload_date) VALUES (?, ?, ?, ?)',
                          (user_id, just_name, file_ext[1:], now))
                
                registered_files.append(just_name)
        
        if user_id in user_files:
            user_files[user_id] = [f for f in user_files[user_id] if f[0] != file_name]
        
        c.execute('DELETE FROM user_files WHERE user_id = ? AND file_name = ?', (user_id, file_name))
        c.execute('DELETE FROM favorites WHERE user_id = ? AND file_name = ?', (user_id, file_name))
        conn.commit()
        conn.close()
        
        if zip_path.exists():
            zip_path.unlink()
        
        registered_text = "\n".join([f"  • <code>{f}</code>" for f in registered_files[:10]])
        if len(registered_files) > 10:
            registered_text += f"\n  ... and {len(registered_files) - 10} more files"
        elif len(registered_files) == 0:
            registered_text = "  <i>No .py or .js files found</i>"
        
        current_count = len(user_files.get(user_id, []))
        limit = get_user_file_limit(user_id)
        
        success_text = f"""
╔═══════════════════════╗
    ✅ <b>EXTRACTION SUCCESS!</b> ✅
╚═══════════════════════╝

📄 <b>ZIP File:</b> <code>{file_name}</code>
📊 <b>Total Extracted:</b> {len(all_files)} files
✅ <b>Registered:</b> {len(registered_files)} files (.py, .js)
🗑️ <b>ZIP Deleted:</b> Automatically

<b>📋 Registered Files:</b>
{registered_text}

📦 <b>Your Files:</b> {current_count} (Unlimited ♾️)

✨ Extraction completed successfully!
"""
        
        keyboard = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="📁 My Files", callback_data="check_files", style="primary"),
             InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
        ])
        
        await callback.message.edit_text(success_text, reply_markup=keyboard, parse_mode="HTML")
        await callback.answer("✅ ZIP extracted & registered!")
        
    except zipfile.BadZipFile:
        await callback.answer("❌ Corrupted ZIP file!", show_alert=True)
    except Exception as e:
        logger.error(f"Error extracting ZIP: {e}")
        await callback.answer(f"❌ Extraction failed: {str(e)}", show_alert=True)

@dp.callback_query(F.data.startswith("ask_delete:"))
async def callback_ask_delete(callback: types.CallbackQuery):
    file_name = callback.data.split(":", 1)[1]
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Yes, delete", callback_data=f"delete_file:{file_name}", style="danger"),
        InlineKeyboardButton(text="↩️ Cancel", callback_data=f"file_info:{file_name}", style="primary")]])
    await callback.message.edit_text(f"🗑️ <b>Delete this file?</b>\n<code>{html.escape(file_name)}</code>\n\nThis cannot be undone.",
                                     reply_markup=kb, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data.startswith("delete_file:"))
async def callback_delete_file(callback: types.CallbackQuery):
    user_id = callback.from_user.id
    file_name = callback.data.split(":", 1)[1]
    
    user_folder = UPLOAD_BOTS_DIR / str(user_id)
    file_path = user_folder / file_name
    
    try:
        # a running script must die first - otherwise it keeps running after the file is deleted
        await _stop_script_now(f"{user_id}_{file_name}")
        if file_path.exists():
            file_path.unlink()
        try:
            (user_folder / f"{Path(file_name).stem}.log").unlink()
        except Exception:
            pass
        
        if user_id in user_files:
            user_files[user_id] = [f for f in user_files[user_id] if f[0] != file_name]
        
        if file_name in user_favorites.get(user_id, []):
            user_favorites[user_id].remove(file_name)
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('DELETE FROM user_files WHERE user_id = ? AND file_name = ?', (user_id, file_name))
        c.execute('DELETE FROM favorites WHERE user_id = ? AND file_name = ?', (user_id, file_name))
        conn.commit()
        conn.close()
        
        await callback.answer("✅ File deleted successfully!", show_alert=True)
        await callback_check_files(callback)
        
    except Exception as e:
        logger.error(f"Error deleting file: {e}")
        await callback.answer(f"❌ Error: {str(e)}", show_alert=True)

@dp.callback_query(F.data == "admin_total_users")
async def callback_admin_total_users(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    user_list = "\n".join([f"• <code>{uid}</code>" for uid in list(active_users)[:15]])
    text = f"""
╔═══════════════════════╗
    👥 <b>USER STATISTICS</b> 👥
╚═══════════════════════╝

📊 <b>Total Users:</b> {len(active_users)}
🚫 <b>Banned:</b> {len(banned_users)}
✅ <b>Active:</b> {len(active_users) - len(banned_users)}

<b>📝 Recent Users (15):</b>
{user_list}

{'...' if len(active_users) > 15 else ''}
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_total_files")
async def callback_admin_total_files(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    total_files = sum(len(files) for files in user_files.values())
    py_files = sum(1 for files in user_files.values() for f in files if f[1] == 'py')
    js_files = sum(1 for files in user_files.values() for f in files if f[1] == 'js')
    zip_files = sum(1 for files in user_files.values() for f in files if f[1] == 'zip')
    
    text = f"""
╔═══════════════════════╗
    📁 <b>FILE STATISTICS</b> 📁
╚═══════════════════════╝

📊 <b>Total Files:</b> {total_files}

<b>📦 By Type:</b>
🐍 Python: {py_files}
🟨 JavaScript: {js_files}
📦 ZIP: {zip_files}

<b>📈 Top Users:</b>
"""
    
    top_users = sorted(user_files.items(), key=lambda x: len(x[1]), reverse=True)[:5]
    for user_id, files in top_users:
        text += f"• User <code>{user_id}</code>: {len(files)} files\n"
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_running_scripts")
async def callback_admin_running_scripts(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    if not bot_scripts:
        text = """
╔═══════════════════════╗
    🚀 <b>RUNNING SCRIPTS</b> 🚀
╚═══════════════════════╝

💤 No scripts running currently
"""
        buttons = []
    else:
        text = f"""
╔═══════════════════════╗
    🚀 <b>RUNNING ({len(bot_scripts)})</b> 🚀
╚═══════════════════════╝

"""
        buttons = []
        for script_key, info in bot_scripts.items():
            runtime = (datetime.now() - info['start_time']).total_seconds()
            text += f"🔸 <code>{info['file_name']}</code>\n"
            text += f"   PID: {info['process'].pid} | User: {info['script_owner_id']}\n"
            text += f"   Runtime: {int(runtime)}s\n\n"
            buttons.append([InlineKeyboardButton(
                text=f"🛑 Stop {info['file_name'][:15]}", 
                callback_data=f"stop_script:{script_key}"
            , style="danger")])
    
    buttons.append([InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")])
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=buttons)
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_premium_users")
async def callback_admin_premium_users(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    premium_users = [(u, data) for u, data in user_subscriptions.items() if data['expiry'] > datetime.now()]
    
    if not premium_users:
        text = """
╔═══════════════════════╗
    💎 <b>PREMIUM USERS</b> 💎
╚═══════════════════════╝

No active premium subscriptions.
"""
    else:
        text = f"""
╔═══════════════════════╗
    💎 <b>PREMIUM ({len(premium_users)})</b> 💎
╚═══════════════════════╝

"""
        for user_id, data in premium_users:
            expiry_date = data['expiry'].strftime('%Y-%m-%d')
            text += (f"💎 User <code>{user_id}</code>\n   Expires: {expiry_date}\n"
                     f"   Limit: {format_limit(get_user_file_limit(user_id))}\n\n")
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="➕ Add Premium", callback_data="add_premium", style="success")],
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_analytics")
async def callback_admin_analytics(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = f"""
╔═══════════════════════╗
    📊 <b>BOT ANALYTICS</b> 📊
╚═══════════════════════╝

<b>📈 GLOBAL STATS:</b>

📤 Total Uploads: {bot_stats.get('total_uploads', 0)}
📥 Total Downloads: {bot_stats.get('total_downloads', 0)}
▶️ Script Runs: {bot_stats.get('total_runs', 0)}
👥 Total Users: {len(active_users)}
📁 Total Files: {sum(len(files) for files in user_files.values())}
🚀 Running Now: {len(bot_scripts)}
⭐ Total Favorites: {sum(len(favs) for favs in user_favorites.values())}

<b>💎 PREMIUM:</b>
Active: {len([u for u in user_subscriptions if user_subscriptions[u]['expiry'] > datetime.now()])}
Expired: {len([u for u in user_subscriptions if user_subscriptions[u]['expiry'] <= datetime.now()])}

<b>🛡️ SECURITY:</b>
Banned Users: {len(banned_users)}
Admins: {len(admin_ids)}
Bot Status: {'🔒 Locked' if bot_locked else '✅ Active'}
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_system_status")
async def callback_admin_system_status(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    cpu = psutil.cpu_percent(interval=1)
    memory = psutil.virtual_memory()
    disk = psutil.disk_usage('/')
    
    text = f"""
╔═══════════════════════╗
    ⚙️ <b>SYSTEM STATUS</b> ⚙️
╚═══════════════════════╝

<b>💻 CPU:</b>
Usage: {cpu}%
{'🟢 Normal' if cpu < 70 else '🟡 High' if cpu < 90 else '🔴 Critical'}

<b>🧠 MEMORY:</b>
Used: {memory.percent}%
Free: {memory.available / (1024**3):.1f} GB
Total: {memory.total / (1024**3):.1f} GB

<b>💾 DISK:</b>
Used: {disk.percent}%
Free: {disk.free / (1024**3):.1f} GB
Total: {disk.total / (1024**3):.1f} GB

<b>🤖 BOT STATUS:</b>
Status: {'🔒 Locked' if bot_locked else '✅ Running'}
Scripts: {len(bot_scripts)} active
Uptime: ✅ Online
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔄 Refresh", callback_data="admin_system_status", style="primary")],
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_add_admin")
async def callback_admin_add_admin(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = """
╔═══════════════════════╗
    ➕ <b>ADD ADMIN</b> ➕
╚═══════════════════════╝

To add a new admin, use:
<code>/addadmin USER_ID</code>

<b>Example:</b>
<code>/addadmin 123456789</code>

The user will get full admin privileges!
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_remove_admin")
async def callback_admin_remove_admin(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = f"""
╔═══════════════════════╗
    ➖ <b>REMOVE ADMIN</b> ➖
╚═══════════════════════╝

<b>Current Admins ({len(admin_ids)}):</b>

"""
    
    for admin_id in admin_ids:
        text += f"👑 <code>{admin_id}</code>\n"
    
    text += "\n<b>To remove:</b>\n<code>/removeadmin USER_ID</code>"
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_ban_user")
async def callback_admin_ban_user(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = f"""
╔═══════════════════════╗
    🚫 <b>BAN USER</b> 🚫
╚═══════════════════════╝

<b>Currently Banned:</b> {len(banned_users)} users

To ban a user, use:
<code>/ban USER_ID REASON</code>

<b>Example:</b>
<code>/ban 123456789 Spam</code>

Banned users cannot use the bot!
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_unban_user")
async def callback_admin_unban_user(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = f"""
╔═══════════════════════╗
    ✅ <b>UNBAN USER</b> ✅
╚═══════════════════════╝

<b>Banned Users:</b> {len(banned_users)}

"""
    
    if banned_users:
        text += "<b>List:</b>\n"
        for ban_id in list(banned_users)[:10]:
            text += f"🚫 <code>{ban_id}</code>\n"
    
    text += "\n<b>To unban:</b>\n<code>/unban USER_ID</code>"
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "lock_bot")
async def callback_lock_bot(callback: types.CallbackQuery):
    global bot_locked
    
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    bot_locked = not bot_locked
    status = "🔒 LOCKED" if bot_locked else "🔓 UNLOCKED"
    
    await callback.answer(f"Bot is now {status}!", show_alert=True)
    await callback_admin_panel(callback)

@dp.callback_query(F.data == "broadcast")
async def callback_broadcast(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = f"""
╔═══════════════════════╗
    📢 <b>BROADCAST</b> 📢
╚═══════════════════════╝

Send a message to all users!

<b>Total Recipients:</b> {len(active_users)}

<b>Command:</b>
<code>/broadcast Your message here</code>

⚠️ Use this feature responsibly!
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "add_premium")
async def callback_add_premium(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    admin_pending[callback.from_user.id] = "add_premium"
    text = (
        "╔═══════════════════════╗\n    💎 <b>ADD PREMIUM</b> 💎\n╚═══════════════════════╝\n\n"
        "Send the <b>user ID</b> now — then pick the duration with a button.\n\n"
        "<b>Shortcut:</b> <code>USER_ID DAYS LIMIT</code>\n"
        "e.g. <code>123456789 30 10</code> → 30 days, 10 files\n\n"
        f"Default premium file limit: <b>{get_setting('premium_limit', '50')}</b>\n"
        "Send /cancel to stop."
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    await callback.message.edit_text(text, reply_markup=kb, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data.startswith("prem_do:"))
async def callback_prem_do(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    _, uid, days = callback.data.split(":")
    expiry, lim = await _grant_premium(int(uid), int(days))
    admin_pending.pop(callback.from_user.id, None)
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="➕ Add another", callback_data="add_premium", style="success")],
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    await callback.message.edit_text(
        f"✅ <b>Premium Added!</b>\n\nUser: <code>{uid}</code>\nDuration: {days} days\n"
        f"Expires: {expiry.strftime('%Y-%m-%d')}\nFile limit: <b>{format_limit(lim)}</b>\n\n"
        f"Change this user's limit: <code>/setlimit {uid} 10</code>",
        reply_markup=kb, parse_mode="HTML")
    await callback.answer("✅ Premium added")

@dp.callback_query(F.data == "admin_clean_files")
async def callback_admin_clean_files(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = """
╔═══════════════════════╗
    🗑️ <b>CLEAN FILES</b> 🗑️
╚═══════════════════════╝

Clean old or unused files from the system.

<b>Options:</b>
• Delete files older than 30 days
• Remove files from banned users
• Clean temp/log files

<b>Command:</b>
<code>/clean OPTION</code>

⚠️ This action cannot be undone!
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_backup_db")
async def callback_admin_backup_db(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    try:
        backup_path = IROTECH_DIR / f"backup_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db"
        
        conn = sqlite3.connect(DATABASE_PATH)
        backup_conn = sqlite3.connect(backup_path)
        conn.backup(backup_conn)
        backup_conn.close()
        conn.close()
        
        await callback.answer("✅ Database backed up!", show_alert=True)
        
        await callback.message.answer_document(
            FSInputFile(backup_path),
            caption="💾 <b>Database Backup</b>\n\nCreated: " + datetime.now().strftime('%Y-%m-%d %H:%M:%S'),
            parse_mode="HTML"
        )
        
        backup_path.unlink()
        
    except Exception as e:
        logger.error(f"Backup error: {e}")
        await callback.answer(f"❌ Backup failed: {str(e)}", show_alert=True)

@dp.callback_query(F.data == "admin_view_logs")
async def callback_admin_view_logs(callback: types.CallbackQuery):
    if callback.from_user.id not in admin_ids:
        await callback.answer("❌ Admin only!", show_alert=True)
        return
    
    text = """
╔═══════════════════════╗
    📝 <b>SYSTEM LOGS</b> 📝
╚═══════════════════════╝

View bot logs and activity.

<b>Available Logs:</b>
• Error logs
• User activity
• Script executions
• Admin actions

Logs are stored in the system directory.
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.callback_query(F.data == "admin_restart_bot")
async def callback_admin_restart_bot(callback: types.CallbackQuery):
    if callback.from_user.id != OWNER_ID:
        await callback.answer("❌ Owner only!", show_alert=True)
        return
    
    text = """
╔═══════════════════════╗
    🔄 <b>RESTART BOT</b> 🔄
╚═══════════════════════╝

⚠️ <b>WARNING:</b>
This will restart the entire bot!

All running scripts will be stopped.
Users may experience brief downtime.

<b>Only use if necessary!</b>

Use <code>/restart</code> to confirm.
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔙 Admin Panel", callback_data="admin_panel", style="primary")]
    ])
    
    await callback.message.edit_text(text, reply_markup=back_keyboard, parse_mode="HTML")
    await callback.answer()

@dp.message(Command("addadmin"))
async def cmd_add_admin(message: types.Message):
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    
    try:
        args = message.text.split()
        if len(args) != 2:
            await message.answer("Usage: /addadmin USER_ID")
            return
        
        new_admin_id = int(args[1])
        
        if new_admin_id in admin_ids:
            await message.answer(f"✅ User {new_admin_id} is already an admin!")
            return
        
        admin_ids.add(new_admin_id)
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('INSERT OR IGNORE INTO admins (user_id) VALUES (?)', (new_admin_id,))
        conn.commit()
        conn.close()
        
        await message.answer(f"✅ User <code>{new_admin_id}</code> added as admin!", parse_mode="HTML")
        
    except ValueError:
        await message.answer("❌ Invalid USER_ID!")
    except Exception as e:
        logger.error(f"Error adding admin: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("removeadmin"))
async def cmd_remove_admin(message: types.Message):
    if message.from_user.id != OWNER_ID:
        await message.answer("❌ Only owner can remove admins!")
        return
    
    try:
        args = message.text.split()
        if len(args) != 2:
            await message.answer("Usage: /removeadmin USER_ID")
            return
        
        remove_admin_id = int(args[1])
        
        if remove_admin_id == OWNER_ID:
            await message.answer("❌ Cannot remove owner!")
            return
        
        if remove_admin_id not in admin_ids:
            await message.answer(f"❌ User {remove_admin_id} is not an admin!")
            return
        
        admin_ids.remove(remove_admin_id)
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('DELETE FROM admins WHERE user_id = ?', (remove_admin_id,))
        conn.commit()
        conn.close()
        
        await message.answer(f"✅ User <code>{remove_admin_id}</code> removed from admins!", parse_mode="HTML")
        
    except ValueError:
        await message.answer("❌ Invalid USER_ID!")
    except Exception as e:
        logger.error(f"Error removing admin: {e}")
        await message.answer(f"❌ Error: {str(e)}")

def _save_custom_limit(user_id, limit):
    """limit=None removes the personal limit."""
    conn = sqlite3.connect(DATABASE_PATH)
    if limit is None:
        custom_limits.pop(user_id, None)
        conn.execute('DELETE FROM user_limits WHERE user_id = ?', (user_id,))
    else:
        custom_limits[user_id] = limit
        conn.execute('INSERT OR REPLACE INTO user_limits (user_id, file_limit) VALUES (?, ?)', (user_id, limit))
    conn.commit()
    conn.close()

async def _grant_premium(user_id, days, limit=None):
    """Give premium (extends if already premium). Returns (expiry, limit_now)."""
    now = datetime.now()
    old = user_subscriptions.get(user_id)
    start = old['expiry'] if old and old['expiry'] > now else now
    expiry = start + timedelta(days=days)
    if limit is None and old and old['expiry'] > now:
        limit = old.get('limit')          # keep the limit of a running premium when only extending
    user_subscriptions[user_id] = {'expiry': expiry, 'limit': limit}
    conn = sqlite3.connect(DATABASE_PATH)
    conn.execute('INSERT OR REPLACE INTO subscriptions (user_id, expiry, file_limit) VALUES (?, ?, ?)',
                 (user_id, expiry.isoformat(), limit))
    conn.commit()
    conn.close()
    try:
        await bot.send_message(
            user_id,
            f"💎 <b>Premium activated!</b>\n\n📅 Valid until: {expiry.strftime('%Y-%m-%d')}\n"
            f"📦 Your file limit: <b>{format_limit(get_user_file_limit(user_id))}</b>",
            parse_mode="HTML")
    except Exception:
        pass   # user may not have started the bot
    return expiry, get_user_file_limit(user_id)

def _user_id_from_reply(message):
    """/addpremium sent as a reply to a forwarded user message -> that user's id."""
    r = message.reply_to_message
    if not r:
        return None
    fo = getattr(r, "forward_origin", None)
    u = getattr(fo, "sender_user", None) if fo else None
    return u.id if u else None

@dp.message(Command("addpremium"))
async def cmd_add_premium(message: types.Message):
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    try:
        args = message.text.split()[1:]
        uid = None
        if args and args[0].lstrip("-").isdigit():
            uid = int(args.pop(0))
        else:
            uid = _user_id_from_reply(message)
        if uid is None:
            await message.answer(
                "💎 <b>Add premium</b>\n\n<code>/addpremium USER_ID</code> → 30 days\n"
                "<code>/addpremium USER_ID 90</code> → 90 days\n"
                "<code>/addpremium USER_ID 30 10</code> → 30 days, 10 files limit\n\n"
                "Or just tap <b>Admin Panel → Premium → Add Premium</b>.", parse_mode="HTML")
            return
        days = int(args[0]) if len(args) >= 1 else 30
        limit = int(args[1]) if len(args) >= 2 else None
        if days <= 0 or (limit is not None and limit < 0):
            await message.answer("❌ Days must be greater than 0 and limit can't be negative!")
            return
        expiry, lim = await _grant_premium(uid, days, limit)
        await message.answer(
            f"✅ <b>Premium Added!</b>\n\nUser: <code>{uid}</code>\nDuration: {days} days\n"
            f"Expires: {expiry.strftime('%Y-%m-%d %H:%M')}\nFile limit: <b>{format_limit(lim)}</b>",
            parse_mode="HTML")
    except ValueError:
        await message.answer("❌ Invalid input! Example: /addpremium 123456789 30 10")
    except Exception as e:
        logger.error(f"Error adding premium: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("addlimit"))
async def cmd_add_limit(message: types.Message):
    """/addlimit USER_ID N  -> give the user N more files on top of their current limit."""
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    a = message.text.split()[1:]
    if len(a) != 2 or not a[0].isdigit() or not a[1].lstrip("-").isdigit():
        await message.answer("Usage: <code>/addlimit USER_ID N</code>  (adds N more files)", parse_mode="HTML")
        return
    uid, extra = int(a[0]), int(a[1])
    current = get_user_file_limit(uid)
    new = max(0, current + extra)
    _save_custom_limit(uid, new)
    await message.answer(f"✅ User <code>{uid}</code>: file limit {current} → <b>{new}</b>", parse_mode="HTML")
    try:
        await bot.send_message(uid, f"📦 Your file limit was increased to <b>{new} files</b>.", parse_mode="HTML")
    except Exception:
        pass

@dp.message(Command("setlimit"))
async def cmd_set_limit(message: types.Message):
    """/setlimit USER_ID N  or  /setlimit USER_ID reset"""
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    a = message.text.split()[1:]
    if len(a) != 2 or not a[0].isdigit() or not (a[1].isdigit() or a[1].lower() == "reset"):
        await message.answer("Usage: <code>/setlimit USER_ID N</code> or <code>/setlimit USER_ID reset</code>",
                             parse_mode="HTML")
        return
    uid = int(a[0])
    if a[1].lower() == "reset":
        _save_custom_limit(uid, None)
        await message.answer(f"✅ User <code>{uid}</code>: back to the normal limit "
                             f"(<b>{format_limit(get_user_file_limit(uid))}</b>).", parse_mode="HTML")
        return
    _save_custom_limit(uid, int(a[1]))
    await message.answer(f"✅ User <code>{uid}</code>: file limit set to <b>{a[1]}</b>.", parse_mode="HTML")
    try:
        await bot.send_message(uid, f"📦 Your file limit is now <b>{a[1]} files</b>.", parse_mode="HTML")
    except Exception:
        pass

@dp.message(Command("ban"))
async def cmd_ban_user(message: types.Message):
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    
    try:
        args = message.text.split(maxsplit=2)
        if len(args) < 2:
            await message.answer("Usage: /ban USER_ID [REASON]")
            return
        
        ban_user_id = int(args[1])
        reason = args[2] if len(args) > 2 else "No reason provided"
        
        if ban_user_id in admin_ids:
            await message.answer("❌ Cannot ban an admin!")
            return
        
        banned_users.add(ban_user_id)
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('INSERT OR REPLACE INTO banned_users (user_id, banned_date, reason) VALUES (?, ?, ?)',
                  (ban_user_id, datetime.now().isoformat(), reason))
        conn.commit()
        conn.close()
        
        await message.answer(f"🚫 User <code>{ban_user_id}</code> has been banned!\n\nReason: {reason}", parse_mode="HTML")
        
    except ValueError:
        await message.answer("❌ Invalid USER_ID!")
    except Exception as e:
        logger.error(f"Error banning user: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("unban"))
async def cmd_unban_user(message: types.Message):
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    
    try:
        args = message.text.split()
        if len(args) != 2:
            await message.answer("Usage: /unban USER_ID")
            return
        
        unban_user_id = int(args[1])
        
        if unban_user_id not in banned_users:
            await message.answer(f"❌ User {unban_user_id} is not banned!")
            return
        
        banned_users.remove(unban_user_id)
        
        conn = sqlite3.connect(DATABASE_PATH)
        c = conn.cursor()
        c.execute('DELETE FROM banned_users WHERE user_id = ?', (unban_user_id,))
        conn.commit()
        conn.close()
        
        await message.answer(f"✅ User <code>{unban_user_id}</code> has been unbanned!", parse_mode="HTML")
        
    except ValueError:
        await message.answer("❌ Invalid USER_ID!")
    except Exception as e:
        logger.error(f"Error unbanning user: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("broadcast"))
async def cmd_broadcast(message: types.Message):
    if message.from_user.id not in admin_ids:
        await message.answer("❌ Permission denied!")
        return
    
    try:
        broadcast_text = message.text.replace("/broadcast", "", 1).strip()
        
        if not broadcast_text:
            await message.answer("Usage: /broadcast Your message here")
            return
        
        sent_count = 0
        failed_count = 0
        
        status_msg = await message.answer(f"📢 Broadcasting to {len(active_users)} users...")
        
        for user_id in active_users:
            if user_id in banned_users:
                continue
            
            try:
                await bot.send_message(user_id, f"📢 <b>Announcement:</b>\n\n{broadcast_text}", parse_mode="HTML")
                sent_count += 1
                await asyncio.sleep(0.05)
            except Exception as e:
                logger.error(f"Failed to send to {user_id}: {e}")
                failed_count += 1
        
        await status_msg.edit_text(
            f"✅ <b>Broadcast Complete!</b>\n\n"
            f"✅ Sent: {sent_count}\n"
            f"❌ Failed: {failed_count}",
            parse_mode="HTML"
        )
        
    except Exception as e:
        logger.error(f"Error broadcasting: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("search"))
async def cmd_search_files(message: types.Message):
    user_id = message.from_user.id
    
    try:
        args = message.text.split(maxsplit=1)
        if len(args) < 2:
            await message.answer("Usage: /search filename")
            return
        
        search_term = args[1].lower()
        user_file_list = user_files.get(user_id, [])
        
        matches = [f for f in user_file_list if search_term in f[0].lower()]
        
        if not matches:
            await message.answer(f"🔍 No files found matching '<code>{search_term}</code>'", parse_mode="HTML")
            return
        
        text = f"🔍 <b>Search Results ({len(matches)}):</b>\n\n"
        
        for file_name, file_type in matches:
            icon = "🐍" if file_type == "py" else "🟨" if file_type == "js" else "📦"
            text += f"{icon} <code>{file_name}</code>\n"
        
        await message.answer(text, parse_mode="HTML")
        
    except Exception as e:
        logger.error(f"Search error: {e}")
        await message.answer(f"❌ Error: {str(e)}")

@dp.message(Command("help"))
async def cmd_help(message: types.Message):
    text = """
╔═══════════════════════╗
    ℹ️ <b>HELP & INFO</b> ℹ️
╚═══════════════════════╝

<b>🎯 HOW TO USE:</b>

1️⃣ <b>Upload Files:</b>
   • Click 'Upload File'
   • Send your .py, .js, or .zip file
   • File will be saved automatically

2️⃣ <b>Run Scripts:</b>
   • Go to 'My Files'
   • Click 'Run' on any file
   • Monitor script execution

3️⃣ <b>Manage Files:</b>
   • View all files in 'My Files'
   • Add to favorites with ⭐
   • Delete unwanted files

4️⃣ <b>Search:</b>
   • Use /search [filename]
   • Quick file lookup

━━━━━━━━━━━━━━━━━━━━
<b>💡 COMMANDS:</b>

/start - Start the bot
/help - Show this help
/search - Search files
/stats - Your statistics
/premium - Premium info

<b>Need help? Contact owner! 💬</b>
"""
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎯 Features", callback_data="all_features", style="primary")],
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await message.answer(text, reply_markup=back_keyboard, parse_mode="HTML")

@dp.message(Command("stats"))
async def cmd_stats(message: types.Message):
    user_id = message.from_user.id
    user_file_count = len(user_files.get(user_id, []))
    user_fav_count = len(user_favorites.get(user_id, []))
    is_premium = user_id in user_subscriptions and user_subscriptions[user_id]['expiry'] > datetime.now()
    
    text = f"""
╔═══════════════════════╗
    📊 <b>YOUR STATISTICS</b> 📊
╚═══════════════════════╝

<b>👤 USER INFO:</b>

🆔 User ID: <code>{user_id}</code>
👤 Name: {message.from_user.full_name}
📦 Files Uploaded: {user_file_count} (Unlimited ♾️)
⭐ Favorites: {user_fav_count}
💎 Account: Free 🆓 (Unlimited ♾️)
🚀 Running: {sum(1 for k in bot_scripts if k.startswith(f"{user_id}_"))}

━━━━━━━━━━━━━━━━━━━━
📈 <b>USAGE:</b>

📤 Uploads: {bot_stats.get('total_uploads', 0)}
📥 Downloads: {bot_stats.get('total_downloads', 0)}
▶️ Script Runs: {bot_stats.get('total_runs', 0)}

{'✅ Bot Status: Active' if not bot_locked else '🔒 Bot: Maintenance'}
"""
    
    if user_id in admin_ids:
        text += f"\n━━━━━━━━━━━━━━━━━━━━\n👑 <b>ADMIN STATS:</b>\n"
        text += f"👥 Total Users: {len(active_users)}\n"
        text += f"📁 Total Files: {sum(len(files) for files in user_files.values())}\n"
    
    back_keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🏠 Main Menu", callback_data="back_to_main", style="primary")]
    ])
    
    await message.answer(text, reply_markup=back_keyboard, parse_mode="HTML")

@dp.message(F.photo)
async def admin_receive_welcome_photo(message: types.Message):
    pending = admin_pending.get(message.from_user.id)
    if pending != "welcome_photo":
        return
    if message.from_user.id not in admin_ids:
        return
    file_id = message.photo[-1].file_id
    set_setting("welcome_photo_file_id", file_id)
    admin_pending.pop(message.from_user.id, None)
    await message.answer("✅ Welcome photo saved. It will appear on the next /start.")

class _FakeMsg:
    """Lets inline-button handlers run from a normal message: edit -> new message."""
    def __init__(self, m): self._m = m
    async def edit_text(self, *a, **k): return await self._m.answer(*a, **k)
    async def edit_caption(self, caption=None, **k): return await self._m.answer(caption, **k)
    async def edit_reply_markup(self, *a, **k): return None
    async def delete(self, *a, **k): return None
    def __getattr__(self, n): return getattr(self._m, n)

class _FakeCb:
    def __init__(self, m, data):
        self.message, self.from_user, self.data, self.bot = _FakeMsg(m), m.from_user, data, m.bot
    async def answer(self, text=None, show_alert=False, **k):
        if text and show_alert: await self.message.edit_text(text)

_SCREENS = {}
async def _open_screen(message, action):
    if bot_locked and message.from_user.id not in admin_ids:
        return await message.answer("🔧 Bot is in maintenance mode.")
    if action == "upload_file":
        return await callback_upload_file_from_message(message)
    fn = _SCREENS.get(action)
    if fn:
        await fn(_FakeCb(message, action))

@dp.message(F.text)
async def admin_config_text_input(message: types.Message):
    user_id = message.from_user.id
    pending = admin_pending.get(user_id)
    if pending:
        if user_id not in admin_ids:
            admin_pending.pop(user_id, None)
            return
        value = message.text.strip()
        if value.lower() == "/cancel":
            admin_pending.pop(user_id, None)
            await message.answer("Cancelled.")
            return
        if pending == "add_premium":
            parts = value.split()
            if not parts or not parts[0].isdigit():
                await message.answer("Please send the numeric USER ID (or /cancel).")
                return
            uid = int(parts[0])
            if len(parts) >= 2 and parts[1].isdigit() and int(parts[1]) > 0:
                lim = int(parts[2]) if len(parts) >= 3 and parts[2].isdigit() else None
                expiry, now_lim = await _grant_premium(uid, int(parts[1]), lim)
                admin_pending.pop(user_id, None)
                await message.answer(
                    f"✅ <b>Premium Added!</b>\n\nUser: <code>{uid}</code>\nDuration: {parts[1]} days\n"
                    f"Expires: {expiry.strftime('%Y-%m-%d')}\nFile limit: <b>{format_limit(now_lim)}</b>",
                    parse_mode="HTML")
                return
            kb = InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="7 days", callback_data=f"prem_do:{uid}:7", style="primary"),
                 InlineKeyboardButton(text="30 days", callback_data=f"prem_do:{uid}:30", style="success")],
                [InlineKeyboardButton(text="90 days", callback_data=f"prem_do:{uid}:90", style="primary"),
                 InlineKeyboardButton(text="1 year", callback_data=f"prem_do:{uid}:365", style="primary")]])
            await message.answer(f"💎 Premium for <code>{uid}</code> — choose the duration:",
                                 reply_markup=kb, parse_mode="HTML")
            return
        if pending == "welcome_photo":
            await message.answer("Please send an image, or /cancel to cancel.")
            return
        if pending in {"free_limit", "premium_limit"}:
            try:
                number = int(value)
                if number < 0 or number > 100000:
                    raise ValueError()
            except ValueError:
                await message.answer("Please send a whole number from 0 to 100000.")
                return
            set_setting(pending, str(number))
        elif pending == "force_channel":
            if not (value.startswith("@") or value.startswith("https://t.me/")):
                await message.answer("Send a public channel username such as @YourChannel or https://t.me/YourChannel.")
                return
            channel = value.rstrip("/").split("/")[-1] if value.startswith("https://t.me/") else value
            set_setting("force_channel", channel if channel.startswith("@") else "@" + channel)
            _SUB_CACHE.clear()
            _SUB_CHECK_DISABLED_UNTIL = 0.0
        elif pending == "welcome_text":
            if len(value) > 3500:
                await message.answer("Welcome message is too long. Keep it under 3500 characters.")
                return
            set_setting("welcome_text", value)
        admin_pending.pop(user_id, None)
        await message.answer("✅ Setting saved permanently.", reply_markup=get_reply_keyboard(user_id))
        return

    shortcuts = {
        "📤 Upload": "upload_file", "📁 My Files": "check_files",
        "📊 My Stats": "statistics", "💎 Premium": "get_premium",
        "ℹ️ Help": "help_info", "🏠 Main Menu": "back_to_main",
        "👑 Admin Panel": "admin_panel"
    }
    if message.text in shortcuts:
        if message.text == "👑 Admin Panel" and user_id not in admin_ids:
            return
        await _open_screen(message, shortcuts[message.text])

async def callback_upload_file_from_message(message):
    if not feature_enabled("upload") and message.from_user.id not in admin_ids:
        await message.answer("Upload is currently disabled by admin.")
        return
    if bot_locked and message.from_user.id not in admin_ids:
        await message.answer("Bot is in maintenance mode.")
        return
    await message.answer(f"📤 <b>UPLOAD CENTER</b>\nSend a .py, .js or .zip file here.\nYour limit: {format_limit(get_user_file_limit(message.from_user.id))}",
                         reply_markup=get_main_keyboard(message.from_user.id), parse_mode="HTML")

async def web_server():
    app = web.Application()
    
    async def handle(request):
        return web.Response(text="🚀 Advanced File Host Bot - Powered by Aiogram & Aiohttp!")
    
    app.router.add_get('/', handle)
    app.router.add_get('/health', handle)
    
    runner = web.AppRunner(app)
    await runner.setup()
    PORT = int(os.getenv('SERVER_PORT') or os.getenv('PORT') or 5000)
    site = web.TCPSite(runner, '0.0.0.0', PORT)
    await site.start()
    logger.info(f"🌐 Web server started on port {PORT}")

_SCREENS.update({"check_files": callback_check_files, "statistics": callback_statistics,
    "get_premium": callback_get_premium, "help_info": callback_help_info,
    "back_to_main": callback_back_to_main, "admin_panel": callback_admin_panel,
    "my_favorites": callback_my_favorites, "bot_speed": callback_bot_speed})

@dp.message(Command("menu"))
async def cmd_menu(message: types.Message):
    await message.answer("🏠 <b>MAIN MENU</b>", reply_markup=get_main_keyboard(message.from_user.id), parse_mode="HTML")

@dp.message(Command("files"))
async def cmd_files(message: types.Message):
    await _open_screen(message, "check_files")

@dp.message(Command("favorites"))
async def cmd_favs(message: types.Message):
    await _open_screen(message, "my_favorites")

@dp.message(Command("ping"))
async def cmd_ping(message: types.Message):
    t = time.time(); m = await message.answer("🏓 Pong...")
    await m.edit_text(f"🏓 Pong! <b>{(time.time()-t)*1000:.0f} ms</b>", parse_mode="HTML")

async def _set_commands():
    try:
        await bot.set_my_commands([
            types.BotCommand(command="start", description="Start the bot"),
            types.BotCommand(command="menu", description="Open main menu"),
            types.BotCommand(command="files", description="My uploaded files"),
            types.BotCommand(command="favorites", description="My favorite files"),
            types.BotCommand(command="stats", description="My statistics"),
            types.BotCommand(command="ping", description="Check bot speed"),
            types.BotCommand(command="help", description="Help & commands")])
    except Exception as e:
        logger.warning(f"set_my_commands failed: {e}")

async def keep_alive():
    """Render free web services sleep after ~15 min without HTTP traffic; ping ourselves."""
    url = os.getenv("RENDER_EXTERNAL_URL") or os.getenv("KEEP_ALIVE_URL")
    if not url:
        return
    await asyncio.sleep(60)
    while True:
        try:
            async with aiohttp.ClientSession() as sess:
                async with sess.get(url.rstrip("/") + "/health", timeout=aiohttp.ClientTimeout(total=20)) as r:
                    logger.info(f"keep-alive {r.status}")
        except Exception as e:
            logger.warning(f"keep-alive failed: {e}")
        await asyncio.sleep(600)

async def auto_backup():
    """Render free disk is wiped on restart/redeploy: send the DB to the owner every 6 hours."""
    await asyncio.sleep(120)
    while True:
        try:
            if DATABASE_PATH.exists():
                await bot.send_document(OWNER_ID, FSInputFile(DATABASE_PATH),
                                        caption=f"💾 Auto backup {datetime.now():%Y-%m-%d %H:%M}")
        except Exception as e:
            logger.warning(f"auto backup failed: {e}")
        await asyncio.sleep(6 * 3600)

async def main():
    logger.info("🚀 Starting Advanced File Host Bot...")
    
    asyncio.create_task(web_server())
    await _set_commands()
    asyncio.create_task(keep_alive())
    asyncio.create_task(auto_backup())
    
    await dp.start_polling(bot)

if __name__ == "__main__":
    asyncio.run(main())
