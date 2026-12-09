# -*- coding: utf-8 -*-
"""
Unified Telegram Bot — OpenVPN management + Remote Refresh IP updater.
Runs as root. Single token, single process.
"""

import asyncio
import os
import subprocess
import time
from datetime import datetime, timedelta, timezone
from typing import Optional, Tuple, List, Dict
from html import escape
import glob
import json
import traceback
import re
import hashlib, hmac as _hmac_mod
import base64
import tempfile
import requests
import shlex
import shutil
import socket
import threading
import logging
import paramiko

from OpenSSL import crypto
import pytz
import pyzipper

from telegram import (
    Update, InlineKeyboardButton, InlineKeyboardMarkup, InputFile,
    ReplyKeyboardMarkup, KeyboardButton
)
from telegram.ext import (
    Application, CommandHandler, CallbackQueryHandler, ContextTypes,
    MessageHandler, filters
)

from config import TOKEN, ADMIN_ID
try:
    from config import BACKUP_PASSWORD
except ImportError:
    BACKUP_PASSWORD = None
from backup_restore import (
    create_backup as br_create_backup,
    apply_restore,
    BACKUP_OUTPUT_DIR,
    MANIFEST_NAME
)

logging.basicConfig(
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    level=logging.INFO,
)
logger = logging.getLogger(__name__)

# =====================================================================
#  OPENVPN SECTION — Constants / Globals
# =====================================================================
BOT_VERSION = "HYBRID OVPN+RR v2.6"
TELEGRAPH_TOKEN_FILE = "/root/monitor_bot/telegraph_token.txt"
TELEGRAPH_SHORT_NAME = "vpn-bot"
TELEGRAPH_AUTHOR = "VPN Bot"

KEYS_DIR = "/root"
OPENVPN_DIR = "/etc/openvpn"
EASYRSA_DIR = "/etc/openvpn/easy-rsa"
STATUS_LOG = "/var/log/openvpn/status.log"
CCD_DIR = "/etc/openvpn/ccd"

SEND_NEW_OVPN_ON_RENEW = False
TM_TZ = pytz.timezone("Asia/Ashgabat")

MGMT_SOCKET = "/var/run/openvpn.sock"
MANAGEMENT_HOST = "127.0.0.1"
MANAGEMENT_PORT = 7505
MANAGEMENT_TIMEOUT = 3

MIN_ONLINE_ALERT = 15
ALERT_INTERVAL_SEC = 300
last_alert_time = 0
alert_enabled = True
clients_last_online = set()

TRAFFIC_DB_PATH = "/root/monitor_bot/traffic_usage.json"
TRAFFIC_HISTORY_DIR = "/root/monitor_bot/traffic_history"
TRAFFIC_ALERT_PATH = "/root/monitor_bot/traffic_alerts.json"
traffic_usage: Dict[str, Dict[str, int]] = {}
_last_session_state = {}
_last_traffic_save_time = 0
TRAFFIC_SAVE_INTERVAL = 60
_traffic_midnight_saved = False  # flag to save snapshot once per day

CLIENT_META_PATH = "/root/monitor_bot/clients_meta.json"
client_meta: Dict[str, Dict[str, str]] = {}

ENFORCE_INTERVAL_SECONDS = 43200  # 12 hours

ROOT_ARCHIVE_EXCLUDE_GLOBS = ["/root/*.tar.gz", "/root/*.tgz"]
EXCLUDE_TEMP_DIR = "/root/monitor_bot/.excluded_root_archives"

PAGE_SIZE_KEYS = 40

MENU_MESSAGE_ID = None
MENU_CHAT_ID = None

_notified_expiry: Dict[str, str] = {}
UPCOMING_EXPIRY_DAYS = 1

# =====================================================================
#  REMOTE REFRESH SECTION — Constants
# =====================================================================
RR_IP_FILE = "/var/www/html/current_vpn_ip.txt"
RR_HISTORY_FILE = "/var/lib/remote_refresh/history.log"
RR_PORT_FILE = "/var/www/html/current_vpn_port.txt"
RR_IP_SCAN_FLAG = "/var/www/html/ip_scan_off.txt"
RR_PORT_SCAN_FLAG = "/var/www/html/port_scan_off.txt"
RR_VERSION_FILE = "/var/www/html/router/version.txt"
RR_BEACON_LOG = "/var/log/nginx/access.log"
RR_DOMAIN_LIST_FILE = "/var/www/html/router/domain_list.txt"
RR_PROTOCOL_FILE = "/var/www/html/router/protocol.txt"
RR_PPTP_IP_FILE = "/var/www/html/current_pptp_ip.txt"
RR_IP_FILE_AGTS = "/var/www/html/current_vpn_ip_agts.txt"
RR_IP_FILE_TELEKOM = "/var/www/html/current_vpn_ip_telekom.txt"
RR_PPTP_IP_FILE_AGTS = "/var/www/html/current_pptp_ip_agts.txt"
RR_PPTP_IP_FILE_TELEKOM = "/var/www/html/current_pptp_ip_telekom.txt"
# "all" on a pool IP means it works on both ISPs without shaping, so both
# АГТС and Телеком routers can use it (see _auto_ip_check_single).
ISP_NAMES = {"agts": "АГТС", "telekom": "Телеком", "all": "АГТС+Телеком", "grp": "Для групп"}

# OUI vendor lookup (first 3 bytes of MAC → manufacturer)
_OUI_VENDORS = {
    # ASUS
    "24:CF:24": "ASUS", "2C:4D:54": "ASUS", "04:92:26": "ASUS",
    "1C:87:2C": "ASUS", "AC:9E:17": "ASUS", "B0:6E:BF": "ASUS",
    "50:46:5D": "ASUS", "38:D5:47": "ASUS", "10:7B:44": "ASUS",
    "D8:50:E6": "ASUS", "40:B0:34": "ASUS", "60:45:CB": "ASUS",
    "90:E6:BA": "ASUS", "F4:6D:04": "ASUS", "00:0C:6E": "ASUS",
    "74:D0:2B": "ASUS", "14:DA:E9": "ASUS", "4C:ED:FB": "ASUS",
    "C8:7F:54": "ASUS", "FC:34:97": "ASUS", "A0:36:9F": "ASUS",
    # TP-Link
    "50:3E:AA": "TP-Link", "14:CC:20": "TP-Link", "30:B4:9E": "TP-Link",
    "54:AF:97": "TP-Link", "60:E3:27": "TP-Link", "64:70:02": "TP-Link",
    "98:DA:C4": "TP-Link", "AC:84:C6": "TP-Link", "C0:06:C3": "TP-Link",
    "D4:6E:0E": "TP-Link", "F4:EC:38": "TP-Link", "B0:4E:26": "TP-Link",
    "EC:08:6B": "TP-Link", "F8:D1:11": "TP-Link", "5C:A6:E6": "TP-Link",
    "78:44:76": "TP-Link", "B0:95:75": "TP-Link", "90:F6:52": "TP-Link",
    "C0:25:E9": "TP-Link", "CC:32:E5": "TP-Link", "18:A6:F7": "TP-Link",
    "24:2F:D0": "TP-Link", "A4:2B:B0": "TP-Link", "34:60:F9": "TP-Link",
    # Huawei / HiSilicon
    "00:E0:FC": "Huawei", "48:46:FB": "Huawei", "88:28:B3": "Huawei",
    "CC:A2:23": "Huawei", "04:F9:38": "Huawei", "10:47:80": "Huawei",
    "20:A6:CD": "Huawei", "28:6E:D4": "Huawei", "48:DB:50": "Huawei",
    "5C:7D:5E": "Huawei", "70:72:3C": "Huawei", "80:D0:9B": "Huawei",
    "E8:68:19": "Huawei", "F8:4A:BF": "Huawei", "0C:96:BF": "Huawei",
    "24:09:95": "Huawei", "D4:6A:A8": "Huawei", "B4:30:52": "Huawei",
    "88:44:77": "Huawei", "C4:86:E9": "Huawei", "F4:C7:14": "Huawei",
    "B8:E3:B1": "Huawei", "00:46:4B": "Huawei", "AC:E2:15": "Huawei",
    "34:29:12": "Huawei", "58:60:5F": "Huawei", "C8:14:51": "Huawei",
    # Xiaomi / Redmi
    "78:11:DC": "Xiaomi", "64:CC:2E": "Xiaomi", "28:6C:07": "Xiaomi",
    "00:9E:C8": "Xiaomi", "7C:1C:4E": "Xiaomi", "50:64:2B": "Xiaomi",
    "58:44:98": "Xiaomi", "34:CE:00": "Xiaomi", "84:D8:1B": "Xiaomi",
    "D4:3B:04": "Xiaomi", "F0:24:75": "Xiaomi", "8C:DE:F9": "Xiaomi",
    "04:CF:8C": "Xiaomi", "AC:3B:77": "Xiaomi", "C4:4B:D1": "Xiaomi",
    "B0:E2:35": "Xiaomi", "FC:64:3A": "Xiaomi", "74:23:44": "Xiaomi",
    # D-Link
    "1C:7E:E5": "D-Link", "28:10:7B": "D-Link", "FC:75:16": "D-Link",
    "84:C9:B2": "D-Link", "C4:E9:0A": "D-Link", "78:54:2E": "D-Link",
    "B8:A3:86": "D-Link", "C8:BE:19": "D-Link", "F0:B4:D2": "D-Link",
    # Netgear
    "2C:B0:5D": "Netgear", "44:94:FC": "Netgear", "A0:04:60": "Netgear",
    "B0:7F:B9": "Netgear", "C0:3F:0E": "Netgear", "E0:46:9A": "Netgear",
    "84:1B:5E": "Netgear", "6C:B0:CE": "Netgear", "9C:3D:CF": "Netgear",
    # Tenda
    "C8:3A:35": "Tenda", "CC:2D:E0": "Tenda", "D8:32:14": "Tenda",
    "08:10:79": "Tenda", "B0:83:FE": "Tenda", "EC:F0:FE": "Tenda",
    # ZTE
    "00:19:CB": "ZTE", "00:1E:73": "ZTE", "30:4C:7E": "ZTE",
    "54:22:F8": "ZTE", "68:77:24": "ZTE", "9C:D2:4B": "ZTE",
    "E0:19:54": "ZTE", "18:68:CB": "ZTE", "C8:64:C7": "ZTE",
    # Keenetic / ZyXEL
    "50:FF:20": "Keenetic", "04:BF:6D": "Keenetic", "FC:4D:8D": "ZyXEL",
    # Mikrotik
    "48:8F:5A": "MikroTik", "6C:3B:6B": "MikroTik", "D4:CA:6D": "MikroTik",
    "CC:2D:E0": "MikroTik", "E4:8D:8C": "MikroTik", "74:4D:28": "MikroTik",
    # Mercusys
    "50:A4:D0": "Mercusys", "94:83:C4": "Mercusys",
}

# Full IEEE list (~35k prefixes) downloaded by the bot itself and refreshed
# monthly; the hand table above stays first (nicer names) and is the fallback.
OUI_DB_FILE = "/root/monitor_bot/oui.json"
OUI_SOURCES = (
    "https://standards-oui.ieee.org/oui/oui.csv",
    "https://www.wireshark.org/download/automated/data/manuf",
)
OUI_REFRESH_S = 30 * 24 * 3600
_oui_db = None   # {"AABBCC": "Vendor"} loaded lazily


def _short_vendor(name: str) -> str:
    """'TP-LINK TECHNOLOGIES CO.,LTD.' -> 'TP-LINK', 'Apple, Inc.' -> 'Apple'."""
    n = " ".join((name or "").split())
    junk = re.compile(r"[\s,.]*\b(co|company|corp|corporation|inc|incorporated|ltd|limited|llc|"
                      r"gmbh|ag|s\.?a|s\.?p\.?a|b\.?v|oy|ab|pte|pvt|plc|kg|"
                      r"technologies|technology|tech|electronics|electronic|communications?|"
                      r"international|industrial|group|holdings?)\b\.?[\s,.]*$", re.I)
    prev = None
    while prev != n:
        prev = n
        n = junk.sub("", n).strip(" ,.-&")
    return (n or (name or "").strip())[:28]


def _parse_oui_text(text: str) -> dict:
    """IEEE oui.csv or Wireshark manuf -> {"AABBCC": "Vendor"} (24-bit prefixes only)."""
    import csv, io
    out = {}
    if text.lstrip().startswith("Registry,"):
        for row in csv.reader(io.StringIO(text)):
            if len(row) >= 3 and row[0] == "MA-L" and re.fullmatch(r"[0-9A-Fa-f]{6}", row[1] or ""):
                out[row[1].upper()] = _short_vendor(row[2])
    else:
        for line in text.splitlines():
            if not line or line.startswith("#"):
                continue
            f = line.split("\t")
            pre = f[0].strip()
            if not re.fullmatch(r"[0-9A-Fa-f]{2}(:[0-9A-Fa-f]{2}){2}", pre):
                continue           # skip /28, /36 blocks
            long_name = f[2] if len(f) > 2 and f[2].strip() else (f[1] if len(f) > 1 else "")
            if long_name.strip():
                out[pre.replace(":", "").upper()] = _short_vendor(long_name)
    return out


def _oui_load() -> dict:
    global _oui_db
    if _oui_db is None:
        try:
            with open(OUI_DB_FILE, encoding="utf-8") as f:
                _oui_db = json.load(f).get("db", {})
        except Exception:
            _oui_db = {}
    return _oui_db


def oui_refresh() -> tuple:
    """Blocking. Download the full list (first source that works) and save it.
    Returns (ok, info)."""
    global _oui_db
    errs = []
    for url in OUI_SOURCES:
        try:
            r = requests.get(url, timeout=60, headers={"User-Agent": "Mozilla/5.0 (X11; Linux x86_64)"})
            r.raise_for_status()
            db = _parse_oui_text(r.text)
            if len(db) < 10000:
                errs.append(f"{url}: мало записей ({len(db)})")
                continue
            atomic_write(OUI_DB_FILE, json.dumps({"ts": int(time.time()), "src": url, "db": db},
                                                 ensure_ascii=False, separators=(",", ":")))
            _oui_db = db
            return True, f"{len(db)} префиксов"
        except Exception as e:
            errs.append(f"{url}: {type(e).__name__}")
    return False, "; ".join(errs)


async def oui_updater(app):
    """Fetch the list soon after start if missing/old, then once a month."""
    await asyncio.sleep(90)
    while True:
        try:
            with open(OUI_DB_FILE, encoding="utf-8") as f:
                age = time.time() - json.load(f).get("ts", 0)
        except Exception:
            age = OUI_REFRESH_S
        if age >= OUI_REFRESH_S:
            ok, info = await asyncio.to_thread(oui_refresh)
            logger.info("OUI refresh: %s %s", ok, info)
            await asyncio.sleep(OUI_REFRESH_S if ok else 6 * 3600)
        else:
            await asyncio.sleep(max(3600, OUI_REFRESH_S - age))


def _mac_is_random(mac: str) -> bool:
    """Locally administered MAC (2nd hex digit 2/6/A/E): phones' private
    per-network addresses. No vendor exists for these."""
    m = (mac or "").replace(":", "").replace("-", "")
    return len(m) == 12 and m[1].upper() in "26AE"


def _oui_vendor(mac: str) -> str:
    """Lookup vendor by MAC OUI (first 3 bytes): hand table, then the IEEE list."""
    mac = (mac or "").upper().replace("-", ":")
    oui = mac[:8]
    return _OUI_VENDORS.get(oui) or _oui_load().get(oui.replace(":", ""), "")


def _mac_label(mac: str) -> str:
    """Vendor, '🎲 случайный MAC', or ''."""
    if _mac_is_random(mac):
        return "🎲 случайный MAC"
    return _oui_vendor(mac)
ISP_LIST = ["agts", "telekom"]
ISP_PPTP_FILES = {"agts": RR_PPTP_IP_FILE_AGTS, "telekom": RR_PPTP_IP_FILE_TELEKOM}
RR_EMERGENCY_OEC_FILE = "/var/www/html/router/emergency_oec.txt"
RR_EMERGENCY_FLAG_FILE = "/var/www/html/router/emergency.flag"
RR_PPTP_EMERGENCY_FILE = "/var/www/html/router/pptp_emergency.txt"
RR_ENV_FILE = "/etc/remote-refresh.env"
_OLD_BACKUP_PASSWORD = b"canonical87"  # fallback for old archives
RR_BACKUP_PASSWORD = BACKUP_PASSWORD.encode() if BACKUP_PASSWORD else _OLD_BACKUP_PASSWORD
RR_HMAC_KEY_FILE = "/var/lib/remote_refresh/hmac_key"
RR_SCRIPT_FILE = "/var/www/html/router/update_script.sh"
RR_ROUTER_ID_MAP_FILE = "/var/lib/remote_refresh/router_id_map.json"
SPEEDTEST_FILE = "/var/www/html/speedtest.bin"
SPEEDTEST_FILE_1MB = "/var/www/html/speedtest_1mb.bin"
SPEEDTEST_SIZE_MB = 5

# =====================================================================
#  ATOMIC WRITE — for every file routers download
# =====================================================================
def atomic_write(path: str, content: str, mode: int = None) -> None:
    """Write `path` so that a reader never sees a half-written file.

    Routers poll current_vpn_ip.txt, version.txt, update_script.sh and the
    rest every few minutes, all day. With a plain open("w") the file is
    truncated first and filled after, so a router landing in that gap
    downloads an empty or partial file. Here we write a temp file next to
    it and rename over the original: rename is atomic on the same
    filesystem, readers get either the old file or the new one, never a
    mix.

    mkstemp creates files as 0600, which nginx could not read, so we copy
    the old file's mode (or use 0644 for a new file) unless told otherwise.
    """
    d = os.path.dirname(path) or "."
    os.makedirs(d, exist_ok=True)
    if mode is None:
        try:
            mode = os.stat(path).st_mode & 0o777
        except OSError:
            mode = 0o644
    fd, tmp = tempfile.mkstemp(dir=d, prefix="." + os.path.basename(path) + ".")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(content)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, mode)
        os.replace(tmp, path)
    except Exception:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


# =====================================================================
#  ROUTER ID MAP — anonymous hex IDs ↔ CN names
# =====================================================================
def load_router_id_map() -> dict:
    """Returns {"cn_name": "hex_anon_id", ...}."""
    if os.path.exists(RR_ROUTER_ID_MAP_FILE):
        try:
            with open(RR_ROUTER_ID_MAP_FILE) as f:
                return json.load(f)
        except Exception:
            pass
    return {}

def save_router_id_map(m: dict):
    with open(RR_ROUTER_ID_MAP_FILE, "w") as f:
        json.dump(m, f, indent=2)

def get_anon_id(cn: str) -> str:
    """Get or create an 8-char hex anonymous ID for a router CN."""
    m = load_router_id_map()
    if cn in m:
        return m[cn]
    # Generate unique 8-char hex
    existing = set(m.values())
    while True:
        anon = os.urandom(4).hex()  # 8 hex chars
        if anon not in existing:
            break
    m[cn] = anon
    save_router_id_map(m)
    return anon

def anon_id_to_cn(anon_id: str) -> str:
    """Reverse-map anonymous ID to CN name. Returns anon_id if not found."""
    m = load_router_id_map()
    for cn, aid in m.items():
        if aid == anon_id:
            return cn
    return anon_id

# =====================================================================
#  AUTO IP — pool & monitoring
# =====================================================================
AUTO_IP_POOL_FILE = "/root/monitor_bot/ip_pool.json"
AUTO_IP_STATE_FILE = "/root/monitor_bot/auto_ip_state.json"
DEPLOY_FRONT_IP_FILE = "/root/monitor_bot/deploy_front_ip.txt"
NOTES_FILE = "/root/monitor_bot/notes.json"
CN_WATCH_FILE = "/root/monitor_bot/cn_watch.json"
AUTO_IP_TM_CHECK = "217.174.235.161"       # Turkmentelecom probe IP
AUTO_IP_NET_CONTROL = "1.1.1.1"            # neutral IP to check if front has internet
AUTO_IP_FAIL_THRESHOLD = 3                  # consecutive ping fails before switch
AUTO_IP_DOWN_THRESHOLD = 5                  # consecutive front_down before notification
AUTO_IP_CHECK_INTERVAL = 60                 # seconds between checks
auto_ip_fail_count = {"agts": 0, "telekom": 0}
auto_ip_down_count = {"agts": 0, "telekom": 0}

def _load_auto_ip_state() -> dict:
    """Returns {"ovpn": bool, "pptp": bool, "isp_mode": bool, "current_agts": str, "current_telekom": str}."""
    defaults = {"ovpn": False, "pptp": False, "isp_mode": False,
                "current_agts": "", "current_telekom": ""}
    if os.path.exists(AUTO_IP_STATE_FILE):
        try:
            with open(AUTO_IP_STATE_FILE) as f:
                d = json.load(f)
                # Migration: old format {"enabled": bool} → new
                if "enabled" in d and "ovpn" not in d:
                    d = {"ovpn": d["enabled"], "pptp": False}
                for k, v in defaults.items():
                    d.setdefault(k, v)
                return d
        except Exception:
            pass
    return dict(defaults)

def _save_auto_ip_state(state: dict):
    try:
        with open(AUTO_IP_STATE_FILE, "w") as f:
            json.dump(state, f)
    except Exception:
        pass

auto_ip_state = _load_auto_ip_state()
auto_ip_enabled = auto_ip_state["ovpn"] or auto_ip_state["pptp"]  # compat

# --- Notes ---
def load_notes() -> list:
    if os.path.exists(NOTES_FILE):
        try:
            with open(NOTES_FILE) as f:
                return json.load(f)
        except Exception:
            pass
    return []

def save_notes(notes: list):
    with open(NOTES_FILE, "w") as f:
        json.dump(notes, f, indent=2, ensure_ascii=False)

# --- CN Online Watch ---
def load_cn_watch() -> list:
    """Returns list of {"cn": str, "mode": "notify"|"deploy", "added": str}."""
    if os.path.exists(CN_WATCH_FILE):
        try:
            with open(CN_WATCH_FILE) as f:
                return json.load(f)
        except Exception:
            pass
    return []

def save_cn_watch(watch: list):
    with open(CN_WATCH_FILE, "w") as f:
        json.dump(watch, f, indent=2, ensure_ascii=False)

def load_ip_pool() -> list:
    if os.path.exists(AUTO_IP_POOL_FILE):
        try:
            with open(AUTO_IP_POOL_FILE) as f:
                return json.load(f)
        except Exception:
            pass
    return []

def save_ip_pool(pool: list) -> None:
    with open(AUTO_IP_POOL_FILE, "w") as f:
        json.dump(pool, f, indent=2, ensure_ascii=False)

def _isp_ip_file(isp: str) -> str:
    """Return the RR IP file path for a given ISP."""
    if isp == "agts":
        return RR_IP_FILE_AGTS
    elif isp == "telekom":
        return RR_IP_FILE_TELEKOM
    return RR_IP_FILE

def _get_current_isp_ip(isp: str) -> str:
    """Read current IP for an ISP from its file."""
    path = _isp_ip_file(isp)
    return rr_read_file(path, "").strip()

def _set_current_isp_ip(isp: str, ip: str):
    """Write current IP for an ISP to its file."""
    path = _isp_ip_file(isp)
    rr_write_file(path, ip + "\n")

def _pool_for_isp(pool: list, isp: str) -> list:
    """Filter pool entries available for a given ISP."""
    return [e for e in pool if e.get("isp", "all") in (isp, "all")]

def ping_via_ssh(host: str, user: str, password: str, target: str) -> bool:
    """SSH into host and ping target. Returns True if ping succeeds."""
    ok, out = ssh_exec(host, 22, user, password, f"ping -c 1 -W 3 {target}")
    print(f"[auto_ip] ping_via_ssh {host} -> {target}: ok={ok}, out={out!a}")
    if ok and ("1 received" in out or "bytes from" in out):
        return True
    return False


def check_front_status(host: str, user: str, password: str) -> tuple:
    """Check front server with dual ping: TM probe + neutral IP.
    Returns: (status, detail)
      'ok'         — TM probe reachable → IP NOT blocked
      'blocked'    — front has internet but TM probe unreachable → likely blocked
      'front_down' — SSH failed or front has no internet at all → not a block
    """
    cmd = (
        f"ping -c 5 -W 2 {AUTO_IP_TM_CHECK} >/dev/null 2>&1 && echo PROBE_OK || echo PROBE_FAIL; "
        f"ping -c 3 -W 2 {AUTO_IP_NET_CONTROL} >/dev/null 2>&1 && echo NET_OK || echo NET_FAIL"
    )
    ok, out = ssh_exec(host, 22, user, password, cmd)
    if not ok:
        return "front_down", out
    if "PROBE_OK" in out:
        return "ok", out
    if "NET_OK" not in out:
        return "front_down", out
    return "blocked", out


# =====================================================================
#  SUBNET POOL — leased /24 management
# =====================================================================
SUBNET_POOL_FILE = "/root/monitor_bot/subnet_pool.json"

def load_subnet_pool() -> dict:
    if os.path.exists(SUBNET_POOL_FILE):
        try:
            with open(SUBNET_POOL_FILE) as f:
                return json.load(f)
        except Exception:
            pass
    return {}

def save_subnet_pool(data: dict) -> None:
    with open(SUBNET_POOL_FILE, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)

def subnet_get_all_ips(subnet_str: str, skip: list) -> list:
    """Return all host IPs from a /24 subnet, skipping indices in skip list.
    Example: subnet='85.93.5.0/24', skip=[0,255] → ['85.93.5.1',...,'85.93.5.254']"""
    base = subnet_str.split('/')[0]
    parts = base.split('.')
    prefix = '.'.join(parts[:3])
    return [f"{prefix}.{i}" for i in range(256) if i not in skip]

def subnet_next_ip(pool_data: dict) -> Optional[str]:
    """Return next available IP from subnet after current IP.
    Skips blocked_ips and skip_ips. Wraps around if needed."""
    all_ips = subnet_get_all_ips(
        pool_data.get('subnet', ''),
        pool_data.get('skip_ips', [0, 255]))
    blocked = set(pool_data.get('blocked_ips', []))
    current = pool_data.get('current_ip', '')
    try:
        idx = all_ips.index(current)
        ordered = all_ips[idx + 1:] + all_ips[:idx]
    except ValueError:
        ordered = all_ips
    for ip in ordered:
        if ip not in blocked:
            return ip
    return None

def subnet_switch_ip(pool_data: dict, new_ip: str) -> Tuple[bool, str]:
    """Switch GOST to new subnet IP via SSH to VPS.
    1. ip addr add new_ip/32
    2. Rewrite gost.service
    3. daemon-reload + restart gost
    4. Verify gost is active
    Returns (success, message)."""
    vps_ip = pool_data.get('vps_ip', '')
    vps_port = pool_data.get('vps_port', 22)
    vps_user = pool_data.get('vps_user', 'root')
    vps_pass = pool_data.get('vps_pass', '')
    iface = pool_data.get('interface', 'eth0')
    backend = pool_data.get('gost_backend', '')
    proto = pool_data.get('gost_protocol', 'udp')
    # Support multiple ports (gost_ports="443,995") with fallback to old gost_port
    ports_raw = pool_data.get('gost_ports', pool_data.get('gost_port', '443'))
    if isinstance(ports_raw, int):
        gost_ports = [ports_raw]
    elif isinstance(ports_raw, str):
        gost_ports = [int(p.strip()) for p in ports_raw.split(',') if p.strip().isdigit()]
    else:
        gost_ports = [443]
    if not gost_ports:
        gost_ports = [443]

    if not all([vps_ip, vps_pass, backend]):
        return False, "Subnet Pool не настроен (нет VPS или backend)"

    # 1. Add IP to interface (ignore error if already exists)
    cmd_add = f"ip addr add {new_ip}/32 dev {iface} 2>/dev/null ; echo IPADD_DONE"
    ok, out = ssh_exec(vps_ip, vps_port, vps_user, vps_pass, cmd_add)
    if not ok:
        return False, f"SSH ошибка (ip addr add): {out}"

    # 1b. Persist new IP in /etc/rc.local so it survives VPS reboot
    add_line = f"ip addr add {new_ip}/32 dev {iface} 2>/dev/null"
    cmd_rc = (
        f'if [ ! -f /etc/rc.local ]; then '
        f'printf "#!/bin/sh\\nexit 0\\n" > /etc/rc.local && chmod +x /etc/rc.local; '
        f'fi ; '
        f'grep -qF "{add_line}" /etc/rc.local || '
        f'sed -i "\\|^exit 0|i {add_line}" /etc/rc.local ; '
        f'echo RC_DONE'
    )
    ssh_exec(vps_ip, vps_port, vps_user, vps_pass, cmd_rc)

    # 2. Rewrite gost.service + restart
    l_flags = " ".join(f"-L={proto}://{new_ip}:{p}/{backend}" for p in gost_ports)
    service_content = (
        "[Unit]\\n"
        "Description=GO Simple Tunnel\\n"
        "After=network.target\\n"
        "Wants=network.target\\n\\n"
        "[Service]\\n"
        "Type=simple\\n"
        f"ExecStart=/usr/local/bin/gost {l_flags}\\n"
        "Restart=on-failure\\n\\n"
        "[Install]\\n"
        "WantedBy=multi-user.target"
    )
    cmd_gost = (
        f'printf "{service_content}\\n" > /usr/lib/systemd/system/gost.service && '
        f'systemctl daemon-reload && systemctl restart gost && sleep 1 && '
        f'systemctl is-active gost'
    )
    ok2, out2 = ssh_exec(vps_ip, vps_port, vps_user, vps_pass, cmd_gost)
    if not ok2:
        return False, f"SSH ошибка (gost restart): {out2}"
    if 'active' not in out2.lower():
        return False, f"GOST не запустился: {out2}"

    # 3. Update pool data
    old_ip = pool_data.get('current_ip', '')
    pool_data['current_ip'] = new_ip
    if new_ip not in pool_data.get('used_ips', []):
        pool_data.setdefault('used_ips', []).append(new_ip)
    save_subnet_pool(pool_data)

    # 4. Update RR current_vpn_ip.txt (+ pptp if pptp toggle on)
    try:
        atomic_write(RR_IP_FILE, new_ip)
        if auto_ip_state.get("pptp"):
            atomic_write(RR_PPTP_IP_FILE, new_ip)
        rr_append_history(f"subnet switch: {old_ip} → {new_ip}")
    except Exception:
        pass

    return True, f"✅ GOST переключен: {old_ip} → {new_ip}"

# =====================================================================
#  OVPN EDIT — file paths
# =====================================================================
OVPN_EDIT_FILES = {
    "server_conf": "/etc/openvpn/server.conf",
    "client_template": "/etc/openvpn/client-template.txt",
}

# =====================================================================
#  SSH ROUTERS — config
# =====================================================================
ROUTERS_FILE = "/root/monitor_bot/routers.json"
PPTP_SERVER_FILE = "/root/monitor_bot/pptp_server.json"
PPTP_CLIENTS_FILE = "/root/monitor_bot/pptp_clients.json"
TM_BYPASS_FILE = "/root/monitor_bot/tm_bypass_routes.txt"
PPTP_FWD_TEMPLATES_FILE = "/root/monitor_bot/pptp_fwd_templates.json"
GOST_TEMPLATES_FILE = "/root/monitor_bot/gost_templates.json"
_GTPL_DRAFT = {}  # backup storage for manual template: {user_id: {'name':..., 'rules':[...]}}
PPTP_IP_START = 10          # 172.16.0.10
PPTP_IP_PREFIX = "172.16.0"
IPP_FILE = "/etc/openvpn/ipp.txt"
SSH_TIMEOUT = 20
SSH_CMD_TIMEOUT = 30

def load_routers() -> Dict:
    try:
        with open(ROUTERS_FILE, "r") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}

def save_routers(data: Dict):
    tmp = ROUTERS_FILE + ".tmp"
    bak = ROUTERS_FILE + ".bak"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    # verify written file is valid JSON
    with open(tmp, "r") as f:
        json.load(f)
    # backup current file
    if os.path.exists(ROUTERS_FILE):
        shutil.copy2(ROUTERS_FILE, bak)
    os.replace(tmp, ROUTERS_FILE)

def get_router_ip(cn: str) -> Optional[str]:
    """Get router VPN IP — auto-detect OpenVPN or PPTP based on vpn_type in routers.json."""
    routers = load_routers()
    r = routers.get(cn, {})
    if r.get("vpn_type") == "pptp":
        clients = load_pptp_clients()
        return clients.get(cn)
    # Default: OpenVPN — read from ipp.txt
    try:
        with open(IPP_FILE, "r") as f:
            for line in f:
                parts = line.strip().split(",")
                if len(parts) >= 2 and parts[0] == cn:
                    return parts[1]
    except FileNotFoundError:
        pass
    # Fallback: check status.log tunnel IPs (for clients not yet in ipp.txt)
    _, _, tunnel_ips = parse_openvpn_status()
    return tunnel_ips.get(cn)

def get_online_clients() -> set:
    """Get set of currently connected client CNs from status.log + PPTP routers."""
    online = set()
    try:
        with open(STATUS_LOG, "r") as f:
            in_routing = False
            for line in f:
                line = line.strip()
                if line.startswith("ROUTING TABLE"):
                    in_routing = True
                    continue
                if line.startswith("GLOBAL STATS"):
                    break
                if in_routing and "," in line and not line.startswith("Virtual"):
                    parts = line.split(",")
                    if len(parts) >= 2:
                        online.add(parts[1])
    except FileNotFoundError:
        pass
    # PPTP routers are not in OpenVPN status.log — treat them as always online
    try:
        routers = load_routers()
        for cn, r in routers.items():
            if r.get("vpn_type") == "pptp":
                online.add(cn)
    except Exception:
        pass
    return online


def get_client_front_ips() -> Dict[str, str]:
    """Parse status.log routing table → {cn: front_ip} for online OpenVPN clients."""
    result: Dict[str, str] = {}
    try:
        with open(STATUS_LOG, "r") as f:
            in_routing = False
            for line in f:
                line = line.strip()
                if line.startswith("ROUTING TABLE"):
                    in_routing = True
                    continue
                if line.startswith("GLOBAL STATS"):
                    break
                if in_routing and "," in line and not line.startswith("Virtual"):
                    parts = line.split(",")
                    if len(parts) >= 3:
                        cn = parts[1]
                        real_addr = parts[2]  # "1.2.3.4:53020"
                        front_ip = real_addr.rsplit(":", 1)[0] if ":" in real_addr else real_addr
                        result[cn] = front_ip
    except FileNotFoundError:
        pass
    return result


# -------- PPTP server & clients helpers --------

def load_pptp_server() -> Dict:
    try:
        with open(PPTP_SERVER_FILE, "r") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}

def save_pptp_server(data: Dict):
    with open(PPTP_SERVER_FILE, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)

def load_pptp_clients() -> Dict:
    try:
        with open(PPTP_CLIENTS_FILE, "r") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}

def save_pptp_clients(data: Dict):
    with open(PPTP_CLIENTS_FILE, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)

def next_pptp_ip(clients: Dict) -> Optional[str]:
    """Find next available IP in PPTP pool (172.16.0.10-254)."""
    used = set(clients.values())
    for i in range(PPTP_IP_START, 255):
        ip = f"{PPTP_IP_PREFIX}.{i}"
        if ip not in used:
            return ip
    return None

def pptp_ssh_exec(command: str) -> Tuple[bool, str]:
    """Execute SSH command on the PPTP server."""
    srv = load_pptp_server()
    if not srv.get("host"):
        return False, "PPTP сервер не настроен. Используйте ⚙️ Сервер PPTP."
    return ssh_exec(
        srv["host"], srv.get("port", 22),
        srv.get("user", "root"), srv.get("password", ""),
        command)

# -------- Emergency OEC helpers --------
def read_emergency_oec() -> str:
    try:
        with open(RR_EMERGENCY_OEC_FILE, "r") as f:
            return f.read().strip()
    except FileNotFoundError:
        return ""

def write_emergency_oec(text: str):
    atomic_write(RR_EMERGENCY_OEC_FILE, text.strip() + "\n")

def is_emergency_enabled() -> bool:
    return os.path.isfile(RR_EMERGENCY_FLAG_FILE)

def set_emergency_flag(enabled: bool):
    if enabled:
        atomic_write(RR_EMERGENCY_FLAG_FILE, "on\n")
    else:
        try:
            os.remove(RR_EMERGENCY_FLAG_FILE)
        except FileNotFoundError:
            pass

def is_pptp_emergency_enabled() -> bool:
    try:
        with open(RR_PPTP_EMERGENCY_FILE, "r") as f:
            return f.read().strip() == "openvpn"
    except FileNotFoundError:
        return False

def set_pptp_emergency(enabled: bool):
    if enabled:
        atomic_write(RR_PPTP_EMERGENCY_FILE, "openvpn\n")
    else:
        try:
            os.remove(RR_PPTP_EMERGENCY_FILE)
        except FileNotFoundError:
            pass


def ssh_exec(ip: str, port: int, user: str, password: str, command: str,
             cmd_timeout: int = None) -> Tuple[bool, str]:
    """Execute SSH command on router. Returns (success, output)."""
    _timeout = cmd_timeout or SSH_CMD_TIMEOUT
    client = paramiko.SSHClient()
    client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    try:
        client.connect(ip, port=port, username=user, password=password,
                       timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
        stdin, stdout, stderr = client.exec_command(command, timeout=_timeout)
        # Set channel read timeout so read() doesn't hang when VPN drops
        stdout.channel.settimeout(_timeout)
        try:
            out = stdout.read().decode("utf-8", errors="replace").strip()
        except socket.timeout:
            out = "(таймаут чтения — VPN рестарт)"
        try:
            err = stderr.read().decode("utf-8", errors="replace").strip()
        except socket.timeout:
            err = ""
        result = out if out else err
        return True, result if result else "(пустой вывод)"
    except paramiko.AuthenticationException:
        return False, "Ошибка авторизации (неверный логин/пароль)"
    except paramiko.SSHException as e:
        return False, f"SSH ошибка: {e}"
    except socket.timeout:
        return False, "Таймаут подключения"
    except Exception as e:
        return False, f"Ошибка: {e}"
    finally:
        client.close()


def ssh_exec_via_jump(jump_ip: str, jump_port: int, jump_user: str, jump_pass: str,
                      target_ip: str, target_port: int, target_user: str, target_pass: str,
                      command: str, cmd_timeout: int = None) -> Tuple[bool, str]:
    """SSH to target router through a jump host (e.g. PPTP server -> router on 172.16.0.x)."""
    _timeout = cmd_timeout or SSH_CMD_TIMEOUT
    jump_client = paramiko.SSHClient()
    jump_client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    try:
        jump_client.connect(jump_ip, port=jump_port, username=jump_user, password=jump_pass,
                            timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
        transport = jump_client.get_transport()
        channel = transport.open_channel("direct-tcpip", (target_ip, target_port),
                                         ("127.0.0.1", 0), timeout=SSH_TIMEOUT)
        target_client = paramiko.SSHClient()
        target_client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        try:
            target_client.connect(target_ip, port=target_port, username=target_user,
                                  password=target_pass, sock=channel,
                                  timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
            stdin, stdout, stderr = target_client.exec_command(command, timeout=_timeout)
            stdout.channel.settimeout(_timeout)
            try:
                out = stdout.read().decode("utf-8", errors="replace").strip()
            except socket.timeout:
                out = "(таймаут чтения — VPN рестарт)"
            try:
                err = stderr.read().decode("utf-8", errors="replace").strip()
            except socket.timeout:
                err = ""
            result = out if out else err
            return True, result if result else "(пустой вывод)"
        finally:
            target_client.close()
    except paramiko.AuthenticationException:
        return False, "Ошибка авторизации (jump или target)"
    except paramiko.SSHException as e:
        return False, f"SSH ошибка: {e}"
    except socket.timeout:
        return False, "Таймаут подключения"
    except Exception as e:
        return False, f"Ошибка: {e}"
    finally:
        jump_client.close()


def router_ssh_exec(cn: str, command: str, cmd_timeout: int = None) -> Tuple[bool, str]:
    """Universal SSH to router — auto-detect PPTP (jump host) vs OpenVPN (direct).

    For PPTP routers: SSH via PPTP server as jump host → 172.16.0.x
    For OpenVPN routers: direct SSH to VPN IP from status.log/ipp.txt
    """
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return False, f"Роутер {cn} не найден"
    is_pptp = r.get("vpn_type") == "pptp"
    if is_pptp:
        pptp_clients = load_pptp_clients()
        pptp_ip = pptp_clients.get(cn)
        if not pptp_ip:
            return False, "Нет PPTP IP"
        srv = load_pptp_server()
        if not srv.get("host"):
            return False, "PPTP сервер не настроен"
        return ssh_exec_via_jump(
            srv["host"], int(srv.get("port", 22)),
            srv.get("user", "root"), srv.get("password", ""),
            pptp_ip, int(r.get("port", 22)),
            r.get("user", "admin"), r.get("password", ""),
            command, cmd_timeout=cmd_timeout)
    else:
        ip = get_router_ip(cn)
        if not ip:
            return False, "Нет VPN IP"
        return ssh_exec(ip, int(r.get("port", 22)),
                        r.get("user", "admin"), r.get("password", ""),
                        command, cmd_timeout=cmd_timeout)


# ---------------------------------------------------------------------
#  SPEEDTEST v2 — stream over the SSH channel itself
# ---------------------------------------------------------------------
# Instead of downloading a fixed-size file over HTTP, push a byte stream
# into the router for a fixed amount of TIME and see how much got through.
# A fixed file is wrong at both ends of the range: on a fast link it is
# over in under a second (so you mostly measure TCP ramp-up) and on a weak
# one it never finishes inside the timeout. Fixed time always yields a
# usable sample.
#
# The router is RECEIVING here, so what we measure is its download speed —
# exactly what the customer feels — and it travels through the same VPN
# tunnel we care about.
#
# We never wait for `cat` to exit: by the time the clock stops we already
# know everything, and waiting on a slow box is what caused false timeouts.
SPEED2_SECONDS = 8        # measured window
SPEED2_WARMUP_S = 2       # discarded: TCP slow-start + SSH window fill
SPEED2_MAX_MB = 14        # ceiling so a fast link doesn't push pointlessly
SPEED2_TIMEOUT = 40       # per-router fuse
# Random, not zeros: if SSH compression ever gets turned on, a stream of
# zeros would compress ~1000:1 and the number would be fiction.
_SPEED2_CHUNK = os.urandom(32768)


def _speed2_pump(chan, seconds: int, max_mb: int, warmup_s: int) -> Tuple[int, float]:
    """Push bytes into `chan` and return (bytes_measured, seconds_spent).

    Phase 1 (warm-up) is thrown away. It absorbs TCP slow-start and fills
    the SSH flow-control window; without it we would count bytes that are
    still sitting in buffers as if they had already arrived.

    Phase 2 is the real measurement. By now every sendall() that returns
    means the far side actually drained roughly that much, because the
    window is full and only refills as the router consumes.
    """
    limit = max_mb * 1024 * 1024
    warm_end = time.monotonic() + warmup_s
    while time.monotonic() < warm_end:
        chan.sendall(_SPEED2_CHUNK)
    counted = 0
    started = time.monotonic()
    deadline = started + seconds
    while counted < limit and time.monotonic() < deadline:
        chan.sendall(_SPEED2_CHUNK)
        counted += len(_SPEED2_CHUNK)
    return counted, time.monotonic() - started


def _speed2_connect(cn: str):
    """Open a paramiko session to the router — direct or via PPTP jump host.

    Mirrors router_ssh_exec()'s dispatch. Returns (client, jump_client, err);
    jump_client is None for OpenVPN routers and must be closed by the caller
    when it isn't.
    """
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return None, None, f"Роутер {cn} не найден"
    port = int(r.get("port", 22))
    user = r.get("user", "admin")
    password = r.get("password", "")
    if r.get("vpn_type") == "pptp":
        pptp_ip = load_pptp_clients().get(cn)
        if not pptp_ip:
            return None, None, "Нет PPTP IP"
        srv = load_pptp_server()
        if not srv.get("host"):
            return None, None, "PPTP сервер не настроен"
        jump = paramiko.SSHClient()
        jump.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        jump.connect(srv["host"], port=int(srv.get("port", 22)),
                     username=srv.get("user", "root"), password=srv.get("password", ""),
                     timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
        sock = jump.get_transport().open_channel(
            "direct-tcpip", (pptp_ip, port), ("127.0.0.1", 0), timeout=SSH_TIMEOUT)
        cli = paramiko.SSHClient()
        cli.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        cli.connect(pptp_ip, port=port, username=user, password=password,
                    sock=sock, timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
        return cli, jump, ""
    ip = get_router_ip(cn)
    if not ip:
        return None, None, "Нет VPN IP"
    cli = paramiko.SSHClient()
    cli.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    cli.connect(ip, port=port, username=user, password=password,
                timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
    return cli, None, ""


def router_speedtest_stream(cn: str, seconds: int = SPEED2_SECONDS,
                            max_mb: int = SPEED2_MAX_MB,
                            warmup_s: int = SPEED2_WARMUP_S) -> Tuple[str, float, str]:
    """Measure a router's download speed by streaming into it over SSH.

    Returns (status, mbps, detail) where status is
    ok / auth / host / timeout / err.
    """
    cli = jump = None
    try:
        cli, jump, err = _speed2_connect(cn)
        if err:
            return "err", 0.0, err
    except paramiko.AuthenticationException:
        return "auth", 0.0, ""
    except (socket.timeout, paramiko.SSHException) as e:
        return "host", 0.0, str(e)[:80]
    except Exception as e:
        return "err", 0.0, str(e)[:80]
    try:
        chan = cli.get_transport().open_session(timeout=SSH_TIMEOUT)
        chan.settimeout(SPEED2_TIMEOUT)
        # cat is the cheapest thing that will swallow a stream: we want to
        # measure the link, not the router's CPU.
        chan.exec_command("cat > /dev/null")
        counted, spent = _speed2_pump(chan, seconds, max_mb, warmup_s)
        # Close without waiting for exit status — see note above.
        try:
            chan.close()
        except Exception:
            pass
        if counted <= 0 or spent <= 0:
            return "err", 0.0, "не ушло ни байта"
        return "ok", counted * 8 / spent / 1_000_000, ""
    except socket.timeout:
        return "timeout", 0.0, ""
    except Exception as e:
        return "err", 0.0, str(e)[:80]
    finally:
        for c in (cli, jump):
            try:
                if c:
                    c.close()
            except Exception:
                pass


def ssh_exec_key(ip: str, port: int, user: str, key_path: str, command: str,
                 sudo_pass: str = None) -> Tuple[bool, str]:
    """Execute SSH command using PEM key file. Optionally wrap in sudo."""
    client = paramiko.SSHClient()
    client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    try:
        pkey = paramiko.RSAKey.from_private_key_file(key_path)
    except Exception:
        try:
            pkey = paramiko.Ed25519Key.from_private_key_file(key_path)
        except Exception:
            try:
                pkey = paramiko.ECDSAKey.from_private_key_file(key_path)
            except Exception as e:
                return False, f"Ошибка чтения ключа: {e}"
    try:
        client.connect(ip, port=port, username=user, pkey=pkey,
                       timeout=SSH_TIMEOUT, look_for_keys=False, allow_agent=False)
        if sudo_pass:
            # Use sudo with password via stdin
            cmd = f"echo {shlex.quote(sudo_pass)} | sudo -S bash -c {shlex.quote(command)}"
        else:
            cmd = f"sudo bash -c {shlex.quote(command)}" if user != "root" else command
        stdin, stdout, stderr = client.exec_command(cmd, timeout=30)
        out = stdout.read().decode("utf-8", errors="replace").strip()
        err = stderr.read().decode("utf-8", errors="replace").strip()
        # Filter out sudo password prompt noise
        if err:
            err = "\n".join(l for l in err.split("\n") if "[sudo]" not in l and "password" not in l.lower())
        result = out if out else err
        return True, result if result else "(пустой вывод)"
    except paramiko.AuthenticationException:
        return False, "Ошибка авторизации (неверный ключ или пользователь)"
    except paramiko.SSHException as e:
        return False, f"SSH ошибка: {e}"
    except socket.timeout:
        return False, "Таймаут подключения"
    except Exception as e:
        return False, f"Ошибка: {e}"
    finally:
        client.close()

GOST_KEYS_DIR = "/root/monitor_bot/gost_keys"

# =====================================================================
#  SSH REVERSE TUNNEL — Constants / Storage
# =====================================================================
TUNNEL_SERVER_FILE = "/root/monitor_bot/tunnel_server.json"
TUNNEL_KEY_FILE = "/root/monitor_bot/tunnel_key"
TUNNEL_KEY_PUB_FILE = "/root/monitor_bot/tunnel_key.pub"
TUNNEL_IP_FILE = "/root/monitor_bot/www/router/tunnel_ip.txt"
TUNNEL_PORT_START = 9001
TUNNEL_PORT_END = 9060

# TM service bypass routes — defaults if tm_bypass_routes.txt doesn't exist yet
_TM_BYPASS_DEFAULTS = [
    "77.83.59.0/24", "95.85.96.0/19", "103.220.0.0/22",
    "119.235.112.0/20", "177.93.143.0/24", "185.69.184.0/22",
    "185.246.72.0/22", "216.250.8.0/21", "217.174.224.0/20",
]

def load_tm_bypass_routes() -> List[str]:
    """Load TM bypass routes from file, fall back to defaults."""
    try:
        with open(TM_BYPASS_FILE, "r") as f:
            routes = [l.strip() for l in f if l.strip() and not l.startswith("#")]
            return routes if routes else list(_TM_BYPASS_DEFAULTS)
    except FileNotFoundError:
        return list(_TM_BYPASS_DEFAULTS)

def save_tm_bypass_routes(routes: List[str]):
    with open(TM_BYPASS_FILE, "w") as f:
        f.write("# TM bypass routes — one CIDR per line\n")
        for r in routes:
            f.write(r + "\n")

def _build_vpnc_script() -> str:
    """Build vpnc_script.sh that adds TM bypass routes after PPTP connects."""
    routes = load_tm_bypass_routes()
    routes_cmds = "\n".join(f'  ip route add {r} via $GW 2>/dev/null' for r in routes)
    return (
        '#!/bin/sh\n'
        '# TM service bypass routes for PPTP\n'
        'GW=$(nvram get wan0_gateway 2>/dev/null | tr -d "\\r")\n'
        '[ -z "$GW" ] || [ "$GW" = "0.0.0.0" ] && exit 0\n'
        f'{routes_cmds}\n'
    )

def _vpnc_cron_cmd() -> str:
    """Command to install cron watchdog that restores TM bypass routes if missing."""
    return (
        "crontab -l 2>/dev/null | grep -v vpnc_script | "
        "{ cat; echo '*/5 * * * * ip route | grep -q 95.85.96.0 || "
        "sh /etc/storage/vpnc_script.sh'; } | crontab -"
    )

def load_tunnel_server() -> Dict:
    try:
        with open(TUNNEL_SERVER_FILE, "r") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}

def save_tunnel_server(data: Dict):
    tmp = TUNNEL_SERVER_FILE + ".tmp"
    bak = TUNNEL_SERVER_FILE + ".bak"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    with open(tmp, "r") as f:
        json.load(f)
    if os.path.exists(TUNNEL_SERVER_FILE):
        shutil.copy2(TUNNEL_SERVER_FILE, bak)
    os.replace(tmp, TUNNEL_SERVER_FILE)
    # Also write tunnel_ip.txt for cron fetching by routers
    _write_tunnel_ip_file(data.get("ip", ""))

def _write_tunnel_ip_file(ip: str):
    """Write tunnel_ip.txt so routers can fetch it via HTTP."""
    atomic_write(TUNNEL_IP_FILE, ip + "\n" if ip else "")

def tunnel_generate_key() -> str:
    """Generate RSA key pair for router SSH tunnel. Returns public key string."""
    key = paramiko.RSAKey.generate(2048)
    key.write_private_key_file(TUNNEL_KEY_FILE)
    os.chmod(TUNNEL_KEY_FILE, 0o600)
    pub = f"ssh-rsa {key.get_base64()} tunnel@routers"
    with open(TUNNEL_KEY_PUB_FILE, "w") as f:
        f.write(pub + "\n")
    return pub

def tunnel_get_pubkey() -> Optional[str]:
    """Read public key if it exists."""
    try:
        with open(TUNNEL_KEY_PUB_FILE, "r") as f:
            return f.read().strip()
    except FileNotFoundError:
        return None

def tunnel_get_privkey() -> Optional[str]:
    """Read private key content for deploying to routers."""
    try:
        with open(TUNNEL_KEY_FILE, "r") as f:
            return f.read()
    except FileNotFoundError:
        return None

def tunnel_assign_port(cn: str) -> int:
    """Assign a tunnel port to a router if not already assigned. Returns the port."""
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return 0
    if r.get("tunnel_port"):
        return r["tunnel_port"]
    # Collect used ports
    used = {v.get("tunnel_port") for v in routers.values() if v.get("tunnel_port")}
    for p in range(TUNNEL_PORT_START, TUNNEL_PORT_END + 1):
        if p not in used:
            r["tunnel_port"] = p
            save_routers(routers)
            return p
    return 0


# =====================================================================
#  SSH REVERSE TUNNEL — Bot handlers
# =====================================================================
async def rtunnel_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show reverse tunnel configuration menu."""
    q = update.callback_query
    await q.answer()
    ts = load_tunnel_server()
    ip = ts.get("ip", "")
    ssh_port = ts.get("ssh_port", 22)
    ssh_user = ts.get("ssh_user", "root")
    pubkey = tunnel_get_pubkey()
    routers = load_routers()
    assigned = sum(1 for v in routers.values() if v.get("tunnel_port"))
    deployed = sum(1 for v in routers.values() if v.get("tunnel_deployed"))

    lines = [
        "🔗 <b>Обратный SSH-туннель</b>\n",
        f"Сервер: <b>{ip or 'не задан'}</b>",
        f"SSH порт: <b>{ssh_port}</b>, юзер: <b>{ssh_user}</b>",
        f"Ключ: <b>{'✅ есть' if pubkey else '❌ нет'}</b>",
        f"Порты назначены: <b>{assigned}</b> из {len(routers)}",
        f"Залито на роутеры: <b>{deployed}</b>",
    ]
    kb = [
        [InlineKeyboardButton("📡 IP сервера", callback_data='rt_set_ip')],
        [InlineKeyboardButton("🔑 SSH-ключ", callback_data='rt_key_menu')],
        [InlineKeyboardButton("🔧 Настроить сервер", callback_data='rt_setup')],
        [InlineKeyboardButton("📋 Порты роутеров", callback_data='rt_ports')],
        [InlineKeyboardButton("📤 Залить на роутер", callback_data='rt_deploy_select')],
        [InlineKeyboardButton("🔍 Проверить автозапуск", callback_data='rt_check_autostart')],
        [InlineKeyboardButton(
            "🛡 Сторож туннелей: вкл (выключить)" if tunnel_watch_enabled()
            else "🛡 Сторож туннелей: выкл (включить)",
            callback_data='rt_watch_toggle')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(kb))


async def rtunnel_set_ip_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask for tunnel server IP."""
    q = update.callback_query
    await q.answer()
    _clear_awaits(context, keep=None)
    context.user_data['await_rt_ip'] = True
    ts = load_tunnel_server()
    cur = ts.get("ip", "нет")
    await safe_edit_text(q, context,
        f"📡 <b>IP туннельного сервера</b>\n\nТекущий: <code>{cur}</code>\n\n"
        "Введите новый IP (или IP:порт:юзер для полной настройки):\n"
        "Пример: <code>1.2.3.4</code> или <code>1.2.3.4:22:root</code>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))


async def rtunnel_set_ip_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Process tunnel server IP input."""
    text = update.message.text.strip()
    context.user_data.pop('await_rt_ip', None)

    # Parse: IP or IP:PORT:USER
    parts = text.split(":")
    ip = parts[0].strip()
    ssh_port = 22
    ssh_user = "root"
    if len(parts) >= 2 and parts[1].strip().isdigit():
        ssh_port = int(parts[1].strip())
    if len(parts) >= 3 and parts[2].strip():
        ssh_user = parts[2].strip()

    # Validate IP
    try:
        socket.inet_aton(ip)
    except (socket.error, OSError):
        await update.message.reply_text(
            f"❌ Неверный IP: {ip}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return

    ts = load_tunnel_server()
    old_ip = ts.get("ip", "")
    ts["ip"] = ip
    ts["ssh_port"] = ssh_port
    ts["ssh_user"] = ssh_user
    save_tunnel_server(ts)

    await update.message.reply_text(
        f"✅ Туннельный сервер: <code>{ip}:{ssh_port}</code> ({ssh_user})\n"
        + (f"(было: {old_ip})" if old_ip and old_ip != ip else ""),
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))


async def rtunnel_key_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show SSH key management."""
    q = update.callback_query
    await q.answer()
    pubkey = tunnel_get_pubkey()
    if pubkey:
        text = (
            "🔑 <b>SSH-ключ (публичный)</b>\n\n"
            f"<code>{pubkey}</code>\n\n"
            "<i>Добавьте этот ключ в authorized_keys на туннельном сервере.</i>"
        )
        kb = [
            [InlineKeyboardButton("📤 Залить на сервер", callback_data='rt_deploy_key')],
            [InlineKeyboardButton("🔄 Перегенерировать", callback_data='rt_key_regen')],
            [InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')],
        ]
    else:
        text = "🔑 <b>SSH-ключ</b>\n\nКлюч ещё не создан."
        kb = [
            [InlineKeyboardButton("🔑 Сгенерировать", callback_data='rt_key_gen')],
            [InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')],
        ]
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(kb))


async def rtunnel_key_generate(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Generate a new SSH key pair."""
    q = update.callback_query
    await q.answer()
    pubkey = tunnel_generate_key()
    await safe_edit_text(q, context,
        f"✅ <b>Ключ создан!</b>\n\n"
        f"<code>{pubkey}</code>\n\n"
        "<i>Скопируйте и добавьте в <code>~/.ssh/authorized_keys</code> на туннельном сервере.</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))


async def rtunnel_deploy_key_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask for tunnel server password to deploy SSH key."""
    q = update.callback_query
    await q.answer()
    ts = load_tunnel_server()
    pubkey = tunnel_get_pubkey()
    if not ts.get("ip"):
        await safe_edit_text(q, context, "❌ Сначала задайте IP сервера.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))
        return
    if not pubkey:
        await safe_edit_text(q, context, "❌ Сначала сгенерируйте SSH-ключ.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))
        return
    _clear_awaits(context)
    context.user_data['await_rt_deploy_key_pass'] = True
    ip = ts["ip"]
    ssh_port = ts.get("ssh_port", 22)
    await safe_edit_text(q, context,
        f"📤 <b>Залить ключ на сервер</b>\n\n"
        f"Сервер: <code>{ip}:{ssh_port}</code>\n\n"
        "Бот подключится и добавит SSH-ключ в\n"
        "<code>~/.ssh/authorized_keys</code>\n"
        "(если уже есть — не дублирует)\n\n"
        "Введите пароль root от сервера:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='rt_key_menu')]]))


async def rtunnel_deploy_key_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Process password and deploy SSH key to tunnel server."""
    password = update.message.text.strip()
    context.user_data.pop('await_rt_deploy_key_pass', None)

    ts = load_tunnel_server()
    pubkey = tunnel_get_pubkey()
    if not ts.get("ip") or not pubkey:
        await update.message.reply_text("❌ Сервер или ключ не настроены.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))
        return

    ip = ts["ip"]
    ssh_port = int(ts.get("ssh_port", 22))
    ssh_user = ts.get("ssh_user", "root")

    await update.message.reply_text(f"⏳ Подключаюсь к {ip}:{ssh_port}...")

    key_fragment = pubkey.split()[1][:50]
    deploy_cmd = (
        "mkdir -p /root/.ssh && chmod 700 /root/.ssh ; "
        f"grep -qF '{key_fragment}' /root/.ssh/authorized_keys 2>/dev/null || "
        f"echo '{pubkey}' >> /root/.ssh/authorized_keys ; "
        "chmod 600 /root/.ssh/authorized_keys ; "
        "echo DEPLOY_KEY_OK"
    )

    ok, out = ssh_exec(ip, ssh_port, ssh_user, password, deploy_cmd, cmd_timeout=15)
    if not ok:
        # Try port 22 if different
        if ssh_port != 22:
            ok, out = ssh_exec(ip, 22, ssh_user, password, deploy_cmd, cmd_timeout=15)

    if ok and "DEPLOY_KEY_OK" in out:
        await update.message.reply_text(
            f"✅ Ключ добавлен на <code>{ip}:{ssh_port}</code>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))
    else:
        short = out.strip()[:200] if out else "—"
        await update.message.reply_text(
            f"❌ Ошибка:\n<code>{escape(short)}</code>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔄 Повторить", callback_data='rt_deploy_key')],
                [InlineKeyboardButton("◀️ Назад", callback_data='rt_key_menu')]]))


async def rtunnel_setup_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask for tunnel server root password to auto-setup."""
    q = update.callback_query
    await q.answer()
    ts = load_tunnel_server()
    pubkey = tunnel_get_pubkey()
    if not ts.get("ip"):
        await safe_edit_text(q, context, "❌ Сначала задайте IP сервера.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    if not pubkey:
        await safe_edit_text(q, context, "❌ Сначала сгенерируйте SSH-ключ.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    _clear_awaits(context)
    context.user_data['await_rt_setup_pass'] = True
    ip = ts["ip"]
    ssh_port = ts.get("ssh_port", 22)
    await safe_edit_text(q, context,
        f"🔧 <b>Автонастройка туннельного сервера</b>\n\n"
        f"Сервер: <code>{ip}:{ssh_port}</code>\n\n"
        "Бот подключится и автоматически:\n"
        "• Добавит SSH-ключ в authorized_keys\n"
        "• Включит GatewayPorts\n"
        f"• Откроет порт {ssh_port} в sshd\n"
        "• Настроит автоочистку зависших сессий\n"
        "• Перезапустит sshd\n\n"
        "Введите пароль root от сервера:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='rt_menu')]]))


async def rtunnel_setup_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Process tunnel server password and run auto-setup."""
    password = update.message.text.strip()
    context.user_data.pop('await_rt_setup_pass', None)

    ts = load_tunnel_server()
    pubkey = tunnel_get_pubkey()
    if not ts.get("ip") or not pubkey:
        await update.message.reply_text("❌ Сервер или ключ не настроены.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return

    ip = ts["ip"]
    ssh_port = int(ts.get("ssh_port", 22))
    ssh_user = ts.get("ssh_user", "root")

    await update.message.reply_text(f"⏳ Настраиваю {ip}...")

    # Build setup command
    # Use partial key match to avoid adding duplicate keys
    key_fragment = pubkey.split()[1][:50]
    setup_cmd = (
        "mkdir -p /root/.ssh && chmod 700 /root/.ssh ; "
        f"grep -qF '{key_fragment}' /root/.ssh/authorized_keys 2>/dev/null || "
        f"echo '{pubkey}' >> /root/.ssh/authorized_keys ; "
        "chmod 600 /root/.ssh/authorized_keys ; "
        # Remove old directives, add fresh ones
        "sed -i '/^GatewayPorts/d; /^ClientAliveInterval/d; /^ClientAliveCountMax/d' /etc/ssh/sshd_config ; "
        "echo 'GatewayPorts yes' >> /etc/ssh/sshd_config ; "
        "echo 'ClientAliveInterval 30' >> /etc/ssh/sshd_config ; "
        "echo 'ClientAliveCountMax 3' >> /etc/ssh/sshd_config ; "
    )
    # Add tunnel port (preserve port 22 if adding a new one)
    if ssh_port != 22:
        setup_cmd += (
            f"grep -q '^Port {ssh_port}$' /etc/ssh/sshd_config || {{ "
            f"grep -q '^Port ' /etc/ssh/sshd_config || echo 'Port 22' >> /etc/ssh/sshd_config ; "
            f"echo 'Port {ssh_port}' >> /etc/ssh/sshd_config ; }} ; "
        )
    # Restart sshd
    setup_cmd += (
        "systemctl restart sshd 2>/dev/null || service ssh restart 2>/dev/null || "
        "/etc/init.d/ssh restart 2>/dev/null ; echo TUNNEL_SERVER_SETUP_OK"
    )

    # Connect on port 22 for initial setup (sshd may not yet have tunnel port)
    ok, out = ssh_exec(ip, 22, ssh_user, password, setup_cmd, cmd_timeout=30)
    # If port 22 fails and tunnel port differs, try tunnel port
    if not ok and ssh_port != 22:
        ok, out = ssh_exec(ip, ssh_port, ssh_user, password, setup_cmd, cmd_timeout=30)

    if ok and "TUNNEL_SERVER_SETUP_OK" in out:
        await update.message.reply_text(
            f"✅ <b>Сервер {ip} настроен!</b>\n\n"
            "• authorized_keys ✓\n"
            "• GatewayPorts yes ✓\n"
            f"• Port {ssh_port} ✓\n"
            "• ClientAliveInterval 30 ✓\n"
            "• sshd перезапущен ✓\n\n"
            "<i>Зависшие сессии теперь автоочищаются через 90 сек.</i>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
    else:
        await update.message.reply_text(
            f"❌ <b>Ошибка настройки</b>\n\n<code>{out[:500]}</code>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))


def _tunnel_cleanup_port(port: int) -> Tuple[bool, str]:
    """Kill stale SSH session holding a tunnel port on the tunnel server.
    Uses tunnel key for auth (server must be set up first)."""
    ts = load_tunnel_server()
    if not ts.get("ip") or not os.path.exists(TUNNEL_KEY_FILE):
        return False, "Сервер или ключ не настроены"
    cmd = f"fuser -k {port}/tcp 2>/dev/null ; echo CLEANUP_OK"
    return ssh_exec_key(
        ts["ip"], int(ts.get("ssh_port", 22)),
        ts.get("ssh_user", "root"), TUNNEL_KEY_FILE, cmd
    )


# ---------------------------------------------------------------------
#  Tunnel watchdog — bring dead tunnels back without anyone noticing first
# ---------------------------------------------------------------------
# A router can come back online (internet paid again, ISP outage over)
# with tunnel.sh no longer running. Autostart only fires on boot, so the
# tunnel stays down until someone tries to open the web panel. Here: one
# SSH call to the tunnel server lists the ports that are listening; any
# online router with a deployed tunnel whose port is missing gets its
# tunnel started over SSH.
TUNNEL_WATCH_EVERY_S = 30 * 60
TUNNEL_WATCH_FILE = "/root/monitor_bot/tunnel_watch.json"
TUNNEL_WATCH_REPORT_GAP_S = 24 * 3600   # same router's SSH failure: once a day max


def tunnel_watch_enabled() -> bool:
    try:
        with open(TUNNEL_WATCH_FILE, encoding="utf-8") as f:
            return bool(json.load(f).get("enabled", True))
    except Exception:
        return True


def tunnel_watch_set(enabled: bool):
    atomic_write(TUNNEL_WATCH_FILE, json.dumps({"enabled": enabled}))


def _ssh_with_retry(cn: str, cmd: str, timeout: int = 25):
    """router_ssh_exec with one retry after 20 s. Some districts have flaky
    links: a single failed SSH attempt says little about the router."""
    ok, out = router_ssh_exec(cn, cmd, timeout)
    if ok:
        return ok, out
    time.sleep(20)
    return router_ssh_exec(cn, cmd, timeout)

_TUNNEL_START_CMD = (
    "grep -q 'tunnel.sh' /etc/storage/started_script.sh 2>/dev/null || "
    "{ echo 'sh /etc/storage/tunnel.sh &' >> /etc/storage/started_script.sh; "
    "mtd_storage.sh save >/dev/null 2>&1; echo AUTOSTART_FIXED; }; "
    "if ps | grep -q '[t]unnel.sh'; then echo RUNNING; "
    "else rm -f /tmp/tunnel.pid; sh /etc/storage/tunnel.sh </dev/null >/dev/null 2>&1 & echo STARTED; fi"
)


def _tunnel_listening_ports():
    """Ports currently listening on the tunnel server, or None on failure."""
    ts = load_tunnel_server()
    if not ts.get("ip") or not os.path.exists(TUNNEL_KEY_FILE):
        return None
    ok, out = ssh_exec_key(ts["ip"], int(ts.get("ssh_port", 22)),
                           ts.get("ssh_user", "root"), TUNNEL_KEY_FILE,
                           "ss -ltn 2>/dev/null || netstat -ltn 2>/dev/null")
    if not ok:
        return None
    ports = set()
    for m in re.finditer(r"[:\]](\d{2,5})\s", out):
        ports.add(int(m.group(1)))
    return ports


async def tunnel_watchdog(app):
    """Every 30 min: restart tunnels of online routers whose port is not up."""
    await asyncio.sleep(300)
    fail_count = {}    # cn -> passes in a row the router didn't answer SSH
    fail_reported_at = {}  # cn -> when we last told the admin about it
    stuck_count = {}   # cn -> passes in a row: tunnel.sh running, port still down
    reported_stuck = set()
    while True:
        if not tunnel_watch_enabled():
            await asyncio.sleep(60)
            continue
        try:
            routers = load_routers()
            online = get_online_clients() | {cn for cn, v in routers.items()
                                             if v.get("vpn_type") == "pptp"}
            want = {cn: int(v["tunnel_port"]) for cn, v in routers.items()
                    if v.get("tunnel_deployed") and v.get("tunnel_port") and cn in online}
            listening = await asyncio.to_thread(_tunnel_listening_ports) if want else None
            if listening is not None:
                missing = [cn for cn, port in want.items() if port not in listening]
                started, autostart_fixed, failed = [], [], []
                for cn in sorted(missing, key=_natural_key):
                    try:
                        ok, out = await asyncio.to_thread(_ssh_with_retry, cn, _TUNNEL_START_CMD, 25)
                    except Exception as e:
                        ok, out = False, str(e)
                    if ok and "AUTOSTART_FIXED" in out:
                        autostart_fixed.append(cn)
                    if ok and "STARTED" in out:
                        started.append(cn)
                    elif ok and "RUNNING" in out:
                        # Running but no port: may just be between retries
                        # (30 s). Two passes in a row means it really can't
                        # connect — wrong key, port taken, server refusing.
                        stuck_count[cn] = stuck_count.get(cn, 0) + 1
                    else:
                        failed.append(cn)
                stuck_count = {cn: n for cn, n in stuck_count.items() if cn in missing}
                stuck = [cn for cn, n in stuck_count.items() if n >= 2]
                new_stuck = [cn for cn in stuck if cn not in reported_stuck]
                reported_stuck = set(stuck)
                # SSH failures: a flaky link drops a pass now and then. Report
                # only after two passes in a row, and the same router at most
                # once a day — the count resets as soon as it answers again.
                fail_count = {cn: fail_count.get(cn, 0) + 1 for cn in failed}
                now_s = time.time()
                new_fail = [cn for cn, n in fail_count.items()
                            if n >= 2 and now_s - fail_reported_at.get(cn, 0) > TUNNEL_WATCH_REPORT_GAP_S]
                for cn in new_fail:
                    fail_reported_at[cn] = now_s
                if started or new_fail or new_stuck:
                    lines = ["🔗 <b>Сторож туннелей</b>"]
                    if started:
                        lines.append(f"▶️ Туннель был не запущен, поднял: "
                                     f"{', '.join(escape(c) for c in started)}")
                    if autostart_fixed:
                        lines.append(f"🔧 Заодно прописал автозапуск: "
                                     f"{', '.join(escape(c) for c in autostart_fixed)}")
                    if new_fail:
                        lines.append(f"📶 Не отвечает по SSH уже ~час (туннель не поднят): "
                                     f"{', '.join(escape(c) for c in new_fail)}")
                    if new_stuck:
                        lines.append(f"⚠️ Туннель запущен, но не подключается уже час: "
                                     f"{', '.join(escape(c) for c in new_stuck)} — "
                                     f"проверь ключ на туннельном сервере или «Залить на роутер»")
                    await app.bot.send_message(ADMIN_ID, "\n".join(lines), parse_mode="HTML")
        except Exception as e:
            logger.warning("tunnel_watchdog: %s", e)
        await asyncio.sleep(TUNNEL_WATCH_EVERY_S)


async def rtunnel_ports(update: Update, context: ContextTypes.DEFAULT_TYPE, show_filter: str = "all"):
    """Show tunnel port assignments for all routers."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Нет роутеров.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return

    deployed_list = [cn for cn, v in routers.items() if v.get("tunnel_deployed")]
    not_deployed = [cn for cn, v in routers.items() if v.get("tunnel_port") and not v.get("tunnel_deployed")]
    unassigned = [cn for cn, v in routers.items() if not v.get("tunnel_port")]
    total = len(routers)

    if show_filter == "not_deployed":
        title = "❌ <b>Не залитые роутеры</b>"
        show_routers = not_deployed + unassigned
    else:
        title = "📋 <b>Порты туннелей</b>"
        show_routers = sorted(routers.keys(), key=_natural_key)

    ts = load_tunnel_server()
    tunnel_ip = ts.get("ip", "")
    lines = [f"{title}\n✅ Залито: {len(deployed_list)} | ❌ Не залито: {len(not_deployed)} | ⚪ Без порта: {len(unassigned)}\n"]
    for cn in sorted(show_routers, key=_natural_key):
        r = routers[cn]
        port = r.get("tunnel_port", 0)
        deployed = "✅" if r.get("tunnel_deployed") else "❌"
        if port and tunnel_ip:
            lines.append(f'  {cn}: <a href="http://{tunnel_ip}:{port}">{port}</a> {deployed}')
        elif port:
            lines.append(f"  {cn}: порт <b>{port}</b> {deployed}")
        else:
            lines.append(f"  {cn}: <i>не назначен</i>")
    lines.append("")

    kb = []
    if show_filter == "all" and (not_deployed or unassigned):
        kb.append([InlineKeyboardButton(f"❌ Не залитые ({len(not_deployed) + len(unassigned)})", callback_data='rt_ports_notdeployed')])
    if show_filter == "not_deployed":
        kb.append([InlineKeyboardButton("📋 Все роутеры", callback_data='rt_ports')])
    if unassigned:
        kb.append([InlineKeyboardButton(f"⚡ Назначить всем ({len(unassigned)})", callback_data='rt_assign_all')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')])
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=InlineKeyboardMarkup(kb))


async def rtunnel_assign_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Assign tunnel ports to all routers that don't have one."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    used = {v.get("tunnel_port") for v in routers.values() if v.get("tunnel_port")}
    assigned = 0
    port_iter = iter(range(TUNNEL_PORT_START, TUNNEL_PORT_END + 1))
    for cn in sorted(routers.keys(), key=_natural_key):
        if routers[cn].get("tunnel_port"):
            continue
        for p in port_iter:
            if p not in used:
                routers[cn]["tunnel_port"] = p
                used.add(p)
                assigned += 1
                break
    if assigned:
        save_routers(routers)
    await safe_edit_text(q, context,
        f"✅ Назначено портов: {assigned}",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_ports')]]))


async def rtunnel_deploy_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router list for tunnel deployment."""
    q = update.callback_query
    await q.answer()
    ts = load_tunnel_server()
    if not ts.get("ip"):
        await safe_edit_text(q, context, "❌ Сначала задайте IP туннельного сервера.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    if not tunnel_get_privkey():
        await safe_edit_text(q, context, "❌ Сначала сгенерируйте SSH-ключ.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        r = routers[cn]
        deployed = "✅" if r.get("tunnel_deployed") else ""
        if cn in online:
            kb.append([InlineKeyboardButton(f"🟢 {cn} {deployed}", callback_data=f'rt_deploy:{cn}')])
        else:
            kb.append([InlineKeyboardButton(f"🔴 {cn} (оффлайн)", callback_data='rt_deploy_select')])
    kb.append([InlineKeyboardButton("⚡ Все онлайн", callback_data='rt_deploy_all')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')])
    await safe_edit_text(q, context,
        "📤 <b>Залить туннель</b>\n\nВыберите роутер:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


def _rtunnel_deploy_exec(cn: str):
    """Core of «обратный туннель → залить на роутер» without UI.
    Returns (ok, detail). detail is a short status on success, else the error."""
    ts = load_tunnel_server()
    privkey = tunnel_get_privkey()
    if not ts.get("ip") or not privkey:
        return False, "Сервер или ключ обратного туннеля не настроены"
    port = tunnel_assign_port(cn)
    if not port:
        return False, f"Нет свободных портов для {cn}"
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return False, f"Роутер {cn} не найден"
    _tunnel_cleanup_port(port)
    tunnel_ip = ts["ip"]
    ssh_port = ts.get("ssh_port", 22)
    ssh_user = ts.get("ssh_user", "root")

    # Build tunnel.sh script.
    # The PID-file check looks at /proc/PID/cmdline, not just "is PID alive":
    # after a long uptime the old number can belong to an unrelated process,
    # and tunnel.sh would then exit silently forever (seen on merjen-10).
    tunnel_sh = (
        '#!/bin/sh\n'
        'PIDFILE="/tmp/tunnel.pid"\n'
        'if [ -f "$PIDFILE" ]; then\n'
        '  OLDPID=$(cat "$PIDFILE" 2>/dev/null)\n'
        '  if [ -n "$OLDPID" ] && grep -q tunnel.sh /proc/$OLDPID/cmdline 2>/dev/null; then\n'
        '    exit 0\n'
        '  fi\n'
        'fi\n'
        'echo $$ > "$PIDFILE"\n'
        'KEY="/etc/storage/tunnel_key"\n'
        'CFG="/etc/storage/tunnel_cfg"\n'
        '[ ! -f "$CFG" ] || [ ! -f "$KEY" ] && { rm -f "$PIDFILE"; exit 0; }\n'
        '. "$CFG"\n'
        '[ -z "$TUNNEL_SERVER" ] && { rm -f "$PIDFILE"; exit 0; }\n'
        '# --- VPN bypass: route tunnel server via WAN gateway directly ---\n'
        'add_wan_route() {\n'
        '  eval $(ip route show default 2>/dev/null | grep -v tun | head -1 | awk \'{print "WAN_GW="$3" WAN_DEV="$5}\')\n'
        '  [ -z "$WAN_GW" ] && return 1\n'
        '  ip route replace ${TUNNEL_SERVER}/32 via ${WAN_GW} dev ${WAN_DEV} 2>/dev/null\n'
        '}\n'
        'del_wan_route() {\n'
        '  ip route del ${TUNNEL_SERVER}/32 2>/dev/null\n'
        '}\n'
        'trap "del_wan_route; rm -f $PIDFILE; exit 0" INT TERM\n'
        'while true; do\n'
        '  . "$CFG"\n'
        '  [ -z "$TUNNEL_SERVER" ] && { sleep 60; continue; }\n'
        '  add_wan_route\n'
        '  /usr/bin/ssh -i "$KEY" -N \\\n'
        '    -R 0.0.0.0:${TUNNEL_PORT}:127.0.0.1:80 \\\n'
        '    -o StrictHostKeyChecking=no \\\n'
        '    -o UserKnownHostsFile=/dev/null \\\n'
        '    -o ServerAliveInterval=60 \\\n'
        '    -o ServerAliveCountMax=3 \\\n'
        '    -o ExitOnForwardFailure=yes \\\n'
        '    -p ${SSH_PORT:-22} ${SSH_USER:-root}@${TUNNEL_SERVER}\n'
        '  sleep 30\n'
        'done\n'
    )

    # Build tunnel_cfg
    tunnel_cfg = (
        f'TUNNEL_SERVER="{tunnel_ip}"\n'
        f'TUNNEL_PORT="{port}"\n'
        f'SSH_PORT="{ssh_port}"\n'
        f'SSH_USER="{ssh_user}"\n'
    )

    # Escape private key for heredoc
    privkey_esc = privkey.replace("'", "'\\''")

    # Build deploy command
    cmd = (
        # Write private key
        f"cat > /etc/storage/tunnel_key << 'KEYEOF'\n{privkey}KEYEOF\n"
        f"chmod 600 /etc/storage/tunnel_key && "
        # Write tunnel.sh
        f"cat > /etc/storage/tunnel.sh << 'SHEOF'\n{tunnel_sh}SHEOF\n"
        f"chmod +x /etc/storage/tunnel.sh && "
        # Write config
        f"cat > /etc/storage/tunnel_cfg << 'CFGEOF'\n{tunnel_cfg}CFGEOF\n"
        # Add to autostart if not already there
        "grep -q 'tunnel.sh' /etc/storage/started_script.sh 2>/dev/null || "
        "echo 'sh /etc/storage/tunnel.sh &' >> /etc/storage/started_script.sh && "
        # Save to flash
        "mtd_storage.sh save && "
        # Kill any existing tunnel processes by PID (BusyBox killall sees 'sh' not 'tunnel.sh')
        "for p in $(ps | grep 'tunnel.sh' | grep -v grep | awk '{print $1}'); do kill $p 2>/dev/null; done; "
        "for p in $(ps | grep 'ssh.*tunnel_key' | grep -v grep | awk '{print $1}'); do kill $p 2>/dev/null; done; "
        # Print OK BEFORE starting tunnel (so SSH read doesn't hang)
        "echo TUNNEL_DEPLOY_OK; "
        # Start tunnel fully detached from SSH session
        "sh /etc/storage/tunnel.sh </dev/null >/dev/null 2>&1 &"
    )

    # For PPTP routers: also deploy vpnc_script.sh with TM bypass routes
    is_pptp = r.get("vpn_type") == "pptp"
    if is_pptp:
        vpnc_sh = _build_vpnc_script()
        cron_cmd = _vpnc_cron_cmd()
        cmd = (
            cmd.rstrip() + " ; "
            f"cat > /etc/storage/vpnc_script.sh << 'VPNCEOF'\n{vpnc_sh}VPNCEOF\n"
            "chmod +x /etc/storage/vpnc_script.sh && "
            f"{cron_cmd} ; "
            "mtd_storage.sh save && "
            # Apply routes immediately
            "sh /etc/storage/vpnc_script.sh"
        )

    ok, out = router_ssh_exec(cn, cmd)
    if ok and "TUNNEL_DEPLOY_OK" in out:
        routers[cn]["tunnel_deployed"] = True
        save_routers(routers)
        return True, f"порт {port}, сервер {ts['ip']}:{ts.get('ssh_port', 22)}"
    return False, (out or "")[:500]


async def rtunnel_deploy_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Deploy tunnel to a single router (UI wrapper over _rtunnel_deploy_exec)."""
    q = update.callback_query
    await q.answer()
    back = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_deploy_select')]])
    await safe_edit_text(q, context, f"⏳ Заливаю туннель на {cn}...")
    try:
        ok, detail = await asyncio.to_thread(_rtunnel_deploy_exec, cn)
    except Exception as e:
        await safe_edit_text(q, context, f"❌ Ошибка: {escape(str(e)[:500])}",
                             parse_mode="HTML", reply_markup=back)
        return
    if ok:
        await safe_edit_text(q, context, f"✅ Туннель залит на <b>{cn}</b>\n{escape(detail)}",
                             parse_mode="HTML", reply_markup=back)
    else:
        await safe_edit_text(q, context, f"❌ Ошибка деплоя на {cn}:\n<pre>{escape(detail)}</pre>",
                             parse_mode="HTML", reply_markup=back)

async def rtunnel_deploy_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Deploy tunnel to all online routers."""
    q = update.callback_query
    await q.answer()

    ts = load_tunnel_server()
    privkey = tunnel_get_privkey()
    if not ts.get("ip") or not privkey:
        await safe_edit_text(q, context, "❌ Сервер или ключ не настроены.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return

    online = get_online_clients()
    # Also include PPTP routers — they are not in OpenVPN status.log
    routers_all = load_routers()
    pptp_names = {cn for cn, v in routers_all.items() if v.get("vpn_type") == "pptp"}
    online = online | pptp_names
    if not online:
        await safe_edit_text(q, context, "Нет онлайн-роутеров.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return

    total = len(online)
    msg = await safe_edit_text(q, context, f"⏳ Заливаю на {total} роутеров...\n0/{total} (0%)")
    ok_count = 0
    fail_count = 0
    done = 0
    failed_names = []
    for cn in sorted(online, key=_natural_key):
        try:
            # Update progress every router
            done += 1
            pct = done * 100 // total
            try:
                await safe_edit_text(q, context,
                    f"⏳ Заливаю на {total} роутеров...\n"
                    f"{done}/{total} ({pct}%) — <b>{cn}</b>",
                    parse_mode="HTML")
            except Exception:
                pass  # Telegram rate limit — ignore

            port = tunnel_assign_port(cn)
            if not port:
                fail_count += 1
                failed_names.append(cn)
                continue
            routers = load_routers()
            r = routers.get(cn)
            if not r:
                fail_count += 1
                failed_names.append(cn)
                continue

            # Cleanup stale port on tunnel server
            _tunnel_cleanup_port(port)

            tunnel_ip = ts["ip"]
            ssh_port_ts = ts.get("ssh_port", 22)
            ssh_user_ts = ts.get("ssh_user", "root")

            tunnel_sh = (
                '#!/bin/sh\n'
                'PIDFILE="/tmp/tunnel.pid"\n'
                'if [ -f "$PIDFILE" ]; then\n'
                '  OLDPID=$(cat "$PIDFILE" 2>/dev/null)\n'
                '  if [ -n "$OLDPID" ] && grep -q tunnel.sh /proc/$OLDPID/cmdline 2>/dev/null; then\n'
                '    exit 0\n'
                '  fi\n'
                'fi\n'
                'echo $$ > "$PIDFILE"\n'
                'KEY="/etc/storage/tunnel_key"\n'
                'CFG="/etc/storage/tunnel_cfg"\n'
                '[ ! -f "$CFG" ] || [ ! -f "$KEY" ] && { rm -f "$PIDFILE"; exit 0; }\n'
                '. "$CFG"\n'
                '[ -z "$TUNNEL_SERVER" ] && { rm -f "$PIDFILE"; exit 0; }\n'
                'add_wan_route() {\n'
                '  eval $(ip route show default 2>/dev/null | grep -v tun | head -1 | awk \'{print "WAN_GW="$3" WAN_DEV="$5}\')\n'
                '  [ -z "$WAN_GW" ] && return 1\n'
                '  ip route replace ${TUNNEL_SERVER}/32 via ${WAN_GW} dev ${WAN_DEV} 2>/dev/null\n'
                '}\n'
                'del_wan_route() {\n'
                '  ip route del ${TUNNEL_SERVER}/32 2>/dev/null\n'
                '}\n'
                'trap "del_wan_route; rm -f $PIDFILE; exit 0" INT TERM\n'
                'while true; do\n'
                '  . "$CFG"\n'
                '  [ -z "$TUNNEL_SERVER" ] && { sleep 60; continue; }\n'
                '  add_wan_route\n'
                '  /usr/bin/ssh -i "$KEY" -N \\\n'
                '    -R 0.0.0.0:${TUNNEL_PORT}:127.0.0.1:80 \\\n'
                '    -o StrictHostKeyChecking=no \\\n'
                '    -o UserKnownHostsFile=/dev/null \\\n'
                '    -o ServerAliveInterval=60 \\\n'
                '    -o ServerAliveCountMax=3 \\\n'
                '    -o ExitOnForwardFailure=yes \\\n'
                '    -p ${SSH_PORT:-22} ${SSH_USER:-root}@${TUNNEL_SERVER}\n'
                '  sleep 30\n'
                'done\n'
            )
            tunnel_cfg = (
                f'TUNNEL_SERVER="{tunnel_ip}"\n'
                f'TUNNEL_PORT="{port}"\n'
                f'SSH_PORT="{ssh_port_ts}"\n'
                f'SSH_USER="{ssh_user_ts}"\n'
            )
            cmd = (
                f"cat > /etc/storage/tunnel_key << 'KEYEOF'\n{privkey}KEYEOF\n"
                f"chmod 600 /etc/storage/tunnel_key && "
                f"cat > /etc/storage/tunnel.sh << 'SHEOF'\n{tunnel_sh}SHEOF\n"
                f"chmod +x /etc/storage/tunnel.sh && "
                f"cat > /etc/storage/tunnel_cfg << 'CFGEOF'\n{tunnel_cfg}CFGEOF\n"
                "grep -q 'tunnel.sh' /etc/storage/started_script.sh 2>/dev/null || "
                "echo 'sh /etc/storage/tunnel.sh &' >> /etc/storage/started_script.sh && "
                "mtd_storage.sh save && "
                # Kill ALL existing tunnel.sh and ssh tunnel processes
                "for p in $(ps | grep 'tunnel.sh' | grep -v grep | awk '{print $1}'); do kill $p 2>/dev/null; done; "
                "for p in $(ps | grep 'ssh.*tunnel_key' | grep -v grep | awk '{print $1}'); do kill $p 2>/dev/null; done; "
                "echo TUNNEL_DEPLOY_OK; "
                "sh /etc/storage/tunnel.sh </dev/null >/dev/null 2>&1 &"
            )

            is_pptp = r.get("vpn_type") == "pptp"
            # For PPTP routers: also deploy vpnc_script.sh with TM bypass routes
            if is_pptp:
                vpnc_sh = _build_vpnc_script()
                cron_cmd = _vpnc_cron_cmd()
                cmd = (
                    cmd.rstrip() + " ; "
                    f"cat > /etc/storage/vpnc_script.sh << 'VPNCEOF'\n{vpnc_sh}VPNCEOF\n"
                    "chmod +x /etc/storage/vpnc_script.sh && "
                    f"{cron_cmd} ; "
                    "mtd_storage.sh save && "
                    "sh /etc/storage/vpnc_script.sh"
                )

            ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)

            if ok and "TUNNEL_DEPLOY_OK" in out:
                routers = load_routers()
                routers[cn]["tunnel_deployed"] = True
                save_routers(routers)
                ok_count += 1
            else:
                fail_count += 1
                failed_names.append(cn)
        except Exception:
            fail_count += 1
            failed_names.append(cn)

    result = f"📤 Деплой завершён\n✅ Успешно: {ok_count}\n❌ Ошибки: {fail_count}"
    if failed_names:
        result += f"\n\n❌ Не залились:\n" + "\n".join(f"  • {n}" for n in failed_names)
    await safe_edit_text(q, context, result,
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))


async def rtunnel_check_autostart(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Check all deployed routers for tunnel autostart and fix if missing."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    # Only check routers that have tunnel deployed
    targets = [(cn, r) for cn, r in routers.items() if r.get("tunnel_deployed")]
    if not targets:
        await safe_edit_text(q, context, "❌ Нет роутеров с залитым туннелем.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    online = get_online_clients()
    pptp_names = {cn for cn, v in routers.items() if v.get("vpn_type") == "pptp"}
    online = online | pptp_names
    # Filter to online only
    targets = [(cn, r) for cn, r in targets if cn in online]
    if not targets:
        await safe_edit_text(q, context, "❌ Нет онлайн-роутеров с туннелем.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))
        return
    total = len(targets)
    msg = await safe_edit_text(q, context, f"🔍 Проверяю автозапуск туннеля...\n0/{total} (0%)")
    ok_count = 0       # autostart was present
    fixed_count = 0    # autostart was missing, fixed
    fail_count = 0     # real errors (answered, but fix failed)
    noanswer = []      # didn't answer SSH even after a retry — usually a flaky link
    not_running = 0    # process not running, started
    results = []  # (cn, status_emoji, detail)
    for i, (cn, r) in enumerate(sorted(targets, key=lambda x: _natural_key(x[0]))):
        pct = (i + 1) * 100 // total
        try:
            await safe_edit_text(q, context,
                f"🔍 Проверяю автозапуск туннеля...\n"
                f"{i+1}/{total} ({pct}%) — <b>{cn}</b>",
                parse_mode="HTML")
        except Exception:
            pass
        # Check: autostart present? tunnel process running?
        cmd = (
            "echo '---AUTOSTART---'; "
            "grep -c 'tunnel.sh' /etc/storage/started_script.sh 2>/dev/null || echo '0'; "
            "echo '---PROCESS---'; "
            "ps | grep -c '[t]unnel.sh' 2>/dev/null || echo '0'"
        )
        try:
            ok, out = await asyncio.to_thread(_ssh_with_retry, cn, cmd)
        except Exception:
            ok, out = False, "timeout"
        if not ok:
            noanswer.append(cn)
            results.append((cn, "📶", "не ответил по SSH (связь)"))
            continue
        # Parse
        has_autostart = False
        is_running = False
        section = ""
        for line in out.split('\n'):
            if '---AUTOSTART---' in line:
                section = "auto"; continue
            elif '---PROCESS---' in line:
                section = "proc"; continue
            line = line.strip()
            if section == "auto" and line.isdigit():
                has_autostart = int(line) > 0
            elif section == "proc" and line.isdigit():
                is_running = int(line) > 0
        actions = []
        if has_autostart:
            ok_count += 1
        else:
            # Fix: add to autostart
            fix_cmd = (
                "echo 'sh /etc/storage/tunnel.sh &' >> /etc/storage/started_script.sh && "
                "mtd_storage.sh save && echo FIXED"
            )
            try:
                fix_ok, fix_out = await asyncio.to_thread(router_ssh_exec, cn, fix_cmd)
                if fix_ok and "FIXED" in fix_out:
                    fixed_count += 1
                    actions.append("автозапуск прописан")
                else:
                    fail_count += 1
                    results.append((cn, "❌", "не удалось прописать"))
                    continue
            except Exception:
                fail_count += 1
                results.append((cn, "❌", "ошибка при исправлении"))
                continue
        if not is_running:
            # Start tunnel
            start_cmd = "sh /etc/storage/tunnel.sh </dev/null >/dev/null 2>&1 &"
            try:
                await asyncio.to_thread(router_ssh_exec, cn, start_cmd)
                not_running += 1
                actions.append("запущен")
            except Exception:
                actions.append("не удалось запустить")
        if actions:
            results.append((cn, "🔧", ", ".join(actions)))
        else:
            results.append((cn, "✅", "ок"))
    # Build result message
    lines = [
        f"🔍 <b>Проверка автозапуска туннеля</b>\n",
        f"Проверено: <b>{total}</b>",
        f"✅ Автозапуск на месте: <b>{ok_count}</b>",
    ]
    if fixed_count:
        lines.append(f"🔧 Прописан автозапуск: <b>{fixed_count}</b>")
    if not_running:
        lines.append(f"▶️ Запущен процесс: <b>{not_running}</b>")
    if noanswer:
        lines.append(f"📶 Не ответили (связь, проверить позже): <b>{len(noanswer)}</b>")
    if fail_count:
        lines.append(f"❌ Ошибки: <b>{fail_count}</b>")
    # Show details for non-ok routers
    problem_lines = [f"  {emoji} <b>{cn}</b> — {detail}" for cn, emoji, detail in results if emoji != "✅"]
    if problem_lines:
        lines.append("\n<b>Детали:</b>")
        lines.extend(problem_lines)
    text = "\n".join(lines)
    if len(text) > 4000:
        text = text[:3990] + "\n..."
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='rt_menu')]]))


# =====================================================================
#  GOST SECTION — Constants / Storage
# =====================================================================
GOST_SERVERS_FILE = "/root/monitor_bot/gost_servers.json"
GOST_BIN = "/usr/local/bin/gost"
GOST_SERVICE_PATH = "/usr/lib/systemd/system/gost.service"
GOST_BACKUP_DIR = "/var/backups/gost-xsform"
GOST_REPO = "ginuerzh/gost"

def load_gost_servers() -> Dict:
    try:
        with open(GOST_SERVERS_FILE, "r") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}

def save_gost_servers(data: Dict):
    tmp = GOST_SERVERS_FILE + ".tmp"
    bak = GOST_SERVERS_FILE + ".bak"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    # verify written file is valid JSON
    with open(tmp, "r") as f:
        json.load(f)
    # backup current file
    if os.path.exists(GOST_SERVERS_FILE):
        shutil.copy2(GOST_SERVERS_FILE, bak)
    os.replace(tmp, GOST_SERVERS_FILE)


def _gost_rules_label(info: dict) -> str:
    """Format rules count string for a GOST server entry.
    Shows 👻 GOST count and/or 📊 iptables count."""
    gost_n = len(info.get("rules", []))
    ipt_n = 0
    if info.get("pptp_backend"):
        ipt_n += 1  # PPTP forward rule
    ipt_n += len(info.get("ovpn_rules", []))
    parts = []
    if gost_n:
        parts.append(f"👻 {gost_n}")
    if ipt_n:
        parts.append(f"📊 {ipt_n}")
    if not parts:
        return "0 правил"
    return " | ".join(parts)


# =====================================================================
#  NATURAL SORT
# =====================================================================
_nat_num_re = re.compile(r'(\d+)')

def _natural_key(s: str):
    return [int(x) if x.isdigit() else x.lower() for x in _nat_num_re.split(s)]

def natural_sorted(seq: List[str]) -> List[str]:
    return sorted(seq, key=_natural_key)

def locate_backup(fname: str) -> Optional[str]:
    if fname.startswith("/"):
        if os.path.isfile(fname):
            return fname
    try:
        if 'BACKUP_OUTPUT_DIR' in globals() and BACKUP_OUTPUT_DIR:
            p = os.path.join(BACKUP_OUTPUT_DIR, fname)
            if os.path.isfile(p):
                return p
    except Exception:
        pass
    p2 = os.path.join("/root", fname)
    if os.path.isfile(p2):
        return p2
    p3 = os.path.join("/root/backups", fname)
    if os.path.isfile(p3):
        return p3
    return None

# =====================================================================
#  OPENVPN — Logical expiry
# =====================================================================
def load_client_meta():
    global client_meta
    try:
        if os.path.exists(CLIENT_META_PATH):
            with open(CLIENT_META_PATH, "r") as f:
                client_meta = json.load(f)
        else:
            client_meta = {}
    except Exception as e:
        print(f"[meta] load error: {e}")
        client_meta = {}

def save_client_meta():
    try:
        tmp = CLIENT_META_PATH + ".tmp"
        with open(tmp, "w") as f:
            json.dump(client_meta, f)
        os.replace(tmp, CLIENT_META_PATH)
    except Exception as e:
        print(f"[meta] save error: {e}")

def set_client_expiry_days_from_now(name: str, days: int) -> str:
    if days < 1:
        days = 1
    dt = datetime.now(timezone.utc).replace(tzinfo=None) + timedelta(days=days)
    iso = dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    client_meta.setdefault(name, {})["expire"] = iso
    save_client_meta()
    unblock_client_ccd(name)
    return iso

def get_client_expiry(name: str) -> Tuple[Optional[str], Optional[int]]:
    data = client_meta.get(name)
    if not data:
        return None, None
    iso = data.get("expire")
    if not iso:
        return None, None
    try:
        dt = datetime.strptime(iso, "%Y-%m-%dT%H:%M:%SZ")
        return iso, (dt - datetime.now(timezone.utc).replace(tzinfo=None)).days
    except Exception:
        return iso, None

def enforce_client_expiries():
    now = datetime.now(timezone.utc).replace(tzinfo=None)
    changed = False
    for name, data in list(client_meta.items()):
        iso = data.get("expire")
        if not iso:
            continue
        try:
            dt = datetime.strptime(iso, "%Y-%m-%dT%H:%M:%SZ")
        except Exception:
            continue
        if now > dt and not is_client_ccd_disabled(name):
            block_client_ccd(name)
            disconnect_client_sessions(name)
            changed = True
    if changed:
        print("[meta] enforced expiries")

def check_and_notify_expiring(bot):
    if not client_meta:
        return
    now = datetime.now(timezone.utc).replace(tzinfo=None)
    for name, data in client_meta.items():
        iso = data.get("expire")
        if not iso:
            continue
        try:
            dt = datetime.strptime(iso, "%Y-%m-%dT%H:%M:%SZ")
        except Exception:
            continue
        days_left = (dt - now).days
        if days_left == UPCOMING_EXPIRY_DAYS and not is_client_ccd_disabled(name):
            if _notified_expiry.get(name) == iso:
                continue
            try:
                bot.send_message(
                    ADMIN_ID,
                    f"⚠️ Клиент {name} истекает через {days_left} день (до {iso}). Продли: ⌛ Обновить ключ."
                )
                _notified_expiry[name] = iso
            except Exception as e:
                print(f"[notify_expiring] fail {name}: {e}")
        elif _notified_expiry.get(name) and _notified_expiry.get(name) != iso and days_left >= 0:
            _notified_expiry.pop(name, None)

# =====================================================================
#  OPENVPN — Management (disconnect sessions)
# =====================================================================
def _mgmt_tcp_command(cmd: str) -> str:
    data = b""
    with socket.create_connection((MANAGEMENT_HOST, MANAGEMENT_PORT), MANAGEMENT_TIMEOUT) as s:
        s.settimeout(MANAGEMENT_TIMEOUT)
        try: data += s.recv(4096)
        except Exception: pass
        s.sendall((cmd.strip() + "\n").encode())
        time.sleep(0.15)
        try:
            while True:
                chunk = s.recv(65535)
                if not chunk: break
                data += chunk
                if len(chunk) < 65535: break
        except Exception: pass
        try: s.sendall(b"quit\n")
        except Exception: pass
    return data.decode(errors="ignore")

def disconnect_client_sessions(client_name: str) -> bool:
    try:
        out = _mgmt_tcp_command(f"kill {client_name}")
        if out:
            print(f"[mgmt] kill {client_name} -> {out.strip()[:120]}")
            if "SUCCESS" in out:
                return True
    except Exception as e:
        print(f"[mgmt] tcp kill failed {client_name}: {e}")
    if os.path.exists(MGMT_SOCKET):
        try:
            subprocess.run(f'echo {shlex.quote("kill " + client_name)} | nc -U {MGMT_SOCKET}', shell=True)
            print(f"[mgmt] unix kill {client_name}")
            return True
        except Exception as e:
            print(f"[mgmt] unix kill failed {client_name}: {e}")
    return False

# =====================================================================
#  OPENVPN — Helpers
# =====================================================================
def get_ovpn_files():
    return [f for f in os.listdir(KEYS_DIR) if f.endswith(".ovpn")]

def is_client_ccd_disabled(client_name):
    p = os.path.join(CCD_DIR, client_name)
    if not os.path.exists(p): return False
    try:
        with open(p, "r") as f:
            return "disable" in f.read().lower()
    except:
        return False

def _pptp_remove_from_chap(client_name: str):
    """Remove client from PPTP chap-secrets (silent, best-effort)."""
    clients = load_pptp_clients()
    if client_name not in clients:
        return
    cmd = f'sed -i "/^{client_name} /d" /etc/ppp/chap-secrets'
    pptp_ssh_exec(cmd)
    print(f"[pptp-sync] removed {client_name} from chap-secrets")

def _pptp_restore_to_chap(client_name: str):
    """Restore client to PPTP chap-secrets (silent, best-effort)."""
    clients = load_pptp_clients()
    if client_name not in clients:
        return
    ip = clients[client_name]
    srv = load_pptp_server()
    vpn_pass = srv.get("vpn_password", "pass123")
    cmd = (f'grep -q "^{client_name} " /etc/ppp/chap-secrets || '
           f'echo "{client_name} pptpd {vpn_pass} {ip}" >> /etc/ppp/chap-secrets')
    pptp_ssh_exec(cmd)
    print(f"[pptp-sync] restored {client_name} to chap-secrets")

def _pptp_delete_client(client_name: str):
    """Fully remove client from PPTP system (json + chap-secrets)."""
    _pptp_remove_from_chap(client_name)
    clients = load_pptp_clients()
    if client_name in clients:
        clients.pop(client_name)
        save_pptp_clients(clients)
        print(f"[pptp-sync] deleted {client_name} from pptp_clients.json")

def _tunnel_delete_client(client_name: str):
    """Remove tunnel_port assignment from routers.json (silent, best-effort)."""
    routers = load_routers()
    if client_name in routers and routers[client_name].get("tunnel_port"):
        port = routers[client_name].pop("tunnel_port", None)
        routers[client_name].pop("tunnel_deployed", None)
        save_routers(routers)
        print(f"[tunnel-sync] removed tunnel_port {port} for {client_name}")

def block_client_ccd(client_name):
    os.makedirs(CCD_DIR, exist_ok=True)
    with open(os.path.join(CCD_DIR, client_name), "w") as f:
        f.write("disable\n")
    disconnect_client_sessions(client_name)
    _pptp_remove_from_chap(client_name)

def unblock_client_ccd(client_name):
    os.makedirs(CCD_DIR, exist_ok=True)
    with open(os.path.join(CCD_DIR, client_name), "w") as f:
        f.write("enable\n")
    _pptp_restore_to_chap(client_name)

def split_message(text, max_length=4000):
    lines = text.split('\n')
    out, cur = [], ""
    for line in lines:
        if len(cur) + len(line) + 1 <= max_length:
            cur += line + "\n"
        else:
            out.append(cur); cur = line + "\n"
    if cur: out.append(cur)
    return out

def format_clients_by_certs():
    cert_dir = f"{EASYRSA_DIR}/pki/issued/"
    if not os.path.isdir(cert_dir):
        return "<b>Список клиентов:</b>\n\nКаталог issued отсутствует."
    certs = [f for f in os.listdir(cert_dir) if f.endswith(".crt")]
    certs = sorted(certs, key=lambda x: _natural_key(x[:-4]))
    res = "<b>Список клиентов (по сертификатам):</b>\n\n"
    idx = 1
    for f in certs:
        name = f[:-4]
        if name.startswith("server_"):
            continue
        mark = "⛔" if is_client_ccd_disabled(name) else "🟢"
        res += f"{idx}. {mark} <b>{name}</b>\n"
        idx += 1
    if idx == 1:
        res += "Нет выданных сертификатов."
    return res

def parse_remote_proto_from_ovpn(path: str):
    remote = ""; proto = ""
    try:
        with open(path, "r") as f:
            for line in f:
                ls = line.strip()
                if ls.startswith("remote "):
                    parts = ls.split()
                    if len(parts) >= 3:
                        remote = parts[2]
                elif ls.startswith("proto "):
                    proto = ls.split()[1]
                if remote and proto:
                    break
    except:
        pass
    return f"{remote}:{proto}" if (remote or proto) else ""

def get_cert_days_left(client_name: str) -> Optional[int]:
    cert_path = f"{EASYRSA_DIR}/pki/issued/{client_name}.crt"
    if not os.path.exists(cert_path): return None
    try:
        with open(cert_path, "rb") as f:
            data = f.read()
        cert = crypto.load_certificate(crypto.FILETYPE_PEM, data)
        not_after = cert.get_notAfter().decode("ascii")
        expiry_dt = datetime.strptime(not_after, "%Y%m%d%H%M%SZ")
        return (expiry_dt - datetime.now(timezone.utc).replace(tzinfo=None)).days
    except Exception:
        return None

def gather_key_metadata():
    rows = []
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    for f in files:
        name = f[:-5]
        days = get_cert_days_left(name)
        days_str = str(days) if days is not None else "-"
        ovpn_path = os.path.join(KEYS_DIR, f)
        cfg = parse_remote_proto_from_ovpn(ovpn_path)
        crt_path = f"{EASYRSA_DIR}/pki/issued/{name}.crt"
        ctime = "-"
        try:
            path_for_time = crt_path if os.path.exists(crt_path) else ovpn_path
            ts = os.path.getmtime(path_for_time)
            ctime = datetime.utcfromtimestamp(ts).strftime("%Y-%m-%d")
        except:
            pass
        rows.append({"name": name, "days": days_str, "cfg": cfg, "created": ctime})
    return rows

def build_keys_table_text(rows: List[Dict]):
    if not rows: return "Нет ключей."
    name_w = max([len(r["name"]) for r in rows] + [4])
    cfg_w = max([len(r["cfg"]) for r in rows] + [6])
    days_w = max([len(r["days"]) for r in rows] + [4])
    header = f"N | {'Имя'.ljust(name_w)} | {'СерДн'.ljust(days_w)} | {'Конфиг'.ljust(cfg_w)} | Создан"
    lines = [header]
    for i, r in enumerate(rows, 1):
        lines.append(f"{i} | {r['name'].ljust(name_w)} | {r['days'].ljust(days_w)} | {r['cfg'].ljust(cfg_w)} | {r['created']}")
    return "\n".join(lines)

# =====================================================================
#  OPENVPN — Telegraph
# =====================================================================
def get_telegraph_token() -> Optional[str]:
    try:
        if os.path.exists(TELEGRAPH_TOKEN_FILE):
            with open(TELEGRAPH_TOKEN_FILE, "r") as f:
                tok = f.read().strip()
                if tok: return tok
        resp = requests.post("https://api.telegra.ph/createAccount",
                             data={"short_name": TELEGRAPH_SHORT_NAME,"author_name": TELEGRAPH_AUTHOR},
                             timeout=10)
        data = resp.json()
        token = data.get("result", {}).get("access_token")
        if token:
            os.makedirs(os.path.dirname(TELEGRAPH_TOKEN_FILE), exist_ok=True)
            with open(TELEGRAPH_TOKEN_FILE, "w") as f:
                f.write(token)
            return token
    except Exception as e:
        print(f"[telegraph] token error: {e}")
    return None

def create_telegraph_pre_page(title: str, text: str) -> Optional[str]:
    token = get_telegraph_token()
    if not token: return None
    content_nodes = json.dumps([{"tag": "pre", "children": [text]}], ensure_ascii=False)
    try:
        resp = requests.post("https://api.telegra.ph/createPage", data={
            "access_token": token,
            "title": title,
            "author_name": TELEGRAPH_AUTHOR,
            "content": content_nodes,
            "return_content": "false"
        }, timeout=15)
        data = resp.json()
        return data.get("result", {}).get("url")
    except Exception as e:
        print(f"[telegraph] create page error: {e}")
        return None

def create_keys_detailed_page():
    rows = gather_key_metadata()
    if not rows: return None
    text = "Полный список ключей (СерДн = остаток по сертификату, не логический срок)\n\n" + build_keys_table_text(rows)
    return create_telegraph_pre_page("Список ключей", text)

def create_names_telegraph_page(names: List[str], title: str, caption: str) -> Optional[str]:
    if not names: return None
    names = natural_sorted(names)
    lines = [caption, ""]
    for i, n in enumerate(names, 1):
        lines.append(f"{i}. {n}")
    return create_telegraph_pre_page(title, "\n".join(lines))

# =====================================================================
#  OPENVPN — Bulk selection parser
# =====================================================================
def parse_bulk_selection(text: str, max_index: int) -> Tuple[List[int], List[str]]:
    text = text.strip().lower()
    if not text: return [], ["Пустой ввод."]
    if text == "all":
        return list(range(1, max_index + 1)), []
    parts = re.split(r"[,\s]+", text)
    chosen, errors = set(), []
    for p in parts:
        if not p: continue
        if re.fullmatch(r"\d+", p):
            idx = int(p)
            if 1 <= idx <= max_index: chosen.add(idx)
            else: errors.append(f"Число вне диапазона: {p}")
        elif re.fullmatch(r"\d+-\d+", p):
            a, b = p.split('-'); a, b = int(a), int(b)
            if a > b: a, b = b, a
            if a < 1 or b > max_index:
                errors.append(f"Диапазон вне диапазона: {p}")
                continue
            for i in range(a, b + 1):
                chosen.add(i)
        else:
            errors.append(f"Неверный фрагмент: {p}")
    return sorted(chosen), errors

# =====================================================================
#  OPENVPN — Bulk delete
# =====================================================================
def revoke_and_collect(names: List[str]) -> Tuple[List[str], List[str]]:
    revoked, failed = [], []
    for name in names:
        cert_path = f"{EASYRSA_DIR}/pki/issued/{name}.crt"
        if not os.path.exists(cert_path):
            revoked.append(name); continue
        try:
            subprocess.run(f"cd {EASYRSA_DIR} && ./easyrsa --batch revoke {shlex.quote(name)}", shell=True, check=True)
            revoked.append(name)
        except subprocess.CalledProcessError as e:
            failed.append(f"{name}: revoke error {e}")
    return revoked, failed

def generate_crl_once() -> Optional[str]:
    try:
        subprocess.run(f"cd {EASYRSA_DIR} && EASYRSA_CRL_DAYS=3650 ./easyrsa gen-crl", shell=True, check=True)
        crl_src = f"{EASYRSA_DIR}/pki/crl.pem"; crl_dst = "/etc/openvpn/crl.pem"
        if os.path.exists(crl_src):
            subprocess.run(f"cp {crl_src} {crl_dst}", shell=True, check=True)
            os.chmod(crl_dst, 0o644)
        return "OK"
    except Exception as e:
        return f"CRL error: {e}"

def remove_client_files(name: str):
    paths = [
        os.path.join(KEYS_DIR, f"{name}.ovpn"),
        f"{EASYRSA_DIR}/pki/issued/{name}.crt",
        f"{EASYRSA_DIR}/pki/private/{name}.key",
        f"{EASYRSA_DIR}/pki/reqs/{name}.req",
        os.path.join(CCD_DIR, name)
    ]
    for p in paths:
        try:
            if os.path.exists(p): os.remove(p)
        except Exception as e:
            print(f"[delete] cannot remove {p}: {e}")
    if name in client_meta:
        client_meta.pop(name, None); save_client_meta()
    if name in traffic_usage:
        traffic_usage.pop(name, None); save_traffic_db(force=True)
    # Also remove from PPTP and tunnel
    _pptp_delete_client(name)
    _tunnel_delete_client(name)

# =====================================================================
#  OPENVPN — Backup (hide archives from /root)
# =====================================================================
TMP_EXCLUDE_DIR = "/tmp/._exclude_root_archives"

def _temporarily_hide_root_backup_stuff() -> List[Tuple[str, str, str]]:
    os.makedirs(TMP_EXCLUDE_DIR, exist_ok=True)
    moved: List[Tuple[str, str, str]] = []
    for pattern in ("/root/*.tar.gz", "/root/*.tgz"):
        for src in glob.glob(pattern):
            dst = os.path.join(TMP_EXCLUDE_DIR, os.path.basename(src))
            try:
                if os.path.abspath(src) != os.path.abspath(dst):
                    if os.path.exists(dst): os.remove(dst)
                    shutil.move(src, dst)
                    moved.append(("file", src, dst))
            except Exception as e:
                print(f"[backup exclude] cannot move {src}: {e}")
    backups_dir = "/root/backups"
    if os.path.isdir(backups_dir):
        dst_dir = os.path.join(TMP_EXCLUDE_DIR, "__backups_dir__")
        try:
            if os.path.exists(dst_dir): shutil.rmtree(dst_dir, ignore_errors=True)
            shutil.move(backups_dir, dst_dir)
            moved.append(("dir", backups_dir, dst_dir))
        except Exception as e:
            print(f"[backup exclude] cannot move {backups_dir}: {e}")
    return moved

def _restore_hidden_root_backup_stuff(moved: List[Tuple[str, str, str]]):
    for kind, src, dst in reversed(moved):
        try:
            if os.path.exists(src):
                if os.path.exists(dst):
                    if kind == "dir": shutil.rmtree(dst, ignore_errors=True)
                    else: os.remove(dst)
                continue
            if os.path.exists(dst):
                os.makedirs(os.path.dirname(src), exist_ok=True)
                shutil.move(dst, src)
        except Exception as e:
            print(f"[backup exclude] cannot restore {src}: {e}")

def create_backup_in_root_excluding_archives() -> str:
    """Create an OpenVPN backup in /root/backups (BACKUP_OUTPUT_DIR).

    The name is historical. It used to shuffle old archives out of /root,
    build the backup and then move it INTO /root. Archives and /root/backups
    are now excluded by backup_restore itself, so none of that is needed and
    the backup stays where it belongs."""
    path = br_create_backup()
    if not path or not os.path.exists(path):
        raise RuntimeError("Backup creation failed (no path returned)")
    return path

# =====================================================================
#  OPENVPN — Bulk handlers (delete/send/enable/disable)
# =====================================================================
async def start_bulk_delete(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    rows = gather_key_metadata()
    if not rows:
        await safe_edit_text(q, context, "Нет ключей."); return
    url = create_keys_detailed_page()
    if not url:
        await safe_edit_text(q, context, "Ошибка Telegraph."); return
    keys_order = [r["name"] for r in rows]
    context.user_data['bulk_delete_keys'] = keys_order
    context.user_data['await_bulk_delete_numbers'] = True
    text = ("<b>Удаление ключей</b>\n"
            "Формат: all | 1 | 1,2,5 | 3-7 | 1,2,5-9\n"
            f"<a href=\"{url}\">Полный список</a>\n\nОтправьте строку с номерами.")
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_delete")]]))

async def process_bulk_delete_numbers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_bulk_delete_numbers'): return
    keys_order: List[str] = context.user_data.get('bulk_delete_keys', [])
    if not keys_order:
        await update.message.reply_text("Список потерян. Начните снова.")
        context.user_data.pop('await_bulk_delete_numbers', None); return
    selection_text = update.message.text.strip()
    idxs, errs = parse_bulk_selection(selection_text, len(keys_order))
    if errs:
        await update.message.reply_text("Ошибки:\n" + "\n".join(errs) + "\nПовторите ввод.",
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_delete")]]))
        return
    if not idxs:
        await update.message.reply_text("Ничего не выбрано.",
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_delete")]]))
        return
    selected_names = [keys_order[i - 1] for i in idxs]
    context.user_data['bulk_delete_selected'] = selected_names
    context.user_data['await_bulk_delete_numbers'] = False
    preview = "\n".join(selected_names[:25])
    if len(selected_names) > 25:
        preview += f"\n... ещё {len(selected_names)-25}"
    await update.message.reply_text(
        f"<b>Удалить ключи ({len(selected_names)}):</b>\n<code>{preview}</code>\nПодтвердить?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да", callback_data="bulk_delete_confirm")],
            [InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_delete")]
        ])
    )

async def bulk_delete_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    selected: List[str] = context.user_data.get('bulk_delete_selected', [])
    if not selected:
        await safe_edit_text(q, context, "Пусто."); return
    revoked, failed = revoke_and_collect(selected)
    crl_status = generate_crl_once()
    for name in revoked:
        remove_client_files(name)
        disconnect_client_sessions(name)
    context.user_data.pop('bulk_delete_selected', None)
    context.user_data.pop('bulk_delete_keys', None)
    summary = (f"<b>Удаление завершено</b>\n"
               f"Запрошено: {len(selected)}\nRevoked: {len(revoked)}\nОшибок: {len(failed)}\nCRL: {crl_status}")
    if failed:
        summary += "\n\n<b>Ошибки:</b>\n" + "\n".join(failed[:10])
        if len(failed) > 10:
            summary += f"\n... ещё {len(failed)-10}"
    await safe_edit_text(q, context, summary, parse_mode="HTML")

async def bulk_delete_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    for k in ['bulk_delete_selected', 'bulk_delete_keys', 'await_bulk_delete_numbers']:
        context.user_data.pop(k, None)
    await safe_edit_text(q, context, "Массовое удаление отменено.")

# --- Bulk send ---
async def start_bulk_send(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    if not files:
        await safe_edit_text(q, context, "Нет ключей."); return
    names = [f[:-5] for f in files]
    url = create_names_telegraph_page(names, "Отправка ключей", "Список ключей")
    if not url:
        await safe_edit_text(q, context, "Ошибка Telegraph."); return
    context.user_data['bulk_send_keys'] = names
    context.user_data['await_bulk_send_numbers'] = True
    text = ("<b>Отправить ключи</b>\n"
            "Формат: all | 1 | 1,2,5 | 3-7 | 1,2,5-9\n"
            f"<a href=\"{url}\">Список</a>\n\nПришлите строку.")
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_send")]]))

async def process_bulk_send_numbers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_bulk_send_numbers'): return
    names: List[str] = context.user_data.get('bulk_send_keys', [])
    if not names:
        await update.message.reply_text("Список потерян. Начните заново.")
        context.user_data.pop('await_bulk_send_numbers', None); return
    idxs, errs = parse_bulk_selection(update.message.text.strip(), len(names))
    if errs:
        await update.message.reply_text("Ошибки:\n" + "\n".join(errs),
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_send")]]))
        return
    if not idxs:
        await update.message.reply_text("Ничего не выбрано.",
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_send")]]))
        return
    selected = [names[i - 1] for i in idxs]
    context.user_data['bulk_send_selected'] = selected
    context.user_data['await_bulk_send_numbers'] = False
    preview = "\n".join(selected[:25])
    if len(selected) > 25: preview += f"\n... ещё {len(selected)-25}"
    await update.message.reply_text(
        f"<b>Отправить ({len(selected)}) ключей:</b>\n<code>{preview}</code>\nПодтвердить?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да", callback_data="bulk_send_confirm")],
            [InlineKeyboardButton("❌ Отмена", callback_data="cancel_bulk_send")]
        ])
    )

async def bulk_send_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    import asyncio
    q = update.callback_query; await q.answer()
    selected: List[str] = context.user_data.get('bulk_send_selected', [])
    if not selected:
        await safe_edit_text(q, context, "Список пуст."); return
    await safe_edit_text(q, context, f"Отправляю {len(selected)} ключ(ов)...")
    sent = 0
    for name in selected:
        path = os.path.join(KEYS_DIR, f"{name}.ovpn")
        if os.path.exists(path):
            try:
                with open(path, "rb") as f:
                    await context.bot.send_document(chat_id=q.message.chat_id, document=InputFile(f), filename=f"{name}.ovpn")
                sent += 1
                await asyncio.sleep(0.25)
            except Exception as e:
                print(f"[bulk_send] error {name}: {e}")
    for k in ['bulk_send_selected', 'bulk_send_keys', 'await_bulk_send_numbers']:
        context.user_data.pop(k, None)
    await context.bot.send_message(chat_id=q.message.chat_id, text=f"✅ Отправлено: {sent} / {len(selected)}")

async def bulk_send_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    for k in ['bulk_send_selected', 'bulk_send_keys', 'await_bulk_send_numbers']:
        context.user_data.pop(k, None)
    await safe_edit_text(q, context, "Массовая отправка отменена.")

# --- Bulk enable / disable — shared helpers ---
_BULK_PAGE_SIZE = 15

def _bulk_clear(context, prefix: str):
    for k in [f'{prefix}_keys', f'{prefix}_sel', f'{prefix}_page']:
        context.user_data.pop(k, None)

def _bulk_keyboard(keys: List[str], selected: set, page: int, prefix: str):
    """Build paginated inline keyboard for bulk enable/disable."""
    total_pages = max(1, (len(keys) + _BULK_PAGE_SIZE - 1) // _BULK_PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    start = page * _BULK_PAGE_SIZE
    page_keys = keys[start:start + _BULK_PAGE_SIZE]
    rows = []
    for i, name in enumerate(page_keys):
        idx = start + i
        mark = "✅ " if name in selected else ""
        rows.append([InlineKeyboardButton(f"{mark}{name}", callback_data=f"{prefix}_t_{idx}")])
    # Navigation row
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️", callback_data=f"{prefix}_p_{page-1}"))
    nav.append(InlineKeyboardButton(f"{page+1}/{total_pages}", callback_data="noop"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("▶️", callback_data=f"{prefix}_p_{page+1}"))
    rows.append(nav)
    # Select all / deselect all
    if len(selected) == len(keys):
        rows.append([InlineKeyboardButton("☐ Снять все", callback_data=f"{prefix}_clr")])
    else:
        rows.append([InlineKeyboardButton("☑ Выбрать все", callback_data=f"{prefix}_all")])
    # Confirm / cancel
    sel_count = len(selected)
    confirm_label = f"✅ Подтвердить ({sel_count})" if sel_count else "✅ Подтвердить"
    rows.append([
        InlineKeyboardButton(confirm_label, callback_data=f"{prefix}_ok"),
        InlineKeyboardButton("❌ Отмена", callback_data=f"{prefix}_no"),
    ])
    return InlineKeyboardMarkup(rows)

# --- Bulk enable ---
async def start_bulk_enable(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    disabled = [f[:-5] for f in files if is_client_ccd_disabled(f[:-5])]
    if not disabled:
        await safe_edit_text(q, context, "Нет заблокированных клиентов."); return
    _bulk_clear(context, 'be')
    context.user_data['be_keys'] = disabled
    context.user_data['be_sel'] = set()
    context.user_data['be_page'] = 0
    kb = _bulk_keyboard(disabled, set(), 0, 'be')
    await safe_edit_text(q, context, "<b>Включить клиентов</b>\nВыберите кнопками:",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_enable_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('be_keys', [])
    sel = context.user_data.get('be_sel', set())
    idx = int(q.data.split('_')[-1])
    if 0 <= idx < len(keys):
        name = keys[idx]
        if name in sel:
            sel.discard(name)
        else:
            sel.add(name)
    context.user_data['be_sel'] = sel
    page = context.user_data.get('be_page', 0)
    kb = _bulk_keyboard(keys, sel, page, 'be')
    await safe_edit_text(q, context, f"<b>Включить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_enable_page(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('be_keys', [])
    sel = context.user_data.get('be_sel', set())
    page = int(q.data.split('_')[-1])
    context.user_data['be_page'] = page
    kb = _bulk_keyboard(keys, sel, page, 'be')
    await safe_edit_text(q, context, f"<b>Включить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_enable_select_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('be_keys', [])
    sel = set(keys)
    context.user_data['be_sel'] = sel
    page = context.user_data.get('be_page', 0)
    kb = _bulk_keyboard(keys, sel, page, 'be')
    await safe_edit_text(q, context, f"<b>Включить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_enable_clear_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('be_keys', [])
    context.user_data['be_sel'] = set()
    page = context.user_data.get('be_page', 0)
    kb = _bulk_keyboard(keys, set(), page, 'be')
    await safe_edit_text(q, context, "<b>Включить клиентов</b>\nВыбрано: 0",
                         parse_mode="HTML", reply_markup=kb)

async def bulk_enable_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    selected = context.user_data.get('be_sel', set())
    if not selected:
        await safe_edit_text(q, context, "Ничего не выбрано.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='bulk_enable_start')]]))
        return
    for name in selected:
        unblock_client_ccd(name)
    _bulk_clear(context, 'be')
    await safe_edit_text(q, context, f"✅ Включено клиентов: {len(selected)}")

async def bulk_enable_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    _bulk_clear(context, 'be')
    await safe_edit_text(q, context, "Массовое включение отменено.")

# --- Bulk disable ---
async def start_bulk_disable(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    active = [f[:-5] for f in files if not is_client_ccd_disabled(f[:-5])]
    if not active:
        await safe_edit_text(q, context, "Нет активных клиентов."); return
    _bulk_clear(context, 'bd')
    context.user_data['bd_keys'] = active
    context.user_data['bd_sel'] = set()
    context.user_data['bd_page'] = 0
    kb = _bulk_keyboard(active, set(), 0, 'bd')
    await safe_edit_text(q, context, "<b>Отключить клиентов</b>\nВыберите кнопками:",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_disable_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('bd_keys', [])
    sel = context.user_data.get('bd_sel', set())
    idx = int(q.data.split('_')[-1])
    if 0 <= idx < len(keys):
        name = keys[idx]
        if name in sel:
            sel.discard(name)
        else:
            sel.add(name)
    context.user_data['bd_sel'] = sel
    page = context.user_data.get('bd_page', 0)
    kb = _bulk_keyboard(keys, sel, page, 'bd')
    await safe_edit_text(q, context, f"<b>Отключить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_disable_page(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('bd_keys', [])
    sel = context.user_data.get('bd_sel', set())
    page = int(q.data.split('_')[-1])
    context.user_data['bd_page'] = page
    kb = _bulk_keyboard(keys, sel, page, 'bd')
    await safe_edit_text(q, context, f"<b>Отключить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_disable_select_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('bd_keys', [])
    sel = set(keys)
    context.user_data['bd_sel'] = sel
    page = context.user_data.get('bd_page', 0)
    kb = _bulk_keyboard(keys, sel, page, 'bd')
    await safe_edit_text(q, context, f"<b>Отключить клиентов</b>\nВыбрано: {len(sel)}",
                         parse_mode="HTML", reply_markup=kb)

async def _bulk_disable_clear_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    keys = context.user_data.get('bd_keys', [])
    context.user_data['bd_sel'] = set()
    page = context.user_data.get('bd_page', 0)
    kb = _bulk_keyboard(keys, set(), page, 'bd')
    await safe_edit_text(q, context, "<b>Отключить клиентов</b>\nВыбрано: 0",
                         parse_mode="HTML", reply_markup=kb)

async def bulk_disable_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    selected = context.user_data.get('bd_sel', set())
    if not selected:
        await safe_edit_text(q, context, "Ничего не выбрано.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='bulk_disable_start')]]))
        return
    for name in selected:
        block_client_ccd(name)
    _bulk_clear(context, 'bd')
    await safe_edit_text(q, context, f"⚠️ Отключено клиентов: {len(selected)}")

async def bulk_disable_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    _bulk_clear(context, 'bd')
    await safe_edit_text(q, context, "Массовое отключение отменено.")

# =====================================================================
#  OPENVPN — Update remote address
# =====================================================================
CLIENT_TEMPLATE_CANDIDATES = [
    "/etc/openvpn/client-template.txt",
    "/root/openvpn/client-template.txt"
]

def find_client_template_path() -> Optional[str]:
    for p in CLIENT_TEMPLATE_CANDIDATES:
        if os.path.exists(p): return p
    return None

def replace_remote_line_in_text(text: str, new_host: str, new_port: str) -> str:
    lines = []; replaced = False
    for line in text.splitlines():
        if line.strip().startswith("remote "):
            lines.append(f"remote {new_host} {new_port}"); replaced = True
        else:
            lines.append(line)
    if not replaced:
        lines.append(f"remote {new_host} {new_port}")
    return "\n".join(lines) + "\n"

OVPN_HISTORY_DIR = "/root/backups/ovpn_history"
OVPN_HISTORY_KEEP = 3


def _ovpn_history_copy(path: str) -> None:
    """Keep a copy of a key/template before it is rewritten.

    Copies used to sit next to the keys in /root as name.ovpn.bak_TS — one
    more per key on every remote change, never cleaned up. Now they go to
    /root/backups/ovpn_history and only the last few per file are kept."""
    os.makedirs(OVPN_HISTORY_DIR, exist_ok=True)
    base = os.path.basename(path)
    ts = datetime.now(timezone.utc).replace(tzinfo=None).strftime("%Y%m%d%H%M%S")
    shutil.copy2(path, os.path.join(OVPN_HISTORY_DIR, f"{base}.bak_{ts}"))
    old = sorted(glob.glob(os.path.join(OVPN_HISTORY_DIR, glob.escape(base) + ".bak_*")))
    for p in old[:-OVPN_HISTORY_KEEP]:
        try:
            os.remove(p)
        except OSError:
            pass


def update_template_and_ovpn(new_host: str, new_port: str) -> Dict[str, int]:
    stats = {"template_updated": 0, "ovpn_updated": 0, "errors": 0}
    tpl = find_client_template_path()
    if tpl:
        try:
            with open(tpl, "r") as f: old = f.read()
            new = replace_remote_line_in_text(old, new_host, new_port)
            if new != old:
                _ovpn_history_copy(tpl)
                with open(tpl, "w") as f: f.write(new)
                stats["template_updated"] = 1
        except Exception as e:
            print(f"[update_remote] template error: {e}"); stats["errors"] += 1
    else:
        print("[update_remote] template not found")
    for f in get_ovpn_files():
        path = os.path.join(KEYS_DIR, f)
        try:
            with open(path, "r") as fr: oldc = fr.read()
            newc = replace_remote_line_in_text(oldc, new_host, new_port)
            if newc != oldc:
                _ovpn_history_copy(path)
                with open(path, "w") as fw: fw.write(newc)
                stats["ovpn_updated"] += 1
        except Exception as e:
            print(f"[update_remote] file {f} error: {e}"); stats["errors"] += 1
    return stats

async def start_update_remote_dialog(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    tpl = find_client_template_path()
    tpl_info = tpl if tpl else "не найден"
    text = ("Введите новый remote в формате host:port\n"
            f"(Обнаруженный шаблон: {tpl_info})\nПример: vpn.example.com:1194")
    await safe_edit_text(q, context, text,
                         reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_update_remote")]]))
    context.user_data['await_remote_input'] = True

async def process_remote_input(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_remote_input'): return
    raw = update.message.text.strip()
    if ':' not in raw:
        await update.message.reply_text("Формат неверный. Нужно host:port. Пример: myvpn.com:1194"); return
    host, port = raw.split(':', 1)
    host, port = host.strip(), port.strip()
    if not host or not port.isdigit():
        await update.message.reply_text("Некорректные host или port."); return
    stats = update_template_and_ovpn(host, port)
    context.user_data.pop('await_remote_input', None)
    await update.message.reply_text(
        f"✅ Обновление завершено.\nШаблон: {stats['template_updated']}\n.ovpn изменено: {stats['ovpn_updated']}\nОшибок: {stats['errors']}"
    )

# =====================================================================
#  OPENVPN — Generate .ovpn
# =====================================================================
def extract_pem_cert(cert_path: str) -> str:
    with open(cert_path, "r") as f:
        lines = f.read().splitlines()
    in_pem = False
    out = []
    for line in lines:
        if "-----BEGIN CERTIFICATE-----" in line:
            in_pem = True
        if in_pem:
            out.append(line)
        if "-----END CERTIFICATE-----" in line:
            break
    return "\n".join(out).strip()

def generate_ovpn_for_client(
    client_name,
    output_dir=KEYS_DIR,
    template_path=f"{OPENVPN_DIR}/client-template.txt",
    ca_path=f"{EASYRSA_DIR}/pki/ca.crt",
    cert_path=None,
    key_path=None,
    tls_crypt_path=f"{OPENVPN_DIR}/tls-crypt.key",
    tls_auth_path=f"{OPENVPN_DIR}/tls-auth.key",
    server_conf_path=f"{OPENVPN_DIR}/server.conf"
):
    if cert_path is None:
        cert_path = f"{EASYRSA_DIR}/pki/issued/{client_name}.crt"
    if key_path is None:
        key_path = f"{EASYRSA_DIR}/pki/private/{client_name}.key"
    ovpn_file = os.path.join(output_dir, f"{client_name}.ovpn")
    TLS_SIG = None
    if os.path.exists(server_conf_path):
        with open(server_conf_path, "r") as f:
            conf = f.read()
            if "tls-crypt" in conf: TLS_SIG = 1
            elif "tls-auth" in conf: TLS_SIG = 2
    with open(template_path, "r") as f:
        template_content = f.read().rstrip()
    with open(ca_path, "r") as f:
        ca_content = f.read().strip()
    cert_content = extract_pem_cert(cert_path)
    with open(key_path, "r") as f:
        key_content = f.read().strip()
    content = (template_content + "\n"
               "<ca>\n" + ca_content + "\n</ca>\n"
               "<cert>\n" + cert_content + "\n</cert>\n"
               "<key>\n" + key_content + "\n</key>\n")
    if TLS_SIG == 1 and os.path.exists(tls_crypt_path):
        with open(tls_crypt_path, "r") as f:
            tls_crypt_content = f.read().strip()
        content += "<tls-crypt>\n" + tls_crypt_content + "\n</tls-crypt>\n"
    elif TLS_SIG == 2 and os.path.exists(tls_auth_path):
        content += "key-direction 1\n"
        with open(tls_auth_path, "r") as f:
            tls_auth_content = f.read().strip()
        content += "<tls-auth>\n" + tls_auth_content + "\n</tls-auth>\n"
    with open(ovpn_file, "w") as f:
        f.write(content)
    return ovpn_file

# =====================================================================
#  OPENVPN — Create key (multi-create)
# =====================================================================
async def create_key_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if context.user_data.get('await_key_name'):
        key_name = update.message.text.strip()
        if not key_name:
            await update.message.reply_text("Имя пустое. Введите имя:")
            return
        # The name ends up in file paths and in easyrsa shell commands, so a
        # space, slash or ; would break things or run something unintended.
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,59}", key_name):
            await update.message.reply_text(
                "Имя может содержать только латинские буквы, цифры, _ . - "
                "(без пробелов, до 60 знаков). Введите другое имя:")
            return
        ovpn_file = os.path.join(KEYS_DIR, f"{key_name}.ovpn")
        if os.path.exists(ovpn_file):
            await update.message.reply_text("Такой клиент существует, введите другое имя.")
            return
        context.user_data['new_key_name'] = key_name
        context.user_data['await_key_name'] = False
        context.user_data['await_key_expiry'] = True
        await update.message.reply_text("Введите логический срок (дней, по умолчанию 30):")
        return

    if context.user_data.get('await_key_expiry'):
        try:
            days = int(update.message.text.strip())
            if days < 1: raise ValueError
        except:
            days = 30
        context.user_data['new_key_expiry'] = days
        context.user_data['await_key_expiry'] = False
        context.user_data['await_key_quantity'] = True
        await update.message.reply_text("Введите количество ключей (по умолчанию 1):")
        return

    if context.user_data.get('await_key_quantity'):
        try:
            qty = int(update.message.text.strip())
            if qty < 1: raise ValueError
        except:
            qty = 1
        if qty > 100:
            await update.message.reply_text("Слишком много. Максимум 100. Введите снова:")
            return
        base = context.user_data.get('new_key_name')
        days = context.user_data.get('new_key_expiry', 30)

        if qty == 1:
            names = [base]
        else:
            names = [base] + [f"{base}{i}" for i in range(2, qty + 1)]

        collisions = [n for n in names if os.path.exists(os.path.join(KEYS_DIR, f"{n}.ovpn"))]
        if collisions:
            await update.message.reply_text(
                "Конфликт имён (существуют): " + ", ".join(collisions) +
                "\nВведите другое базовое имя /start → Создать ключ"
            )
            # Only this flow's keys — clear() also wiped unrelated state (running jobs, retry lists).
            for _k in ('await_key_name', 'await_key_expiry', 'await_key_quantity', 'new_key_name', 'new_key_expiry'):
                context.user_data.pop(_k, None)
            return

        created = []
        errors = []
        for n in names:
            try:
                subprocess.run(
                    f"EASYRSA_CERT_EXPIRE=3650 {EASYRSA_DIR}/easyrsa --batch build-client-full {n} nopass",
                    shell=True, check=True, cwd=EASYRSA_DIR
                )
                ovpn_path = generate_ovpn_for_client(n)
                iso = set_client_expiry_days_from_now(n, days)
                created.append((n, ovpn_path, iso))
            except subprocess.CalledProcessError as e:
                errors.append(f"{n}: {e}")
            except Exception as e:
                errors.append(f"{n}: {e}")

        if created:
            await update.message.reply_text(
                f"Создано ключей: {len(created)} (срок ~{days} дн)", parse_mode="HTML"
            )
            for (n, path, iso) in created:
                try:
                    await update.message.reply_text(f"{n}: до {iso}\n{path}")
                    with open(path, "rb") as f:
                        await context.bot.send_document(
                            chat_id=update.effective_chat.id,
                            document=InputFile(f),
                            filename=f"{n}.ovpn"
                        )
                except Exception as e:
                    await update.message.reply_text(f"Ошибка отправки {n}: {e}")
        if errors:
            err_txt = "\n".join(errors[:10])
            if len(errors) > 10: err_txt += f"\n... ещё {len(errors)-10}"
            await update.message.reply_text(f"Ошибки:\n{err_txt}")

        # Only this flow's keys — clear() also wiped unrelated state (running jobs, retry lists).
        for _k in ('await_key_name', 'await_key_expiry', 'await_key_quantity', 'new_key_name', 'new_key_expiry'):
            context.user_data.pop(_k, None)
        return

# =====================================================================
#  OPENVPN — Renew key (logical expiry)
# =====================================================================
async def renew_key_request(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.from_user.id != ADMIN_ID:
        await q.answer("Нет доступа", show_alert=True); return
    await q.answer()
    rows = gather_key_metadata()
    if not rows:
        await safe_edit_text(q, context, "Нет ключей."); return
    url = create_keys_detailed_page()
    if not url:
        await safe_edit_text(q, context, "Ошибка Telegraph."); return
    order = [r["name"] for r in rows]
    context.user_data['renew_keys_order'] = order
    context.user_data['await_renew_number'] = True
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_renew")]])
    text = ("<b>Установить новый логический срок</b>\n"
            "Открой список и введи НОМЕР клиента:\n"
            f"<a href=\"{url}\">Список (Telegraph)</a>\n\nПример: 5")
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=kb)

async def process_renew_number(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_renew_number'): return
    text = update.message.text.strip()
    if not re.fullmatch(r"\d+", text):
        await update.message.reply_text("Нужно ввести один номер клиента.",
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_renew")]]))
        return
    idx = int(text)
    order: List[str] = context.user_data.get('renew_keys_order', [])
    if not order:
        await update.message.reply_text("Список потерян. Начните заново.")
        context.user_data.pop('await_renew_number', None); return
    if idx < 1 or idx > len(order):
        await update.message.reply_text(f"Номер вне диапазона 1..{len(order)}.",
                                        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="cancel_renew")]]))
        return
    key_name = order[idx - 1]
    context.user_data['renew_key_name'] = key_name
    context.user_data['await_renew_number'] = False
    context.user_data['await_renew_expiry'] = True
    await update.message.reply_text(f"Введите НОВЫЙ срок (дней) для {key_name}:")

async def renew_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    for k in ['await_renew_number', 'await_renew_expiry', 'renew_keys_order', 'renew_key_name']:
        context.user_data.pop(k, None)
    await safe_edit_text(q, context, "Продление отменено.")

async def renew_key_select_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.from_user.id != ADMIN_ID:
        await q.answer("Нет доступа", show_alert=True); return
    await q.answer()
    data = q.data
    key_name = data.split('_', 1)[1]
    context.user_data['renew_key_name'] = key_name
    context.user_data['await_renew_expiry'] = True
    await safe_edit_text(q, context, f"Введите НОВЫЙ срок (дней) для {key_name}:")

async def renew_key_expiry_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_renew_expiry'): return
    key_name = context.user_data['renew_key_name']
    try:
        days = int(update.message.text.strip())
        if days < 1: raise ValueError
    except Exception:
        await update.message.reply_text("Некорректное число дней."); return
    iso = set_client_expiry_days_from_now(key_name, days)
    await update.message.reply_text(f"Логический срок для {key_name} установлен до: {iso} (~{days} дн). Клиент разблокирован.")
    # Only this flow's keys — clear() also wiped unrelated state (running jobs, retry lists).
    for _k in ('await_renew_number', 'await_renew_expiry', 'renew_keys_order', 'renew_key_name'):
        context.user_data.pop(_k, None)

# =====================================================================
#  OPENVPN — Log, Traffic, Status parsing
# =====================================================================
def get_status_log_tail(n=40):
    try:
        with open(STATUS_LOG, "r") as f:
            lines = f.readlines()
        return "".join(lines[-n:])
    except Exception as e:
        return f"Ошибка чтения status.log: {e}"

def _format_status_table() -> str:
    """Parse status.log routing table and format into aligned columns."""
    try:
        with open(STATUS_LOG, "r") as f:
            lines = f.readlines()
    except Exception:
        return ""
    rows = []
    in_routing = False
    for line in lines:
        line = line.strip()
        if line.startswith("ROUTING TABLE"):
            in_routing = True
            continue
        if line.startswith("GLOBAL STATS"):
            break
        if in_routing and "," in line and not line.startswith("Virtual"):
            parts = line.split(",")
            if len(parts) >= 4:
                vpn_ip = parts[0]          # 10.9.0.20
                name = parts[1]            # gowher-10
                real_addr = parts[2]       # 15.175.114.180:53020
                real_ip = real_addr.rsplit(":", 1)[0] if ":" in real_addr else real_addr
                dt = parts[3].strip()      # 2026-09-22 16:27:48
                # Shorten: drop year, drop seconds → "09-22 16:27"
                short_dt = dt[5:16] if len(dt) >= 16 else dt
                rows.append((vpn_ip, name, real_ip, short_dt))
    # Add PPTP routers
    routers = load_routers()
    pptp_clients = load_pptp_clients()
    for cn, r in routers.items():
        if r.get("vpn_type") == "pptp":
            vpn_ip = pptp_clients.get(cn, "—")
            real_ip = r.get("current_ip", "—")
            rows.append((vpn_ip, cn + " [P]", real_ip, "PPTP"))
    if not rows:
        return ""
    # Sort by name
    rows.sort(key=lambda r: _natural_key(r[1]))
    # Column widths
    W_IP = 12
    W_NAME = max(len(r[1]) for r in rows) + 1
    W_REAL = 16
    out = []
    for vpn_ip, name, real_ip, dt in rows:
        out.append(f"{vpn_ip:<{W_IP}}{name:<{W_NAME}}{real_ip:<{W_REAL}}{dt}")
    return "\n".join(out)

def _html_escape(s: str) -> str:
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))

def _count_clients_by_ip() -> str:
    """Parse status.log routing table and count clients per real IP."""
    try:
        with open(STATUS_LOG, "r") as f:
            lines = f.readlines()
    except Exception:
        return ""
    ip_counts: Dict[str, int] = {}
    in_routing = False
    for line in lines:
        line = line.strip()
        if line.startswith("ROUTING TABLE"):
            in_routing = True
            continue
        if line.startswith("GLOBAL STATS"):
            break
        if in_routing and "," in line and not line.startswith("Virtual"):
            parts = line.split(",")
            if len(parts) >= 3:
                real_addr = parts[2]  # IP:PORT
                real_ip = real_addr.rsplit(":", 1)[0] if ":" in real_addr else real_addr
                ip_counts[real_ip] = ip_counts.get(real_ip, 0) + 1
    # Add PPTP clients by their current_ip
    routers = load_routers()
    for cn, r in routers.items():
        if r.get("vpn_type") == "pptp" and r.get("current_ip"):
            cip = r["current_ip"]
            ip_counts[cip] = ip_counts.get(cip, 0) + 1

    if not ip_counts:
        return ""
    total = sum(ip_counts.values())
    sorted_ips = sorted(ip_counts.items(), key=lambda x: -x[1])
    # Count PPTP separately for label
    pptp_count = sum(1 for r in routers.values() if r.get("vpn_type") == "pptp")
    pptp_with_ip = sum(1 for r in routers.values() if r.get("vpn_type") == "pptp" and r.get("current_ip"))
    pptp_no_ip = pptp_count - pptp_with_ip
    header = f"\n📊 Клиентов по IP (всего {total}"
    if pptp_no_ip:
        header += f" + {pptp_no_ip} PPTP без IP"
    header += "):"
    lines_out = [header]
    for ip, cnt in sorted_ips:
        lines_out.append(f"  {ip} — {cnt}")
    return "\n".join(lines_out)

async def log_request(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    table = _format_status_table()
    ip_summary = _count_clients_by_ip()
    if table:
        safe = _html_escape(table)
        text = f"<b>status.log:</b>\n<pre>{safe}</pre>\n{_html_escape(ip_summary)}"
    else:
        log_text = get_status_log_tail()
        safe = _html_escape(log_text)
        text = f"<b>status.log (хвост):</b>\n<pre>{safe}</pre>\n{_html_escape(ip_summary)}"
    msgs = split_message(text)
    _back_sys = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_system')]])
    await safe_edit_text(q, context, msgs[0], parse_mode="HTML",
        reply_markup=(_back_sys if len(msgs) == 1 else None))
    for i, m in enumerate(msgs[1:]):
        rm = _back_sys if i == len(msgs) - 2 else None
        await context.bot.send_message(chat_id=q.message.chat_id, text=m, parse_mode="HTML", reply_markup=rm)

def load_traffic_db():
    global traffic_usage
    try:
        if os.path.exists(TRAFFIC_DB_PATH):
            with open(TRAFFIC_DB_PATH, "r") as f:
                raw = json.load(f)
            migrated = {}
            for k, v in raw.items():
                if isinstance(v, dict):
                    migrated[k] = {'rx': int(v.get('rx', 0)), 'tx': int(v.get('tx', 0))}
            traffic_usage = migrated
        else:
            traffic_usage = {}
    except Exception as e:
        print(f"[traffic] load error: {e}")
        traffic_usage = {}

def save_traffic_db(force=False):
    global _last_traffic_save_time
    now = time.time()
    if not force and now - _last_traffic_save_time < TRAFFIC_SAVE_INTERVAL: return
    try:
        tmp = TRAFFIC_DB_PATH + ".tmp"
        with open(tmp, "w") as f: json.dump(traffic_usage, f)
        os.replace(tmp, TRAFFIC_DB_PATH)
        _last_traffic_save_time = now
    except Exception as e:
        print(f"[traffic] save error: {e}")

def update_traffic_from_status(clients):
    global traffic_usage, _last_session_state
    changed = False
    for c in clients:
        name = c['name']
        try:
            recv = int(c.get('bytes_recv', 0))
            sent = int(c.get('bytes_sent', 0))
        except:
            continue
        connected_since = c.get('connected_since', '')
        prev = _last_session_state.get(name)
        if name not in traffic_usage:
            traffic_usage[name] = {'rx': 0, 'tx': 0}
        if prev is None or prev['connected_since'] != connected_since:
            _last_session_state[name] = {'connected_since': connected_since, 'rx': recv, 'tx': sent}
            continue
        delta_rx = recv - prev['rx']; delta_tx = sent - prev['tx']
        if delta_rx > 0:
            traffic_usage[name]['rx'] += delta_rx; prev['rx'] = recv; changed = True
        else:
            prev['rx'] = recv
        if delta_tx > 0:
            traffic_usage[name]['tx'] += delta_tx; prev['tx'] = sent; changed = True
        else:
            prev['tx'] = sent
    if changed: save_traffic_db()

def clear_traffic_stats():
    global traffic_usage, _last_session_state
    try:
        if os.path.exists(TRAFFIC_DB_PATH):
            ts = datetime.now(timezone.utc).replace(tzinfo=None).strftime("%Y%m%d_%H%M%S")
            subprocess.run(f"cp {TRAFFIC_DB_PATH} {TRAFFIC_DB_PATH}.bak_{ts}", shell=True)
    except: pass
    traffic_usage = {}; _last_session_state = {}
    save_traffic_db(force=True)

# ── Traffic daily snapshots ──────────────────────────────────────────
def _ensure_traffic_history_dir():
    os.makedirs(TRAFFIC_HISTORY_DIR, exist_ok=True)

def save_traffic_snapshot():
    """Save current traffic_usage as daily snapshot and reset counters."""
    _ensure_traffic_history_dir()
    today = datetime.now().strftime("%Y-%m-%d")
    snap = {}
    for name, val in traffic_usage.items():
        total = val['rx'] + val['tx']
        if total > 0:
            snap[name] = {'rx': val['rx'], 'tx': val['tx']}
    snap_path = os.path.join(TRAFFIC_HISTORY_DIR, f"{today}.json")
    try:
        with open(snap_path, "w") as f:
            json.dump(snap, f)
    except Exception as e:
        print(f"[traffic_snap] save error: {e}")
    # cleanup old snapshots (>7 days)
    _cleanup_traffic_snapshots()

def _cleanup_traffic_snapshots():
    _ensure_traffic_history_dir()
    cutoff = datetime.now() - timedelta(days=7)
    for fn in os.listdir(TRAFFIC_HISTORY_DIR):
        if not fn.endswith(".json"):
            continue
        try:
            dt = datetime.strptime(fn.replace(".json", ""), "%Y-%m-%d")
            if dt < cutoff:
                os.remove(os.path.join(TRAFFIC_HISTORY_DIR, fn))
        except:
            pass

def list_traffic_snapshots() -> list:
    """Return sorted list of available snapshot dates."""
    _ensure_traffic_history_dir()
    dates = []
    for fn in os.listdir(TRAFFIC_HISTORY_DIR):
        if fn.endswith(".json"):
            dates.append(fn.replace(".json", ""))
    return sorted(dates, reverse=True)

def load_traffic_snapshot(date_str: str) -> dict:
    path = os.path.join(TRAFFIC_HISTORY_DIR, f"{date_str}.json")
    try:
        with open(path, "r") as f:
            return json.load(f)
    except:
        return {}

def build_snapshot_report(date_str: str) -> str:
    snap = load_traffic_snapshot(date_str)
    if not snap:
        return f"<b>Трафик за {date_str}:</b>\nНет данных."
    grand_total = sum(v['rx'] + v['tx'] for v in snap.values())
    if grand_total == 0:
        return f"<b>Трафик за {date_str}:</b>\nНет данных."
    # check if snapshot has front-server info
    has_fronts = any(v.get('front') for v in snap.values())
    max_name = max(len(n) for n in snap.keys())
    max_name = max(max_name, 6)
    gost = load_gost_servers()
    lines = [f"<b>Трафик за {date_str}:</b>", "<pre>"]
    if has_fronts:
        groups: Dict[str, list] = {}
        for name, val in snap.items():
            total = val['rx'] + val['tx']
            fip = val.get('front', 'unknown')
            groups.setdefault(fip, []).append((name, total))
        group_order = sorted(groups.keys(), key=lambda k: sum(b for _, b in groups[k]), reverse=True)
        for fip in group_order:
            clients = sorted(groups[fip], key=lambda x: x[1], reverse=True)
            group_total = sum(b for _, b in clients)
            srv_label = gost.get(fip, {}).get('label', '')
            if srv_label:
                lines.append(f"── {fip} ({srv_label}) ──")
            elif fip == "unknown":
                lines.append("── оффлайн / без фронта ──")
            else:
                lines.append(f"── {fip} ──")
            for name, total in clients:
                pct = (total / grand_total * 100) if grand_total > 0 else 0
                lines.append(f"  {name:<{max_name}} {_format_size(total)} {pct:4.1f}%")
            gt_gb = group_total / 1024 / 1024 / 1024
            lines.append(f"  {'Итого':<{max_name}} {gt_gb:6.2f} GB")
            lines.append("")
    else:
        # old format without front info
        items = sorted(snap.items(), key=lambda x: x[1]['rx'] + x[1]['tx'], reverse=True)
        for name, val in items:
            total = val['rx'] + val['tx']
            pct = (total / grand_total * 100) if grand_total > 0 else 0
            lines.append(f"{name:<{max_name}}  {_format_size(total)}  {pct:4.1f}%")
    lines.append("═" * (max_name + 22))
    gt_gb = grand_total / 1024 / 1024 / 1024
    lines.append(f"{'ВСЕГО':<{max_name + 2}} {gt_gb:6.2f} GB")
    lines.append("</pre>")
    return "\n".join(lines)

def check_midnight_snapshot():
    """Called from monitoring loop. Saves snapshot + resets at midnight."""
    global _traffic_midnight_saved, traffic_usage, _last_session_state
    now = datetime.now()
    if now.hour == 0 and now.minute < 2:
        if not _traffic_midnight_saved:
            # save yesterday's date
            yesterday = (now - timedelta(days=1)).strftime("%Y-%m-%d")
            snap_path = os.path.join(TRAFFIC_HISTORY_DIR, f"{yesterday}.json")
            _ensure_traffic_history_dir()
            front_ips = get_client_front_ips()
            snap = {}
            for name, val in traffic_usage.items():
                total = val['rx'] + val['tx']
                if total > 0:
                    snap[name] = {'rx': val['rx'], 'tx': val['tx'], 'front': front_ips.get(name, 'unknown')}
            try:
                with open(snap_path, "w") as f:
                    json.dump(snap, f)
            except Exception as e:
                print(f"[midnight_snap] {e}")
            _cleanup_traffic_snapshots()
            # save cumulative bytes for active alerts before reset
            update_alert_base_on_midnight()
            # reset daily counters
            traffic_usage = {}
            _last_session_state = {}
            save_traffic_db(force=True)
            _traffic_midnight_saved = True
    else:
        _traffic_midnight_saved = False

# ── Traffic alerts (per front-server) ────────────────────────────────
def load_traffic_alerts() -> dict:
    """Load alert configs: {server_ip: {limit_tb, cumulative_bytes, notified_75, notified_90, notified_100, active}}"""
    try:
        with open(TRAFFIC_ALERT_PATH, "r") as f:
            return json.load(f)
    except:
        return {}

def save_traffic_alerts(alerts: dict):
    try:
        tmp = TRAFFIC_ALERT_PATH + ".tmp"
        with open(tmp, "w") as f:
            json.dump(alerts, f, indent=2)
        os.replace(tmp, TRAFFIC_ALERT_PATH)
    except Exception as e:
        print(f"[traffic_alert] save error: {e}")

def get_front_server_traffic() -> Dict[str, int]:
    """Calculate total bytes per front-server IP from current traffic + client front IPs."""
    front_ips = get_client_front_ips()
    server_totals: Dict[str, int] = {}
    for cn, val in traffic_usage.items():
        total = val['rx'] + val['tx']
        fip = front_ips.get(cn, "unknown")
        server_totals[fip] = server_totals.get(fip, 0) + total
    return server_totals

async def check_traffic_alerts(bot):
    """Check if any alert thresholds crossed. Called from monitoring loop."""
    alerts = load_traffic_alerts()
    if not alerts:
        return
    front_traffic = get_front_server_traffic()
    changed = False
    for srv_ip, cfg in alerts.items():
        if not cfg.get('active', False):
            continue
        # update cumulative bytes from daily traffic
        current_daily = front_traffic.get(srv_ip, 0)
        # cumulative = saved_base + current daily
        cum = cfg.get('base_bytes', 0) + current_daily
        limit_bytes = cfg.get('limit_tb', 1) * 1024 * 1024 * 1024 * 1024  # TB → bytes
        if limit_bytes <= 0:
            continue
        pct = cum / limit_bytes * 100
        cum_gb = cum / 1024 / 1024 / 1024
        limit_tb = cfg.get('limit_tb', 1)
        if pct >= 100 and not cfg.get('notified_100'):
            await bot.send_message(ADMIN_ID,
                f"🚨 <b>ЛИМИТ ТРАФИКА!</b>\n"
                f"Сервер: <code>{srv_ip}</code>\n"
                f"Использовано: {cum_gb:.1f} GB / {limit_tb} TB ({pct:.0f}%)",
                parse_mode="HTML")
            cfg['notified_100'] = True; changed = True
        elif pct >= 90 and not cfg.get('notified_90'):
            await bot.send_message(ADMIN_ID,
                f"⚠️ <b>Трафик 90%!</b>\n"
                f"Сервер: <code>{srv_ip}</code>\n"
                f"Использовано: {cum_gb:.1f} GB / {limit_tb} TB ({pct:.0f}%)",
                parse_mode="HTML")
            cfg['notified_90'] = True; changed = True
        elif pct >= 75 and not cfg.get('notified_75'):
            await bot.send_message(ADMIN_ID,
                f"📊 <b>Трафик 75%!</b>\n"
                f"Сервер: <code>{srv_ip}</code>\n"
                f"Использовано: {cum_gb:.1f} GB / {limit_tb} TB ({pct:.0f}%)",
                parse_mode="HTML")
            cfg['notified_75'] = True; changed = True
    if changed:
        save_traffic_alerts(alerts)

def update_alert_base_on_midnight():
    """Before midnight reset, save current daily traffic into alert base_bytes."""
    alerts = load_traffic_alerts()
    if not alerts:
        return
    front_traffic = get_front_server_traffic()
    changed = False
    for srv_ip, cfg in alerts.items():
        if not cfg.get('active', False):
            continue
        daily = front_traffic.get(srv_ip, 0)
        cfg['base_bytes'] = cfg.get('base_bytes', 0) + daily
        changed = True
    if changed:
        save_traffic_alerts(alerts)

def _format_size(total_bytes):
    gb = total_bytes / 1024 / 1024 / 1024
    if gb >= 0.01:
        return f"{gb:6.2f} GB"
    return f"{total_bytes/1024/1024:6.1f} MB"

def build_traffic_report():
    if not traffic_usage:
        return "<b>Трафик:</b>\nНет данных."
    grand_total = sum(v['rx'] + v['tx'] for v in traffic_usage.values())
    if grand_total == 0:
        return "<b>Трафик:</b>\nНет данных."
    # group clients by front-server IP
    front_ips = get_client_front_ips()
    gost = load_gost_servers()
    groups: Dict[str, list] = {}  # {front_ip: [(name, bytes)]}
    for name, val in traffic_usage.items():
        total = val['rx'] + val['tx']
        fip = front_ips.get(name, "unknown")
        groups.setdefault(fip, []).append((name, total))
    # sort groups by total bytes desc
    group_order = sorted(groups.keys(), key=lambda k: sum(b for _, b in groups[k]), reverse=True)
    # max name length across all clients
    max_name = max(len(n) for n in traffic_usage.keys())
    max_name = max(max_name, 6)
    lines = ["<b>Использование трафика:</b>", "<pre>"]
    for fip in group_order:
        clients = sorted(groups[fip], key=lambda x: x[1], reverse=True)
        group_total = sum(b for _, b in clients)
        # server header
        srv_label = gost.get(fip, {}).get('label', '')
        # get ISP tag from ip pool
        pool = load_ip_pool()
        ip_isp = {e["ip"]: e.get("isp", "all") for e in pool}
        isp_tag = ip_isp.get(fip, "all")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp_tag, "🌐")
        if srv_label:
            header = f"── {isp_icon} {fip} ({srv_label}) ──"
        elif fip == "unknown":
            header = "── оффлайн / без фронта ──"
        else:
            header = f"── {fip} ──"
        lines.append(header)
        for name, total in clients:
            pct = (total / grand_total * 100) if grand_total > 0 else 0
            lines.append(f"  {name:<{max_name}} {_format_size(total)} {pct:4.1f}%")
        gt_gb = group_total / 1024 / 1024 / 1024
        lines.append(f"  {'Итого':<{max_name}} {gt_gb:6.2f} GB")
        lines.append("")
    # grand total
    lines.append("═" * (max_name + 22))
    gt_gb = grand_total / 1024 / 1024 / 1024
    lines.append(f"{'ВСЕГО':<{max_name + 2}} {gt_gb:6.2f} GB")
    lines.append("</pre>")
    return "\n".join(lines)

def parse_openvpn_status(status_path=STATUS_LOG):
    clients = []; online_names = set(); tunnel_ips = {}
    try:
        with open(status_path, "r") as f:
            lines = f.readlines()
        client_list_section = False
        routing_table_section = False
        for line in lines:
            line_s = line.strip()
            if line_s.startswith("OpenVPN CLIENT LIST"):
                client_list_section = True; continue
            if client_list_section and line_s.startswith("Common Name,Real Address"):
                continue
            if client_list_section and not line_s:
                client_list_section = False; continue
            if client_list_section and "," in line_s:
                parts = line_s.split(",")
                if len(parts) >= 5:
                    clients.append({
                        "name": parts[0],
                        "ip": parts[1].split(":")[0],
                        "port": parts[1].split(":")[1] if ":" in parts[1] else "",
                        "bytes_recv": parts[2],
                        "bytes_sent": parts[3],
                        "connected_since": parts[4],
                    })
            if line_s.startswith("ROUTING TABLE"):
                routing_table_section = True; continue
            if routing_table_section and line_s.startswith("Virtual Address,Common Name"):
                continue
            if routing_table_section and not line_s:
                routing_table_section = False; continue
            if routing_table_section and "," in line_s:
                parts = line_s.split(",")
                if len(parts) >= 2:
                    tunnel_ips[parts[1]] = parts[0]
                    online_names.add(parts[1])
    except Exception as e:
        print(f"[parse_openvpn_status] {e}")
    return clients, online_names, tunnel_ips

# =====================================================================
#  OPENVPN — Monitoring loop
# =====================================================================
async def check_new_connections(app: Application):
    import asyncio
    global clients_last_online, last_alert_time
    if not hasattr(check_new_connections, "_last_enforce"):
        check_new_connections._last_enforce = 0
    if not hasattr(check_new_connections, "_last_alert_check"):
        check_new_connections._last_alert_check = 0
    while True:
        try:
            clients, online_names, tunnel_ips = parse_openvpn_status()
            update_traffic_from_status(clients)
            # midnight snapshot + daily reset
            check_midnight_snapshot()
            now_t = time.time()
            # traffic alerts check every 30 min
            if now_t - check_new_connections._last_alert_check > 1800:
                await check_traffic_alerts(app.bot)
                check_new_connections._last_alert_check = now_t
            if now_t - check_new_connections._last_enforce > ENFORCE_INTERVAL_SECONDS:
                enforce_client_expiries()
                check_and_notify_expiring(app.bot)
                check_new_connections._last_enforce = now_t
            # Count both OpenVPN and PPTP clients as online
            pptp_online = sum(1 for r in load_routers().values() if r.get("vpn_type") == "pptp")
            online_count = len(online_names) + pptp_online
            total_keys = len(get_ovpn_files())
            now = time.time()
            if not alert_enabled:
                pass
            elif online_count == 0 and total_keys > 0:
                if now - last_alert_time > ALERT_INTERVAL_SEC:
                    await app.bot.send_message(ADMIN_ID, "❌ Все клиенты оффлайн!", parse_mode="HTML")
                    last_alert_time = now
            elif 0 < online_count < MIN_ONLINE_ALERT:
                if now - last_alert_time > ALERT_INTERVAL_SEC:
                    await app.bot.send_message(ADMIN_ID, f"⚠️ Онлайн мало: {online_count}/{total_keys}", parse_mode="HTML")
                    last_alert_time = now
            else:
                if online_count >= MIN_ONLINE_ALERT:
                    last_alert_time = 0
            clients_last_online = set(online_names)
            await asyncio.sleep(10)
        except Exception as e:
            print(f"[monitor] {e}")
            await asyncio.sleep(10)

# =====================================================================
#  ALERT MENU
# =====================================================================

async def alert_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    status = "🔔 ON" if alert_enabled else "🔕 OFF"
    kb = [
        [InlineKeyboardButton("🔔 Включить", callback_data='alert_on'),
         InlineKeyboardButton("🔕 Выключить", callback_data='alert_off')],
        [InlineKeyboardButton("── Порог «мало онлайн» ──", callback_data='noop')],
        [InlineKeyboardButton("15", callback_data='alert_threshold:15'),
         InlineKeyboardButton("30", callback_data='alert_threshold:30'),
         InlineKeyboardButton("45", callback_data='alert_threshold:45'),
         InlineKeyboardButton("60", callback_data='alert_threshold:60')],
        [InlineKeyboardButton("✏️ Ввести вручную", callback_data='alert_custom')],
        [InlineKeyboardButton("🏠 В главное меню", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🚨 <b>Тревога блокировки</b>\n\n"
        f"Статус: <b>{status}</b>\n"
        f"Порог: <b>{MIN_ONLINE_ALERT}</b> клиентов\n"
        f"Интервал: каждые 10 сек\n\n"
        f"Если онлайн &lt; порога → уведомление.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  OPENVPN — Backup / Restore UI
# =====================================================================
def list_backups() -> List[str]:
    """Backups from /root/backups, plus older ones still lying in /root."""
    names = set()
    for d in (BACKUP_OUTPUT_DIR, "/root"):
        for p in glob.glob(os.path.join(d, "openvpn_full_backup_*.tar.gz")):
            names.add(os.path.basename(p))
    return sorted(names, reverse=True)

async def perform_backup_and_send(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    try:
        path = create_backup_in_root_excluding_archives()
        size = os.path.getsize(path)
        txt = f"✅ Бэкап создан: <code>{os.path.basename(path)}</code>\nРазмер: {size/1024/1024:.2f} MB"
        q = update.callback_query
        await safe_edit_text(q, context, txt, parse_mode="HTML", reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("📤 Отправить", callback_data=f"backup_send_{os.path.basename(path)}")],
            [InlineKeyboardButton("📦 Список", callback_data="backup_list")],
        ]))
    except Exception as e:
        await update.callback_query.edit_message_text(f"Ошибка бэкапа: {e}")

async def send_backup_file(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    fname = os.path.basename(fname)
    full = locate_backup(fname)
    if not full:
        await safe_edit_text(update.callback_query, context, "Файл не найден."); return
    with open(full, "rb") as f:
        await context.bot.send_document(chat_id=update.effective_chat.id, document=InputFile(f), filename=fname)
    await safe_edit_text(update.callback_query, context, "Отправлен.")

async def show_backup_list(update: Update, context: ContextTypes.DEFAULT_TYPE):
    bl = list_backups()
    if not bl:
        await safe_edit_text(update.callback_query, context, "Бэкапов нет."); return
    kb = [[InlineKeyboardButton(b, callback_data=f"backup_info_{b}")] for b in bl[:15]]
    await safe_edit_text(update.callback_query, context, "Список бэкапов:", reply_markup=InlineKeyboardMarkup(kb))

async def show_backup_info(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    fname = os.path.basename(fname)
    full = locate_backup(fname)
    if not full:
        await safe_edit_text(update.callback_query, context, "Файл не найден."); return
    staging = f"/tmp/info_{int(time.time())}"
    os.makedirs(staging, exist_ok=True)
    try:
        import tarfile
        # Only the manifest is needed here — no point unpacking the whole archive.
        with tarfile.open(full, "r:gz") as tar:
            try:
                tar.extract(MANIFEST_NAME, staging)
            except KeyError:
                pass
        manifest_path = os.path.join(staging, MANIFEST_NAME)
        if not os.path.exists(manifest_path):
            await safe_edit_text(update.callback_query, context, "manifest.json отсутствует."); return
        with open(manifest_path, "r") as f:
            m = json.load(f)
        clients = m.get("openvpn_pki", {}).get("clients", [])
        v_count = sum(1 for c in clients if c.get("status") == "V")
        r_count = sum(1 for c in clients if c.get("status") == "R")
        txt = (f"<b>{fname}</b>\nСоздан: {m.get('created_at')}\n"
               f"Файлов: {len(m.get('files', []))}\n"
               f"Клиентов V: {v_count} / R: {r_count}\nПоказать diff?")
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🧪 Diff", callback_data=f"restore_dry_{fname}")],
            [InlineKeyboardButton("📤 Отправить", callback_data=f"backup_send_{fname}")],
            [InlineKeyboardButton("🗑️ Удалить", callback_data=f"backup_delete_{fname}")],
        ])
        await safe_edit_text(update.callback_query, context, txt, parse_mode="HTML", reply_markup=kb)
    finally:
        shutil.rmtree(staging, ignore_errors=True)

async def restore_dry_run(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    backup_path = locate_backup(fname)
    if not backup_path:
        await safe_edit_text(update.callback_query, context,
                             f"Файл '{fname}' не найден.",
                             parse_mode="HTML")
        return
    try:
        report = apply_restore(backup_path, dry_run=True)
        diff = report["diff"]
        def lim(lst):
            return lst[:6] + [f"... ещё {len(lst)-6}"] if len(lst) > 6 else lst
        text = (f"<b>Diff {os.path.basename(backup_path)}</b>\n"
                f"Extra: {len(diff['extra'])}\n" + "\n".join(lim(diff['extra'])) + "\n\n"
                f"Missing: {len(diff['missing'])}\n" + "\n".join(lim(diff['missing'])) + "\n\n"
                f"Changed: {len(diff['changed'])}\n" + "\n".join(lim(diff['changed'])) + "\n\n"
                "Применить restore?")
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⚠️ Применить", callback_data=f"restore_apply_{fname}")],
            [InlineKeyboardButton("⬅️ Назад", callback_data=f"backup_info_{fname}")]
        ])
        await safe_edit_text(update.callback_query, context, text, parse_mode="HTML", reply_markup=kb)
    except Exception as e:
        await safe_edit_text(update.callback_query, context, f"Ошибка dry-run: {e}", parse_mode="HTML")

async def restore_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    backup_path = locate_backup(fname)
    if not backup_path:
        await safe_edit_text(update.callback_query, context,
                             f"Файл '{fname}' не найден.",
                             parse_mode="HTML")
        return
    try:
        report = apply_restore(backup_path, dry_run=False)
        diff = report["diff"]
        text = (f"<b>Restore:</b> {os.path.basename(backup_path)}\n"
                f"Удалено extra: {len(diff['extra'])}\n"
                f"Missing: {len(diff['missing'])}\n"
                f"Changed: {len(diff['changed'])}\n"
                f"CRL: {report.get('crl_action')}\n"
                f"iptables: {report.get('iptables_restore', 'skipped')}\n"
                f"OpenVPN restart: {report.get('service_restart')}")
        await safe_edit_text(update.callback_query, context, text, parse_mode="HTML")
    except Exception as e:
        tb = traceback.format_exc()
        await safe_edit_text(update.callback_query, context, f"Ошибка restore: {e}\n{tb[-400:]}", parse_mode="HTML")

async def backup_delete_prompt(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    fname = os.path.basename(fname)
    full = locate_backup(fname)
    if not full:
        await safe_edit_text(update.callback_query, context, "Файл не найден."); return
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ Да, удалить", callback_data=f"backup_delete_confirm_{fname}")],
        [InlineKeyboardButton("⬅️ Назад", callback_data=f"backup_info_{fname}")]
    ])
    await safe_edit_text(update.callback_query, context, f"Удалить бэкап <b>{fname}</b>?", parse_mode="HTML", reply_markup=kb)

async def backup_delete_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, fname: str):
    fname = os.path.basename(fname)
    full = locate_backup(fname)
    try:
        if full and fname.startswith("openvpn_full_backup_") and os.path.exists(full):
            os.remove(full)
            await safe_edit_text(update.callback_query, context, "🗑️ Бэкап удалён.")
            await show_backup_list(update, context)
        else:
            await safe_edit_text(update.callback_query, context, "Файл не найден.")
    except Exception as e:
        await safe_edit_text(update.callback_query, context, f"Ошибка удаления: {e}")

async def backup_hub(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("📦 Бэкап OpenVPN", callback_data="backup_create"),
         InlineKeyboardButton("💾 Бэкап RR", callback_data="rr_backup")],
        [InlineKeyboardButton("📋 Список бэкапов", callback_data="backup_list")],
        [InlineKeyboardButton("📤 Загрузить архив", callback_data="backup_upload_prompt")],
        [InlineKeyboardButton("🔄 Восстановить OpenVPN", callback_data="backup_list")],
        [InlineKeyboardButton("🔄 Восстановить RR", callback_data="rr_restore_prompt")],
        [InlineKeyboardButton("❌ Назад", callback_data="home")],
    ])
    await safe_edit_text(q, context, "📦 <b>Меню бэкапов</b>", parse_mode="HTML", reply_markup=kb)

# =====================================================================
#  REMOTE REFRESH — File helpers
# =====================================================================
_DOMAIN_RE = re.compile(
    r'^(?!-)[A-Za-z0-9-]{1,63}(?<!-)(\.[A-Za-z0-9-]{1,63})*\.[A-Za-z]{2,}$'
)

def is_valid_host(text: str) -> bool:
    """Return True if *text* is a valid IPv4 address OR a domain name."""
    text = text.strip()
    if not text or len(text) > 253:
        return False
    # IPv4
    parts = text.split(".")
    if len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts):
        return text not in ("0.0.0.0", "127.0.0.1")
    # Domain
    return bool(_DOMAIN_RE.match(text))

def rr_read_file(path: str, default: str = "") -> str:
    try:
        with open(path, "r", encoding="utf-8") as f:
            return f.read().strip()
    except OSError:
        return default

def rr_write_file(path: str, content: str) -> None:
    atomic_write(path, content)

def rr_write_sha256(path: str) -> None:
    try:
        with open(path, "rb") as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        rr_write_file(path + ".sha256", digest + "  " + os.path.basename(path) + "\n")
    except OSError as exc:
        logger.warning("sha256 write failed for %s: %s", path, exc)

def rr_get_hmac_key() -> bytes:
    """Read or generate the HMAC key. Returns raw bytes."""
    try:
        with open(RR_HMAC_KEY_FILE, "r") as f:
            key_hex = f.read().strip()
        if len(key_hex) >= 32:
            return bytes.fromhex(key_hex)
    except (OSError, ValueError):
        pass
    # Generate new key
    key_hex = os.urandom(32).hex()
    os.makedirs(os.path.dirname(RR_HMAC_KEY_FILE), exist_ok=True)
    with open(RR_HMAC_KEY_FILE, "w") as f:
        f.write(key_hex + "\n")
    os.chmod(RR_HMAC_KEY_FILE, 0o600)
    logger.info("Generated new HMAC key: %s", RR_HMAC_KEY_FILE)
    return bytes.fromhex(key_hex)

def rr_write_hmac(path: str) -> None:
    """Write HMAC-SHA256 signature for a file using the master key.
    Uses hex key string as HMAC key (same as openssl dgst -sha256 -hmac)."""
    try:
        key_hex = rr_get_hmac_key().hex()
        with open(path, "rb") as f:
            digest = _hmac_mod.new(key_hex.encode("ascii"), f.read(), hashlib.sha256).hexdigest()
        rr_write_file(path + ".hmac", digest + "\n")
    except OSError as exc:
        logger.warning("hmac write failed for %s: %s", path, exc)

def rr_read_flag(path: str) -> bool:
    return rr_read_file(path, "0").startswith("1")

def rr_write_flag(path: str, value: bool) -> None:
    rr_write_file(path, "1" if value else "0")

# =====================================================================
#  REMOTE REFRESH — Domain list helpers
# =====================================================================
RR_DOMAIN_RE = re.compile(r"^[A-Za-z0-9]([A-Za-z0-9-]*[A-Za-z0-9])?(\.[A-Za-z0-9]([A-Za-z0-9-]*[A-Za-z0-9])?)*$")

def rr_read_domains() -> list:
    raw = rr_read_file(RR_DOMAIN_LIST_FILE, "")
    domains = []
    for line in raw.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        domains.append(line)
    return domains

def rr_write_domains(domains: list) -> None:
    header = (
        "# domain_list.txt\n"
        "# One domain per line. Lines starting with '#' are ignored.\n"
    )
    content = header + "\n".join(domains) + "\n"
    rr_write_file(RR_DOMAIN_LIST_FILE, content)
    rr_write_sha256(RR_DOMAIN_LIST_FILE)

# =====================================================================
#  REMOTE REFRESH — History
# =====================================================================
def rr_append_history(entry: str) -> None:
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    line = f"[{ts}] {entry}\n"
    os.makedirs(os.path.dirname(RR_HISTORY_FILE) or ".", exist_ok=True)
    with open(RR_HISTORY_FILE, "a", encoding="utf-8") as f:
        f.write(line)

def rr_read_history(lines: int = 20) -> str:
    raw = rr_read_file(RR_HISTORY_FILE, "")
    if not raw:
        return "(no history yet)"
    all_lines = raw.splitlines()
    return "\n".join(all_lines[-lines:])

# =====================================================================
#  REMOTE REFRESH — Handlers (InlineKeyboard callbacks)
# =====================================================================
async def rr_current_ip(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    ip = rr_read_file(RR_IP_FILE, "(not set)")
    await safe_edit_text(q, context, f"<b>📡 Router IP:</b> <code>{ip}</code>", parse_mode="HTML")

async def rr_set_ip_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    current = rr_read_file(RR_IP_FILE, "(not set)")
    context.user_data['await_rr_ip'] = True
    await safe_edit_text(q, context,
        f"Текущий IP роутеров: <code>{current}</code>\nОтправьте новый IP или домен:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))

async def rr_set_ip_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_rr_ip'): return
    text = update.message.text.strip()
    if not is_valid_host(text):
        await update.message.reply_text("Неверный IP/домен. Повторите или отмена.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))
        return
    old_ip = rr_read_file(RR_IP_FILE, "")
    rr_write_file(RR_IP_FILE, text + "\n")
    targets = ["OVPN"]
    if auto_ip_state.get("pptp"):
        rr_write_file(RR_PPTP_IP_FILE, text + "\n")
        targets.append("PPTP")
    rr_append_history(f"IP changed: {old_ip} -> {text} ({'+'.join(targets)})")
    context.user_data.pop('await_rr_ip', None)
    await update.message.reply_text(f"✅ IP обновлён: <code>{text}</code> ({'+'.join(targets)})", parse_mode="HTML")

# =====================================================================
#  FORCE IP — принудительная смена IP на роутерах через SSH
# =====================================================================

async def force_ip_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    current = rr_read_file(RR_IP_FILE, "(не задан)")
    context.user_data['await_force_ip'] = True
    await safe_edit_text(q, context,
        f"🔄 <b>Принудительная смена IP</b>\n\n"
        f"Текущий IP в боте: <code>{current}</code>\n\n"
        f"Отправьте новый IP или домен.\n"
        f"<i>(текущий IP показан для справки, можно ввести любой)</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))

async def force_ip_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_force_ip'):
        return
    text = update.message.text.strip()
    if not is_valid_host(text):
        await update.message.reply_text("Неверный IP/домен. Повторите или отмена.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))
        return
    context.user_data.pop('await_force_ip', None)
    # Save new IP to both current_vpn_ip.txt and current_pptp_ip.txt
    old_ip = rr_read_file(RR_IP_FILE, "")
    rr_write_file(RR_IP_FILE, text + "\n")
    if auto_ip_state.get("pptp"):
        rr_write_file(RR_PPTP_IP_FILE, text + "\n")
    rr_append_history(f"FORCE: {old_ip} -> {text}")
    context.user_data['force_ip_new'] = text
    context.user_data['force_ip_old'] = old_ip
    context.user_data['force_ip_selected'] = set()
    # Show router selection
    routers = load_routers()
    if not routers:
        await update.message.reply_text(
            f"✅ IP обновлён: <code>{text}</code>\n"
            f"Список роутеров пуст — добавьте через SSH Роутеры.",
            parse_mode="HTML")
        return
    online = get_online_clients()
    cnt_online = sum(1 for cn in routers if cn in online)
    kb = [
        [InlineKeyboardButton(f"🌐 Все роутеры ({len(routers)})", callback_data='force_ip_all')],
        [InlineKeyboardButton("🖥 Один роутер", callback_data='force_ip_one')],
        [InlineKeyboardButton("☑️ Несколько", callback_data='force_ip_multi')],
        [InlineKeyboardButton("❌ Отмена (IP уже изменён)", callback_data='home')],
    ]
    await update.message.reply_text(
        f"✅ IP обновлён: <code>{old_ip}</code> → <code>{text}</code>\n\n"
        f"Онлайн роутеров: <b>{cnt_online}/{len(routers)}</b>\n\n"
        f"Выберите на какие роутеры принудительно применить новый IP:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def force_ip_select_one(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        kb.append([InlineKeyboardButton(f"{icon} {cn}", callback_data=f'force_ip_run:{cn}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='home')])
    await safe_edit_text(q, context, "🖥 Выберите роутер:", reply_markup=InlineKeyboardMarkup(kb))

async def force_ip_select_multi(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('force_ip_selected', set())
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        check = "✅" if cn in selected else "⬜"
        kb.append([InlineKeyboardButton(f"{check} {icon} {cn}", callback_data=f'force_ip_t:{cn}')])
    kb.append([InlineKeyboardButton("▶️ Применить", callback_data='force_ip_go')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='home')])
    await safe_edit_text(q, context,
        f"☑️ Выберите роутеры (выбрано: {len(selected)}):",
        reply_markup=InlineKeyboardMarkup(kb))

async def force_ip_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    selected = context.user_data.get('force_ip_selected', set())
    if cn in selected:
        selected.discard(cn)
    else:
        selected.add(cn)
    context.user_data['force_ip_selected'] = selected
    await force_ip_select_multi(update, context)

async def _force_ip_execute(msg, targets, new_ip: str):
    """SSH to routers, change IP for both OpenVPN and PPTP routers."""
    routers = load_routers()
    total = len(targets)
    results = []
    done = 0
    last_edit = 0
    for cn in targets:
        r = routers.get(cn)
        if not r:
            results.append((cn, False, "не найден", None))
            done += 1
            continue
        is_pptp = r.get("vpn_type") == "pptp"
        ip = get_router_ip(cn)
        if not ip:
            results.append((cn, False, "оффлайн (нет VPN IP)", is_pptp))
            done += 1
            continue

        if is_pptp:
            # PPTP: change vpnc_peer (Удалённый VPN-сервер) + restart
            cmd = (
                f'OLD=$(nvram get vpnc_peer 2>/dev/null | tr -d "\\r") ; '
                f'nvram set vpnc_peer="{new_ip}" ; '
                f'nvram commit ; '
                f'echo "OLD: $OLD" ; echo "NEW: {new_ip}" ; '
                f'sleep 1 ; /sbin/restart_vpn_client ; '
                f'echo "===DONE==="'
            )
            ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)
        else:
            # OpenVPN: sed the remote line in client.conf, restart
            # vpnc_peer is OpenVPN's primary remote on these builds — keep it
            # equal to the OpenVPN IP, whatever the PPTP toggle says.
            _peer_cmd = f'nvram set vpnc_peer="{new_ip}" ; '
            cmd = (
                f'CONF=/etc/openvpn/client/client.conf ; '
                f'STOR=/etc/storage/openvpn/client/client.conf ; '
                f'OLD=$(grep "^remote " $CONF | head -n1) ; '
                f'PORT=$(echo "$OLD" | awk \'{{print $3}}\') ; '
                f'[ -z "$PORT" ] && PORT=443 ; '
                # Update runtime config (immediate effect)
                f'LNUM=$(grep -n "^remote " $CONF | head -n1 | cut -d: -f1) ; '
                f'sed -i "${{LNUM}}s|^remote .*|remote {new_ip} $PORT|" $CONF ; '
                # Update storage config (survives reboot)
                f'if [ -f "$STOR" ]; then sed -i "s|^remote [^ ]* |remote {new_ip} |" $STOR ; fi ; '
                f'{_peer_cmd}'
                f'mtd_storage.sh save 2>/dev/null ; '
                f'NEW=$(grep "^remote " $CONF | head -n1) ; '
                f'echo "OLD: $OLD" ; echo "NEW: $NEW" ; '
                f'/sbin/restart_vpn_client ; '
                f'echo "===DONE==="'
            )
            ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)
        results.append((cn, ok, out, is_pptp))
        done += 1
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"🔄 Применяю IP... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    # Build report
    lines = [f"🔄 <b>Принудительная смена IP — отчёт</b>\nНовый IP: <code>{new_ip}</code>\n"]
    ok_count = 0
    for cn, ok, out, is_pptp in results:
        vpn_tag = " [PPTP]" if is_pptp else ""
        if ok:
            old_line = ""
            new_line = ""
            for ln in out.split('\n'):
                ln_s = ln.strip()
                if ln_s.startswith('OLD: '):
                    old_line = ln_s[5:]
                elif ln_s.startswith('NEW: '):
                    new_line = ln_s[5:]
            applied = new_ip in (new_line or out)
            if applied:
                lines.append(f"✅ <b>{cn}</b>{vpn_tag}: {new_line}")
                ok_count += 1
                # Save current IP in routers.json for PPTP stats
                if is_pptp:
                    _r = load_routers()
                    if cn in _r:
                        _r[cn]["current_ip"] = new_ip
                        save_routers(_r)
            else:
                lines.append(f"⚠️ <b>{cn}</b>{vpn_tag}: {new_line or out[-80:]}")
        else:
            lines.append(f"❌ <b>{cn}</b>{vpn_tag}: {escape(out[:80])}")
    lines.append(f"\nИтого: {ok_count}/{total} применено")
    return "\n".join(lines)

async def force_ip_exec_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    new_ip = context.user_data.get('force_ip_new', '')
    if not new_ip:
        await safe_edit_text(q, context, "Ошибка: IP не задан. Начните заново.")
        return
    routers = load_routers()
    targets = sorted(routers.keys(), key=_natural_key)
    if not targets:
        await safe_edit_text(q, context, "Список роутеров пуст.")
        return
    await safe_edit_text(q, context, f"🔄 Применяю IP на все роутеры...\n0/{len(targets)}")
    report = await _force_ip_execute(q.message, targets, new_ip)
    kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await q.message.edit_text(report, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def force_ip_exec_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    new_ip = context.user_data.get('force_ip_new', '')
    if not new_ip:
        await safe_edit_text(q, context, "Ошибка: IP не задан. Начните заново.")
        return
    await safe_edit_text(q, context, f"🔄 Применяю IP на <b>{cn}</b>...", parse_mode="HTML")
    report = await _force_ip_execute(q.message, [cn], new_ip)
    kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await q.message.edit_text(report, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def force_ip_exec_selected(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    new_ip = context.user_data.get('force_ip_new', '')
    selected = context.user_data.get('force_ip_selected', set())
    if not new_ip:
        await safe_edit_text(q, context, "Ошибка: IP не задан. Начните заново.")
        return
    if not selected:
        await safe_edit_text(q, context, "Ни один роутер не выбран.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='force_ip_multi')]]))
        return
    targets = sorted(selected, key=_natural_key)
    await safe_edit_text(q, context, f"🔄 Применяю IP на {len(targets)} роутеров...\n0/{len(targets)}")
    report = await _force_ip_execute(q.message, targets, new_ip)
    kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await q.message.edit_text(report, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  CHANGE PORT — Set new port for routers (via file, picked up by cron)
# =====================================================================
async def change_port_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    current_port = rr_read_file(RR_PORT_FILE, "(не задан)")
    port_scan = rr_read_flag(RR_PORT_SCAN_FLAG)
    scan_status = "🔴 выкл" if port_scan else "🟢 вкл"
    context.user_data['await_change_port'] = True
    await safe_edit_text(q, context,
        f"🔌 <b>Смена порта OpenVPN</b>\n\n"
        f"Текущий порт: <code>{current_port}</code>\n"
        f"Port Scan: {scan_status}\n\n"
        f"Введите новый порт (1-65535).\n"
        f"<i>Роутеры подхватят через крон (Port Scan должен быть вкл).</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))

async def change_port_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_change_port'):
        return
    text = update.message.text.strip()
    if not text.isdigit() or not (1 <= int(text) <= 65535):
        await update.message.reply_text("Неверный порт (1-65535). Повторите или отмена.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))
        return
    new_port = int(text)
    context.user_data.pop('await_change_port', None)
    old_port = rr_read_file(RR_PORT_FILE, "")
    rr_write_file(RR_PORT_FILE, str(new_port))
    rr_append_history(f"PORT: {old_port} -> {new_port}")
    port_scan = rr_read_flag(RR_PORT_SCAN_FLAG)
    if port_scan:
        hint = "⚠️ Port Scan выключен — роутеры не подхватят порт автоматически."
    else:
        hint = "✅ Port Scan включён — роутеры подхватят через крон (~5 мин)."
    kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await update.message.reply_text(
        f"🔌 Порт обновлён: <code>{old_port}</code> → <code>{new_port}</code>\n\n{hint}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def check_router_ports(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """SSH into all routers and show current port from NVRAM."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.")
        return
    online = get_online_clients()
    await safe_edit_text(q, context, f"🔌 Читаю порты... 0/{len(routers)}")
    results = []
    done = 0
    last_edit = 0
    total = len(routers)
    for cn in sorted(routers.keys(), key=_natural_key):
        r = routers[cn]
        if cn not in online:
            results.append((cn, False, None, True))
            done += 1
            continue
        ok, out = router_ssh_exec(cn, 'nvram get vpnc_ov_port')
        port_val = out.strip() if ok else None
        results.append((cn, ok, port_val, False))
        done += 1
        now_t = time.time()
        if total > 5 and (done % 5 == 0 or done == total) and now_t - last_edit >= 2:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await q.message.edit_text(
                    f"🔌 Читаю порты... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    # Group by port
    port_groups = {}
    offline_list = []
    err_list = []
    for cn, ok, port_val, is_offline in results:
        if is_offline and not ok:
            offline_list.append(cn)
        elif not ok:
            err_list.append(cn)
        else:
            port_groups.setdefault(port_val, []).append(cn)
    lines = ["🔌 <b>Порты роутеров</b>\n"]
    for port_val in sorted(port_groups.keys(), key=lambda x: int(x) if x and x.isdigit() else 0):
        cns = port_groups[port_val]
        lines.append(f"<b>Порт {port_val}:</b> ({len(cns)})")
        for cn in cns:
            icon = "🟢" if cn in online else "🔴"
            lines.append(f"  {icon} {cn}")
        lines.append("")
    if offline_list:
        lines.append(f"⚫ <b>Оффлайн:</b> ({len(offline_list)})")
        for cn in offline_list:
            lines.append(f"  🔴 {cn}")
    if err_list:
        lines.append(f"❌ <b>Ошибка:</b> {', '.join(err_list)}")
    kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await q.message.edit_text("\n".join(lines), parse_mode="HTML",
                              reply_markup=InlineKeyboardMarkup(kb))

def parse_beacon_log():
    """Parse nginx access log for beacon entries. Returns dict {id: {last data}}."""
    import re
    from urllib.parse import urlparse, parse_qs
    from datetime import datetime
    beacons = {}
    try:
        # Recent tail of the log. Right after the nightly logrotate the fresh
        # access.log is nearly empty, so prepend the rotated file as well —
        # otherwise every router looks "missing from the beacon" past midnight.
        lines = []
        for path in (RR_BEACON_LOG + ".1", RR_BEACON_LOG):
            try:
                with open(path, "r", errors="replace") as f:
                    lines.extend(f.readlines()[-30000:])
            except FileNotFoundError:
                pass
        for line in lines[-30000:]:
            if "/router/beacon.txt?" not in line:
                continue
            # Parse timestamp: [23/Aug/2026:19:30:00 +0500]
            ts_match = re.search(r'\[(\d{2}/\w{3}/\d{4}:\d{2}:\d{2}:\d{2})', line)
            ts_str = ts_match.group(1) if ts_match else ""
            # Parse query string
            url_match = re.search(r'GET\s+(/router/beacon\.txt\?[^\s]+)', line)
            if not url_match:
                continue
            qs = parse_qs(urlparse(url_match.group(1)).query)
            raw_id = qs.get("id", ["?"])[0]
            # Reverse-map anonymous hex ID → CN name
            rid = anon_id_to_cn(raw_id)
            entry = {
                "id": rid,
                "anon_id": raw_id,
                "v": qs.get("v", ["?"])[0],
                "tun": qs.get("tun", ["?"])[0],
                "up": qs.get("up", ["0"])[0],
                "r": qs.get("r", ["?"])[0],
                "h": qs.get("h", [""])[0],
                "ts": ts_str,
                # Legacy fields (may be absent in v9+ beacons)
                "ip": qs.get("ip", [""])[0],
                "port": qs.get("port", [""])[0],
            }
            beacons[rid] = entry  # keep only last per id (keyed by CN)
    except FileNotFoundError:
        pass
    except Exception:
        pass
    return beacons


def format_uptime(seconds_str):
    """Convert seconds string to human readable uptime."""
    try:
        s = int(seconds_str)
    except (ValueError, TypeError):
        return "?"
    d = s // 86400
    h = (s % 86400) // 3600
    m = (s % 3600) // 60
    if d > 0:
        return f"{d}д {h}ч"
    if h > 0:
        return f"{h}ч {m}м"
    return f"{m}м"


async def beacon_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show beacon status from nginx access log."""
    q = update.callback_query
    await q.answer()
    beacons = parse_beacon_log()
    if not beacons:
        kb = [[InlineKeyboardButton("🏠 Меню", callback_data='home')]]
        await safe_edit_text(q, context,
            "📡 <b>Маяк</b>\n\nНет данных. Роутеры ещё не отправляли маяк.\n"
            "<i>Маяк появится после деплоя update_script v3.0+</i>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    # HMAC summary counters
    h_ok = sum(1 for b in beacons.values() if b.get("h") == "ok")
    h_nk = sum(1 for b in beacons.values() if b.get("h") == "nk")
    h_hf = sum(1 for b in beacons.values() if b.get("h") == "hf")
    h_unk = len(beacons) - h_ok - h_nk - h_hf
    hmac_line = f"🔑 HMAC: ✅{h_ok}"
    if h_nk:
        hmac_line += f"  ⚠️нет ключа:{h_nk}"
    if h_hf:
        hmac_line += f"  🚨FAIL:{h_hf}"
    if h_unk:
        hmac_line += f"  ❓:{h_unk}"
    lines = [f"📡 <b>Маяк — статус роутеров</b>\n{hmac_line}\n"]
    # Sort by id
    for rid in sorted(beacons.keys()):
        b = beacons[rid]
        tun_icon = "🟢" if b["tun"] == "up" else "🔴"
        r_icon = {"ok": "✅", "fix": "🔧", "err": "❌"}.get(b["r"], "❓")
        h_icon = {"ok": "🔑", "nk": "⚠️", "hf": "🚨"}.get(b.get("h", ""), "")
        uptime = format_uptime(b["up"])
        ip_part = ""
        if b.get('ip') and b['ip'] not in ('', '?', '0.0.0.0'):
            ip_part = f"  IP: <code>{b['ip']}:{b.get('port','?')}</code>"
        lines.append(
            f"{tun_icon} <b>{escape(b['id'])}</b>  v{b['v']}  {r_icon} {h_icon}\n"
            f"    up: {uptime}{ip_part}  ⏱ {b['ts']}"
        )
    kb = [[InlineKeyboardButton("🔄 Обновить", callback_data='beacon_status')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    text = "\n".join(lines)
    if len(text) > 3900:
        # Too long for Telegram message — send as file
        plain = text.replace("<b>", "").replace("</b>", "").replace("<code>", "").replace("</code>", "")
        doc_bytes = plain.encode("utf-8")
        await context.bot.send_document(
            chat_id=q.message.chat_id,
            document=doc_bytes,
            filename="beacon_status.txt",
            caption=f"📡 Маяк — {len(beacons)} роутеров",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  LAGGARDS — online routers that are not on the current version
# =====================================================================
# Why this exists: a router stuck on an old script works perfectly well.
# Its VPN server address is already in memory, the tunnel comes up without
# any help from update_script, so the customer notices nothing — while the
# version quietly stays put. The beacon cannot explain it either: a router
# whose update cycle is dead simply stops showing up there.
#
# So we work out who is missing (online in the tunnel, but no fresh beacon
# on the version they should have), go into each one over SSH and bring
# back a verdict: is the cycle alive, what version is really on the router,
# has the new version been blacklisted locally, what did the log say last.

LAGGARD_BEACON_STALE_MIN = 20   # cron runs every 5 min; 20 min of silence is real
LAGGARD_MAX = 40                # one pass; each router is its own SSH session
LAGGARD_PARALLEL = 4

_LAGGARD_DIAG_CMD = (
    "echo \"RID:$(head -n1 /etc/storage/router_id 2>/dev/null | tr -d '\\r ')\"; "
    "V=$(grep -m1 '^SELF_VERSION=' /etc/storage/update_script.sh 2>/dev/null "
    "| cut -d= -f2 | tr -d '\\r '); echo \"VER:${V:-none}\"; "
    "echo \"CRON:$(crontab -l 2>/dev/null | grep -c update_script)\"; "
    "pidof crond >/dev/null 2>&1 && echo CROND:up || echo CROND:down; "
    "echo \"FAIL:$(cat /etc/storage/update_fail 2>/dev/null | tr '\\n' ' ')\"; "
    "[ -f /etc/storage/rr_key ] && echo KEY:yes || echo KEY:no; "
    "L=/tmp/vpn_update.lock; if [ -f $L ]; then "
    "echo \"LOCK:$(( $(date +%s) - $(awk -F: '{print $2}' $L 2>/dev/null || echo 0) ))\"; "
    "else echo LOCK:none; fi; "
    "echo '---LOG---'; "
    "(logread 2>/dev/null || cat /tmp/syslog.log 2>/dev/null) | grep 'vpn-update' | tail -n 4"
)


def _beacon_age_min(ts: str):
    """Minutes since a beacon timestamp like 23/Aug/2026:19:30:00, or None."""
    try:
        t = datetime.strptime(ts, "%d/%b/%Y:%H:%M:%S")
        return (datetime.now() - t).total_seconds() / 60
    except Exception:
        return None


def _target_version_for(cn: str, vd: dict) -> str:
    """The version this particular router should be on (canary aware)."""
    cv, cids = vd.get("canary_version", ""), vd.get("canary_ids", "")
    if cv and cids:
        ids = {x.lower() for x in re.split(r"[,\s]+", cids) if x}
        # Read-only lookup: get_anon_id() would mint a new ID as a side effect.
        if load_router_id_map().get(cn, "").lower() in ids:
            return cv
    return vd.get("version", "")


def find_laggards():
    """Return (laggards, target_version, online_count).

    laggards: list of (cn, reason_before_ssh, beacon_or_None)."""
    vd = read_version_file()
    routers = load_routers()
    online = get_online_clients() | {cn for cn, v in routers.items()
                                     if v.get("vpn_type") == "pptp"}
    beacons = parse_beacon_log()
    # Routers the admin parked on purpose (e.g. cron switched off to test IPs)
    ignored = set(_lag_notify_load().get("ignored", []))
    out = []
    for cn in sorted(routers, key=_natural_key):
        if cn not in online or cn in ignored:
            continue
        want = _target_version_for(cn, vd)
        b = beacons.get(cn)
        if not b:
            out.append((cn, "нет в маяке", None))
            continue
        age = _beacon_age_min(b.get("ts", ""))
        if want and str(b.get("v")) != str(want):
            out.append((cn, f"в маяке v{b.get('v')}, нужна v{want}", b))
        elif age is not None and age > LAGGARD_BEACON_STALE_MIN:
            out.append((cn, f"маяк молчит {int(age)} мин", b))
    return out, vd.get("version", ""), len(online)


def _laggard_verdict(out: str, want: str, expected_id: str = "") -> tuple:
    """Turn the router's diag output into (short_status, explanation, log_lines)."""
    info, log_lines, in_log = {}, [], False
    for line in out.splitlines():
        if line.strip() == "---LOG---":
            in_log = True
            continue
        if in_log:
            if line.strip():
                log_lines.append(line.strip()[-110:])
        elif ":" in line:
            k, v = line.split(":", 1)
            info[k.strip()] = v.strip()
    ver = info.get("VER", "?")
    fails = info.get("FAIL", "").split()
    lock = info.get("LOCK", "none")
    if ver == "none":
        return "нет скрипта", "update_script.sh на роутере отсутствует — нужно залить", log_lines
    if info.get("CRON") == "0":
        return "нет в cron", "скрипт не запускается: строки в crontab нет", log_lines
    if info.get("CROND") == "down":
        return "crond стоит", "планировщик не запущен — скрипт не вызывается", log_lines
    if want and want in fails:
        return "в чёрном списке", (f"v{want} помечена у роутера как сбойная "
                                   "(HMAC не сошёлся) — сам больше не попробует"), log_lines
    if lock.isdigit() and int(lock) > 600:
        return "завис lock", f"lock-файл висит {int(lock) // 60} мин — новые запуски выходят сразу", log_lines
    if want and ver == str(want):
        # Script is current, so why is it missing from the beacon? Most often
        # the beacon does arrive, just signed with an ID the bot can't map
        # back to a name: router_id was never written (mass deploy used to
        # skip it), so the router reports as "unknown" or by a stale ID.
        rid = info.get("RID", "")
        if not rid or rid == "unknown":
            return "нет ID", ("нет файла router_id — маяк уходит как «unknown», "
                              "бот не знает, чей он"), log_lines
        if rid.lower() != (expected_id or "").lower():
            return "чужой ID", (f"на роутере router_id={rid}, а у бота для него "
                                f"{expected_id or 'ID ещё не заведён'} — маяк приходит, "
                                "но не узнаётся"), log_lines
        note = "скрипт актуален и ID верный, но маяк не доходит — смотри домены/фронт"
        if info.get("KEY") == "no":
            note += "; нет HMAC-ключа — следующую версию сам не поставит"
        return "версия свежая", note, log_lines
    note = f"на роутере v{ver}, цикл жив, но не обновился"
    if info.get("KEY") == "no":
        note += "; нет HMAC-ключа"
    return f"v{ver}", note, log_lines


async def ssh_laggards(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Find laggards and inspect each over SSH, with a progress bar."""
    q = update.callback_query
    if context.user_data.get('laggards_running'):
        return  # second tap while a pass is running — the progress bar is already on screen
    lag, latest, online_cnt = await asyncio.to_thread(find_laggards)
    back_kb = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]])
    if not latest:
        await safe_edit_text(q, context, "❌ В version.txt не задана версия — не с чем сравнивать.",
                             reply_markup=back_kb)
        return
    ignored = _lag_notify_load().get("ignored", [])
    if ignored:
        back_kb = InlineKeyboardMarkup([
            [InlineKeyboardButton(f"👁 Снова следить за всеми ({len(ignored)})",
                                  callback_data='lag_unignore_all')],
            [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]])
    ign_line = (f"\n🙈 Не следим: {', '.join(escape(c) for c in ignored)}" if ignored else "")
    if not lag:
        await safe_edit_text(q, context,
            f"🩺 <b>Отставшие роутеры</b>\n\nОнлайн: {online_cnt}\n"
            f"✅ Все онлайн-роутеры на v{latest} и отмечаются в маяке.{ign_line}",
            parse_mode="HTML", reply_markup=back_kb)
        return
    shown = lag[:LAGGARD_MAX]
    total = len(shown)
    context.user_data['laggards_running'] = True
    results = {}
    done = 0
    lock = asyncio.Lock()
    sem = asyncio.Semaphore(LAGGARD_PARALLEL)
    vd = read_version_file()
    id_map = load_router_id_map()

    async def progress():
        pct = done * 100 // total
        bar = "▓" * (pct // 10) + "░" * (10 - pct // 10)
        try:
            await safe_edit_text(q, context,
                f"🩺 Осматриваю отставших: {done}/{total}  {bar} {pct}%\n"
                f"<i>Онлайн {online_cnt}, отстают {len(lag)}</i>", parse_mode="HTML")
        except Exception:
            pass

    async def inspect(cn):
        nonlocal done
        async with sem:
            try:
                ok, out = await asyncio.to_thread(router_ssh_exec, cn, _LAGGARD_DIAG_CMD, 25)
            except Exception as e:
                ok, out = False, str(e)
        want = _target_version_for(cn, vd)
        results[cn] = _laggard_verdict(out, want, id_map.get(cn, "")) if ok and "VER:" in out \
            else ("SSH ✗", (out or "нет ответа")[:80], [])
        async with lock:
            done += 1
            if done % 2 == 0 or done == total:
                await progress()

    try:
        await progress()
        await asyncio.gather(*(inspect(cn) for cn, _, _ in shown))
    finally:
        context.user_data.pop('laggards_running', None)

    # Table (monospace, no emoji — they break column widths) + details.
    rows = [f"{'роутер':<16}{'статус':<16}"]
    for cn, _, _ in shown:
        rows.append(f"{cn[:15]:<16}{results[cn][0][:15]:<16}")
    details = []
    for cn, before, _ in shown:
        status, why, log_lines = results[cn]
        block = f"<b>{escape(cn)}</b> — {escape(before)}\n  {escape(why)}"
        if log_lines:
            block += "\n  <code>" + escape(log_lines[-1]) + "</code>"
        details.append(block)
    head_txt = (f"🩺 <b>Отставшие роутеры</b>\n"
                f"Нужна v{latest} · онлайн {online_cnt} · отстают {len(lag)}"
                + (f" (показаны {total})" if len(lag) > total else "") + "\n\n")
    text = head_txt + "<pre>" + escape("\n".join(rows)) + "</pre>\n" + "\n\n".join(details)

    # Who can be fixed by simply redeploying the script.
    id_fix = [cn for cn, _, _ in shown if results[cn][0] in ("нет ID", "чужой ID")]
    fixable = [cn for cn, _, _ in shown if results[cn][0] not in
               ("SSH ✗", "версия свежая", "нет ID", "чужой ID")]
    kb = []
    if id_fix:
        context.user_data['laggards_idfix'] = id_fix
        kb.append([InlineKeyboardButton(f"🏷 Прописать правильный ID ({len(id_fix)})",
                                        callback_data='ssh_laggards_idfix')])
    front = ""
    try:
        with open(DEPLOY_FRONT_IP_FILE) as f:
            front = f.read().strip()
    except Exception:
        pass
    if fixable and front:
        context.user_data['laggards_fix'] = {"targets": fixable, "front_ip": front}
        kb.append([InlineKeyboardButton(f"📦 Перезалить скрипт ({len(fixable)}) через {front}",
                                        callback_data='ssh_laggards_fix')])
    for cn, _, _ in shown[:6]:
        if len(f"lag_ignore:{cn}") <= 64:
            kb.append([InlineKeyboardButton(f"🙈 Не следить за {cn}", callback_data=f"lag_ignore:{cn}")])
    kb.append([InlineKeyboardButton("🔄 Ещё раз", callback_data='ssh_laggards')])
    notif_on = _lag_notify_load()["enabled"]
    kb.append([InlineKeyboardButton(
        "🔔 Уведомления: вкл (выключить)" if notif_on else "🔕 Уведомления: выкл (включить)",
        callback_data='lag_notify_toggle')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')])
    if len(text) > 3900:
        plain = re.sub(r"<[^>]+>", "", text)
        await context.bot.send_document(
            chat_id=q.message.chat_id, document=plain.encode("utf-8"),
            filename="laggards.txt",
            caption=f"🩺 Отставших: {len(lag)}, осмотрено {total}",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


# ---------------------------------------------------------------------
#  Laggard notifications — with an action button right in the message
# ---------------------------------------------------------------------
LAG_NOTIFY_FILE = "/root/monitor_bot/lag_notify.json"
LAG_NOTIFY_EVERY_S = 30 * 60
LAG_NOTIFY_BUTTONS = 6   # per-router "update" buttons in one message


def _lag_notify_load() -> dict:
    try:
        with open(LAG_NOTIFY_FILE, encoding="utf-8") as f:
            d = json.load(f)
    except Exception:
        d = {}
    d.setdefault("enabled", True)
    d.setdefault("seen", {})       # cn -> how many checks in a row it lagged
    d.setdefault("notified", [])   # already reported, until it catches up
    d.setdefault("ignored", [])    # parked on purpose: not inspected, not reported
    return d


def _lag_notify_save(d: dict):
    try:
        atomic_write(LAG_NOTIFY_FILE, json.dumps(d, ensure_ascii=False, indent=1))
    except Exception as e:
        logger.warning("lag_notify save failed: %s", e)


async def lag_notify_monitor(app):
    """Every 30 min: tell the admin about routers that fell behind.

    A router must lag on two checks in a row before we say anything. Right
    after a version bump every router lags for a few minutes while its own
    cron picks the update up — that is normal and must not produce a storm
    of messages. Each router is reported once, and again only if it
    catches up and later falls behind again.
    """
    await asyncio.sleep(120)  # let the bot settle after a restart
    while True:
        try:
            st = _lag_notify_load()
            if st["enabled"]:
                lag, latest, _ = await asyncio.to_thread(find_laggards)
                now_lag = {cn: why for cn, why, _ in lag}
                seen = {cn: st["seen"].get(cn, 0) + 1 for cn in now_lag}
                notified = [cn for cn in st["notified"] if cn in now_lag]
                fresh = [cn for cn, n in seen.items() if n >= 2 and cn not in notified]
                if fresh and latest:
                    lines = [f"🩺 <b>Отстали от v{latest}</b>: {len(fresh)}"]
                    for cn in fresh[:20]:
                        lines.append(f"  • <b>{escape(cn)}</b> — {escape(now_lag[cn])}")
                    if len(fresh) > 20:
                        lines.append(f"  … и ещё {len(fresh) - 20}")
                    kb = [[InlineKeyboardButton(f"📦 Обновить {cn}", callback_data=f"lag_fix_one:{cn}")]
                          for cn in fresh[:LAG_NOTIFY_BUTTONS] if len(f"lag_fix_one:{cn}") <= 64]
                    kb.append([InlineKeyboardButton("🩺 Осмотреть по SSH", callback_data='ssh_laggards')])
                    kb.append([InlineKeyboardButton("🔕 Выключить эти уведомления", callback_data='lag_notify_toggle')])
                    await app.bot.send_message(ADMIN_ID, "\n".join(lines), parse_mode="HTML",
                                               reply_markup=InlineKeyboardMarkup(kb))
                    notified += fresh
                st["seen"], st["notified"] = seen, notified
                _lag_notify_save(st)
        except Exception as e:
            logger.warning("lag_notify_monitor: %s", e)
        await asyncio.sleep(LAG_NOTIFY_EVERY_S)


async def ssh_laggards_idfix(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Write the bot's anon ID into /etc/storage/router_id on each router.

    That is all the beacon needs to be recognised again: the next cron run
    (within 5 minutes) reports under the right ID. Nothing else on the
    router is touched."""
    q = update.callback_query
    targets = context.user_data.pop('laggards_idfix', None)
    if not targets:
        await safe_edit_text(q, context, "Список устарел, запустите осмотр заново.")
        return
    total = len(targets)
    ok_names, bad = [], []
    for i, cn in enumerate(targets, 1):
        try:
            await safe_edit_text(q, context,
                f"🏷 Прописываю ID: {i}/{total} — <b>{escape(cn)}</b>", parse_mode="HTML")
        except Exception:
            pass
        aid = get_anon_id(cn)  # creates a map entry if the router never had one
        cmd = (f"printf '%s\\n' '{aid}' > /etc/storage/router_id && "
               f"mtd_storage.sh save >/dev/null 2>&1 && echo ID_OK")
        try:
            ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd, 25)
        except Exception as e:
            ok, out = False, str(e)
        if ok and "ID_OK" in out:
            ok_names.append(cn)
        else:
            bad.append(f"❌ <b>{escape(cn)}</b>: {escape((out or '—')[:80])}")
    text = f"🏷 <b>ID прописан</b>: {len(ok_names)}/{total}"
    if ok_names:
        text += "\n✅ " + ", ".join(escape(c) for c in ok_names)
    if bad:
        text += "\n\n" + "\n".join(bad)
    text += ("\n\n<i>Маяк начнёт узнавать их со следующего запуска cron, то есть в пределах "
             "5 минут. Потом нажмите «Ещё раз» в осмотре.</i>")
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🩺 Осмотреть снова", callback_data='ssh_laggards')],
            [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))


RR_TIME_FILE = "/var/www/html/router/time.txt"


async def time_file_writer(app):
    """Keep router/time.txt holding the current epoch.

    Routers set their clock from it (see clock_sync in update_script.sh):
    on some ISPs their NTP answers come back 17 hours off. Written every
    30 s, atomically, so a router never reads a half-written number."""
    while True:
        try:
            atomic_write(RR_TIME_FILE, f"{int(time.time())}\n")
        except Exception as e:
            logger.warning("time_file_writer: %s", e)
        await asyncio.sleep(30)


def read_version_file():
    """Read version.txt and return dict with version, canary_version, canary_ids."""
    data = {"version": "", "canary_version": "", "canary_ids": ""}
    try:
        with open(RR_VERSION_FILE, "r") as f:
            for line in f:
                line = line.strip()
                if "=" in line:
                    k, v = line.split("=", 1)
                    k = k.strip()
                    v = v.strip()
                    if k in data:
                        data[k] = v
    except FileNotFoundError:
        pass
    return data


def write_version_file(data: dict):
    """Write version.txt preserving all fields + auto-regenerate HMAC."""
    body = f"version={data.get('version', '1')}\n"
    cv = data.get('canary_version', '')
    ci = data.get('canary_ids', '')
    if cv:
        body += f"canary_version={cv}\n"
    if ci:
        body += f"canary_ids={ci}\n"
    atomic_write(RR_VERSION_FILE, body)
    # Always regenerate HMAC after writing version.txt
    try:
        rr_write_hmac(RR_VERSION_FILE)
    except Exception:
        pass  # key may not be set yet during initial setup


async def script_version_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show current script version from version.txt and allow changing it."""
    q = update.callback_query
    await q.answer()
    vd = read_version_file()
    cur_ver = vd["version"] or "(не задана)"
    canary_ver = vd["canary_version"] or "—"
    canary_ids = vd["canary_ids"] or "—"
    kb = [
        [InlineKeyboardButton("⬆️ Поднять версию", callback_data='script_ver_bump')],
        [InlineKeyboardButton("✏️ Задать версию", callback_data='script_ver_set')],
        [InlineKeyboardButton("🐤 Канарейка", callback_data='canary_menu')],
        [InlineKeyboardButton("🔑 HMAC ключи", callback_data='hmac_status')],
        [InlineKeyboardButton("🏠 Меню", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"📦 <b>Версия скрипта (self-update)</b>\n\n"
        f"Общая версия: <code>{cur_ver}</code>\n"
        f"Канарейка: <code>{canary_ver}</code>  роутеры: <code>{canary_ids}</code>\n\n"
        f"<b>⬆️ Поднять</b> — увеличить общую версию на 1\n"
        f"<b>✏️ Задать</b> — ввести номер вручную\n"
        f"<b>🐤 Канарейка</b> — тест на выбранных роутерах",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def script_ver_bump(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask confirmation before incrementing version."""
    q = update.callback_query
    await q.answer()
    vd = read_version_file()
    cur_ver = int(vd["version"]) if vd["version"].isdigit() else 0
    new_ver = cur_ver + 1
    kb = [
        [InlineKeyboardButton(f"✅ Да, git pull сделан — поднять до v{new_ver}", callback_data='script_ver_bump_yes')],
        [InlineKeyboardButton("◀ Отмена", callback_data='script_version')],
    ]
    await safe_edit_text(q, context,
        f"⚠️ <b>Поднять версию?</b>\n\n"
        f"<code>v{cur_ver}</code> → <code>v{new_ver}</code>\n\n"
        f"❗ Убедитесь что <b>git pull</b> уже выполнен!\n"
        f"Иначе роутеры скачают старый скрипт с новой версией.\n\n"
        f"Все роутеры подхватят в следующем цикле (~5-15 мин).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

def _patch_self_version(new_ver: int) -> bool:
    """Update SELF_VERSION=N in the webroot update_script.sh + auto-regenerate HMAC."""
    script = "/var/www/html/router/update_script.sh"
    try:
        with open(script, "r") as f:
            lines = f.readlines()
        patched = False
        for i, line in enumerate(lines):
            if line.startswith("SELF_VERSION="):
                lines[i] = f"SELF_VERSION={new_ver}\n"
                patched = True
                break
        if patched:
            atomic_write(script, "".join(lines))
            try:
                rr_write_hmac(RR_SCRIPT_FILE)
            except Exception:
                pass
        return patched
    except Exception:
        return False

async def script_ver_bump_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Actually increment version after confirmation."""
    q = update.callback_query
    await q.answer()
    vd = read_version_file()
    cur_ver = int(vd["version"]) if vd["version"].isdigit() else 0
    new_ver = cur_ver + 1
    vd["version"] = str(new_ver)
    write_version_file(vd)
    patched = _patch_self_version(new_ver)
    rr_append_history(f"SCRIPT_VER: {cur_ver} -> {new_ver} (self_ver={'ok' if patched else 'fail'})")
    warn = ""
    if not patched:
        warn = "\n⚠️ Не удалось обновить SELF_VERSION в скрипте!"
    kb = [[InlineKeyboardButton("📦 Версия скрипта", callback_data='script_version')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await safe_edit_text(q, context,
        f"✅ Версия поднята: <code>{cur_ver}</code> → <code>{new_ver}</code>\n"
        f"📝 SELF_VERSION в скрипте: <code>{new_ver}</code>{warn}\n\n"
        f"Роутеры подхватят новый скрипт в следующем цикле (~15 мин).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def script_ver_set_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask user to input a version number."""
    q = update.callback_query
    await q.answer()
    context.user_data['await_script_ver'] = True
    await safe_edit_text(q, context,
        "✏️ Введите номер версии (целое число):",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))


async def script_ver_set_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive version number from user input."""
    if not context.user_data.get('await_script_ver'):
        return
    text = update.message.text.strip()
    if not text.isdigit() or int(text) < 1:
        await update.message.reply_text("Неверный номер (целое число >= 1). Повторите или отмена.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))
        return
    new_ver = int(text)
    context.user_data.pop('await_script_ver', None)
    vd = read_version_file()
    cur_ver = int(vd["version"]) if vd["version"].isdigit() else 0
    vd["version"] = str(new_ver)
    write_version_file(vd)
    patched = _patch_self_version(new_ver)
    rr_append_history(f"SCRIPT_VER: {cur_ver} -> {new_ver} (self_ver={'ok' if patched else 'fail'})")
    warn = ""
    if not patched:
        warn = "\n⚠️ Не удалось обновить SELF_VERSION в скрипте!"
    kb = [[InlineKeyboardButton("📦 Версия скрипта", callback_data='script_version')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await update.message.reply_text(
        f"✅ Версия задана: <code>{cur_ver}</code> → <code>{new_ver}</code>\n"
        f"📝 SELF_VERSION в скрипте: <code>{new_ver}</code>{warn}\n\n"
        f"Роутеры подхватят новый скрипт в следующем цикле (~15 мин).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def canary_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show canary deployment menu."""
    q = update.callback_query
    await q.answer()
    vd = read_version_file()
    cur_ver = vd["version"] or "—"
    canary_ver = vd["canary_version"] or "—"
    raw_ids = vd["canary_ids"] or ""
    # Reverse-map anon IDs to CN names for display (deduplicated)
    if raw_ids.strip():
        seen = set()
        cn_list = []
        for a in raw_ids.split():
            cn = anon_id_to_cn(a)
            if cn.lower() not in seen:
                seen.add(cn.lower())
                cn_list.append(cn)
        cn_display = " ".join(cn_list)
    else:
        cn_display = "—"
    kb = [
        [InlineKeyboardButton("✏️ Канарейка версия", callback_data='canary_set_ver')],
        [InlineKeyboardButton("📋 Канарейка роутеры", callback_data='canary_set_ids')],
        [InlineKeyboardButton("🧹 Очистить канарейку", callback_data='canary_clear')],
        [InlineKeyboardButton("📦 Назад", callback_data='script_version')],
    ]
    await safe_edit_text(q, context,
        f"🐤 <b>Канарейка</b>\n\n"
        f"Общая версия: <code>{cur_ver}</code>\n"
        f"Канарейка версия: <code>{canary_ver}</code>\n"
        f"Канарейка роутеры: <code>{cn_display}</code>\n\n"
        f"<i>Роутеры из списка получат canary_version.\n"
        f"Остальные — общую version.\n"
        f"Убедился что канарейки живы — подними общую версию.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def canary_set_ver_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_canary_ver'] = True
    await safe_edit_text(q, context,
        "🐤 Введите версию для канарейки (целое число):",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data="canary_menu")]]))


async def canary_set_ver_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_canary_ver'):
        return
    text = update.message.text.strip()
    if not text.isdigit() or int(text) < 1:
        await update.message.reply_text("Неверный номер (целое число >= 1).",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data="canary_menu")]]))
        return
    context.user_data.pop('await_canary_ver', None)
    vd = read_version_file()
    old = vd["canary_version"] or "—"
    vd["canary_version"] = text
    write_version_file(vd)
    rr_append_history(f"CANARY_VER: {old} -> {text}")
    kb = [[InlineKeyboardButton("🐤 Канарейка", callback_data='canary_menu')]]
    await update.message.reply_text(
        f"✅ Канарейка версия: <code>{old}</code> → <code>{text}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def canary_set_ids_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_canary_ids'] = True
    vd = read_version_file()
    raw_ids = vd["canary_ids"] or ""
    if raw_ids.strip():
        seen = set()
        cn_list = []
        for a in raw_ids.split():
            cn = anon_id_to_cn(a)
            if cn.lower() not in seen:
                seen.add(cn.lower())
                cn_list.append(cn)
        cur_display = " ".join(cn_list)
    else:
        cur_display = "(пусто)"
    await safe_edit_text(q, context,
        f"🐤 Текущие канарейки: <code>{cur_display}</code>\n\n"
        f"Введите <b>имена</b> роутеров через пробел.\n"
        f"<i>Например: POP anna-27\n"
        f"Бот автоматически переведёт в анонимные ID.</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data="canary_menu")]]))


async def canary_set_ids_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_canary_ids'):
        return
    text = update.message.text.strip()
    context.user_data.pop('await_canary_ids', None)
    vd = read_version_file()
    old = vd["canary_ids"] or "—"
    # User enters CN names — write BOTH CN and anon_id so the script
    # matches old routers (CN-based) and re-deployed ones (hex-based)
    cn_names = text.split()
    ids_for_file = []
    for cn in cn_names:
        ids_for_file.append(cn)          # CN name (for old routers)
        anon = get_anon_id(cn)
        if anon.lower() != cn.lower():
            ids_for_file.append(anon)    # anon hex (for re-deployed routers)
    vd["canary_ids"] = " ".join(ids_for_file)
    write_version_file(vd)
    rr_append_history(f"CANARY_IDS: {old} -> {vd['canary_ids']} ({text})")
    kb = [[InlineKeyboardButton("🐤 Канарейка", callback_data='canary_menu')]]
    await update.message.reply_text(
        f"✅ Канарейки: <code>{', '.join(cn_names)}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def canary_clear(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    vd = read_version_file()
    vd["canary_version"] = ""
    vd["canary_ids"] = ""
    write_version_file(vd)
    rr_append_history("CANARY: cleared")
    kb = [[InlineKeyboardButton("📦 Версия скрипта", callback_data='script_version')]]
    await safe_edit_text(q, context,
        "✅ Канарейка очищена. Все роутеры получат общую версию.",
        reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  HMAC KEY DEPLOY
# =====================================================================

def _hmac_deploy_one(cn, key_hex):
    """Synchronous: deploy HMAC key to one router. Returns (cn, result_str)."""
    # /etc/storage lives in RAM on Padavan until mtd_storage.sh save writes it
    # to flash. Without the save the key survived only until the next reboot.
    cmd = (f'printf "%s\\n" "{key_hex}" > /etc/storage/rr_key ; '
           f'chmod 600 /etc/storage/rr_key ; '
           f'[ -s /etc/storage/rr_key ] && echo "KEY_OK" || echo "KEY_FAIL" ; '
           f'mtd_storage.sh save >/dev/null 2>&1 && echo "FLASH_OK" || echo "FLASH_FAIL"')
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "KEY_OK" in out:
        if "FLASH_OK" in out:
            return cn, f"✅ {cn}"
        return cn, f"⚠️ {cn}: ключ записан, но не сохранён во флеш — пропадёт после перезагрузки"
    return cn, f"❌ {cn}: {out[:60]}"


async def hmac_key_deploy(update: Update, context: ContextTypes.DEFAULT_TYPE,
                          targets: str = '__all__'):
    """Deploy HMAC key to routers via SSH. targets: '__all__' or single cn."""
    q = update.callback_query
    if q:
        await q.answer()
    key_hex = rr_get_hmac_key().hex()
    routers = load_routers()
    if targets == '__all__':
        # Only routers that are online — offline ones would just time out.
        online = _hmac_online_set()
        cns = sorted((cn for cn in routers if cn in online), key=_natural_key)
    else:
        cns = [targets]
    if not cns:
        await safe_edit_text(q, context, "Нет онлайн-роутеров для заливки ключа.")
        return
    results = []
    total_cns = len(cns)
    loop = asyncio.get_event_loop()
    for idx, cn in enumerate(cns, 1):
        # Progress update every 3 routers
        if q and (idx % 3 == 1 or idx == total_cns):
            pct = int(idx / total_cns * 100)
            bar_fill = pct // 10
            bar = "▓" * bar_fill + "░" * (10 - bar_fill)
            try:
                await safe_edit_text(q, context,
                    f"🔑 Деплой ключей... {idx}/{total_cns}\n{bar} {pct}%")
            except Exception:
                pass
        _cn, result = await loop.run_in_executor(
            None, _hmac_deploy_one, cn, key_hex)
        results.append(result)
    report = "\n".join(results)
    total = len(cns)
    ok_cnt = sum(1 for x in results if x.startswith("✅"))
    text = (f"🔑 <b>Деплой HMAC ключа</b>\n\n"
            f"✅ {ok_cnt}/{total}\n\n{report}")
    if q:
        msgs = split_message(text)
        await safe_edit_text(q, context, msgs[0], parse_mode="HTML")
        for m in msgs[1:]:
            await context.bot.send_message(q.message.chat_id, m, parse_mode="HTML")
    else:
        await update.message.reply_text(text, parse_mode="HTML")

def _hmac_check_one(cn, want_md5: str = ""):
    """Synchronous: check one router for HMAC key.

    Returns (cn, 'has'|'old'|'no'|'err'). 'old' means a key is there but it
    is not the current one — such a router fails every signature check."""
    cmd = ('if [ -s /etc/storage/rr_key ]; then '
           'echo "HAS_KEY:$(md5sum < /etc/storage/rr_key | cut -d" " -f1)"; '
           'else echo "NO_KEY"; fi')
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "HAS_KEY" in out:
        got = out.split("HAS_KEY:", 1)[-1].strip()[:32]
        if want_md5 and got and got != want_md5:
            return cn, "old"
        return cn, "has"
    elif ok and "NO_KEY" in out:
        return cn, "no"
    return cn, "err"


def _hmac_online_set() -> set:
    """Routers reachable right now: OpenVPN online plus PPTP ones."""
    routers = load_routers()
    return get_online_clients() | {cn for cn, v in routers.items()
                                   if v.get("vpn_type") == "pptp"}


async def hmac_key_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Check which routers have the HMAC key installed."""
    q = update.callback_query
    await q.answer()
    await safe_edit_text(q, context, "🔍 Проверяю ключи...")
    routers = load_routers()
    has_key, old_key, no_key, errors = [], [], [], []
    online = _hmac_online_set()
    all_cns = sorted(routers.keys(), key=_natural_key)
    # Offline routers are listed, not polled: an SSH timeout per router
    # only slowed the screen down and showed up as a scary "error".
    offline = [cn for cn in all_cns if cn not in online]
    check = [cn for cn in all_cns if cn in online]
    try:
        want_md5 = hashlib.md5((rr_get_hmac_key().hex() + "\n").encode()).hexdigest()
    except Exception:
        want_md5 = ""
    total = len(check)
    done = 0
    sem = asyncio.Semaphore(4)
    lock = asyncio.Lock()
    status_of = {}

    async def one(cn):
        nonlocal done
        async with sem:
            _cn, st = await asyncio.to_thread(_hmac_check_one, cn, want_md5)
        status_of[cn] = st
        async with lock:
            done += 1
            if done % 4 == 0 or done == total:
                pct = done * 100 // max(total, 1)
                bar = "▓" * (pct // 10) + "░" * (10 - pct // 10)
                try:
                    await safe_edit_text(q, context,
                        f"🔍 Проверяю ключи... {done}/{total}\n{bar} {pct}%")
                except Exception:
                    pass

    await asyncio.gather(*(one(cn) for cn in check))
    for cn in check:
        {"has": has_key, "old": old_key, "no": no_key}.get(status_of.get(cn), errors).append(cn)
    lines = [f"🔑 <b>Статус HMAC ключей</b>\n",
             f"✅ Есть: <b>{len(has_key)}</b>/{len(check)} онлайн"]
    if old_key:
        lines.append(f"🔄 Старый ключ: <b>{len(old_key)}</b>")
    lines.append(f"❌ Нет: <b>{len(no_key)}</b>")
    if errors:
        lines.append(f"⚠️ Не ответили по SSH: <b>{len(errors)}</b>")
    if offline:
        lines.append(f"📴 Оффлайн (не проверялись): <b>{len(offline)}</b>")
    lines.append("")
    if old_key:
        lines.append(f"<b>Старый ключ:</b> {', '.join(old_key)}")
    if no_key:
        lines.append(f"<b>Без ключа:</b> {', '.join(no_key)}")
    if errors:
        lines.append(f"<b>Не ответили:</b> {', '.join(errors)}")
    if offline:
        lines.append(f"<b>Оффлайн:</b> {', '.join(offline)}")
    kb = []
    # One button per router without a (current) key — no need to touch all.
    for cn in (old_key + no_key)[:8]:
        if len(f"hmac_deploy_one:{cn}") <= 64:
            kb.append([InlineKeyboardButton(f"🔑 Залить ключ: {cn}",
                                            callback_data=f"hmac_deploy_one:{cn}")])
    kb += [
        [InlineKeyboardButton("🔑 Залить ключ на ВСЕ", callback_data='hmac_deploy_all')],
        [InlineKeyboardButton("📦 Версия скрипта", callback_data='script_version')],
        [InlineKeyboardButton("🏠 Меню", callback_data='home')],
    ]
    text = "\n".join(lines)
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  PROTOCOL SELECTOR (udp / tcp)
# =====================================================================

def read_protocol() -> str:
    """Read current OpenVPN protocol from protocol.txt (udp/tcp)."""
    try:
        with open(RR_PROTOCOL_FILE, "r") as f:
            val = f.read().strip().lower()
            return val if val in ("udp", "tcp") else "udp"
    except FileNotFoundError:
        return "udp"

def write_protocol(proto: str):
    atomic_write(RR_PROTOCOL_FILE, proto.strip().lower() + "\n")

async def protocol_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    cur = read_protocol()
    kb = [
        [InlineKeyboardButton(
            f"{'✅' if cur == 'udp' else '⬜'} UDP",
            callback_data='proto_set_udp'),
         InlineKeyboardButton(
            f"{'✅' if cur == 'tcp' else '⬜'} TCP",
            callback_data='proto_set_tcp')],
        [InlineKeyboardButton("🏠 Меню", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🔀 <b>Протокол OpenVPN</b>\n\n"
        f"Текущий: <code>{cur.upper()}</code>\n\n"
        f"Роутеры подхватят новый протокол в следующем цикле (~15 мин).\n"
        f"Протокол пишется в extended config: <code>remote IP PORT {cur}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def proto_set(update: Update, context: ContextTypes.DEFAULT_TYPE, proto: str):
    q = update.callback_query
    await q.answer()
    old = read_protocol()
    write_protocol(proto)
    rr_append_history(f"PROTO: {old} -> {proto}")
    kb = [[InlineKeyboardButton("🔀 Протокол", callback_data='protocol_menu')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await safe_edit_text(q, context,
        f"✅ Протокол изменён: <code>{old.upper()}</code> → <code>{proto.upper()}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  PPTP MANAGEMENT
# =====================================================================

def read_pptp_ip() -> str:
    try:
        with open(RR_PPTP_IP_FILE, "r") as f:
            return f.read().strip()
    except FileNotFoundError:
        return ""

def write_pptp_ip(ip: str):
    atomic_write(RR_PPTP_IP_FILE, ip.strip() + "\n")


async def pptp_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    ip = read_pptp_ip() or "(не задан)"
    clients = load_pptp_clients()
    pptp_synced = auto_ip_state.get("pptp", False)
    isp_mode = auto_ip_state.get("isp_mode", False)
    kb = []
    if not pptp_synced:
        kb.append([InlineKeyboardButton("✏️ Сменить IP", callback_data='pptp_set_ip')])
    kb.extend([
        [InlineKeyboardButton(f"👥 Клиенты ({len(clients)})", callback_data='pptp_clients'),
         InlineKeyboardButton("🔀 Переключить", callback_data='vpn_switch')],
        [InlineKeyboardButton("⚙️ Сервер PPTP", callback_data='pptp_server'),
         InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')],
        [InlineKeyboardButton("🏠 Меню", callback_data='home')],
    ])
    if pptp_synced:
        note = "<i>IP синхронизирован с OVPN (Авто IP)</i>"
    else:
        note = "<i>IP отдельный от OVPN (Авто IP PPTP выкл)</i>"
    isp_info = ""
    if isp_mode and pptp_synced:
        pptp_agts = rr_read_file(RR_PPTP_IP_FILE_AGTS, "").strip() or "—"
        pptp_telekom = rr_read_file(RR_PPTP_IP_FILE_TELEKOM, "").strip() or "—"
        isp_info = f"\n🏢 АГТС PPTP: <code>{pptp_agts}</code>\n📡 Телеком PPTP: <code>{pptp_telekom}</code>"
    await safe_edit_text(q, context,
        f"🔗 <b>PPTP</b>\n\n"
        f"IP (общий): <code>{ip}</code>{isp_info}\n"
        f"Домены: общие с OpenVPN\n"
        f"{note}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_set_ip_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_pptp_ip'] = True
    cur = read_pptp_ip() or "(не задан)"
    await safe_edit_text(q, context,
        f"🔗 <b>PPTP — Сменить IP</b>\n\n"
        f"Текущий: <code>{cur}</code>\n\n"
        f"Введите новый IP адрес:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='pptp_menu')]]))

async def pptp_set_ip_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_pptp_ip', None)
    ip = update.message.text.strip()
    if not is_valid_host(ip):
        await update.message.reply_text("❌ Неверный IP/домен. Формат: 1.2.3.4 или example.com")
        return
    old = read_pptp_ip()
    write_pptp_ip(ip)
    rr_append_history(f"PPTP_IP: {old} -> {ip}")
    kb = [[InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await update.message.reply_text(
        f"✅ PPTP IP изменён: <code>{old}</code> → <code>{ip}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  PPTP SERVER CONFIG
# =====================================================================

async def pptp_server_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    srv = load_pptp_server()
    host = srv.get("host", "(не задан)")
    user = srv.get("user", "root")
    port = srv.get("port", 22)
    vpn_pass = srv.get("vpn_password", "(не задан)")
    kb = [
        [InlineKeyboardButton("✏️ Настроить", callback_data='pptp_srv_setup'),
         InlineKeyboardButton("📦 Установить", callback_data='pptp_install')],
        [InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
    ]
    await safe_edit_text(q, context,
        f"⚙️ <b>PPTP Сервер</b>\n\n"
        f"SSH: <code>{user}@{host}:{port}</code>\n"
        f"VPN пароль: <code>{vpn_pass}</code>\n\n"
        f"Эти данные нужны для управления chap-secrets\n"
        f"и добавления/удаления PPTP клиентов.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_srv_setup_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_pptp_srv'] = True
    await safe_edit_text(q, context,
        "⚙️ <b>Настройка PPTP сервера</b>\n\n"
        "Введите в формате:\n"
        "<code>host password vpn_password</code>\n"
        "или\n"
        "<code>host user password port vpn_password</code>\n\n"
        "Пример: <code>1.2.3.4 rootpass123 vpnpass123</code>\n"
        "или: <code>1.2.3.4 root rootpass123 22 vpnpass123</code>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='pptp_server')]]))

async def pptp_srv_setup_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_pptp_srv', None)
    parts = update.message.text.strip().split()
    if len(parts) == 3:
        srv = {"host": parts[0], "user": "root", "password": parts[1],
               "port": 22, "vpn_password": parts[2]}
    elif len(parts) >= 5:
        srv = {"host": parts[0], "user": parts[1], "password": parts[2],
               "port": int(parts[3]) if parts[3].isdigit() else 22,
               "vpn_password": parts[4]}
    else:
        await update.message.reply_text("❌ Неверный формат. Нужно 3 или 5 параметров.")
        return
    save_pptp_server(srv)
    # Test connection
    ok, out = pptp_ssh_exec("echo ok")
    status = "✅ Подключение успешно" if ok else f"❌ Ошибка: {out}"
    kb = [[InlineKeyboardButton("⚙️ Сервер PPTP", callback_data='pptp_server')]]
    await update.message.reply_text(
        f"✅ PPTP сервер сохранён:\n"
        f"<code>{srv['user']}@{srv['host']}:{srv['port']}</code>\n\n{status}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  PPTP INSTALLER (non-interactive, via SSH)
# =====================================================================

def _build_pptp_install_script(vpn_password: str) -> str:
    """Build a non-interactive PPTP server install script."""
    return r'''#!/bin/bash
set -e

echo "=== PPTP Server Installer (non-interactive) ==="

# 1. Install packages
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get -y -qq install ppp pptpd cron iptables procps net-tools

# 2. Sysctl — enable forwarding
for key in \
    "net.ipv4.ip_forward=1" \
    "net.ipv4.conf.all.accept_redirects=0" \
    "net.ipv4.conf.all.send_redirects=0" \
    "net.ipv4.conf.default.rp_filter=0" \
    "net.ipv4.conf.default.accept_source_route=0" \
    "net.ipv4.conf.default.send_redirects=0" \
    "net.ipv4.icmp_ignore_bogus_error_responses=1"; do
    param="${key%%=*}"
    sed -i -e "/$param/d" /etc/sysctl.conf
    echo "$key" >> /etc/sysctl.conf
done
sysctl -p 2>/dev/null || true

# 3. PPP options
cat > /etc/ppp/options.pptp << 'PPTPOPT'
name pptpd
refuse-eap
refuse-pap
refuse-chap
refuse-mschap
require-mschap-v2
require-mppe
require-mppe-128
auth
proxyarp
lock
nobsdcomp
novj
novjccomp
nolog
nologfd
lcp-echo-interval 30
lcp-echo-failure 5
mtu 1400
mru 1400
ms-dns 8.8.8.8
ms-dns 8.8.4.4
PPTPOPT

# 4. pptpd.conf
cat > /etc/pptpd.conf << 'PPTPDCONF'
option      /etc/ppp/options.pptp
localip     172.16.0.1
remoteip    172.16.0.10-254
PPTPDCONF

# 5. Empty chap-secrets (bot will sync clients)
echo "# Secrets for authentication using CHAP" > /etc/ppp/chap-secrets

# 6. Iptables — auto-detect interface
GATE=$(ip route | grep '^default' | awk '{print $5}' | head -1)
if [ -z "$GATE" ]; then
    echo "ERROR: cannot detect default gateway interface"
    exit 1
fi
echo "Detected interface: $GATE"

# MASQUERADE for VPN subnet
iptables -t nat -C POSTROUTING -s 172.16.0.0/24 -o $GATE -j MASQUERADE 2>/dev/null || \
    iptables -t nat -A POSTROUTING -s 172.16.0.0/24 -o $GATE -j MASQUERADE -m comment --comment "PPTP"

# Forwarding
iptables -C FORWARD -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A FORWARD -j ACCEPT -m comment --comment "PPTP"

# MSS clamping
iptables -t mangle -C FORWARD -p tcp --tcp-flags SYN,RST SYN -j TCPMSS --clamp-mss-to-pmtu -m comment --comment "PPTP" 2>/dev/null || \
    iptables -t mangle -A FORWARD -p tcp --tcp-flags SYN,RST SYN -j TCPMSS --clamp-mss-to-pmtu -m comment --comment "PPTP"

# PPP interfaces
iptables -C INPUT -i ppp+ -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A INPUT -i ppp+ -j ACCEPT -m comment --comment "PPTP"
iptables -C OUTPUT -o ppp+ -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A OUTPUT -o ppp+ -j ACCEPT -m comment --comment "PPTP"

# PPTP port
iptables -C INPUT -p tcp --dport 1723 -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A INPUT -p tcp --dport 1723 -j ACCEPT -m comment --comment "PPTP"
iptables -C OUTPUT -p tcp --sport 1723 -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A OUTPUT -p tcp --sport 1723 -j ACCEPT -m comment --comment "PPTP"

# GRE
iptables -C INPUT -p gre -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A INPUT -p gre -j ACCEPT -m comment --comment "PPTP"
iptables -C OUTPUT -p gre -j ACCEPT -m comment --comment "PPTP" 2>/dev/null || \
    iptables -A OUTPUT -p gre -j ACCEPT -m comment --comment "PPTP"

# Save iptables for reboot
iptables-save > /etc/iptables.rules

# 7. Cron — restore iptables + check pptpd
cat > /etc/ppp/checkserver.sh << 'CHKSRV'
#!/bin/bash
pgrep pptpd >/dev/null || systemctl restart pptpd
CHKSRV
chmod +x /etc/ppp/checkserver.sh

RESTOREPATH=$(which iptables-restore)
(crontab -l 2>/dev/null; echo "@reboot $RESTOREPATH < /etc/iptables.rules >/dev/null 2>&1") | sort -u | crontab -
(crontab -l 2>/dev/null; echo "*/5 * * * * /etc/ppp/checkserver.sh >/dev/null 2>&1") | sort -u | crontab -

# 8. Start
systemctl enable pptpd 2>/dev/null || true
systemctl restart pptpd

echo "=== PPTP INSTALL OK ==="
'''


async def pptp_install_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show confirmation before installing PPTP on server."""
    q = update.callback_query
    await q.answer()
    srv = load_pptp_server()
    if not srv.get("host"):
        await safe_edit_text(q, context,
            "❌ Сначала настройте сервер через ✏️ Настроить.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("⚙️ Сервер PPTP", callback_data='pptp_server')]]))
        return
    host = srv.get("host")
    kb = [
        [InlineKeyboardButton("✅ Да, установить", callback_data='pptp_install_go')],
        [InlineKeyboardButton("◀ Назад", callback_data='pptp_server')],
    ]
    await safe_edit_text(q, context,
        f"📦 <b>Установка PPTP сервера</b>\n\n"
        f"Сервер: <code>{host}</code>\n\n"
        f"Будет установлено:\n"
        f"• pptpd + ppp\n"
        f"• iptables (NAT, GRE, forwarding)\n"
        f"• sysctl (ip_forward)\n"
        f"• cron (автозапуск)\n"
        f"• подсеть 172.16.0.0/24\n\n"
        f"После установки клиенты будут синхронизированы автоматически.\n\n"
        f"⚠️ Убедитесь что сервер <b>чистый</b> (Ubuntu/Debian).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def pptp_install_run(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Run non-interactive PPTP install on the configured server."""
    q = update.callback_query
    await q.answer()
    srv = load_pptp_server()
    if not srv.get("host"):
        await safe_edit_text(q, context, "❌ PPTP сервер не настроен.")
        return

    await safe_edit_text(q, context,
        "⏳ <b>Установка PPTP...</b>\nЭто может занять 1-2 минуты.",
        parse_mode="HTML")

    vpn_pass = srv.get("vpn_password", "pass123")
    script = _build_pptp_install_script(vpn_pass)

    # Upload and run the script
    ok, out = pptp_ssh_exec(
        f"cat > /tmp/pptp_install.sh << 'INSTEOF'\n{script}INSTEOF\n"
        f"chmod +x /tmp/pptp_install.sh && bash /tmp/pptp_install.sh 2>&1; "
        f"rm -f /tmp/pptp_install.sh"
    )

    if ok and "PPTP INSTALL OK" in (out or ""):
        # Auto-sync clients if any exist
        clients = load_pptp_clients()
        sync_msg = ""
        if clients:
            lines = [f"{cn} pptpd {vpn_pass} {ip}" for cn, ip in
                     sorted(clients.items(), key=lambda x: x[1])]
            content = "\\n".join(lines)
            cmd = (
                f'echo "# Secrets for authentication using CHAP" > /etc/ppp/chap-secrets && '
                f'printf "{content}\\n" >> /etc/ppp/chap-secrets'
            )
            s_ok, _ = pptp_ssh_exec(cmd)
            if s_ok:
                sync_msg = f"\n🔄 Синхронизировано {len(clients)} клиентов."
            else:
                sync_msg = "\n⚠️ Не удалось синхронизировать клиентов."

        rr_append_history(f"PPTP_INSTALL: {srv['host']}")
        kb = [[InlineKeyboardButton("⚙️ Сервер PPTP", callback_data='pptp_server')]]
        # Show last 15 lines of output
        tail = "\n".join((out or "").strip().split("\n")[-15:])
        await safe_edit_text(q, context,
            f"✅ <b>PPTP установлен!</b>\n\n"
            f"<pre>{_html_escape(tail)}</pre>{sync_msg}",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        kb = [[InlineKeyboardButton("⚙️ Сервер PPTP", callback_data='pptp_server')]]
        tail = "\n".join((out or "no output").strip().split("\n")[-20:])
        await safe_edit_text(q, context,
            f"❌ <b>Ошибка установки</b>\n\n<pre>{_html_escape(tail)}</pre>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  PPTP CLIENTS (chap-secrets management)
# =====================================================================

_PPTP_PAGE_SIZE = 20

def _pptp_clients_page_kb(clients: dict, page: int):
    """Build paginated PPTP clients list with nav buttons."""
    lines_all = [f"  <code>{cn}</code> → <code>{ip}</code>" for cn, ip in
                 sorted(clients.items(), key=lambda x: x[1])]
    total_pages = max(1, (len(lines_all) + _PPTP_PAGE_SIZE - 1) // _PPTP_PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    start = page * _PPTP_PAGE_SIZE
    page_lines = lines_all[start:start + _PPTP_PAGE_SIZE]
    clist = "\n".join(page_lines) if page_lines else "  <i>пусто</i>"
    kb = []
    if total_pages > 1:
        nav = []
        if page > 0:
            nav.append(InlineKeyboardButton("◀️", callback_data=f'pptp_cl_pg_{page-1}'))
        nav.append(InlineKeyboardButton(f"{page+1}/{total_pages}", callback_data="noop"))
        if page < total_pages - 1:
            nav.append(InlineKeyboardButton("▶️", callback_data=f'pptp_cl_pg_{page+1}'))
        kb.append(nav)
    kb.extend([
        [InlineKeyboardButton("➕ Добавить", callback_data='pptp_cl_add'),
         InlineKeyboardButton("➕ Все роутеры", callback_data='pptp_cl_bulk')],
        [InlineKeyboardButton("🗑 Удалить", callback_data='pptp_cl_del'),
         InlineKeyboardButton("🔄 Синхр.", callback_data='pptp_cl_sync')],
        [InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
    ])
    text = f"👥 <b>PPTP Клиенты</b> ({len(clients)})\n\n{clist}"
    return text, InlineKeyboardMarkup(kb)

async def pptp_clients_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    clients = load_pptp_clients()
    page = context.user_data.get('pptp_cl_page', 0)
    text, kb = _pptp_clients_page_kb(clients, page)
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=kb)

async def _pptp_clients_page(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = int(q.data.split('_')[-1])
    context.user_data['pptp_cl_page'] = page
    clients = load_pptp_clients()
    text, kb = _pptp_clients_page_kb(clients, page)
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=kb)

async def pptp_cl_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show SSH routers not yet in PPTP clients for selection."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    clients = load_pptp_clients()
    available = [cn for cn in sorted(routers.keys(), key=_natural_key)
                 if cn not in clients]
    if not available:
        await safe_edit_text(q, context, "Все SSH роутеры уже добавлены в PPTP.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    kb = [[InlineKeyboardButton(cn, callback_data=f'pptp_cl_add1:{cn}')]
          for cn in available]
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')])
    await safe_edit_text(q, context,
        "➕ <b>Добавить PPTP клиента</b>\n\nВыберите роутер:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_cl_add_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    clients = load_pptp_clients()
    if cn in clients:
        await safe_edit_text(q, context, f"{cn} уже в списке ({clients[cn]})")
        return
    ip = next_pptp_ip(clients)
    if not ip:
        await safe_edit_text(q, context, "❌ Нет свободных IP в пуле.")
        return
    srv = load_pptp_server()
    vpn_pass = srv.get("vpn_password", "pass123")
    # Add to chap-secrets on PPTP server
    cmd = (f'grep -q "^{cn} " /etc/ppp/chap-secrets && '
           f'sed -i "s/^{cn} .*/{cn} pptpd {vpn_pass} {ip}/" /etc/ppp/chap-secrets || '
           f'echo "{cn} pptpd {vpn_pass} {ip}" >> /etc/ppp/chap-secrets')
    ok, out = pptp_ssh_exec(cmd)
    if not ok:
        await safe_edit_text(q, context, f"❌ Ошибка SSH: {out}",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    clients[cn] = ip
    save_pptp_clients(clients)
    rr_append_history(f"PPTP_CLIENT_ADD: {cn} -> {ip}")
    kb = [[InlineKeyboardButton("👥 Клиенты", callback_data='pptp_clients')]]
    await safe_edit_text(q, context,
        f"✅ <b>{cn}</b> добавлен: <code>{ip}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_cl_bulk(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Add all SSH routers as PPTP clients at once."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    clients = load_pptp_clients()
    srv = load_pptp_server()
    if not srv.get("host"):
        await safe_edit_text(q, context, "❌ PPTP сервер не настроен.")
        return
    vpn_pass = srv.get("vpn_password", "pass123")
    added = []
    for cn in sorted(routers.keys(), key=_natural_key):
        if cn in clients:
            continue
        ip = next_pptp_ip(clients)
        if not ip:
            break
        clients[cn] = ip
        added.append(f"{cn} pptpd {vpn_pass} {ip}")
    if not added:
        await safe_edit_text(q, context, "Все роутеры уже добавлены.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    # Bulk add to chap-secrets
    lines_str = "\\n".join(added)
    cmd = f'printf "{lines_str}\\n" >> /etc/ppp/chap-secrets'
    ok, out = pptp_ssh_exec(cmd)
    if not ok:
        await safe_edit_text(q, context, f"❌ Ошибка SSH: {out}")
        return
    save_pptp_clients(clients)
    rr_append_history(f"PPTP_BULK_ADD: {len(added)} clients")
    kb = [[InlineKeyboardButton("👥 Клиенты", callback_data='pptp_clients')]]
    await safe_edit_text(q, context,
        f"✅ Добавлено <b>{len(added)}</b> клиентов в chap-secrets.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_cl_sync(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Re-write chap-secrets on PPTP server from local pptp_clients list."""
    q = update.callback_query
    await q.answer()
    clients = load_pptp_clients()
    if not clients:
        await safe_edit_text(q, context, "Список клиентов пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    srv = load_pptp_server()
    if not srv.get("host"):
        await safe_edit_text(q, context, "❌ PPTP сервер не настроен.")
        return
    vpn_pass = srv.get("vpn_password", "pass123")
    # Build full chap-secrets content
    lines = [f"{cn} pptpd {vpn_pass} {ip}" for cn, ip in
             sorted(clients.items(), key=lambda x: x[1])]
    content = "\\n".join(lines)
    # Overwrite chap-secrets (keep header comment)
    cmd = (
        f'echo "# Secrets for authentication using CHAP" > /etc/ppp/chap-secrets && '
        f'printf "{content}\\n" >> /etc/ppp/chap-secrets'
    )
    ok, out = pptp_ssh_exec(cmd)
    if not ok:
        await safe_edit_text(q, context, f"❌ Ошибка SSH: {out}",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    rr_append_history(f"PPTP_SYNC: {len(clients)} clients to chap-secrets")
    kb = [[InlineKeyboardButton("👥 Клиенты", callback_data='pptp_clients')]]
    await safe_edit_text(q, context,
        f"✅ Синхронизировано <b>{len(clients)}</b> клиентов в chap-secrets на сервере.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_cl_del_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    clients = load_pptp_clients()
    if not clients:
        await safe_edit_text(q, context, "Список пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')]]))
        return
    kb = [[InlineKeyboardButton(f"🗑 {cn} ({ip})", callback_data=f'pptp_cl_rm:{cn}')]
          for cn, ip in sorted(clients.items(), key=lambda x: x[1])]
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='pptp_clients')])
    await safe_edit_text(q, context,
        "🗑 <b>Удалить PPTP клиента</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def pptp_cl_remove(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    clients = load_pptp_clients()
    ip = clients.pop(cn, None)
    if ip is None:
        await safe_edit_text(q, context, "Клиент не найден.")
        return
    # Remove from chap-secrets
    cmd = f'sed -i "/^{cn} /d" /etc/ppp/chap-secrets'
    ok, out = pptp_ssh_exec(cmd)
    save_pptp_clients(clients)
    rr_append_history(f"PPTP_CLIENT_DEL: {cn} ({ip})")
    status = "✅" if ok else f"⚠️ chap-secrets: {out}"
    kb = [[InlineKeyboardButton("👥 Клиенты", callback_data='pptp_clients')]]
    await safe_edit_text(q, context,
        f"{status} <b>{cn}</b> ({ip}) удалён.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  TM BYPASS ROUTES (vpnc_script.sh management)
# =====================================================================

async def tm_bypass_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show current TM bypass routes + management buttons."""
    q = update.callback_query
    await q.answer()
    routes = load_tm_bypass_routes()
    lines = "\n".join(f"  {i+1}. <code>{r}</code>" for i, r in enumerate(routes))
    if not lines:
        lines = "  <i>(пусто)</i>"
    kb = [
        [InlineKeyboardButton("➕ Добавить", callback_data='tmb_add'),
         InlineKeyboardButton("🗑 Удалить", callback_data='tmb_del')],
        [InlineKeyboardButton("📤 Залить на один", callback_data='tmb_deploy_pick'),
         InlineKeyboardButton("📤 Залить на все", callback_data='tmb_deploy_all')],
        [InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
    ]
    await safe_edit_text(q, context,
        f"🛡 <b>TM Обход — маршруты</b>\n\n"
        f"Маршруты ({len(routes)}):\n{lines}\n\n"
        f"<i>Эти маршруты добавляются в vpnc_script.sh\n"
        f"и направляют трафик к TM-сервисам в обход VPN.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def tmb_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Prompt to enter a new CIDR route."""
    q = update.callback_query
    await q.answer()
    context.user_data['await_tmb_add'] = True
    await safe_edit_text(q, context,
        "🛡 <b>TM Обход — Добавить маршрут</b>\n\n"
        "Введите подсеть в формате CIDR:\n"
        "Пример: <code>95.85.96.0/19</code>\n\n"
        "Можно несколько через пробел или каждый с новой строки.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='tm_bypass')]]))


async def tmb_add_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive new CIDR route(s) from user."""
    context.user_data.pop('await_tmb_add', None)
    text = update.message.text.strip()
    # Split by whitespace and newlines
    new_routes = [r.strip() for r in text.replace("\n", " ").split() if r.strip()]
    routes = load_tm_bypass_routes()
    added = []
    errors = []
    for r in new_routes:
        # Basic CIDR validation
        if "/" not in r:
            errors.append(r)
            continue
        parts = r.split("/")
        if len(parts) != 2:
            errors.append(r)
            continue
        octets = parts[0].split(".")
        if len(octets) != 4:
            errors.append(r)
            continue
        try:
            for o in octets:
                v = int(o)
                if v < 0 or v > 255:
                    raise ValueError
            prefix = int(parts[1])
            if prefix < 0 or prefix > 32:
                raise ValueError
        except ValueError:
            errors.append(r)
            continue
        if r in routes:
            errors.append(f"{r} (дубль)")
            continue
        routes.append(r)
        added.append(r)
    if added:
        save_tm_bypass_routes(routes)
        rr_append_history(f"TMB_ADD: {', '.join(added)}")
    msg = ""
    if added:
        msg += f"✅ Добавлено: {', '.join(added)}\n"
    if errors:
        msg += f"⚠️ Пропущено: {', '.join(errors)}\n"
    if not added and not errors:
        msg = "❌ Ничего не добавлено."
    kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
    await update.message.reply_text(msg.strip(),
        reply_markup=InlineKeyboardMarkup(kb))


async def tmb_del_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show list of routes as buttons for deletion."""
    q = update.callback_query
    await q.answer()
    routes = load_tm_bypass_routes()
    if not routes:
        kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
        await safe_edit_text(q, context, "Список маршрутов пуст.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, r in enumerate(routes):
        kb.append([InlineKeyboardButton(f"❌ {r}", callback_data=f'tmb_del_{i}')])
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='tm_bypass')])
    await safe_edit_text(q, context,
        "🗑 <b>Удалить маршрут</b>\n\nНажмите на маршрут для удаления:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def tmb_del_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    """Delete route by index."""
    q = update.callback_query
    await q.answer()
    routes = load_tm_bypass_routes()
    if idx < 0 or idx >= len(routes):
        await safe_edit_text(q, context, "❌ Маршрут не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]))
        return
    removed = routes.pop(idx)
    save_tm_bypass_routes(routes)
    rr_append_history(f"TMB_DEL: {removed}")
    kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
    await safe_edit_text(q, context,
        f"✅ Удалён: <code>{removed}</code>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def tmb_deploy_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show list of PPTP routers to deploy vpnc_script.sh to."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    pptp_routers = {cn: r for cn, r in routers.items() if r.get("vpn_type") == "pptp"}
    if not pptp_routers:
        kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
        await safe_edit_text(q, context, "❌ Нет роутеров на PPTP.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for cn in sorted(pptp_routers.keys()):
        kb.append([InlineKeyboardButton(f"📤 {cn}", callback_data=f'tmb_dep_{cn}')])
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='tm_bypass')])
    await safe_edit_text(q, context,
        "📤 <b>Залить vpnc_script.sh</b>\n\nВыберите роутер:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def _tmb_deploy_to_router(cn: str) -> tuple:
    """Deploy vpnc_script.sh to a single PPTP router. Returns (ok, msg)."""
    script_content = _build_vpnc_script()
    cron_cmd = _vpnc_cron_cmd()
    cmd = (
        f"cat > /etc/storage/vpnc_script.sh << 'VPNCEOF'\n{script_content}VPNCEOF\n"
        f"chmod +x /etc/storage/vpnc_script.sh && "
        f"{cron_cmd} ; "
        f"mtd_storage.sh save 2>/dev/null; "
        f"sh /etc/storage/vpnc_script.sh 2>/dev/null; "
        f"echo VPNC_DEPLOY_OK"
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "VPNC_DEPLOY_OK" in (out or ""):
        return True, "✅"
    return False, out or "no output"


async def tmb_deploy_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Deploy vpnc_script.sh to a single router."""
    q = update.callback_query
    await q.answer()
    await safe_edit_text(q, context,
        f"⏳ Заливаю vpnc_script.sh на <b>{cn}</b>...",
        parse_mode="HTML")
    ok, msg = await _tmb_deploy_to_router(cn)
    rr_append_history(f"TMB_DEPLOY: {cn} -> {'OK' if ok else 'FAIL'}")
    if ok:
        kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
        await safe_edit_text(q, context,
            f"✅ <b>{cn}</b> — vpnc_script.sh залит и сохранён.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
        await safe_edit_text(q, context,
            f"❌ <b>{cn}</b> — ошибка:\n<pre>{_html_escape(msg)}</pre>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def tmb_deploy_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Deploy vpnc_script.sh to ALL PPTP routers."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    pptp_routers = sorted(cn for cn, r in routers.items() if r.get("vpn_type") == "pptp")
    if not pptp_routers:
        kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
        await safe_edit_text(q, context, "❌ Нет роутеров на PPTP.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    await safe_edit_text(q, context,
        f"⏳ Заливаю vpnc_script.sh на <b>{len(pptp_routers)}</b> роутер(ов)...",
        parse_mode="HTML")
    ok_list = []
    fail_list = []
    for cn in pptp_routers:
        ok, msg = await _tmb_deploy_to_router(cn)
        if ok:
            ok_list.append(cn)
        else:
            fail_list.append(f"{cn}: {msg}")
    rr_append_history(f"TMB_DEPLOY_ALL: {len(ok_list)} ok, {len(fail_list)} fail")
    result = f"📤 <b>Результат деплоя vpnc_script.sh</b>\n\n"
    if ok_list:
        result += f"✅ Успешно ({len(ok_list)}): {', '.join(ok_list)}\n"
    if fail_list:
        result += f"❌ Ошибки ({len(fail_list)}):\n"
        for f_line in fail_list:
            result += f"  • {_html_escape(f_line)}\n"
    if not fail_list:
        result += "\n🎉 Все роутеры обновлены!"
    kb = [[InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')]]
    await safe_edit_text(q, context, result,
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  VPN SWITCHER (OpenVPN ↔ PPTP)
# =====================================================================

async def vpn_switch_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    kb = [
        [InlineKeyboardButton("→ PPTP", callback_data='vpn_to_pptp'),
         InlineKeyboardButton("→ OpenVPN", callback_data='vpn_to_ovpn')],
        [InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
    ]
    await safe_edit_text(q, context,
        "🔀 <b>Переключить VPN</b>\n\n"
        "Выберите направление, потом роутер(ы).\n"
        "Переключение идёт по SSH, соединение оборвётся\n"
        "и роутер подключится к новому VPN.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def vpn_switch_select(update: Update, context: ContextTypes.DEFAULT_TYPE, target_type: str):
    """Show routers to switch. target_type = 'pptp' or 'openvpn'."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    # Show routers currently on the OPPOSITE type
    items = []
    for cn in sorted(routers.keys(), key=_natural_key):
        cur = routers[cn].get("vpn_type", "openvpn")
        if target_type == "pptp" and cur != "pptp":
            items.append(cn)
        elif target_type == "openvpn" and cur == "pptp":
            items.append(cn)
    if not items:
        label = "PPTP" if target_type == "pptp" else "OpenVPN"
        await safe_edit_text(q, context,
            f"Нет роутеров для переключения на {label}.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='vpn_switch')]]))
        return
    kb = [[InlineKeyboardButton(cn, callback_data=f'vpn_sw_{target_type}:{cn}')]
          for cn in items]
    kb.append([InlineKeyboardButton("🔄 ВСЕ", callback_data=f'vpn_sw_{target_type}:__all__')])
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='vpn_switch')])
    label = "PPTP" if target_type == "pptp" else "OpenVPN"
    await safe_edit_text(q, context,
        f"🔀 <b>Переключить → {label}</b>\n\nВыберите роутер:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def vpn_switch_exec(update: Update, context: ContextTypes.DEFAULT_TYPE,
                          target_type: str, cn: str):
    q = update.callback_query
    await q.answer()
    routers = load_routers()

    if cn == '__all__':
        targets = [c for c in sorted(routers.keys(), key=_natural_key)
                   if (target_type == "pptp" and routers[c].get("vpn_type", "openvpn") != "pptp")
                   or (target_type == "openvpn" and routers[c].get("vpn_type") == "pptp")]
    else:
        targets = [cn]

    if not targets:
        await safe_edit_text(q, context, "Нет роутеров для переключения.")
        return

    msg = await context.bot.send_message(
        chat_id=q.message.chat_id,
        text=f"🔀 Переключаю {len(targets)} роутер(ов) → {target_type.upper()}...")

    results = []
    pptp_ip_text = read_pptp_ip()
    srv = load_pptp_server()
    vpn_pass = srv.get("vpn_password", "pass123")
    clients = load_pptp_clients()

    for c in targets:
        r = routers.get(c)
        if not r:
            results.append(f"❌ {c}: не найден")
            continue
        ip = get_router_ip(c)
        if not ip:
            results.append(f"🔴 {c}: нет IP")
            continue

        if target_type == "pptp":
            if c not in clients:
                results.append(f"⚠️ {c}: нет PPTP аккаунта (добавьте в Клиенты)")
                continue
            # Switch to PPTP: set type, peer, user, pass, restart
            # Padavan: vpnc_type 0=PPTP, 1=L2TP, 2=OpenVPN
            cmd = (f'nvram set vpnc_type=0 ; '
                   f'nvram set vpnc_peer="{pptp_ip_text}" ; '
                   f'nvram set vpnc_user="{c}" ; '
                   f'nvram set vpnc_pass="{vpn_pass}" ; '
                   f'nvram commit ; '
                   f'sleep 1 ; /sbin/restart_vpn_client')
        else:
            # Switch to OpenVPN: set type, recreate ovpnc.script (PPTP deletes it), restart
            # Padavan: vpnc_type 0=PPTP, 1=L2TP, 2=OpenVPN
            cmd = (f'nvram set vpnc_type=2 ; '
                   f'nvram commit ; '
                   # ovpnc.script is deleted when PPTP mode runs; OpenVPN needs it for up/down
                   f'printf \'#!/bin/sh\\n/sbin/restart_dhcpd 2>/dev/null\\n'
                   f'logger -t vpnc-script "$1 $script_type"\\nexit 0\\n\' '
                   f'> /etc/openvpn/client/ovpnc.script ; '
                   f'chmod +x /etc/openvpn/client/ovpnc.script ; '
                   f'sleep 1 ; /sbin/restart_vpn_client')

        ok, out = router_ssh_exec(c, cmd)
        # Update vpn_type in routers.json
        if target_type == "pptp":
            routers[c]["vpn_type"] = "pptp"
            routers[c]["vpn_type_ts"] = time.time()
        else:
            routers[c].pop("vpn_type", None)  # default = openvpn
            routers[c].pop("vpn_type_ts", None)

        if ok or "таймаут" in out.lower():
            results.append(f"✅ {c}: команда отправлена")
        else:
            results.append(f"❌ {c}: {out[:80]}")

    save_routers(routers)
    report = "\n".join(results)
    kb = [[InlineKeyboardButton("🔀 Переключатель", callback_data='vpn_switch')],
          [InlineKeyboardButton("🏠 Меню", callback_data='home')]]
    await msg.edit_text(
        f"🔀 <b>Переключение → {target_type.upper()}</b>\n\n{report}\n\n"
        f"<i>SSH может оборваться — это нормально.\n"
        f"Роутеры подключатся к новому VPN через ~30 сек.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  EMERGENCY OEC RECOVERY
# =====================================================================

async def emergency_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    enabled = is_emergency_enabled()
    pptp_emg = is_pptp_emergency_enabled()
    oec = read_emergency_oec()
    status = "🟢 ВКЛ — роутеры применят на след. кроне" if enabled else "🔴 ВЫКЛ"
    pptp_status = "🟢 ВКЛ — PPTP роутеры переключатся на OpenVPN" if pptp_emg else "🔴 ВЫКЛ"
    preview = f"<pre>{escape(oec[:500])}</pre>" if oec else "<i>не задан</i>"
    toggle_btn = "🔴 Выключить" if enabled else "🟢 Включить"
    toggle_cb = "emg_off" if enabled else "emg_on"
    pptp_toggle_btn = "🔴 Выкл PPTP→OVPN" if pptp_emg else "🟢 Вкл PPTP→OVPN"
    pptp_toggle_cb = "pptp_emg_off" if pptp_emg else "pptp_emg_on"
    kb = [
        [InlineKeyboardButton("✏️ Редактировать", callback_data='emg_edit')],
        [InlineKeyboardButton(toggle_btn, callback_data=toggle_cb)],
        [InlineKeyboardButton("📡 Применить к одному", callback_data='emg_apply_one')],
        [InlineKeyboardButton(pptp_toggle_btn, callback_data=pptp_toggle_cb)],
        [InlineKeyboardButton("🏠 Меню", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🛟 <b>Аварийный конфиг</b>\n\n"
        f"OpenVPN: {status}\n"
        f"PPTP→OVPN: {pptp_status}\n\n"
        f"Конфиг:\n{preview}\n\n"
        f"<i>OpenVPN аварийка — перезаписывает расширенный конфиг.\n"
        f"PPTP→OVPN — переключает PPTP роутеры на OpenVPN\n"
        f"(если провайдер заблокировал PPTP).</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def emergency_edit_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    cur = read_emergency_oec()
    context.user_data['await_emg_edit'] = True
    text = (
        "✏️ <b>Аварийный конфиг — редактирование</b>\n\n"
        "Введите полный текст расширенной конфигурации\n"
        "(remote, scramble и т.д. — без сертификатов).\n\n"
        "Этот текст полностью заменит расширенный конфиг\n"
        "на роутерах при включении аварийного режима.\n\n"
    )
    if cur:
        text += f"Текущий:\n<pre>{escape(cur[:800])}</pre>"
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='emergency')]]))

async def emergency_edit_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_emg_edit', None)
    text = update.message.text.strip()
    if not text:
        await update.message.reply_text("❌ Пустой конфиг.")
        return
    write_emergency_oec(text)
    rr_append_history(f"EMERGENCY_OEC_EDIT")
    kb = [[InlineKeyboardButton("🛟 Аварийный", callback_data='emergency')]]
    await update.message.reply_text(
        f"✅ Аварийный конфиг сохранён:\n<pre>{escape(text[:500])}</pre>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def emergency_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, enable: bool):
    q = update.callback_query
    await q.answer()
    if enable:
        oec = read_emergency_oec()
        if not oec:
            await safe_edit_text(q, context,
                "❌ Сначала задайте аварийный конфиг (✏️ Редактировать).",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀ Назад", callback_data='emergency')]]))
            return
        # Confirmation step
        kb = [
            [InlineKeyboardButton("✅ Да, включить", callback_data='emg_on_confirm')],
            [InlineKeyboardButton("◀ Отмена", callback_data='emergency')],
        ]
        await safe_edit_text(q, context,
            "⚠️ <b>Включить аварийный режим?</b>\n\n"
            "Все роутеры на следующем кроне:\n"
            "• Полностью сотрут расширенный конфиг\n"
            "• Запишут аварийный конфиг\n"
            "• Переключатся на OpenVPN\n"
            "• Перезапустят VPN\n\n"
            "Белые ключи будут стёрты из расширенного конфига!",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    set_emergency_flag(False)
    rr_append_history("EMERGENCY_OFF")
    await emergency_menu(update, context)

async def emergency_on_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_emergency_flag(True)
    rr_append_history("EMERGENCY_ON")
    await emergency_menu(update, context)

async def emg_apply_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router list to apply emergency config via SSH."""
    q = update.callback_query
    await q.answer()
    oec = read_emergency_oec()
    if not oec:
        await safe_edit_text(q, context,
            "❌ Сначала задайте аварийный конфиг.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀ Назад", callback_data='emergency')]]))
        return
    routers = load_routers()
    kb = [[InlineKeyboardButton(cn, callback_data=f'emg_apply:{cn}')]
          for cn in sorted(routers.keys(), key=_natural_key)]
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='emergency')])
    await safe_edit_text(q, context,
        "📡 <b>Применить аварийный конфиг</b>\n\n"
        "Выберите роутер (через SSH):",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def emg_apply_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, f"❌ {cn} не найден.")
        return
    ip = get_router_ip(cn)
    if not ip:
        await safe_edit_text(q, context, f"🔴 {cn}: нет IP для SSH.")
        return
    oec = read_emergency_oec()
    if not oec:
        await safe_edit_text(q, context, "❌ Аварийный конфиг не задан.")
        return

    # Get first domain from domain_list for wget
    domains_raw = rr_read_file(RR_DOMAIN_LIST_FILE, "").strip()
    first_domain = ""
    for line in domains_raw.splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            first_domain = line
            break
    if not first_domain:
        await safe_edit_text(q, context, "❌ Нет доменов в domain_list.txt")
        return
    cmd = (
        f'wget -q -O /etc/storage/openvpn/client/client.conf '
        f'http://{first_domain}/router/emergency_oec.txt && '
        f'mtd_storage.sh save 2>/dev/null ; '
        f'nvram set vpnc_type=2 2>/dev/null ; '  # Padavan: 0=PPTP, 1=L2TP, 2=OpenVPN
        f'nvram commit 2>/dev/null ; '
        f'sleep 1 && /sbin/restart_vpn_client && echo EMG_OK'
    )
    ok, out = router_ssh_exec(cn, cmd)
    # Update vpn_type
    routers[cn].pop("vpn_type", None)  # back to openvpn
    save_routers(routers)
    rr_append_history(f"EMERGENCY_APPLY: {cn}")

    if ok or "EMG_OK" in out:
        status = f"✅ <b>{cn}</b>: аварийный конфиг применён"
    else:
        status = f"⚠️ <b>{cn}</b>: команда отправлена\n{escape(out[:200])}"

    kb = [[InlineKeyboardButton("📡 Ещё роутер", callback_data='emg_apply_one')],
          [InlineKeyboardButton("🛟 Аварийный", callback_data='emergency')]]
    await safe_edit_text(q, context, status,
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def rr_history(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    hist = rr_read_history()
    safe = _html_escape(hist)
    await safe_edit_text(q, context, f"<b>📋 История IP:</b>\n<pre>{safe}</pre>", parse_mode="HTML")

async def rr_ip_scan_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    current = rr_read_flag(RR_IP_SCAN_FLAG)
    new_val = not current
    rr_write_flag(RR_IP_SCAN_FLAG, new_val)
    state = "OFF (disabled)" if new_val else "ON (enabled)"
    await safe_edit_text(q, context, f"IP scan: {state}")

async def rr_port_scan_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    current = rr_read_flag(RR_PORT_SCAN_FLAG)
    new_val = not current
    rr_write_flag(RR_PORT_SCAN_FLAG, new_val)
    state = "OFF (disabled)" if new_val else "ON (enabled)"
    await safe_edit_text(q, context, f"Port scan: {state}")

async def rr_domains_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    domains = rr_read_domains()
    if not domains:
        text = "Список доменов пуст."
    else:
        numbered = "\n".join(f"{i+1}. {d}" for i, d in enumerate(domains))
        text = f"<b>🌐 Домены:</b>\n<pre>{numbered}</pre>"
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("➕ Добавить", callback_data="rr_dom_add"),
         InlineKeyboardButton("➖ Удалить", callback_data="rr_dom_remove")],
        [InlineKeyboardButton("🏠 Меню", callback_data="home")]
    ])
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=kb)

async def rr_dom_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    context.user_data['await_rr_domain_add'] = True
    await safe_edit_text(q, context, "Введите домен (например: my-domain.com):",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]))

async def rr_dom_add_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_rr_domain_add'): return
    text = update.message.text.strip()
    if not RR_DOMAIN_RE.match(text):
        await update.message.reply_text("Неверный формат домена. Повторите:")
        return
    domains = rr_read_domains()
    if text in domains:
        await update.message.reply_text(f"{text} уже в списке.")
        context.user_data.pop('await_rr_domain_add', None)
        return
    domains.append(text)
    rr_write_domains(domains)
    rr_append_history(f"domain added: {text}")
    context.user_data.pop('await_rr_domain_add', None)
    await update.message.reply_text(f"✅ Добавлен: {text}")

async def rr_dom_remove_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    domains = rr_read_domains()
    if not domains:
        await safe_edit_text(q, context, "Список пуст."); return
    kb = InlineKeyboardMarkup(
        [[InlineKeyboardButton(f"🗑 {d}", callback_data=f"rr_dom_del:{d}")] for d in domains]
        + [[InlineKeyboardButton("❌ Отмена", callback_data="rr_cancel")]]
    )
    await safe_edit_text(q, context, "Выберите домен для удаления:", reply_markup=kb)

async def rr_dom_remove_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, domain: str):
    q = update.callback_query; await q.answer()
    domains = rr_read_domains()
    if domain in domains:
        domains.remove(domain)
        rr_write_domains(domains)
        rr_append_history(f"domain removed: {domain}")
        await safe_edit_text(q, context, f"✅ Удалён: {domain}")
    else:
        await safe_edit_text(q, context, f"{domain} не найден.")

async def rr_push_domains(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show current vs new domains and offer router selection."""
    q = update.callback_query; await q.answer()
    new_domains = rr_read_domains()
    if not new_domains:
        await safe_edit_text(q, context, "❌ Список доменов пуст.")
        return
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "❌ Список роутеров пуст.")
        return
    online = get_online_clients()
    # Fetch current domains from first online router
    old_domains_text = "—"
    for cn in online:
        if cn in routers:
            ok, out = await asyncio.to_thread(
                router_ssh_exec, cn,
                'cat /etc/storage/remote_domains.list 2>/dev/null || echo "(файл не найден)"')
            if ok and out.strip():
                old_lines = [l.strip() for l in out.strip().splitlines() if l.strip()]
                old_domains_text = "\n".join(f"  {i+1}. {d}" for i, d in enumerate(old_lines))
                context.user_data['push_dom_old'] = old_lines
            break
    new_text = "\n".join(f"  {i+1}. {d}" for i, d in enumerate(new_domains))
    context.user_data['push_dom_new'] = new_domains
    context.user_data['push_dom_selected'] = set()
    cnt_online = sum(1 for cn in routers if cn in online)
    kb = [
        [InlineKeyboardButton(f"🌐 Все роутеры ({len(routers)})", callback_data='push_dom_all')],
        [InlineKeyboardButton("🖥 Один роутер", callback_data='push_dom_one')],
        [InlineKeyboardButton("☑️ Несколько", callback_data='push_dom_multi')],
        [InlineKeyboardButton("❌ Отмена", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"📤 <b>Обновить домены на роутерах</b>\n\n"
        f"<b>Сейчас на роутерах:</b>\n<pre>{old_domains_text}</pre>\n\n"
        f"<b>Новый список:</b>\n<pre>{new_text}</pre>\n\n"
        f"Онлайн: <b>{cnt_online}/{len(routers)}</b>\n\n"
        f"Выберите роутеры:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def rr_push_dom_select_one(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        kb.append([InlineKeyboardButton(f"{icon} {cn}", callback_data=f'push_dom_run:{cn}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='rr_push_domains')])
    await safe_edit_text(q, context, "🖥 Выберите роутер:", reply_markup=InlineKeyboardMarkup(kb))


async def rr_push_dom_select_multi(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('push_dom_selected', set())
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "⬜"
        kb.append([InlineKeyboardButton(f"{check} {icon} {cn}", callback_data=f'push_dom_tog:{cn}')])
    kb.append([InlineKeyboardButton(f"✅ Применить ({len(selected)})", callback_data='push_dom_go_sel')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='rr_push_domains')])
    await safe_edit_text(q, context, "☑️ Выберите роутеры:", reply_markup=InlineKeyboardMarkup(kb))


async def rr_push_dom_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query; await q.answer()
    selected = context.user_data.get('push_dom_selected', set())
    if cn in selected:
        selected.discard(cn)
    else:
        selected.add(cn)
    context.user_data['push_dom_selected'] = selected
    await rr_push_dom_select_multi(update, context)


async def _rr_push_dom_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, targets: list):
    """Execute domain push to given list of router CNs."""
    q = update.callback_query
    domains = context.user_data.get('push_dom_new', rr_read_domains())
    if not domains:
        await safe_edit_text(q, context, "❌ Список доменов пуст.")
        return
    routers = load_routers()
    online = get_online_clients()
    dom_text = "\\n".join(domains)
    numbered = "\n".join(f"{i+1}. {d}" for i, d in enumerate(domains))
    msg = await q.message.reply_text(
        f"📤 Обновляю домены на {len(targets)} роутерах...",
        parse_mode="HTML")
    cmd = f'printf "{dom_text}\\n" > /etc/storage/remote_domains.list && mtd_storage.sh save && echo DOMUPD_OK'
    results = []
    ok_count = 0
    total = len(targets)
    done = 0
    last_edit = 0
    for cn in targets:
        r = routers.get(cn)
        if not r:
            results.append(f"❌ <b>{cn}</b> — не найден")
            done += 1
            continue
        if cn not in online:
            results.append(f"❌ <b>{cn}</b> — оффлайн")
            done += 1
            continue
        ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)
        if ok and 'DOMUPD_OK' in out:
            results.append(f"✅ <b>{cn}</b>")
            ok_count += 1
        else:
            short = out.strip()[:100] if out else "—"
            results.append(f"❌ <b>{cn}</b>: {escape(short)}")
        done += 1
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"📤 Обновляю домены... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    report = "\n".join(results)
    await msg.edit_text(
        f"📤 <b>Домены обновлены</b>\n\n{report}\n\nИтого: {ok_count} из {total}",
        parse_mode="HTML")


# ----- Check domains on routers -----
async def chk_dom_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "❌ Список роутеров пуст.")
        return
    online = get_online_clients()
    cnt_online = sum(1 for cn in routers if cn in online)
    context.user_data['chk_dom_selected'] = set()
    kb = [
        [InlineKeyboardButton(f"🌐 Все роутеры ({len(routers)})", callback_data='chk_dom_all')],
        [InlineKeyboardButton("🖥 Один роутер", callback_data='chk_dom_one')],
        [InlineKeyboardButton("☑️ Несколько", callback_data='chk_dom_multi')],
        [InlineKeyboardButton("❌ Отмена", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🔎 <b>Проверить домены на роутерах</b>\n\n"
        f"Онлайн: <b>{cnt_online}/{len(routers)}</b>\n\n"
        f"Выберите роутеры:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def chk_dom_select_one(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        kb.append([InlineKeyboardButton(f"{icon} {cn}", callback_data=f'chk_dom_run:{cn}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='chk_dom_menu')])
    await safe_edit_text(q, context, "🖥 Выберите роутер:", reply_markup=InlineKeyboardMarkup(kb))


async def chk_dom_select_multi(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('chk_dom_selected', set())
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        icon = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "⬜"
        kb.append([InlineKeyboardButton(f"{check} {icon} {cn}", callback_data=f'chk_dom_tog:{cn}')])
    kb.append([InlineKeyboardButton(f"✅ Проверить ({len(selected)})", callback_data='chk_dom_go_sel')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='chk_dom_menu')])
    await safe_edit_text(q, context, "☑️ Выберите роутеры:", reply_markup=InlineKeyboardMarkup(kb))


async def chk_dom_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query; await q.answer()
    selected = context.user_data.get('chk_dom_selected', set())
    if cn in selected:
        selected.discard(cn)
    else:
        selected.add(cn)
    context.user_data['chk_dom_selected'] = selected
    await chk_dom_select_multi(update, context)


async def _chk_dom_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, targets: list):
    """Read domains from selected routers and show report with progress."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    server_domains = rr_read_domains()
    server_set = set(server_domains)
    total = len(targets)
    msg = await q.message.reply_text(
        f"🔎 Проверяю домены... 0/{total}  ░░░░░░░░░░ 0%")
    results = []
    done = 0
    last_edit = 0
    for cn in targets:
        r = routers.get(cn)
        if not r:
            results.append(f"❌ <b>{cn}</b> — не найден"); done += 1; continue
        if cn not in online:
            results.append(f"❌ <b>{cn}</b> — оффлайн"); done += 1; continue
        ok, out = await asyncio.to_thread(
            router_ssh_exec, cn,
            'cat /etc/storage/remote_domains.list 2>/dev/null || echo "(нет файла)"')
        if ok:
            router_doms = [l.strip() for l in out.strip().splitlines() if l.strip()]
            router_set = set(router_doms)
            status = "✅" if router_set == server_set else "⚠️"
            dom_list = ", ".join(router_doms) if router_doms else "(пусто)"
            results.append(f"{status} <b>{cn}</b>: {dom_list}")
        else:
            short = out.strip()[:100] if out else "—"
            results.append(f"❌ <b>{cn}</b>: {escape(short)}")
        done += 1
        # Update progress every 5 routers or at the end
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"🔎 Проверяю домены... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    report = "\n".join(results)
    server_list = ", ".join(server_domains) if server_domains else "(пусто)"
    await msg.edit_text(
        f"🔎 <b>Домены на роутерах</b>\n\n"
        f"{report}\n\n"
        f"📋 На сервере: {server_list}",
        parse_mode="HTML")


async def rr_backup(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer()
    await context.bot.send_message(chat_id=q.message.chat_id, text="Создаю бэкап Remote Refresh...")

    files_to_backup = {
        "current_vpn_ip.txt": RR_IP_FILE,
        "current_vpn_port.txt": RR_PORT_FILE,
        "version.txt": RR_VERSION_FILE,
        "domain_list.txt": RR_DOMAIN_LIST_FILE,
        "protocol.txt": RR_PROTOCOL_FILE,
        "pptp_ip.txt": RR_PPTP_IP_FILE,
        "emergency_oec.txt": RR_EMERGENCY_OEC_FILE,
        "history.log": RR_HISTORY_FILE,
        "ip_scan_off.txt": RR_IP_SCAN_FLAG,
        "port_scan_off.txt": RR_PORT_SCAN_FLAG,
        "aws_accounts.json": AWS_ACCOUNTS_FILE,
        "aws_blacklist.json": AWS_BL_FILE,
        "aws_settings.json": AWS_SETTINGS_FILE,
    }

    tmp_path = None
    try:
        fd, tmp_path = tempfile.mkstemp(suffix=".zip")
        os.close(fd)

        with pyzipper.AESZipFile(
            tmp_path, "w",
            compression=pyzipper.ZIP_DEFLATED,
            encryption=pyzipper.WZ_AES,
        ) as zf:
            zf.setpassword(RR_BACKUP_PASSWORD)
            for arcname, filepath in files_to_backup.items():
                if os.path.isfile(filepath):
                    zf.write(filepath, arcname)
                else:
                    logger.warning("rr_backup: %s not found, skipping", filepath)

        with open(tmp_path, "rb") as f:
            await context.bot.send_document(
                chat_id=q.message.chat_id,
                document=InputFile(f),
                filename="remote_refresh_backup.zip",
                caption="✅ Бэкап Remote Refresh готов.",
            )
    except Exception as exc:
        logger.error("rr_backup failed: %s", exc)
        await context.bot.send_message(chat_id=q.message.chat_id, text=f"Ошибка: {exc}")
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.unlink(tmp_path)

async def rr_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query; await q.answer("Отменено")
    for k in ['await_rr_ip', 'await_rr_domain_add', 'await_force_ip',
              'await_change_port', 'await_script_ver', 'await_canary_ver', 'await_canary_ids',
              'await_oec_radd', 'await_oec_fedit', 'await_ssh_add',
              'await_pptp_ip', 'await_pptp_srv', 'await_tmb_add',
              'await_fwd_tpl_name', 'await_gtpl_name', 'await_gtpl_manual',
              'await_emg_edit']:
        context.user_data.pop(k, None)
    await safe_edit_text(q, context, "Отменено.")

# =====================================================================
#  OPENVPN — Keys expiry view
# =====================================================================
async def view_keys_expiry_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    names = [f[:-5] for f in files]
    text = "<b>Логические сроки клиентов:</b>\n"
    if not names:
        text += "Нет."
    else:
        rows = []
        for name in names:
            iso, days_left = get_client_expiry(name)
            if iso is None:
                status = "нет срока"
            else:
                if days_left is not None:
                    if days_left < 0: status = f"❌ истёк ({iso})"
                    elif days_left == 0: status = f"⚠️ сегодня ({iso})"
                    else: status = f"{days_left}д (до {iso})"
                else:
                    status = iso
            mark = "⛔" if is_client_ccd_disabled(name) else "🟢"
            rows.append(f"{mark} {name}: {status}")
        text += "\n".join(rows)
    _back_ovpn = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]])
    if update.callback_query:
        await safe_edit_text(update.callback_query, context, text, parse_mode="HTML", reply_markup=_back_ovpn)
    else:
        await update.message.reply_text(text, parse_mode="HTML", reply_markup=_back_ovpn)

# =====================================================================
#  safe_edit_text
# =====================================================================
async def safe_edit_text(q, context, text, **kwargs):
    if MENU_MESSAGE_ID and q.message.message_id == MENU_MESSAGE_ID:
        await context.bot.send_message(chat_id=q.message.chat_id, text=text, **kwargs)
    else:
        await q.edit_message_text(text, **kwargs)

# =====================================================================
#  UNIFIED MAIN KEYBOARD
# =====================================================================
def get_main_keyboard():
    """Compact main menu — 6 category buttons."""
    keyboard = [
        [InlineKeyboardButton("🔐 OpenVPN", callback_data='menu_openvpn'),
         InlineKeyboardButton("📡 Роутеры", callback_data='menu_routers')],
        [InlineKeyboardButton("🌐 GOST Серверы", callback_data='gost_menu'),
         InlineKeyboardButton("🔍 Сеть", callback_data='menu_network')],
        [InlineKeyboardButton("⚙️ Система", callback_data='menu_system'),
         InlineKeyboardButton("❓ Помощь", callback_data='help')],
    ]
    return InlineKeyboardMarkup(keyboard)


def _kb_openvpn():
    """OpenVPN submenu keyboard."""
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📊 Статистика", callback_data='stats'),
         InlineKeyboardButton("🛣️ Тунель", callback_data='send_ipp')],
        [InlineKeyboardButton("📶 Трафик", callback_data='traffic'),
         InlineKeyboardButton("📅 История", callback_data='traffic_history')],
        [InlineKeyboardButton("🚨 Сигнал трафика", callback_data='traffic_alert_menu'),
         InlineKeyboardButton("🧹 Очистить трафик", callback_data='traffic_clear')],
        [InlineKeyboardButton("🌐 Обновить адрес", callback_data='update_remote')],
        [InlineKeyboardButton("⏳ Сроки ключей", callback_data='keys_expiry'),
         InlineKeyboardButton("⌛ Обновить ключ", callback_data='renew_key')],
        [InlineKeyboardButton("✅ Вкл.клиента", callback_data='bulk_enable_start'),
         InlineKeyboardButton("⚠️ Откл.клиента", callback_data='bulk_disable_start')],
        [InlineKeyboardButton("➕ Создать ключ", callback_data='create_key'),
         InlineKeyboardButton("🗑️ Удалить ключ", callback_data='bulk_delete_start')],
        [InlineKeyboardButton("🔄 Список клиентов", callback_data='refresh'),
         InlineKeyboardButton("📤 Отправить ключи", callback_data='bulk_send_start')],
        [InlineKeyboardButton("📝 OVPN EDIT", callback_data='ovpn_edit_menu')],
        [InlineKeyboardButton("◀️ Главное меню", callback_data='home')],
    ])


def _kb_routers():
    """Routers submenu keyboard."""
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🖥 SSH Роутеры", callback_data='ssh_routers')],
        [InlineKeyboardButton("📡 IP роутеров", callback_data='rr_current_ip'),
         InlineKeyboardButton("✏️ Сменить IP", callback_data='rr_set_ip')],
        [InlineKeyboardButton("🔄 Смена IP", callback_data='force_ip'),
         InlineKeyboardButton("🔌 Смена порта", callback_data='change_port')],
        [InlineKeyboardButton("🔌 Порты роутеров", callback_data='check_ports')],
        [InlineKeyboardButton("📦 Версия скрипта", callback_data='script_version'),
         InlineKeyboardButton("📡 Маяк", callback_data='beacon_status')],
        [InlineKeyboardButton("🔀 Протокол", callback_data='protocol_menu'),
         InlineKeyboardButton("🔗 PPTP", callback_data='pptp_menu')],
        [InlineKeyboardButton("🛟 Аварийный конфиг", callback_data='emergency')],
        [InlineKeyboardButton("🛡 TM Обход", callback_data='tm_bypass')],
        [InlineKeyboardButton("◀️ Главное меню", callback_data='home')],
    ])


def _kb_network():
    """Network & domains submenu keyboard."""
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🔍 IP Scan", callback_data='rr_ip_scan'),
         InlineKeyboardButton("🔍 Port Scan", callback_data='rr_port_scan')],
        [InlineKeyboardButton("📋 История IP", callback_data='rr_history'),
         InlineKeyboardButton("🌐 Домены", callback_data='rr_domains')],
        [InlineKeyboardButton("🔎 Проверить домены", callback_data='chk_dom_menu')],
        [InlineKeyboardButton("🔄 Авто IP", callback_data='aip_menu'),
         InlineKeyboardButton("🌐 Подсеть", callback_data='subnet_menu')],
        [InlineKeyboardButton("◀️ Главное меню", callback_data='home')],
    ])


def _kb_system(user_id: int = None):
    """System submenu keyboard."""
    rows = [
        [InlineKeyboardButton("📦 Бэкап", callback_data='backup_hub'),
         InlineKeyboardButton("📜 Просмотр лога", callback_data='log')],
        [InlineKeyboardButton("🚨 Тревога", callback_data='block_alert'),
         InlineKeyboardButton("⚡ Перезагрузка", callback_data='restart_menu')],
    ]
    if user_id == ADMIN_ID or user_id is None:
        rows.append([InlineKeyboardButton("📥 Git Pull", callback_data='git_pull')])
    rows.append([InlineKeyboardButton("📝 Заметки", callback_data='notes_menu')])
    rows.append([InlineKeyboardButton("◀️ Главное меню", callback_data='home')])
    return InlineKeyboardMarkup(rows)

# =====================================================================
#  AWAIT STATE MANAGEMENT
# =====================================================================
def _clear_awaits(context, keep: str = None):
    """Clear all await_* states from user_data except `keep`.
    Prevents stale awaits from capturing unrelated input."""
    to_del = [k for k in list(context.user_data.keys())
              if k.startswith('await_') and k != keep]
    for k in to_del:
        del context.user_data[k]


# =====================================================================
#  UNIVERSAL TEXT HANDLER
# =====================================================================
async def _reply_kb_stats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '📊 Статистика' reply keyboard button."""
    clients, online_names, tunnel_ips = parse_openvpn_status()
    files = get_ovpn_files()
    files = sorted(files, key=lambda x: _natural_key(x[:-5]))
    routers = load_routers()
    pptp_clients = load_pptp_clients()
    # Group by ISP
    isp_groups = {"agts": [], "telekom": [], "": []}
    _ipg = load_ip_groups()
    grp_entries = {}   # gid -> entries (group wins over ISP)
    cnt_online = cnt_offline = cnt_disabled = cnt_pptp = 0
    max_name = max((len(f[:-5]) for f in files), default=10)
    for f in files:
        name = f[:-5]
        r = routers.get(name, {})
        isp = r.get("isp", "")
        gid = ip_group_of(name, _ipg)
        is_pptp = r.get("vpn_type") == "pptp"
        if is_pptp and name in online_names:
            switch_ts = r.get("vpn_type_ts", 0)
            if time.time() - switch_ts > 600:
                r.pop("vpn_type", None)
                r.pop("vpn_type_ts", None)
                is_pptp = False
        padded = name.ljust(max_name)
        if is_client_ccd_disabled(name):
            cnt_disabled += 1
            entry = f"⛔ <code>{padded}</code>"
        elif is_pptp:
            pptp_ip = pptp_clients.get(name, "")
            cnt_pptp += 1
            entry = f'🟡 <code>{padded}</code> <a href="http://{pptp_ip}">{pptp_ip}</a>'
        elif name in online_names:
            cnt_online += 1
            tip = tunnel_ips.get(name, "")
            if tip:
                entry = f'🟢 <code>{padded}</code> <a href="http://{tip}">{tip}</a>'
            else:
                entry = f"🟢 <code>{padded}</code>"
        else:
            cnt_offline += 1
            entry = f"🔴 <code>{padded}</code>"
        if gid:
            grp_entries.setdefault(gid, []).append(entry + {"agts": " 🏢", "telekom": " 📡"}.get(isp, ""))
        else:
            isp_groups.setdefault(isp, []).append(entry)
    lines = ["<b>Статус всех ключей:</b>"]
    for _gid in sorted(grp_entries):
        _g = _ipg.get(_gid, {})
        lines.append(f"\n<b>── 👥 {escape(_g.get('name', _gid))} · {escape(_g.get('ip') or 'IP не задан')} ({len(grp_entries[_gid])}) ──</b>")
        lines.extend(grp_entries[_gid])
    isp_headers = {"agts": "🏢 АГТС", "telekom": "📡 Телеком", "": "🔹 Без ISP тега"}
    for isp_key in ["agts", "telekom", ""]:
        entries = isp_groups.get(isp_key, [])
        if not entries:
            continue
        lines.append(f"\n<b>── {isp_headers[isp_key]} ({len(entries)}) ──</b>")
        lines.extend(entries)
    for isp_key, entries in isp_groups.items():
        if isp_key in ("agts", "telekom", "") or not entries:
            continue
        lines.append(f"\n<b>── {isp_key} ({len(entries)}) ──</b>")
        lines.extend(entries)
    lines.append("")
    lines.append(f"🟢 OpenVPN: <b>{cnt_online}</b>")
    if cnt_pptp:
        lines.append(f"🟡 PPTP: <b>{cnt_pptp}</b>")
    lines.append(f"🔴 Оффлайн: <b>{cnt_offline}</b>")
    lines.append(f"⛔ Отключены: <b>{cnt_disabled}</b>")
    lines.append(f"📊 Всего: <b>{cnt_online + cnt_pptp + cnt_offline + cnt_disabled}</b>")
    kb = [[InlineKeyboardButton("🔄 Обновить", callback_data='stats'),
           InlineKeyboardButton("◀️ Меню", callback_data='menu_openvpn')]]
    await update.message.reply_text("\n".join(lines),
        parse_mode="HTML", disable_web_page_preview=True,
        reply_markup=InlineKeyboardMarkup(kb))

def _ssh_menu_kb(count: int) -> list:
    """Shared SSH Роутеры keyboard buttons."""
    return [
        [InlineKeyboardButton(f"📋 Список роутеров ({count})", callback_data='ssh_list')],
        [InlineKeyboardButton("➕ Добавить", callback_data='ssh_add'),
         InlineKeyboardButton("✏️ Редактировать", callback_data='ssh_select_edit')],
        [InlineKeyboardButton("🗑️ Удалить", callback_data='ssh_select_delete')],
        [InlineKeyboardButton("📡 Пинг всех", callback_data='ssh_ping_all')],
        [InlineKeyboardButton("🔍 Статус роутера", callback_data='ssh_select_status')],
        [InlineKeyboardButton("🚀 Полная настройка", callback_data='ssh_fullsetup_select')],
        [InlineKeyboardButton("📦 Залить скрипт", callback_data='ssh_select_deploy'),
         InlineKeyboardButton("📋 Версия", callback_data='ssh_check_ver')],
        [InlineKeyboardButton("🩺 Отставшие роутеры", callback_data='ssh_laggards')],
        [InlineKeyboardButton("🩹 Лечение", callback_data='ssh_select_heal')],
        [InlineKeyboardButton("🔁 Перезагрузка", callback_data='ssh_select_reboot')],
        [InlineKeyboardButton("💻 Команда", callback_data='ssh_select_cmd')],
        [InlineKeyboardButton("🔑 Сменить пароль", callback_data='ssh_chpass_menu'),
         InlineKeyboardButton("🔑 Пароль роутеров " + ("✅" if router_std_password() else "❌"),
                              callback_data='ssh_stdpass')],
        [InlineKeyboardButton("📝 Конфиг OpenVPN", callback_data='oec_menu')],
        [InlineKeyboardButton("🔗 Обратный туннель", callback_data='rt_menu')],
        [InlineKeyboardButton("📶 Спидтест", callback_data='ssh_speed_menu')],
        [InlineKeyboardButton("🏷 ISP тег роутера", callback_data='ssh_isp_tag')],
        [InlineKeyboardButton("👁 Ожидание онлайн", callback_data='cn_watch_menu')],
        [InlineKeyboardButton("🏠 В главное меню", callback_data='home')],
    ]


def _ssh_menu_text(count: int) -> str:
    watch = load_cn_watch()
    watch_info = f" | 👁 На контроле: {len(watch)}" if watch else ""
    return f"🖥 <b>SSH Роутеры</b>\n\nСохранено роутеров: {count}{watch_info}"


async def _reply_kb_ssh(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '🖥 SSH Роутеры' reply keyboard button."""
    routers = load_routers()
    count = len(routers)
    await update.message.reply_text(
        _ssh_menu_text(count),
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(_ssh_menu_kb(count)))

async def _reply_kb_gost(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '🌐 GOST Серверы' reply keyboard button."""
    servers = load_gost_servers()
    count = len(servers)
    kb = [
        [InlineKeyboardButton(f"📋 Список серверов ({count})", callback_data='gost_list')],
        [InlineKeyboardButton("➕ Добавить сервер", callback_data='gost_add'),
         InlineKeyboardButton("🚀 Полная настройка", callback_data='wiz_full_start')],
        [InlineKeyboardButton("⚙️ Установить GOST", callback_data='gost_select_install')],
        [InlineKeyboardButton("📡 Настроить правила", callback_data='gost_select_rules')],
        [InlineKeyboardButton("➕ Добавить правило", callback_data='gost_select_addrule')],
        [InlineKeyboardButton("📄 Показать конфиг", callback_data='gost_select_showconf')],
        [InlineKeyboardButton(f"📋 Шаблоны ({len(load_gost_templates())})", callback_data='gtpl_menu')],
        [InlineKeyboardButton("📡 Пинг серверов", callback_data='gost_ping_all')],
        [InlineKeyboardButton("▶️ Старт", callback_data='gost_select_start'),
         InlineKeyboardButton("⏹ Стоп", callback_data='gost_select_stop'),
         InlineKeyboardButton("🔁 Рестарт", callback_data='gost_select_restart')],
        [InlineKeyboardButton("📊 Статус", callback_data='gost_select_status'),
         InlineKeyboardButton("📜 Лог", callback_data='gost_select_log')],
        [InlineKeyboardButton("💾 Бэкап", callback_data='gost_select_backup'),
         InlineKeyboardButton("📥 Восстановить", callback_data='gost_select_restore')],
        [InlineKeyboardButton("🚀 Ускорить TCP/UDP", callback_data='gost_select_optimize')],
        [InlineKeyboardButton("🔀 PPTP форвард (iptables)", callback_data='pptp_fwd_menu')],
        [InlineKeyboardButton("🗑️ Удалить GOST", callback_data='gost_select_uninstall')],
        [InlineKeyboardButton("🔐 Получить Root", callback_data='gost_getroot')],
        [InlineKeyboardButton("❓ Помощь GOST", callback_data='gost_help')],
        [InlineKeyboardButton("🏠 В главное меню", callback_data='home')],
    ]
    await update.message.reply_text(
        f"🌐 <b>GOST Серверы</b> — управление\nСерверов: <b>{count}</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

def _auto_ip_pool_lines(pool: list, current_ip: str, isp_mode: bool) -> list:
    """Build pool display lines, grouped by ISP in ISP mode."""
    lines = []
    if not pool:
        lines.append("Пул пуст.")
        return lines
    if isp_mode:
        groups = {"agts": [], "telekom": [], "all": [], "grp": [], "_grp": []}
        g_ips = group_ips()
        for i, entry in enumerate(pool, 1):
            isp_tag = entry.get("isp", "all")
            if entry["ip"] in g_ips:
                isp_tag = "_grp"
            label = entry.get("label", "")
            isp_markers = []
            if entry["ip"] == auto_ip_state.get("current_agts"):
                isp_markers.append("🏢")
            if entry["ip"] == auto_ip_state.get("current_telekom"):
                isp_markers.append("📡")
            if entry["ip"] in g_ips:
                isp_markers.append(f"👥 {escape(g_ips[entry['ip']])}")
            marker = " " + "".join(isp_markers) if isp_markers else ""
            cloud = " ☁️" if entry.get("aws") else ""
            line = f"{i}. <code>{entry['ip']}</code> ({label}){cloud}{marker}"
            groups.setdefault(isp_tag, []).append(line)
        if groups.get("agts"):
            lines.append("━━━ 🏢 <b>АГТС</b> ━━━")
            lines.extend(groups["agts"])
        if groups.get("telekom"):
            lines.append("━━━ 📡 <b>Телеком</b> ━━━")
            lines.extend(groups["telekom"])
        if groups.get("all"):
            lines.append("━━━ 🏢📡 <b>АГТС+Телеком</b> (общие) ━━━")
            lines.extend(groups["all"])
        if groups.get("grp"):
            lines.append("━━━ 👥 <b>Запас для групп</b> ━━━")
            lines.extend(groups["grp"])
        if groups.get("_grp"):
            lines.append("━━━ 👥 <b>Закреплены за группами</b> ━━━")
            lines.extend(groups["_grp"])
    else:
        for i, entry in enumerate(pool, 1):
            marker = " ◀️" if entry["ip"] == current_ip else ""
            isp_tag = entry.get("isp", "all")
            isp_label = ISP_NAMES.get(isp_tag, isp_tag)
            label = entry.get("label", "")
            cloud = " ☁️" if entry.get("aws") else ""
            lines.append(f"{i}. <code>{entry['ip']}</code> ({label}){cloud} [{isp_label}]{marker}")
    return lines


def _auto_ip_text_and_kb() -> tuple:
    """Build shared text and keyboard for Auto IP menu."""
    pool = load_ip_pool()
    current_ip = rr_read_file(RR_IP_FILE, "").strip()
    pptp_ip = rr_read_file(RR_PPTP_IP_FILE, "").strip()
    isp_mode = auto_ip_state.get("isp_mode", False)
    ovpn_st = "🟢" if auto_ip_state["ovpn"] else "🔴"
    pptp_st = "🟢" if auto_ip_state["pptp"] else "🔴"
    general_note = ""
    if isp_mode:
        general_note = f" (= {ISP_NAMES.get(GENERAL_FOLLOWS_ISP, GENERAL_FOLLOWS_ISP)})"
        if current_ip and current_ip != _get_current_isp_ip(GENERAL_FOLLOWS_ISP):
            general_note = " ⏳ выровняется за минуту"
    lines = [
        f"<b>🔄 Авто IP</b>",
        f"OVPN: {ovpn_st}  PPTP: {pptp_st}",
        f"OpenVPN IP (общий): <code>{current_ip}</code>{general_note}",
        f"PPTP IP: <code>{pptp_ip}</code>",
    ]
    if current_ip and current_ip not in {e["ip"] for e in pool}:
        lines.append(f"⚠️ Общий IP <code>{current_ip}</code> не в пуле — его никто не проверяет!")
    if isp_mode:
        ip_agts = _get_current_isp_ip("agts") or "—"
        ip_telekom = _get_current_isp_ip("telekom") or "—"
        pptp_agts = rr_read_file(RR_PPTP_IP_FILE_AGTS, "").strip() or "—"
        pptp_telekom = rr_read_file(RR_PPTP_IP_FILE_TELEKOM, "").strip() or "—"
        lines.append(f"🏢 АГТС: <code>{ip_agts}</code> (PPTP: <code>{pptp_agts}</code>)")
        lines.append(f"📡 Телеком: <code>{ip_telekom}</code> (PPTP: <code>{pptp_telekom}</code>)")
        lines.append("🔀 Режим ISP: <b>ВКЛ</b>")
        try:
            _grp = load_ip_groups()
            untagged = sorted(cn for cn, r in load_routers().items()
                              if r.get("isp") not in ISP_LIST and not ip_group_of(cn, _grp))
        except Exception:
            untagged = []
        if untagged:
            shown = ", ".join(escape(c) for c in untagged[:10]) + (" …" if len(untagged) > 10 else "")
            lines.append(f"🏷 Без тега и группы ({len(untagged)}, берут общий): {shown}")
    else:
        lines.append("🔀 Режим ISP: ВЫКЛ")
    lines.append("")
    lines.extend(_auto_ip_pool_lines(pool, current_ip, isp_mode))
    ovpn_btn = "🔴 OVPN выкл" if auto_ip_state["ovpn"] else "🟢 OVPN вкл"
    pptp_btn = "🔴 PPTP выкл" if auto_ip_state["pptp"] else "🟢 PPTP вкл"
    isp_btn = "🔀 ISP выкл" if isp_mode else "🔀 ISP вкл"
    kb = [
        [InlineKeyboardButton(ovpn_btn, callback_data='aip_toggle_ovpn'),
         InlineKeyboardButton(pptp_btn, callback_data='aip_toggle_pptp')],
        [InlineKeyboardButton(isp_btn, callback_data='aip_toggle_isp')],
        [InlineKeyboardButton("➕ Добавить IP", callback_data='aip_add'),
         InlineKeyboardButton("\U0001f5d1 Удалить IP", callback_data='aip_remove')],
        [InlineKeyboardButton("↕️ Порядок", callback_data='aip_reorder'),
         InlineKeyboardButton("🔄 Заменить IP", callback_data='aip_replace')],
        [InlineKeyboardButton("📡 Пинг", callback_data='aip_ping'),
         InlineKeyboardButton("🔎 Сверить", callback_data='aip_compare')],
    ]
    if isp_mode:
        # the general IP follows АГТС in ISP mode — no separate button
        kb.append([
            InlineKeyboardButton("🏢 Сменить АГТС", callback_data='aip_switch_agts'),
            InlineKeyboardButton("📡 Сменить Телеком", callback_data='aip_switch_telekom'),
        ])
        kb.append([InlineKeyboardButton("🏢📡 Сменить оба (общий IP)", callback_data='aip_switch_both')])
        kb.append([InlineKeyboardButton("🏷 Тег ISP", callback_data='aip_set_isp')])
    kb.append([InlineKeyboardButton("👥 Группы IP", callback_data='ipg_menu'),
               InlineKeyboardButton("☁️ AWS", callback_data='aws_menu')])
    kb.append([InlineKeyboardButton("\U0001f3e0 Меню", callback_data='home')])
    return "\n".join(lines), kb


async def _reply_kb_autoip(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '🔄 Авто IP' reply keyboard button."""
    text, kb = _auto_ip_text_and_kb()
    await update.message.reply_text(text,
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def _reply_kb_gitpull(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '📥 Git Pull' reply keyboard button — same as inline git_pull."""
    if update.effective_user.id != ADMIN_ID:
        await update.message.reply_text("⛔ Только для администратора")
        return
    msg = await update.message.reply_text("📥 Git Pull...")
    try:
        r1 = subprocess.run(
            ["git", "-C", "/opt/remote_refresh", "pull"],
            capture_output=True, text=True, timeout=30)
        pull_out = r1.stdout.strip() or r1.stderr.strip()
        if "Already up to date" in pull_out:
            await msg.edit_text(
                f"📥 <b>Git Pull:</b>\n<pre>{escape(pull_out)}</pre>\n\nОбновлений нет.",
                parse_mode="HTML")
        else:
            shutil.copy2("/opt/remote_refresh/bot/bot.py", "/root/monitor_bot/bot.py")
            # bot.py imports backup_restore.py from the same folder — copying only
            # bot.py left the backup fixes stuck in /opt/remote_refresh.
            for _extra in ("backup_restore.py",):
                _src = os.path.join("/opt/remote_refresh/bot", _extra)
                if os.path.isfile(_src):
                    shutil.copy2(_src, os.path.join("/root/monitor_bot", _extra))
            _ws_src = "/opt/remote_refresh/router/update_script.sh"
            _ws_dst = "/var/www/html/router/update_script.sh"
            if os.path.isfile(_ws_src):
                os.makedirs(os.path.dirname(_ws_dst), exist_ok=True)
                atomic_write(_ws_dst, open(_ws_src, encoding="utf-8").read())
                rr_write_hmac(_ws_dst)
            _vt_src = "/opt/remote_refresh/router/version.txt"
            _vt_dst = "/var/www/html/router/version.txt"
            if os.path.isfile(_vt_src) and not os.path.isfile(_vt_dst):
                shutil.copy2(_vt_src, _vt_dst)
                rr_write_hmac(_vt_dst)
            _bc_src = "/opt/remote_refresh/router/beacon.txt"
            _bc_dst = "/var/www/html/router/beacon.txt"
            if os.path.isfile(_bc_src):
                shutil.copy2(_bc_src, _bc_dst)
            _pr_src = "/opt/remote_refresh/router/protocol.txt"
            _pr_dst = "/var/www/html/router/protocol.txt"
            if os.path.isfile(_pr_src):
                shutil.copy2(_pr_src, _pr_dst)
            await msg.edit_text(
                f"📥 <b>Git Pull:</b>\n<pre>{escape(pull_out[:2000])}</pre>\n\n"
                "✅ bot.py и backup_restore.py скопированы.\n🔄 Перезапуск бота через 2 сек...",
                parse_mode="HTML")
            await asyncio.sleep(2)
            subprocess.Popen(["systemctl", "restart", "remote-refresh-bot"])
    except Exception as e:
        await msg.edit_text(f"❌ Ошибка: {e}")

# Reply keyboard button text → handler mapping
_REPLY_KB_MAP = {
    "📊 Статистика": _reply_kb_stats,
    "🖥 SSH Роутеры": _reply_kb_ssh,
    "🌐 GOST Серверы": _reply_kb_gost,
    "🔄 Авто IP": _reply_kb_autoip,
    "📥 Git Pull": _reply_kb_gitpull,
}

async def _reply_kb_openvpn(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '🔐 OpenVPN' reply keyboard button."""
    _clear_awaits(context)
    await update.message.reply_text("🔐 <b>OpenVPN</b>",
        parse_mode="HTML", reply_markup=_kb_openvpn())

async def _reply_kb_routers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle '📡 Роутеры' reply keyboard button."""
    _clear_awaits(context)
    await update.message.reply_text("📡 <b>Роутеры</b>",
        parse_mode="HTML", reply_markup=_kb_routers())

_REPLY_KB_MAP["🔐 OpenVPN"] = _reply_kb_openvpn
_REPLY_KB_MAP["📡 Роутеры"] = _reply_kb_routers

async def universal_text_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    # Handle reply keyboard quick buttons
    text = update.message.text.strip() if update.message.text else ""
    handler = _REPLY_KB_MAP.get(text)
    if handler:
        await handler(update, context)
        return
    # Subnet Pool setup
    if context.user_data.get('await_subnet_setup'):
        handled = await subnet_setup_receive(update, context)
        if handled:
            return
    # OpenVPN text inputs
    if context.user_data.get('await_bulk_delete_numbers'):
        await process_bulk_delete_numbers(update, context); return
    if context.user_data.get('await_bulk_send_numbers'):
        await process_bulk_send_numbers(update, context); return
    if context.user_data.get('await_renew_number'):
        await process_renew_number(update, context); return
    if context.user_data.get('await_renew_expiry'):
        await renew_key_expiry_handler(update, context); return
    if (context.user_data.get('await_key_name') or
        context.user_data.get('await_key_expiry') or
        context.user_data.get('await_key_quantity')):
        await create_key_handler(update, context); return
    if context.user_data.get('await_remote_input'):
        await process_remote_input(update, context); return
    # Notes text inputs
    if context.user_data.get('await_note_add'):
        context.user_data.pop('await_note_add', None)
        await note_add_text(update, context); return
    if context.user_data.get('await_note_edit') is not None:
        idx = context.user_data.pop('await_note_edit')
        await note_edit_text(update, context, idx); return
    # SSH Routers text inputs
    # await_ssh_add stays active for multi-add; skip if ANY other await is active
    _other_awaits = [k for k in context.user_data if k.startswith('await_') and k != 'await_ssh_add']
    if context.user_data.get('await_ssh_add') and not _other_awaits:
        lines = [l.strip() for l in update.message.text.strip().splitlines() if l.strip()]
        routers = load_routers()
        added = []
        errors = []
        for line in lines:
            parts = line.split()
            if len(parts) < 2:
                errors.append(f"❌ <code>{escape(line)}</code> — нужно минимум имя и пароль")
                continue
            cn = parts[0]
            if len(parts) == 2:
                # имя пароль
                user = "admin"
                password = parts[1]
                port = 22
            elif len(parts) == 3:
                # имя логин пароль
                user = parts[1]
                password = parts[2]
                port = 22
            else:
                # имя логин пароль порт
                user = parts[1]
                password = parts[2]
                port = int(parts[3]) if parts[3].isdigit() else 22
            routers[cn] = {"user": user, "password": password, "port": port}
            added.append(cn)
        if added:
            save_routers(routers)
        result = ""
        if added:
            result += "✅ Добавлено: " + ", ".join(f"<b>{c}</b>" for c in added)
        if errors:
            result += ("\n" if result else "") + "\n".join(errors)
        # Show updated available list and keep await_ssh_add active
        available = []
        try:
            with open(IPP_FILE, "r") as f:
                for line in f:
                    p = line.strip().split(",")
                    if len(p) >= 2 and p[0] not in routers:
                        available.append(p[0])
        except FileNotFoundError:
            pass
        if available:
            avail_str = "  ".join(f"<code>{c}</code>" for c in sorted(available, key=_natural_key))
            hint = f"\n\nДоступные клиенты:\n{avail_str}"
        else:
            hint = ""
            context.user_data.pop('await_ssh_add', None)
        kb = [[InlineKeyboardButton("✅ Готово", callback_data='ssh_routers')]]
        if len(added) == 1:
            kb.insert(0, [InlineKeyboardButton(f"🚀 Полная настройка {added[0]}",
                                               callback_data=f'ssh_fullsetup:{added[0]}')])
        await update.message.reply_text(
            (result or "Ничего не добавлено.") + hint +
            ("\n\nОтправьте ещё или нажмите Готово." if available else ""),
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    if context.user_data.get('await_ssh_edit'):
        cn = context.user_data.pop('await_ssh_edit')
        parts = update.message.text.strip().split(":")
        routers = load_routers()
        if cn not in routers:
            await update.message.reply_text("Роутер не найден.")
            return
        if len(parts) == 1:
            routers[cn]["password"] = parts[0]
        elif len(parts) == 2:
            routers[cn]["user"] = parts[0]
            routers[cn]["password"] = parts[1]
        elif len(parts) >= 3:
            routers[cn]["user"] = parts[0]
            routers[cn]["password"] = parts[1]
            routers[cn]["port"] = int(parts[2])
        save_routers(routers)
        await update.message.reply_text(f"✅ Роутер <b>{cn}</b> обновлён.", parse_mode="HTML")
        return
    if context.user_data.get('await_ssh_cmd'):
        target = context.user_data.pop('await_ssh_cmd')
        cmd = update.message.text.strip()
        routers = load_routers()
        # Determine target list
        if target == '__all__':
            targets = sorted(routers.keys(), key=_natural_key)
            label = "ВСЕХ роутеров"
        elif isinstance(target, list):
            targets = target
            label = f"{len(targets)} роутеров"
        else:
            # Single router (legacy)
            targets = [target]
            label = target
        # The command goes out exactly as typed — silently filtering it would
        # be worse than running it honestly. The only guard is to ask again
        # when it is one of the commands that can cut us off from the router.
        danger = ssh_cmd_danger(cmd)
        if danger:
            context.user_data['ssh_cmd_pending'] = {
                "targets": targets, "cmd": cmd, "label": label}
            who = (f"<b>{escape(targets[0])}</b>" if len(targets) == 1
                   else f"<b>{len(targets)}</b> роутеров")
            await update.message.reply_text(
                f"⚠️ <b>Опасная команда</b>\n\n"
                f"<pre>{escape(cmd[:500])}</pre>\n"
                f"Причина: {danger}\n"
                f"Выполнить на {who}?",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("✅ Да, выполнить", callback_data='ssh_cmd_confirm'),
                     InlineKeyboardButton("❌ Отмена", callback_data='ssh_cmd_cancel')]]))
            return
        await _ssh_cmd_execute(update.message, context, targets, cmd, label)
        return
    # OVPN EDIT text input
    if context.user_data.get('await_ovpn_edit'):
        file_key = context.user_data.pop('await_ovpn_edit')
        path = OVPN_EDIT_FILES.get(file_key)
        if path:
            new_content = update.message.text
            # Safety: reject if content is too short or looks like a bare IP
            if len(new_content.strip()) < 50 or re.match(r'^\d{1,3}(\.\d{1,3}){3}$', new_content.strip()):
                await update.message.reply_text(
                    "⚠️ Отклонено: содержимое слишком короткое или похоже на IP-адрес.\n"
                    "Для редактирования конфига отправьте полный текст файла.")
                return
            try:
                # Save backup copy
                if os.path.exists(path):
                    shutil.copy2(path, path + ".bak")
                atomic_write(path, new_content)
                fname = os.path.basename(path)
                await update.message.reply_text(
                    f"\u2705 {fname} обновлён.\nБэкап сохранён в {fname}.bak\n"
                    "Перезагрузка сервисов НЕ выполнена.")
            except Exception as exc:
                await update.message.reply_text(f"\u274c Ошибка записи: {exc}")
        return
    # Alert threshold text input
    if context.user_data.get('await_alert_threshold'):
        context.user_data.pop('await_alert_threshold', None)
        txt = update.message.text.strip()
        if txt.isdigit() and 1 <= int(txt) <= 999:
            global MIN_ONLINE_ALERT
            MIN_ONLINE_ALERT = int(txt)
            await update.message.reply_text(
                f"✅ Порог установлен: <b>{MIN_ONLINE_ALERT}</b> клиентов",
                parse_mode="HTML")
        else:
            await update.message.reply_text("Введите число от 1 до 999.")
        return
    # SSH deploy script text input
    if context.user_data.get('await_ssh_deploy_ip'):
        await ssh_deploy_receive_ip(update, context); return
    # SSH change password text input
    if context.user_data.get('await_ssh_chpass'):
        await ssh_chpass_receive(update, context); return
    if context.user_data.get('await_ssh_stdpass'):
        await ssh_stdpass_receive(update, context); return
    # SSH WiFi password change text input
    if context.user_data.get('await_ssh_wifipass'):
        await ssh_wifipass_receive(update, context); return
    if context.user_data.get('await_ssh_ssid'):
        await ssh_ssid_receive(update, context); return
    # Auto IP text inputs
    if context.user_data.get('await_aip_add'):
        await auto_ip_add_handler(update, context); return
    if context.user_data.get('await_aip_replace'):
        await auto_ip_replace_receive(update, context); return
    # AWS accounts
    if context.user_data.get('await_aws_add'):
        await aws_add_receive(update, context); return
    if context.user_data.get('await_aws_regions'):
        await aws_account_regions_receive(update, context); return
    if context.user_data.get('await_aws_rootpw'):
        await aws_rootpw_receive(update, context); return
    if context.user_data.get('await_aws_new_label'):
        await aws_new_label_receive(update, context); return
    if context.user_data.get('await_aws_bl_add'):
        await aws_bl_add_receive(update, context); return
    if context.user_data.get('await_aws_bl_del'):
        await aws_bl_del_receive(update, context); return
    # Reverse tunnel text inputs
    if context.user_data.get('await_rt_ip'):
        await rtunnel_set_ip_handler(update, context); return
    if context.user_data.get('await_rt_setup_pass'):
        await rtunnel_setup_handler(update, context); return
    if context.user_data.get('await_rt_deploy_key_pass'):
        await rtunnel_deploy_key_handler(update, context); return
    # Traffic alert limit input
    if context.user_data.get('await_traffic_alert_limit'):
        srv_ip = context.user_data.pop('await_traffic_alert_limit')
        txt = update.message.text.strip().replace(",", ".")
        try:
            limit_tb = float(txt)
            if limit_tb <= 0:
                raise ValueError
        except:
            await update.message.reply_text("❌ Введите число больше 0 (например: 0.9 или 2)")
            context.user_data['await_traffic_alert_limit'] = srv_ip
            return
        alerts = load_traffic_alerts()
        alerts[srv_ip] = {
            'limit_tb': limit_tb,
            'base_bytes': 0,
            'active': True,
            'notified_75': False,
            'notified_90': False,
            'notified_100': False,
        }
        save_traffic_alerts(alerts)
        await update.message.reply_text(
            f"✅ Сигнал установлен!\n"
            f"Сервер: <code>{srv_ip}</code>\n"
            f"Лимит: {limit_tb} TB\n"
            f"Уведомления: 75%, 90%, 100%\n"
            f"Проверка каждые 30 минут.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')]]))
        return
    # GOST text inputs
    if context.user_data.get('await_gost_add'):
        await gost_add_handler(update, context); return
    if context.user_data.get('await_gost_edit_ip'):
        await gost_edit_ip_handler(update, context); return
    if context.user_data.get('await_gost_edit'):
        await gost_edit_handler(update, context); return
    if context.user_data.get('await_gtpl_manual') and context.user_data['await_gtpl_manual'].get('step') != 'more':
        await gtpl_manual_receive(update, context); return
    if context.user_data.get('await_gtpl_name'):
        await gtpl_save_receive(update, context); return
    if context.user_data.get('await_gost_rule') or context.user_data.get('await_gost_addrule'):
        await gost_rule_handler(update, context); return
    if context.user_data.get('await_wiz_full'):
        await wiz_full_handler(update, context); return
    if context.user_data.get('await_gost_getroot') and context.user_data['await_gost_getroot'] != 'pem':
        await gost_getroot_handler(update, context); return
    if context.user_data.get('await_fwd_tpl_name'):
        await fwd_tpl_save_receive(update, context); return
    if context.user_data.get('await_pptp_fwd_backend'):
        await pptp_fwd_backend_receive(update, context); return
    # OpenVPN Ext Config text inputs
    if context.user_data.get('await_oec_radd'):
        await oec_remote_add_receive(update, context); return
    if context.user_data.get('await_oec_fedit'):
        await oec_full_edit_receive(update, context); return
    # Force IP text input
    if context.user_data.get('await_force_ip'):
        await force_ip_receive(update, context); return
    # Change Port text input
    if context.user_data.get('await_change_port'):
        await change_port_receive(update, context); return
    # Script version text input
    if context.user_data.get('await_script_ver'):
        await script_ver_set_receive(update, context); return
    # Canary text inputs
    if context.user_data.get('await_canary_ver'):
        await canary_set_ver_receive(update, context); return
    if context.user_data.get('await_canary_ids'):
        await canary_set_ids_receive(update, context); return
    # Remote Refresh text inputs
    if context.user_data.get('await_ipg_new'):
        await ipg_new_got(update, context)
        return
    if context.user_data.get('await_ipg_ip'):
        gid = context.user_data.pop('await_ipg_ip')
        await ipg_set_ip(update.message, context, gid, update.message.text.strip())
        return
    if context.user_data.get('await_rr_ip'):
        await rr_set_ip_receive(update, context); return
    if context.user_data.get('await_rr_domain_add'):
        await rr_dom_add_receive(update, context); return
    # PPTP text inputs
    if context.user_data.get('await_pptp_ip'):
        await pptp_set_ip_receive(update, context); return
    if context.user_data.get('await_pptp_srv'):
        await pptp_srv_setup_receive(update, context); return
    if context.user_data.get('await_tmb_add'):
        await tmb_add_receive(update, context); return
    if context.user_data.get('await_emg_edit'):
        await emergency_edit_receive(update, context); return
    await update.message.reply_text("Неизвестный ввод. Используй меню или /start.")

# =====================================================================
#  BUTTON HANDLER (unified)
# =====================================================================
async def button_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if q.from_user.id != ADMIN_ID:
        await q.answer("Доступ запрещён.", show_alert=True); return
    await q.answer()
    data = q.data

    # --- Clear stale await_* flags on button press (prevents cross-menu input capture) ---
    # Callbacks that are part of an ongoing multi-step input flow — do NOT clear:
    _keep_await_cbs = {
        'ovpn_view_server_conf', 'ovpn_view_client_template', 'ovpn_edit_cancel',
        'pptp_fwd_add_more_ovpn', 'pptp_fwd_apply',  # PPTP fwd multi-rule flow
        'gost_rule_more', 'gost_rule_done',            # GOST multi-rule flow
    }
    if data not in _keep_await_cbs:
        _clear_awaits(context)
    print("DEBUG callback_data:", data)

    # --- OpenVPN callbacks ---
    if data == 'refresh':
        await safe_edit_text(q, context, format_clients_by_certs(), parse_mode="HTML")

    elif data == 'stats':
        clients, online_names, tunnel_ips = parse_openvpn_status()
        files = get_ovpn_files()
        files = sorted(files, key=lambda x: _natural_key(x[:-5]))
        routers = load_routers()
        pptp_clients = load_pptp_clients()
        # Group clients by ISP
        isp_groups = {"agts": [], "telekom": [], "": []}
        _ipg = load_ip_groups()
        grp_entries = {}   # gid -> entries (group wins over ISP)
        cnt_online = cnt_offline = cnt_disabled = cnt_pptp = 0
        _stats_routers_dirty = False
        # Find max name length for alignment
        max_name = max((len(f[:-5]) for f in files), default=10)
        for f in files:
            name = f[:-5]
            r = routers.get(name, {})
            isp = r.get("isp", "")
            gid = ip_group_of(name, _ipg)
            is_pptp = r.get("vpn_type") == "pptp"
            if is_pptp and name in online_names:
                switch_ts = r.get("vpn_type_ts", 0)
                if time.time() - switch_ts > 600:
                    r.pop("vpn_type", None)
                    r.pop("vpn_type_ts", None)
                    _stats_routers_dirty = True
                    is_pptp = False
            padded = name.ljust(max_name)
            if is_client_ccd_disabled(name):
                cnt_disabled += 1
                entry = f"⛔ <code>{padded}</code>"
            elif is_pptp:
                pptp_ip = pptp_clients.get(name, "")
                cnt_pptp += 1
                entry = f'🟡 <code>{padded}</code> <a href="http://{pptp_ip}">{pptp_ip}</a>'
            elif name in online_names:
                cnt_online += 1
                tip = tunnel_ips.get(name, "")
                if tip:
                    entry = f'🟢 <code>{padded}</code> <a href="http://{tip}">{tip}</a>'
                else:
                    entry = f"🟢 <code>{padded}</code>"
            else:
                cnt_offline += 1
                entry = f"🔴 <code>{padded}</code>"
            if gid:
                grp_entries.setdefault(gid, []).append(entry + {"agts": " 🏢", "telekom": " 📡"}.get(isp, ""))
            else:
                isp_groups.setdefault(isp, []).append(entry)
        lines = ["<b>Статус всех ключей:</b>"]
        for _gid in sorted(grp_entries):
            _g = _ipg.get(_gid, {})
            lines.append(f"\n<b>── 👥 {escape(_g.get('name', _gid))} · {escape(_g.get('ip') or 'IP не задан')} ({len(grp_entries[_gid])}) ──</b>")
            lines.extend(grp_entries[_gid])
        isp_headers = {
            "agts": "🏢 АГТС",
            "telekom": "📡 Телеком",
            "": "🔹 Без ISP тега"
        }
        for isp_key in ["agts", "telekom", ""]:
            entries = isp_groups.get(isp_key, [])
            if not entries:
                continue
            lines.append(f"\n<b>── {isp_headers[isp_key]} ({len(entries)}) ──</b>")
            lines.extend(entries)
        # Other ISP tags (if any)
        for isp_key, entries in isp_groups.items():
            if isp_key in ("agts", "telekom", "") or not entries:
                continue
            lines.append(f"\n<b>── {isp_key} ({len(entries)}) ──</b>")
            lines.extend(entries)
        lines.append("")
        lines.append(f"🟢 OpenVPN: <b>{cnt_online}</b>")
        if cnt_pptp:
            lines.append(f"🟡 PPTP: <b>{cnt_pptp}</b>")
        lines.append(f"🔴 Оффлайн: <b>{cnt_offline}</b>")
        lines.append(f"⛔ Отключены: <b>{cnt_disabled}</b>")
        lines.append(f"📊 Всего: <b>{cnt_online + cnt_pptp + cnt_offline + cnt_disabled}</b>")
        if _stats_routers_dirty:
            save_routers(routers)
        text = "\n".join(lines)
        msgs = split_message(text)
        _back_kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🔄 Обновить", callback_data='stats'),
             InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]])
        await safe_edit_text(q, context, msgs[0], parse_mode="HTML",
                             disable_web_page_preview=True,
                             reply_markup=(_back_kb if len(msgs) == 1 else None))
        for i, m in enumerate(msgs[1:]):
            rm = _back_kb if i == len(msgs) - 2 else None
            await context.bot.send_message(chat_id=q.message.chat_id, text=m,
                                           parse_mode="HTML", disable_web_page_preview=True,
                                           reply_markup=rm)

    elif data == 'traffic':
        save_traffic_db(force=True)
        await safe_edit_text(q, context, build_traffic_report(), parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))

    elif data == 'traffic_clear':
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да", callback_data="confirm_clear_traffic")],
            [InlineKeyboardButton("❌ Нет", callback_data="cancel_clear_traffic")]
        ])
        await safe_edit_text(q, context, "Очистить накопленный трафик?", reply_markup=kb)

    elif data == 'confirm_clear_traffic':
        clear_traffic_stats()
        await safe_edit_text(q, context, "✅ Очищено.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))
    elif data == 'cancel_clear_traffic':
        await safe_edit_text(q, context, "Отменено.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))

    # ── Traffic history ──────────────────────────────────────────────
    elif data == 'traffic_history':
        dates = list_traffic_snapshots()
        if not dates:
            await safe_edit_text(q, context, "📅 Нет сохранённых снапшотов.\nДанные сохраняются автоматически в полночь.",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))
        else:
            kb = [[InlineKeyboardButton(f"📅 {d}", callback_data=f'traffic_snap:{d}')] for d in dates]
            kb.append([InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')])
            await safe_edit_text(q, context, "<b>📅 История трафика:</b>\nВыберите дату:", parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(kb))

    elif data.startswith('traffic_snap:'):
        date_str = data[len('traffic_snap:'):]
        report = build_snapshot_report(date_str)
        await safe_edit_text(q, context, report, parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='traffic_history')]]))

    # ── Traffic alert menu ───────────────────────────────────────────
    elif data == 'traffic_alert_menu':
        alerts = load_traffic_alerts()
        gost = load_gost_servers()
        lines = ["<b>🚨 Сигнал трафика</b>\n"]
        if alerts:
            for srv_ip, cfg in alerts.items():
                status_icon = "🟢" if cfg.get('active') else "⚪"
                limit_tb = cfg.get('limit_tb', 0)
                cum = cfg.get('base_bytes', 0)
                # add current daily traffic
                front_traffic = get_front_server_traffic()
                if cfg.get('active'):
                    cum += front_traffic.get(srv_ip, 0)
                cum_gb = cum / 1024 / 1024 / 1024
                pct = (cum / (limit_tb * 1024**4) * 100) if limit_tb > 0 else 0
                label = gost.get(srv_ip, {}).get('label', srv_ip)
                lines.append(f"{status_icon} {label} ({srv_ip})")
                lines.append(f"   Лимит: {limit_tb} TB | Использовано: {cum_gb:.1f} GB ({pct:.0f}%)")
        else:
            lines.append("Нет настроенных сигналов.")
        lines.append("\nВыберите действие:")
        kb = [
            [InlineKeyboardButton("➕ Добавить сигнал", callback_data='traffic_alert_add')],
        ]
        if alerts:
            kb.append([InlineKeyboardButton("🔄 Сбросить счётчик", callback_data='traffic_alert_reset_menu')])
            kb.append([InlineKeyboardButton("🗑 Удалить сигнал", callback_data='traffic_alert_del_menu')])
        kb.append([InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')])
        await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))

    elif data == 'traffic_alert_add':
        # Show list of GOST front-servers grouped by ISP
        gost = load_gost_servers()
        if not gost:
            await safe_edit_text(q, context, "Нет GOST-серверов.",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')]]))
        else:
            pool = load_ip_pool()
            ip_isp = {e["ip"]: e.get("isp", "all") for e in pool}
            groups = {"agts": [], "telekom": [], "all": []}
            for ip, info in gost.items():
                isp_tag = ip_isp.get(ip, "all")
                groups.setdefault(isp_tag, []).append((ip, info))
            kb = []
            isp_icons = {"agts": "🏢", "telekom": "📡", "all": "🌐"}
            isp_labels = {"agts": "АГТС", "telekom": "Телеком", "all": "Все"}
            for tag in ["agts", "telekom", "all"]:
                items = groups.get(tag, [])
                if not items:
                    continue
                icon = isp_icons.get(tag, "")
                for ip, info in items:
                    label = info.get('label', ip)
                    kb.append([InlineKeyboardButton(f"{icon} {label} ({ip})", callback_data=f'traffic_alert_srv:{ip}')])
            kb.append([InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')])
            await safe_edit_text(q, context, "<b>Выберите фронт-сервер для сигнала:</b>", parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(kb))

    elif data.startswith('traffic_alert_srv:'):
        srv_ip = data[len('traffic_alert_srv:'):]
        context.user_data['await_traffic_alert_limit'] = srv_ip
        await safe_edit_text(q, context,
            f"Введите лимит трафика в TB для <code>{srv_ip}</code>:\n"
            f"(например: <code>0.9</code> или <code>2</code>)",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Отмена", callback_data='traffic_alert_menu')]]))

    elif data == 'traffic_alert_reset_menu':
        alerts = load_traffic_alerts()
        gost = load_gost_servers()
        kb = []
        for srv_ip, cfg in alerts.items():
            label = gost.get(srv_ip, {}).get('label', srv_ip)
            kb.append([InlineKeyboardButton(f"🔄 {label} ({srv_ip})", callback_data=f'traffic_alert_reset:{srv_ip}')])
        kb.append([InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')])
        await safe_edit_text(q, context, "<b>Сбросить счётчик для:</b>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))

    elif data.startswith('traffic_alert_reset:'):
        srv_ip = data[len('traffic_alert_reset:'):]
        alerts = load_traffic_alerts()
        if srv_ip in alerts:
            alerts[srv_ip]['base_bytes'] = 0
            alerts[srv_ip]['notified_75'] = False
            alerts[srv_ip]['notified_90'] = False
            alerts[srv_ip]['notified_100'] = False
            save_traffic_alerts(alerts)
        await safe_edit_text(q, context, f"✅ Счётчик для <code>{srv_ip}</code> сброшен.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')]]))

    elif data == 'traffic_alert_del_menu':
        alerts = load_traffic_alerts()
        gost = load_gost_servers()
        kb = []
        for srv_ip in alerts:
            label = gost.get(srv_ip, {}).get('label', srv_ip)
            kb.append([InlineKeyboardButton(f"🗑 {label} ({srv_ip})", callback_data=f'traffic_alert_del:{srv_ip}')])
        kb.append([InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')])
        await safe_edit_text(q, context, "<b>Удалить сигнал для:</b>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))

    elif data.startswith('traffic_alert_del:'):
        srv_ip = data[len('traffic_alert_del:'):]
        alerts = load_traffic_alerts()
        alerts.pop(srv_ip, None)
        save_traffic_alerts(alerts)
        await safe_edit_text(q, context, f"✅ Сигнал для <code>{srv_ip}</code> удалён.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='traffic_alert_menu')]]))

    elif data == 'update_remote':
        await start_update_remote_dialog(update, context)
    elif data == 'cancel_update_remote':
        context.user_data.pop('await_remote_input', None)
        await safe_edit_text(q, context, "Отменено.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))

    elif data == 'renew_key':
        await renew_key_request(update, context)
    elif data.startswith('renew_'):
        await renew_key_select_handler(update, context)
    elif data == 'cancel_renew':
        await renew_cancel(update, context)

    elif data == 'backup_hub':
        _clear_awaits(context)
        await backup_hub(update, context)
    elif data == 'backup_create':
        await perform_backup_and_send(update, context)
    elif data == 'backup_list':
        await show_backup_list(update, context)
    elif data.startswith('backup_info_'):
        await show_backup_info(update, context, data.replace('backup_info_', '', 1))
    elif data.startswith('backup_send_'):
        await send_backup_file(update, context, data.replace('backup_send_', '', 1))
    elif data.startswith('restore_dry_'):
        await restore_dry_run(update, context, data.replace('restore_dry_', '', 1))
    elif data.startswith('restore_apply_'):
        await restore_apply(update, context, data.replace('restore_apply_', '', 1))
    elif data.startswith('backup_delete_confirm_'):
        await backup_delete_apply(update, context, data.replace('backup_delete_confirm_', '', 1))
    elif data.startswith('backup_delete_'):
        await backup_delete_prompt(update, context, data.replace('backup_delete_', '', 1))

    elif data == 'bulk_delete_start':
        await start_bulk_delete(update, context)
    elif data == 'bulk_delete_confirm':
        await bulk_delete_confirm(update, context)
    elif data == 'cancel_bulk_delete':
        await bulk_delete_cancel(update, context)

    elif data == 'bulk_send_start':
        await start_bulk_send(update, context)
    elif data == 'bulk_send_confirm':
        await bulk_send_confirm(update, context)
    elif data == 'cancel_bulk_send':
        await bulk_send_cancel(update, context)

    elif data == 'bulk_enable_start':
        await start_bulk_enable(update, context)
    elif data.startswith('be_t_'):
        await _bulk_enable_toggle(update, context)
    elif data.startswith('be_p_'):
        await _bulk_enable_page(update, context)
    elif data == 'be_all':
        await _bulk_enable_select_all(update, context)
    elif data == 'be_clr':
        await _bulk_enable_clear_all(update, context)
    elif data == 'be_ok':
        await bulk_enable_confirm(update, context)
    elif data in ('be_no', 'cancel_bulk_enable'):
        await bulk_enable_cancel(update, context)

    elif data == 'bulk_disable_start':
        await start_bulk_disable(update, context)
    elif data.startswith('bd_t_'):
        await _bulk_disable_toggle(update, context)
    elif data.startswith('bd_p_'):
        await _bulk_disable_page(update, context)
    elif data == 'bd_all':
        await _bulk_disable_select_all(update, context)
    elif data == 'bd_clr':
        await _bulk_disable_clear_all(update, context)
    elif data == 'bd_ok':
        await bulk_disable_confirm(update, context)
    elif data in ('bd_no', 'cancel_bulk_disable'):
        await bulk_disable_cancel(update, context)

    elif data == 'keys_expiry':
        await view_keys_expiry_handler(update, context)

    elif data == 'send_ipp':
        ipp_path = "/etc/openvpn/ipp.txt"
        _back_ovpn = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]])
        if os.path.exists(ipp_path):
            with open(ipp_path, "rb") as f:
                await context.bot.send_document(chat_id=q.message.chat_id, document=InputFile(f), filename="ipp.txt")
            await safe_edit_text(q, context, "ipp.txt отправлен.", reply_markup=_back_ovpn)
        else:
            await safe_edit_text(q, context, "ipp.txt не найден.", reply_markup=_back_ovpn)

    elif data == 'block_alert':
        await alert_menu(update, context)
    elif data == 'alert_on':
        global alert_enabled, MIN_ONLINE_ALERT
        alert_enabled = True
        await safe_edit_text(q, context,
            f"🔔 Тревога: <b>ON</b>\nПорог: <b>{MIN_ONLINE_ALERT}</b> клиентов",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='block_alert')]]))
    elif data == 'alert_off':
        alert_enabled = False
        await safe_edit_text(q, context,
            "🔕 Тревога: <b>OFF</b>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='block_alert')]]))
    elif data.startswith('alert_threshold:'):
        val = int(data[len('alert_threshold:'):])
        MIN_ONLINE_ALERT = val
        await safe_edit_text(q, context,
            f"✅ Порог установлен: <b>{val}</b> клиентов",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='block_alert')]]))
    elif data == 'alert_custom':
        context.user_data['await_alert_threshold'] = True
        await safe_edit_text(q, context,
            "Введите число — минимум онлайн для тревоги:",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='block_alert')]]))

    elif data == 'help':
        await send_help_file(update, context)

    elif data == 'log':
        await log_request(update, context)

    elif data == 'create_key':
        await safe_edit_text(q, context, "Введите имя нового клиента:",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='menu_openvpn')]]))
        context.user_data['await_key_name'] = True

    # --- Subnet Pool ---
    elif data == 'subnet_menu':
        await subnet_menu(update, context)
    elif data == 'subnet_next':
        await subnet_next(update, context)
    elif data == 'subnet_next_confirm':
        await subnet_next_confirm(update, context)
    elif data == 'subnet_status':
        await subnet_status(update, context)
    elif data == 'subnet_setup':
        await subnet_setup_start(update, context)
    elif data == 'subnet_block_current':
        await subnet_block_current(update, context)
    elif data.startswith('subnet_block:'):
        ip = data[len('subnet_block:'):]
        await subnet_block_ip(update, context, ip)
    elif data == 'subnet_unblock':
        await subnet_unblock(update, context)
    elif data.startswith('subnet_ub:'):
        ip = data[len('subnet_ub:'):]
        await subnet_unblock_ip(update, context, ip)
    elif data.startswith('subnet_set:'):
        field = data[len('subnet_set:'):]
        await subnet_setup_field(update, context, field)
    elif data == 'subnet_history':
        await subnet_history(update, context)

    elif data == 'home':
        _clear_awaits(context)
        await safe_edit_text(q, context, "📋 <b>Главное меню</b>",
            parse_mode="HTML", reply_markup=get_main_keyboard())

    elif data == 'menu_openvpn':
        _clear_awaits(context)
        await safe_edit_text(q, context, "🔐 <b>OpenVPN</b>",
            parse_mode="HTML", reply_markup=_kb_openvpn())
    elif data == 'menu_routers':
        _clear_awaits(context)
        await safe_edit_text(q, context, "📡 <b>Роутеры</b>",
            parse_mode="HTML", reply_markup=_kb_routers())
    elif data == 'menu_network':
        _clear_awaits(context)
        await safe_edit_text(q, context, "🔍 <b>Сеть и Домены</b>",
            parse_mode="HTML", reply_markup=_kb_network())
    elif data == 'menu_system':
        _clear_awaits(context)
        await safe_edit_text(q, context, "⚙️ <b>Система</b>",
            parse_mode="HTML", reply_markup=_kb_system(q.from_user.id))

    elif data == 'noop':
        pass  # separator button

    # --- Backup hub callbacks ---
    elif data == 'backup_upload_prompt':
        await safe_edit_text(q, context,
            "Отправьте файл бэкапа OpenVPN (.tar.gz) в чат.\n"
            "Бот сохранит его в /root для последующего восстановления.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='backup_hub')]]))
        context.user_data['await_backup_upload'] = True

    elif data == 'rr_restore_prompt':
        await safe_edit_text(q, context,
            "Отправьте файл бэкапа Remote Refresh (.zip) в чат.\n"
            "Бот восстановит IP, домены, историю и флаги.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='backup_hub')]]))
        context.user_data['await_rr_restore'] = True

    # --- OVPN EDIT callbacks ---
    elif data == 'ovpn_edit_menu':
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⚙️ server.conf", callback_data='ovpn_view_server_conf')],
            [InlineKeyboardButton("📄 client-template.txt", callback_data='ovpn_view_client_template')],
            [InlineKeyboardButton("❌ Отмена", callback_data='ovpn_edit_cancel')],
        ])
        await safe_edit_text(q, context, "Выберите файл для просмотра/редактирования:", reply_markup=kb)

    elif data == 'ovpn_view_server_conf':
        path = OVPN_EDIT_FILES["server_conf"]
        try:
            with open(path, "r", encoding="utf-8") as f:
                file_content = f.read()
        except OSError as exc:
            await safe_edit_text(q, context, f"❌ Не удалось прочитать: {exc}")
            return
        if len(file_content) > 3900:
            await q.message.reply_document(
                document=file_content.encode("utf-8"),
                filename="server.conf",
                caption="Отправьте новое содержимое файла целиком для замены, или /cancel для отмены."
            )
            await safe_edit_text(q, context, "Файл отправлен выше (слишком длинный для сообщения).")
        else:
            await safe_edit_text(q, context,
                f"<b>server.conf:</b>\n<pre>{escape(file_content)}</pre>\n\n"
                "Отправьте новое содержимое файла целиком для замены.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ovpn_edit_cancel')]]))
        context.user_data['await_ovpn_edit'] = 'server_conf'

    elif data == 'ovpn_view_client_template':
        path = OVPN_EDIT_FILES["client_template"]
        try:
            with open(path, "r", encoding="utf-8") as f:
                file_content = f.read()
        except OSError as exc:
            await safe_edit_text(q, context, f"❌ Не удалось прочитать: {exc}")
            return
        if len(file_content) > 3900:
            await q.message.reply_document(
                document=file_content.encode("utf-8"),
                filename="client-template.txt",
                caption="Отправьте новое содержимое файла целиком для замены."
            )
            await safe_edit_text(q, context, "Файл отправлен выше.",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ovpn_edit_cancel')]]))
        else:
            await safe_edit_text(q, context,
                f"<b>client-template.txt:</b>\n<pre>{escape(file_content)}</pre>\n\n"
                "Отправьте новое содержимое файла целиком для замены.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ovpn_edit_cancel')]]))
        context.user_data['await_ovpn_edit'] = 'client_template'

    elif data == 'ovpn_edit_cancel':
        context.user_data.pop('await_ovpn_edit', None)
        await safe_edit_text(q, context, "Отменено.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_openvpn')]]))

    # --- Restart callbacks ---
    elif data == 'restart_menu':
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🔁 OpenVPN", callback_data='rst_openvpn')],
            [InlineKeyboardButton("🤖 Бот", callback_data='rst_bot')],
            [InlineKeyboardButton("❌ Отмена", callback_data='rst_cancel')],
        ])
        await safe_edit_text(q, context, "Что перезагрузить?", reply_markup=kb)

    elif data == 'rst_openvpn':
        await safe_edit_text(q, context, "Перезагрузка OpenVPN...")
        try:
            result = subprocess.run(
                ["systemctl", "restart", "openvpn@server"],
                capture_output=True, text=True, timeout=30,
            )
            if result.returncode == 0:
                await safe_edit_text(q, context, "✅ OpenVPN перезагружен.")
            else:
                err = result.stderr.strip() or "неизвестная ошибка"
                await safe_edit_text(q, context, f"❌ Ошибка:\n{err}")
        except Exception as exc:
            await safe_edit_text(q, context, f"❌ Ошибка: {exc}")

    elif data == 'rst_bot':
        await safe_edit_text(q, context, "🔄 Перезагрузка бота через 2 сек...")
        await asyncio.sleep(2)
        subprocess.Popen(["systemctl", "restart", "remote-refresh-bot"])

    elif data == 'rst_cancel':
        await safe_edit_text(q, context, "Отменено.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_system')]]))

    elif data == 'git_pull':
        if q.from_user.id != ADMIN_ID:
            await q.answer("⛔ Только для администратора", show_alert=True)
            return
        await safe_edit_text(q, context, "📥 Git Pull...")
        try:
            r1 = subprocess.run(
                ["git", "-C", "/opt/remote_refresh", "pull"],
                capture_output=True, text=True, timeout=30)
            pull_out = r1.stdout.strip() or r1.stderr.strip()
            if "Already up to date" in pull_out:
                await safe_edit_text(q, context, f"📥 <b>Git Pull:</b>\n<pre>{escape(pull_out)}</pre>\n\nОбновлений нет.",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_system')]]))
            else:
                shutil.copy2("/opt/remote_refresh/bot/bot.py", "/root/monitor_bot/bot.py")
                # bot.py imports backup_restore.py from the same folder — copying only
                # bot.py left the backup fixes stuck in /opt/remote_refresh.
                for _extra in ("backup_restore.py",):
                    _src = os.path.join("/opt/remote_refresh/bot", _extra)
                    if os.path.isfile(_src):
                        shutil.copy2(_src, os.path.join("/root/monitor_bot", _extra))
                # Sync router scripts to webroot
                _ws_src = "/opt/remote_refresh/router/update_script.sh"
                _ws_dst = "/var/www/html/router/update_script.sh"
                if os.path.isfile(_ws_src):
                    os.makedirs(os.path.dirname(_ws_dst), exist_ok=True)
                    atomic_write(_ws_dst, open(_ws_src, encoding="utf-8").read())
                    rr_write_hmac(_ws_dst)
                # version.txt is managed by the bot at runtime — do NOT
                # overwrite from git (git has a stale copy).  Only seed it
                # if the webroot file doesn't exist yet.
                _vt_src = "/opt/remote_refresh/router/version.txt"
                _vt_dst = "/var/www/html/router/version.txt"
                if os.path.isfile(_vt_src) and not os.path.isfile(_vt_dst):
                    shutil.copy2(_vt_src, _vt_dst)
                    rr_write_hmac(_vt_dst)
                _bc_src = "/opt/remote_refresh/router/beacon.txt"
                _bc_dst = "/var/www/html/router/beacon.txt"
                if os.path.isfile(_bc_src):
                    shutil.copy2(_bc_src, _bc_dst)
                _pr_src = "/opt/remote_refresh/router/protocol.txt"
                _pr_dst = "/var/www/html/router/protocol.txt"
                if os.path.isfile(_pr_src):
                    shutil.copy2(_pr_src, _pr_dst)
                await safe_edit_text(q, context,
                    f"📥 <b>Git Pull:</b>\n<pre>{escape(pull_out[:2000])}</pre>\n\n"
                    "✅ bot.py и backup_restore.py скопированы.\n🔄 Перезапуск бота через 2 сек...",
                    parse_mode="HTML")
                await asyncio.sleep(2)
                subprocess.Popen(["systemctl", "restart", "remote-refresh-bot"])
        except Exception as e:
            await safe_edit_text(q, context, f"❌ Ошибка: {e}",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='menu_system')]]))

    # --- SSH Routers ---
    elif data == 'ssh_routers':
        _clear_awaits(context)
        await ssh_menu(update, context)
    # --- Reverse tunnel ---
    elif data == 'rt_menu':
        await rtunnel_menu(update, context)
    elif data == 'rt_set_ip':
        await rtunnel_set_ip_start(update, context)
    elif data == 'rt_key_menu':
        await rtunnel_key_menu(update, context)
    elif data in ('rt_key_gen', 'rt_key_regen'):
        await rtunnel_key_generate(update, context)
    elif data == 'rt_deploy_key':
        await rtunnel_deploy_key_start(update, context)
    elif data == 'rt_setup':
        await rtunnel_setup_start(update, context)
    elif data == 'rt_ports':
        await rtunnel_ports(update, context)
    elif data == 'rt_ports_notdeployed':
        await rtunnel_ports(update, context, show_filter="not_deployed")
    elif data == 'rt_assign_all':
        await rtunnel_assign_all(update, context)
    elif data == 'rt_deploy_select':
        await rtunnel_deploy_select(update, context)
    elif data.startswith('rt_deploy:'):
        await rtunnel_deploy_one(update, context, data[len('rt_deploy:'):])
    elif data == 'rt_deploy_all':
        await rtunnel_deploy_all(update, context)
    elif data == 'rt_check_autostart':
        await rtunnel_check_autostart(update, context)
    elif data == 'rt_watch_toggle':
        tunnel_watch_set(not tunnel_watch_enabled())
        await rtunnel_menu(update, context)
    elif data == 'ssh_list':
        await ssh_list_routers(update, context)
    elif data == 'ssh_add':
        await ssh_add_start(update, context)
    elif data == 'ssh_isp_tag':
        await ssh_isp_tag_menu(update, context)
    elif data.startswith('ssh_isp_toggle:'):
        await ssh_isp_toggle(update, context, data[len('ssh_isp_toggle:'):])
    elif data == 'ssh_isp_sel_all':
        await ssh_isp_sel_all(update, context)
    elif data == 'ssh_isp_sel_none':
        await ssh_isp_sel_none(update, context)
    elif data == 'ssh_isp_sel_untagged':
        await ssh_isp_sel_untagged(update, context)
    elif data.startswith('ssh_isp_bulk:'):
        await ssh_isp_bulk(update, context, data[len('ssh_isp_bulk:'):])
    elif data.startswith('ssh_isp_apply:'):
        await _ssh_isp_apply(update, context, data[len('ssh_isp_apply:'):])
    elif data == 'ssh_isp_auto':
        await ssh_isp_auto_detect(update, context)
    elif data == 'ssh_isp_auto_gw':
        await ssh_isp_auto_gateway(update, context)
    elif data.startswith('ssh_isp_auto_apply:'):
        await _ssh_isp_auto_apply(update, context, data[len('ssh_isp_auto_apply:'):])
    # --- Speedtest ---
    elif data == 'ssh_speed_menu':
        await ssh_speed_menu(update, context)
    elif data.startswith('ssh_speed_size:'):
        context.user_data['speed_size_mb'] = int(data.split(':')[1])
        await ssh_speed_menu(update, context)
    elif data.startswith('ssh_speed_method:'):
        context.user_data['speed_method'] = data.split(':')[1]
        await ssh_speed_menu(update, context)
    elif data == 'ssh_speed_one':
        await ssh_speed_select(update, context)
    elif data == 'ssh_speed_multi':
        context.user_data['speed_selected'] = []
        await ssh_speed_multi_select(update, context)
    elif data.startswith('ssh_speed_toggle:'):
        cn = data[len('ssh_speed_toggle:'):]
        sel = context.user_data.get('speed_selected', [])
        if cn in sel:
            sel.remove(cn)
        else:
            sel.append(cn)
        context.user_data['speed_selected'] = sel
        await ssh_speed_multi_select(update, context)
    elif data == 'ssh_speed_multi_go':
        targets = context.user_data.pop('speed_selected', [])
        if targets:
            await _do_speedtest(update.callback_query, context, targets)
        else:
            await safe_edit_text(update.callback_query, context, "⚠️ Ни один роутер не выбран.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))
    elif data.startswith('ssh_speed_run:'):
        cn = data[len('ssh_speed_run:'):]
        await _do_speedtest(update.callback_query, context, [cn])
    elif data.startswith('ssh_speed_grp:'):
        gid = data[len('ssh_speed_grp:'):]
        online = get_online_clients()
        g = load_ip_groups().get(gid, {})
        targets = [cn for cn in sorted(g.get("routers", []), key=_natural_key) if cn in online]
        if targets:
            await _do_speedtest(update.callback_query, context, targets)
        else:
            await safe_edit_text(update.callback_query, context, "В группе нет онлайн роутеров.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))
    elif data.startswith('ssh_speed_isp:'):
        isp = data[len('ssh_speed_isp:'):]
        routers = load_routers()
        online = get_online_clients()
        ipg = load_ip_groups()
        targets = [cn for cn in sorted(routers.keys(), key=_natural_key)
                   if cn in online and routers[cn].get("isp") == isp and not ip_group_of(cn, ipg)]
        if targets:
            await _do_speedtest(update.callback_query, context, targets)
        else:
            await safe_edit_text(update.callback_query, context,
                f"Нет онлайн роутеров с тегом {ISP_NAMES.get(isp, isp)}.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))
    elif data == 'ssh_speed_all':
        routers = load_routers()
        online = get_online_clients()
        targets = [cn for cn in sorted(routers.keys(), key=_natural_key) if cn in online]
        if targets:
            await _do_speedtest(update.callback_query, context, targets)
        else:
            await safe_edit_text(update.callback_query, context, "Нет онлайн роутеров.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))

    elif data.startswith('ssh_speed_cancel:'):
        cancel_key = data[len('ssh_speed_cancel:'):]
        context.user_data[cancel_key] = True
        await update.callback_query.answer("⏹ Отмена...")
    # --- CN Watch ---
    elif data == 'cn_watch_menu':
        await cn_watch_menu(update, context)
    elif data == 'cn_watch_add':
        await cn_watch_add(update, context)
    elif data.startswith('cn_watch_toggle:'):
        await cn_watch_toggle(update, context, data[len('cn_watch_toggle:'):])
    elif data.startswith('cn_watch_apply:'):
        await cn_watch_apply(update, context, data[len('cn_watch_apply:'):])
    elif data.startswith('cn_watch_detail:'):
        await cn_watch_detail(update, context, int(data[len('cn_watch_detail:'):]))
    elif data.startswith('cn_watch_mode:'):
        parts = data[len('cn_watch_mode:'):].split(':', 1)
        await cn_watch_mode_change(update, context, int(parts[0]), parts[1])
    elif data.startswith('cn_watch_del:'):
        await cn_watch_del(update, context, int(data[len('cn_watch_del:'):]))
    elif data == 'cn_watch_clear':
        await cn_watch_clear(update, context)
    # --- Notes ---
    elif data == 'notes_menu':
        await notes_menu(update, context)
    elif data == 'note_add':
        await note_add_start(update, context)
    elif data.startswith('note_view:'):
        await note_view(update, context, int(data[len('note_view:'):]))
    elif data.startswith('note_edit:'):
        await note_edit_start(update, context, int(data[len('note_edit:'):]))
    elif data.startswith('note_del:'):
        await note_delete(update, context, int(data[len('note_del:'):]))
    elif data == 'note_clear_confirm':
        await note_clear_confirm(update, context)
    elif data == 'note_clear_yes':
        await note_clear_yes(update, context)
    elif data == 'ssh_ping_all':
        await ssh_ping_all(update, context)
    elif data == 'ssh_check_ver':
        await ssh_check_ver_menu(update, context)
    elif data == 'ssh_ver_select':
        await ssh_ver_select(update, context)
    elif data.startswith('ssh_ver_one:'):
        await ssh_ver_one(update, context, data[len('ssh_ver_one:'):])
    elif data == 'ssh_ver_all':
        await ssh_ver_all(update, context)
    elif data.startswith('ssh_status:'):
        cn = data[len('ssh_status:'):]
        await ssh_router_status(update, context, cn)
    elif data.startswith('ssh_mf_block:'):
        cn = data[len('ssh_mf_block:'):]
        await ssh_mf_block_menu(update, context, cn)
    elif data.startswith('ssh_mf_doblock:'):
        # ssh_mf_doblock:CN:MAC
        parts_d = data[len('ssh_mf_doblock:'):].split(':', 1)
        if len(parts_d) == 2:
            await ssh_mf_do_block(update, context, parts_d[0], parts_d[1])
    elif data.startswith('ssh_mf_unblock:'):
        cn = data[len('ssh_mf_unblock:'):]
        await ssh_mf_unblock_menu(update, context, cn)
    elif data.startswith('ssh_mf_dounblock:'):
        parts_d = data[len('ssh_mf_dounblock:'):].split(':', 1)
        if len(parts_d) == 2:
            await ssh_mf_do_unblock(update, context, parts_d[0], parts_d[1])
    elif data.startswith('ssh_radio_set:'):
        parts_r = data[len('ssh_radio_set:'):].rsplit(':', 2)
        if len(parts_r) == 3 and parts_r[1] in ("2g", "5g") and parts_r[2] in ("0", "1"):
            await ssh_radio_set(update, context, parts_r[0], parts_r[1], parts_r[2] == "1")
    elif data.startswith('ssh_radio:'):
        await ssh_radio_menu(update, context, data[len('ssh_radio:'):])
    elif data.startswith('ssh_ssid:'):
        await ssh_ssid_menu(update, context, data[len('ssh_ssid:'):])
    elif data.startswith('ssh_ssid_band:'):
        parts_s = data[len('ssh_ssid_band:'):].rsplit(':', 1)
        if len(parts_s) == 2 and parts_s[1] in ("2g", "5g", "both"):
            await ssh_ssid_band(update, context, parts_s[0], parts_s[1])
    elif data.startswith('ssh_wifipass:'):
        cn = data[len('ssh_wifipass:'):]
        await ssh_wifipass_menu(update, context, cn)
    elif data.startswith('ssh_wifipass_band:'):
        # ssh_wifipass_band:CN:BAND
        parts_d = data[len('ssh_wifipass_band:'):].split(':', 1)
        if len(parts_d) == 2:
            await ssh_wifipass_band(update, context, parts_d[0], parts_d[1])
    elif data.startswith('ssh_monitor_off:'):
        cn = data[len('ssh_monitor_off:'):]
        await ssh_dns_monitor_off(update, context, cn)
    elif data.startswith('ssh_monitor:'):
        cn = data[len('ssh_monitor:'):]
        await ssh_dns_monitor(update, context, cn)
    elif data == 'ssh_select_status':
        await ssh_select_router(update, context, 'ssh_status')
    elif data == 'ssh_select_update':
        await ssh_select_router(update, context, 'ssh_update')
    elif data == 'ssh_select_deploy':
        await ssh_deploy_mode_menu(update, context)
    elif data == 'ssh_deploy_one':
        await ssh_select_router(update, context, 'ssh_deploy')
    elif data == 'ssh_deploy_multi':
        context.user_data['ssh_deploy_selected'] = []
        await ssh_deploy_multi_select(update, context)
    elif data.startswith('ssh_deploy_toggle:'):
        cn = data[len('ssh_deploy_toggle:'):]
        sel = context.user_data.get('ssh_deploy_selected', [])
        if cn in sel:
            sel.remove(cn)
        else:
            sel.append(cn)
        context.user_data['ssh_deploy_selected'] = sel
        await ssh_deploy_multi_select(update, context)
    elif data == 'ssh_deploy_multi_done':
        sel = context.user_data.get('ssh_deploy_selected', [])
        if not sel:
            await safe_edit_text(q, context, "Ни один роутер не выбран.",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_select_deploy')]]))
        else:
            context.user_data['ssh_deploy_targets'] = sel
            saved_front = ""
            try:
                with open(DEPLOY_FRONT_IP_FILE, "r") as f:
                    saved_front = f.read().strip()
            except FileNotFoundError:
                pass
            kb = []
            if saved_front:
                kb.append([InlineKeyboardButton(f"✅ {saved_front}", callback_data=f'ssh_deploy_multi_use:{saved_front}')])
            kb.append([InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')])
            names = ", ".join(sel)
            hint = f"\nПоследний фронт: <code>{saved_front}</code>" if saved_front else ""
            await safe_edit_text(q, context,
                f"📦 <b>Залить скрипт на {len(sel)} роутеров</b>\n"
                f"({names})\n\n"
                f"Введите IP фронт-сервера.{hint}\n\n"
                f"Или отправьте новый IP:",
                parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
            context.user_data['await_ssh_deploy_ip'] = True
            context.user_data['ssh_deploy_cn'] = '__multi__'
    elif data.startswith('ssh_deploy_multi_use:'):
        front_ip = data[len('ssh_deploy_multi_use:'):]
        targets = context.user_data.pop('ssh_deploy_targets', [])
        context.user_data.pop('await_ssh_deploy_ip', None)
        context.user_data.pop('ssh_deploy_cn', None)
        if targets:
            await _do_ssh_deploy_multi(q, context, targets, front_ip)
    elif data == 'ssh_deploy_all':
        routers = load_routers()
        if not routers:
            await safe_edit_text(q, context, "Список роутеров пуст.")
            return
        context.user_data['ssh_deploy_targets'] = sorted(routers.keys(), key=_natural_key)
        saved_front = ""
        try:
            with open(DEPLOY_FRONT_IP_FILE, "r") as f:
                saved_front = f.read().strip()
        except FileNotFoundError:
            pass
        kb = []
        if saved_front:
            kb.append([InlineKeyboardButton(f"✅ {saved_front}", callback_data=f'ssh_deploy_multi_use:{saved_front}')])
        kb.append([InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')])
        hint = f"\nПоследний фронт: <code>{saved_front}</code>" if saved_front else ""
        await safe_edit_text(q, context,
            f"📦 <b>Залить скрипт на ВСЕ роутеры ({len(routers)})</b>\n\n"
            f"Введите IP фронт-сервера.{hint}\n\n"
            f"Или отправьте новый IP:",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        context.user_data['await_ssh_deploy_ip'] = True
        context.user_data['ssh_deploy_cn'] = '__multi__'
    elif data.startswith('ssh_deploy:'):
        cn = data[len('ssh_deploy:'):]
        context.user_data['ssh_deploy_cn'] = cn
        # Read last saved front IP
        saved_front = ""
        try:
            with open(DEPLOY_FRONT_IP_FILE, "r") as f:
                saved_front = f.read().strip()
        except FileNotFoundError:
            pass
        front_ip = rr_read_file(RR_IP_FILE, "").strip()
        kb = []
        if saved_front:
            kb.append([InlineKeyboardButton(f"✅ {saved_front}", callback_data=f'ssh_deploy_use:{saved_front}')])
        kb.append([InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')])
        hint = f"\nПоследний фронт: <code>{saved_front}</code>" if saved_front else ""
        await safe_edit_text(q, context,
            f"📦 <b>Залить скрипт на {cn}</b>\n\n"
            f"Введите IP фронт-сервера (через который роутер скачает скрипт).{hint}\n\n"
            f"Или отправьте новый IP:",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))
        context.user_data['await_ssh_deploy_ip'] = True
    elif data.startswith('ssh_deploy_use:'):
        # Quick-select saved front IP
        front_ip = data[len('ssh_deploy_use:'):]
        cn = context.user_data.pop('ssh_deploy_cn', None)
        context.user_data.pop('await_ssh_deploy_ip', None)
        if not cn:
            await safe_edit_text(q, context, "Ошибка: роутер не выбран.")
            return
        await _do_ssh_deploy(q.message, context, cn, front_ip, edit_msg=q)
    elif data == 'ssh_select_heal':
        await ssh_select_router(update, context, 'ssh_heal')
    elif data == 'ssh_select_reboot':
        await ssh_select_router(update, context, 'ssh_reboot')
    elif data == 'ssh_select_cmd':
        _clear_awaits(context)
        await ssh_cmd_mode_menu(update, context)
    elif data == 'ssh_cmd_one':
        await ssh_select_router(update, context, 'ssh_cmd')
    elif data == 'ssh_cmd_all':
        context.user_data['await_ssh_cmd'] = '__all__'
        await safe_edit_text(q, context, "💻 Введите команду для <b>ВСЕХ</b> роутеров:", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_select_cmd')]]))
    elif data == 'ssh_cmd_multi':
        context.user_data['ssh_cmd_selected'] = []
        await ssh_cmd_multi_select(update, context)
    elif data.startswith('ssh_cmd_toggle:'):
        cn = data[len('ssh_cmd_toggle:'):]
        sel = context.user_data.get('ssh_cmd_selected', [])
        if cn in sel:
            sel.remove(cn)
        else:
            sel.append(cn)
        context.user_data['ssh_cmd_selected'] = sel
        await ssh_cmd_multi_select(update, context)
    elif data == 'ssh_cmd_multi_done':
        sel = context.user_data.get('ssh_cmd_selected', [])
        if not sel:
            await safe_edit_text(q, context, "Ни один роутер не выбран.",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_select_cmd')]]))
        else:
            context.user_data['await_ssh_cmd'] = sel
            names = ", ".join(sel)
            await safe_edit_text(q, context, f"💻 Введите команду для: <b>{names}</b>", parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_select_cmd')]]))
    elif data == 'ssh_select_edit':
        await ssh_select_router(update, context, 'ssh_edit')
    elif data == 'ssh_select_delete':
        await ssh_select_router(update, context, 'ssh_delete')
    elif data.startswith('ssh_update:'):
        cn = data[len('ssh_update:'):]
        await ssh_update_script(update, context, cn)
    elif data.startswith('ssh_heal:'):
        cn = data[len('ssh_heal:'):]
        await ssh_heal_router(update, context, cn)
    elif data.startswith('ssh_reboot:'):
        cn = data[len('ssh_reboot:'):]
        await ssh_reboot_router(update, context, cn)
    elif data == 'ssh_laggards':
        await ssh_laggards(update, context)
    elif data.startswith('lag_fix_one:'):
        cn = data[len('lag_fix_one:'):]
        front = ""
        try:
            with open(DEPLOY_FRONT_IP_FILE) as f:
                front = f.read().strip()
        except Exception:
            pass
        if not front:
            await safe_edit_text(q, context,
                "❌ Не знаю, через какой фронт заливать: сначала сделайте один деплой "
                "через «📦 Залить скрипт», бот запомнит фронт.")
        else:
            await _do_ssh_deploy_multi(q, context, [cn], front)
    elif data.startswith('lag_ignore:'):
        cn = data[len('lag_ignore:'):]
        st = _lag_notify_load()
        if cn not in st["ignored"]:
            st["ignored"].append(cn)
        st["notified"] = [c for c in st["notified"] if c != cn]
        st["seen"].pop(cn, None)
        _lag_notify_save(st)
        await safe_edit_text(q, context,
            f"🙈 За <b>{escape(cn)}</b> больше не следим: ни в осмотре, ни в уведомлениях.\n"
            f"Вернуть можно на экране «🩺 Отставшие роутеры».",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🩺 Осмотреть снова", callback_data='ssh_laggards')],
                [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
    elif data == 'lag_unignore_all':
        st = _lag_notify_load()
        st["ignored"] = []
        _lag_notify_save(st)
        await ssh_laggards(update, context)
    elif data == 'lag_notify_toggle':
        st = _lag_notify_load()
        st["enabled"] = not st["enabled"]
        _lag_notify_save(st)
        # The query is already answered by the dispatcher, so a popup would
        # not show — reply with a short message instead.
        await q.message.reply_text(
            "🔔 Уведомления об отставших роутерах включены" if st["enabled"]
            else "🔕 Уведомления об отставших роутерах выключены.\n"
                 "Включить обратно: SSH Роутеры → 🩺 Отставшие роутеры.")
    elif data == 'ssh_laggards_idfix':
        await ssh_laggards_idfix(update, context)
    elif data == 'ssh_laggards_fix':
        pending = context.user_data.pop('laggards_fix', None)
        if not pending:
            await safe_edit_text(q, context, "Список устарел, запустите осмотр заново.")
        else:
            await _do_ssh_deploy_multi(q, context, pending["targets"], pending["front_ip"])
    elif data == 'ssh_deploy_retry':
        pending = context.user_data.pop('deploy_retry', None)
        if not pending or not pending.get("targets"):
            await safe_edit_text(q, context, "Список для повтора потерян, запустите деплой заново.")
        else:
            await _do_ssh_deploy_multi(q, context, pending["targets"], pending["front_ip"])
    elif data == 'ssh_cmd_confirm':
        pending = context.user_data.pop('ssh_cmd_pending', None)
        if not pending:
            await safe_edit_text(q, context, "Команда устарела, введите её заново.")
        else:
            await safe_edit_text(q, context,
                f"✅ Подтверждено: <code>{escape(pending['cmd'][:200])}</code>",
                parse_mode="HTML")
            await _ssh_cmd_execute(q.message, context, pending["targets"],
                                   pending["cmd"], pending["label"])
    elif data == 'ssh_cmd_cancel':
        context.user_data.pop('ssh_cmd_pending', None)
        await safe_edit_text(q, context, "❌ Команда отменена, на роутеры ничего не ушло.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ SSH Роутеры", callback_data='ssh_routers')]]))
    elif data.startswith('ssh_cmd:'):
        cn = data[len('ssh_cmd:'):]
        context.user_data['await_ssh_cmd'] = cn
        context.user_data.pop('await_ssh_add', None)
        await safe_edit_text(q, context, f"💻 Введите команду для <b>{cn}</b>:", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_select_cmd')]]))
    elif data.startswith('ssh_edit:'):
        cn = data[len('ssh_edit:'):]
        context.user_data['await_ssh_edit'] = cn
        context.user_data.pop('await_ssh_add', None)
        routers = load_routers()
        r = routers.get(cn, {})
        await safe_edit_text(q, context,
            f"✏️ <b>Редактировать {cn}</b>\n\n"
            f"Текущие: user=<code>{r.get('user','admin')}</code> port=<code>{r.get('port',22)}</code>\n\n"
            f"Введите новый пароль (или user:password или user:password:port):",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))
    elif data.startswith('ssh_delete:'):
        cn = data[len('ssh_delete:'):]
        routers = load_routers()
        if cn in routers:
            del routers[cn]
            save_routers(routers)
            await safe_edit_text(q, context, f"🗑️ Роутер <b>{cn}</b> удалён.", parse_mode="HTML")
        else:
            await safe_edit_text(q, context, "Роутер не найден.")

    # --- Change password callbacks ---
    elif data == 'ssh_fullsetup_select':
        await ssh_select_router(update, context, 'ssh_fullsetup')
    elif data.startswith('ssh_fullsetup_go:'):
        await ssh_fullsetup_run(update, context, data[len('ssh_fullsetup_go:'):])
    elif data.startswith('ssh_fullsetup:'):
        await ssh_fullsetup_confirm(update, context, data[len('ssh_fullsetup:'):])
    elif data == 'ssh_stdpass':
        await ssh_stdpass_start(update, context)
    elif data == 'ssh_chpass_menu':
        await ssh_chpass_mode_menu(update, context)
    elif data == 'ssh_chpass_one':
        await ssh_select_router(update, context, 'ssh_chpass')
    elif data == 'ssh_chpass_all':
        context.user_data['ssh_chpass_targets'] = '__all__'
        await safe_edit_text(q, context,
            "🔑 <b>Сменить пароль на ВСЕХ роутерах</b>\n\n"
            "Введите новый пароль:",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))
        context.user_data['await_ssh_chpass'] = True
        context.user_data.pop('await_ssh_add', None)
    elif data == 'ssh_chpass_multi':
        context.user_data['ssh_chpass_selected'] = []
        await ssh_chpass_multi_select(update, context)
    elif data.startswith('ssh_chpass_toggle:'):
        cn = data[len('ssh_chpass_toggle:'):]
        sel = context.user_data.get('ssh_chpass_selected', [])
        if cn in sel:
            sel.remove(cn)
        else:
            sel.append(cn)
        context.user_data['ssh_chpass_selected'] = sel
        await ssh_chpass_multi_select(update, context)
    elif data == 'ssh_chpass_multi_done':
        sel = context.user_data.get('ssh_chpass_selected', [])
        if not sel:
            await safe_edit_text(q, context, "Не выбрано ни одного роутера.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_chpass_menu')]]))
        else:
            context.user_data['ssh_chpass_targets'] = sel
            names = ", ".join(sel)
            await safe_edit_text(q, context,
                f"🔑 <b>Сменить пароль на: {names}</b>\n\n"
                "Введите логин и пароль через пробел:\n"
                "<code>admin новый_пароль</code>\n\n"
                "Или только пароль (логин = admin):",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))
            context.user_data['await_ssh_chpass'] = True
            context.user_data.pop('await_ssh_add', None)
    elif data.startswith('ssh_chpass:'):
        cn = data[len('ssh_chpass:'):]
        context.user_data['ssh_chpass_targets'] = [cn]
        await safe_edit_text(q, context,
            f"🔑 <b>Сменить пароль на {cn}</b>\n\n"
            "Введите новый пароль:",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))
        context.user_data['await_ssh_chpass'] = True
        context.user_data.pop('await_ssh_add', None)

    # --- OpenVPN Ext Config callbacks ---
    elif data == 'oec_menu':
        await oec_menu(update, context)
    elif data == 'oec_rem':
        await ssh_select_router(update, context, 'oec_rem')
    elif data.startswith('oec_rem:'):
        cn = data[len('oec_rem:'):]
        await oec_remote_show(update, context, cn)
    elif data.startswith('oec_rdel:'):
        idx = int(data[len('oec_rdel:'):])
        await oec_remote_del(update, context, idx)
    elif data == 'oec_radd':
        await oec_remote_add_start(update, context)
    elif data == 'oec_apply':
        await oec_apply(update, context)
    elif data == 'oec_apply_one':
        await oec_apply_exec(update, context, 'one')
    elif data == 'oec_apply_all':
        await oec_apply_exec(update, context, '__all__')
    elif data == 'oec_refresh':
        await oec_refresh(update, context)
    elif data == 'oec_full':
        await ssh_select_router(update, context, 'oec_full')
    elif data.startswith('oec_full:'):
        cn = data[len('oec_full:'):]
        await oec_full_show(update, context, cn)
    elif data.startswith('oec_fedit:'):
        cn = data[len('oec_fedit:'):]
        await oec_full_edit_start(update, context, cn)
    elif data == 'oec_fedit_do_one':
        await oec_full_edit_exec(update, context, 'one')
    elif data == 'oec_fedit_do_all':
        await oec_full_edit_exec(update, context, '__all__')

    # --- Remote Refresh callbacks ---
    elif data == 'rr_current_ip':
        await rr_current_ip(update, context)
    elif data == 'rr_set_ip':
        await rr_set_ip_start(update, context)
    elif data == 'rr_history':
        await rr_history(update, context)
    elif data == 'rr_backup':
        await rr_backup(update, context)
    elif data == 'rr_ip_scan':
        await rr_ip_scan_toggle(update, context)
    elif data == 'rr_port_scan':
        await rr_port_scan_toggle(update, context)
    elif data == 'rr_domains':
        await rr_domains_menu(update, context)
    elif data == 'rr_dom_add':
        await rr_dom_add_start(update, context)
    elif data == 'rr_dom_remove':
        await rr_dom_remove_start(update, context)
    elif data.startswith('rr_dom_del:'):
        domain = data[len('rr_dom_del:'):]
        await rr_dom_remove_apply(update, context, domain)
    elif data == 'rr_push_domains':
        await rr_push_domains(update, context)
    elif data == 'push_dom_all':
        routers = load_routers()
        await _rr_push_dom_exec(update, context, list(routers.keys()))
    elif data == 'push_dom_one':
        await rr_push_dom_select_one(update, context)
    elif data == 'push_dom_multi':
        await rr_push_dom_select_multi(update, context)
    elif data.startswith('push_dom_run:'):
        cn = data[len('push_dom_run:'):]
        await _rr_push_dom_exec(update, context, [cn])
    elif data.startswith('push_dom_tog:'):
        cn = data[len('push_dom_tog:'):]
        await rr_push_dom_toggle(update, context, cn)
    elif data == 'push_dom_go_sel':
        selected = list(context.user_data.get('push_dom_selected', set()))
        if not selected:
            await update.callback_query.answer("Ничего не выбрано", show_alert=True)
        else:
            await _rr_push_dom_exec(update, context, selected)
    elif data == 'chk_dom_menu':
        await chk_dom_menu(update, context)
    elif data == 'chk_dom_all':
        routers = load_routers()
        await _chk_dom_exec(update, context, list(routers.keys()))
    elif data == 'chk_dom_one':
        await chk_dom_select_one(update, context)
    elif data == 'chk_dom_multi':
        await chk_dom_select_multi(update, context)
    elif data.startswith('chk_dom_run:'):
        cn = data[len('chk_dom_run:'):]
        await _chk_dom_exec(update, context, [cn])
    elif data.startswith('chk_dom_tog:'):
        cn = data[len('chk_dom_tog:'):]
        await chk_dom_toggle(update, context, cn)
    elif data == 'chk_dom_go_sel':
        selected = list(context.user_data.get('chk_dom_selected', set()))
        if not selected:
            await update.callback_query.answer("Ничего не выбрано", show_alert=True)
        else:
            await _chk_dom_exec(update, context, selected)
    elif data == 'rr_cancel':
        await rr_cancel(update, context)

    # --- Force IP callbacks ---
    elif data == 'force_ip':
        await force_ip_start(update, context)
    elif data == 'force_ip_all':
        await force_ip_exec_all(update, context)
    elif data == 'force_ip_one':
        await force_ip_select_one(update, context)
    elif data == 'force_ip_multi':
        await force_ip_select_multi(update, context)
    elif data.startswith('force_ip_t:'):
        cn = data[len('force_ip_t:'):]
        await force_ip_toggle(update, context, cn)
    elif data == 'force_ip_go':
        await force_ip_exec_selected(update, context)
    elif data.startswith('force_ip_run:'):
        cn = data[len('force_ip_run:'):]
        await force_ip_exec_one(update, context, cn)

    # --- Change Port callbacks ---
    elif data == 'check_ports':
        await check_router_ports(update, context)
    elif data == 'change_port':
        await change_port_start(update, context)
    elif data == 'script_version':
        await script_version_menu(update, context)
    elif data == 'hmac_status':
        await hmac_key_status(update, context)
    elif data == 'hmac_deploy_all':
        await hmac_key_deploy(update, context, '__all__')
    elif data.startswith('hmac_deploy_one:'):
        await hmac_key_deploy(update, context, data[len('hmac_deploy_one:'):])
    elif data == 'beacon_status':
        await beacon_status(update, context)
    elif data == 'script_ver_bump':
        await script_ver_bump(update, context)
    elif data == 'script_ver_bump_yes':
        await script_ver_bump_confirm(update, context)
    elif data == 'script_ver_set':
        await script_ver_set_start(update, context)
    elif data == 'canary_menu':
        await canary_menu(update, context)
    elif data == 'canary_set_ver':
        await canary_set_ver_start(update, context)
    elif data == 'canary_set_ids':
        await canary_set_ids_start(update, context)
    elif data == 'canary_clear':
        await canary_clear(update, context)
    elif data == 'protocol_menu':
        await protocol_menu(update, context)
    elif data == 'proto_set_udp':
        await proto_set(update, context, 'udp')
    elif data == 'proto_set_tcp':
        await proto_set(update, context, 'tcp')
    elif data == 'pptp_menu':
        _clear_awaits(context)
        await pptp_menu(update, context)
    elif data == 'pptp_set_ip':
        await pptp_set_ip_start(update, context)
    elif data == 'pptp_server':
        _clear_awaits(context)
        await pptp_server_menu(update, context)
    elif data == 'pptp_srv_setup':
        await pptp_srv_setup_start(update, context)
    elif data == 'pptp_install':
        await pptp_install_confirm(update, context)
    elif data == 'pptp_install_go':
        await pptp_install_run(update, context)
    elif data == 'pptp_clients':
        await pptp_clients_menu(update, context)
    elif data.startswith('pptp_cl_pg_'):
        await _pptp_clients_page(update, context)
    elif data == 'pptp_cl_add':
        await pptp_cl_add_start(update, context)
    elif data.startswith('pptp_cl_add1:'):
        await pptp_cl_add_one(update, context, data[len('pptp_cl_add1:'):])
    elif data == 'pptp_cl_bulk':
        await pptp_cl_bulk(update, context)
    elif data == 'pptp_cl_del':
        await pptp_cl_del_start(update, context)
    elif data == 'pptp_cl_sync':
        await pptp_cl_sync(update, context)
    elif data.startswith('pptp_cl_rm:'):
        await pptp_cl_remove(update, context, data[len('pptp_cl_rm:'):])
    # --- TM Bypass ---
    elif data == 'tm_bypass':
        _clear_awaits(context)
        await tm_bypass_menu(update, context)
    elif data == 'tmb_add':
        await tmb_add_start(update, context)
    elif data == 'tmb_del':
        await tmb_del_menu(update, context)
    elif data.startswith('tmb_del_'):
        idx = int(data[len('tmb_del_'):])
        await tmb_del_exec(update, context, idx)
    elif data == 'tmb_deploy_pick':
        await tmb_deploy_pick(update, context)
    elif data.startswith('tmb_dep_'):
        cn = data[len('tmb_dep_'):]
        await tmb_deploy_one(update, context, cn)
    elif data == 'tmb_deploy_all':
        await tmb_deploy_all(update, context)
    elif data == 'vpn_switch':
        await vpn_switch_menu(update, context)
    elif data == 'vpn_to_pptp':
        await vpn_switch_select(update, context, 'pptp')
    elif data == 'vpn_to_ovpn':
        await vpn_switch_select(update, context, 'openvpn')
    elif data.startswith('vpn_sw_pptp:'):
        await vpn_switch_exec(update, context, 'pptp', data[len('vpn_sw_pptp:'):])
    elif data.startswith('vpn_sw_openvpn:'):
        await vpn_switch_exec(update, context, 'openvpn', data[len('vpn_sw_openvpn:'):])
    elif data == 'emergency':
        _clear_awaits(context)
        await emergency_menu(update, context)
    elif data == 'emg_edit':
        await emergency_edit_start(update, context)
    elif data == 'emg_on':
        await emergency_toggle(update, context, True)
    elif data == 'emg_off':
        await emergency_toggle(update, context, False)
    elif data == 'emg_on_confirm':
        await emergency_on_confirm(update, context)
    elif data == 'emg_apply_one':
        await emg_apply_select(update, context)
    elif data.startswith('emg_apply:'):
        await emg_apply_one(update, context, data[len('emg_apply:'):])
    elif data == 'pptp_emg_on':
        q = update.callback_query
        await q.answer()
        set_pptp_emergency(True)
        rr_append_history("PPTP_EMERGENCY_ON")
        await emergency_menu(update, context)
    elif data == 'pptp_emg_off':
        q = update.callback_query
        await q.answer()
        set_pptp_emergency(False)
        rr_append_history("PPTP_EMERGENCY_OFF")
        await emergency_menu(update, context)

    # --- Auto IP callbacks ---
    elif data == 'aip_menu':
        _clear_awaits(context)
        await auto_ip_menu(update, context)
    elif data == 'aip_toggle_ovpn':
        await auto_ip_toggle(update, context, "ovpn")
    elif data == 'aip_toggle_pptp':
        await auto_ip_toggle(update, context, "pptp")
    elif data == 'aip_toggle':
        await auto_ip_toggle(update, context)
    elif data == 'aip_add':
        await auto_ip_add_start(update, context)
    elif data == 'aip_remove':
        await auto_ip_remove_menu(update, context)
    elif data.startswith('aip_del:'):
        ip = data[len('aip_del:'):]
        await auto_ip_remove_apply(update, context, ip)
    elif data.startswith('aip_delyes:'):
        mode, ip = data[len('aip_delyes:'):].split(':', 1)
        await auto_ip_remove_apply(update, context, ip, mode if mode in ("all", "pool") else "")
    elif data == 'aip_reorder':
        await auto_ip_reorder_menu(update, context)
    elif data == 'aip_ping':
        await auto_ip_ping_all(update, context)
    elif data == 'aip_compare':
        await auto_ip_compare(update, context)
    # --- AWS Lightsail ---
    elif data == 'aws_menu':
        await aws_menu(update, context)
    elif data == 'aws_install':
        await aws_install(update, context)
    elif data == 'aws_add':
        await aws_add_start(update, context)
    elif data == 'aws_accs':
        await aws_accounts_menu(update, context)
    elif data == 'aws_sync':
        await aws_sync_handler(update, context)
    elif data.startswith('aws_acc:'):
        await aws_account_view(update, context, data[len('aws_acc:'):])
    elif data.startswith('aws_acc_check:'):
        await aws_account_check(update, context, data[len('aws_acc_check:'):])
    elif data.startswith('aws_acc_find:'):
        await aws_account_find_regions(update, context, data[len('aws_acc_find:'):])
    elif data.startswith('aws_acc_reg:'):
        await aws_account_regions_start(update, context, data[len('aws_acc_reg:'):])
    elif data.startswith('aws_acc_rekey:'):
        await aws_add_start(update, context, data[len('aws_acc_rekey:'):])
    elif data.startswith('aws_acc_delyes:'):
        await aws_account_delete(update, context, data[len('aws_acc_delyes:'):], True)
    elif data.startswith('aws_acc_del:'):
        await aws_account_delete(update, context, data[len('aws_acc_del:'):], False)
    elif data == 'aws_rootpw':
        await aws_rootpw_start(update, context)
    elif data == 'aws_new':
        await aws_new_step(update, context, "start")
    elif data.startswith('aws_new_acc:'):
        await aws_new_step(update, context, "acc", data[len('aws_new_acc:'):])
    elif data.startswith('aws_new_reg:'):
        await aws_new_step(update, context, "reg", data[len('aws_new_reg:'):])
    elif data.startswith('aws_new_b:'):
        await aws_new_step(update, context, "bundle", data[len('aws_new_b:'):])
    elif data.startswith('aws_new_t:'):
        await aws_new_step(update, context, "setup", data[len('aws_new_t:'):])
    elif data.startswith('aws_new_tpl:'):
        await aws_new_step(update, context, "tpl", data[len('aws_new_tpl:'):])
    elif data == 'aws_new_go':
        asyncio.create_task(aws_new_run(update, context))
    elif data == 'aws_del':
        await aws_del_menu(update, context)
    elif data.startswith('aws_del_s:'):
        await aws_del_confirm(update, context, data[len('aws_del_s:'):])
    elif data.startswith('aws_del_yes:'):
        asyncio.create_task(aws_del_run(update, context, data[len('aws_del_yes:'):]))
    elif data == 'aws_auto_toggle':
        await aws_toggle_autoswap(update, context)
    elif data == 'aws_swap':
        await aws_swap_menu(update, context)
    elif data.startswith('aws_sw:'):
        await aws_swap_confirm(update, context, data[len('aws_sw:'):])
    elif data.startswith('aws_swyes:'):
        asyncio.create_task(aws_swap_run(update, context, data[len('aws_swyes:'):]))
    elif data == 'aws_log':
        await aws_log_view(update, context)
    elif data == 'aws_bl':
        await aws_bl_menu(update, context)
    elif data.startswith('aws_bl_sec:'):
        await aws_bl_section(update, context, data[len('aws_bl_sec:'):])
    elif data.startswith('aws_bl_add:'):
        await aws_bl_add_start(update, context, data[len('aws_bl_add:'):])
    elif data.startswith('aws_bl_del:'):
        await aws_bl_del_start(update, context, data[len('aws_bl_del:'):])
    elif data.startswith('aws_bl_clryes:'):
        await aws_bl_clear(update, context, data[len('aws_bl_clryes:'):], True)
    elif data.startswith('aws_bl_clr:'):
        await aws_bl_clear(update, context, data[len('aws_bl_clr:'):], False)
    elif data == 'aip_replace':
        await auto_ip_replace_menu(update, context)
    elif data.startswith('aip_rep:'):
        old_ip = data[len('aip_rep:'):]
        await auto_ip_replace_start(update, context, old_ip)
    elif data.startswith('aip_move:'):
        # aip_move:INDEX:up or aip_move:INDEX:down
        parts = data[len('aip_move:'):].split(':')
        idx = int(parts[0])
        direction = parts[1]
        await auto_ip_move(update, context, idx, direction)
    elif data == 'aip_toggle_isp':
        await auto_ip_toggle_isp(update, context)
    elif data == 'aip_switch_all':
        await auto_ip_switch_all(update, context)
    elif data.startswith('aip_all_set:'):
        ip = data[len('aip_all_set:'):]
        await auto_ip_all_set(update, context, ip)
    elif data == 'aip_switch_agts':
        await auto_ip_switch_isp(update, context, "agts")
    elif data == 'aip_switch_telekom':
        await auto_ip_switch_isp(update, context, "telekom")
    elif data == 'ipg_menu':
        await ipg_menu(update, context)
    elif data == 'ipg_new':
        await ipg_new_start(update, context)
    elif data == 'shp_menu':
        await shp_menu(update, context)
    elif data == 'shp_toggle':
        st = _shp_load(); st["enabled"] = not st["enabled"]; _shp_save(st)
        await shp_menu(update, context)
    elif data == 'shp_auto':
        st = _shp_load(); st["auto_replace"] = not st["auto_replace"]; _shp_save(st)
        await shp_menu(update, context)
    elif data == 'shp_int':
        st = _shp_load()
        cur = st.get("interval", 30)
        nxt = SHAPING_INTERVALS[(SHAPING_INTERVALS.index(cur) + 1) % len(SHAPING_INTERVALS)] \
            if cur in SHAPING_INTERVALS else 30
        st["interval"] = nxt; _shp_save(st)
        await shp_menu(update, context)
    elif data == 'shp_pick':
        await shp_pick(update, context)
    elif data.startswith('shp_tgl:'):
        key = data[len('shp_tgl:'):]
        st = _shp_load()
        off = set(st.get("off", []))
        off.symmetric_difference_update({key})
        st["off"] = sorted(off)
        st["strikes"].pop(key, None)
        st["alerted"].pop(key, None)
        _shp_save(st)
        await shp_pick(update, context)
    elif data == 'shp_log':
        await shp_log_view(update, context)
    elif data.startswith('shp_swap:'):
        gid = data[len('shp_swap:'):]
        await safe_edit_text(q, context, "🔄 Ищу свободный рабочий IP для группы…")
        new_ip = await _shp_swap_group(gid, "(шейпинг, вручную)")
        st = _shp_load(); st["alerted"].pop(f"g:{gid}", None); st["strikes"][f"g:{gid}"] = 0; _shp_save(st)
        g = load_ip_groups().get(gid, {})
        await safe_edit_text(q, context,
            (f"✅ Группа <b>{escape(g.get('name', gid))}</b> переведена на <code>{new_ip}</code>.\n"
             f"Роутеры подхватят в течение 5 минут." if new_ip else
             "❌ Свободного рабочего IP нет. Добавьте IP в пул с тегом «👥 Для групп»."),
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("👥 Группа", callback_data=f'ipg_view:{gid}')]]))
    elif data == 'ipg_push_every':
        await ipg_push_every(update, context)
    elif data.startswith('ipg_view:'):
        await ipg_view(update, context, data[len('ipg_view:'):])
    elif data.startswith('ipg_sel:'):
        gid = data[len('ipg_sel:'):]
        context.user_data.pop(f'ipg_sel_{gid}', None)  # start from the saved state
        await ipg_select(update, context, gid)
    elif data.startswith('ipg_tog:'):
        gid, cn = data[len('ipg_tog:'):].split(':', 1)
        await ipg_toggle(update, context, gid, cn)
    elif data.startswith('ipg_save:'):
        await ipg_save(update, context, data[len('ipg_save:'):])
    elif data.startswith('ipg_push:'):
        await ipg_push_all(update, context, data[len('ipg_push:'):])
    elif data.startswith('ipg_ip:'):
        await ipg_ip_menu(update, context, data[len('ipg_ip:'):])
    elif data.startswith('ipg_ipset:'):
        gid, ip = data[len('ipg_ipset:'):].split(':', 1)
        await ipg_set_ip(q, context, gid, ip)
    elif data.startswith('ipg_iptype:'):
        gid = data[len('ipg_iptype:'):]
        _clear_awaits(context)
        context.user_data['await_ipg_ip'] = gid
        await safe_edit_text(q, context, "✏️ Введите IP для группы:",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data=f'ipg_view:{gid}')]]))
    elif data.startswith('ipg_del:'):
        await ipg_del_confirm(update, context, data[len('ipg_del:'):])
    elif data.startswith('ipg_delok:'):
        await ipg_delete(update, context, data[len('ipg_delok:'):])
    elif data == 'aip_switch_both':
        await auto_ip_switch_both(update, context)
    elif data.startswith('aip_both_set:'):
        await auto_ip_both_set(update, context, data[len('aip_both_set:'):])
    elif data.startswith('aip_isp_set:'):
        # aip_isp_set:ISP:IP
        parts = data[len('aip_isp_set:'):].split(':', 1)
        await auto_ip_isp_set(update, context, parts[0], parts[1])
    elif data == 'aip_set_isp':
        await auto_ip_set_isp_tag(update, context)
    elif data.startswith('aip_tag_pick:'):
        idx = int(data[len('aip_tag_pick:'):])
        await auto_ip_tag_pick(update, context, idx)
    elif data.startswith('aip_tag_set:'):
        # aip_tag_set:IDX:ISP
        parts = data[len('aip_tag_set:'):].split(':', 1)
        await auto_ip_tag_set(update, context, int(parts[0]), parts[1])

    # --- GOST callbacks ---
    elif data == 'gost_menu':
        _clear_awaits(context)
        await gost_menu(update, context)
    elif data == 'gost_list':
        await gost_list(update, context)
    elif data == 'gost_add':
        await gost_add_start(update, context)
    elif data.startswith('gost_edit:'):
        await gost_edit_start(update, context, data[len('gost_edit:'):])
    elif data.startswith('gost_editip:'):
        await gost_edit_ip_start(update, context, data[len('gost_editip:'):])
    elif data.startswith('gost_editcreds:'):
        await gost_edit_creds_start(update, context, data[len('gost_editcreds:'):])
    elif data.startswith('gost_del:'):
        await gost_delete(update, context, data[len('gost_del:'):])
    elif data.startswith('gost_delyes:'):
        mode, ip = data[len('gost_delyes:'):].split(':', 1)
        await gost_delete(update, context, ip, mode if mode in ("all", "gost") else "")
    elif data == 'gost_select_install':
        await _gost_select_server(update, context, 'gost_install', "⚙️ <b>Установить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_install:'):
        await gost_install(update, context, data[len('gost_install:'):])
    elif data == 'gost_select_rules':
        await _gost_select_server(update, context, 'gost_rules', "📡 <b>Настроить правила</b>\nВыберите сервер:")
    elif data.startswith('gost_rules:'):
        await gost_configure_rules_start(update, context, data[len('gost_rules:'):])
    elif data == 'gost_select_addrule':
        await _gost_select_server(update, context, 'gost_addrule', "➕ <b>Добавить правило</b>\nВыберите сервер:")
    elif data.startswith('gost_addrule:'):
        await gost_add_rule_start(update, context, data[len('gost_addrule:'):])
    elif data == 'gost_rule_more':
        await gost_rule_more(update, context)
    elif data == 'gost_rule_done':
        await gost_rule_done(update, context)
    # --- GOST Templates ---
    elif data == 'gtpl_menu':
        had = context.user_data.get('await_gtpl_manual')
        if had:
            logger.warning("gtpl_menu CLEARING await_gtpl_manual=%s", repr(had))
        for k in ('await_gtpl_manual', 'await_gtpl_name',
                  'await_gost_add', 'await_gost_edit_ip', 'await_gost_edit',
                  'await_gost_rule', 'await_gost_addrule'):
            context.user_data.pop(k, None)
        _GTPL_DRAFT.pop(update.effective_user.id, None)
        await gost_tpl_menu(update, context)
    elif data == 'gtpl_add_manual':
        await gtpl_add_manual_start(update, context)
    elif data == 'gtpl_manual_more':
        await gtpl_manual_more(update, context)
    elif data == 'gtpl_manual_done':
        await gtpl_manual_done(update, context)
    elif data == 'gtpl_save_pick':
        await gtpl_save_pick(update, context)
    elif data.startswith('gtpl_save:'):
        await gtpl_save_name(update, context, data[len('gtpl_save:'):])
    elif data == 'gtpl_apply_pick':
        await gtpl_apply_pick(update, context)
    elif data.startswith('gtpl_use:'):
        await gtpl_use_pick_server(update, context, int(data[len('gtpl_use:'):]))
    elif data.startswith('gtpl_exec:'):
        parts = data[len('gtpl_exec:'):].split(':', 1)
        await gtpl_exec(update, context, int(parts[0]), parts[1])
    elif data == 'gtpl_del':
        await gtpl_del_menu(update, context)
    elif data.startswith('gtpl_rm:'):
        await gtpl_del_exec(update, context, int(data[len('gtpl_rm:'):]))
    elif data == 'gost_select_showconf':
        await _gost_select_server(update, context, 'gost_showconf', "📄 <b>Показать конфиг</b>\nВыберите сервер:")
    elif data.startswith('gost_showconf:'):
        await gost_show_config(update, context, data[len('gost_showconf:'):])
    elif data == 'gost_ping_all':
        await gost_ping_all(update, context)
    elif data == 'gost_select_start':
        await _gost_select_server(update, context, 'gost_start', "▶️ <b>Запустить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_start:'):
        await gost_start_cmd(update, context, data[len('gost_start:'):])
    elif data == 'gost_select_stop':
        await _gost_select_server(update, context, 'gost_stop', "⏹ <b>Остановить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_stop:'):
        await gost_stop_cmd(update, context, data[len('gost_stop:'):])
    elif data == 'gost_select_restart':
        await _gost_select_server(update, context, 'gost_restart', "🔁 <b>Перезапустить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_restart:'):
        await gost_restart_cmd(update, context, data[len('gost_restart:'):])
    elif data == 'gost_select_status':
        await _gost_select_server(update, context, 'gost_status', "📊 <b>Статус GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_status:'):
        await gost_status_cmd(update, context, data[len('gost_status:'):])
    elif data == 'gost_select_log':
        await _gost_select_server(update, context, 'gost_log', "📜 <b>Лог GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_log:'):
        await gost_log_cmd(update, context, data[len('gost_log:'):])
    elif data == 'gost_select_backup':
        await _gost_select_server(update, context, 'gost_backup', "💾 <b>Бэкап GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_backup:'):
        await gost_backup_cmd(update, context, data[len('gost_backup:'):])
    elif data == 'gost_select_restore':
        await _gost_select_server(update, context, 'gost_restore', "📥 <b>Восстановить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_restore:'):
        await gost_restore_cmd(update, context, data[len('gost_restore:'):])
    elif data.startswith('gost_restore_apply:'):
        # gost_restore_apply:IP:FILENAME
        rest = data[len('gost_restore_apply:'):]
        parts = rest.split(':', 1)
        await gost_restore_apply(update, context, parts[0], parts[1])
    elif data == 'gost_select_optimize':
        await _gost_select_server(update, context, 'gost_optimize', "🚀 <b>Ускорить TCP/UDP</b>\nВыберите сервер:")
    elif data.startswith('gost_optimize:'):
        await gost_optimize_cmd(update, context, data[len('gost_optimize:'):])
    elif data == 'gost_select_uninstall':
        await _gost_select_server(update, context, 'gost_uninstall', "🗑️ <b>Удалить GOST</b>\nВыберите сервер:")
    elif data.startswith('gost_uninstall:'):
        await gost_uninstall_cmd(update, context, data[len('gost_uninstall:'):])
    elif data == 'gost_help':
        await gost_help_send(update, context)
    # --- Wizard flow callbacks ---
    elif data.startswith('wiz_setup:gost:'):
        await wiz_setup_gost(update, context, data[len('wiz_setup:gost:'):])
    elif data.startswith('wiz_setup:ipt:'):
        await wiz_setup_iptables(update, context, data[len('wiz_setup:ipt:'):])
    elif data.startswith('wiz_gtpl:'):
        parts = data[len('wiz_gtpl:'):].split(':', 1)
        await wiz_gtpl_apply(update, context, int(parts[0]), parts[1])
    elif data.startswith('wiz_aip_ask:'):
        await wiz_aip_ask(update, context, data[len('wiz_aip_ask:'):])
    elif data.startswith('wiz_aip_add:'):
        await wiz_aip_add(update, context, data[len('wiz_aip_add:'):])
    elif data.startswith('wiz_aip_replace:'):
        parts = data[len('wiz_aip_replace:'):].split(':', 1)
        await wiz_aip_replace(update, context, parts[0], parts[1])
    elif data == 'wiz_full_start':
        await wiz_full_start(update, context)
    elif data.startswith('wiz_full_type:'):
        await wiz_full_type(update, context, data[len('wiz_full_type:'):])
    elif data.startswith('wiz_full_gtpl:'):
        parts = data[len('wiz_full_gtpl:'):].split(':', 1)
        await wiz_full_gtpl_apply(update, context, int(parts[0]), parts[1])
    elif data.startswith('wiz_full_ftpl:'):
        parts = data[len('wiz_full_ftpl:'):].split(':', 1)
        await wiz_full_ftpl_apply(update, context, int(parts[0]), parts[1])
    elif data == 'gost_getroot':
        await gost_getroot_start(update, context)
    # --- PPTP iptables forward ---
    elif data == 'pptp_fwd_menu':
        context.user_data.pop('await_pptp_fwd_backend', None)
        await pptp_fwd_menu(update, context)
    elif data == 'pptp_fwd_select_install':
        await _gost_select_server(update, context, 'pptp_fwd_install',
            "🔀 <b>Установить PPTP форвард</b>\nВыберите фронт-сервер:")
    elif data.startswith('pptp_fwd_install:'):
        await pptp_fwd_install_start(update, context, data[len('pptp_fwd_install:'):])
    elif data == 'pptp_fwd_select_change':
        await _gost_select_server(update, context, 'pptp_fwd_change',
            "🔄 <b>Сменить PPTP бэкенд</b>\nВыберите фронт-сервер:")
    elif data.startswith('pptp_fwd_change:'):
        await pptp_fwd_change_start(update, context, data[len('pptp_fwd_change:'):])
    elif data == 'pptp_fwd_select_remove':
        await _gost_select_server(update, context, 'pptp_fwd_remove',
            "🗑️ <b>Удалить PPTP форвард</b>\nВыберите фронт-сервер:")
    elif data.startswith('pptp_fwd_remove:'):
        await pptp_fwd_remove(update, context, data[len('pptp_fwd_remove:'):])
    elif data == 'pptp_fwd_select_status':
        await _gost_select_server(update, context, 'pptp_fwd_status',
            "📊 <b>Статус PPTP форварда</b>\nВыберите фронт-сервер:")
    elif data.startswith('pptp_fwd_status:'):
        await pptp_fwd_status(update, context, data[len('pptp_fwd_status:'):])
    elif data == 'pptp_fwd_add_more_ovpn':
        d = context.user_data.get('await_pptp_fwd_backend')
        if d:
            d['step'] = 'ovpn'
            await safe_edit_text(q, context,
                "Введите правило DNAT в формате:\n"
                "<code>IP ПОРТ ПРОТОКОЛ</code>\n"
                "Например: <code>5.22.215.20 444 udp</code>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')]]))
    elif data == 'pptp_fwd_apply':
        await pptp_fwd_apply_rules(update, context)
    # --- PPTP Forward Templates ---
    elif data == 'fwd_tpl_menu':
        _clear_awaits(context)
        await pptp_fwd_tpl_menu(update, context)
    elif data == 'fwd_tpl_save_pick':
        await fwd_tpl_save_pick(update, context)
    elif data.startswith('fwd_tpl_save:'):
        await fwd_tpl_save_name(update, context, data[len('fwd_tpl_save:'):])
    elif data == 'fwd_tpl_apply_pick':
        await fwd_tpl_apply_pick(update, context)
    elif data.startswith('fwd_tpl_use:'):
        await fwd_tpl_use_pick_server(update, context, int(data[len('fwd_tpl_use:'):]))
    elif data.startswith('fwd_tpl_exec:'):
        parts = data[len('fwd_tpl_exec:'):].split(':', 1)
        await fwd_tpl_exec(update, context, int(parts[0]), parts[1])
    elif data == 'fwd_tpl_del':
        await fwd_tpl_del_menu(update, context)
    elif data.startswith('fwd_tpl_rm:'):
        await fwd_tpl_del_exec(update, context, int(data[len('fwd_tpl_rm:'):]))

    else:
        await safe_edit_text(q, context, "Неизвестная команда.")

# =====================================================================
#  SSH ROUTERS — handlers
# =====================================================================

async def ssh_deploy_mode_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show deploy target selection: one / several / all."""
    q = update.callback_query
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    kb = [
        [InlineKeyboardButton("🖥 Один роутер", callback_data='ssh_deploy_one')],
        [InlineKeyboardButton("☑️ Несколько роутеров", callback_data='ssh_deploy_multi')],
        [InlineKeyboardButton("🌐 Все роутеры", callback_data='ssh_deploy_all')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context, "📦 <b>Залить скрипт</b>\nВыберите режим:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_deploy_multi_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router list with toggle checkboxes for multi-deploy."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('ssh_deploy_selected', [])
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        status = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "☐"
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        isp_part = f" {isp_icon}" if isp_icon else ""
        kb.append([InlineKeyboardButton(f"{check} {status}{isp_part} {cn}", callback_data=f'ssh_deploy_toggle:{cn}')])
    count = len(selected)
    kb.append([InlineKeyboardButton(f"✅ Готово ({count})", callback_data='ssh_deploy_multi_done')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_select_deploy')])
    await safe_edit_text(q, context, "📦 Выберите роутеры для деплоя:\n(нажмите чтобы выбрать/убрать)",
        reply_markup=InlineKeyboardMarkup(kb))

async def _do_ssh_deploy_multi(q_or_msg, context, targets: list, front_ip: str):
    """Deploy script to multiple routers sequentially."""
    try:
        with open(DEPLOY_FRONT_IP_FILE, "w") as f:
            f.write(front_ip)
    except Exception:
        pass
    routers = load_routers()
    total = len(targets)
    if hasattr(q_or_msg, 'message'):
        msg = q_or_msg.message
        await safe_edit_text(q_or_msg, context,
            f"📦 Деплой на {total} роутеров через <code>{front_ip}</code>...\n0/{total}",
            parse_mode="HTML")
    else:
        msg = await q_or_msg.reply_text(
            f"📦 Деплой на {total} роутеров через <code>{front_ip}</code>...\n0/{total}",
            parse_mode="HTML")
    results = []
    failed = []       # deploy did not go through — candidates for retry
    flash_fail = []   # deployed but not saved to flash — lost on reboot
    done = 0
    last_edit = 0
    for cn in targets:
        r = routers.get(cn)
        if not r:
            results.append(f"❌ <b>{cn}</b> — не найден")
            done += 1
            continue
        # No ISP tag and no group: tag it by WAN gateway first (ISP mode)
        tag_note = await asyncio.to_thread(router_autotag_isp, cn)
        deploy_cmd = (
            f'wget -q -O /tmp/us.sh http://{front_ip}/router/update_script.sh && '
            f'[ "$(grep -c is_reserved_ipv4 /tmp/us.sh)" -ge 3 ] && '
            f"tail -n1 /tmp/us.sh | grep -q '^exit 0' && {{ "
            # Only now, with a verified script in hand, touch the router.
            # Clearing started_script.sh before the checks meant a failed
            # download left the router with its autostart wiped.
            f'cat /dev/null > /etc/storage/started_script.sh ; '
            f'[ -f /etc/storage/tunnel.sh ] && echo "sh /etc/storage/tunnel.sh &" >> /etc/storage/started_script.sh ; '
            # The beacon signs itself with this ID. Single deploy always wrote
            # it, mass deploy didn't — and those routers went missing from the
            # beacon, reporting as "unknown".
            f'printf "%s\\n" "{get_anon_id(cn)}" > /etc/storage/router_id ; '
            f'cp /etc/storage/update_script.sh /etc/storage/update_script.sh.bak.$(date +%H%M) 2>/dev/null ; '
            f'mv /tmp/us.sh /etc/storage/update_script.sh && chmod +x /etc/storage/update_script.sh ; '
            f'{_ip_source_shell(cn)}'
            f'wget -q -O- http://{front_ip}/router/domain_list.txt | grep -E "^[A-Za-z0-9._-]+$" > /tmp/dom.tmp ; '
            f'[ -s /tmp/dom.tmp ] && mv /tmp/dom.tmp /etc/storage/remote_domains.list ; '
            f'( crontab -l 2>/dev/null | grep -v "update_script\\.sh" ; echo "*/5 * * * * /etc/storage/update_script.sh" ) | crontab - ; '
            f'nvram set crond_enable=1 >/dev/null 2>&1 ; nvram commit >/dev/null 2>&1 ; '
            # Did the flash save work? If not, everything above lives only in
            # RAM and is gone after the next reboot — that needs to be seen.
            f'mtd_storage.sh save >/dev/null 2>&1 && echo "FLASH_OK" || echo "FLASH_FAIL" ; '
            f'echo "DEPLOY OK" ; '
            f"}} || echo 'ABORTED'"
        )
        # In a thread, so one slow router doesn't freeze the bot for everyone.
        ok, out = await asyncio.to_thread(router_ssh_exec, cn, deploy_cmd)
        tn = f" · {escape(tag_note)}" if tag_note else ""
        if ok and "DEPLOY OK" in out:
            if "FLASH_OK" in out:
                results.append(f"✅ <b>{cn}</b>{tn}")
            else:
                flash_fail.append(cn)
                results.append(f"⚠️ <b>{cn}</b> — залит, но НЕ сохранён во флеш")
        else:
            failed.append(cn)
            short = out.strip()[:150] if out else "—"
            results.append(f"❌ <b>{cn}</b>: {escape(short)}")
        done += 1
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"📦 Деплой... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    ok_names = [cn for cn in targets if cn not in failed and cn not in flash_fail
                and cn in routers]
    # Successes as one compact line, problems one per line: with 55 routers
    # a line each would not fit into a Telegram message.
    parts = [f"📦 <b>Деплой завершён</b>: ✅ {len(ok_names)}/{total}"]
    if ok_names:
        parts.append("\n✅ " + ", ".join(ok_names))
    problems = [r for r in results if not r.startswith("✅")]
    if problems:
        parts.append("\n" + "\n".join(problems))
    if flash_fail:
        parts.append("\n<i>⚠️ Не перезагружайте их, пока не перезальёте: "
                     "после перезагрузки изменения пропадут.</i>")
    text = "\n".join(parts)
    if len(text) > 4000:
        text = text[:3990] + "\n..."
    # Remember who to retry. The bot never reboots anything on its own —
    # a retry is a button the human presses.
    retry = failed + flash_fail
    kb = []
    if retry:
        context.user_data['deploy_retry'] = {"targets": retry, "front_ip": front_ip}
        kb.append([InlineKeyboardButton(f"🔁 Повторить неудачные ({len(retry)})",
                                        callback_data='ssh_deploy_retry')])
    kb.append([InlineKeyboardButton("◀️ SSH Роутеры", callback_data='ssh_routers')])
    await msg.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# Commands that can reboot the router, wipe its storage or cut the bot off
# from it. Each entry is (regex, human reason). Most of these come from our
# own history: radio5_restart reboots the box, and switching the VPN client
# off is how Ejes_20 ended up needing a site visit.
_SSH_DANGER = [
    (r"\b(reboot|poweroff|halt|shutdown)\b", "перезагрузка или выключение роутера"),
    (r"\bradio5_restart\b", "на Padavan перезагружает весь роутер"),
    (r"\bmtd_storage\.sh\s+(reset|erase|restore)\b", "сброс или замена /etc/storage"),
    (r"\b(mtd_write|flash_erase|mtd\s+(erase|write))\b", "запись или стирание флеша"),
    (r"\bdd\b[^|;&]*\bof=/dev/(mtd|mmc|sd)", "запись прямо в устройство флеша"),
    (r"\bnvram\s+(erase|clear|reset)\b", "сброс всех настроек роутера"),
    (r"\bvpnc_enable\s*=", "трогает VPN-клиент — можно потерять доступ к роутеру"),
    (r"\b(stop_vpn_client|restart_vpn_client)\b", "перезапуск VPN-клиента — туннель упадёт"),
    (r"\b(http_passwd|http_username)\b|\bpasswd\b", "смена пароля — бот перестанет заходить"),
    (r"\biptables\s+(-F|--flush|-P\s+\w+\s+DROP)", "сброс фаервола"),
    (r"\brm\s+(-\w*r\w*f|-\w*f\w*r)\b", "рекурсивное удаление"),
    (r"\brm\b[^|;&]*/etc/storage", "удаление из /etc/storage"),
    (r"(^|[^>])>\s*/etc/storage/\S+", "перезапись файла в /etc/storage"),
    (r"\bkillall\s+(dropbear|sshd|openvpn)\b", "убивает SSH или VPN — потеря доступа"),
]


def ssh_cmd_danger(cmd: str) -> str:
    """Return why the command is dangerous, or '' if it looks harmless."""
    for pattern, reason in _SSH_DANGER:
        if re.search(pattern, cmd, re.I):
            return reason
    return ""


async def _ssh_cmd_execute(message, context, targets: list, cmd: str, label: str):
    """Run a shell command on one or many routers and show the output.

    `message` is anything with reply_text (a user message or the message
    the confirmation buttons sit on)."""
    routers = load_routers()
    if len(targets) == 1:
        cn = targets[0]
        if cn not in routers:
            await message.reply_text("Роутер не найден.")
            return
        ip = get_router_ip(cn)
        if not ip and routers[cn].get("vpn_type") != "pptp":
            await message.reply_text(f"🔴 {cn} — нет IP.")
            return
        msg = await message.reply_text(f"💻 Выполняю на <b>{escape(cn)}</b>...", parse_mode="HTML")
        # In a thread: a slow router must not freeze the whole bot.
        ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)
        await msg.edit_text(
            f"💻 <b>{escape(cn)}</b> ({ip or 'PPTP'}):\n<pre>{escape(out[:3800])}</pre>",
            parse_mode="HTML")
        return
    msg = await message.reply_text(
        f"💻 Выполняю на {label}...\nЭто может занять время.", parse_mode="HTML")
    report = await ssh_exec_multi(msg, routers, targets, cmd, context)
    if len(report) > 4000:
        await msg.edit_text(report[:4000] + "\n\n<i>...обрезано</i>", parse_mode="HTML")
    else:
        await msg.edit_text(report, parse_mode="HTML")


async def ssh_cmd_mode_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show command target selection: one / several / all."""
    q = update.callback_query
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    kb = [
        [InlineKeyboardButton("🖥 Один роутер", callback_data='ssh_cmd_one')],
        [InlineKeyboardButton("☑️ Несколько роутеров", callback_data='ssh_cmd_multi')],
        [InlineKeyboardButton("🌐 Все роутеры", callback_data='ssh_cmd_all')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context, "💻 <b>Команда</b>\nВыберите режим:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_cmd_multi_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router list with toggle checkboxes for multi-select."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('ssh_cmd_selected', [])
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        status = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "☐"
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        isp_part = f" {isp_icon}" if isp_icon else ""
        kb.append([InlineKeyboardButton(f"{check} {status}{isp_part} {cn}", callback_data=f'ssh_cmd_toggle:{cn}')])
    count = len(selected)
    kb.append([InlineKeyboardButton(f"✅ Готово ({count})", callback_data='ssh_cmd_multi_done')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_select_cmd')])
    await safe_edit_text(q, context, "💻 Выберите роутеры для команды:\n(нажмите чтобы выбрать/убрать)",
        reply_markup=InlineKeyboardMarkup(kb))

async def ssh_exec_multi(msg, routers_dict, targets, cmd, context):
    """Execute SSH command on multiple routers in parallel (up to 10 at a time)."""
    PARALLEL = 10
    total = len(targets)
    done = 0
    last_edit = 0
    results_map = {}  # cn -> (ok, out)
    loop = asyncio.get_event_loop()
    online = get_online_clients()

    # Pre-filter: skip missing/offline immediately
    to_run = []
    for cn in targets:
        r = routers_dict.get(cn)
        if not r:
            results_map[cn] = (False, "не найден в routers.json")
            done += 1
        elif cn not in online:
            results_map[cn] = (False, "оффлайн")
            done += 1
        else:
            to_run.append(cn)

    # Progress updater
    async def _update_progress():
        nonlocal last_edit
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"💻 Выполняю... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass

    # Process in batches of PARALLEL
    for i in range(0, len(to_run), PARALLEL):
        batch = to_run[i:i + PARALLEL]

        async def _run_one(cn):
            return cn, await loop.run_in_executor(None, router_ssh_exec, cn, cmd)

        tasks = [_run_one(cn) for cn in batch]
        for coro in asyncio.as_completed(tasks):
            cn, (ok, out) = await coro
            results_map[cn] = (ok, out)
            done += 1
            await _update_progress()

    # Build report in original order
    success = sum(1 for ok, _ in results_map.values() if ok)
    fail = total - success
    lines = [f"💻 <b>Команда:</b> <code>{escape(cmd[:200])}</code>",
             f"✅ Успешно: {success}  ❌ Ошибки: {fail}\n"]
    for cn in targets:
        ok, out = results_map.get(cn, (False, "—"))
        icon = "✅" if ok else "❌"
        short = out.strip()[:300] if out else "—"
        lines.append(f"{icon} <b>{cn}</b>:\n<pre>{escape(short)}</pre>")
    return "\n".join(lines)

async def ssh_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    routers = load_routers()
    count = len(routers)
    await safe_edit_text(q, context,
        _ssh_menu_text(count),
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(_ssh_menu_kb(count)))

async def ssh_list_routers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список пуст. Добавьте роутеры через ➕ Добавить.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    online = get_online_clients()
    lines = []
    max_cn = max((len(cn) for cn in routers), default=0)
    for cn, info in sorted(routers.items(), key=lambda x: _natural_key(x[0])):
        ip = get_router_ip(cn)
        status = "🟢" if cn in online else "🔴"
        ip_str = (ip or "—").ljust(12)
        isp = info.get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        cn_padded = cn.ljust(max_cn)
        lines.append(f"{status} <code>{cn_padded}</code> {ip_str} {isp_icon}")
    text = "📋 <b>Роутеры:</b>\n\n" + "\n".join(lines)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ssh_isp_tag_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show routers with multi-select checkboxes for bulk ISP tagging."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    online = get_online_clients()
    selected = context.user_data.get('isp_tag_selected', [])
    # Count by current ISP
    cnt_agts = sum(1 for r in routers.values() if r.get("isp") == "agts")
    cnt_telekom = sum(1 for r in routers.values() if r.get("isp") == "telekom")
    cnt_none = sum(1 for r in routers.values() if not r.get("isp"))
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        info = routers[cn]
        isp = info.get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        isp_label = ISP_NAMES.get(isp, "—") if isp else "—"
        status = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "☐"
        parts = [check, status]
        if isp_icon:
            parts.append(isp_icon)
        parts.append(cn)
        parts.append(f"[{isp_label}]")
        kb.append([InlineKeyboardButton(" ".join(parts), callback_data=f"ssh_isp_toggle:{cn}")])
    count = len(selected)
    # Quick select buttons
    kb.append([
        InlineKeyboardButton("✅ Все", callback_data='ssh_isp_sel_all'),
        InlineKeyboardButton("☐ Сброс", callback_data='ssh_isp_sel_none'),
        InlineKeyboardButton("🔘 Без тега", callback_data='ssh_isp_sel_untagged'),
    ])
    # Apply buttons
    kb.append([
        InlineKeyboardButton(f"🏢 АГТС ({count})", callback_data='ssh_isp_bulk:agts'),
        InlineKeyboardButton(f"📡 Телеком ({count})", callback_data='ssh_isp_bulk:telekom'),
    ])
    kb.append([
        InlineKeyboardButton(f"❌ Убрать тег ({count})", callback_data='ssh_isp_bulk:none'),
    ])
    kb.append([InlineKeyboardButton("🔍 Авто ISP (по фронту)", callback_data='ssh_isp_auto')])
    kb.append([InlineKeyboardButton("🌐 Авто ISP (gateway+traceroute)", callback_data='ssh_isp_auto_gw')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')])
    await safe_edit_text(q, context,
        f"🏷 <b>ISP теги</b> — выберите роутеры галочками\n"
        f"Выбрано: <b>{count}</b> | 🏢 АГТС: {cnt_agts} | 📡 Телеком: {cnt_telekom} | Без тега: {cnt_none}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ssh_isp_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Toggle router selection for ISP tagging."""
    q = update.callback_query
    await q.answer()
    sel = context.user_data.get('isp_tag_selected', [])
    if cn in sel:
        sel.remove(cn)
    else:
        sel.append(cn)
    context.user_data['isp_tag_selected'] = sel
    await ssh_isp_tag_menu(update, context)


async def ssh_isp_sel_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Select all routers for ISP tagging."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    context.user_data['isp_tag_selected'] = list(routers.keys())
    await ssh_isp_tag_menu(update, context)


async def ssh_isp_sel_none(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Deselect all routers."""
    q = update.callback_query
    await q.answer()
    context.user_data['isp_tag_selected'] = []
    await ssh_isp_tag_menu(update, context)


async def ssh_isp_sel_untagged(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Select only routers without ISP tag."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    context.user_data['isp_tag_selected'] = [cn for cn, r in routers.items() if not r.get("isp")]
    await ssh_isp_tag_menu(update, context)


async def ssh_isp_bulk(update: Update, context: ContextTypes.DEFAULT_TYPE, isp: str):
    """Show confirmation: apply tag only or tag + deploy."""
    q = update.callback_query
    await q.answer()
    selected = context.user_data.get('isp_tag_selected', [])
    if not selected:
        await safe_edit_text(q, context, "⚠️ Ни один роутер не выбран.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    # Save pending action
    context.user_data['isp_bulk_pending'] = isp
    if isp == "none":
        isp_label = "Убрать тег"
        icon = "❌"
    else:
        isp_label = ISP_NAMES.get(isp, isp)
        icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "🏷")
    count = len(selected)
    kb = [
        [InlineKeyboardButton(f"🏷 Только тег ({count})", callback_data='ssh_isp_apply:tag')],
        [InlineKeyboardButton(f"🏷 + 📦 Тег + Деплой ({count})", callback_data='ssh_isp_apply:deploy')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_isp_tag')],
    ]
    await safe_edit_text(q, context,
        f"{icon} <b>{isp_label}</b> → <b>{count}</b> роутеров\n\n"
        f"Выберите действие:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(kb))


async def _ssh_isp_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, mode: str):
    """Apply ISP tag. mode='tag' — just save, mode='deploy' — save + deploy script."""
    q = update.callback_query
    await q.answer()
    isp = context.user_data.pop('isp_bulk_pending', None)
    selected = context.user_data.get('isp_tag_selected', [])
    if not isp or not selected:
        await safe_edit_text(q, context, "⚠️ Нет данных для применения.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    routers = load_routers()
    applied = []
    for cn in selected:
        if cn not in routers:
            continue
        if isp == "none":
            routers[cn].pop("isp", None)
        else:
            routers[cn]["isp"] = isp
        applied.append(cn)
    save_routers(routers)
    context.user_data['isp_tag_selected'] = []
    if isp == "none":
        isp_label = "убран"
        icon = "❌"
    else:
        isp_label = ISP_NAMES.get(isp, isp)
        icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "🏷")

    if mode == 'deploy' and applied:
        # Read saved front IP
        front_ip = ""
        try:
            with open(DEPLOY_FRONT_IP_FILE, "r") as f:
                front_ip = f.read().strip()
        except FileNotFoundError:
            pass
        if not front_ip:
            front_ip = rr_read_file(RR_IP_FILE, "").strip()
        if not front_ip:
            await safe_edit_text(q, context,
                f"{icon} <b>ISP тег → {isp_label}</b>\n"
                f"Тег применён к <b>{len(applied)}</b> роутерам.\n\n"
                f"⚠️ Не удалось определить фронт IP для деплоя.\n"
                f"Запустите деплой вручную.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag'),
                      InlineKeyboardButton("🏠 Меню", callback_data='ssh_routers')]]))
            return
        await safe_edit_text(q, context,
            f"{icon} <b>ISP тег → {isp_label}</b>\n"
            f"Тег применён к <b>{len(applied)}</b> роутерам.\n\n"
            f"📦 Начинаю деплой через <code>{front_ip}</code>...",
            parse_mode="HTML")
        await _do_ssh_deploy_multi(q, context, applied, front_ip)
        return

    await safe_edit_text(q, context,
        f"{icon} <b>ISP тег → {isp_label}</b>\n"
        f"Применено к <b>{len(applied)}</b> роутерам:\n"
        f"<code>{', '.join(applied)}</code>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag'),
              InlineKeyboardButton("🏠 Меню", callback_data='ssh_routers')]]))


async def ssh_isp_auto_detect(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Auto-detect ISP tags based on which front server each client connects through."""
    q = update.callback_query
    await q.answer()
    # 1. Get CN → front IP from status.log
    client_fronts = get_client_front_ips()
    if not client_fronts:
        await safe_edit_text(q, context,
            "⚠️ Нет данных о подключениях в status.log.\n"
            "Авто-определение работает только для онлайн клиентов.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    # 2. Build front IP → ISP map from pool
    pool = load_ip_pool()
    front_isp_map = {e["ip"]: e.get("isp", "all") for e in pool}
    # 3. Match clients
    routers = load_routers()
    changes = []  # (cn, old_isp, new_isp)
    unchanged = []
    unknown_front = []
    ipg = load_ip_groups()
    for cn, front_ip in client_fronts.items():
        if cn not in routers:
            continue
        # A router in an IP group sits on the group's front, whose tag says
        # nothing about the router's provider ("Для групп", shared...).
        # Guessing from it would overwrite АГТС/Телеком with a pool tag.
        if ip_group_of(cn, ipg):
            unchanged.append(cn)
            continue
        isp = front_isp_map.get(front_ip)
        if isp not in ISP_LIST:
            unknown_front.append((cn, front_ip))
            continue
        old_isp = routers[cn].get("isp", "")
        if old_isp == isp:
            unchanged.append(cn)
        else:
            changes.append((cn, old_isp, isp))
    if not changes:
        parts = [f"🔍 <b>Авто ISP</b>\n\nВсе онлайн роутеры уже имеют правильные теги."]
        if unchanged:
            parts.append(f"✅ Совпадают: {len(unchanged)}")
        if unknown_front:
            parts.append(f"❓ Фронт без ISP тега: {len(unknown_front)}")
            for cn, fip in unknown_front[:5]:
                parts.append(f"  • {cn} → {fip}")
        await safe_edit_text(q, context, "\n".join(parts),
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    # 4. Show proposed changes and ask for confirmation
    context.user_data['isp_auto_changes'] = changes
    lines = [f"🔍 <b>Авто ISP</b> — найдено <b>{len(changes)}</b> изменений:\n"]
    for cn, old_isp, new_isp in changes:
        old_label = ISP_NAMES.get(old_isp, "—") if old_isp else "—"
        new_icon = {"agts": "🏢", "telekom": "📡"}.get(new_isp, "")
        new_label = ISP_NAMES.get(new_isp, new_isp)
        lines.append(f"• <b>{cn}</b>: {old_label} → {new_icon} {new_label}")
    if unchanged:
        lines.append(f"\n✅ Без изменений: {len(unchanged)}")
    if unknown_front:
        lines.append(f"❓ Фронт без тега: {len(unknown_front)}")
    kb = [
        [InlineKeyboardButton(f"🏷 Только тег ({len(changes)})", callback_data='ssh_isp_auto_apply:tag')],
        [InlineKeyboardButton(f"🏷 + 📦 Тег + Деплой ({len(changes)})", callback_data='ssh_isp_auto_apply:deploy')],
        [InlineKeyboardButton("◀️ Отмена", callback_data='ssh_isp_tag')],
    ]
    await safe_edit_text(q, context, "\n".join(lines),
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def _ssh_isp_auto_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, mode: str):
    """Apply auto-detected ISP tags. mode='tag' or 'deploy'."""
    q = update.callback_query
    await q.answer()
    changes = context.user_data.pop('isp_auto_changes', [])
    if not changes:
        await safe_edit_text(q, context, "⚠️ Нет данных для применения.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    routers = load_routers()
    applied = []
    for cn, old_isp, new_isp in changes:
        if cn in routers:
            routers[cn]["isp"] = new_isp
            applied.append(cn)
    save_routers(routers)

    summary = []
    for cn, old_isp, new_isp in changes:
        new_icon = {"agts": "🏢", "telekom": "📡"}.get(new_isp, "")
        summary.append(f"• {cn} → {new_icon} {ISP_NAMES.get(new_isp, new_isp)}")

    if mode == 'deploy' and applied:
        front_ip = ""
        try:
            with open(DEPLOY_FRONT_IP_FILE, "r") as f:
                front_ip = f.read().strip()
        except FileNotFoundError:
            pass
        if not front_ip:
            front_ip = rr_read_file(RR_IP_FILE, "").strip()
        if not front_ip:
            await safe_edit_text(q, context,
                f"🔍 <b>Авто ISP</b>\n"
                f"Теги обновлены: <b>{len(applied)}</b>\n\n" +
                "\n".join(summary) +
                "\n\n⚠️ Не удалось определить фронт IP для деплоя.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
            return
        await safe_edit_text(q, context,
            f"🔍 <b>Авто ISP</b>\n"
            f"Теги обновлены: <b>{len(applied)}</b>\n\n"
            f"📦 Деплой через <code>{front_ip}</code>...",
            parse_mode="HTML")
        await _do_ssh_deploy_multi(q, context, applied, front_ip)
        return

    await safe_edit_text(q, context,
        f"🔍 <b>Авто ISP</b>\n"
        f"Теги обновлены: <b>{len(applied)}</b>\n\n" +
        "\n".join(summary),
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag'),
              InlineKeyboardButton("🏠 Меню", callback_data='ssh_routers')]]))


# =====================================================================
#  AUTO ISP BY GATEWAY — detect ISP from router's WAN gateway via SSH
# =====================================================================

def _detect_isp_by_gateway(gw: str) -> str:
    """Determine ISP from gateway IP.
    Private gateway (10.x, 192.168.x, 172.16-31.x) → АГТС (double NAT).
    Public gateway (217.174.x, 119.235.x, etc.)   → Телеком.
    Returns 'agts', 'telekom', or '' if unknown.
    """
    if not gw or gw == '0.0.0.0':
        return ''
    parts = gw.split('.')
    if len(parts) != 4:
        return ''
    try:
        a, b = int(parts[0]), int(parts[1])
    except ValueError:
        return ''
    # АГТС uses 10.x.x.x private gateways (PPPoE double NAT)
    if a == 10:
        return 'agts'
    # 192.168.x.x and 172.16-31.x.x = behind bridge/NAT, could be any ISP
    if a == 192 and b == 168:
        return ''
    if a == 172 and 16 <= b <= 31:
        return ''
    # Known Телеком public subnets
    if a == 217 and b == 174:
        return 'telekom'
    if a == 119 and b == 235:
        return 'telekom'
    # Other public IP — likely Телеком (they assign public gateways)
    # but return empty to avoid false positives
    return ''


ROUTER_ISP_GW_CMD = (
    # Get default gateway and device from ip route
    'gw=$(ip route 2>/dev/null | grep "^default" | head -1 | awk \'{print $3}\'); '
    'dev=$(ip route 2>/dev/null | grep "^default" | head -1 | awk \'{print $5}\'); '
    # Fallback to nvram if empty
    '[ -z "$gw" -o "$gw" = "0.0.0.0" ] && gw=$(nvram get wan0_gateway 2>/dev/null); '
    '[ -z "$dev" ] && dev=$(nvram get wan0_ifname_t 2>/dev/null); '
    # Parse first two octets
    'a=$(echo $gw | cut -d. -f1); '
    'b=$(echo $gw | cut -d. -f2); '
    # Direct detection by gateway
    'if [ "$a" = "10" ]; then echo "ISP:agts"; '
    'elif [ "$a" = "217" -a "$b" = "174" ]; then echo "ISP:telekom"; '
    'elif [ "$a" = "119" -a "$b" = "235" ]; then echo "ISP:telekom"; '
    # Bridged router (192.168.x.x) — use traceroute to detect ISP
    'elif [ "$a" = "192" -a "$b" = "168" ]; then '
    '  ip route add 8.8.8.8/32 via $gw dev $dev 2>/dev/null; '
    '  tr=$(traceroute -n -m 5 -q 1 -w 2 8.8.8.8 2>/dev/null); '
    '  ip route del 8.8.8.8/32 via $gw dev $dev 2>/dev/null; '
    # Look at hops 2..5 (hop 1 is the bridge itself). A Телеком network
    # anywhere on the way wins; 10.x without Телеком means АГТС. Hops
    # that stay silent prove nothing — many modems and ISP networks
    # drop traceroute — so silence is "unknown", never "АГТС" (that
    # rule mislabelled chaka-dom right after it moved to Телеком).
    '  hops=$(echo "$tr" | tail -n +2 | sed -n "2,5p" | awk \'{print $2}\' | grep -v "^\\*$"); '
    # 10.x behind a bridge is NOT АГТС-only: Телеком's new connections
    # sit in 10.x too (chaka-dom: 192.168.31.1 -> 10.10.1.46). Only a
    # 10.x gateway on the router itself (its own PPPoE) means АГТС.
    '  if echo "$hops" | grep -qE "^(217\\.174|119\\.235)\\."; then echo "ISP:telekom"; '
    '  elif echo "$hops" | grep -qE "^10\\."; then '
    '    echo "ISP:unknown:$(echo "$hops" | grep -E "^10\\." | head -1) (10.x — АГТС или Телеком)"; '
    '  elif [ -z "$hops" ]; then echo "ISP:unknown:traceroute_silent"; '
    '  else echo "ISP:unknown:$(echo $hops | cut -d" " -f1)"; fi; '
    'elif [ "$a" = "172" ] && [ "$b" -ge 16 ] && [ "$b" -le 31 ] 2>/dev/null; then '
    '  echo "ISP:unknown:$gw"; '
    'elif [ -n "$gw" ]; then echo "ISP:unknown:$gw"; '
    'else echo "ISP:unknown:no_gw"; fi'
)


def router_autotag_isp(cn: str) -> str:
    """Blocking. ISP mode, router with no ISP tag and no group: read its WAN
    gateway over SSH and set the tag, so deploy points it at its own ISP file
    instead of the general one. Returns a one-line note for the report ('' if
    nothing to do)."""
    if not auto_ip_state.get("isp_mode"):
        return ""
    routers = load_routers()
    r = routers.get(cn)
    if r is None or r.get("isp") in ISP_LIST or ip_group_of(cn):
        return ""
    ok, out = router_ssh_exec(cn, ROUTER_ISP_GW_CMD)
    m = re.search(r"ISP:(agts|telekom)\b", out or "")
    if ok and m:
        routers = load_routers()
        if cn in routers:
            routers[cn]["isp"] = m.group(1)
            save_routers(routers)
        return f"🏷 провайдер по шлюзу: {ISP_NAMES.get(m.group(1), m.group(1))} — тег поставлен"
    info = ""
    mu = re.search(r"ISP:unknown:?(.*)", out or "")
    if mu and mu.group(1).strip():
        info = f" ({mu.group(1).strip()[:60]})"
    gen = ISP_NAMES.get(GENERAL_FOLLOWS_ISP, GENERAL_FOLLOWS_ISP)
    return f"⚠️ провайдер не определён{info} — получит общий IP (= {gen}), поставьте тег или группу"


async def ssh_isp_auto_gateway(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Auto-detect ISP by SSHing into routers and reading their WAN gateway."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    online_routers = [cn for cn in routers if cn in online]
    # Include previously pending routers (offline/failed) that are now online
    pending = context.user_data.get('isp_gw_pending', [])
    rechecked = []
    if pending:
        for cn in pending:
            if cn in online and cn in routers and cn not in online_routers:
                online_routers.append(cn)
                rechecked.append(cn)
    # Track offline routers for next run
    offline_routers = [cn for cn in routers if cn not in online]
    if not online_routers:
        context.user_data['isp_gw_pending'] = offline_routers
        await safe_edit_text(q, context,
            f"⚠️ Нет онлайн роутеров для проверки.\n"
            f"📋 {len(offline_routers)} офлайн — будут проверены в следующий раз.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return
    total = len(online_routers)
    # Show progress
    msg = q.message
    await safe_edit_text(q, context,
        f"🌐 <b>Авто ISP (gateway+traceroute)</b>\n\n"
        f"Проверяю {total} онлайн роутеров...\n"
        f"(мосты определяются через traceroute ~10сек)\n"
        f"░░░░░░░░░░ 0/{total}  0%",
        parse_mode="HTML")
    loop = asyncio.get_event_loop()
    # SSH into each router and detect ISP via gateway + traceroute for bridged
    # Output format: ISP:agts / ISP:telekom / ISP:unknown[:info]
    gw_cmd = ROUTER_ISP_GW_CMD
    results = {}  # cn -> (ok, gateway_output)
    done = 0
    last_edit = 0
    PARALLEL = 10
    to_run = list(online_routers)

    async def _update_gw_progress():
        nonlocal last_edit
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"🌐 <b>Авто ISP (gateway+traceroute)</b>\n\n"
                    f"Проверяю {total} онлайн роутеров...\n"
                    f"(мосты определяются через traceroute ~10сек)\n"
                    f"{bar} {done}/{total}  {pct}%",
                    parse_mode="HTML")
                last_edit = now_t
            except Exception:
                pass

    for i in range(0, len(to_run), PARALLEL):
        batch = to_run[i:i + PARALLEL]

        async def _run_one(cn):
            return cn, await loop.run_in_executor(None, router_ssh_exec, cn, gw_cmd)

        tasks = [_run_one(cn) for cn in batch]
        for coro in asyncio.as_completed(tasks):
            cn, result = await coro
            results[cn] = result
            done += 1
            await _update_gw_progress()

    # Analyze results — parse ISP:xxx output from enhanced command
    changes = []  # (cn, old_isp, new_isp, info)
    unchanged = []
    failed = []
    unknown = []
    for cn in online_routers:
        ok, output = results.get(cn, (False, ""))
        if not ok:
            failed.append((cn, output))
            continue
        last_line = output.strip().split('\n')[-1].strip()
        if last_line.startswith("ISP:"):
            parts_isp = last_line.split(":", 2)
            isp = parts_isp[1] if len(parts_isp) >= 2 else ""
            info = parts_isp[2] if len(parts_isp) >= 3 else ""
        else:
            # Fallback: old format (just gateway IP)
            isp = _detect_isp_by_gateway(last_line)
            info = last_line
        if not isp or isp == "unknown":
            unknown.append((cn, info or last_line))
            continue
        old_isp = routers[cn].get("isp", "")
        if old_isp == isp:
            unchanged.append(cn)
        else:
            changes.append((cn, old_isp, isp, info or isp))

    if not changes:
        parts = [f"🌐 <b>Авто ISP (gateway+traceroute)</b>\n\nВсе проверенные роутеры уже имеют правильные теги."]
        if unchanged:
            parts.append(f"✅ Совпадают: {len(unchanged)}")
        if unknown:
            parts.append(f"❓ Неизвестный gateway: {len(unknown)}")
            for cn, gw in unknown[:5]:
                parts.append(f"  • {cn} → {gw}")
        if failed:
            parts.append(f"❌ SSH ошибки: {len(failed)}")
            for cn, err in failed[:5]:
                parts.append(f"  • {cn}: {err[:60]}")
        if rechecked:
            parts.append(f"\n🔄 Повторно проверено (были офлайн): {len(rechecked)}")
        # Save pending for next run (offline + failed)
        new_pending = offline_routers + [cn for cn, _ in failed]
        context.user_data['isp_gw_pending'] = new_pending
        if offline_routers:
            parts.append(f"📋 Офлайн: {len(offline_routers)} — проверятся в следующий раз")
        await safe_edit_text(q, context, "\n".join(parts),
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ ISP теги", callback_data='ssh_isp_tag')]]))
        return

    # Store changes (reuse same apply mechanism)
    context.user_data['isp_auto_changes'] = [(cn, old, new) for cn, old, new, gw in changes]
    lines = [f"🌐 <b>Авто ISP (gateway+traceroute)</b> — найдено <b>{len(changes)}</b> изменений:\n"]
    for cn, old_isp, new_isp, info in changes:
        old_label = ISP_NAMES.get(old_isp, "—") if old_isp else "—"
        new_icon = {"agts": "🏢", "telekom": "📡"}.get(new_isp, "")
        new_label = ISP_NAMES.get(new_isp, new_isp)
        lines.append(f"• <b>{cn}</b>: {old_label} → {new_icon} {new_label}")
    if unchanged:
        lines.append(f"\n✅ Без изменений: {len(unchanged)}")
    if unknown:
        lines.append(f"❓ Неизвестный gateway: {len(unknown)}")
        for cn, gw in unknown[:5]:
            lines.append(f"  • {cn} → {gw}")
    if failed:
        lines.append(f"❌ SSH ошибки: {len(failed)}")
        for cn, err in failed[:5]:
            lines.append(f"  • {cn}: {err[:60]}")
    if rechecked:
        lines.append(f"\n🔄 Повторно проверено (были офлайн): {len(rechecked)}")
    # Save pending for next run (offline + failed)
    new_pending = offline_routers + [cn for cn, _ in failed]
    context.user_data['isp_gw_pending'] = new_pending
    if offline_routers:
        lines.append(f"📋 Офлайн: {len(offline_routers)} — проверятся в следующий раз")
    kb = [
        [InlineKeyboardButton(f"🏷 Только тег ({len(changes)})", callback_data='ssh_isp_auto_apply:tag')],
        [InlineKeyboardButton(f"🏷 + 📦 Тег + Деплой ({len(changes)})", callback_data='ssh_isp_auto_apply:deploy')],
        [InlineKeyboardButton("◀️ Отмена", callback_data='ssh_isp_tag')],
    ]
    await safe_edit_text(q, context, "\n".join(lines),
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  SPEEDTEST — VPN tunnel speed test
# =====================================================================



def _ensure_speedtest_file(size_mb: int = 5):
    """Create speedtest file on backend if missing."""
    if size_mb == 1:
        path = SPEEDTEST_FILE_1MB
    else:
        path = SPEEDTEST_FILE
    if not os.path.exists(path):
        os.system(f"dd if=/dev/urandom of={path} bs=1M count={size_mb} 2>/dev/null")
    return os.path.exists(path)


# ---------------------------------------------------------------------
#  Timed HTTP speed test
# ---------------------------------------------------------------------
# A fixed-size file is wrong at both ends of the range: on a fast link it
# is over before TCP has ramped up, on a weak one it never finishes inside
# the timeout. So we download for a fixed TIME instead and see how much
# arrived — the router does the pulling and reports one number, which
# keeps Python out of the data path entirely. That matters: pushing bytes
# through paramiko from inside the bot's event loop fights the GIL and
# reads several times too low.
SPEED_SECONDS = 8          # measured window on the router
SPEED_BIG_FILE = "/var/www/html/speedtest_big.bin"
SPEED_BIG_MB = 24          # 10 Мбит × 8 с ≈ 10 МБ, so this never runs out
SPEED_STREAMS = 6          # parallel connections; one alone reads far too low
SPEED_WARMUP = 3           # seconds of ramp-up thrown away before measuring
# UDP push (iperf-style): the backend sends a paced UDP stream to the router
# over the tunnel and the router just counts what arrived on tun0. The
# router's own TCP flows can't fill a ~400 ms path (old kernel, cubic): with
# a phone downloading, the tunnel did 5.4 Мбит/с, alone the router pulled
# 1.1. UDP has no ramp-up and no back-off, so "arrived" = what the line
# carries towards the customer. Rate is set a bit above the top tariff.
SPEED_UDP_MBPS = 14
SPEED_UDP_PORT = 9         # discard; the router drops it, tun0 still counts it
SPEED_UDP_PAYLOAD = 1200   # stays under the tunnel MTU, no fragmentation


SPEED_UDP_DELAY = 2.5      # start the stream after the router's CPU sample


def _udp_blast(ip: str, mbps: float, stop: "threading.Event", max_s: float = 25,
               delay: float = SPEED_UDP_DELAY):
    """Send a paced UDP stream to `ip` until `stop` is set (or max_s).

    Starts after `delay` seconds: the router samples its CPU in the first
    second of the command, and if our stream is already flowing it measures
    the cost of decrypting our own test (anna-ofis read 84%)."""
    if stop.wait(delay):
        return
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    payload = os.urandom(SPEED_UDP_PAYLOAD)
    pps = mbps * 1_000_000 / 8 / SPEED_UDP_PAYLOAD
    batch = 10
    interval = batch / pps
    t_end = time.monotonic() + max_s
    nxt = time.monotonic()
    try:
        while not stop.is_set() and time.monotonic() < t_end:
            for _ in range(batch):
                try:
                    sock.sendto(payload, (ip, SPEED_UDP_PORT))
                except OSError:
                    pass
            nxt += interval
            delay = nxt - time.monotonic()
            if delay > 0:
                time.sleep(delay)
    finally:
        sock.close()


def _speed_udp_cmd(seconds: int, warmup: int = None) -> str:
    """Router side of the UDP test: CPU sample, wait for the stream to
    settle, then read the tunnel RX counter over `seconds`."""
    cpu = ("A=$(awk '/^cpu /{print $2+$3+$4+$5+$6+$7+$8\",\"$5+$6}' /proc/stat); "
           "sleep 1; "
           "B=$(awk '/^cpu /{print $2+$3+$4+$5+$6+$7+$8\",\"$5+$6}' /proc/stat); "
           "echo \"CPU:$A,$B\"; ")
    return (cpu +
            'IF=tun0; grep -q "^ *tun0:" /proc/net/dev || IF=ppp0; '
            'rx() { sed -n "s/^ *$IF: *//p" /proc/net/dev | awk \'{print $1}\'; }; '
            f'sleep {SPEED_WARMUP if warmup is None else warmup}; R1=$(rx); sleep {seconds}; R2=$(rx); '
            f'echo "rx:{seconds}:${{R1:-x}}:${{R2:-x}}"')


def _ensure_speedtest_big():
    """Create the file used by the timed test. It only has to be bigger
    than the fastest link can pull in SPEED_SECONDS, so it never completes
    early and every measurement covers the full window."""
    if not os.path.exists(SPEED_BIG_FILE):
        os.system(f"dd if=/dev/urandom of={SPEED_BIG_FILE} bs=1M "
                  f"count={SPEED_BIG_MB} 2>/dev/null")
    return os.path.exists(SPEED_BIG_FILE)


def _speed_timed_cmd(url: str, seconds: int) -> str:
    """Shell for the router: load the tunnel, then read how fast it moves.

    Measured the way browser speed tests do it:
      * several connections at once (one TCP flow never fills this path);
      * the first SPEED_WARMUP seconds are thrown away — on a far front
        (Virginia, ~400 ms ping) each flow ramps up once per round trip, and
        averaging the ramp-up read 0.6 Мбит/с where Ookla showed 5.6;
      * the result comes from the tunnel interface's RX counter, not from
        what our downloads received. That counts ALL traffic in the tunnel,
        the customers' included, so on a busy router it shows the tunnel's
        real throughput instead of the "leftovers" our own pull got.
    Raw counters are printed and the maths is done in Python: BusyBox
    arithmetic can be 32-bit and the counters wrap at 4 GB on these kernels.
    No `timeout`, no `seq`: BusyBox on Padavan lacks one or the other.
    """
    ids = " ".join(str(i) for i in range(1, SPEED_STREAMS + 1))
    # CPU load in the second BEFORE we start pulling — the customers' load.
    cpu = ("A=$(awk '/^cpu /{print $2+$3+$4+$5+$6+$7+$8\",\"$5+$6}' /proc/stat); "
           "sleep 1; "
           "B=$(awk '/^cpu /{print $2+$3+$4+$5+$6+$7+$8\",\"$5+$6}' /proc/stat); "
           "echo \"CPU:$A,$B\"; ")
    return (
        cpu +
        'IF=tun0; grep -q "^ *tun0:" /proc/net/dev || IF=ppp0; '
        'rx() { sed -n "s/^ *$IF: *//p" /proc/net/dev | awk \'{print $1}\'; }; '
        f'if command -v curl >/dev/null 2>&1; then G="curl -s"; else G="wget -q -O -"; fi; '
        f'P=""; for i in {ids}; do $G "{url}" >/dev/null 2>&1 & P="$P $!"; done; '
        f'sleep {SPEED_WARMUP}; R1=$(rx); sleep {seconds}; R2=$(rx); '
        f'kill $P 2>/dev/null; '
        f'echo "rx:{seconds}:${{R1:-x}}:${{R2:-x}}"'
    )



def _parse_speed(output: str) -> Tuple[float, str]:
    """Parse curl or wget speed output → (mbps_float, human-readable string).
    Returns (0.0, raw_text) on parse failure."""
    try:
        lines = output.strip().split("\n")
        for line in reversed(lines):
            line = line.strip()
            # tunnel counter: "rx:SECONDS:RX_BEFORE:RX_AFTER"
            if line.startswith("rx:"):
                parts = line.split(":")
                secs = float(parts[1])
                if len(parts) < 4 or not parts[2].isdigit() or not parts[3].isdigit():
                    return 0.0, "нет туннеля"
                delta = int(parts[3]) - int(parts[2])
                if delta < 0:              # 32-bit counter wrapped
                    delta += 1 << 32
                mbps = delta * 8 / secs / 1_000_000
                return mbps, (f"{mbps:.0f} Мбит/с" if mbps >= 10 else f"{mbps:.1f} Мбит/с")
            # timed curl: "curl:BYTES_PER_SEC:SECONDS"
            if line.startswith("curl:"):
                parts = line.split(":")
                bps = float(parts[1].replace(",", "."))
                mbps = bps * 8 / 1_000_000
                txt = f"{mbps:.0f} Мбит/с" if mbps >= 10 else f"{mbps:.1f} Мбит/с"
                return mbps, txt
            # wget fallback: "wget_time:SECONDS:BYTES" or legacy "wget_time:SECONDS"
            if line.startswith("wget_time:"):
                parts = line.split(":")
                secs = int(parts[1])
                if len(parts) >= 3 and parts[2].strip().isdigit():
                    file_bytes = int(parts[2].strip())
                else:
                    file_bytes = SPEEDTEST_SIZE_MB * 1048576
                if secs <= 0:
                    secs = 1
                if file_bytes <= 0:
                    return 0.0, "ошибка загрузки"
                bps = file_bytes / secs
                mbps = bps * 8 / 1_000_000
                txt = f"~{mbps:.0f} Mbps" if mbps >= 10 else f"~{mbps:.1f} Mbps"
                return mbps, txt
            # curl: bytes/sec as float
            if line.replace(".", "").replace(",", "").isdigit():
                bps = float(line.replace(",", "."))
                mbps = bps * 8 / 1_000_000
                txt = f"{mbps:.0f} Mbps" if mbps >= 10 else f"{mbps:.1f} Mbps"
                return mbps, txt
    except Exception:
        pass
    raw = output.strip()[-60:] if output else "—"
    return 0.0, raw


def _speed_emoji(mbps: float) -> str:
    """Rate speed: ✅ good (>3), ⚠️ medium (1-3), 🐌 bad (<1)."""
    if mbps >= 3:
        return "✅"
    elif mbps >= 1:
        return "⚠️"
    else:
        return "🐌"



async def ssh_speed_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Speed test — choose one / several / all routers."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    online = get_online_clients()
    online_count = sum(1 for cn in routers if cn in online)
    size_mb = context.user_data.get('speed_size_mb', 5)
    method = context.user_data.get('speed_method', 'timed')
    size_mark = lambda s: " ✓" if s == size_mb else ""
    kb = [
        [InlineKeyboardButton(f"{'🔵' if method == 'timed' else '⚪'} По времени",
                              callback_data='ssh_speed_method:timed'),
         InlineKeyboardButton(f"{'🔵' if method == 'http' else '⚪'} По файлу",
                              callback_data='ssh_speed_method:http')],
    ]
    if method == 'http':
        kb.append(
            [InlineKeyboardButton(f"📦 1 MB (быстро){size_mark(1)}", callback_data='ssh_speed_size:1'),
             InlineKeyboardButton(f"📦 5 MB (точно){size_mark(5)}", callback_data='ssh_speed_size:5')])
    ipg = load_ip_groups()
    # ISP buttons = routers that actually pull the ISP's IP (not in a group)
    isp_cnt = {isp: sum(1 for cn, r in routers.items()
                        if cn in online and r.get("isp") == isp and not ip_group_of(cn, ipg))
               for isp in ISP_LIST}
    grp_btns = []
    for gid, g in sorted(ipg.items()):
        n = sum(1 for cn in g.get("routers", []) if cn in online)
        if g.get("routers"):
            grp_btns.append(InlineKeyboardButton(f"👥 {g.get('name', gid)} ({n})",
                                                 callback_data=f'ssh_speed_grp:{gid}'))
    kb += [
        [InlineKeyboardButton("🖥 Один роутер", callback_data='ssh_speed_one')],
        [InlineKeyboardButton("☑️ Несколько роутеров", callback_data='ssh_speed_multi')],
        [InlineKeyboardButton(f"🏢 АГТС ({isp_cnt['agts']})", callback_data='ssh_speed_isp:agts'),
         InlineKeyboardButton(f"📡 Телеком ({isp_cnt['telekom']})", callback_data='ssh_speed_isp:telekom')],
    ]
    kb += [grp_btns[i:i + 3] for i in range(0, len(grp_btns), 3)]
    kb += [
        [InlineKeyboardButton(f"🌐 Все онлайн ({online_count})", callback_data='ssh_speed_all')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    if method == 'timed':
        descr = (f"Метод: <b>по времени</b> — сервер льёт UDP-поток {SPEED_UDP_MBPS} Мбит/с, "
                 f"роутер считает дошедшее за {SPEED_SECONDS}с (как iperf)\n"
                 f"🎯 Одинаково честно на слабом и быстром канале")
    else:
        descr = (f"Метод: <b>по файлу</b> {size_mb} MB через тоннель\n"
                 f"{'⚡ Быстро, точность ±30%' if size_mb == 1 else '🎯 Точно, но дольше'}")
    await safe_edit_text(q, context,
        f"📶 <b>Спидтест</b>\n\n"
        f"{descr}\n\n"
        f"Онлайн: <b>{online_count}</b> / {len(routers)}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))



async def ssh_speed_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router picker for speed test (one router)."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        if cn not in online:
            continue
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": " 🏢", "telekom": " 📡"}.get(isp, "")
        kb.append([InlineKeyboardButton(f"🟢{isp_icon} {cn}", callback_data=f'ssh_speed_run:{cn}')])
    if not kb:
        await safe_edit_text(q, context, "Нет онлайн роутеров.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))
        return
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')])
    await safe_edit_text(q, context, "📶 Выберите роутер для спидтеста:",
        reply_markup=InlineKeyboardMarkup(kb))


async def ssh_speed_multi_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Multi-select routers for speed test."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    selected = context.user_data.get('speed_selected', [])
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        if cn not in online:
            continue
        check = "☑️" if cn in selected else "☐"
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": " 🏢", "telekom": " 📡"}.get(isp, "")
        kb.append([InlineKeyboardButton(f"{check} 🟢{isp_icon} {cn}", callback_data=f'ssh_speed_toggle:{cn}')])
    if not kb:
        await safe_edit_text(q, context, "Нет онлайн роутеров.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')]]))
        return
    count = len(selected)
    kb.append([InlineKeyboardButton(f"▶️ Старт ({count})", callback_data='ssh_speed_multi_go')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_speed_menu')])
    await safe_edit_text(q, context,
        f"📶 Выберите роутеры для спидтеста:\nВыбрано: <b>{count}</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def _do_speedtest_timed(q_or_msg, context, targets: list):
    """Timed speed test: the router pulls for a fixed number of seconds.

    The router does the downloading and reports one number, so nothing
    heavy passes through Python — which is why this reads correctly while
    pushing bytes from the bot through paramiko does not.
    """
    if not _ensure_speedtest_big():
        text = "❌ Не удалось создать тестовый файл на бэкенде."
        if hasattr(q_or_msg, 'message'):
            await safe_edit_text(q_or_msg, context, text)
        else:
            await q_or_msg.reply_text(text)
        return
    backend_vpn_ip = _backend_vpn_ip()
    url = f"http://{backend_vpn_ip}/speedtest_big.bin"
    cmd = _speed_timed_cmd(url, SPEED_SECONDS)
    total = len(targets)
    if hasattr(q_or_msg, 'message'):
        msg = q_or_msg.message
        await safe_edit_text(q_or_msg, context, f"📶 Спидтест... 0/{total}", parse_mode="HTML")
    else:
        msg = await q_or_msg.reply_text(f"📶 Спидтест... 0/{total}")
    cancel_key = f"speed_cancel_{id(msg)}"
    context.user_data[cancel_key] = False
    cancel_kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⏹ Отмена", callback_data=f"ssh_speed_cancel:{cancel_key}")]
    ])
    rows = []   # (cn, mbps or None, short status for failures, cpu busy % or None)
    routers_now = load_routers()
    isp_of = {cn: r.get("isp", "") for cn, r in routers_now.items()}
    udp_cmd = _speed_udp_cmd(SPEED_SECONDS)
    used_udp = set()
    done = 0
    for cn in targets:
        if context.user_data.get(cancel_key):
            rows.append((cn, None, "отменено", None))
            done += 1
            continue
        try:
            await msg.edit_text(
                f"📶 <b>{cn}</b> — замер ~{SPEED_WARMUP + SPEED_SECONDS + 1}с...\n({done}/{total} готово)",
                parse_mode="HTML", reply_markup=cancel_kb)
        except Exception:
            pass
        # OpenVPN routers: UDP push from the backend (accurate). PPTP or no
        # tunnel IP: fall back to the router pulling over TCP.
        r_ = routers_now.get(cn, {})
        vpn_ip = get_router_ip(cn) if r_.get("vpn_type") != "pptp" else ""
        stop = threading.Event()
        blaster = None
        if vpn_ip:
            blaster = asyncio.create_task(asyncio.to_thread(_udp_blast, vpn_ip, SPEED_UDP_MBPS, stop))
            used_udp.add(cn)
        try:
            ok, out = await asyncio.wait_for(
                asyncio.to_thread(router_ssh_exec, cn, udp_cmd if vpn_ip else cmd,
                                  SPEED_SECONDS + SPEED_WARMUP + 20),
                timeout=SPEED_SECONDS + SPEED_WARMUP + 30)
        except asyncio.TimeoutError:
            ok, out = False, "таймаут"
        except Exception as e:
            ok, out = False, str(e)[:80]
        finally:
            stop.set()
            if blaster:
                try:
                    await blaster
                except Exception:
                    pass
        if ok:
            mbps, _txt = _parse_speed(out)
            rows.append((cn, mbps, "", _parse_cpu_busy(out)))
        else:
            low = (out or "").lower()
            reason = ("таймаут" if "таймаут" in low or "timeout" in low
                      else "авторизация" if "авториз" in low
                      else "не отвечает")
            rows.append((cn, None, reason, None))
        done += 1
        if context.user_data.get(cancel_key):
            for rest in targets[targets.index(cn) + 1:]:
                rows.append((rest, None, "отменено", None))
                done += 1
            break
    context.user_data.pop(cancel_key, None)
    text = (f"📶 <b>Спидтест завершён</b>: {done}/{total}\n"
            + (f"UDP-поток {SPEED_UDP_MBPS} Мбит/с с сервера, замер {SPEED_SECONDS}с — "
               f"сколько дошло до роутера\n" if used_udp else "")
            + (f"PPTP / без туннеля: роутер качает сам, {SPEED_STREAMS} потоков\n"
               if len(used_udp) < len(rows) - sum(1 for r in rows if r[1] is None) else "")
            + _speed_tables(rows, isp_of))
    if len(text) > 4000:
        text = text[:3990] + "\n..."
    await msg.edit_text(text, parse_mode="HTML")


SPEED_BUSY_CPU = 70   # % — above this the result is "leftovers", not the line


def _parse_cpu_busy(out: str):
    """Busy % from the 'CPU:total1,idle1,total2,idle2' line, or None."""
    m = re.search(r"CPU:(\d+),(\d+),(\d+),(\d+)", out or "")
    if not m:
        return None
    t1, i1, t2, i2 = map(int, m.groups())
    dt, di = t2 - t1, i2 - i1
    if dt <= 0:
        return None
    return max(0, min(100, round(100 * (dt - di) / dt)))


def _speed_median(vals):
    vals = sorted(vals)
    n = len(vals)
    return vals[n // 2] if n % 2 else (vals[n // 2 - 1] + vals[n // 2]) / 2


def _speed_tables(rows: list, isp_of: dict) -> str:
    """Speed results as monospace tables, one per ISP, each with its own
    median and slowest router. Inside <pre> every column lines up; the
    emoji go last on the line so their width can't push the numbers."""
    ipg = load_ip_groups()
    groups = [(f"g:{gid}", f"👥 {escape(g.get('name', gid))} · {escape(g.get('ip') or 'IP не задан')}")
              for gid, g in sorted(ipg.items())]
    groups += [("agts", "🏢 АГТС"), ("telekom", "📡 Телеком"), ("", "Без ISP тега")]

    def _key(cn):
        gid = ip_group_of(cn, ipg)
        if gid:
            return f"g:{gid}"
        isp = isp_of.get(cn, "")
        return isp if isp in ISP_LIST else ""

    name_w = min(max([len(r[0]) for r in rows] + [6]), 16)
    out = []
    for key, title in groups:
        grp = [r for r in rows if _key(r[0]) == key]
        if not grp:
            continue
        lines = [f"{'роутер':<{name_w}}  {'скорость':>12}  {'CPU':>4}", "─" * (name_w + 22)]
        busy_here = False
        for cn, mbps, why, cpu in grp:
            name = cn if len(cn) <= name_w else cn[:name_w - 1] + "…"
            cpu_txt = f"{cpu}%" if cpu is not None else "—"
            if mbps is None:
                lines.append(f"{name:<{name_w}}  {why[:12]:>12}  {'':>4}  🔴")
            else:
                mark = _speed2_emoji(mbps) if mbps > 0 else '🐌'
                if cpu is not None and cpu >= SPEED_BUSY_CPU:
                    mark += "🔥"
                    busy_here = True
                lines.append(f"{name:<{name_w}}  {_speed2_human(mbps):>12}  {cpu_txt:>4}  {mark}")
        measured = [(cn, m) for cn, m, _, _ in grp if m is not None and m > 0]
        block = f"\n<b>{title}</b> ({len(grp)})\n<pre>{escape(chr(10).join(lines))}</pre>"
        if measured:
            worst = min(measured, key=lambda x: x[1])
            block += (f"Середина: <b>{_speed2_human(_speed_median([m for _, m in measured]))}</b>"
                      f" · медленнее всех: <b>{escape(worst[0])}</b> — {_speed2_human(worst[1])}")
        failed = len(grp) - len(measured)
        if failed:
            block += f"\n<i>Без замера: {failed}</i>"
        if busy_here:
            block += (f"\n<i>🔥 процессор роутера был занят (≥{SPEED_BUSY_CPU}%) ещё до замера — "
                      f"скорость туннеля может упираться в сам роутер, а не в линию</i>")
        out.append(block)
    return "\n".join(out)

def _backend_vpn_ip() -> str:
    """Backend's address inside the tunnel — that's what routers pull from."""
    try:
        result = subprocess.run(["ip", "-4", "addr", "show", "tun0"],
                                capture_output=True, text=True, timeout=5)
        for line in result.stdout.split("\n"):
            line = line.strip()
            if line.startswith("inet "):
                return line.split()[1].split("/")[0]
    except Exception:
        pass
    return "10.9.0.1"


async def _do_speedtest_stream(q_or_msg, context, targets: list):
    """Speed test by streaming into the router over SSH for a fixed time."""
    total = len(targets)
    if hasattr(q_or_msg, 'message'):
        msg = q_or_msg.message
        await safe_edit_text(q_or_msg, context, f"📶 Спидтест... 0/{total}", parse_mode="HTML")
    else:
        msg = await q_or_msg.reply_text(f"📶 Спидтест... 0/{total}")
    cancel_key = f"speed_cancel_{id(msg)}"
    context.user_data[cancel_key] = False
    cancel_kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⏹ Отмена", callback_data=f"ssh_speed_cancel:{cancel_key}")]
    ])
    per_router = SPEED2_WARMUP_S + SPEED2_SECONDS
    results = []
    speeds = []   # (cn, mbps) for the summary
    done = 0
    for cn in targets:
        if context.user_data.get(cancel_key):
            results.append(f"⏹ <b>{cn}</b>: отменено")
            done += 1
            continue
        try:
            await msg.edit_text(
                f"📶 <b>{cn}</b> — замер ~{per_router}с...\n({done}/{total} готово)",
                parse_mode="HTML", reply_markup=cancel_kb)
        except Exception:
            pass
        start_t = time.time()
        try:
            status, mbps, detail = await asyncio.wait_for(
                asyncio.to_thread(router_speedtest_stream, cn),
                timeout=SPEED2_TIMEOUT + 15)
        except asyncio.TimeoutError:
            status, mbps, detail = "timeout", 0.0, ""
        except Exception as e:
            status, mbps, detail = "err", 0.0, str(e)[:80]
        elapsed_s = int(time.time() - start_t)
        if status == "ok":
            speeds.append((cn, mbps))
            results.append(
                f"{_speed2_emoji(mbps)} <b>{cn}</b>: {_speed2_human(mbps)} ({elapsed_s}с)")
        else:
            reason = {
                "auth": "ошибка авторизации",
                "host": "не отвечает",
                "timeout": "таймаут",
                "offline": "оффлайн",
            }.get(status, detail or "ошибка")
            results.append(f"🐌 <b>{cn}</b>: {escape(reason)} ({elapsed_s}с)")
        done += 1
        if context.user_data.get(cancel_key):
            for rest in targets[targets.index(cn) + 1:]:
                results.append(f"⏹ <b>{rest}</b>: отменено")
                done += 1
            break
    context.user_data.pop(cancel_key, None)
    report = "\n".join(results)
    summary = ""
    if len(speeds) >= 2:
        vals = sorted(m for _, m in speeds)
        mid = vals[len(vals) // 2] if len(vals) % 2 else (vals[len(vals) // 2 - 1] + vals[len(vals) // 2]) / 2
        worst_cn, worst_mbps = min(speeds, key=lambda x: x[1])
        summary = (f"\n\nСередина по парку: <b>{_speed2_human(mid)}</b>"
                   f"\nМедленнее всех: <b>{escape(worst_cn)}</b> — {_speed2_human(worst_mbps)}")
    text = (f"📶 <b>Спидтест завершён</b>: {done}/{total}\n"
            f"SSH-поток, {SPEED2_SECONDS}с на роутер, замер на приём\n\n{report}{summary}")
    if len(text) > 4000:
        text = text[:3990] + "\n..."
    await msg.edit_text(text, parse_mode="HTML")


def _speed2_human(mbps: float) -> str:
    return f"{mbps:.0f} Мбит/с" if mbps >= 10 else f"{mbps:.1f} Мбит/с"


def _speed2_emoji(mbps: float) -> str:
    """Scale tuned to the tariffs we actually see: 6 Мбит almost everywhere,
    10 Мбит at one business client. So ✅ means the top tariff is being
    delivered in full, 👌 means a healthy 6-Мбит line."""
    if mbps <= 0:
        return "❌"
    if mbps >= 10:
        return "✅"
    if mbps >= 3:
        return "👌"
    if mbps >= 1:
        return "⚠️"
    return "🐌"


async def _do_speedtest(q_or_msg, context, targets: list):
    """Run speed test on a list of routers (VPN tunnel only)."""
    method = context.user_data.get('speed_method', 'timed')
    if method == 'stream':
        await _do_speedtest_stream(q_or_msg, context, targets)
        return
    if method != 'http':
        await _do_speedtest_timed(q_or_msg, context, targets)
        return
    size_mb = context.user_data.get('speed_size_mb', 5)
    if not _ensure_speedtest_file(size_mb):
        text = "❌ Не удалось создать тестовый файл на бэкенде."
        if hasattr(q_or_msg, 'message'):
            await safe_edit_text(q_or_msg, context, text)
        else:
            await q_or_msg.reply_text(text)
        return

    # Get backend VPN IP
    backend_vpn_ip = ""
    try:
        import subprocess
        result = subprocess.run(
            ["ip", "-4", "addr", "show", "tun0"],
            capture_output=True, text=True, timeout=5)
        for line in result.stdout.split("\n"):
            line = line.strip()
            if line.startswith("inet "):
                backend_vpn_ip = line.split()[1].split("/")[0]
                break
    except Exception:
        pass
    if not backend_vpn_ip:
        backend_vpn_ip = "10.9.0.1"

    bin_name = "speedtest_1mb.bin" if size_mb == 1 else "speedtest.bin"
    download_url = f"http://{backend_vpn_ip}/{bin_name}"

    total = len(targets)
    if hasattr(q_or_msg, 'message'):
        msg = q_or_msg.message
        await safe_edit_text(q_or_msg, context,
            f"📶 Спидтест... 0/{total}",
            parse_mode="HTML")
    else:
        msg = await q_or_msg.reply_text(f"📶 Спидтест... 0/{total}")

    # Build command — curl preferred, wget fallback
    speed_cmd = (
        f'if command -v curl >/dev/null 2>&1; then '
        f'curl -L -o /dev/null -s -w "%{{speed_download}}" '
        f'"{download_url}"; '
        f'else '
        f'S=$(date +%s); wget -q -O /tmp/_st.bin "{download_url}" 2>/dev/null; '
        f'E=$(date +%s); FS=$(wc -c < /tmp/_st.bin 2>/dev/null || echo 0); '
        f'rm -f /tmp/_st.bin; echo "wget_time:$((E-S)):$FS"; fi'
    )

    results = []
    done = 0
    cancel_key = f"speed_cancel_{id(msg)}"
    context.user_data[cancel_key] = False

    SPEED_TIMEOUT = 60 if size_mb == 1 else 90

    for cn in targets:
        if context.user_data.get(cancel_key):
            results.append(f"⏹ <b>{cn}</b>: отменено")
            done += 1
            continue

        # Run SSH in background, update timer every 3 sec
        loop = asyncio.get_event_loop()
        ssh_future = loop.run_in_executor(
            None, router_ssh_exec, cn, speed_cmd, SPEED_TIMEOUT)
        start_t = time.time()
        last_edit = 0
        cancel_kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⏹ Отмена", callback_data=f"ssh_speed_cancel:{cancel_key}")]
        ])
        while True:
            try:
                ok, out = await asyncio.wait_for(asyncio.shield(ssh_future), timeout=3)
                break
            except asyncio.TimeoutError:
                pass
            # Check cancel
            if context.user_data.get(cancel_key):
                ok, out = False, "отменено"
                # Don't wait for SSH — it'll finish in background
                break
            # Check hard timeout (SSH might hang beyond cmd_timeout)
            elapsed = int(time.time() - start_t)
            if elapsed > SPEED_TIMEOUT + 10:
                ok, out = False, "таймаут"
                break
            if elapsed - last_edit >= 3:
                try:
                    await msg.edit_text(
                        f"📶 <b>{cn}</b> — загрузка... {elapsed}с\n"
                        f"({done}/{total} готово)",
                        parse_mode="HTML",
                        reply_markup=cancel_kb)
                    last_edit = elapsed
                except Exception:
                    pass

        elapsed_s = int(time.time() - start_t)
        if ok and out.strip() and out != "отменено":
            mbps, speed_txt = _parse_speed(out)
            emoji = _speed_emoji(mbps)
            results.append(f"{emoji} <b>{cn}</b>: {speed_txt} ({elapsed_s}с)")
        elif out == "отменено":
            results.append(f"⏹ <b>{cn}</b>: отменено")
        else:
            short = out.strip()[:80] if out else "—"
            results.append(f"🐌 <b>{cn}</b>: {escape(short)} ({elapsed_s}с)")
        done += 1

        # If cancelled, mark remaining and break
        if context.user_data.get(cancel_key):
            for remaining_cn in targets[targets.index(cn) + 1:]:
                results.append(f"⏹ <b>{remaining_cn}</b>: отменено")
                done += 1
            break

    context.user_data.pop(cancel_key, None)
    report = "\n".join(results)
    await msg.edit_text(
        f"📶 <b>Спидтест завершён</b>: {done}/{total}\n"
        f"Файл: {size_mb}MB через VPN ({backend_vpn_ip})\n\n{report}",
        parse_mode="HTML")


# =====================================================================
#  NOTES (Заметки)
# =====================================================================
async def notes_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    notes = load_notes()
    kb = []
    if notes:
        for i, note in enumerate(notes):
            short = note["text"][:40] + ("…" if len(note["text"]) > 40 else "")
            kb.append([InlineKeyboardButton(f"📄 {short}", callback_data=f"note_view:{i}")])
    kb.append([InlineKeyboardButton("➕ Добавить заметку", callback_data='note_add')])
    if notes:
        kb.append([InlineKeyboardButton("🗑 Удалить все", callback_data='note_clear_confirm')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='menu_system')])
    count = len(notes)
    await safe_edit_text(q, context,
        f"📝 <b>Заметки</b>\n\nВсего: {count}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def note_view(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    q = update.callback_query
    await q.answer()
    notes = load_notes()
    if idx >= len(notes):
        await safe_edit_text(q, context, "Заметка не найдена.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='notes_menu')]]))
        return
    note = notes[idx]
    text = escape(note["text"])
    ts = note.get("ts", "")
    kb = [
        [InlineKeyboardButton("✏️ Редактировать", callback_data=f"note_edit:{idx}"),
         InlineKeyboardButton("🗑 Удалить", callback_data=f"note_del:{idx}")],
        [InlineKeyboardButton("◀️ Заметки", callback_data='notes_menu')],
    ]
    await safe_edit_text(q, context,
        f"📄 <b>Заметка #{idx+1}</b>  <i>{ts}</i>\n\n{text}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def note_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data.pop('await_note_edit', None)
    context.user_data['await_note_add'] = True
    await safe_edit_text(q, context,
        "📝 Напишите текст заметки:",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='notes_menu')]]))


async def note_add_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle note text from user message."""
    text = update.message.text.strip()
    if not text:
        await update.message.reply_text("Пустая заметка, попробуйте ещё раз.")
        return
    from datetime import datetime
    notes = load_notes()
    notes.append({"text": text, "ts": datetime.now().strftime("%d.%m.%Y %H:%M")})
    save_notes(notes)
    await update.message.reply_text(
        f"✅ Заметка #{len(notes)} сохранена.",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("📝 Заметки", callback_data='notes_menu')]]))


async def note_edit_start(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    q = update.callback_query
    await q.answer()
    notes = load_notes()
    if idx >= len(notes):
        await safe_edit_text(q, context, "Заметка не найдена.")
        return
    context.user_data.pop('await_note_add', None)
    context.user_data['await_note_edit'] = idx
    await safe_edit_text(q, context,
        f"✏️ Текущий текст:\n<code>{escape(notes[idx]['text'][:500])}</code>\n\n"
        f"Отправьте новый текст:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data=f'note_view:{idx}')]]))


async def note_edit_text(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    text = update.message.text.strip()
    if not text:
        await update.message.reply_text("Пустой текст.")
        return
    from datetime import datetime
    notes = load_notes()
    if idx >= len(notes):
        await update.message.reply_text("Заметка не найдена.")
        return
    notes[idx]["text"] = text
    notes[idx]["ts"] = datetime.now().strftime("%d.%m.%Y %H:%M") + " (ред.)"
    save_notes(notes)
    await update.message.reply_text(
        f"✅ Заметка #{idx+1} обновлена.",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("📝 Заметки", callback_data='notes_menu')]]))


async def note_delete(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    q = update.callback_query
    await q.answer()
    notes = load_notes()
    if idx < len(notes):
        notes.pop(idx)
        save_notes(notes)
    await safe_edit_text(q, context, "🗑 Заметка удалена.",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("📝 Заметки", callback_data='notes_menu')]]))


async def note_clear_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    await safe_edit_text(q, context, "⚠️ Удалить <b>все</b> заметки?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да, удалить", callback_data='note_clear_yes'),
             InlineKeyboardButton("❌ Нет", callback_data='notes_menu')]]))


async def note_clear_yes(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    save_notes([])
    await safe_edit_text(q, context, "🗑 Все заметки удалены.",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("📝 Заметки", callback_data='notes_menu')]]))


# =====================================================================
#  CN ONLINE WATCH (Ожидание онлайн)
# =====================================================================
async def cn_watch_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    watch = load_cn_watch()
    kb = []
    if watch:
        for i, w in enumerate(watch):
            cn = w["cn"]
            mode = "📦" if w.get("mode") == "deploy" else "🔔"
            kb.append([InlineKeyboardButton(
                f"{mode} {cn}", callback_data=f"cn_watch_detail:{i}")])
    kb.append([InlineKeyboardButton("➕ Добавить", callback_data='cn_watch_add')])
    if watch:
        kb.append([InlineKeyboardButton("🗑 Очистить список", callback_data='cn_watch_clear')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')])
    mode_legend = "🔔 = уведомить  📦 = уведомить + авто-деплой"
    await safe_edit_text(q, context,
        f"👁 <b>Ожидание онлайн</b>\n\n"
        f"На контроле: <b>{len(watch)}</b>\n"
        f"<i>{mode_legend}</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def cn_watch_add(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show multi-select of offline routers to add to watch."""
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    watch = load_cn_watch()
    watched_cns = {w["cn"] for w in watch}
    selected = context.user_data.get('cn_watch_selected', [])
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        if cn in watched_cns:
            continue  # already watched
        status = "🟢" if cn in online else "🔴"
        check = "☑️" if cn in selected else "☐"
        kb.append([InlineKeyboardButton(
            f"{check} {status} {cn}", callback_data=f"cn_watch_toggle:{cn}")])
    if not kb:
        await safe_edit_text(q, context, "Нет роутеров для добавления.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_menu')]]))
        return
    count = len(selected)
    kb.append([
        InlineKeyboardButton(f"🔔 Уведомить ({count})", callback_data='cn_watch_apply:notify'),
        InlineKeyboardButton(f"📦 + Деплой ({count})", callback_data='cn_watch_apply:deploy'),
    ])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_menu')])
    await safe_edit_text(q, context,
        f"👁 Выберите роутеры для отслеживания:\n"
        f"Выбрано: <b>{count}</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def cn_watch_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    sel = context.user_data.get('cn_watch_selected', [])
    if cn in sel:
        sel.remove(cn)
    else:
        sel.append(cn)
    context.user_data['cn_watch_selected'] = sel
    await cn_watch_add(update, context)


async def cn_watch_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, mode: str):
    q = update.callback_query
    await q.answer()
    selected = context.user_data.get('cn_watch_selected', [])
    if not selected:
        await safe_edit_text(q, context, "⚠️ Ни один роутер не выбран.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_add')]]))
        return
    from datetime import datetime
    watch = load_cn_watch()
    watched_cns = {w["cn"] for w in watch}
    for cn in selected:
        if cn not in watched_cns:
            watch.append({"cn": cn, "mode": mode,
                          "added": datetime.now().strftime("%d.%m.%Y %H:%M")})
    save_cn_watch(watch)
    context.user_data['cn_watch_selected'] = []
    mode_label = "🔔 уведомление" if mode == "notify" else "📦 уведомление + авто-деплой"
    await safe_edit_text(q, context,
        f"✅ Добавлено <b>{len(selected)}</b> роутеров\n"
        f"Режим: {mode_label}",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("👁 Список", callback_data='cn_watch_menu'),
              InlineKeyboardButton("🏠 Меню", callback_data='ssh_routers')]]))


async def cn_watch_detail(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    q = update.callback_query
    await q.answer()
    watch = load_cn_watch()
    if idx >= len(watch):
        await safe_edit_text(q, context, "Не найдено.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_menu')]]))
        return
    w = watch[idx]
    mode_label = "📦 Уведомить + авто-деплой" if w["mode"] == "deploy" else "🔔 Только уведомить"
    online = get_online_clients()
    status = "🟢 Онлайн" if w["cn"] in online else "🔴 Оффлайн"
    # Toggle mode
    other_mode = "notify" if w["mode"] == "deploy" else "deploy"
    other_label = "🔔 Только уведомить" if other_mode == "notify" else "📦 + Авто-деплой"
    kb = [
        [InlineKeyboardButton(f"🔄 → {other_label}", callback_data=f"cn_watch_mode:{idx}:{other_mode}")],
        [InlineKeyboardButton("🗑 Убрать из списка", callback_data=f"cn_watch_del:{idx}")],
        [InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_menu')],
    ]
    await safe_edit_text(q, context,
        f"👁 <b>{w['cn']}</b>\n\n"
        f"Статус: {status}\n"
        f"Режим: {mode_label}\n"
        f"Добавлен: {w.get('added', '—')}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def cn_watch_mode_change(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int, mode: str):
    q = update.callback_query
    await q.answer()
    watch = load_cn_watch()
    if idx < len(watch):
        watch[idx]["mode"] = mode
        save_cn_watch(watch)
    await cn_watch_detail(update, context, idx)


async def cn_watch_del(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    q = update.callback_query
    await q.answer()
    watch = load_cn_watch()
    removed = ""
    if idx < len(watch):
        removed = watch[idx]["cn"]
        watch.pop(idx)
        save_cn_watch(watch)
    await safe_edit_text(q, context,
        f"🗑 <b>{removed}</b> убран из списка.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("👁 Список", callback_data='cn_watch_menu')]]))


async def cn_watch_clear(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    save_cn_watch([])
    await safe_edit_text(q, context, "🗑 Список очищен.",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Назад", callback_data='cn_watch_menu')]]))


async def _cn_watch_check(app):
    """Called from auto_ip_monitor loop to check watched CNs."""
    watch = load_cn_watch()
    if not watch:
        return
    online = get_online_clients()
    changed = False
    for w in list(watch):
        cn = w["cn"]
        if cn in online:
            mode = w.get("mode", "notify")
            if mode == "deploy":
                # Auto-deploy
                routers = load_routers()
                r = routers.get(cn)
                front_ip = ""
                try:
                    with open(DEPLOY_FRONT_IP_FILE) as f:
                        front_ip = f.read().strip()
                except Exception:
                    pass
                if r and front_ip:
                    # No ISP tag and no group: tag it by WAN gateway first (ISP mode)
                    try:
                        tag_note = await asyncio.to_thread(router_autotag_isp, cn)
                    except Exception:
                        tag_note = ""
                    deploy_cmd = (
                        f'wget -q -O /tmp/us.sh http://{front_ip}/router/update_script.sh && '
                        f'[ "$(grep -c is_reserved_ipv4 /tmp/us.sh)" -ge 3 ] && '
                        f"tail -n1 /tmp/us.sh | grep -q '^exit 0' && {{ "
                        f'cp /etc/storage/update_script.sh /etc/storage/update_script.sh.bak.$(date +%H%M) 2>/dev/null ; '
                        f'mv /tmp/us.sh /etc/storage/update_script.sh && chmod +x /etc/storage/update_script.sh ; '
                        f'{_ip_source_shell(cn)}'
                        f'mtd_storage.sh save ; '
                        f'echo OK ; }} || echo FAIL'
                    )
                    ip = get_router_ip(cn)
                    user = r.get("user", "admin")
                    pw = r.get("password", "admin")
                    port = r.get("port", 22)
                    result = "❌ Не удалось"
                    try:
                        ok, out = await asyncio.get_event_loop().run_in_executor(
                            None, ssh_exec, ip, port, user, pw, deploy_cmd, 60)
                        if ok and "OK" in out:
                            result = "✅ Деплой успешен"
                        else:
                            result = f"❌ {out[:100]}"
                    except Exception as e:
                        result = f"❌ {str(e)[:100]}"
                    try:
                        await app.bot.send_message(ADMIN_ID,
                            f"👁 <b>{cn}</b> появился онлайн!\n\n"
                            f"📦 Авто-деплой: {result}"
                            + (f"\n{escape(tag_note)}" if tag_note else ""),
                            parse_mode="HTML")
                    except Exception:
                        pass
                else:
                    try:
                        await app.bot.send_message(ADMIN_ID,
                            f"👁 <b>{cn}</b> появился онлайн!\n"
                            f"⚠️ Авто-деплой невозможен (нет front IP или роутера).",
                            parse_mode="HTML")
                    except Exception:
                        pass
            else:
                # Notify only
                try:
                    await app.bot.send_message(ADMIN_ID,
                        f"👁 <b>{cn}</b> появился онлайн!",
                        parse_mode="HTML")
                except Exception:
                    pass
            watch.remove(w)
            changed = True
    if changed:
        save_cn_watch(watch)


async def ssh_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    context.user_data['await_ssh_add'] = True
    # Show list of clients from ipp.txt that are NOT yet in routers.json
    routers = load_routers()
    available = []
    try:
        with open(IPP_FILE, "r") as f:
            for line in f:
                parts = line.strip().split(",")
                if len(parts) >= 2 and parts[0] not in routers:
                    available.append(parts[0])
    except FileNotFoundError:
        pass
    if available:
        avail_str = "  ".join(f"<code>{c}</code>" for c in sorted(available, key=_natural_key))
        hint = f"\n\nДоступные клиенты:\n{avail_str}"
    else:
        hint = "\n\nВсе клиенты из ipp.txt уже добавлены."
    await safe_edit_text(q, context,
        f"➕ <b>Добавить роутер</b>{hint}\n\n"
        "Формат: <code>имя пароль</code>\n"
        "или: <code>имя логин пароль</code>\n"
        "или: <code>имя логин пароль порт</code>\n"
        "Несколько — каждый с новой строки\n"
        "User по умолчанию: admin",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))

# =====================================================================
#  ROUTER — Полная настройка (one-button provisioning)
# =====================================================================
ROUTER_SETUP_FILE = "/root/monitor_bot/router_setup.json"


def router_std_password() -> str:
    try:
        with open(ROUTER_SETUP_FILE, encoding="utf-8") as f:
            return (json.load(f) or {}).get("admin_password", "") or ""
    except Exception:
        return ""


def router_save_std_password(pw: str):
    atomic_write(ROUTER_SETUP_FILE, json.dumps({"admin_password": pw}, ensure_ascii=False), mode=0o600)


def _deploy_front_ip() -> str:
    try:
        with open(DEPLOY_FRONT_IP_FILE) as f:
            return f.read().strip()
    except Exception:
        return ""


async def ssh_stdpass_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _clear_awaits(context)
    context.user_data['await_ssh_stdpass'] = True
    cur = router_std_password()
    state = f"сейчас задан ({len(cur)} симв.)" if cur else "сейчас НЕ задан"
    await safe_edit_text(q, context,
        f"🔑 <b>Стандартный пароль админки роутеров</b> — {state}.\n\n"
        f"Пришлите новый пароль (одним словом, без пробелов). Сообщение будет сразу удалено.\n"
        f"Его ставит «🚀 Полная настройка» на новые роутеры.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))


async def ssh_stdpass_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_ssh_stdpass', None)
    pw = (update.message.text or "").strip()
    try:
        await update.message.delete()
    except Exception:
        pass
    if not pw or ' ' in pw:
        context.user_data['await_ssh_stdpass'] = True
        await update.message.reply_text("Сообщение удалено. Пароль одним словом без пробелов. Ещё раз:",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ssh_routers')]]))
        return
    router_save_std_password(pw)
    await update.message.reply_text("✅ Сообщение удалено, стандартный пароль роутеров сохранён.",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ SSH Роутеры", callback_data='ssh_routers')]]))


def _fullsetup_back_kb():
    return InlineKeyboardMarkup([[InlineKeyboardButton("◀️ SSH Роутеры", callback_data='ssh_routers')]])


async def ssh_fullsetup_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    if cn not in load_routers():
        await safe_edit_text(q, context, "Роутер не найден.", reply_markup=_fullsetup_back_kb())
        return
    if not router_std_password():
        await safe_edit_text(q, context,
            "⚠️ Сначала задайте «🔑 Пароль роутеров» — он нужен для последнего шага.",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔑 Задать пароль роутеров", callback_data='ssh_stdpass')],
                [InlineKeyboardButton("◀️ SSH Роутеры", callback_data='ssh_routers')]]))
        return
    front = _deploy_front_ip()
    front_line = (f"Фронт для заливки: <code>{escape(front)}</code>" if front
                  else "⚠️ Нет сохранённого фронт-IP — один раз сделайте «📦 Залить скрипт» вручную.")
    await safe_edit_text(q, context,
        f"🚀 <b>Полная настройка {escape(cn)}</b>\n\n"
        f"Шаги по порядку:\n"
        f"1. Проверка SSH\n2. Залить скрипт (+ ISP-тег по шлюзу)\n"
        f"3. Обратный туннель\n4. Сменить пароль админки (роутер перезагрузится)\n\n"
        f"{front_line}\n\nГруппу для АГТС назначишь потом вручную.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🚀 Поехали", callback_data=f'ssh_fullsetup_go:{cn}')],
            [InlineKeyboardButton("◀️ Отмена", callback_data='ssh_routers')]]))


async def ssh_fullsetup_run(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    if cn not in load_routers():
        await safe_edit_text(q, context, "Роутер не найден.", reply_markup=_fullsetup_back_kb())
        return
    pw = router_std_password()
    if not pw:
        await safe_edit_text(q, context, "⚠️ Не задан пароль роутеров.", reply_markup=_fullsetup_back_kb())
        return
    front = _deploy_front_ip()
    if not front:
        await safe_edit_text(q, context,
            "⚠️ Нет сохранённого фронт-IP. Один раз сделайте «📦 Залить скрипт» вручную, потом повторите.",
            reply_markup=_fullsetup_back_kb())
        return
    log = [f"🚀 <b>Полная настройка {escape(cn)}</b>", ""]

    async def show():
        await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML")

    def fin(line):
        log.append("")
        log.append(line)

    # 1. SSH probe — a freshly set-up router may not have SSH up yet
    log.append("1️⃣ Проверяю SSH...")
    await show()
    ok, out = await asyncio.to_thread(router_ssh_exec, cn, "echo RRPROBE")
    if not (ok and "RRPROBE" in out):
        log[-1] = "1️⃣ 🔴 SSH не отвечает"
        fin("Роутер ещё не поднялся (или оффлайн). Подожди и нажми «🚀 Полная настройка» снова.")
        await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML", reply_markup=_fullsetup_back_kb())
        return
    log[-1] = "1️⃣ ✅ SSH на связи"

    # 2. Deploy script (+ ISP autotag by gateway)
    log.append("2️⃣ Заливаю скрипт...")
    await show()
    ok, out, tag = await asyncio.to_thread(_router_deploy_exec, cn, front)
    if not ok:
        log[-1] = "2️⃣ 🔴 Заливка скрипта не прошла"
        fin(f"<pre>{escape((out or '')[:500])}</pre>Пароль админки не трогал — можно повторить.")
        await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML", reply_markup=_fullsetup_back_kb())
        return
    log[-1] = "2️⃣ ✅ Скрипт залит" + (f" · {escape(tag)}" if tag else "")

    # 3. Reverse tunnel
    log.append("3️⃣ Заливаю обратный туннель...")
    await show()
    ok, detail = await asyncio.to_thread(_rtunnel_deploy_exec, cn)
    if not ok:
        log[-1] = "3️⃣ 🔴 Туннель не прошёл"
        fin(f"<pre>{escape((detail or '')[:400])}</pre>Пароль админки не трогал — можно повторить.")
        await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML", reply_markup=_fullsetup_back_kb())
        return
    log[-1] = f"3️⃣ ✅ Туннель залит ({escape(detail)})"

    # 4. Change admin password — LAST, reboots the router
    log.append("4️⃣ Меняю пароль админки (роутер перезагрузится)...")
    await show()
    ok, out = await asyncio.to_thread(_router_chpass_exec, cn, pw)
    if not ok:
        log[-1] = "4️⃣ ⚠️ Пароль админки не сменился"
        fin(f"<pre>{escape((out or '')[:300])}</pre>Скрипт и туннель уже на месте. Смени пароль отдельно "
            f"(«🔑 Сменить пароль»).")
        await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML", reply_markup=_fullsetup_back_kb())
        return
    log[-1] = "4️⃣ ✅ Пароль сменён, роутер перезагружается"

    isp = load_routers().get(cn, {}).get("isp", "")
    isp_line = {"agts": "🏢 АГТС — не забудь назначить группу в «Авто IP».",
                "telekom": "📡 Телеком — готов, группу назначать не надо."}.get(isp,
                "🏷 Провайдер не определён — проверь ISP-тег вручную.")
    fin(f"✅ <b>Готово.</b> {isp_line}")
    await safe_edit_text(q, context, "\n".join(log), parse_mode="HTML", reply_markup=_fullsetup_back_kb())


async def ssh_select_router(update: Update, context: ContextTypes.DEFAULT_TYPE, action: str):
    q = update.callback_query
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    online = get_online_clients()
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        status = "🟢" if cn in online else "🔴"
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        prefix = f"{status} {isp_icon} " if isp_icon else f"{status} "
        kb.append([InlineKeyboardButton(f"{prefix}{cn}", callback_data=f'{action}:{cn}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')])
    titles = {
        'ssh_status': '🔍 Выберите роутер для статуса',
        'ssh_update': '🔄 Выберите роутер для обновления скрипта',
        'ssh_heal': '🩹 Выберите роутер для лечения',
        'ssh_reboot': '🔁 Выберите роутер для перезагрузки',
        'ssh_cmd': '💻 Выберите роутер для команды',
        'ssh_edit': '✏️ Выберите роутер для редактирования',
        'ssh_delete': '🗑️ Выберите роутер для удаления',
        'ssh_chpass': '🔑 Выберите роутер для смены пароля',
        'ssh_fullsetup': '🚀 Выберите роутер для полной настройки',
        'oec_rem': '🌐 Выберите роутер для Remote',
        'oec_full': '📝 Выберите роутер для конфига',
    }
    await safe_edit_text(q, context, titles.get(action, "Выберите роутер:"),
        reply_markup=InlineKeyboardMarkup(kb))

# -------- SSH: check script version --------

async def ssh_check_ver_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    kb = [
        [InlineKeyboardButton("📋 Один роутер", callback_data='ssh_ver_select')],
        [InlineKeyboardButton("📋 Все роутеры", callback_data='ssh_ver_all')],
        [InlineKeyboardButton("◀ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context,
        "📋 <b>Проверка версии скрипта</b>\n\n"
        "Выполнит <code>/etc/storage/update_script.sh --version</code>\n"
        "на роутере(ах) по SSH.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_ver_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    online = get_online_clients()
    kb = []
    ver_labels = []
    for cn in sorted(routers.keys(), key=_natural_key):
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        status = "🟢" if cn in online else "🔴"
        prefix = f"{status} {isp_icon} " if isp_icon else f"{status} "
        ver_labels.append((f"{prefix}{cn}", cn))
    for lbl, cn_key in ver_labels:
        kb.append([InlineKeyboardButton(lbl, callback_data=f'ssh_ver_one:{cn_key}')])
    kb.append([InlineKeyboardButton("◀ Назад", callback_data='ssh_check_ver')])
    await safe_edit_text(q, context,
        "📋 Выберите роутер:",
        reply_markup=InlineKeyboardMarkup(kb))

async def ssh_ver_one(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, f"❌ {cn} не найден.")
        return
    ok, out = router_ssh_exec(cn, '/etc/storage/update_script.sh --version 2>&1 | head -5')
    kb = [[InlineKeyboardButton("📋 Ещё", callback_data='ssh_ver_select')],
          [InlineKeyboardButton("◀ Назад", callback_data='ssh_check_ver')]]
    icon = "✅" if ok else "❌"
    await safe_edit_text(q, context,
        f"{icon} <b>{cn}</b>\n<pre>{escape(out[:1000])}</pre>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_ver_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список пуст.")
        return
    msg = await context.bot.send_message(
        chat_id=q.message.chat_id,
        text=f"📋 Проверяю версию на {len(routers)} роутерах...")
    results = []
    for cn in sorted(routers.keys(), key=_natural_key):
        ok, out = router_ssh_exec(cn, '/etc/storage/update_script.sh --version 2>&1 | head -1')
        if ok:
            # Extract version from output like "vpn-update: ... v1 ..."
            ver = out.strip().split('\n')[0] if out.strip() else "?"
            results.append(f"✅ {cn}: {ver[:60]}")
        else:
            results.append(f"❌ {cn}: {out[:40]}")
    report = "\n".join(results)
    if len(report) > 3800:
        report = report[:3800] + "\n..."
    kb = [[InlineKeyboardButton("🔄 Обновить", callback_data='ssh_ver_all')],
          [InlineKeyboardButton("◀ Назад", callback_data='ssh_check_ver')]]
    await msg.edit_text(
        f"📋 <b>Версии скриптов</b>\n\n{report}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ssh_ping_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    routers = load_routers()
    if not routers:
        await safe_edit_text(q, context, "Список роутеров пуст.")
        return
    total = len(routers)
    msg = await q.message.reply_text(
        f"📡 Проверяю роутеры... 0/{total}  ░░░░░░░░░░ 0%")
    online = get_online_clients()
    results = []
    done = 0
    last_edit = 0
    for cn in sorted(routers.keys(), key=_natural_key):
        ip = get_router_ip(cn)
        if cn not in online:
            results.append(f"🔴 <b>{cn}</b> — оффлайн")
            done += 1
        elif not ip:
            results.append(f"🟡 <b>{cn}</b> — нет IP в ipp.txt")
            done += 1
        else:
            ok, out = router_ssh_exec(cn, "uptime")
            if ok:
                results.append(f"🟢 <b>{cn}</b> ({ip}) — {out[:80]}")
            else:
                results.append(f"❌ <b>{cn}</b> ({ip}) — {out[:60]}")
            done += 1
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"📡 Проверяю роутеры... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    text = "📡 <b>Пинг всех роутеров:</b>\n\n" + "\n".join(results)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await msg.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_router_status(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ip = get_router_ip(cn)
    online = get_online_clients()
    if cn not in online or not ip:
        await safe_edit_text(q, context, f"🔴 <b>{cn}</b> — оффлайн, SSH невозможен.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]))
        return
    await safe_edit_text(q, context, f"🔍 Подключаюсь к <b>{cn}</b>...", parse_mode="HTML")
    cmd = (
        "echo UPTIME: $(uptime) && "
        "echo MEMORY: $(free 2>/dev/null | head -2 || cat /proc/meminfo | head -3) && "
        "echo VPN_STATUS: $(ifconfig tun0 2>/dev/null | grep 'inet addr' || echo 'tun0 not found') && "
        "echo CRON: $(crontab -l 2>/dev/null | grep update_script || echo 'no cron') && "
        "echo SCRIPT: $(/etc/storage/update_script.sh --version 2>/dev/null | head -1 || echo 'not found') && "
        "echo MODEL: $(nvram get productid 2>/dev/null || echo '?') && "
        "echo FIRMWARE: $(nvram get firmver_sub 2>/dev/null || nvram get firmver 2>/dev/null || uname -r) && "
        # WiFi info
        "echo '---WIFI---' && "
        "ssid24=$(nvram get rt_ssid 2>/dev/null); "
        "pass24=$(nvram get rt_wpa_psk 2>/dev/null); "
        "ssid5=$(nvram get wl_ssid 2>/dev/null); "
        "pass5=$(nvram get wl_wpa_psk 2>/dev/null); "
        "echo \"WIFI_2G: $ssid24 | $pass24\" && "
        "echo \"WIFI_5G: $ssid5 | $pass5\" && "
        "echo \"RADIO: $(nvram get rt_radio_x 2>/dev/null)/$(nvram get wl_radio_x 2>/dev/null)\" && "
        # Collect WiFi station MACs, then ARP clients
        "echo '---CLIENTS---' && "
        "defgw=$(ip route 2>/dev/null | grep '^default' | head -1 | awk '{print $3}'); "
        # Get WiFi associated MACs (2.4GHz ra0 + 5GHz rai0)
        "wifi_macs=$( { "
        "  iwpriv ra0 show stainfo 2>/dev/null; "
        "  iwpriv rai0 show stainfo 2>/dev/null; "
        "} | grep -oiE '([0-9a-fA-F]{2}:){5}[0-9a-fA-F]{2}' | tr 'A-F' 'a-f' | sort -u ); "
        "cat /proc/net/arp 2>/dev/null | tail -n +2 | grep -v '00:00:00:00:00:00' | "
        "while read cip _ _ cmac _ cdev; do "
        "  [ \"$cdev\" = \"lo\" ] && continue; "
        "  cname=$(grep -i \"$cmac\" /tmp/static_ip.inf 2>/dev/null | head -1 | cut -d',' -f3); "
        "  [ -z \"$cname\" ] && cname='*'; "
        "  cmac_lower=$(echo $cmac | tr 'A-F' 'a-f'); "
        "  if [ \"$cip\" = \"$defgw\" ]; then "
        "    echo \"GATEWAY: $cip  $cmac\"; "
        "  elif echo \"$wifi_macs\" | grep -qF \"$cmac_lower\"; then "
        "    echo \"WIFI: $cip  $cname  $cmac\"; "
        "  else "
        "    echo \"LAN: $cip  $cname  $cmac\"; "
        "  fi; "
        "done && "
        # Macfilter (blocked devices)
        "echo '---MACFILTER---' && "
        "mf_num=$(nvram get macfilter_num_x 2>/dev/null); "
        "mf_enable=$(nvram get macfilter_enable_x 2>/dev/null); "
        "echo \"MF_ENABLE:$mf_enable\" && "
        "echo \"MF_NUM:$mf_num\" && "
        "i=0; while [ \"$i\" -lt \"${mf_num:-0}\" ] 2>/dev/null; do "
        "  mac=$(nvram get macfilter_list_x${i} 2>/dev/null); "
        "  if [ -n \"$mac\" ]; then "
        "    fmac=$(echo $mac | sed 's/../&:/g' | sed 's/:$//'); "
        "    mname=$(grep -i \"$fmac\" /tmp/static_ip.inf 2>/dev/null | head -1 | cut -d',' -f3); "
        "    [ -z \"$mname\" ] && mname='*'; "
        "    echo \"MF_MAC:$mac:$mname\"; "
        "  fi; "
        "  i=$((i+1)); "
        "done && "
        # DNS logging status
        "echo '---DNSLOG_STATUS---' && "
        "if grep -q '^log-queries' /etc/storage/dnsmasq/dnsmasq.conf 2>/dev/null; then "
        "  echo 'DNSLOG:ON'; "
        "else "
        "  echo 'DNSLOG:OFF'; "
        "fi"
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok:
        # Parse and format output nicely
        lines_raw = out.strip().split('\n')
        sys_lines = []
        wifi_lines = []
        wifi_clients = []   # connected to this router's WiFi
        lan_clients = []    # wired / from main router
        gateway_line = ""
        blocked_macs = []   # macfilter blocked MACs
        mf_enable = ""
        dns_log_on = False
        section = 'sys'
        for line in lines_raw:
            if '---WIFI---' in line:
                section = 'wifi'
                continue
            elif '---CLIENTS---' in line:
                section = 'clients'
                continue
            elif '---MACFILTER---' in line:
                section = 'macfilter'
                continue
            elif '---DNSLOG_STATUS---' in line:
                section = 'dnslog'
                continue
            if section == 'sys':
                sys_lines.append(line)
            elif section == 'wifi':
                wifi_lines.append(line)
            elif section == 'clients':
                stripped = line.strip()
                if stripped.startswith("GATEWAY:"):
                    gateway_line = stripped[8:].strip()
                elif stripped.startswith("WIFI:"):
                    wifi_clients.append(stripped[5:].strip())
                elif stripped.startswith("LAN:"):
                    lan_clients.append(stripped[4:].strip())
                elif stripped.startswith("CLIENT:"):
                    wifi_clients.append(stripped[7:].strip())
                elif stripped:
                    wifi_clients.append(stripped)
            elif section == 'dnslog':
                stripped = line.strip()
                if stripped == 'DNSLOG:ON':
                    dns_log_on = True
            elif section == 'macfilter':
                stripped = line.strip()
                if stripped.startswith("MF_ENABLE:"):
                    mf_enable = stripped[10:].strip()
                elif stripped.startswith("MF_MAC:"):
                    mf_rest = stripped[7:].strip()
                    # format: MAC:NAME or just MAC
                    mf_parts = mf_rest.split(":", 1) if ":" in mf_rest and len(mf_rest.replace(":", "")) != len(mf_rest.split(":")[0]) else [mf_rest, "*"]
                    # MAC is 12 hex chars without colons, name follows after ':'
                    # MF_MAC:A89CED7B0DC5:MI9T-Mi9tPRO
                    raw_mac_str = mf_rest
                    mf_name = "*"
                    # Find the 12-char hex MAC and the name after it
                    if len(mf_rest) >= 12:
                        potential_mac = ""
                        rest_name = "*"
                        # Try: first 12 chars are hex MAC, then :name
                        first12 = mf_rest[:12]
                        if all(c in '0123456789ABCDEFabcdef' for c in first12):
                            potential_mac = first12.upper()
                            rest_name = mf_rest[13:].strip() if len(mf_rest) > 13 else "*"
                        if potential_mac:
                            raw_mac_str = ':'.join(potential_mac[i:i+2] for i in range(0, 12, 2))
                            mf_name = rest_name if rest_name and rest_name != '*' else ""
                        else:
                            raw_mac_str = mf_rest.upper()
                    blocked_macs.append((raw_mac_str, mf_name))
        parts = [f"🔍 <b>Статус {cn}</b> ({ip}):\n"]
        # System info
        parts.append(f"<pre>{escape(chr(10).join(sys_lines))}</pre>")
        # WiFi
        if wifi_lines:
            parts.append("\n📶 <b>WiFi:</b>")
            for wl in wifi_lines:
                wl = wl.strip()
                if wl.startswith("WIFI_2G:"):
                    ssid, _, pwd = wl[8:].partition(' | ')
                    ssid, pwd = ssid.strip(), pwd.strip()
                    if ssid:
                        parts.append(f"  2.4GHz: <code>{escape(ssid)}</code> 🔑 <code>{escape(pwd)}</code>")
                elif wl.startswith("WIFI_5G:"):
                    ssid, _, pwd = wl[8:].partition(' | ')
                    ssid, pwd = ssid.strip(), pwd.strip()
                    if ssid:
                        parts.append(f"  5GHz:   <code>{escape(ssid)}</code> 🔑 <code>{escape(pwd)}</code>")
                elif wl.startswith("RADIO:"):
                    r24, _, r5 = wl[6:].strip().partition('/')
                    mark = lambda v: {"1": "✅ вкл", "0": "❌ выкл"}.get(v.strip(), "❓")
                    context.user_data[f'status_{cn}_radio'] = (r24.strip(), r5.strip())
                    if r24.strip() and not r5.strip():   # single-band router (Mi 4C)
                        parts.append(f"  📡 Радио: 2.4GHz {mark(r24)}")
                    else:
                        parts.append(f"  📡 Радио: 2.4GHz {mark(r24)} · 5GHz {mark(r5)}")
        # DNS logging status
        dns_status = "✅ вкл" if dns_log_on else "❌ выкл"
        parts.append(f"\n📋 <b>DNS-лог:</b> {dns_status}")
        # Helper: parse client string "IP  NAME  MAC" into structured tuple
        def _parse_client(cl_str):
            p = cl_str.split()
            ip_a = name_a = mac_a = ""
            for tok in p:
                if tok.count('.') == 3 and not mac_a:
                    ip_a = tok
                elif len(tok.replace(":", "").replace("-", "")) == 12 and all(c in '0123456789abcdefABCDEF:-' for c in tok):
                    mac_a = tok
                elif tok != '*' and not name_a:
                    name_a = tok
            return ip_a, name_a or '*', mac_a
        def _fmt_client_html(cl_str):
            ip_a, name_a, mac_a = _parse_client(cl_str)
            name_disp = escape(name_a) if name_a != '*' else '—'
            lbl = _mac_label(mac_a) if mac_a else ""
            lbl = f" · {escape(lbl)}" if lbl else ""
            return f"<code>{escape(ip_a)}</code>  {name_disp}\n      <code>{escape(mac_a)}</code>{lbl}"
        # Gateway (upstream router/bridge) with OUI vendor
        if gateway_line:
            gw_parts = gateway_line.split()
            gw_mac = gw_parts[1] if len(gw_parts) >= 2 else ""
            vendor = _oui_vendor(gw_mac) if gw_mac else ""
            vendor_str = f" ({vendor})" if vendor else ""
            parts.append(f"\n🔗 <b>Шлюз:</b> <code>{escape(gateway_line)}</code>{vendor_str}")
            # LAN clients (came through cable / main router WiFi)
            if lan_clients:
                parts.append(f"  └ <b>Через шлюз ({len(lan_clients)}):</b>")
                for cl in lan_clients:
                    parts.append(f"    {_fmt_client_html(cl)}")
        # WiFi clients (connected to this router's WiFi)
        if wifi_clients:
            parts.append(f"\n📶 <b>WiFi клиенты ({len(wifi_clients)}):</b>")
            for cl in wifi_clients:
                parts.append(f"  {_fmt_client_html(cl)}")
        # LAN clients without gateway context
        if not gateway_line and lan_clients:
            parts.append(f"\n🔌 <b>LAN клиенты ({len(lan_clients)}):</b>")
            for cl in lan_clients:
                parts.append(f"  {_fmt_client_html(cl)}")
        if not wifi_clients and not lan_clients and section == 'clients':
            parts.append("\n👥 <b>Подключённые:</b> нет")
        # Blocked devices (macfilter) — now tuples (mac, name)
        if blocked_macs:
            parts.append(f"\n🚫 <b>Чёрный список ({len(blocked_macs)}):</b>")
            for bm_mac, bm_name in blocked_macs:
                vendor = _mac_label(bm_mac)
                name_str = bm_name if bm_name and bm_name != '*' else ""
                vendor_str = vendor if vendor else ""
                extra = ""
                if name_str and vendor_str:
                    extra = f"  {name_str} ({vendor_str})"
                elif name_str:
                    extra = f"  {name_str}"
                elif vendor_str:
                    extra = f"  ({vendor_str})"
                parts.append(f"  <code>{escape(bm_mac)}</code>{extra}")
        # Store data for action buttons
        context.user_data[f'status_{cn}_wifi_clients'] = wifi_clients
        context.user_data[f'status_{cn}_lan_clients'] = lan_clients
        context.user_data[f'status_{cn}_blocked'] = blocked_macs
        text = "\n".join(parts)
    else:
        text = f"❌ <b>{cn}</b>: {out}"
    kb = []
    kb.append([
        InlineKeyboardButton("🔑 Сменить пароль WiFi", callback_data=f'ssh_wifipass:{cn}'),
    ])
    kb.append([
        InlineKeyboardButton("📶 Сменить имя сети (SSID)", callback_data=f'ssh_ssid:{cn}'),
    ])
    kb.append([
        InlineKeyboardButton("📡 Вкл/Откл радиомодуль", callback_data=f'ssh_radio:{cn}'),
    ])
    if context.user_data.get(f'status_{cn}_wifi_clients') or context.user_data.get(f'status_{cn}_lan_clients'):
        kb.append([InlineKeyboardButton("🚫 Заблокировать", callback_data=f'ssh_mf_block:{cn}')])
    if context.user_data.get(f'status_{cn}_blocked'):
        kb.append([InlineKeyboardButton("✅ Разблокировать", callback_data=f'ssh_mf_unblock:{cn}')])
    kb.append([InlineKeyboardButton("👁 Мониторинг", callback_data=f'ssh_monitor:{cn}')])
    kb.append([InlineKeyboardButton("🔄 Обновить", callback_data=f'ssh_status:{cn}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')])
    await q.message.edit_text(text, parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=InlineKeyboardMarkup(kb))

async def ssh_mf_block_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Show list of connected clients to block."""
    q = update.callback_query
    wifi_clients = context.user_data.get(f'status_{cn}_wifi_clients', [])
    lan_clients = context.user_data.get(f'status_{cn}_lan_clients', [])
    blocked_macs = [m.upper().replace(":", "") for m in context.user_data.get(f'status_{cn}_blocked', [])]
    kb = []
    all_clients = []
    for cl in wifi_clients:
        parts_cl = cl.split()
        # format: IP  NAME  MAC
        mac = ""
        name = ""
        ip_addr = ""
        for p in parts_cl:
            if len(p.replace(":", "").replace("-", "")) == 12 and all(c in '0123456789abcdefABCDEF:-' for c in p):
                mac = p
            elif p.count('.') == 3:
                ip_addr = p
            elif p != '*':
                name = p
        if mac:
            all_clients.append(("📶", ip_addr, name, mac))
    for cl in lan_clients:
        parts_cl = cl.split()
        mac = ""
        name = ""
        ip_addr = ""
        for p in parts_cl:
            if len(p.replace(":", "").replace("-", "")) == 12 and all(c in '0123456789abcdefABCDEF:-' for c in p):
                mac = p
            elif p.count('.') == 3:
                ip_addr = p
            elif p != '*':
                name = p
        if mac:
            all_clients.append(("🔌", ip_addr, name, mac))
    if not all_clients:
        await safe_edit_text(q, context, "Нет клиентов для блокировки.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]))
        return
    for icon, ip_addr, name, mac in all_clients:
        mac_clean = mac.upper().replace(":", "")
        if mac_clean in blocked_macs:
            continue  # already blocked
        label = f"{icon} {name or ip_addr} ({mac[-8:]})"
        cb_mac = mac.upper().replace(":", "")
        kb.append([InlineKeyboardButton(label, callback_data=f'ssh_mf_doblock:{cn}:{cb_mac}')])
    if not kb:
        await safe_edit_text(q, context, "Все клиенты уже заблокированы.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]))
        return
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')])
    await safe_edit_text(q, context, f"🚫 <b>Заблокировать устройство на {cn}:</b>\nВыберите клиента:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_mf_do_block(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str, mac_raw: str):
    """Block a MAC address via macfilter."""
    q = update.callback_query
    await safe_edit_text(q, context, f"🚫 Блокирую <code>{escape(mac_raw)}</code> на <b>{cn}</b>...", parse_mode="HTML")
    # Build shell command to add MAC to macfilter
    cmd = (
        f'num=$(nvram get macfilter_num_x 2>/dev/null); '
        f'[ -z "$num" ] && num=0; '
        f'nvram set macfilter_list_x${{num}}={mac_raw} && '
        f'nvram set macfilter_time_x${{num}}=00002359 && '
        f'nvram set macfilter_date_x${{num}}=1111111 && '
        f'nvram set macfilter_num_x=$((num+1)) && '
        f'nvram set macfilter_enable_x=2 && '
        f'nvram commit && '
        f'restart_firewall && '
        f'echo "BLOCK_OK"'
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "BLOCK_OK" in out:
        fmt_mac = ':'.join(mac_raw[i:i+2] for i in range(0, 12, 2)) if len(mac_raw) == 12 else mac_raw
        vendor = _oui_vendor(fmt_mac)
        vendor_str = f" ({vendor})" if vendor else ""
        text = f"✅ Устройство <code>{escape(fmt_mac)}</code>{vendor_str} заблокировано на <b>{cn}</b>"
    else:
        text = f"❌ Ошибка блокировки на <b>{cn}</b>: {escape(out[:200])}"
    kb = [
        [InlineKeyboardButton("🔍 Обновить статус", callback_data=f'ssh_status:{cn}')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_mf_unblock_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Show blocked devices to unblock."""
    q = update.callback_query
    blocked_macs = context.user_data.get(f'status_{cn}_blocked', [])
    if not blocked_macs:
        await safe_edit_text(q, context, "Чёрный список пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]))
        return
    kb = []
    for item in blocked_macs:
        if isinstance(item, tuple):
            mac, name = item
        else:
            mac, name = item, ""
        vendor = _oui_vendor(mac)
        # Build label: name or vendor or just MAC
        short_mac = mac[-8:] if len(mac) > 8 else mac
        if name and name != '*':
            label = f"🚫 {name} ({short_mac})"
        elif vendor:
            label = f"🚫 {vendor} ({short_mac})"
        else:
            label = f"🚫 {mac}"
        cb_mac = mac.upper().replace(":", "")
        kb.append([InlineKeyboardButton(label, callback_data=f'ssh_mf_dounblock:{cn}:{cb_mac}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')])
    await safe_edit_text(q, context, f"✅ <b>Разблокировать устройство на {cn}:</b>\nВыберите:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_mf_do_unblock(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str, mac_raw: str):
    """Unblock a MAC address from macfilter."""
    q = update.callback_query
    await safe_edit_text(q, context, f"✅ Разблокирую <code>{escape(mac_raw)}</code> на <b>{cn}</b>...", parse_mode="HTML")
    # Shell command: find the MAC, remove it, shift remaining entries down
    cmd = (
        'num=$(nvram get macfilter_num_x 2>/dev/null); '
        '[ -z "$num" -o "$num" = "0" ] && echo "EMPTY" && exit 0; '
        'found=-1; i=0; while [ "$i" -lt "$num" ]; do '
        '  m=$(nvram get macfilter_list_x${i} 2>/dev/null); '
        f'  [ "$m" = "{mac_raw}" ] && found=$i; '
        '  i=$((i+1)); '
        'done; '
        '[ "$found" = "-1" ] && echo "NOT_FOUND" && exit 0; '
        # Shift entries down
        'i=$found; last=$((num-1)); '
        'while [ "$i" -lt "$last" ]; do '
        '  next=$((i+1)); '
        '  nvram set macfilter_list_x${i}=$(nvram get macfilter_list_x${next}); '
        '  nvram set macfilter_time_x${i}=$(nvram get macfilter_time_x${next}); '
        '  nvram set macfilter_date_x${i}=$(nvram get macfilter_date_x${next}); '
        '  i=$((i+1)); '
        'done; '
        # Clear last entry and decrement count
        'nvram set macfilter_list_x${last}= && '
        'nvram set macfilter_time_x${last}= && '
        'nvram set macfilter_date_x${last}= && '
        'nvram set macfilter_num_x=$last && '
        'nvram commit && '
        'restart_firewall && '
        'echo "UNBLOCK_OK"'
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "UNBLOCK_OK" in out:
        fmt_mac = ':'.join(mac_raw[i:i+2] for i in range(0, 12, 2)) if len(mac_raw) == 12 else mac_raw
        text = f"✅ Устройство <code>{escape(fmt_mac)}</code> разблокировано на <b>{cn}</b>"
    elif ok and "NOT_FOUND" in out:
        text = f"⚠️ MAC <code>{escape(mac_raw)}</code> не найден в чёрном списке"
    elif ok and "EMPTY" in out:
        text = "⚠️ Чёрный список уже пуст"
    else:
        text = f"❌ Ошибка разблокировки на <b>{cn}</b>: {escape(out[:200])}"
    kb = [
        [InlineKeyboardButton("🔍 Обновить статус", callback_data=f'ssh_status:{cn}')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_wifipass_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Show WiFi password change menu - choose band."""
    q = update.callback_query
    kb = [
        [InlineKeyboardButton("📶 2.4GHz (без перезагрузки)", callback_data=f'ssh_wifipass_band:{cn}:2g')],
        [InlineKeyboardButton("📶 5GHz (⚠️ перезагрузка!)", callback_data=f'ssh_wifipass_band:{cn}:5g')],
        [InlineKeyboardButton("📶 Оба диапазона (⚠️ перезагрузка!)", callback_data=f'ssh_wifipass_band:{cn}:both')],
        [InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')],
    ]
    if _single_band(context, cn):   # Mi 4C etc.: no 5 GHz radio
        kb = [kb[0], kb[-1]]
    await safe_edit_text(q, context,
        f"🔑 <b>Сменить пароль WiFi на {cn}</b>\n\n"
        "Выберите диапазон:\n"
        "• 2.4GHz — применится сразу, без перезагрузки\n"
        "• 5GHz — роутер перезагрузится!\n"
        "• Оба — роутер перезагрузится!",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_wifipass_band(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str, band: str):
    """Prompt user for new WiFi password."""
    q = update.callback_query
    context.user_data['await_ssh_wifipass'] = True
    context.user_data['ssh_wifipass_cn'] = cn
    context.user_data['ssh_wifipass_band'] = band
    band_label = {"2g": "2.4GHz", "5g": "5GHz", "both": "оба диапазона"}.get(band, band)
    warn = ""
    if band in ("5g", "both"):
        warn = "\n⚠️ <b>Роутер перезагрузится после смены!</b>"
    await safe_edit_text(q, context,
        f"🔑 <b>Новый пароль WiFi ({band_label}) для {cn}</b>\n\n"
        f"Введите новый пароль (минимум 8 символов):{warn}",
        parse_mode="HTML")

async def ssh_wifipass_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive new WiFi password and apply via SSH."""
    if not context.user_data.get('await_ssh_wifipass'):
        return False
    context.user_data.pop('await_ssh_wifipass', None)
    cn = context.user_data.pop('ssh_wifipass_cn', None)
    band = context.user_data.pop('ssh_wifipass_band', '2g')
    password = update.message.text.strip()
    if not cn:
        await update.message.reply_text("Ошибка: роутер не выбран.")
        return True
    if len(password) < 8:
        await update.message.reply_text("❌ Пароль должен быть минимум 8 символов.")
        return True
    safe_pw = password.replace("'", "'\\''")
    # Build command based on band
    cmds = []
    if band in ("2g", "both"):
        cmds.append(f"nvram set rt_wpa_psk='{safe_pw}'")
    if band in ("5g", "both"):
        cmds.append(f"nvram set wl_wpa_psk='{safe_pw}'")
    cmds.append("nvram commit")
    # Apply
    if band == "2g":
        cmds.append("radio2_restart 2>/dev/null")
    elif band == "5g":
        cmds.append("radio5_restart 2>/dev/null")
    else:  # both
        cmds.append("radio2_restart 2>/dev/null; radio5_restart 2>/dev/null")
    cmds.append('echo "WIFIPASS_OK"')
    cmd = " && ".join(cmds)
    msg = await update.message.reply_text(f"🔑 Меняю пароль WiFi на <b>{cn}</b>...", parse_mode="HTML")
    ok, out = router_ssh_exec(cn, cmd)
    band_label = {"2g": "2.4GHz", "5g": "5GHz", "both": "оба диапазона"}.get(band, band)
    if ok and "WIFIPASS_OK" in out:
        warn = ""
        if band in ("5g", "both"):
            warn = "\n⚠️ Роутер перезагружается..."
        text = f"✅ Пароль WiFi ({band_label}) изменён на <b>{cn}</b>\nНовый пароль: <code>{escape(password)}</code>{warn}"
    else:
        text = f"❌ Ошибка смены пароля на <b>{cn}</b>: {escape(out[:200])}"
    kb = [
        [InlineKeyboardButton("🔍 Обновить статус", callback_data=f'ssh_status:{cn}')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await msg.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    return True

def _ssid_cmd(band: str, name: str) -> str:
    """Shell to set the WiFi network name. 'both' gives 5 GHz the same name
    with a _5G suffix so clients can tell the bands apart."""
    q = lambda v: "'" + v.replace("'", "'\\''") + "'"
    name5 = name if band == "5g" else (name + "_5G")[:32] if band == "both" else ""
    cmds = []
    if band in ("2g", "both"):
        cmds.append(f"nvram set rt_ssid={q(name)}")
    if band in ("5g", "both"):
        cmds.append(f"nvram set wl_ssid={q(name5 if band == 'both' else name)}")
    cmds.append("nvram commit")
    if band == "2g":
        cmds.append("radio2_restart 2>/dev/null")
    elif band == "5g":
        cmds.append("radio5_restart 2>/dev/null")
    else:
        cmds.append("radio2_restart 2>/dev/null; radio5_restart 2>/dev/null")
    cmds.append('echo "SSID_OK"')
    return " && ".join(cmds)


def _ssid_valid(name: str) -> str:
    """'' if ok, else the reason."""
    if not name:
        return "имя пустое"
    if len(name.encode("utf-8")) > 32:
        return "длиннее 32 байт (кириллица считается за 2)"
    if any(ord(ch) < 32 for ch in name):
        return "недопустимые символы"
    return ""


async def ssh_ssid_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    kb = [
        [InlineKeyboardButton("📶 2.4GHz (без перезагрузки)", callback_data=f'ssh_ssid_band:{cn}:2g')],
        [InlineKeyboardButton("📶 5GHz (⚠️ перезагрузка!)", callback_data=f'ssh_ssid_band:{cn}:5g')],
        [InlineKeyboardButton("📶 Оба диапазона (⚠️ перезагрузка!)", callback_data=f'ssh_ssid_band:{cn}:both')],
        [InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')],
    ]
    if _single_band(context, cn):   # Mi 4C etc.: no 5 GHz radio
        kb = [kb[0], kb[-1]]
    await safe_edit_text(q, context,
        f"📶 <b>Сменить имя сети (SSID) на {cn}</b>\n\n"
        "Выберите диапазон:\n"
        "• 2.4GHz — применится сразу, без перезагрузки\n"
        "• 5GHz — роутер перезагрузится!\n"
        "• Оба — 5GHz получит то же имя с <code>_5G</code>, роутер перезагрузится!\n\n"
        "Подключённые устройства отвалятся и подключатся заново уже к новому имени.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ssh_ssid_band(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str, band: str):
    q = update.callback_query
    _clear_awaits(context)
    context.user_data['await_ssh_ssid'] = True
    context.user_data['ssh_ssid_cn'] = cn
    context.user_data['ssh_ssid_band'] = band
    band_label = {"2g": "2.4GHz", "5g": "5GHz", "both": "оба диапазона"}.get(band, band)
    warn = "\n⚠️ <b>Роутер перезагрузится после смены!</b>" if band in ("5g", "both") else ""
    await safe_edit_text(q, context,
        f"📶 <b>Новое имя сети ({band_label}) для {cn}</b>\n\n"
        f"Введите имя (до 32 символов латиницей, пробелы можно):{warn}",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data=f'ssh_status:{cn}')]]))


async def ssh_ssid_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_ssh_ssid'):
        return False
    context.user_data.pop('await_ssh_ssid', None)
    cn = context.user_data.pop('ssh_ssid_cn', None)
    band = context.user_data.pop('ssh_ssid_band', '2g')
    name = (update.message.text or "").strip()
    if not cn:
        await update.message.reply_text("Ошибка: роутер не выбран.")
        return True
    why = _ssid_valid(name)
    if why:
        context.user_data.update(await_ssh_ssid=True, ssh_ssid_cn=cn, ssh_ssid_band=band)
        await update.message.reply_text(f"❌ Не подходит: {why}. Введите другое имя:",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data=f'ssh_status:{cn}')]]))
        return True
    msg = await update.message.reply_text(f"📶 Меняю имя сети на <b>{cn}</b>...", parse_mode="HTML")
    ok, out = await asyncio.to_thread(router_ssh_exec, cn, _ssid_cmd(band, name))
    if ok and "SSID_OK" in out:
        if band == "both":
            shown = f"2.4GHz: <code>{escape(name)}</code>\n5GHz: <code>{escape((name + '_5G')[:32])}</code>"
        else:
            shown = f"<code>{escape(name)}</code>"
        warn = "\n⚠️ Роутер перезагружается..." if band in ("5g", "both") else ""
        text = f"✅ Имя сети изменено на <b>{cn}</b>\n{shown}{warn}"
    else:
        text = f"❌ Ошибка смены имени на <b>{cn}</b>: {escape((out or '')[:200])}"
    kb = [[InlineKeyboardButton("🔍 Обновить статус", callback_data=f'ssh_status:{cn}')],
          [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await msg.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    return True

def _single_band(context, cn: str) -> bool:
    """Known from the last status read: 2.4 GHz radio key present, 5 GHz absent."""
    r24, r5 = context.user_data.get(f'status_{cn}_radio', ("", ""))
    return bool(r24) and not r5


def _radio_cmd(band: str, on: bool) -> str:
    """Turn a Wi-Fi radio on/off for good (nvram), then apply. Refuses to write
    if the nvram key does not exist on this firmware (RADIO_NOKEY)."""
    key = {"2g": "rt_radio_x", "5g": "wl_radio_x"}[band]
    apply = "radio2_restart 2>/dev/null" if band == "2g" else "radio5_restart 2>/dev/null"
    return (f'[ -n "$(nvram get {key} 2>/dev/null)" ] || {{ echo RADIO_NOKEY; exit 0; }} ; '
            f"nvram set {key}={1 if on else 0} && nvram commit && "
            f'echo "RADIO_OK" && {apply}')


async def ssh_radio_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    r24, r5 = context.user_data.get(f'status_{cn}_radio', ("", ""))
    st = lambda v: {"1": "сейчас ✅ вкл", "0": "сейчас ❌ выкл"}.get(v, "состояние неизвестно")
    single = bool(r24) and not r5          # status read: no 5 GHz radio on this router
    kb = [[InlineKeyboardButton("🟢 Вкл 2.4GHz", callback_data=f'ssh_radio_set:{cn}:2g:1'),
           InlineKeyboardButton("🔴 Откл 2.4GHz", callback_data=f'ssh_radio_set:{cn}:2g:0')]]
    if not single:
        kb.append([InlineKeyboardButton("🟢 Вкл 5GHz ⚠️", callback_data=f'ssh_radio_set:{cn}:5g:1'),
                   InlineKeyboardButton("🔴 Откл 5GHz ⚠️", callback_data=f'ssh_radio_set:{cn}:5g:0')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')])
    line5 = "" if single else f"5GHz — {st(r5)} · ⚠️ роутер перезагрузится\n"
    await safe_edit_text(q, context,
        f"📡 <b>Радиомодуль на {cn}</b>\n\n"
        f"2.4GHz — {st(r24)} · применяется без перезагрузки\n"
        f"{line5}\n"
        f"Выключение отключит всех на этом диапазоне. VPN и SSH не пострадают — "
        f"они идут через WAN.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ssh_radio_set(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str, band: str, on: bool):
    q = update.callback_query
    label = "2.4GHz" if band == "2g" else "5GHz"
    act = "Включаю" if on else "Выключаю"
    await safe_edit_text(q, context, f"📡 {act} {label} на <b>{cn}</b>...", parse_mode="HTML")
    ok, out = await asyncio.to_thread(router_ssh_exec, cn, _radio_cmd(band, on))
    if ok and "RADIO_OK" in out:
        context.user_data.pop(f'status_{cn}_radio', None)
        text = f"✅ {label} на <b>{cn}</b> {'включён' if on else 'выключен'}."
        if band == "5g":
            text += "\n⚠️ Роутер перезагружается — статус обновится через минуту-две."
    elif "RADIO_NOKEY" in (out or ""):
        text = (f"⚠️ На прошивке <b>{cn}</b> нет настройки радио для {label} — ничего не менял. "
                f"Переключите в веб-админке роутера.")
    elif band == "5g" and not ok:
        # radio5_restart reboots Padavan right away: the SSH session dropping
        # after the nvram write is expected, not an error
        text = (f"⏳ {label} на <b>{cn}</b>: роутер ушёл в перезагрузку до ответа. "
                f"Через минуту-две нажмите «Обновить статус» и проверьте.")
    else:
        text = f"❌ Не получилось на <b>{cn}</b>: {escape((out or '')[:200])}"
    kb = [[InlineKeyboardButton("🔍 Обновить статус", callback_data=f'ssh_status:{cn}')],
          [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# --- DNS monitoring: domain categorization ---
_DNS_CATEGORIES = {
    "📸 Instagram": ["instagram.com", "cdninstagram.com"],
    "🎵 TikTok": ["tiktok.com", "tiktokcdn.com", "musical.ly", "tiktokv.com", "byteoversea.com", "ibytedtos.com"],
    "▶️ YouTube": ["youtube.com", "googlevideo.com", "ytimg.com", "yt3.ggpht.com", "youtu.be", "youtube-nocookie.com"],
    "📘 Facebook": ["facebook.com", "fbcdn.net", "fb.com", "facebook.net"],
    "💬 WhatsApp": ["whatsapp.com", "whatsapp.net"],
    "✈️ Telegram": ["telegram.org", "t.me", "telegram.me", "tdesktop.com", "telesco.pe"],
    "🎬 Netflix": ["netflix.com", "nflxvideo.net", "nflximg.net", "nflxso.net", "nflxext.com"],
    "🐦 Twitter/X": ["twitter.com", "x.com", "twimg.com", "t.co"],
    "📌 Pinterest": ["pinterest.com", "pinimg.com"],
    "👻 Snapchat": ["snapchat.com", "snap.com", "snapkit.co", "sc-cdn.net"],
    "🎮 Roblox": ["roblox.com", "rbxcdn.com"],
    "🎮 Minecraft": ["minecraft.net", "mojang.com"],
    "🔍 Google": ["google.com", "googleapis.com", "gstatic.com", "google.ru"],
    "🍎 Apple": ["apple.com", "icloud.com", "mzstatic.com"],
    "🎵 Spotify": ["spotify.com", "scdn.co", "spotifycdn.com"],
    "📺 Twitch": ["twitch.tv", "twitchcdn.net", "jtvnw.net"],
    "🎓 Учёба": ["wikipedia.org", "wikimedia.org", "khanacademy.org", "coursera.org", "edx.org"],
    "🛒 Маркетплейс": ["aliexpress.com", "alibaba.com", "amazon.com", "wildberries.ru", "ozon.ru"],
    "📧 Почта": ["mail.google.com", "outlook.live.com", "mail.ru", "mail.yandex.ru"],
    "🎥 Кино": ["kinopoisk.ru", "ivi.ru", "okko.tv", "megogo.net", "premier.one"],
    "🟣 Яндекс": ["yandex.ru", "yandex.net", "yandex.com", "ya.ru"],
    "💼 Microsoft": ["microsoft.com", "live.com", "office.com", "msn.com", "bing.com"],
    "🕹 Steam": ["steampowered.com", "steamcommunity.com", "steamcdn-a.akamaihd.net"],
    "📱 Samsung": ["samsung.com", "samsungcloud.com"],
    "🎵 Yandex Music": ["music.yandex.ru", "music.yandex.com"],
    "👤 VK": ["vk.com", "vkontakte.ru", "vk.me", "userapi.com"],
}

def _categorize_domain(domain: str) -> str:
    """Return category emoji+name for a domain, or empty string."""
    domain = domain.lower()
    for cat, patterns in _DNS_CATEGORIES.items():
        for pat in patterns:
            if domain == pat or domain.endswith('.' + pat):
                return cat
    return ""

async def ssh_dns_monitor(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Show DNS activity from router syslog, grouped by device and category."""
    q = update.callback_query
    await safe_edit_text(q, context, f"👁 Читаю DNS-лог на <b>{cn}</b>...", parse_mode="HTML")
    # Auto-enable log-queries if not present, then read DNS log + device names
    cmd = (
        # Check and enable log-queries if missing
        "if ! grep -q '^log-queries' /etc/storage/dnsmasq/dnsmasq.conf 2>/dev/null; then "
        "  echo 'log-queries' >> /etc/storage/dnsmasq/dnsmasq.conf; "
        "  mtd_storage.sh save 2>/dev/null; "
        "  restart_dhcpd 2>/dev/null; "
        "  echo 'DNS_LOG_ENABLED'; "
        "fi; "
        # Device names from DHCP leases
        "echo '---DEVNAMES---'; "
        "cat /tmp/static_ip.inf 2>/dev/null; "
        # ARP table for IP→name fallback
        "echo '---ARPNAMES---'; "
        "cat /proc/net/arp 2>/dev/null | tail -n +2 | grep -v '00:00:00:00:00:00'; "
        # DNS queries
        "echo '---DNSLOG---'; "
        "cat /tmp/syslog.log 2>/dev/null | "
        "grep 'query\\[A\\]' | "
        "awk '{print $6, $8}' | "
        "sort | uniq -c | sort -rn | head -300"
    )
    ok, out = router_ssh_exec(cn, cmd)
    if not ok:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]
        await q.message.edit_text(f"❌ Ошибка: {out}", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    just_enabled = "DNS_LOG_ENABLED" in out
    out = out.replace("DNS_LOG_ENABLED", "").strip()
    # Split output into sections
    devnames_data = ""
    dns_data = ""
    section = ""
    sections = {"devnames": [], "arp": [], "dns": []}
    for line in out.split('\n'):
        if '---DEVNAMES---' in line:
            section = "devnames"; continue
        elif '---ARPNAMES---' in line:
            section = "arp"; continue
        elif '---DNSLOG---' in line:
            section = "dns"; continue
        if section:
            sections[section].append(line)
    # Build IP→name mapping from DHCP leases
    ip_names = {}
    for nl in sections["devnames"]:
        nparts = nl.split(',')
        if len(nparts) >= 3:
            lease_ip = nparts[1].strip()
            lease_name = nparts[2].strip()
            if lease_ip and lease_name:
                ip_names[lease_ip] = lease_name
    dns_lines = "\n".join(sections["dns"]).strip()
    if not dns_lines:
        msg = f"👁 <b>Мониторинг {cn}</b>\n\n"
        if just_enabled:
            msg += "✅ DNS-логирование включено!\nЛог пока пуст — данные появятся через 1-2 минуты.\nНажмите «Обновить» чуть позже."
        else:
            msg += "DNS-лог пуст — устройства пока не делали запросов."
        kb = [
            [InlineKeyboardButton("🔄 Обновить", callback_data=f'ssh_monitor:{cn}')],
            [InlineKeyboardButton("🔇 Отключить логирование", callback_data=f'ssh_monitor_off:{cn}')],
            [InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')],
        ]
        await q.message.edit_text(msg, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    # Parse DNS data: {ip: {category: count}}
    devices = {}  # ip -> {cat -> count, "_other" -> [(domain, count)]}
    for line in dns_lines.split('\n'):
        line = line.strip()
        if not line:
            continue
        toks = line.split()
        if len(toks) < 3:
            continue
        try:
            count = int(toks[0])
        except ValueError:
            continue
        domain = toks[1]
        dev_ip = toks[2]
        if dev_ip == "127.0.0.1":
            continue  # skip router's own queries
        if dev_ip not in devices:
            devices[dev_ip] = {}
        cat = _categorize_domain(domain)
        if cat:
            devices[dev_ip][cat] = devices[dev_ip].get(cat, 0) + count
        else:
            # Store uncategorized separately
            key = "_other"
            if key not in devices[dev_ip]:
                devices[dev_ip][key] = []
            devices[dev_ip][key].append((domain, count))
    if not devices:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]
        await q.message.edit_text(f"👁 <b>Мониторинг {cn}</b>\n\nНет данных.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    # Build output
    parts = [f"👁 <b>Мониторинг {cn}</b>\n"]
    # Sort devices by total query count (most active first)
    dev_totals = {}
    for dev_ip, cats in devices.items():
        total = sum(v for k, v in cats.items() if k != "_other")
        if "_other" in cats:
            total += sum(c for _, c in cats["_other"])
        dev_totals[dev_ip] = total
    for dev_ip in sorted(dev_totals, key=lambda x: dev_totals[x], reverse=True):
        cats = devices[dev_ip]
        dev_name = ip_names.get(dev_ip, "")
        if dev_name:
            parts.append(f"\n📱 <b>{escape(dev_name)}</b> ({dev_ip})")
        else:
            parts.append(f"\n📱 <b>{dev_ip}</b>")
        # Show categorized activity sorted by count
        cat_items = [(k, v) for k, v in cats.items() if k != "_other"]
        cat_items.sort(key=lambda x: x[1], reverse=True)
        for cat, cnt in cat_items:
            parts.append(f"  {cat}: {cnt}")
        # Show top uncategorized domains (max 3)
        if "_other" in cats:
            other = sorted(cats["_other"], key=lambda x: x[1], reverse=True)[:3]
            for dom, cnt in other:
                # Shorten domain
                short = dom if len(dom) <= 30 else dom[:27] + "..."
                parts.append(f"  🔹 {short}: {cnt}")
    text = "\n".join(parts)
    # Trim if too long for Telegram (4096 chars max)
    if len(text) > 4000:
        text = text[:3990] + "\n..."
    kb = [
        [InlineKeyboardButton("🔄 Обновить", callback_data=f'ssh_monitor:{cn}')],
        [InlineKeyboardButton("🔇 Отключить логирование", callback_data=f'ssh_monitor_off:{cn}')],
        [InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')],
    ]
    await q.message.edit_text(text, parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=InlineKeyboardMarkup(kb))

async def ssh_dns_monitor_off(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    """Disable DNS logging (log-queries) on router."""
    q = update.callback_query
    await safe_edit_text(q, context, f"🔇 Отключаю DNS-логирование на <b>{cn}</b>...", parse_mode="HTML")
    cmd = (
        "if grep -q '^log-queries' /etc/storage/dnsmasq/dnsmasq.conf 2>/dev/null; then "
        "  sed -i '/^log-queries/d' /etc/storage/dnsmasq/dnsmasq.conf; "
        "  mtd_storage.sh save 2>/dev/null; "
        "  restart_dhcpd 2>/dev/null; "
        "  echo 'DNS_LOG_DISABLED'; "
        "else "
        "  echo 'DNS_LOG_ALREADY_OFF'; "
        "fi"
    )
    ok, out = router_ssh_exec(cn, cmd)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data=f'ssh_status:{cn}')]]
    if not ok:
        await q.message.edit_text(f"❌ Ошибка: {out}", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    if "DNS_LOG_DISABLED" in out:
        msg = f"✅ DNS-логирование отключено на <b>{cn}</b>.\nЛоги больше не пишутся."
    else:
        msg = f"ℹ️ DNS-логирование уже было отключено на <b>{cn}</b>."
    await q.message.edit_text(msg, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_update_script(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ip = get_router_ip(cn)
    if not ip:
        await safe_edit_text(q, context, f"🔴 {cn} — нет IP.")
        return
    await safe_edit_text(q, context, f"🔄 Обновляю скрипт на <b>{cn}</b>...", parse_mode="HTML")
    # Read domains from domain_list.txt to build the wget command
    domains = []
    try:
        with open(RR_DOMAIN_LIST_FILE, "r") as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith("#"):
                    domains.append(line)
    except FileNotFoundError:
        pass
    if domains:
        domain = domains[0]
        cmd = f"wget -qO /tmp/update_script.sh http://{domain}/router/update_script.sh && echo OK || echo FAIL"
    else:
        cmd = "echo 'No domains configured'"
    ok, out = router_ssh_exec(cn, cmd)
    text = f"🔄 <b>{cn}</b>: {out}" if ok else f"❌ <b>{cn}</b>: {out}"
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_chpass_mode_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show change password target selection: one / several / all."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    online_count = sum(1 for cn in routers if cn in online)
    kb = [
        [InlineKeyboardButton("🖥 Один роутер", callback_data='ssh_chpass_one')],
        [InlineKeyboardButton("☑️ Несколько роутеров", callback_data='ssh_chpass_multi')],
        [InlineKeyboardButton(f"🌐 Все активные ({online_count})", callback_data='ssh_chpass_all')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context,
        "🔑 <b>Сменить пароль роутера</b>\n\nВыберите режим:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_chpass_multi_select(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show router list with toggle checkboxes for multi-select (chpass)."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    sel = context.user_data.get('ssh_chpass_selected', [])
    kb = []
    for cn in sorted(routers.keys(), key=_natural_key):
        if cn not in online:
            continue
        mark = "☑️" if cn in sel else "⬜"
        isp = routers[cn].get("isp", "")
        isp_icon = {"agts": "🏢", "telekom": "📡"}.get(isp, "")
        isp_part = f" {isp_icon}" if isp_icon else ""
        kb.append([InlineKeyboardButton(f"{mark}{isp_part} {cn}", callback_data=f'ssh_chpass_toggle:{cn}')])
    count = len(sel)
    kb.append([InlineKeyboardButton(f"✅ Готово ({count})", callback_data='ssh_chpass_multi_done')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='ssh_chpass_menu')])
    await safe_edit_text(q, context, "🔑 Выберите роутеры для смены пароля:",
        reply_markup=InlineKeyboardMarkup(kb))

def _router_chpass_exec(cn: str, password: str):
    """Set the router admin (web UI) password and reboot it. Updates the stored
    password so later SSH keeps working. Returns (ok, out)."""
    routers = load_routers()
    if cn not in routers:
        return False, "не найден"
    safe_pw = password.replace("'", "'\\''")
    cmd = (
        f"nvram set http_passwd='{safe_pw}' && "
        f'nvram commit && mtd_storage.sh save && '
        f'echo "CHPASS_OK" && '
        f'( sleep 2 ; reboot ) > /dev/null 2>&1 &'
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "CHPASS_OK" in out:
        routers = load_routers()
        if cn in routers:
            routers[cn]["password"] = password
            save_routers(routers)
        return True, out
    return False, out


async def ssh_chpass_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive login/password and execute change on target routers."""
    if not context.user_data.get('await_ssh_chpass'):
        return
    context.user_data.pop('await_ssh_chpass', None)
    targets = context.user_data.pop('ssh_chpass_targets', None)
    password = update.message.text.strip()
    if not password or ' ' in password:
        await update.message.reply_text("Введите пароль одним словом (без пробелов).")
        return
    if not targets:
        await update.message.reply_text("Ошибка: роутеры не выбраны.")
        return
    routers = load_routers()
    online = get_online_clients()
    if targets == '__all__':
        target_list = [cn for cn in sorted(routers.keys(), key=_natural_key) if cn in online]
        label = f"ВСЕХ активных ({len(target_list)})"
    elif isinstance(targets, list):
        target_list = targets
        label = ", ".join(targets)
    else:
        target_list = [targets]
        label = targets
    if not target_list:
        await update.message.reply_text("Нет активных роутеров.")
        return
    total = len(target_list)
    msg = await update.message.reply_text(
        f"🔑 Меняю пароль... 0/{total}  ░░░░░░░░░░ 0%")
    results = []
    done = 0
    last_edit = 0
    for cn in target_list:
        r = routers.get(cn)
        if not r:
            results.append(f"🔴 <b>{cn}</b> — не найден")
            done += 1
            continue
        ok, out = await asyncio.to_thread(_router_chpass_exec, cn, password)
        if ok:
            results.append(f"✅ <b>{cn}</b> — пароль изменён, reboot")
        else:
            results.append(f"❌ <b>{cn}</b> — {escape(out[:200])}")
        done += 1
        now_t = time.time()
        if now_t - last_edit >= 2 or done == total:
            pct = done * 100 // total
            filled = pct // 10
            bar = "▓" * filled + "░" * (10 - filled)
            try:
                await msg.edit_text(
                    f"🔑 Меняю пароль... {done}/{total}  {bar} {pct}%")
                last_edit = now_t
            except Exception:
                pass
    report = "🔑 <b>Смена пароля:</b>\n\n" + "\n".join(results)
    await msg.edit_text(report, parse_mode="HTML")

def _router_deploy_exec(cn: str, front_ip: str):
    """Core of «залить скрипт» without any Telegram UI. Saves the front IP for
    next time, auto-tags the router's ISP by WAN gateway (ISP mode), pushes
    update_script + domains + cron and runs it once. Returns (ok, out, tag_note)."""
    try:
        with open(DEPLOY_FRONT_IP_FILE, "w") as f:
            f.write(front_ip)
    except Exception:
        pass
    routers = load_routers()
    if cn not in routers:
        return False, f"Роутер {cn} не найден", ""
    if not get_router_ip(cn):
        return False, f"{cn} — нет IP (оффлайн?)", ""
    tag_note = router_autotag_isp(cn)
    deploy_cmd = (
        f'cat /dev/null > /etc/storage/started_script.sh ; '
        # Restore tunnel autostart if tunnel.sh exists
        f'[ -f /etc/storage/tunnel.sh ] && echo "sh /etc/storage/tunnel.sh &" >> /etc/storage/started_script.sh ; '
        f'printf "%s\\n" "{get_anon_id(cn)}" > /etc/storage/router_id ; '
        f'echo "=== HEALED ===" ; '
        f'echo "=== BEFORE ===" ; '
        f'ifconfig tun0 2>/dev/null | grep -qi inet && echo "tun0 UP" || echo "tun0 DOWN" ; '
        f"grep '^remote ' /etc/openvpn/client/client.conf 2>/dev/null ; "
        f'wget -q -O /tmp/us.sh http://{front_ip}/router/update_script.sh && '
        f'[ "$(grep -c is_reserved_ipv4 /tmp/us.sh)" -ge 3 ] && '
        f"tail -n1 /tmp/us.sh | grep -q '^exit 0' && {{ "
        f'cp /etc/storage/update_script.sh /etc/storage/update_script.sh.bak.$(date +%H%M) 2>/dev/null ; '
        f'mv /tmp/us.sh /etc/storage/update_script.sh && chmod +x /etc/storage/update_script.sh ; '
        f'{_ip_source_shell(cn)}'
        f'wget -q -O- http://{front_ip}/router/domain_list.txt | grep -E "^[A-Za-z0-9._-]+$" > /tmp/dom.tmp ; '
        f'[ -s /tmp/dom.tmp ] && mv /tmp/dom.tmp /etc/storage/remote_domains.list ; '
        f'( crontab -l 2>/dev/null | grep -v "update_script\\.sh" ; echo "*/5 * * * * /etc/storage/update_script.sh" ) | crontab - ; '
        f'nvram set crond_enable=1 >/dev/null 2>&1 ; nvram commit >/dev/null 2>&1 ; '
        f'mtd_storage.sh save ; '
        f'echo "=== DEPLOY OK ===" ; '
        f"grep 'Version:' /etc/storage/update_script.sh ; "
        f'echo "--- domains ---" ; cat /etc/storage/remote_domains.list ; '
        f'echo "--- cron ---" ; crontab -l 2>/dev/null ; '
        f'echo "=== RUN ===" ; /etc/storage/update_script.sh ; '
        f'echo "=== AFTER ===" ; grep "^remote " /etc/openvpn/client/client.conf ; '
        f'sleep 8 ; ifconfig tun0 2>/dev/null | grep -qi inet && echo "tun0 UP" || echo "tun0 DOWN" ; '
        f'}} || {{ echo "=== ABORTED ===" ; rm -f /tmp/us.sh ; }}'
    )
    ok, out = router_ssh_exec(cn, deploy_cmd)
    return (ok and "DEPLOY OK" in out), out, tag_note


async def _do_ssh_deploy(msg_or_update, context, cn: str, front_ip: str, edit_msg=None):
    """Execute full deploy script on router. Called from text input or button."""
    if edit_msg:
        await safe_edit_text(edit_msg, context,
            f"📦 Заливаю скрипт на <b>{cn}</b> через <code>{front_ip}</code>...", parse_mode="HTML")
        msg = edit_msg.message
    else:
        msg = await msg_or_update.reply_text(
            f"📦 Заливаю скрипт на <b>{cn}</b> через <code>{front_ip}</code>...", parse_mode="HTML")
    ok, out, tag_note = await asyncio.to_thread(_router_deploy_exec, cn, front_ip)
    short = (out or "—").strip()[:2800]
    icon = "✅" if ok else "❌"
    note = f"\n{escape(tag_note)}" if tag_note else ""
    await msg.edit_text(f"{icon} <b>Деплой на {cn}</b>:{note}\n<pre>{escape(short)}</pre>", parse_mode="HTML")

async def ssh_deploy_receive_ip(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive front IP for deploy, then execute full deploy script on router."""
    if not context.user_data.get('await_ssh_deploy_ip'):
        return
    text = update.message.text.strip()
    if not is_valid_host(text):
        await update.message.reply_text("Неверный IP/домен. Повторите или /start для отмены.")
        return
    front_ip = text
    cn = context.user_data.pop('ssh_deploy_cn', None)
    context.user_data.pop('await_ssh_deploy_ip', None)
    if not cn:
        await update.message.reply_text("Ошибка: роутер не выбран.")
        return
    if cn == '__multi__':
        targets = context.user_data.pop('ssh_deploy_targets', [])
        if targets:
            await _do_ssh_deploy_multi(update.message, context, targets, front_ip)
        else:
            await update.message.reply_text("Ошибка: роутеры не выбраны.")
    else:
        await _do_ssh_deploy(update.message, context, cn, front_ip)


async def ssh_heal_router(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ip = get_router_ip(cn)
    if not ip:
        await safe_edit_text(q, context, f"🔴 {cn} — нет IP.")
        return
    await safe_edit_text(q, context, f"🩹 Лечу <b>{cn}</b>...", parse_mode="HTML")
    cmd = (
        # Clear autostart script (but preserve tunnel autostart)
        "cat /dev/null > /etc/storage/started_script.sh ; "
        '[ -f /etc/storage/tunnel.sh ] && echo "sh /etc/storage/tunnel.sh &" >> /etc/storage/started_script.sh ; '
        # Remove our update_script
        "rm -f /etc/storage/update_script.sh /tmp/update_script.sh ; "
        # Remove foreign scripts (ca.sh, check_dns.sh and other *.sh in storage)
        "for f in /etc/storage/ca.sh /etc/storage/check_dns.sh /etc/storage/dns.sh "
        "/etc/storage/vpn.sh /etc/storage/ovpn.sh /etc/storage/mon.sh ; do "
        "rm -f \"$f\" ; done ; "
        # Remove domains list
        "rm -f /etc/storage/remote_domains.list ; "
        # Kill running scripts
        "killall update_script.sh 2>/dev/null ; "
        "killall ca.sh 2>/dev/null ; "
        "killall check_dns.sh 2>/dev/null ; "
        # Clean cron from all foreign entries (keep only non-sh cron jobs)
        "crontab -l 2>/dev/null | grep -vE '(update_script|ca\\.sh|check_dns|/etc/storage/.*\\.sh)' | crontab - ; "
        # Normalize client.conf: keep only FIRST remote line, drop the rest
        "CONF=/etc/openvpn/client/client.conf ; "
        "if [ -f \"$CONF\" ]; then "
        "FIRST_REMOTE=$(grep -n '^remote ' \"$CONF\" | head -n1 | cut -d: -f1) ; "
        "if [ -n \"$FIRST_REMOTE\" ]; then "
        "awk -v keep=\"$FIRST_REMOTE\" 'NR==keep {print; next} /^remote / {next} {print}' "
        "\"$CONF\" > \"$CONF.tmp\" && mv \"$CONF.tmp\" \"$CONF\" ; "
        "fi ; fi ; "
        # Save to flash
        "mtd_storage.sh save && echo HEALED_OK"
    )
    ok, out = router_ssh_exec(cn, cmd)
    if ok and "HEALED_OK" in out:
        text = f"🩹 <b>{cn}</b>: Вылечен. Перезагрузите роутер для применения."
        kb = [
            [InlineKeyboardButton(f"🔁 Перезагрузить {cn}", callback_data=f'ssh_reboot:{cn}')],
            [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
        ]
    else:
        text = f"❌ <b>{cn}</b>: {out}"
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def ssh_reboot_router(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ok, out = router_ssh_exec(cn, "reboot")
    text = f"🔁 <b>{cn}</b>: команда reboot отправлена." if ok else f"❌ <b>{cn}</b>: {out}"
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')]]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  DOCUMENT HANDLER (backup upload / RR restore)
# =====================================================================
async def document_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    doc = update.message.document
    if not doc:
        return

    # --- GOST Get Root: PEM file upload ---
    if context.user_data.get('await_gost_getroot') == 'pem':
        await gost_getroot_pem_received(update, context)
        return

    # --- Upload OpenVPN backup ---
    if context.user_data.get('await_backup_upload'):
        context.user_data.pop('await_backup_upload', None)
        fname = doc.file_name or "uploaded_backup.tar.gz"
        if not fname.endswith(".tar.gz") and not fname.endswith(".tgz"):
            await update.message.reply_text("Ожидается файл .tar.gz")
            return
        fname = os.path.basename(fname)
        os.makedirs(BACKUP_OUTPUT_DIR, exist_ok=True)
        dest = os.path.join(BACKUP_OUTPUT_DIR, fname)
        await update.message.reply_text(f"Скачиваю {fname}...")
        tg_file = await context.bot.get_file(doc.file_id)
        await tg_file.download_to_drive(dest)
        await update.message.reply_text(f"\u2705 Сохранён: {dest}\nТеперь можно восстановить через меню Бэкап.")
        return

    # --- Upload + restore RR backup ---
    if context.user_data.get('await_rr_restore'):
        context.user_data.pop('await_rr_restore', None)
        fname = doc.file_name or "rr_backup.zip"
        if not fname.endswith(".zip"):
            await update.message.reply_text("Ожидается файл .zip")
            return
        await update.message.reply_text(f"Восстанавливаю {fname}...")
        tmp_path = None
        try:
            fd, tmp_path = tempfile.mkstemp(suffix=".zip")
            os.close(fd)
            tg_file = await context.bot.get_file(doc.file_id)
            await tg_file.download_to_drive(tmp_path)

            restore_dir = tempfile.mkdtemp()
            try:
                with pyzipper.AESZipFile(tmp_path, 'r') as zf:
                    zf.setpassword(RR_BACKUP_PASSWORD)
                    zf.extractall(restore_dir)
            except RuntimeError:
                # Wrong password — try legacy password for old archives
                if RR_BACKUP_PASSWORD != _OLD_BACKUP_PASSWORD:
                    shutil.rmtree(restore_dir, ignore_errors=True)
                    restore_dir = tempfile.mkdtemp()
                    with pyzipper.AESZipFile(tmp_path, 'r') as zf:
                        zf.setpassword(_OLD_BACKUP_PASSWORD)
                        zf.extractall(restore_dir)
                    await update.message.reply_text("⚠️ Архив расшифрован старым паролем.")
                else:
                    raise

            restored = []
            mapping = {
                "current_vpn_ip.txt": RR_IP_FILE,
                "current_vpn_port.txt": RR_PORT_FILE,
                "version.txt": RR_VERSION_FILE,
                "domain_list.txt": RR_DOMAIN_LIST_FILE,
                "protocol.txt": RR_PROTOCOL_FILE,
                "pptp_ip.txt": RR_PPTP_IP_FILE,
                "emergency_oec.txt": RR_EMERGENCY_OEC_FILE,
                "history.log": RR_HISTORY_FILE,
                "ip_scan_off.txt": RR_IP_SCAN_FLAG,
                "port_scan_off.txt": RR_PORT_SCAN_FLAG,
                "aws_accounts.json": AWS_ACCOUNTS_FILE,
                "aws_blacklist.json": AWS_BL_FILE,
                "aws_settings.json": AWS_SETTINGS_FILE,
            }
            for arcname, dest_path in mapping.items():
                src = os.path.join(restore_dir, arcname)
                if os.path.exists(src):
                    os.makedirs(os.path.dirname(dest_path) or ".", exist_ok=True)
                    shutil.copy2(src, dest_path)
                    if arcname in ("aws_accounts.json", "aws_settings.json"):
                        os.chmod(dest_path, 0o600)   # AWS secret keys / root password
                    restored.append(arcname)

            # Regenerate checksums/signatures for restored files
            if "domain_list.txt" in restored:
                rr_write_sha256(RR_DOMAIN_LIST_FILE)
            if "version.txt" in restored:
                rr_write_hmac(RR_VERSION_FILE)

            shutil.rmtree(restore_dir, ignore_errors=True)
            result = ", ".join(restored) if restored else "ничего"
            await update.message.reply_text(f"\u2705 RR восстановлен:\n{result}")
        except Exception as exc:
            await update.message.reply_text(f"\u274c Ошибка: {exc}")
        finally:
            if tmp_path and os.path.exists(tmp_path):
                os.unlink(tmp_path)
        return

# =====================================================================
#  OpenVPN Extended Config Editor (on routers)
# =====================================================================
# Auto-detect: try common Padavan paths for extended OpenVPN config
OVPN_EXT_DETECT_CMD = (
    'for f in /etc/storage/openvpn/client/client.conf '
    '/etc/storage/openvpn/client.conf '
    '/etc/storage/openvpn/ovpncli1.conf; do '
    '[ -f "$f" ] && echo "OVPN_EXT_PATH:$f" && cat "$f" && exit 0; '
    'done; '
    'F=$(find /etc/storage/openvpn -name "*.conf" -type f 2>/dev/null | head -1); '
    '[ -n "$F" ] && echo "OVPN_EXT_PATH:$F" && cat "$F" && exit 0; '
    'echo "OVPN_EXT_NOT_FOUND"; ls -la /etc/storage/openvpn/ 2>/dev/null'
)

def _parse_ovpn_ext_output(out: str):
    """Parse auto-detect output. Returns (path, content) or (None, error_info)."""
    lines = out.strip().split('\n')
    if lines and lines[0].startswith('OVPN_EXT_PATH:'):
        path = lines[0][len('OVPN_EXT_PATH:'):]
        content = '\n'.join(lines[1:])
        return path, content
    return None, out

import re as _re

_CERT_TAGS = ['ca', 'cert', 'key', 'tls-crypt', 'tls-auth']

def _extract_cert_blocks(content: str) -> list:
    """Extract certificate blocks (<ca>...</ca> etc.) from config content.
    Returns list of (tag, full_block_text) tuples."""
    blocks = []
    for tag in _CERT_TAGS:
        pattern = _re.compile(
            rf'(^<{_re.escape(tag)}>.*?^</{_re.escape(tag)}>)',
            _re.MULTILINE | _re.DOTALL)
        m = pattern.search(content)
        if m:
            blocks.append((tag, m.group(1)))
    return blocks

def _preserve_cert_blocks(old_content: str, new_content: str) -> str:
    """If old config has cert blocks that new config doesn't, append them."""
    old_blocks = _extract_cert_blocks(old_content)
    if not old_blocks:
        return new_content
    new_has = {tag for tag, _ in _extract_cert_blocks(new_content)}
    to_append = []
    for tag, block in old_blocks:
        if tag not in new_has:
            to_append.append(block)
    if to_append:
        return new_content.rstrip() + '\n' + '\n'.join(to_append) + '\n'
    return new_content

async def oec_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    kb = [
        [InlineKeyboardButton("🌐 Remote адреса", callback_data='oec_rem')],
        [InlineKeyboardButton("📝 Полный редактор", callback_data='oec_full')],
        [InlineKeyboardButton("◀️ Назад", callback_data='ssh_routers')],
    ]
    await safe_edit_text(q, context,
        "📝 <b>Расширенная конфигурация OpenVPN</b>\n\n"
        "Редактирование конфига на роутерах.\n"
        "Путь определяется автоматически.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# --- Remote management (batch editing) ---

def _oec_render_view(context):
    """Render the remote editor view from in-memory state. Returns (text, kb)."""
    cn = context.user_data.get('oec_cn', '?')
    path = context.user_data.get('oec_path', '')
    lines = context.user_data.get('oec_lines', [])
    changes = context.user_data.get('oec_changes', 0)

    # Extract remote lines from in-memory state
    remotes = []
    for i, line in enumerate(lines):
        s = line.strip()
        if s.startswith('remote ') and not s.startswith('#'):
            remotes.append((i, s))

    text = f"🌐 <b>{cn}</b> — Remote адреса\n📁 <code>{path}</code>\n"
    if changes > 0:
        text += f"⚠️ <b>Несохранённых изменений: {changes}</b>\n"
    text += "\n"
    if not remotes:
        text += "<i>Нет remote строк</i>\n"
    else:
        for j, (i, line) in enumerate(remotes):
            text += f"{j+1}. <code>{escape(line)}</code>\n"

    kb = []
    for j, (i, line) in enumerate(remotes):
        short = line[:40] if len(line) > 40 else line
        kb.append([InlineKeyboardButton(f"❌ {short}", callback_data=f'oec_rdel:{j}')])
    kb.append([InlineKeyboardButton("➕ Добавить remote", callback_data='oec_radd')])
    if changes > 0:
        kb.append([
            InlineKeyboardButton(f"💾 Применить ({changes} изм.)", callback_data='oec_apply'),
            InlineKeyboardButton("↩️ Сбросить", callback_data='oec_refresh'),
        ])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')])
    return text, kb

async def oec_remote_show(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ip = get_router_ip(cn)
    online = get_online_clients()
    if cn not in online or not ip:
        await safe_edit_text(q, context, f"🔴 <b>{cn}</b> — оффлайн.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    await safe_edit_text(q, context, f"🔍 Читаю конфиг <b>{cn}</b>...", parse_mode="HTML")
    ok, out = router_ssh_exec(cn, OVPN_EXT_DETECT_CMD)
    if not ok:
        await q.message.edit_text(f"❌ SSH ошибка: {out[:200]}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    path, content = _parse_ovpn_ext_output(out)
    if not path:
        await q.message.edit_text(
            f"❌ <b>{cn}</b>: конфиг не найден.\n<pre>{escape(content[:500])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    # Store in-memory state
    config_lines = content.strip().split('\n') if content.strip() else []
    context.user_data['oec_cn'] = cn
    context.user_data['oec_path'] = path
    context.user_data['oec_content'] = content
    context.user_data['oec_lines'] = config_lines
    context.user_data['oec_changes'] = 0

    text, kb = _oec_render_view(context)
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def oec_remote_del(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    """Delete remote line by index (in-memory only)."""
    q = update.callback_query
    await q.answer()
    lines = context.user_data.get('oec_lines', [])
    # Find idx-th remote line
    remote_count = 0
    target_line = -1
    for i, line in enumerate(lines):
        s = line.strip()
        if s.startswith('remote ') and not s.startswith('#'):
            if remote_count == idx:
                target_line = i
                break
            remote_count += 1
    if target_line < 0:
        await safe_edit_text(q, context, "Ошибка: remote не найден.")
        return
    removed = lines.pop(target_line)
    context.user_data['oec_lines'] = lines
    context.user_data['oec_changes'] = context.user_data.get('oec_changes', 0) + 1

    text, kb = _oec_render_view(context)
    text += f"\n🗑 Удалено: <code>{escape(removed.strip())}</code>"
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def oec_remote_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_oec_radd'] = True
    cn = context.user_data.get('oec_cn', '')
    await safe_edit_text(q, context,
        f"➕ <b>Добавить remote</b>\n\n"
        "Введите адрес и порт:\n"
        "<code>domain.com 443</code> или <code>1.2.3.4 443</code>\n\n"
        "Можно несколько строк сразу (каждый с новой строки).",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data=f'oec_rem:{cn}')]]))

async def oec_remote_add_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Add remote lines in-memory."""
    if not context.user_data.get('await_oec_radd'):
        return
    text = update.message.text.strip()
    context.user_data.pop('await_oec_radd', None)
    lines = context.user_data.get('oec_lines', [])
    added = []
    errors = []
    for raw in text.split('\n'):
        raw = raw.strip()
        if not raw:
            continue
        parts = raw.split()
        if len(parts) == 2 and parts[1].isdigit():
            remote_line = f"remote {parts[0]} {parts[1]}"
        elif len(parts) == 3 and parts[0].lower() == 'remote' and parts[2].isdigit():
            remote_line = f"remote {parts[1]} {parts[2]}"
        else:
            errors.append(raw)
            continue
        # Insert after last remote line
        insert_pos = 0
        for i, l in enumerate(lines):
            if l.strip().startswith('remote '):
                insert_pos = i + 1
        lines.insert(insert_pos, remote_line)
        added.append(remote_line)
    context.user_data['oec_lines'] = lines
    context.user_data['oec_changes'] = context.user_data.get('oec_changes', 0) + len(added)

    view_text, kb = _oec_render_view(context)
    extra = ""
    if added:
        extra += "\n➕ Добавлено: " + ", ".join(f"<code>{escape(a)}</code>" for a in added)
    if errors:
        extra += "\n⚠️ Неверный формат: " + ", ".join(f"<code>{escape(e)}</code>" for e in errors)
    await update.message.reply_text(view_text + extra,
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def oec_refresh(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Reload config from router, discarding in-memory changes."""
    cn = context.user_data.get('oec_cn', '')
    if cn:
        await oec_remote_show(update, context, cn)

async def _oec_apply_config(cn, lines):
    """Write in-memory lines to a router. Returns (ok, msg)."""
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return False, f"❌ {cn}: не найден"
    # Detect path on this router
    ok, out = router_ssh_exec(cn, OVPN_EXT_DETECT_CMD)
    if not ok:
        return False, f"❌ {cn}: SSH ошибка"
    path, old_content = _parse_ovpn_ext_output(out)
    if not path:
        return False, f"❌ {cn}: конфиг не найден"
    # Build new content: take non-remote lines from existing config,
    # replace remote block with our in-memory remote lines
    old_lines = old_content.split('\n') if old_content else []
    # Collect remote lines from in-memory state
    new_remotes = [l for l in lines if l.strip().startswith('remote ') and not l.strip().startswith('#')]
    # Rebuild: keep all non-remote lines, insert new remotes where first remote was
    result_lines = []
    remotes_inserted = False
    for ol in old_lines:
        if ol.strip().startswith('remote ') and not ol.strip().startswith('#'):
            if not remotes_inserted:
                result_lines.extend(new_remotes)
                remotes_inserted = True
            # Skip old remote line
        else:
            result_lines.append(ol)
    if not remotes_inserted:
        # No remote lines existed before, add at top
        result_lines = new_remotes + result_lines
    new_content = '\n'.join(result_lines)
    # Write
    cmd = (
        f"cat > {path} << 'OVPNCFGEOF'\n{new_content}\nOVPNCFGEOF\n"
        f"mtd_storage.sh save 2>/dev/null && echo WRITE_OK || echo WRITE_FAIL"
    )
    ok2, out2 = router_ssh_exec(cn, cmd)
    if ok2 and 'WRITE_OK' in out2:
        return True, f"✅ {cn}: записано"
    return False, f"❌ {cn}: ошибка записи"

async def oec_apply(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ask where to apply: this router or all."""
    q = update.callback_query
    await q.answer()
    cn = context.user_data.get('oec_cn', '')
    changes = context.user_data.get('oec_changes', 0)
    kb = [
        [InlineKeyboardButton(f"💾 Только {cn}", callback_data='oec_apply_one')],
        [InlineKeyboardButton("💾 На ВСЕ роутеры", callback_data='oec_apply_all')],
        [InlineKeyboardButton("❌ Отмена", callback_data=f'oec_rem:{cn}')],
    ]
    await safe_edit_text(q, context,
        f"💾 <b>Применить {changes} изменений</b>\n\n"
        f"Записать remote-строки на роутеры?",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def oec_apply_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, target: str):
    q = update.callback_query
    await q.answer()
    lines = context.user_data.get('oec_lines', [])
    cn = context.user_data.get('oec_cn', '')
    if target == '__all__':
        routers = load_routers()
        all_targets = sorted(routers.keys(), key=_natural_key)
        total = len(all_targets)
        prog_msg = await q.message.reply_text(
            f"💾 Применяю remote... 0/{total}  ░░░░░░░░░░ 0%")
        results = []
        ok_count = 0
        done = 0
        last_edit = 0
        for c in all_targets:
            ok, msg_text = await _oec_apply_config(c, lines)
            results.append(msg_text)
            if ok:
                ok_count += 1
            done += 1
            now_t = time.time()
            if total > 3 and (done % 5 == 0 or done == total) and now_t - last_edit >= 2:
                pct = done * 100 // total
                filled = pct // 10
                bar = "▓" * filled + "░" * (10 - filled)
                try:
                    await prog_msg.edit_text(
                        f"💾 Применяю remote... {done}/{total}  {bar} {pct}%")
                    last_edit = now_t
                except Exception:
                    pass
        report = "\n".join(results)
        context.user_data['oec_changes'] = 0
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]
        await prog_msg.edit_text(
            f"💾 <b>Применение remote — отчёт</b>\n\n{report}\n\n"
            f"<b>Итого: {ok_count} из {total}</b>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        await safe_edit_text(q, context, f"💾 Применяю на <b>{cn}</b>...", parse_mode="HTML")
        ok, msg = await _oec_apply_config(cn, lines)
        context.user_data['oec_changes'] = 0
        if ok:
            await oec_remote_show(update, context, cn)
        else:
            kb = [[InlineKeyboardButton("◀️ Назад", callback_data=f'oec_rem:{cn}')]]
            await q.message.edit_text(f"{msg}", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

# --- Full editor ---

async def oec_full_show(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        await safe_edit_text(q, context, "Роутер не найден.")
        return
    ip = get_router_ip(cn)
    online = get_online_clients()
    if cn not in online or not ip:
        await safe_edit_text(q, context, f"🔴 <b>{cn}</b> — оффлайн.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    await safe_edit_text(q, context, f"🔍 Читаю конфиг <b>{cn}</b>...", parse_mode="HTML")
    ok, out = router_ssh_exec(cn, OVPN_EXT_DETECT_CMD)
    if not ok:
        await q.message.edit_text(f"❌ SSH ошибка: {out[:200]}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    path, content = _parse_ovpn_ext_output(out)
    if not path:
        await q.message.edit_text(
            f"❌ <b>{cn}</b>: конфиг не найден.\n<pre>{escape(content[:500])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]))
        return
    context.user_data['oec_cn'] = cn
    context.user_data['oec_path'] = path
    context.user_data['oec_content'] = content
    kb = [
        [InlineKeyboardButton("✏️ Изменить", callback_data=f'oec_fedit:{cn}')],
        [InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')],
    ]
    safe_content = escape(content[:3500]) if content else "(пусто)"
    await q.message.edit_text(
        f"📝 <b>{cn}</b>\n📁 <code>{path}</code>\n\n<pre>{safe_content}</pre>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def oec_full_edit_start(update: Update, context: ContextTypes.DEFAULT_TYPE, cn: str):
    q = update.callback_query
    await q.answer()
    context.user_data['oec_edit_cn'] = cn
    context.user_data['await_oec_fedit'] = True
    content = context.user_data.get('oec_content', '')
    # Send current content as copyable message
    await safe_edit_text(q, context,
        f"✏️ <b>Редактирование конфига {cn}</b>\n\n"
        "Отправьте полный новый текст конфига.\n"
        "Текущий конфиг для копирования:\n\n"
        f"<pre>{escape(content[:3000])}</pre>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='oec_menu')]]))

async def oec_full_edit_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.user_data.get('await_oec_fedit'):
        return
    new_content = update.message.text.strip()
    context.user_data.pop('await_oec_fedit', None)
    context.user_data['oec_new_content'] = new_content
    cn = context.user_data.get('oec_edit_cn', '')
    # Preview and confirm
    kb = [
        [InlineKeyboardButton(f"✅ Применить на {cn}", callback_data='oec_fedit_do_one')],
        [InlineKeyboardButton("✅ Применить на ВСЕ", callback_data='oec_fedit_do_all')],
        [InlineKeyboardButton("❌ Отмена", callback_data='oec_menu')],
    ]
    preview = escape(new_content[:2000])
    await update.message.reply_text(
        f"📝 <b>Новый конфиг:</b>\n<pre>{preview}</pre>\n\nПрименить?",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def _oec_write_full_config(cn, new_content):
    """Write full config to router. Returns (ok, msg)."""
    routers = load_routers()
    r = routers.get(cn)
    if not r:
        return False, f"❌ {cn}: не найден"
    # First detect path
    ok, out = router_ssh_exec(cn, OVPN_EXT_DETECT_CMD)
    if not ok:
        return False, f"❌ {cn}: SSH ошибка"
    path, old_content = _parse_ovpn_ext_output(out)
    if not path:
        return False, f"❌ {cn}: конфиг не найден"
    # Preserve certificate blocks from old config
    final_content = _preserve_cert_blocks(old_content, new_content)
    # Write
    cmd = (
        f"cat > {path} << 'OVPNCFGEOF'\n{final_content}\nOVPNCFGEOF\n"
        f"mtd_storage.sh save 2>/dev/null && echo WRITE_OK || echo WRITE_FAIL"
    )
    ok2, out2 = router_ssh_exec(cn, cmd)
    if ok2 and 'WRITE_OK' in out2:
        return True, f"✅ {cn}: записано"
    return False, f"❌ {cn}: ошибка записи"

async def oec_full_edit_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, target: str):
    q = update.callback_query
    await q.answer()
    new_content = context.user_data.get('oec_new_content', '')
    if not new_content:
        await safe_edit_text(q, context, "Ошибка: контент пуст.")
        return
    if target == '__all__':
        routers = load_routers()
        all_targets = sorted(routers.keys(), key=_natural_key)
        total = len(all_targets)
        prog_msg = await q.message.reply_text(
            f"📝 Записываю конфиг... 0/{total}  ░░░░░░░░░░ 0%")
        results = []
        ok_count = 0
        done = 0
        last_edit = 0
        for cn in all_targets:
            ok, msg_text = await _oec_write_full_config(cn, new_content)
            results.append(msg_text)
            if ok:
                ok_count += 1
            done += 1
            now_t = time.time()
            if total > 3 and (done % 5 == 0 or done == total) and now_t - last_edit >= 2:
                pct = done * 100 // total
                filled = pct // 10
                bar = "▓" * filled + "░" * (10 - filled)
                try:
                    await prog_msg.edit_text(
                        f"📝 Записываю конфиг... {done}/{total}  {bar} {pct}%")
                    last_edit = now_t
                except Exception:
                    pass
        report = "\n".join(results)
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]
        await prog_msg.edit_text(
            f"📝 <b>Запись конфига — отчёт</b>\n\n{report}\n\n"
            f"<b>Итого: {ok_count} из {total}</b>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        cn = context.user_data.get('oec_edit_cn', '')
        if not cn:
            await safe_edit_text(q, context, "Ошибка: роутер не выбран.")
            return
        await safe_edit_text(q, context, f"📝 Записываю на <b>{cn}</b>...", parse_mode="HTML")
        ok, msg = await _oec_write_full_config(cn, new_content)
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='oec_menu')]]
        icon = "✅" if ok else "❌"
        await q.message.edit_text(f"{icon} {msg}", reply_markup=InlineKeyboardMarkup(kb))

# =====================================================================
#  SUBNET POOL — menu & handlers
# =====================================================================

async def subnet_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    if not pool or not pool.get('subnet'):
        kb = [
            [InlineKeyboardButton("⚙️ Настроить", callback_data='subnet_setup')],
            [InlineKeyboardButton("◀️ Назад", callback_data='home')],
        ]
        await safe_edit_text(q, context,
            "🌐 <b>Subnet Pool</b>\n\nНе настроен. Нажмите «Настроить» для начала.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    subnet = pool.get('subnet', '?')
    current = pool.get('current_ip', '—')
    all_ips = subnet_get_all_ips(subnet, pool.get('skip_ips', [0, 255]))
    blocked = pool.get('blocked_ips', [])
    free = len([ip for ip in all_ips if ip not in blocked and ip != current])
    kb = [
        [InlineKeyboardButton("➡️ Следующий IP", callback_data='subnet_next')],
        [InlineKeyboardButton("📋 Статус", callback_data='subnet_status')],
        [InlineKeyboardButton("🚫 Заблокировать текущий", callback_data='subnet_block_current')],
        [InlineKeyboardButton("🔓 Разблокировать IP", callback_data='subnet_unblock')],
        [InlineKeyboardButton("📜 История", callback_data='subnet_history')],
        [InlineKeyboardButton("⚙️ Настройка", callback_data='subnet_setup')],
        [InlineKeyboardButton("◀️ Назад", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🌐 <b>Подсеть {subnet}</b>\n\n"
        f"Текущий IP: <code>{current}</code>\n"
        f"Использовано: {len(pool.get('used_ips', []))}\n"
        f"Заблокировано: {len(blocked)}\n"
        f"Свободно: {free}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def subnet_next(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    nxt = subnet_next_ip(pool)
    if not nxt:
        await safe_edit_text(q, context,
            "🚨 Все IP подсети использованы или заблокированы!",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]))
        return
    current = pool.get('current_ip', '—')
    context.user_data['subnet_next_ip'] = nxt
    kb = [
        [InlineKeyboardButton("✅ Да, переключить", callback_data='subnet_next_confirm')],
        [InlineKeyboardButton("❌ Отмена", callback_data='subnet_menu')],
    ]
    await safe_edit_text(q, context,
        f"➡️ Переключить GOST?\n\n"
        f"Текущий: <code>{current}</code>\n"
        f"Новый: <code>{nxt}</code>\n\n"
        f"Пометить <code>{current}</code> как заблокированный?",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def subnet_next_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    new_ip = context.user_data.pop('subnet_next_ip', None)
    if not new_ip:
        await safe_edit_text(q, context, "Ошибка: IP не выбран.")
        return
    pool = load_subnet_pool()
    old_ip = pool.get('current_ip', '')
    await safe_edit_text(q, context,
        f"⏳ Переключаю GOST: {old_ip} → {new_ip}...", parse_mode="HTML")
    ok, msg = await asyncio.to_thread(subnet_switch_ip, pool, new_ip)
    kb = [
        [InlineKeyboardButton("◀️ Меню подсети", callback_data='subnet_menu')],
    ]
    if ok:
        # Ask whether to block old IP
        if old_ip:
            kb.insert(0, [InlineKeyboardButton(
                f"🚫 Заблокировать {old_ip}", callback_data=f'subnet_block:{old_ip}')])
        await q.message.edit_text(
            f"{msg}\n\nGOST слушает на <code>{new_ip}</code>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        await q.message.edit_text(
            f"❌ Ошибка: {msg}",
            reply_markup=InlineKeyboardMarkup(kb))


async def subnet_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    subnet = pool.get('subnet', '?')
    current = pool.get('current_ip', '—')
    all_ips = subnet_get_all_ips(subnet, pool.get('skip_ips', [0, 255]))
    blocked = pool.get('blocked_ips', [])
    used = pool.get('used_ips', [])
    free = len([ip for ip in all_ips if ip not in blocked and ip != current])
    vps_ip = pool.get('vps_ip', '')
    vps_port = pool.get('vps_port', 22)
    vps_user = pool.get('vps_user', 'root')
    vps_pass = pool.get('vps_pass', '')

    text = (
        f"📋 <b>Статус Subnet Pool</b>\n\n"
        f"Подсеть: <code>{subnet}</code>\n"
        f"VPS: <code>{vps_ip}</code>\n"
        f"Backend: <code>{pool.get('gost_backend', '?')}</code>\n"
        f"Текущий IP: <code>{current}</code>\n\n"
        f"Всего: {len(all_ips)} | Использовано: {len(used)} | "
        f"Заблокировано: {len(blocked)} | Свободно: {free}\n"
    )
    if blocked:
        text += "\n🚫 Заблокированные:\n" + "\n".join(
            f"  • <code>{ip}</code>" for ip in blocked[-10:])
        if len(blocked) > 10:
            text += f"\n  ...и ещё {len(blocked)-10}"

    # Check GOST status on VPS
    if vps_ip and vps_pass:
        ok, out = await asyncio.to_thread(
            ssh_exec, vps_ip, vps_port, vps_user, vps_pass,
            "systemctl is-active gost && echo GOST_PORT: $(ss -ulnp 2>/dev/null | grep gost | head -1)")
        if ok:
            text += f"\n\n🔧 GOST: <pre>{escape(out[:300])}</pre>"

    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(kb))


async def subnet_block_current(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    current = pool.get('current_ip', '')
    if not current:
        await safe_edit_text(q, context, "Нет текущего IP.")
        return
    blocked = pool.get('blocked_ips', [])
    if current in blocked:
        await safe_edit_text(q, context,
            f"<code>{current}</code> уже в списке заблокированных.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]))
        return
    blocked.append(current)
    pool['blocked_ips'] = blocked
    save_subnet_pool(pool)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]
    await safe_edit_text(q, context,
        f"🚫 <code>{current}</code> помечен как заблокированный.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def subnet_block_ip(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Block a specific IP (called from callback subnet_block:x.x.x.x)."""
    q = update.callback_query
    pool = load_subnet_pool()
    blocked = pool.get('blocked_ips', [])
    if ip not in blocked:
        blocked.append(ip)
        pool['blocked_ips'] = blocked
        save_subnet_pool(pool)
    kb = [[InlineKeyboardButton("◀️ Меню подсети", callback_data='subnet_menu')]]
    await safe_edit_text(q, context,
        f"🚫 <code>{ip}</code> заблокирован.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def subnet_unblock(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    blocked = pool.get('blocked_ips', [])
    if not blocked:
        await safe_edit_text(q, context, "Нет заблокированных IP.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]))
        return
    kb = []
    for ip in blocked:
        kb.append([InlineKeyboardButton(f"🔓 {ip}", callback_data=f'subnet_ub:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')])
    await safe_edit_text(q, context,
        "🔓 Выберите IP для разблокировки:",
        reply_markup=InlineKeyboardMarkup(kb))


async def subnet_unblock_ip(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    pool = load_subnet_pool()
    blocked = pool.get('blocked_ips', [])
    if ip in blocked:
        blocked.remove(ip)
        pool['blocked_ips'] = blocked
        save_subnet_pool(pool)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]
    await safe_edit_text(q, context,
        f"🔓 <code>{ip}</code> разблокирован.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def subnet_history(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    used = pool.get('used_ips', [])
    blocked = set(pool.get('blocked_ips', []))
    current = pool.get('current_ip', '')
    if not used:
        text = "📜 История пуста."
    else:
        lines = []
        for i, ip in enumerate(used, 1):
            mark = "🟢" if ip == current else ("🚫" if ip in blocked else "⬜")
            lines.append(f"  {i}. {mark} <code>{ip}</code>")
        text = "📜 <b>История использования IP:</b>\n\n" + "\n".join(lines)
        text += f"\n\n🟢 = текущий, 🚫 = заблокирован"
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')]]
    await safe_edit_text(q, context, text, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(kb))


# --- Subnet Setup Wizard ---
SUBNET_SETUP_FIELDS = [
    ('subnet', 'Подсеть (например 85.93.5.0/24)', None),
    ('vps_ip', 'IP адрес VPS', None),
    ('vps_port', 'SSH порт VPS', '22'),
    ('vps_user', 'SSH пользователь VPS', 'root'),
    ('vps_pass', 'SSH пароль VPS', None),
    ('interface', 'Сетевой интерфейс на VPS', 'eth0'),
    ('gost_backend', 'GOST backend IP:port', None),
    ('gost_protocol', 'GOST протокол (udp/tcp)', 'udp'),
    ('gost_ports', 'GOST порты (через запятую, напр. 443,995)', '443'),
]

async def subnet_setup_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = load_subnet_pool()
    if pool and pool.get('subnet'):
        # Show current config and offer to change individual fields
        lines = []
        for key, label, _ in SUBNET_SETUP_FIELDS:
            val = pool.get(key, '—')
            if key == 'vps_pass':
                val = '***' if val else '—'
            lines.append(f"  <b>{label}:</b> <code>{val}</code>")
        kb = []
        for key, label, _ in SUBNET_SETUP_FIELDS:
            short = label.split('(')[0].strip()[:20]
            kb.append([InlineKeyboardButton(f"✏️ {short}", callback_data=f'subnet_set:{key}')])
        kb.append([InlineKeyboardButton("◀️ Назад", callback_data='subnet_menu')])
        await safe_edit_text(q, context,
            "⚙️ <b>Настройка Subnet Pool</b>\n\n" + "\n".join(lines) +
            "\n\nНажмите на поле для изменения:",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        # First-time setup: start wizard
        context.user_data['subnet_setup_data'] = {}
        context.user_data['subnet_setup_step'] = 0
        await _subnet_setup_ask(q, context)


async def _subnet_setup_ask(q, context):
    """Ask the current wizard step question."""
    step = context.user_data.get('subnet_setup_step', 0)
    if step >= len(SUBNET_SETUP_FIELDS):
        # All done — save
        data = context.user_data.pop('subnet_setup_data', {})
        context.user_data.pop('subnet_setup_step', None)
        # Convert numeric fields
        data['vps_port'] = int(data.get('vps_port', 22))
        data.setdefault('current_ip', '')
        data.setdefault('used_ips', [])
        data.setdefault('blocked_ips', [])
        data.setdefault('skip_ips', [0, 255])
        save_subnet_pool(data)
        kb = [[InlineKeyboardButton("🌐 Меню подсети", callback_data='subnet_menu')]]
        await q.message.edit_text(
            "✅ Subnet Pool настроен!",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    key, label, default = SUBNET_SETUP_FIELDS[step]
    context.user_data['await_subnet_setup'] = key
    hint = f"\n(по умолчанию: {default})" if default else ""
    cancel_kb = InlineKeyboardMarkup(
        [[InlineKeyboardButton("❌ Отмена", callback_data='subnet_menu')]])
    await q.message.edit_text(
        f"⚙️ Шаг {step+1}/{len(SUBNET_SETUP_FIELDS)}\n\n"
        f"Введите <b>{label}</b>:{hint}",
        parse_mode="HTML", reply_markup=cancel_kb)


async def subnet_setup_field(update: Update, context: ContextTypes.DEFAULT_TYPE, field: str):
    """Start editing a single field from the settings view."""
    q = update.callback_query
    pool = load_subnet_pool()
    for key, label, default in SUBNET_SETUP_FIELDS:
        if key == field:
            context.user_data['await_subnet_setup'] = key
            context.user_data['subnet_setup_single'] = True
            current_val = pool.get(key, '')
            if key == 'vps_pass':
                current_val = '***' if current_val else ''
            hint = f"\nТекущее: <code>{current_val}</code>" if current_val else ""
            if default:
                hint += f"\nПо умолчанию: {default}"
            cancel_kb = InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data='subnet_setup')]])
            await safe_edit_text(q, context,
                f"✏️ Введите новое значение для <b>{label}</b>:{hint}",
                parse_mode="HTML", reply_markup=cancel_kb)
            return


async def subnet_setup_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle text input for subnet setup (wizard or single-field edit)."""
    key = context.user_data.get('await_subnet_setup')
    if not key:
        return False
    context.user_data.pop('await_subnet_setup', None)
    text = update.message.text.strip()

    # Find default for this key
    default = None
    for k, _, d in SUBNET_SETUP_FIELDS:
        if k == key:
            default = d
            break

    # Use default if empty
    if not text and default:
        text = default

    if context.user_data.get('subnet_setup_single'):
        # Single field edit mode
        context.user_data.pop('subnet_setup_single', None)
        pool = load_subnet_pool()
        if key == 'gost_ports':
            # Validate comma-separated ports
            parts = [p.strip() for p in text.split(',')]
            if not all(p.isdigit() and 1 <= int(p) <= 65535 for p in parts if p):
                await update.message.reply_text("Введите порты через запятую (напр. 443,995).")
                return True
            text = ','.join(parts)
        elif key == 'vps_port':
            try:
                text = int(text)
            except ValueError:
                await update.message.reply_text("Введите число.")
                return True
        pool[key] = text
        save_subnet_pool(pool)
        await update.message.reply_text(f"✅ Обновлено.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("⚙️ Настройка", callback_data='subnet_setup')]]))
        return True
    else:
        # Wizard mode
        data = context.user_data.get('subnet_setup_data', {})
        data[key] = text
        context.user_data['subnet_setup_data'] = data
        step = context.user_data.get('subnet_setup_step', 0) + 1
        context.user_data['subnet_setup_step'] = step
        # Use a fake query object to reuse _subnet_setup_ask
        msg = await update.message.reply_text("⏳...")
        # Create a mini-object with .message for edit_text
        class _FakeQ:
            def __init__(self, m): self.message = m
        await _subnet_setup_ask(_FakeQ(msg), context)
        return True


# =====================================================================
#  HELP FILE
# =====================================================================
HELP_TEXT = f"""
╔══════════════════════════════════════╗
║   HYBRID OVPN+RR Bot — Справка      ║
║   Версия: {BOT_VERSION}
╚══════════════════════════════════════╝

═══════════════════════
   OPENVPN — Управление
═══════════════════════

📊 Статистика
  Показывает сколько клиентов онлайн/оффлайн,
  общий статус сервера OpenVPN.

🔗 Тоннель
  Информация о текущем тоннеле OpenVPN:
  протокол, порт, шифрование, uptime.

📈 Трафик
  Статистика трафика по каждому клиенту
  (входящий/исходящий в GB).

🔄 Обновление
  Обновить адрес remote в .ovpn ключах
  на сервере (для всех или выбранных клиентов).

🧹 Очистить трафик
  Сбросить счётчики трафика для всех клиентов.

🔄 Обновить адрес
  Изменить IP/домен remote в конфигах
  клиентов на сервере.

📅 Сроки ключей
  Показать даты истечения сертификатов
  всех клиентов. Уведомления за 1 день.

🔑 Обновить ключ
  Перевыпустить сертификат клиента
  с новым сроком действия.

✅ Вкл.клиента
  Включить (активировать) ранее
  отключённого клиента.

⚠️ Откл.клиента
  Отключить клиента (отозвать сертификат).
  Клиент сразу теряет доступ.

➕ Создать ключ
  Создать нового клиента:
  имя → срок → количество → .ovpn файл.

🗑️ Удалить ключ
  Полностью удалить клиента и его сертификаты.

📋 Список клиентов
  Полный список всех .ovpn ключей на сервере
  со статусом (вкл/выкл/онлайн).

📤 Отправить ключи
  Отправить .ovpn файл(ы) клиентов в чат
  (по одному или пакетно).

💾 Бэкап
  Создать полный бэкап OpenVPN:
  конфиги, сертификаты, ключи, EasyRSA,
  iptables, папка бота. Отправляется как .tar.gz.
  Хранится в /root/backups (старые из /root тоже
  видны в списке). Обычный размер ~1 МБ.
  В архив НЕ попадают: config.py (токен бота),
  venv, скрытые папки в /root (кроме .ssh),
  старые архивы, история ключей (.ovpn.bak).
  ⚠️ Архив всё равно секретный: в нём ключи
  клиентов и пароли роутеров/серверов.
  Восстановление отклоняет архивы с опасными
  путями (../, /etc/..., ссылки наружу).

📜 Просмотр лога
  Последние строки лога OpenVPN сервера
  (journalctl).

🚨 Тревога ON/OFF
  Включить/выключить мониторинг блокировок.
  Бот проверяет кол-во онлайн каждые 10 сек.
  Если онлайн < порога → уведомление.

⚡ Перезагрузка
  Перезагрузить OpenVPN сервер или бота
  через systemctl restart.

📝 OVPN EDIT
  Просмотр и редактирование:
  • server.conf — конфиг сервера
  • client-template.txt — шаблон клиента
  Защита от случайной перезаписи.

🖥️ SSH Роутеры
  Управление роутерами через SSH:
  🚀 Полная настройка — всё для нового роутера
    одной кнопкой (после «Добавить» бот сам её
    предложит). По порядку: проверка SSH →
    залить скрипт (+ ISP-тег по шлюзу) →
    обратный туннель → сменить пароль админки
    на стандартный (роутер перезагрузится).
    Пароль админки — последним: если шаг до него
    упал, бот останавливается, роутер остаётся
    на дефолтном пароле, можно жать снова.
    Группу для АГТС назначаешь потом сам.
    🔑 Пароль роутеров — задать стандартный
    пароль (один раз), его и ставит «Полная
    настройка». Сообщение с паролем удаляется.
  • Список / Добавить (один или несколько) / Редактировать / Удалить
  • Пинг всех — проверить доступность
  • Статус роутера — детальная информация:
    система, WiFi, клиенты LAN/WiFi с именами,
    шлюз с производителем, чёрный список,
    📋 DNS-лог вкл/выкл. Кнопки:
      🔑 Сменить пароль WiFi — 2.4 / 5 ГГц / оба
        (⚠️ смена 5 ГГц перезагружает роутер)
      📶 Сменить имя сети (SSID) — так же; «оба»
        даёт 5 ГГц то же имя с _5G
      📡 Вкл/Откл радиомодуль — 2.4 / 5 ГГц
        (⚠️ 5 ГГц — перезагрузка). Состояние
        радио видно в статусе.
      🚫 Заблокировать / ✅ Разблокировать
        устройство (MAC-фильтр Padavan,
        без перезагрузки)
      👁 Мониторинг — какие сайты открывают
        устройства (DNS-лог dnsmasq, по
        категориям: YouTube, TikTok, Instagram,
        учёба, кино...). Логирование включается
        само, 🔇 Отключить логирование — выключить.
  • Залить скрипт — полный деплой на роутер(ы)
    один / несколько / все роутеры
    (скрипт + домены + крон + router_id + flash)
    Роутер трогается только после того, как
    скачанный скрипт прошёл проверку.
    ⚠️ = залит, но НЕ сохранён во флеш —
    не перезагружать до перезаливки.
    🔁 Повторить неудачные — после деплоя.
    Сам бот роутеры не перезагружает.
    💡 Запоминает последний IP RR-фронта
  • 🩺 Отставшие роутеры — кто онлайн, но не на
    текущей версии или не отмечается в маяке.
    Бот заходит к каждому по SSH и пишет причину:
    нет скрипта / нет в cron / crond стоит /
    версия в чёрном списке (HMAC) / завис lock /
    нет ID или чужой ID / маяк не доходит.
      🏷 Прописать правильный ID — чинит маяк
      📦 Перезалить скрипт — тем, кому поможет
      🙈 Не следить — для тестовых роутеров
      🔔 Уведомления — раз в 30 мин пишет об
        отставших с кнопкой «Обновить» (только если
        роутер отстаёт на 2 проверках подряд)
  • 📶 Спидтест — один / несколько / 🏢 АГТС /
    📡 Телеком / все (по ISP тегу роутера).
    В общем прогоне — середина отдельно по
    каждому провайдеру.
    Колонка CPU — загрузка процессора роутера
    перед замером. 🔥 = ≥70%: скорость туннеля
    может упираться в сам роутер, а не в линию.
    «По времени» (по умолчанию) — как iperf UDP:
    сервер 11 сек льёт на роутер по туннелю поток
    14 Мбит/с, роутер по счётчику tun0 считает,
    сколько дошло за 8 сек. Нет разгона TCP,
    поэтому дальний фронт с большим пингом не
    занижает результат. Учитывается и трафик
    клиентов — итог = сколько реально проходит.
    PPTP-роутеры меряются старым способом.
    Один замер ≈ 20 МБ трафика через фронт. «По файлу» — старый способ
    (1 / 5 МБ) для сравнения. Итог: середина по
    парку и самый медленный роутер.
  • Лечение — удалить скрипт с роутера насовсем
  • Перезагрузка — перезагрузить роутер
  • Команда — выполнить SSH команду:
    один / несколько / все роутеры с отчётом.
    Опасные команды (reboot, radio5_restart,
    отключение VPN-клиента, сброс nvram/флеша,
    rm -rf, смена пароля...) бот переспрашивает.
  • 🔗 Обратный туннель — SSH-туннель роутер→сервер
    для доступа к веб-панели роутера.
    🔍 Проверить автозапуск — найти роутеры, где
    туннель не прописан в автозапуске или не
    запущен, и исправить (с прогрессом и отчётом).
    📶 = роутер не ответил даже со второй попытки
    (обычно плохая связь), проверить позже.
    🛡 Сторож туннелей вкл/выкл — раз в 30 мин
    сам поднимает упавшие туннели онлайн-роутеров
    и прописывает автозапуск. Если роутер не
    отвечает по SSH 2 проверки подряд — сообщит,
    но не чаще раза в сутки на роутер.
  • 🔑 Сменить пароль — изменить пароль на роутере
    (один / несколько / все активные)
    nvram set → commit → save → reboot
  • 📝 Конфиг OpenVPN — расширенная конфигурация:
    🌐 Remote адреса — пакетное редактирование:
      удаление/добавление нескольких remote строк,
      затем применение всех изменений разом
      (на один роутер или все сразу)
    📝 Полный редактор — просмотр и замена
      всего расширенного конфига (один / все)
    🔒 Блоки сертификатов (<ca>, <cert>, <key>,
      <tls-crypt>) сохраняются автоматически
      при перезаписи конфига.
    Путь к файлу определяется автоматически.
  • 🏷 ISP тег роутера — привязка к провайдеру:
    🏢 АГТС / 📡 Телеком / без тега.
    Мульти-выбор галочками (☐/☑️) — выбрать
    несколько или все роутеры сразу.
    Быстрые фильтры: Все / Сброс / Без тега.
    При применении тега — выбор:
      🏷 Только тег — сохранить метку
      🏷 + 📦 Тег + Деплой — сохранить + залить
        скрипт с ISP-специфичным sed на роутеры.
    🔍 Авто ISP (по фронту) — автоматическое
      определение ISP по фронт-серверу из status.log.
      Бот смотрит через какой фронт подключён
      каждый роутер → находит ISP тег фронта
      в пуле → предлагает применить.
      Быстрый (~1 сек), но работает только если
      фронт-серверы размечены по ISP.
    🌐 Авто ISP (gateway+traceroute) — определение
      ISP через SSH на каждый роутер:
      • 10.x.x.x gateway → АГТС (PPPoE double NAT)
      • 217.174.x.x / 119.235.x.x → Телеком
      • 192.168.x.x (мост) → traceroute через мост:
        второй хоп 217.174/119.235 → Телеком,
        traceroute заблокирован → АГТС.
      Работает для ВСЕХ роутеров включая мосты.
      Медленнее (~1-2 мин для всех), т.к. SSH +
      traceroute на мостах ~10 сек каждый.
      Запоминает офлайн/ошибки — проверит при
      следующем запуске когда роутер появится.
    При деплое скрипт на роутере переключается
    на ISP-специфичные файлы:
      АГТС → current_vpn_ip_agts.txt
      Телеком → current_vpn_ip_telekom.txt
  • 👁 Ожидание онлайн (CN Watch) —
    отслеживание оффлайн роутеров:
    Выбрать роутеры галочками → сохранить в список.
    Два режима на выбор для каждого:
      📢 Уведомление — сообщение когда появится
      📦 Авто-деплой — уведомление + деплой скрипта
    Проверка каждые 60 сек (в цикле Авто IP).
    После обработки роутер убирается из списка.

═══════════════════════
   REMOTE REFRESH
═══════════════════════

📡 IP роутеров
  Текущий IP адрес на который настроены
  роутеры (current_vpn_ip.txt).

✏️ Сменить IP
  Вручную изменить IP для роутеров.
  Роутеры подхватят новый IP через крон.

🔄 Принудительная смена IP
  Изменить IP + сразу применить на роутерах
  через SSH (не ждать крон 5 мин).
  Показывает текущий IP для справки.
  Можно выбрать: все / один / несколько.

🔌 Смена порта
  Изменить порт OpenVPN для роутеров.
  Записывает в current_vpn_port.txt.
  Роутеры подхватят через крон (Port Scan
  должен быть включён).

🔌 Порты роутеров
  SSH на все роутеры → показать на каком
  порту сидит каждый роутер (nvram vpnc_ov_port).
  Группирует по портам.

📦 Версия скрипта (self-update)
  Управление версией update_script.sh.
  Роутеры сверяют свою версию с version.txt
  на сервере каждые 5 мин. Если новее —
  скачивают и ставят новый скрипт сами.
  Защита: проверка синтаксиса, selftest,
  бэкап, откат при сбое, чёрный список.
  ⬆️ Поднять — увеличить общую версию на 1
  ✏️ Задать — ввести номер вручную
  🐤 Канарейка — тест на выбранных роутерах:
    - Задать canary_version (версия для теста)
    - Задать canary_ids (ID роутеров-канареек)
    - Очистить — все получат общую версию
    Порядок: задать канарейку → проверить через
    маяк что канарейки живы → поднять общую версию
  🔑 HMAC ключи — подпись скрипта и version.txt.
    Без ключа роутер не ставит новые версии сам.
    Статус: ✅ есть / 🔄 старый ключ / ❌ нет /
    📴 оффлайн (не проверяются).
    🔑 Залить ключ: <роутер> — одному роутеру,
    🔑 Залить ключ на ВСЕ — на все онлайн.
    Ключ сохраняется во флеш (переживает ребут).

📡 Маяк (beacon)
  Роутеры отмечаются на сервере в конце
  каждого цикла (~5 мин) через HTTP GET.
  Бот читает nginx access.log (и вчерашний
  access.log.1) и показывает: кто онлайн,
  версия скрипта, туннель up/down, uptime,
  результат цикла, HMAC (h=ok / nk = нет ключа).
  Роутер подписывается ID из /etc/storage/router_id.
  Нет ID → маяк уходит как «unknown» и бот не
  знает чей он (лечится в 🩺 Отставшие роутеры).
  Не требует SSH к каждому роутеру.

🕐 Часы роутеров
  У части провайдеров NTP отдаёт время со
  сдвигом на 17 часов. Бот каждые 30 сек пишет
  точное время в router/time.txt, скрипт раз в
  час сверяется и правит часы, если ушли >5 мин.
  (Приходит на роутеры с новой версией скрипта.)

🔀 Протокол
  Переключение OpenVPN между UDP и TCP.
  Глобальная настройка для всех роутеров.
  Протокол пишется в extended config:
  remote IP PORT udp/tcp
  Роутеры подхватят в следующем цикле.

🔗 PPTP
  Управление PPTP VPN (параллельно с OpenVPN).
  PPTP использует своё поле vpnc_peer (Remote
  VPN Server), а OpenVPN — только extended config.
  Нет конфликтов между протоколами.
  ✏️ Сменить IP — задать PPTP front IP
  🌐 Домены — управление PPTP domain list
  Ротация доменов работает как у OpenVPN.
  Скрипт определяет тип VPN (vpnc_type) и
  выбирает нужную логику автоматически.
  Padavan vpnc_type: 0=PPTP, 1=L2TP, 2=OpenVPN.
  ⚠️ Поле «Remote VPN Server» (vpnc_peer) на
  этих прошивках — ГЛАВНЫЙ адрес и для OpenVPN.
  Скрипт роутера синхронизирует поле из того же
  файла, что и OpenVPN (группы / провайдера),
  поэтому поле и расширенная конфигурация всегда
  совпадают. Свой PPTP-файл — только у роутеров,
  которые реально работают по PPTP.

🔀 Переключатель VPN
  Переключение роутеров между OpenVPN и PPTP.
  Выбираешь роутер → тип VPN → бот меняет
  vpnc_type через SSH и перезапускает клиент.
  При переключении на OpenVPN бот восстанавливает
  ovpnc.script (PPTP удаляет его из RAM).
  Если роутер на PPTP — SSH идёт через jump host
  (PPTP сервер), т.к. PPTP IP (172.16.0.x)
  недоступен из OpenVPN сети (10.9.0.x).
  В статистике: 🟡 = PPTP, 🟢 = OpenVPN.
  Автокоррекция: если PPTP роутер виден в
  OpenVPN status.log → бот исправляет тип.

🚨 Экстренное меню
  Аварийные функции для массового воздействия
  БЕЗ SSH — через HTTP флаги на сервере.
  Роутеры проверяют флаги при каждом цикле (~15 мин).

  🛟 Аварийный конфиг (OEC)
    Extended config который роутеры скачивают
    и применяют принудительно при каждом цикле.
    Формат: строки «remote IP PORT proto»
    (как в обычном extended config).
    Работает даже если роутер недоступен по SSH.
    Сценарий: заблокировали IP → пишешь новый
    remote в OEC → роутеры сами переключатся.
    ✏️ Редактировать — задать/изменить OEC
    🔴 Вкл/Выкл — активировать/убрать emergency.flag
    📤 Разослать — принудительно применить через SSH
      на один / несколько / все роутеры сразу
    Когда emergency.flag включён — роутеры
    скачивают OEC КАЖДЫЙ цикл и перезаписывают
    конфиг. Выключи флаг когда ситуация стабильна.

  🔀 PPTP→OVPN аварийка
    Если провайдер заглушил PPTP — ставит флаг
    pptp_emergency.txt на сервере. Все PPTP роутеры
    при следующем цикле переключатся на OpenVPN
    автоматически (nvram + restart_vpn_client).
    Не требует SSH к каждому роутеру.

🔍 IP Scan / Port Scan
  Вкл/Выкл сканирование IP и портов.
  Когда OFF — роутеры пропускают проверку.

📋 История IP
  Лог всех изменений IP адресов
  (ручных и автоматических).

🌐 Домены
  Управление доменами Remote Refresh:
  • Добавить / Удалить домен
  Домены синхронизируются на роутеры
  автоматически через domain_list.txt.

🔎 Проверить домены
  SSH на роутеры → показать какие домены стоят
  на каждом роутере. Один / несколько / все.
  ✅ = совпадает с сервером, ⚠️ = отличается.

📡 Мониторинг доменов (фоновый)
  5 раз в день (9, 12, 15, 18, 21)
  проверяет первый домен через DNS провайдера
  с 4 разных роутеров. Если ВСЕ показали блок —
  🚨 уведомление. Если хоть один ОК — норма.

🔄 Авто IP
  Автоматическая замена IP при блокировке:
  • Пул GOST-серверов с SSH-доступом
  • Каждую минуту пингует Туркментелеком
  • 3 неудачи подряд → автозамена на запасной
  • Уведомление о замене в чат
  • Добавить / Удалить IP из пула
  • 🔄 Заменить IP — сменить IP сохраняя логин/пароль
  • ↕️ Порядок — менять очерёдность IP в пуле
  • 📡 Пинг — проверить доступность всех IP
  • Включить / Выключить мониторинг
  💡 Состояние сохраняется — после перезагрузки
     бота/сервера остаётся вкл/выкл

  🏷 ISP режим (АГТС / Телеком):
  Пул группируется по ISP с разделителями.
  Каждый IP в пуле может иметь ISP тег.
  При замене IP — меняется только файл нужного ISP:
    🏢 АГТС → current_vpn_ip_agts.txt
    📡 Телеком → current_vpn_ip_telekom.txt
    Общий (без тега) → current_vpn_ip.txt
  Полная изоляция: замена АГТС не трогает
  файл Телеком и наоборот.

  Общий IP в режиме ISP = IP АГТС: его берут
  роутеры без тега и без группы, и он меняется
  вместе с АГТС (раньше его никто не проверял,
  и там мог висеть давно мёртвый адрес).
  В меню: «🏷 Без тега и группы» — кого ещё
  распределить; ⚠️ если общий IP не в пуле.
  Деплой роутера без тега и группы сначала
  определяет провайдера по шлюзу WAN и ставит
  тег сам; не вышло — роутер получит общий
  IP (= АГТС), в отчёте будет предупреждение.

  🏢📡 Тег «АГТС+Телеком» — для IP, который
  работает без шейпинга у обоих провайдеров.
  Такой IP доступен как запасной обоим, и при
  блокировке бот ставит его ПЕРВЫМ:
    1) общий IP, на котором уже сидит второй
       провайдер (оба окажутся на одном IP),
    2) другие общие IP,
    3) только потом IP своего провайдера.
  Если оба провайдера сидели на одном общем
  IP и его заблокировали — оба сразу переходят
  на один новый общий IP (один блок = один IP).
  🏢📡 Сменить оба — вручную поставить один
  общий IP сразу на АГТС и Телеком.

  👥 Группы IP — небольшие группы роутеров,
  у каждой свой фронт-IP (файл
  current_vpn_ip_g_<имя>.txt). Шейпинг одного
  IP задевает только его группу. Роутер вне
  групп тянет IP своего провайдера.
    ➕ Создать группу → ☑️ Роутеры группы
    (галочками, роутер только в одной группе)
    → 🌐 Сменить IP группы (из пула или вручную).
    Роутеры подхватывают IP группы сразу после
    сохранения (бот заходит по SSH), а смену IP
    группы — в течение 5 минут.
    Кто был оффлайн — бот запомнит и применит
    сам, когда роутер появится в сети (проверка
    раз в 5 мин), и напишет об этом.
    🔁 Применить на роутеры — повторить вручную.
    🗑 Удалить группу — роутеры вернутся на
    IP своего провайдера.
  Источник IP роутер хранит в файле
  /etc/storage/rr_ip_source — он переживает
  самообновление скрипта (раньше ISP-привязка
  при самообновлении терялась).
  🔁 Прописать источник IP всем онлайн —
  сделать ОДИН раз перед выпуском v9.
  Автозамена IP групп: Авто IP следит за IP
  каждой группы (блокировка / хостинг недоступен)
  и при блокировке берёт свободный IP с тегом
  «👥 Для групп», а если их нет — свободный
  общий (АГТС+Телеком). Провайдеры IP «Для групп»
  не берут. IP группы должен быть в пуле Авто IP
  (нужны SSH-доступы для проверки).

  🐌 Шейпинг (Группы IP → «Шейпинг»): раз в
  20/30/60 мин лёгкий UDP-замер (~6 МБ) самого
  свободного роутера каждой группы и каждого
  провайдера. Ниже 1.5 Мбит/с при свободном CPU
  два раза подряд = шейпинг → уведомление с
  кнопкой «Сменить IP группы на запасной».
  Автозамена IP групп — отдельный переключатель
  (по умолчанию выкл). Каждое срабатывание
  пишется в журнал: сколько IP прожил, сколько
  трафика прошло, сколько роутеров.

  GOST серверы и пул Авто IP синхронизируются:
  IP из пула сами появляются в GOST, «Заменить
  IP» в Авто IP переименовывает запись в GOST,
  а замена IP в любом месте переводит и группу,
  если она сидела на старом адресе.

═══════════════════════
   ☁️ AWS LIGHTSAIL (Авто IP → ☁️ AWS)
═══════════════════════

Заблокированный или шейпнутый IP фронта на
AWS Lightsail заменяется новым на ТОМ ЖЕ
сервере: диск, root-пароль и правила GOST
остаются, меняется только адрес.

➕ Добавить аккаунт — название, Access Key,
  Secret Key. Сообщения с ключами бот сразу
  удаляет из чата. Ключи проверяются в AWS
  (нерабочие не сохраняются), бот сам находит
  регионы, где есть серверы. Хранятся в
  aws_accounts.json (только root), входят в
  зашифрованный бэкап RR.
📋 Аккаунты — по каждому: 🔍 Проверить,
  🔎 Найти регионы, 🌍 Регионы вручную,
  🔑 Заменить ключи (при перевыпуске),
  🗑 Удалить (в AWS ничего не удаляется).
🔄 Сверить с AWS — привязать серверы пула к
  инстансам (☁️ в списке Авто IP). Если IP
  поменяли вне бота (например, в allzadaca) —
  пул, файлы роутеров, группы и GOST
  обновятся сами. Покажет серверы AWS,
  которых нет в пуле.

🟢/🔴 Автозамена (по умолчанию выкл):
  • Блокировка (АГТС / Телеком / группа):
    Авто IP, как обычно, СРАЗУ переводит на
    запасной, а в фоне заблокированный IP
    меняется в AWS. Запись остаётся в своей
    категории и становится свежим запасным.
  • Запасных нет — IP меняется на текущем
    сервере, провайдер/группа переходят на
    новый адрес сами.
  • Шейпинг группы — группа переезжает на
    запасной, шейпнутый IP меняется в AWS.
  • «Хостинг недоступен» — НЕ блокировка,
    замены нет, только уведомление.
  • Не нашёл рабочий IP за 20 попыток —
    уведомление, автозамена этого сервера
    на паузе 3 ч (вручную можно всегда).
  • Пока сервер меняет IP, его не берут
    в запасные.

Как идёт замена (до 20 попыток):
  1. Свободный static IP аккаунта, иначе
     заказ нового (имя rr-ip-…)
  2. В чёрном списке или уже был в этой
     замене (AWS выдаёт IP по кругу) —
     освобождается, берётся следующий
  3. Старый IP отвязывается, новый
     привязывается, старый освобождается
  4. Пул / роутеры / группы / GOST — на
     новый IP
  5. Через 20 с проверка с сервера по root:
     рабочий — готово; заблокирован — в
     чёрный список и дальше; нет SSH два
     раза — стоп (проблема в сервере)
  Сбой привязки — серверу возвращается
  старый IP. Раз в сутки бот освобождает
  свои неприкреплённые IP (rr-ip-…); IP,
  купленные вручную, не трогает.

🔑 Пароль root — общий пароль для НОВЫХ
  серверов (сообщение удаляется из чата).
  Смена действует только на создаваемые после.
➕ Создать сервер — аккаунт → регион →
  тариф → «Полная настройка» (GOST / iptables
  / без) и шаблон → название. Дальше сам:
  сервер с входом root по паролю (без ключа:
  пароль хэшем в скрипте первого запуска) →
  все порты открыты → статический IP (не из
  чёрного списка) → ждёт вход по root → GOST
  + «Авто IP» (👥 Запас для групп, ☁️) →
  IP уже заблокирован — сразу меняет →
  «Полная настройка» по шаблону.
🗑 Удалить сервер — удаляет сервер в AWS
  навсегда, освобождает IP, убирает из
  «Авто IP» и GOST. Сервер в работе
  (провайдер / группа) удалить нельзя.
🔁 Заменить IP сервера — вручную, с ходом
  замены в сообщении. Старый IP в чёрный
  список не попадает.
📜 Журнал замен — последние замены.
🟢/🔴 Состояние аккаунтов — фоновая проверка
  раз в 15 мин: «🔴 аккаунт недоступен» после
  2 неудач подряд (обычно AWS приостановил
  аккаунт), «🟢 снова работает» — сразу.
  Значок у каждого аккаунта в 📋 Аккаунты.
  В уведомлении «Хостинг недоступен» для
  фронта на AWS бот дописывает диагноз:
  аккаунт приостановлен / сервер остановлен /
  сервер работает (проблема внутри сервера).
🚫 Чёрный список — IP, которые бот не
  поставит на сервер:
    🔴 Блокнутые — бот добавляет сам
    🐌 Шейпинг — бот добавляет сам
    (оба — точный IP, соседи не задеты)
    🌐 Подсети — вручную, например
       18.184.0.0/16
  ➕ Добавить (несколько через пробел),
  ➖ Удалить по номерам (3, 1 4 7, 2-5),
  🧹 Очистить раздел.

⚠️ Не имитируйте блокировку правилом
  iptables на фронте: сервер тот же, правило
  останется, и каждый новый IP будет
  выглядеть заблокированным — сгорят все 20
  попыток.

═══════════════════════
   ПОДСЕТЬ (/24)
═══════════════════════

🌐 Подсеть
  Управление арендованной /24 подсетью
  для GOST-фронта. IP из подсети назначаются
  на VPS и используются как точка входа.

  ➡️ Следующий IP — переключить GOST на
    следующий свободный IP из подсети.
    Ищет после текущего, оборачивается в конце.
    Предлагает заблокировать старый IP.
  📋 Статус — текущий IP, счётчики
    (использовано / заблокировано / свободно),
    проверка GOST (systemctl is-active).
  🚫 Пометить заблокированным — добавить
    текущий IP в blocked_ips без переключения.
  📜 История — список использованных IP
    с пометками 🟢 текущий / 🚫 заблокирован.
  ⚙️ Настройка — wizard для настройки:
    подсеть, VPS SSH доступ, интерфейс,
    GOST backend/протокол/порт.
    Если уже настроено — редактирование
    отдельных полей.

  💡 При смене IP обновляется current_vpn_ip.txt
     чтобы роутеры подхватили новый адрес.

═══════════════════════
   GOST СЕРВЕРЫ
═══════════════════════

🌐 GOST Серверы
  Управление GOST-прокси на удалённых серверах
  через SSH. Установка, настройка правил,
  старт/стоп, бэкапы, оптимизация и др.
  Список серверов группируется по ISP
  (как в Авто IP пуле) с разделителями.
  Правила отображаются с эмодзи:
    👻 — GOST правила (форвардинг)
    📊 — iptables правила (PPTP + OpenVPN)
  Подробная справка — кнопка «❓ Помощь GOST»
  внутри раздела GOST.

🔀 PPTP форвард (в разделе GOST)
  Проброс PPTP трафика через iptables на
  GOST-серверах. Установка/удаление правил,
  смена бэкенда (куда проксировать), статус.
  Позволяет скрыть реальный PPTP сервер
  за фронтом — аналогично GOST для OpenVPN.

═══════════════════════
   СИСТЕМА
═══════════════════════

📝 Заметки
  Встроенный блокнот в боте.
  Добавить / просмотреть / редактировать / удалить.
  Хранит любые записи (IP, пароли, планы...).
  Можно удалить все разом с подтверждением.

═══════════════════════
   ОБЩИЕ КОМАНДЫ
═══════════════════════

/start — Главное меню
❓ Помощь — Этот файл
🏠 В главное меню — Вернуться в меню
📥 Git Pull — обновить бота из GitHub
  (git pull → копирование bot.py и
  backup_restore.py → рестарт)

═══════════════════════
   КАК РАБОТАЕТ СИСТЕМА
═══════════════════════

Архитектура:
  VPN-сервер (бэкенд, заблокированный)
    ↑ OpenVPN + Бот + Nginx
    ↑ current_vpn_ip.txt (общий)
    ↑ current_vpn_ip_agts.txt (АГТС)
    ↑ current_vpn_ip_telekom.txt (Телеком)
    │
  Фронт-серверы (GOST или iptables)
    ↑ Разделены по ISP: 🏢 АГТС / 📡 Телеком
    ↑ GOST: проксирует 443 → VPN:443
    ↑ iptables: PPTP + OpenVPN порты
    │
  Роутеры (cron каждые 5 мин)
    → Имеют ISP тег (АГТС/Телеком)
    → Тянут IP из ISP-специфичного файла:
      АГТС → current_vpn_ip_agts.txt
      Телеком → current_vpn_ip_telekom.txt
    → Определяют тип VPN (vpnc_type):
      0=PPTP, 1=L2TP, 2=OpenVPN
    → Самообновление: сверяют version.txt
    → Маяк: отмечаются на сервере
    → Аварийки: OEC + PPTP→OVPN через HTTP флаги

При блокировке IP (ISP-изоляция):
  1. Авто IP детектит блокировку (пинг fail)
  2. Определяет ISP заблокированного фронта
  3. Переключает на запасной GOST того же ISP
  4. Обновляет ТОЛЬКО файл этого ISP
  5. Роутеры с этим ISP подхватывают новый IP
  6. Роутеры другого ISP — не затронуты
  7. ☁️ Если фронт на AWS и автозамена вкл —
     заблокированный IP в фоне меняется на
     том же сервере и становится запасным

При блокировке PPTP:
  1. Включаешь PPTP→OVPN аварийку в боте
  2. Сервер ставит флаг pptp_emergency.txt
  3. PPTP роутеры при следующем цикле
     переключаются на OpenVPN сами

Файлы, которые качают роутеры (current_vpn_ip*,
version.txt, domain_list.txt, update_script.sh и
др.), бот пишет атомарно: роутер получает либо
старый файл, либо новый, никогда не половину.
"""

async def send_help_file(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Send help as a text file to keep chat clean."""
    q = update.callback_query
    help_bytes = HELP_TEXT.strip().encode("utf-8")
    await context.bot.send_document(
        chat_id=q.message.chat_id,
        document=help_bytes,
        filename="help_hybrid_bot.txt",
        caption=f"📖 Справка — {BOT_VERSION}")

# =====================================================================
#  COMMANDS
# =====================================================================
# Persistent bottom reply keyboard (quick access)
REPLY_KB_ADMIN = ReplyKeyboardMarkup(
    [[KeyboardButton("📊 Статистика"), KeyboardButton("🖥 SSH Роутеры")],
     [KeyboardButton("🔐 OpenVPN"), KeyboardButton("📡 Роутеры")],
     [KeyboardButton("🌐 GOST Серверы"), KeyboardButton("🔄 Авто IP")],
     [KeyboardButton("📥 Git Pull")]],
    resize_keyboard=True
)
REPLY_KB_CLIENT = ReplyKeyboardMarkup(
    [[KeyboardButton("📊 Статистика"), KeyboardButton("🖥 SSH Роутеры")],
     [KeyboardButton("🔐 OpenVPN"), KeyboardButton("📡 Роутеры")],
     [KeyboardButton("🌐 GOST Серверы"), KeyboardButton("🔄 Авто IP")]],
    resize_keyboard=True
)

def get_reply_kb(user_id: int) -> ReplyKeyboardMarkup:
    """Return reply keyboard based on user role."""
    return REPLY_KB_ADMIN if user_id == ADMIN_ID else REPLY_KB_CLIENT

async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    global MENU_MESSAGE_ID, MENU_CHAT_ID
    kb = get_main_keyboard()
    if MENU_MESSAGE_ID and MENU_CHAT_ID:
        try:
            await context.bot.delete_message(chat_id=MENU_CHAT_ID, message_id=MENU_MESSAGE_ID)
        except: pass
    # Delete the /start message to keep chat clean
    try:
        await update.message.delete()
    except Exception:
        pass
    # Send reply keyboard first (persists at bottom)
    await update.message.reply_text(
        f"Добро пожаловать! Версия: {BOT_VERSION}",
        reply_markup=get_reply_kb(update.effective_user.id))
    # Then send inline menu
    sent = await update.message.reply_text("📋 <b>Главное меню</b>",
        parse_mode="HTML", reply_markup=kb)
    MENU_MESSAGE_ID = sent.message_id; MENU_CHAT_ID = sent.chat.id

async def help_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    await update.message.reply_text(
        "<b>Unified Bot</b>\n"
        "OpenVPN + Remote Refresh в одном.\n"
        f"Версия: {BOT_VERSION}\n"
        "Используй /start для меню.",
        parse_mode="HTML")

async def clients_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    await update.message.reply_text(format_clients_by_certs(), parse_mode="HTML")

async def traffic_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    save_traffic_db(force=True)
    await update.message.reply_text(build_traffic_report(), parse_mode="HTML")

async def cmd_backup_now(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    try:
        path = create_backup_in_root_excluding_archives()
        await update.message.reply_text(f"✅ Бэкап: {os.path.basename(path)}")
    except Exception as e:
        await update.message.reply_text(f"Ошибка: {e}")

async def cmd_backup_list(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    items = list_backups()
    if not items:
        await update.message.reply_text("Бэкапов нет."); return
    await update.message.reply_text("<b>Бэкапы:</b>\n" + "\n".join(items), parse_mode="HTML")

async def cmd_backup_restore(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    if not context.args:
        await update.message.reply_text("Использование: /backup_restore <архив>"); return
    fname = context.args[0]
    path = locate_backup(fname)
    if not path:
        await update.message.reply_text("Файл не найден."); return
    report = apply_restore(path, dry_run=True)
    diff = report["diff"]
    await update.message.reply_text(
        f"Dry-run {fname}:\nExtra={len(diff['extra'])} Missing={len(diff['missing'])} Changed={len(diff['changed'])}\n"
        f"Применить: /backup_restore_apply {fname}"
    )

async def cmd_backup_restore_apply(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != ADMIN_ID: return
    if not context.args:
        await update.message.reply_text("Использование: /backup_restore_apply <архив>"); return
    fname = context.args[0]
    path = locate_backup(fname)
    if not path:
        await update.message.reply_text("Файл не найден."); return
    report = apply_restore(path, dry_run=False)
    diff = report["diff"]
    await update.message.reply_text(
        f"Restore {fname}:\nExtra удалено: {len(diff['extra'])}\nMissing: {len(diff['missing'])}\nChanged: {len(diff['changed'])}"
    )

# =====================================================================
#  AUTO IP — background monitor
# =====================================================================

GENERAL_FOLLOWS_ISP = "agts"   # ISP mode: routers without tag/group get this ISP's IP


def _sync_general_ip() -> str:
    """ISP mode: the general file (pulled by routers with no ISP tag and no
    group) must not rot — Auto IP never watches it, and a new untagged router
    once landed on a long-dead address from it. Keep it equal to the
    GENERAL_FOLLOWS_ISP IP. Returns the new IP if it was changed, else ''."""
    if not auto_ip_state.get("isp_mode"):
        return ""
    target = _get_current_isp_ip(GENERAL_FOLLOWS_ISP)
    if not target:
        return ""
    changed = ""
    old = rr_read_file(RR_IP_FILE, "").strip()
    if old != target:
        rr_write_file(RR_IP_FILE, target + "\n")
        rr_append_history(f"GENERAL: {old or '—'} -> {target} (следует за {GENERAL_FOLLOWS_ISP.upper()})")
        changed = target
    if auto_ip_state.get("pptp") and rr_read_file(RR_PPTP_IP_FILE, "").strip() != target:
        rr_write_file(RR_PPTP_IP_FILE, target + "\n")
    return changed


def _apply_isp_ip(isp: str, ip: str):
    """Point one ISP at `ip`: its VPN file, its PPTP file and the saved state."""
    _set_current_isp_ip(isp, ip)
    auto_ip_state[f"current_{isp}"] = ip
    # PPTP file only when PPTP is on: routers copy it into vpnc_peer (the
    # "Remote VPN Server" field) every run, so writing it with PPTP off
    # silently rewrote that field on every OpenVPN router.
    pptp_file = ISP_PPTP_FILES.get(isp)
    if pptp_file and auto_ip_state.get("pptp"):
        rr_write_file(pptp_file, ip + "\n")
    _save_auto_ip_state(auto_ip_state)
    if isp == GENERAL_FOLLOWS_ISP:
        _sync_general_ip()


def _replace_isp_current(old_ip: str, new_ip: str):
    """A pool IP was replaced in place (same server, new address). Any ISP
    that was pointing at the old address must follow, otherwise its routers
    keep pulling the dead one. Previously only the general file was fixed."""
    for isp in ISP_LIST:
        if _get_current_isp_ip(isp) == old_ip:
            _apply_isp_ip(isp, new_ip)
            rr_append_history(f"ISP-{isp.upper()}: {old_ip} -> {new_ip} (замена IP в пуле)")
    # IP groups follow too, or their routers would keep the dead address
    groups = load_ip_groups()
    changed = False
    for gid, g in groups.items():
        if g.get("ip") == old_ip:
            g["ip"] = new_ip
            g["ip_since"] = time.time()
            atomic_write(ip_group_file(gid), new_ip + "\n")
            rr_append_history(f"GROUP-{gid}: {old_ip} -> {new_ip} (замена IP в пуле)")
            changed = True
    if changed:
        save_ip_groups(groups)


def _prefer_shared(ordered: list, isp: str) -> list:
    """Reorder replacement candidates for one ISP, keeping rotation order
    inside each group:
      1. a shared (АГТС+Телеком) IP the other ISP is already on — both ISPs
         end up on one IP;
      2. other shared IPs;
      3. IPs of this ISP only.
    Fewer IPs in use means fewer IPs burned per block."""
    others = [i for i in ISP_LIST if i != isp]
    other_cur = {_get_current_isp_ip(o) for o in others}

    def rank(e):
        if e.get("isp", "all") == "all":
            return 0 if e["ip"] in other_cur else 1
        return 2
    return sorted(ordered, key=rank)  # sorted() is stable


async def _auto_ip_check_single(app, pool: list, current_ip: str, isp_label: str = ""):
    """Check a single current IP and switch if needed.
    Returns (new_ip, switch_reason) or (None, None) if no switch needed.
    isp_label is for ISP mode context in log messages (e.g. 'agts', 'telekom', or '' for legacy)."""
    global auto_ip_fail_count, auto_ip_down_count, auto_ip_state
    fc_key = isp_label or "agts"  # use agts key for legacy single mode too
    if fc_key not in auto_ip_fail_count:
        auto_ip_fail_count[fc_key] = 0
    if fc_key not in auto_ip_down_count:
        auto_ip_down_count[fc_key] = 0

    current_entry = None
    for entry in pool:
        if entry["ip"] == current_ip:
            current_entry = entry
            break
    if not current_entry:
        print(f"[auto_ip/{fc_key}] {current_ip} not in pool, skip")
        return None, None

    print(f"[auto_ip/{fc_key}] checking {current_ip} (fail={auto_ip_fail_count[fc_key]})")

    try:
        status, _detail = await asyncio.to_thread(
            check_front_status, current_entry["ip"],
            current_entry["ssh_user"], current_entry["ssh_pass"]
        )
    except Exception as e:
        print(f"[auto_ip/{fc_key}] SSH error for {current_ip}: {e}")
        status = "front_down"

    if status == "ok":
        if auto_ip_fail_count[fc_key] > 0:
            print(f"[auto_ip/{fc_key}] Probe OK, reset fail count (was {auto_ip_fail_count[fc_key]})")
        auto_ip_fail_count[fc_key] = 0
        auto_ip_down_count[fc_key] = 0
        return None, None

    switch_reason = None

    if status == "front_down":
        auto_ip_down_count[fc_key] += 1
        print(f"[auto_ip/{fc_key}] {current_ip} — front down #{auto_ip_down_count[fc_key]}/{AUTO_IP_DOWN_THRESHOLD}")
        if auto_ip_down_count[fc_key] >= AUTO_IP_DOWN_THRESHOLD:
            auto_ip_down_count[fc_key] = 0
            switch_reason = "hosting"
        else:
            return None, None

    elif status == "blocked":
        auto_ip_fail_count[fc_key] += 1
        auto_ip_down_count[fc_key] = 0
        print(f"[auto_ip/{fc_key}] BLOCKED #{auto_ip_fail_count[fc_key]}/{AUTO_IP_FAIL_THRESHOLD} for {current_ip}")
        if auto_ip_fail_count[fc_key] >= AUTO_IP_FAIL_THRESHOLD:
            switch_reason = "blocked"
        else:
            return None, None

    if not switch_reason:
        return None, None

    # Find replacement
    cur_idx = next((i for i, e in enumerate(pool) if e["ip"] == current_ip), -1)
    ordered = pool[cur_idx + 1:] + pool[:cur_idx]
    if isp_label in ISP_LIST:
        ordered = _prefer_shared(ordered, isp_label)
    for entry in ordered:
        if aws_is_swapping(entry["ip"]):
            continue   # its server is getting a new address right now
        alt_ok = await asyncio.to_thread(
            ping_via_ssh, entry["ip"],
            entry["ssh_user"], entry["ssh_pass"],
            AUTO_IP_TM_CHECK
        )
        if alt_ok:
            return entry["ip"], switch_reason
    return None, switch_reason  # no replacement found but reason set


def _group_spare_candidates(pool: list, exclude_gid: str) -> list:
    """Free replacement IPs for a group: 'Для групп' first, then shared
    (АГТС+Телеком) ones — in both cases only if no ISP and no other group is
    on them right now."""
    busy = {_get_current_isp_ip(i) for i in ISP_LIST} | {rr_read_file(RR_IP_FILE, "").strip()}
    for gid, g in load_ip_groups().items():
        if gid != exclude_gid and g.get("ip"):
            busy.add(g["ip"])
    spare = [e for e in pool if e.get("isp") == "grp" and e["ip"] not in busy]
    shared = [e for e in pool if e.get("isp", "all") == "all" and e["ip"] not in busy]
    return [e for e in spare + shared if not aws_is_swapping(e["ip"])]


async def _auto_ip_check_groups(app, pool: list):
    """Watch each IP group's front the same way ISP fronts are watched and
    move the group to a spare IP when it is blocked or its host is down."""
    for gid, g in list(load_ip_groups().items()):
        cur = g.get("ip")
        if not cur or not g.get("routers"):
            continue
        cur_entry = next((e for e in pool if e["ip"] == cur), None)
        if not cur_entry:
            continue  # typed by hand, not in the pool: no SSH creds to check it
        cand = [cur_entry] + [e for e in _group_spare_candidates(pool, gid) if e["ip"] != cur]
        new_ip, reason = await _auto_ip_check_single(app, cand, cur, f"g:{gid}")
        name = g.get("name", gid)
        if new_ip and reason and new_ip != cur:
            groups = load_ip_groups()
            if gid not in groups:
                continue
            groups[gid]["ip"] = new_ip
            groups[gid]["ip_since"] = time.time()
            save_ip_groups(groups)
            atomic_write(ip_group_file(gid), new_ip + "\n")
            auto_ip_fail_count[f"g:{gid}"] = 0
            auto_ip_down_count[f"g:{gid}"] = 0
            rr_append_history(f"AUTO-GROUP-{gid}: {cur} -> {new_ip} ({reason})")
            if reason == "blocked":
                aws_swap_bg(cur, "blocked")
            label = next((e.get("label", "") for e in pool if e["ip"] == new_ip), "")
            reason_text = "🚫 TM заблокировал" if reason == "blocked" else "⚠️ Хостинг недоступен"
            diag = await aws_diag_suffix(cur) if reason == "hosting" else ""
            try:
                await app.bot.send_message(ADMIN_ID,
                    f"🔄 <b>Авто-замена IP (группа {escape(name)})</b>\n\n"
                    f"{reason_text}: <code>{cur}</code>{diag}\n"
                    f"✅ Новый IP: <code>{new_ip}</code> ({escape(label)})\n"
                    f"<i>{len(g['routers'])} роутеров подхватят в течение 5 минут.</i>",
                    parse_mode="HTML")
            except Exception:
                pass
        elif not new_ip and reason:
            # reset, or the alarm would repeat every minute
            auto_ip_fail_count[f"g:{gid}"] = 0
            auto_ip_down_count[f"g:{gid}"] = 0
            if reason == "blocked":
                aws_swap_bg(cur, "blocked")   # no spare: a new IP on the same server is the way out
            try:
                await app.bot.send_message(ADMIN_ID,
                    f"🚨 <b>Группа {escape(name)}: IP {cur} заблокирован, а замены нет!</b>\n"
                    f"Добавьте IP в пул с тегом «👥 Для групп».",
                    parse_mode="HTML")
            except Exception:
                pass


async def auto_ip_monitor(app):
    """Background task: every 60s check front IPs.
    In ISP mode — checks each ISP independently.
    In legacy mode — checks the single general IP."""
    global auto_ip_enabled, auto_ip_fail_count, auto_ip_down_count, auto_ip_state
    while True:
        try:
            await asyncio.sleep(AUTO_IP_CHECK_INTERVAL)
            # CN Online Watch — always runs regardless of auto IP state
            try:
                await _cn_watch_check(app)
            except Exception as e:
                print(f"[cn_watch] error: {e}")
            try:
                _sync_general_ip()
            except Exception as e:
                print(f"[auto_ip] general sync error: {e}")
            if not auto_ip_state.get("ovpn") and not auto_ip_state.get("pptp"):
                continue

            pool = load_ip_pool()
            if not pool:
                print("[auto_ip] pool empty, skip")
                continue

            try:
                await _auto_ip_check_groups(app, pool)
            except Exception as e:
                print(f"[auto_ip/groups] error: {e}")

            isp_mode = auto_ip_state.get("isp_mode", False)

            if isp_mode:
                # Check each ISP independently
                for isp in ISP_LIST:
                    current_ip = _get_current_isp_ip(isp)
                    if not current_ip:
                        continue
                    g_ips = group_ips()
                    isp_pool = [e for e in _pool_for_isp(pool, isp)
                                if e["ip"] not in g_ips or e["ip"] == current_ip]
                    if not isp_pool:
                        continue
                    new_ip, switch_reason = await _auto_ip_check_single(app, isp_pool, current_ip, isp)
                    if new_ip and switch_reason:
                        old_ip = current_ip
                        _apply_isp_ip(isp, new_ip)
                        # ISP mode: only update ISP-specific files, NOT general
                        rr_append_history(f"AUTO-{isp.upper()}: {old_ip} -> {new_ip} ({switch_reason})")
                        if switch_reason == "blocked":
                            aws_swap_bg(old_ip, "blocked")
                        auto_ip_fail_count[isp] = 0
                        auto_ip_down_count[isp] = 0
                        label_entry = next((e for e in pool if e["ip"] == new_ip), {})
                        label = label_entry.get("label", new_ip)
                        switched = [isp]
                        # One block, one replacement: if the other ISP sat on the
                        # same (shared) IP that just died and the new one is
                        # shared too, move it right now instead of letting it
                        # count its own failures and maybe pick a different IP.
                        if label_entry.get("isp", "all") == "all":
                            for other in ISP_LIST:
                                if other != isp and _get_current_isp_ip(other) == old_ip:
                                    _apply_isp_ip(other, new_ip)
                                    auto_ip_fail_count[other] = 0
                                    auto_ip_down_count[other] = 0
                                    rr_append_history(f"AUTO-{other.upper()}: {old_ip} -> {new_ip} "
                                                      f"(вместе с {isp.upper()}, общий IP)")
                                    switched.append(other)
                        isp_name = " + ".join(ISP_NAMES.get(i, i) for i in switched)
                        reason_text = "🚫 TM заблокировал" if switch_reason == "blocked" else "⚠️ Хостинг недоступен"
                        shared_note = ("\n🏢📡 Оба провайдера на одном общем IP."
                                       if label_entry.get("isp", "all") == "all" else "")
                        diag = await aws_diag_suffix(old_ip) if switch_reason == "hosting" else ""
                        try:
                            await app.bot.send_message(
                                ADMIN_ID,
                                f"🔄 <b>Авто-замена IP ({isp_name})</b>\n\n"
                                f"{reason_text}: <code>{old_ip}</code>{diag}\n"
                                f"✅ Новый IP: <code>{new_ip}</code> ({label}){shared_note}\n"
                                f"<i>Общий IP не изменён.</i>",
                                parse_mode="HTML"
                            )
                        except Exception:
                            pass
                        print(f"[auto_ip/{isp}] Switched {old_ip} -> {new_ip} (reason={switch_reason})")
                    elif not new_ip and switch_reason:
                        # All pool IPs for this ISP are down
                        auto_ip_fail_count[isp] = 0
                        auto_ip_down_count[isp] = 0
                        if switch_reason == "blocked":
                            aws_swap_bg(current_ip, "blocked")
                        try:
                            await app.bot.send_message(
                                ADMIN_ID,
                                f"🚨 <b>ВСЕ IP {ISP_NAMES.get(isp, isp).upper()} НЕДОСТУПНЫ!</b>\n"
                                f"Ни один запасной IP не прошёл проверку.",
                                parse_mode="HTML"
                            )
                        except Exception:
                            pass
            else:
                # Legacy single-IP mode
                current_ip = rr_read_file(RR_IP_FILE, "").strip()
                if not current_ip:
                    print("[auto_ip] current_ip empty, skip")
                    continue
                g_ips = group_ips()
                legacy_pool = [e for e in pool if (e["ip"] not in g_ips and e.get("isp") != "grp")
                               or e["ip"] == current_ip]
                new_ip, switch_reason = await _auto_ip_check_single(app, legacy_pool, current_ip, "")
                if new_ip and switch_reason:
                    old_ip = current_ip
                    changed = []
                    if auto_ip_state.get("ovpn"):
                        rr_write_file(RR_IP_FILE, new_ip + "\n")
                        changed.append("OVPN")
                    if auto_ip_state.get("pptp"):
                        rr_write_file(RR_PPTP_IP_FILE, new_ip + "\n")
                        changed.append("PPTP")
                        _rt = load_routers()
                        for _cn, _rv in _rt.items():
                            if _rv.get("vpn_type") == "pptp":
                                _rv["current_ip"] = new_ip
                        save_routers(_rt)
                    rr_append_history(f"AUTO: {old_ip} -> {new_ip} ({'+'.join(changed)}, {switch_reason})")
                    if switch_reason == "blocked":
                        aws_swap_bg(old_ip, "blocked")
                    auto_ip_fail_count["agts"] = 0
                    auto_ip_down_count["agts"] = 0
                    label_entry = next((e for e in pool if e["ip"] == new_ip), {})
                    label = label_entry.get("label", new_ip)
                    reason_text = "🚫 TM заблокировал" if switch_reason == "blocked" else "⚠️ Хостинг недоступен"
                    diag = await aws_diag_suffix(old_ip) if switch_reason == "hosting" else ""
                    try:
                        await app.bot.send_message(
                            ADMIN_ID,
                            f"🔄 <b>Авто-замена IP</b>\n\n"
                            f"{reason_text}: <code>{old_ip}</code>{diag}\n"
                            f"✅ Новый IP: <code>{new_ip}</code> ({label})\n"
                            f"Обновлено: {', '.join(changed)}\n"
                            f"Роутеры подхватят через RR.",
                            parse_mode="HTML"
                        )
                    except Exception:
                        pass
                    print(f"[auto_ip] Switched {old_ip} -> {new_ip} (reason={switch_reason})")
                elif not new_ip and switch_reason:
                    auto_ip_fail_count["agts"] = 0
                    auto_ip_down_count["agts"] = 0
                    if switch_reason == "blocked":
                        aws_swap_bg(current_ip, "blocked")
                    try:
                        await app.bot.send_message(
                            ADMIN_ID,
                            "🚨 <b>ВСЕ IP ИЗ ПУЛА НЕДОСТУПНЫ!</b>\n"
                            "Ни один запасной IP не прошёл проверку.",
                            parse_mode="HTML"
                        )
                    except Exception:
                        pass

        except Exception as e:
            import traceback
            print(f"[auto_ip] Error: {e}")
            traceback.print_exc()
            await asyncio.sleep(10)

# =====================================================================
#  DOMAIN MONITOR — check domain via ISP DNS from multiple routers
# =====================================================================
DOMAIN_CHECK_HOURS = [9, 12, 15, 18, 21]       # Ashgabat time
DOMAIN_CHECK_DNS   = AUTO_IP_TM_CHECK           # 217.174.235.161
DOMAIN_CHECK_COUNT = 4                          # check from N different routers
domain_monitor_last_status = {}                 # domain -> True/False
domain_monitor_last_hour = -1                   # last checked hour

def _domain_check_blocked(out: str, domain: str) -> bool:
    """Parse nslookup output: return True if domain appears blocked."""
    if not out:
        return True
    low = out.lower()
    if 'timed out' in low or 'таймаут' in low or \
       'connection timed out' in low or \
       'server can' in low or 'NXDOMAIN' in out:
        return True
    if 'Address' in out and domain in out:
        return False
    return True  # unexpected output = suspicious

async def domain_monitor(app):
    """Background task: at scheduled hours, nslookup from up to 4 routers.
    If ANY router resolves OK → domain is fine.
    Only if ALL show block → alert."""
    global domain_monitor_last_hour, domain_monitor_last_status
    while True:
        try:
            await asyncio.sleep(30)
            now_tm = datetime.now(TM_TZ)
            current_hour = now_tm.hour
            if current_hour not in DOMAIN_CHECK_HOURS:
                domain_monitor_last_hour = -1
                continue
            if current_hour == domain_monitor_last_hour:
                continue

            domains = rr_read_domains()
            if not domains:
                continue

            routers = load_routers()
            online = get_online_clients()
            # Collect up to DOMAIN_CHECK_COUNT online routers
            test_routers = []
            for cn in online:
                if cn in routers:
                    ip = get_router_ip(cn)
                    if ip:
                        test_routers.append((cn, ip, routers[cn]))
                        if len(test_routers) >= DOMAIN_CHECK_COUNT:
                            break
            if not test_routers:
                print("[domain_mon] no online routers for check")
                continue

            domain = domains[0]
            cmd = f"nslookup {domain} {DOMAIN_CHECK_DNS} 2>&1"
            domain_monitor_last_hour = current_hour
            time_str = now_tm.strftime("%H:%M")

            results = []  # (cn, ok_resolve, output)
            ssh_fails = 0
            found_ok = False
            for cn, ip, r in test_routers:
                ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd)
                if not ok:
                    # SSH failed (timeout/unreachable) — not a domain block
                    results.append((cn, False, f"(SSH недоступен)"))
                    ssh_fails += 1
                    continue
                if not _domain_check_blocked(out, domain):
                    results.append((cn, True, out))
                    found_ok = True
                    break  # one OK is enough
                else:
                    results.append((cn, False, out))

            prev = domain_monitor_last_status.get(domain)

            # If ALL routers had SSH failures, skip — can't tell anything about domain
            if ssh_fails == len(results) and not found_ok:
                print(f"[domain_mon] {domain} — all {ssh_fails} routers SSH unreachable, skip")
                continue

            domain_monitor_last_status[domain] = found_ok

            if found_ok:
                ok_cn = results[-1][0]
                await app.bot.send_message(
                    ADMIN_ID,
                    f"✅ Домен <code>{domain}</code> — доступен ({time_str})\n"
                    f"Проверено через: <b>{ok_cn}</b>",
                    parse_mode="HTML"
                )
                print(f"[domain_mon] {domain} OK at {time_str} (checked {len(results)} routers)")
            else:
                # All routers showed block
                details = "\n".join(
                    f"  ❌ {cn}: {out.strip()[:80]}" for cn, _, out in results
                )
                msg = (
                    f"🚨 <b>ДОМЕН ЗАБЛОКИРОВАН!</b>\n\n"
                    f"Домен: <code>{domain}</code>\n"
                    f"Время: {time_str}\n"
                    f"Проверено роутеров: {len(results)}\n\n"
                    f"<pre>{escape(details)}</pre>\n\n"
                    f"⚠️ Срочно смените домен!"
                )
                await app.bot.send_message(ADMIN_ID, msg, parse_mode="HTML")
                print(f"[domain_mon] {domain} BLOCKED at {time_str} ({len(results)} routers checked)")

        except Exception as e:
            print(f"[domain_mon] Error: {e}")
            await asyncio.sleep(60)

# =====================================================================
#  AWS LIGHTSAIL — accounts, API wrappers, pool sync
# =====================================================================
# Fronts on AWS Lightsail can get a fresh IP on the SAME instance: the
# static IP is detached, a new one attached, the old one released. Disk,
# root password and GOST rules stay. Accounts (keys) are added from the
# bot and kept in AWS_ACCOUNTS_FILE (0600, never logged, never shown in
# full). boto3 is imported lazily: git pull does not install packages, so
# a missing boto3 must not stop the bot — the AWS menu offers to install it.
AWS_ACCOUNTS_FILE = "/root/monitor_bot/aws_accounts.json"
AWS_DEFAULT_REGION = "eu-central-1"
_AWS_ACCESS_RE = re.compile(r"^(AKIA|ASIA)[A-Z0-9]{16}$")
_AWS_REGION_RE = re.compile(r"^[a-z]{2}(-[a-z]+)+-\d$")


def _aws_boto3():
    """boto3 module or None if it is not installed."""
    try:
        import boto3  # noqa: F401
        return boto3
    except Exception:
        return None


def load_aws_accounts() -> list:
    """[{"id", "note", "access_key", "secret_key", "regions": [...], "added"}]"""
    try:
        with open(AWS_ACCOUNTS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, list) else []
    except Exception:
        return []


def save_aws_accounts(accounts: list):
    atomic_write(AWS_ACCOUNTS_FILE, json.dumps(accounts, ensure_ascii=False, indent=1), mode=0o600)


def aws_account(acc_id: str):
    return next((a for a in load_aws_accounts() if a.get("id") == acc_id), None)


def _aws_mask(key: str) -> str:
    key = key or ""
    return f"…{key[-4:]}" if len(key) > 4 else "…"


def _aws_err(e) -> str:
    """Short readable error from a boto3/botocore exception. Never contains keys."""
    resp = getattr(e, "response", None)
    if isinstance(resp, dict):
        err = resp.get("Error") or {}
        code, msg = err.get("Code", ""), err.get("Message", "")
        if code or msg:
            return f"[{code}] {msg}".strip()
    return f"{type(e).__name__}: {e}"[:300]


def _ls_client(acc: dict, region: str):
    boto3 = _aws_boto3()
    if boto3 is None:
        raise RuntimeError("boto3 не установлен")
    return boto3.client(
        "lightsail", region_name=region,
        aws_access_key_id=acc["access_key"],
        aws_secret_access_key=acc["secret_key"],
    )


def _ls_paged(fn, key: str) -> list:
    """Collect all pages of a Lightsail get_* call (pageToken based)."""
    out, token = [], None
    while True:
        resp = fn(pageToken=token) if token else fn()
        out.extend(resp.get(key, []))
        token = resp.get("nextPageToken")
        if not token:
            return out


def aws_list_instances(acc: dict, region: str) -> list:
    """[{"instance", "ip", "state", "static_ip_name"}] for one account/region.
    Raises on API error (caller reports it)."""
    c = _ls_client(acc, region)
    statics = _ls_paged(c.get_static_ips, "staticIps")
    by_inst = {s.get("attachedTo"): s.get("name") for s in statics if s.get("isAttached")}
    out = []
    for inst in _ls_paged(c.get_instances, "instances"):
        name = inst.get("name", "")
        out.append({
            "instance": name,
            "ip": inst.get("publicIpAddress", "") or "",
            "state": (inst.get("state") or {}).get("name", ""),
            "static_ip_name": by_inst.get(name),
        })
    return out


def aws_check_account(acc: dict) -> tuple:
    """(ok, text). Lists instances in every region of the account — proves the
    keys work AND have Lightsail rights."""
    try:
        total = 0
        for region in acc.get("regions") or [AWS_DEFAULT_REGION]:
            total += len(aws_list_instances(acc, region))
        return True, f"серверов: {total}"
    except Exception as e:
        return False, _aws_err(e)


# Regions where Lightsail exists (opt-in ones like eu-south-2 only answer once
# the account enabled them — an error there is simply skipped).
AWS_LS_REGIONS = [
    "us-east-1", "us-east-2", "us-west-2", "ca-central-1",
    "eu-west-1", "eu-west-2", "eu-west-3", "eu-central-1", "eu-north-1", "eu-south-2",
    "ap-southeast-1", "ap-southeast-2", "ap-northeast-1", "ap-northeast-2", "ap-south-1",
]


AWS_REGION_LABELS = {
    "us-east-1": "🇺🇸 N. Virginia", "us-east-2": "🇺🇸 Ohio", "us-west-2": "🇺🇸 Oregon",
    "ca-central-1": "🇨🇦 Canada", "eu-west-1": "🇮🇪 Ireland", "eu-west-2": "🇬🇧 London",
    "eu-west-3": "🇫🇷 Paris", "eu-central-1": "🇩🇪 Frankfurt", "eu-north-1": "🇸🇪 Stockholm",
    "eu-south-2": "🇪🇸 Spain", "ap-southeast-1": "🇸🇬 Singapore", "ap-southeast-2": "🇦🇺 Sydney",
    "ap-northeast-1": "🇯🇵 Tokyo", "ap-northeast-2": "🇰🇷 Seoul", "ap-south-1": "🇮🇳 Mumbai",
}


def aws_region_label(code: str, with_code: bool = False) -> str:
    """'eu-central-1' -> '🇩🇪 Frankfurt' (or '🇩🇪 Frankfurt — eu-central-1')."""
    name = AWS_REGION_LABELS.get(code)
    if not name:
        return code
    return f"{name} — {code}" if with_code else name


def aws_discover_regions(acc: dict) -> tuple:
    """Ask every Lightsail region in parallel which ones hold servers.
    Returns (True, [regions with servers], total) or (False, error, 0) when
    no region answered at all (bad keys / no rights)."""
    from concurrent.futures import ThreadPoolExecutor

    def probe(region):
        try:
            return region, len(aws_list_instances(acc, region)), ""
        except Exception as e:
            return region, None, _aws_err(e)

    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(probe, AWS_LS_REGIONS))
    answered = [(r, n) for r, n, _ in results if n is not None]
    if not answered:
        errs = [e for _, n, e in results if n is None]
        main = next((e for e in errs if "UnrecognizedClient" in e or "InvalidSignature" in e
                     or "AccessDenied" in e or "SignatureDoesNotMatch" in e), errs[0] if errs else "нет ответа")
        return False, main, 0
    found = [r for r in AWS_LS_REGIONS if any(r == a and n > 0 for a, n in answered)]
    return True, found, sum(n for _, n in answered)


# --- static IP operations (used by the swap engine, stage 4) ---

def aws_allocate_static_ip(acc: dict, region: str, name: str) -> tuple:
    """(ok, ip | error)."""
    try:
        c = _ls_client(acc, region)
        c.allocate_static_ip(staticIpName=name)
        ip = c.get_static_ip(staticIpName=name)["staticIp"].get("ipAddress", "")
        return True, ip
    except Exception as e:
        return False, _aws_err(e)


def aws_list_static_ips(acc: dict, region: str) -> tuple:
    """(ok, [{"name", "ip", "attached_to"}] | error)."""
    try:
        c = _ls_client(acc, region)
        return True, [{"name": s.get("name", ""), "ip": s.get("ipAddress", ""),
                       "attached_to": s.get("attachedTo") if s.get("isAttached") else None}
                      for s in _ls_paged(c.get_static_ips, "staticIps")]
    except Exception as e:
        return False, _aws_err(e)


def aws_attach_static_ip(acc: dict, region: str, name: str, instance: str) -> tuple:
    try:
        _ls_client(acc, region).attach_static_ip(staticIpName=name, instanceName=instance)
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


def aws_detach_static_ip(acc: dict, region: str, name: str) -> tuple:
    try:
        _ls_client(acc, region).detach_static_ip(staticIpName=name)
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


def aws_release_static_ip(acc: dict, region: str, name: str) -> tuple:
    try:
        _ls_client(acc, region).release_static_ip(staticIpName=name)
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


# --- pool ↔ AWS sync ---

def aws_fetch_all() -> tuple:
    """Blocking: ask AWS for every account/region.
    Returns (instances, errors):
      instances = [{"account", "region", "instance", "ip", "state", "static_ip_name"}]
      errors    = [(account_note, region, text)]"""
    instances, errors = [], []
    for acc in load_aws_accounts():
        for region in acc.get("regions") or [AWS_DEFAULT_REGION]:
            try:
                for it in aws_list_instances(acc, region):
                    instances.append({"account": acc["id"], "region": region, **it})
            except Exception as e:
                errors.append((acc.get("note") or acc["id"], region, _aws_err(e)))
    return instances, errors


def aws_apply_sync(instances: list) -> dict:
    """Bind pool entries to Lightsail instances and follow IPs changed outside
    the bot. The binding key is account+region+instance, never IP or label.

    Pass 1: an entry already bound whose instance now shows another IP
            (changed by hand, e.g. in allzadaca) -> pool_replace_ip.
    Pass 2: bind every pool entry whose IP is the public IP of an instance;
            refresh static_ip_name on bound entries.
    Returns a report dict."""
    rep = {"moved": [], "linked": [], "missing": [], "unpooled": []}
    by_key = {(i["account"], i["region"], i["instance"]): i for i in instances}

    for e in load_ip_pool():
        a = e.get("aws")
        if not a:
            continue
        it = by_key.get((a.get("account"), a.get("region"), a.get("instance")))
        if it is None:
            rep["missing"].append((e["ip"], e.get("label", ""), a.get("instance", "")))
            continue
        if it["ip"] and it["ip"] != e["ip"]:
            pool_ips = {x["ip"] for x in load_ip_pool()}
            if it["ip"] not in pool_ips:
                pool_replace_ip(e["ip"], it["ip"], "(сверка AWS)")
                rep["moved"].append((e["ip"], it["ip"], e.get("label", "")))

    pool = load_ip_pool()
    by_ip = {i["ip"]: i for i in instances if i["ip"]}
    changed = False
    for e in pool:
        it = by_ip.get(e["ip"])
        if not it:
            continue
        link = {"account": it["account"], "region": it["region"],
                "instance": it["instance"], "static_ip_name": it["static_ip_name"]}
        if e.get("aws") != link:
            if not e.get("aws"):
                rep["linked"].append((e["ip"], e.get("label", "")))
            e["aws"] = link
            changed = True
    if changed:
        save_ip_pool(pool)

    pool_ips = {e["ip"] for e in load_ip_pool()}
    for it in instances:
        if it["ip"] and it["ip"] not in pool_ips:
            rep["unpooled"].append((it["ip"], it["instance"], it["account"]))
    return rep


# --- AWS IP blacklist ---
# Three sections: "blocked" and "shaping" hold single IPs (the bot adds them
# itself when it drops an IP), "subnets" holds CIDRs typed by hand. When AWS
# hands out a new static IP, bl_hit() decides whether it is thrown back.
AWS_BL_FILE = "/root/monitor_bot/aws_blacklist.json"
AWS_BL_SECTIONS = {
    "blocked": "🔴 Блокнутые",
    "shaping": "🐌 Шейпинг",
    "subnets": "🌐 Подсети",
}


def _bl_load() -> dict:
    try:
        with open(AWS_BL_FILE, encoding="utf-8") as f:
            d = json.load(f)
        if not isinstance(d, dict):
            d = {}
    except Exception:
        d = {}
    for sec in AWS_BL_SECTIONS:
        if not isinstance(d.get(sec), list):
            d[sec] = []
    return d


def _bl_save(d: dict):
    atomic_write(AWS_BL_FILE, json.dumps(d, ensure_ascii=False, indent=1))


def _bl_norm_ip(text: str):
    """'1.2.3.4' or '1.2.3.4/32' -> '1.2.3.4'; anything else -> None."""
    import ipaddress
    t = (text or "").strip()
    try:
        net = ipaddress.ip_network(t, strict=False)
    except ValueError:
        return None
    if net.num_addresses != 1:
        return None
    return str(net.network_address)


def _bl_norm_cidr(text: str):
    """'18.184.0.0/16' -> same; '1.2.3.5/16' -> '1.2.0.0/16'; '1.2.3.4' -> '1.2.3.4/32'."""
    import ipaddress
    try:
        return str(ipaddress.ip_network((text or "").strip(), strict=False))
    except ValueError:
        return None


def bl_add(value: str, section: str, note: str = "") -> bool:
    """Add one IP (blocked/shaping) or CIDR (subnets). False if invalid or
    already in that section."""
    if section not in AWS_BL_SECTIONS:
        return False
    d = _bl_load()
    if section == "subnets":
        cidr = _bl_norm_cidr(value)
        if not cidr or cidr in d["subnets"]:
            return False
        d["subnets"].append(cidr)
    else:
        ip = _bl_norm_ip(value)
        if not ip or any(x.get("ip") == ip for x in d[section]):
            return False
        d[section].append({"ip": ip, "ts": int(time.time()), "note": note})
    _bl_save(d)
    return True


def bl_hit(ip: str):
    """Why `ip` must not be used: a short reason string, or None if clean."""
    import ipaddress
    norm = _bl_norm_ip(ip)
    if not norm:
        return None
    d = _bl_load()
    for sec in ("blocked", "shaping"):
        if any(x.get("ip") == norm for x in d[sec]):
            return AWS_BL_SECTIONS[sec]
    addr = ipaddress.ip_address(norm)
    for cidr in d["subnets"]:
        try:
            net = ipaddress.ip_network(cidr, strict=False)
        except ValueError:
            continue
        if addr.version == net.version and addr in net:
            return f"подсеть {cidr}"
    return None


def _bl_items(d: dict, section: str) -> list:
    """Display strings, in stored order (index i+1 = number shown to the user)."""
    if section == "subnets":
        return list(d["subnets"])
    out = []
    for x in d[section]:
        when = datetime.fromtimestamp(x.get("ts", 0), TM_TZ).strftime("%d.%m %H:%M") if x.get("ts") else ""
        extra = " · ".join(v for v in (x.get("note", ""), when) if v)
        out.append(f"{x.get('ip', '?')}" + (f" ({extra})" if extra else ""))
    return out


def bl_remove_indices(section: str, indices: list) -> int:
    """Remove entries by 1-based number. Returns how many were removed."""
    d = _bl_load()
    keep = set(range(1, len(d[section]) + 1)) - set(indices)
    before = len(d[section])
    d[section] = [x for i, x in enumerate(d[section], 1) if i in keep]
    _bl_save(d)
    return before - len(d[section])


def bl_clear(section: str):
    d = _bl_load()
    d[section] = []
    _bl_save(d)


async def aws_bl_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, note: str = ""):
    q = update.callback_query
    d = _bl_load()
    lines = ["🚫 <b>Чёрный список IP (AWS)</b>",
             "IP из этого списка бот не поставит на сервер при замене — сразу освободит и закажет следующий.",
             ""]
    for sec, title in AWS_BL_SECTIONS.items():
        lines.append(f"{title}: <b>{len(d[sec])}</b>")
    if note:
        lines += ["", note]
    kb = [[InlineKeyboardButton(f"{title} ({len(d[sec])})", callback_data=f"aws_bl_sec:{sec}")]
          for sec, title in AWS_BL_SECTIONS.items()]
    kb.append([InlineKeyboardButton("◀️ AWS", callback_data="aws_menu")])
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def aws_bl_section(update: Update, context: ContextTypes.DEFAULT_TYPE, section: str, note: str = ""):
    q = update.callback_query
    if section not in AWS_BL_SECTIONS:
        await aws_bl_menu(update, context)
        return
    items = _bl_items(_bl_load(), section)
    lines = [f"<b>{AWS_BL_SECTIONS[section]}</b> — {len(items)}", ""]
    if items:
        shown = items[-100:]
        first = len(items) - len(shown) + 1
        if first > 1:
            lines.append(f"… ещё {first - 1} старых выше")
        lines += [f"{first + i}. <code>{escape(s)}</code>" for i, s in enumerate(shown)]
    else:
        lines.append("Пусто.")
    if note:
        lines += ["", note]
    kb = [[InlineKeyboardButton("➕ Добавить", callback_data=f"aws_bl_add:{section}"),
           InlineKeyboardButton("➖ Удалить", callback_data=f"aws_bl_del:{section}")],
          [InlineKeyboardButton("🧹 Очистить раздел", callback_data=f"aws_bl_clr:{section}")],
          [InlineKeyboardButton("◀️ Чёрный список", callback_data="aws_bl")]]
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def aws_bl_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE, section: str):
    q = update.callback_query
    _clear_awaits(context)
    context.user_data['await_aws_bl_add'] = section
    hint = ("подсети через пробел или с новой строки, например:\n<code>18.184.0.0/16 3.120.0.0/14</code>"
            if section == "subnets" else
            "IP через пробел или с новой строки, например:\n<code>3.79.160.218 18.159.62.12</code>")
    await safe_edit_text(q, context, f"➕ <b>{AWS_BL_SECTIONS[section]}</b>\n\nПришлите {hint}",
                         parse_mode="HTML",
                         reply_markup=_aws_back_kb(f"aws_bl_sec:{section}", "❌ Отмена"))


async def aws_bl_add_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    section = context.user_data.pop('await_aws_bl_add', None)
    parts = [p for p in re.split(r"[\s,;]+", (update.message.text or "").strip()) if p]
    added, dup, bad = [], [], []
    for p in parts:
        norm = _bl_norm_cidr(p) if section == "subnets" else _bl_norm_ip(p)
        if not norm:
            bad.append(p)
        elif bl_add(norm, section, "вручную"):
            added.append(norm)
        else:
            dup.append(norm)
    lines = []
    if added:
        lines.append(f"✅ Добавлено: {len(added)}")
    if dup:
        lines.append(f"↩️ Уже были: {', '.join(dup)}")
    if bad:
        what = "подсеть" if section == "subnets" else "один IP"
        lines.append(f"⚠️ Не распознано (ожидался {what}): {', '.join(bad)}")
    await update.message.reply_text("\n".join(lines) or "Ничего не добавлено.",
                                    reply_markup=_aws_back_kb(f"aws_bl_sec:{section}", "◀️ К разделу"))


async def aws_bl_del_start(update: Update, context: ContextTypes.DEFAULT_TYPE, section: str):
    q = update.callback_query
    n = len(_bl_load()[section])
    if not n:
        await aws_bl_section(update, context, section, "Раздел пуст.")
        return
    _clear_awaits(context)
    context.user_data['await_aws_bl_del'] = section
    await safe_edit_text(q, context,
        f"➖ <b>{AWS_BL_SECTIONS[section]}</b>\n\nПришлите номера для удаления: "
        f"<code>3</code>, <code>1 4 7</code>, <code>2-5</code>",
        parse_mode="HTML", reply_markup=_aws_back_kb(f"aws_bl_sec:{section}", "❌ Отмена"))


async def aws_bl_del_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    section = context.user_data.pop('await_aws_bl_del', None)
    n = len(_bl_load()[section])
    idx, errors = parse_bulk_selection(update.message.text or "", n)
    if errors or not idx:
        context.user_data['await_aws_bl_del'] = section
        await update.message.reply_text("⚠️ " + "; ".join(errors or ["Нет номеров."]) + "\nЕщё раз:",
                                        reply_markup=_aws_back_kb(f"aws_bl_sec:{section}", "❌ Отмена"))
        return
    removed = bl_remove_indices(section, idx)
    await update.message.reply_text(f"🗑 Удалено: {removed}",
                                    reply_markup=_aws_back_kb(f"aws_bl_sec:{section}", "◀️ К разделу"))


async def aws_bl_clear(update: Update, context: ContextTypes.DEFAULT_TYPE, section: str, confirmed: bool):
    q = update.callback_query
    if not confirmed:
        n = len(_bl_load()[section])
        await safe_edit_text(q, context,
            f"🧹 Очистить <b>{AWS_BL_SECTIONS[section]}</b> ({n} шт.)?",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Да, очистить", callback_data=f"aws_bl_clryes:{section}")],
                [InlineKeyboardButton("◀️ Нет", callback_data=f"aws_bl_sec:{section}")]]))
        return
    bl_clear(section)
    await aws_bl_section(update, context, section, "🧹 Раздел очищен.")


# --- swap engine: new static IP on the SAME instance ---
AWS_SWAP_LOG_FILE = "/root/monitor_bot/aws_swap_log.json"
AWS_SETTINGS_FILE = "/root/monitor_bot/aws_settings.json"
AWS_SWAP_MAX_ATTEMPTS = 20
AWS_SWAP_SETTLE_S = 20          # wait after attach before probing the new IP
AWS_OWN_IP_PREFIX = "rr-ip-"    # static IPs this bot allocates (only these get swept)
AWS_REASONS = {"blocked": "блокировка", "shaping": "шейпинг", "manual": "вручную"}
aws_swapping = set()            # (account, region, instance) being swapped right now
aws_swapping_ips = set()        # every address those swaps touched (old one and candidates)


def aws_settings() -> dict:
    try:
        with open(AWS_SETTINGS_FILE, encoding="utf-8") as f:
            d = json.load(f)
        if not isinstance(d, dict):
            d = {}
    except Exception:
        d = {}
    d.setdefault("autoswap", False)
    return d


def aws_save_settings(d: dict):
    # holds the root password for new servers
    atomic_write(AWS_SETTINGS_FILE, json.dumps(d, ensure_ascii=False), mode=0o600)


def _aws_key(link: dict) -> tuple:
    return (link.get("account"), link.get("region"), link.get("instance"))


def aws_is_swapping(ip: str) -> bool:
    """True while the instance behind pool IP `ip` is getting a new address.
    Auto IP / shaping must not pick such an IP as a spare."""
    if ip in aws_swapping_ips:
        return True
    e = next((x for x in load_ip_pool() if x["ip"] == ip), None)
    return bool(e and e.get("aws") and _aws_key(e["aws"]) in aws_swapping)


def _aws_log_add(entry: dict):
    try:
        with open(AWS_SWAP_LOG_FILE, encoding="utf-8") as f:
            log = json.load(f)
        if not isinstance(log, list):
            log = []
    except Exception:
        log = []
    log.append(entry)
    atomic_write(AWS_SWAP_LOG_FILE, json.dumps(log[-200:], ensure_ascii=False))


def _pool_set_static_name(ip: str, name):
    pool = load_ip_pool()
    for e in pool:
        if e["ip"] == ip and e.get("aws"):
            e["aws"]["static_ip_name"] = name
    save_ip_pool(pool)


async def aws_swap_ip(old_ip: str, reason: str, progress=None) -> dict:
    """Give the instance behind pool IP `old_ip` a working new static IP.

    reason: "blocked" | "shaping" | "manual". Automatic reasons run only when
    autoswap is on; "manual" always runs. progress: optional async fn(line).

    Per attempt: pick a free static IP of the same account/region that is not
    blacklisted (allocate one if there is none) -> detach the current one ->
    attach the new one -> release the old one -> pool_replace_ip (pool, ISP
    files, IP groups, GOST follow) -> wait -> probe from the server by root
    password (check_front_status). blocked -> blacklist it and try again;
    front_down twice -> stop (the server, not the IP, is the problem).

    Returns {"ok", "skipped", "old_ip", "new_ip", "attempts", "tried", "error", "label"}."""
    res = {"ok": False, "skipped": False, "old_ip": old_ip, "new_ip": old_ip,
           "attempts": 0, "tried": [], "error": "", "label": "", "reason": reason}

    async def say(line):
        if progress:
            try:
                await progress(line)
            except Exception:
                pass

    entry = next((e for e in load_ip_pool() if e["ip"] == old_ip), None)
    if not entry or not entry.get("aws"):
        res.update(skipped=True, error="IP не привязан к AWS")
        return res
    res["label"] = entry.get("label", "")
    if reason != "manual" and not aws_settings().get("autoswap"):
        res.update(skipped=True, error="автозамена AWS выключена")
        return res
    link = dict(entry["aws"])
    key = _aws_key(link)
    if key in aws_swapping:
        res.update(skipped=True, error="замена этого сервера уже идёт")
        return res
    acc = aws_account(link.get("account"))
    if not acc:
        res.update(skipped=True, error="аккаунт AWS не найден в боте")
        return res
    region, instance = link["region"], link["instance"]
    user, pwd = entry.get("ssh_user", "root"), entry.get("ssh_pass", "")
    label = res["label"]

    aws_swapping.add(key)
    touched = {old_ip}
    aws_swapping_ips.add(old_ip)
    started = time.time()
    try:
        if reason in ("blocked", "shaping"):
            bl_add(old_ip, reason, label)
        current_ip = old_ip
        seen = {old_ip}
        skip_names = set()
        settle = AWS_SWAP_SETTLE_S

        for attempt in range(1, AWS_SWAP_MAX_ATTEMPTS + 1):
            res["attempts"] = attempt
            ok, statics = await asyncio.to_thread(aws_list_static_ips, acc, region)
            if not ok:
                res["error"] = f"AWS: {statics}"
                return res
            attached = next((s for s in statics if s["attached_to"] == instance), None)
            spare = next((s for s in statics if not s["attached_to"]
                          and s["name"] not in skip_names), None)
            ours = False
            if spare:
                cand = spare
                await say(f"[{attempt}] 🔁 Беру свободный {cand['ip']}")
            else:
                name = AWS_OWN_IP_PREFIX + os.urandom(4).hex()
                ok, ip = await asyncio.to_thread(aws_allocate_static_ip, acc, region, name)
                if not ok:
                    res["error"] = f"не удалось заказать IP: {ip}"
                    return res
                cand, ours = {"name": name, "ip": ip, "attached_to": None}, True
                await say(f"[{attempt}] 📦 Заказан {ip}")

            why = bl_hit(cand["ip"]) or ("уже был в этой замене" if cand["ip"] in seen else "")
            if why:
                res["tried"].append((cand["ip"], why))
                await say(f"[{attempt}] 🚫 {cand['ip']} — {why}, отбрасываю")
                skip_names.add(cand["name"])
                if ours:
                    await asyncio.to_thread(aws_release_static_ip, acc, region, cand["name"])
                continue
            seen.add(cand["ip"])
            touched.add(cand["ip"])
            aws_swapping_ips.add(cand["ip"])

            if attached:
                ok, err = await asyncio.to_thread(aws_detach_static_ip, acc, region, attached["name"])
                if not ok:
                    if ours:
                        await asyncio.to_thread(aws_release_static_ip, acc, region, cand["name"])
                    res["error"] = f"не удалось отвязать {attached['ip']}: {err}"
                    return res
            ok, err = await asyncio.to_thread(aws_attach_static_ip, acc, region, cand["name"], instance)
            if not ok:
                if attached:   # put the old one back so the server keeps an address
                    await asyncio.to_thread(aws_attach_static_ip, acc, region, attached["name"], instance)
                if ours:
                    await asyncio.to_thread(aws_release_static_ip, acc, region, cand["name"])
                res["error"] = f"не удалось привязать {cand['ip']}: {err}"
                return res
            if attached:
                await asyncio.to_thread(aws_release_static_ip, acc, region, attached["name"])

            pool_replace_ip(current_ip, cand["ip"], f"(AWS {AWS_REASONS.get(reason, reason)}, попытка {attempt})")
            _pool_set_static_name(cand["ip"], cand["name"])
            current_ip = res["new_ip"] = cand["ip"]
            await say(f"[{attempt}] ⏳ {cand['ip']} на сервере, жду {settle} с и проверяю...")

            await asyncio.sleep(settle)
            status, _ = await asyncio.to_thread(check_front_status, cand["ip"], user, pwd)
            if status == "front_down":
                await say(f"[{attempt}] ⏳ Пока нет SSH, жду ещё {settle} с...")
                await asyncio.sleep(settle)
                status, _ = await asyncio.to_thread(check_front_status, cand["ip"], user, pwd)
            if status == "ok":
                res["tried"].append((cand["ip"], "рабочий"))
                res["ok"] = True
                return res
            if status == "front_down":
                res["tried"].append((cand["ip"], "нет SSH"))
                res["error"] = (f"после смены IP на {cand['ip']} сервер недоступен по SSH — "
                                f"похоже, проблема не в IP")
                return res
            res["tried"].append((cand["ip"], "заблокирован"))
            bl_add(cand["ip"], "blocked", label)
            await say(f"[{attempt}] 🔴 {cand['ip']} тоже заблокирован, дальше...")

        res["error"] = f"{AWS_SWAP_MAX_ATTEMPTS} попыток без рабочего IP"
        return res
    except Exception as e:
        res["error"] = f"сбой: {_aws_err(e)}"
        return res
    finally:
        aws_swapping.discard(key)
        aws_swapping_ips.difference_update(touched)
        _aws_log_add({"ts": int(started), "dur": int(time.time() - started), "label": label,
                      "reason": reason, "old": old_ip, "new": res["new_ip"], "ok": res["ok"],
                      "skipped": res["skipped"], "attempts": res["attempts"],
                      "tried": res["tried"], "error": res["error"]})


def aws_result_text(res: dict) -> str:
    lb = f" ({escape(res['label'])})" if res.get("label") else ""
    why = AWS_REASONS.get(res.get("reason"), res.get("reason", ""))
    if res["ok"]:
        return (f"☁️ <b>AWS: IP заменён</b>{lb}\n<code>{res['old_ip']}</code> ({why}) → "
                f"<code>{res['new_ip']}</code>\nПопыток: {res['attempts']}")
    if res["skipped"]:
        return f"☁️ AWS{lb}: замена не запускалась — {escape(res['error'])}"
    tried = "\n".join(f"  • <code>{ip}</code> — {escape(w)}" for ip, w in res["tried"][-20:])
    return (f"⚠️ <b>AWS: рабочий IP не найден</b>{lb}\n"
            f"Было: <code>{res['old_ip']}</code> ({why}) · сейчас на сервере: <code>{res['new_ip']}</code>\n"
            f"Причина: {escape(res['error'])}\n" + (f"Пробовали:\n{tried}" if tried else ""))


async def aws_static_sweeper(app):
    """Once a day release static IPs that THIS bot allocated (rr-ip-*) and that
    are attached to nothing — left over after a crash or a restart mid-swap.
    IPs bought by hand (allzadaca etc.) are never touched."""
    global _aws_app
    _aws_app = app
    await asyncio.sleep(600)
    while True:
        released = []
        for acc in load_aws_accounts():
            for region in acc.get("regions") or [AWS_DEFAULT_REGION]:
                ok, statics = await asyncio.to_thread(aws_list_static_ips, acc, region)
                if not ok:
                    continue
                for s in statics:
                    if s["attached_to"] or not s["name"].startswith(AWS_OWN_IP_PREFIX):
                        continue
                    if any(k[0] == acc["id"] and k[1] == region for k in aws_swapping):
                        continue   # a swap in this account/region may be using it right now
                    ok2, _ = await asyncio.to_thread(aws_release_static_ip, acc, region, s["name"])
                    if ok2:
                        released.append(f"{acc.get('note', acc['id'])}: {s['ip']}")
        if released:
            try:
                await app.bot.send_message(ADMIN_ID, "🧹 AWS: освобождены висящие IP бота:\n" +
                                           "\n".join(released))
            except Exception:
                pass
        await asyncio.sleep(24 * 3600)


async def aws_swap_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    pool = [e for e in load_ip_pool() if e.get("aws")]
    kb = []
    for i, e in enumerate(load_ip_pool()):
        if not e.get("aws"):
            continue
        busy = " ⏳" if _aws_key(e["aws"]) in aws_swapping else ""
        kb.append([InlineKeyboardButton(f"{e['ip']} ({e.get('label', '')}){busy}",
                                        callback_data=f"aws_sw:{i}")])
    kb.append([InlineKeyboardButton("◀️ AWS", callback_data="aws_menu")])
    text = ("🔁 <b>Заменить IP через AWS</b>\nВыберите сервер. Новый IP будет поставлен на этот же "
            "сервер, старый — освобождён." if pool else "Нет серверов, привязанных к AWS.")
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


def _aws_pool_entry_by_index(idx: str):
    pool = load_ip_pool()
    try:
        e = pool[int(idx)]
    except (ValueError, IndexError):
        return None
    return e if e.get("aws") else None


async def aws_swap_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: str):
    q = update.callback_query
    e = _aws_pool_entry_by_index(idx)
    if not e:
        await aws_swap_menu(update, context)
        return
    await safe_edit_text(q, context,
        f"🔁 Заменить IP <code>{e['ip']}</code> ({escape(e.get('label', ''))})?\n\n"
        f"Старый IP будет освобождён в AWS (в чёрный список не попадёт). Если он сейчас у кого-то "
        f"в работе — роутеры перейдут на новый вместе с ним.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да, заменить", callback_data=f"aws_swyes:{e['ip']}")],
            [InlineKeyboardButton("◀️ Нет", callback_data="aws_swap")]]))


async def aws_swap_run(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    log = [f"🔁 Замена {ip}..."]

    async def progress(line):
        log.append(line)
        await safe_edit_text(q, context, "\n".join(log[-14:]))

    await safe_edit_text(q, context, log[0])
    res = await aws_swap_ip(ip, "manual", progress)
    await safe_edit_text(q, context, aws_result_text(res), parse_mode="HTML",
                         reply_markup=_aws_back_kb())


async def aws_rootpw_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    _clear_awaits(context)
    context.user_data['await_aws_rootpw'] = True
    cur = aws_root_password()
    state = f"сейчас задан ({len(cur)} симв.)" if cur else "сейчас НЕ задан"
    await safe_edit_text(q, context,
        f"🔑 <b>Пароль root для новых серверов</b> — {state}.\n\n"
        f"Пришлите новый пароль (8–64 символа, без пробелов). Сообщение будет сразу удалено.\n"
        f"Действует только для серверов, созданных после смены.",
        parse_mode="HTML", reply_markup=_aws_back_kb("aws_menu", "❌ Отмена"))


async def aws_rootpw_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_aws_rootpw', None)
    pw = (update.message.text or "").strip()
    try:
        await update.message.delete()
    except Exception:
        pass
    if not (8 <= len(pw) <= 64) or any(ch.isspace() for ch in pw):
        context.user_data['await_aws_rootpw'] = True
        await update.message.reply_text("Сообщение удалено. Нужно 8–64 символа без пробелов. Ещё раз:",
                                        reply_markup=_aws_back_kb("aws_menu", "❌ Отмена"))
        return
    d = aws_settings()
    d["root_password"] = pw
    aws_save_settings(d)
    await update.message.reply_text("✅ Сообщение удалено, пароль root для новых серверов сохранён.",
                                    reply_markup=_aws_back_kb())


def _aws_new_summary(n: dict) -> str:
    acc = aws_account(n.get("acc", "")) or {}
    b = next((x for x in AWS_BUNDLES if x[0] == n.get("bundle")), (None, None, "?"))
    setup = {"gost": "🌐 GOST", "ipt": "🔀 iptables", "none": "без настройки"}.get(n.get("setup"), "?")
    if n.get("setup") in ("gost", "ipt") and n.get("tpl", -1) >= 0:
        tpls = load_gost_templates() if n["setup"] == "gost" else load_fwd_templates()
        if n["tpl"] < len(tpls):
            setup += f" · шаблон «{escape(tpls[n['tpl']].get('name', ''))}»"
    region = aws_region_label(n["region"], True) if n.get("region") else "?"
    return (f"Аккаунт: <b>{escape(acc.get('note', '?'))}</b>\nРегион: {region}\n"
            f"Тариф: {b[2]}\nНастройка: {setup}" +
            (f"\nНазвание: <b>{escape(n['label'])}</b>" if n.get("label") else ""))


async def aws_new_step(update: Update, context: ContextTypes.DEFAULT_TYPE, step: str, value: str = ""):
    """Create-server wizard: acc -> region -> bundle -> setup -> [template] -> label -> confirm."""
    q = update.callback_query
    cancel = [InlineKeyboardButton("❌ Отмена", callback_data="aws_menu")]
    n = context.user_data.setdefault('aws_new', {})
    if step == "start":
        context.user_data['aws_new'] = n = {}
        if _aws_boto3() is None:
            await aws_menu(update, context, "⚠️ Сначала установите boto3.")
            return
        if not aws_root_password():
            await aws_menu(update, context, "⚠️ Сначала задайте «🔑 Пароль root для новых серверов».")
            return
        accounts = load_aws_accounts()
        if not accounts:
            await aws_menu(update, context, "Нет аккаунтов — добавьте хотя бы один.")
            return
        kb = [[InlineKeyboardButton(f"{aws_acc_mark(a['id'])} {a.get('note', a['id'])}",
                                    callback_data=f"aws_new_acc:{a['id']}")] for a in accounts]
        await safe_edit_text(q, context, "➕ <b>Новый сервер</b>\n\nШаг 1/5. Аккаунт:", parse_mode="HTML",
                             reply_markup=InlineKeyboardMarkup(kb + [cancel]))
        return
    if step == "acc":
        acc = aws_account(value)
        if not acc:
            await aws_new_step(update, context, "start")
            return
        n["acc"] = value
        mine = acc.get("regions") or [AWS_DEFAULT_REGION]
        rest = [r for r in AWS_LS_REGIONS if r not in mine]
        kb = [[InlineKeyboardButton(f"⭐ {aws_region_label(r, True)}", callback_data=f"aws_new_reg:{r}")]
              for r in mine]
        row = []
        for r in rest:
            row.append(InlineKeyboardButton(aws_region_label(r), callback_data=f"aws_new_reg:{r}"))
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        await safe_edit_text(q, context, _aws_new_summary(n) + "\n\nШаг 2/5. Регион (⭐ — где уже есть серверы):",
                             parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb + [cancel]))
        return
    if step == "reg":
        n["region"] = value
        kb = [[InlineKeyboardButton(label, callback_data=f"aws_new_b:{key}")] for key, _bid, label in AWS_BUNDLES]
        await safe_edit_text(q, context, _aws_new_summary(n) + "\n\nШаг 3/5. Тариф:", parse_mode="HTML",
                             reply_markup=InlineKeyboardMarkup(kb + [cancel]))
        return
    if step == "bundle":
        n["bundle"] = value
        kb = [[InlineKeyboardButton("🌐 GOST", callback_data="aws_new_t:gost"),
               InlineKeyboardButton("🔀 iptables", callback_data="aws_new_t:ipt")],
              [InlineKeyboardButton("⏭ Без настройки", callback_data="aws_new_t:none")]]
        await safe_edit_text(q, context, _aws_new_summary(n) + "\n\nШаг 4/5. «Полная настройка» после создания:",
                             parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb + [cancel]))
        return
    if step in ("setup", "tpl"):
        if step == "setup":
            n["setup"], n["tpl"] = value, -1
            if value in ("gost", "ipt"):
                tpls = load_gost_templates() if value == "gost" else load_fwd_templates()
                if len(tpls) > 1:
                    kb = [[InlineKeyboardButton(f"📤 {t.get('name', f'Шаблон {i+1}')}",
                                                callback_data=f"aws_new_tpl:{i}")] for i, t in enumerate(tpls)]
                    await safe_edit_text(q, context, _aws_new_summary(n) + "\n\nШаблон:", parse_mode="HTML",
                                         reply_markup=InlineKeyboardMarkup(kb + [cancel]))
                    return
                n["tpl"] = 0 if tpls else -1
        else:
            n["tpl"] = int(value) if value.isdigit() else -1
        _clear_awaits(context)
        context.user_data['await_aws_new_label'] = True
        await safe_edit_text(q, context, _aws_new_summary(n) +
                             "\n\nШаг 5/5. Пришлите название сервера, например <code>Hajjah gb3</code>:",
                             parse_mode="HTML", reply_markup=InlineKeyboardMarkup([cancel]))
        return


async def aws_new_label_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_aws_new_label', None)
    n = context.user_data.get('aws_new') or {}
    label = (update.message.text or "").strip()
    if not label or len(label) > 40 or not n.get("bundle"):
        context.user_data['await_aws_new_label'] = True
        await update.message.reply_text("Название 1–40 символов. Ещё раз:",
                                        reply_markup=_aws_back_kb("aws_menu", "❌ Отмена"))
        return
    n["label"] = label
    await update.message.reply_text(
        "➕ <b>Создать сервер?</b>\n\n" + _aws_new_summary(n) +
        "\n\nРегистрация в GOST и «Авто IP» (👥 Запас для групп) — автоматически.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("✅ Создать", callback_data="aws_new_go")],
                                           [InlineKeyboardButton("❌ Отмена", callback_data="aws_menu")]]))


async def aws_new_run(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    n = context.user_data.pop('aws_new', None) or {}
    if not all(n.get(k) for k in ("acc", "region", "bundle", "label")):
        await aws_menu(update, context, "Мастер создания устарел — начните заново.")
        return
    log = [f"➕ <b>Новый сервер «{escape(n['label'])}»</b>"]

    async def progress(line):
        log.append(escape(line))
        await safe_edit_text(q, context, "\n".join(log[-14:]), parse_mode="HTML")

    await safe_edit_text(q, context, log[0], parse_mode="HTML")
    res = await aws_create_server(n["acc"], n["region"], n["bundle"], n["label"],
                                  n.get("setup", "none"), n.get("tpl", -1), progress, q.message)
    head = (f"✅ <b>Сервер «{escape(n['label'])}» готов</b>: <code>{res['ip']}</code>" if res["ok"] else
            f"⚠️ <b>Сервер «{escape(n['label'])}»</b>: {escape(res['error'])}")
    await safe_edit_text(q, context, head + "\n\n" + "\n".join(log[1:][-12:]), parse_mode="HTML",
                         reply_markup=_aws_back_kb())


async def aws_del_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    kb = []
    for i, e in enumerate(load_ip_pool()):
        if e.get("aws"):
            kb.append([InlineKeyboardButton(f"🗑 {e['ip']} ({e.get('label', '')})", callback_data=f"aws_del_s:{i}")])
    kb.append([InlineKeyboardButton("◀️ AWS", callback_data="aws_menu")])
    await safe_edit_text(q, context, "🗑 <b>Удалить сервер AWS</b>\nСервер будет удалён в Lightsail, его IP "
                         "освобождён, запись убрана из «Авто IP» и GOST.", parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def aws_del_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: str):
    q = update.callback_query
    e = _aws_pool_entry_by_index(idx)
    if not e:
        await aws_del_menu(update, context)
        return
    who = ip_in_use(e["ip"]) + (["идёт замена IP в AWS"] if aws_is_swapping(e["ip"]) else [])
    label = escape(e.get("label", ""))
    if who:
        await safe_edit_text(q, context,
            f"⛔ <code>{e['ip']}</code> ({label}) сейчас в работе: <b>{escape(', '.join(who))}</b>.\n"
            f"Сначала переведите их на другой IP.", parse_mode="HTML", reply_markup=_aws_back_kb("aws_del", "◀️ Назад"))
        return
    acc = aws_account(e["aws"].get("account")) or {}
    await safe_edit_text(q, context,
        f"🗑 Удалить сервер <b>{label}</b> (<code>{e['ip']}</code>)?\n"
        f"Аккаунт: {escape(acc.get('note', '?'))} · {escape(e['aws'].get('instance', ''))}\n\n"
        f"⚠️ Сервер будет <b>удалён в AWS навсегда</b> вместе с диском, IP освобождён. Отменить нельзя.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🗑 Да, удалить навсегда", callback_data=f"aws_del_yes:{e['ip']}")],
                                           [InlineKeyboardButton("◀️ Нет", callback_data="aws_del")]]))


async def aws_del_run(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await safe_edit_text(q, context, f"🗑 Удаляю сервер {ip}...")
    res = await aws_delete_server(ip)
    text = (f"✅ Сервер <code>{ip}</code> удалён в AWS, IP освобождён, записи в «Авто IP» и GOST убраны."
            if res["ok"] else f"⚠️ Не удалено: {escape(res['error'])}")
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=_aws_back_kb())


async def aws_log_view(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    try:
        with open(AWS_SWAP_LOG_FILE, encoding="utf-8") as f:
            log = json.load(f)
    except Exception:
        log = []
    lines = ["📜 <b>Журнал замен AWS</b> (последние 15)", ""]
    for x in reversed(log[-15:]):
        when = datetime.fromtimestamp(x.get("ts", 0), TM_TZ).strftime("%d.%m %H:%M")
        mark = "✅" if x.get("ok") else ("⏭" if x.get("skipped") else "⚠️")
        why = AWS_REASONS.get(x.get("reason"), x.get("reason", ""))
        tail = f"{x.get('new')}" if x.get("ok") else escape(x.get("error", ""))
        lines.append(f"{mark} {when} {escape(x.get('label', ''))} · {x.get('old')} ({why}) → {tail} "
                     f"· попыток {x.get('attempts', 0)}")
    if not log:
        lines.append("Пусто.")
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML", reply_markup=_aws_back_kb())


# --- automatic swaps (Auto IP / Shaping Watch) ---
AWS_FAIL_COOLDOWN_S = 3 * 3600   # after a failed auto swap leave that server alone this long
aws_fail_until = {}              # (account, region, instance) -> ts
_aws_app = None                  # set by aws_static_sweeper at start: lets sync code notify


def aws_swap_bg(ip: str, reason: str) -> bool:
    """Start an automatic swap of pool IP `ip` in the background, if allowed:
    autoswap on, IP bound to AWS, no swap of that server running, no recent
    failure. Returns True if a swap was started."""
    if not aws_settings().get("autoswap"):
        return False
    e = next((x for x in load_ip_pool() if x["ip"] == ip), None)
    if not e or not e.get("aws"):
        return False
    key = _aws_key(e["aws"])
    if key in aws_swapping or aws_fail_until.get(key, 0) > time.time():
        return False
    try:
        asyncio.get_running_loop().create_task(_aws_swap_and_notify(ip, reason, key))
    except RuntimeError:
        return False
    return True


async def _aws_swap_and_notify(ip: str, reason: str, key: tuple):
    res = await aws_swap_ip(ip, reason)
    if res["skipped"]:
        return
    text = aws_result_text(res)
    if not res["ok"]:
        aws_fail_until[key] = time.time() + AWS_FAIL_COOLDOWN_S
        text += ("\n\nАвтозамена этого сервера приостановлена на 3 ч. "
                 "Заменить вручную: ☁️ AWS → 🔁 Заменить IP сервера.")
    if _aws_app is not None:
        try:
            await _aws_app.bot.send_message(ADMIN_ID, text, parse_mode="HTML")
        except Exception:
            pass


async def aws_toggle_autoswap(update: Update, context: ContextTypes.DEFAULT_TYPE):
    d = aws_settings()
    d["autoswap"] = not d.get("autoswap")
    aws_save_settings(d)
    if d["autoswap"]:
        aws_fail_until.clear()
    await aws_menu(update, context, "🟢 Автозамена AWS включена." if d["autoswap"]
                   else "🔴 Автозамена AWS выключена.")


# --- account health: diagnosis line + background watch ---
AWS_ACC_STATE_FILE = "/root/monitor_bot/aws_acc_state.json"
AWS_ACC_CHECK_S = 15 * 60        # watch interval
AWS_ACC_FAILS_DOWN = 2           # failed checks in a row before "account down"
_AWS_AUTH_ERRS = ("UnrecognizedClient", "InvalidSignature", "SignatureDoesNotMatch",
                  "AccessDenied", "InvalidClientTokenId", "AuthFailure", "AccountBlocked",
                  "NotAuthorized", "OptInRequired")
AWS_STATE_RU = {"running": "работает", "stopped": "остановлен", "stopping": "останавливается",
                "pending": "запускается", "starting": "запускается", "rebooting": "перезагружается"}


def _aws_is_auth_err(text: str) -> bool:
    return any(k in (text or "") for k in _AWS_AUTH_ERRS)


def aws_diag_line(ip: str) -> str:
    """Blocking. One line explaining a dead AWS front: account suspended /
    server stopped / server running (problem inside). '' if not on AWS."""
    e = next((x for x in load_ip_pool() if x["ip"] == ip), None)
    if not e or not e.get("aws"):
        return ""
    link = e["aws"]
    acc = aws_account(link.get("account"))
    if not acc:
        return ""
    name = acc.get("note", acc["id"])
    try:
        insts = aws_list_instances(acc, link["region"])
    except Exception as ex:
        err = _aws_err(ex)
        if _aws_is_auth_err(err):
            return f"☁️ Аккаунт {name}: ключи не принимаются — похоже, аккаунт приостановлен."
        return f"☁️ Аккаунт {name}: AWS не ответил ({err[:120]})."
    it = next((i for i in insts if i["instance"] == link.get("instance")), None)
    if not it:
        return f"☁️ Аккаунт {name} в порядке, но сервера {link.get('instance')} в нём больше нет."
    state = it.get("state", "")
    if state == "running":
        return f"☁️ Аккаунт {name} в порядке, сервер работает — проблема внутри сервера (SSH/сеть)."
    return f"☁️ Аккаунт {name} в порядке, сервер: {AWS_STATE_RU.get(state, state or '?')}."


async def aws_diag_suffix(ip: str) -> str:
    """'\\n☁️ …' for a notification, or '' — never raises, never waits > 25 s."""
    try:
        line = await asyncio.wait_for(asyncio.to_thread(aws_diag_line, ip), timeout=25)
    except Exception:
        return ""
    return f"\n{escape(line)}" if line else ""


def aws_acc_states() -> dict:
    """{account_id: {"ok": bool|None, "fails": int, "since": ts, "err": str}}"""
    try:
        with open(AWS_ACC_STATE_FILE, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _aws_acc_states_save(d: dict):
    atomic_write(AWS_ACC_STATE_FILE, json.dumps(d, ensure_ascii=False))


def aws_acc_mark(acc_id: str) -> str:
    ok = aws_acc_states().get(acc_id, {}).get("ok")
    return "🟢" if ok is True else ("🔴" if ok is False else "⚪")


def aws_acc_watch_step(results: dict, now: float = None) -> list:
    """Fold one round of checks {acc_id: (ok, info)} into the saved state.
    Returns notifications [(acc_id, "down"|"up", info)]. Down only after
    AWS_ACC_FAILS_DOWN failures in a row; up at the first success after down.
    A first-ever success is silent."""
    now = now or time.time()
    states = aws_acc_states()
    out = []
    for acc_id, (ok, info) in results.items():
        s = states.setdefault(acc_id, {"ok": None, "fails": 0, "since": now, "err": ""})
        if ok:
            if s.get("ok") is False:
                out.append((acc_id, "up", info))
            if s.get("ok") is not True:
                s["since"] = now
            s.update(ok=True, fails=0, err="")
        else:
            s["fails"] = s.get("fails", 0) + 1
            s["err"] = info
            if s["fails"] >= AWS_ACC_FAILS_DOWN and s.get("ok") is not False:
                s.update(ok=False, since=now)
                out.append((acc_id, "down", info))
    for gone in [k for k in states if k not in results]:
        states.pop(gone)          # account removed from the bot
    _aws_acc_states_save(states)
    return out


async def aws_account_watch(app):
    await asyncio.sleep(120)
    while True:
        try:
            accounts = load_aws_accounts()
            if accounts and _aws_boto3() is not None:
                results = {}
                for acc in accounts:
                    results[acc["id"]] = await asyncio.to_thread(aws_check_account, acc)
                names = {a["id"]: a.get("note", a["id"]) for a in accounts}
                for acc_id, kind, info in aws_acc_watch_step(results):
                    name = escape(names.get(acc_id, acc_id))
                    if kind == "down":
                        hint = (" — похоже, аккаунт приостановлен" if _aws_is_auth_err(info) else "")
                        text = (f"🔴 <b>Аккаунт AWS {name} недоступен</b>{hint}\n"
                                f"<code>{escape(info[:300])}</code>\n"
                                f"Автозамена IP его серверов работать не будет, пока аккаунт не вернётся.")
                    else:
                        text = f"🟢 <b>Аккаунт AWS {name} снова работает</b> ({escape(info)})"
                    try:
                        await app.bot.send_message(ADMIN_ID, text, parse_mode="HTML")
                    except Exception:
                        pass
        except Exception as e:
            logger.warning("aws_account_watch: %s", e)
        await asyncio.sleep(AWS_ACC_CHECK_S)


# --- create / delete Lightsail servers ---
AWS_BLUEPRINT = "ubuntu_22_04"
AWS_BUNDLES = [            # (key, bundle_id, label)
    ("nano", "nano_3_0", "nano — 512 МБ (~$5)"),
    ("micro", "micro_3_0", "micro — 1 ГБ (~$7)"),
    ("small", "small_3_0", "small — 2 ГБ (~$12)"),
    ("medium", "medium_3_0", "medium — 4 ГБ (~$24)"),
]
AWS_OWN_INSTANCE_PREFIX = "rr-"
AWS_CREATE_SSH_WAIT_S = 420      # cloud-init + sshd restart can take a few minutes


def aws_root_password() -> str:
    return aws_settings().get("root_password", "")


def _sha512_crypt(password: str) -> str:
    """$6$… hash for chpasswd -e, so the plain password never goes to AWS."""
    try:
        import crypt as _crypt   # Python <= 3.12
        h = _crypt.crypt(password, _crypt.mksalt(_crypt.METHOD_SHA512))
        if h and h.startswith("$6$"):
            return h
    except Exception:
        pass
    r = subprocess.run(["openssl", "passwd", "-6", "-stdin"], input=password,
                       capture_output=True, text=True, timeout=10)
    h = (r.stdout or "").strip()
    if r.returncode != 0 or not h.startswith("$6$"):
        raise RuntimeError("не удалось получить хэш пароля (нет crypt и openssl)")
    return h


def aws_root_userdata(password: str) -> str:
    """Launch script (cloud-init, runs as root on first boot): set root's
    password from a hash and allow root login by password. The 00- drop-in
    wins over Ubuntu's 60-cloudimg-settings.conf (first match counts)."""
    h = _sha512_crypt(password)
    if "'" in h:
        raise RuntimeError("неожиданный символ в хэше пароля")
    return (
        "#!/bin/bash\n"
        f"echo 'root:{h}' | chpasswd -e\n"
        "mkdir -p /etc/ssh/sshd_config.d\n"
        "printf 'PermitRootLogin yes\\nPasswordAuthentication yes\\nKbdInteractiveAuthentication yes\\n' "
        "> /etc/ssh/sshd_config.d/00-root-password.conf\n"
        "sed -i -E 's/^#?PermitRootLogin.*/PermitRootLogin yes/; "
        "s/^#?PasswordAuthentication.*/PasswordAuthentication yes/' /etc/ssh/sshd_config\n"
        "systemctl restart ssh 2>/dev/null || systemctl restart sshd\n"
    )


def aws_pick_zone(acc: dict, region: str) -> str:
    try:
        c = _ls_client(acc, region)
        for r in c.get_regions(includeAvailabilityZones=True).get("regions", []):
            if r.get("name") == region:
                zones = [z["zoneName"] for z in r.get("availabilityZones", []) if z.get("state") == "available"]
                if zones:
                    return zones[0]
    except Exception:
        pass
    return f"{region}a"


def aws_create_instance(acc: dict, region: str, name: str, bundle_id: str, userdata: str, note: str) -> tuple:
    try:
        tags = [{"key": "ManagedBy", "value": "rr-bot"}]
        clean = "".join(ch for ch in (note or "") if ch.isalnum() or ch in "+-=._:/@ ").strip()[:256]
        if clean:
            tags.append({"key": "Note", "value": clean})
        _ls_client(acc, region).create_instances(
            instanceNames=[name], availabilityZone=aws_pick_zone(acc, region),
            blueprintId=AWS_BLUEPRINT, bundleId=bundle_id, userData=userdata, tags=tags)
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


def aws_get_instance_state(acc: dict, region: str, name: str) -> tuple:
    """(ok, state | error)."""
    try:
        inst = _ls_client(acc, region).get_instance(instanceName=name)["instance"]
        return True, (inst.get("state") or {}).get("name", "")
    except Exception as e:
        return False, _aws_err(e)


def aws_open_all_ports(acc: dict, region: str, name: str) -> tuple:
    try:
        _ls_client(acc, region).put_instance_public_ports(instanceName=name, portInfos=[{
            "fromPort": 0, "toPort": 65535, "protocol": "all",
            "cidrs": ["0.0.0.0/0"], "ipv6Cidrs": ["::/0"]}])
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


def aws_delete_instance(acc: dict, region: str, name: str) -> tuple:
    try:
        _ls_client(acc, region).delete_instance(instanceName=name, forceDeleteAddOns=True)
        return True, ""
    except Exception as e:
        return False, _aws_err(e)


async def aws_create_server(acc_id: str, region: str, bundle_key: str, label: str,
                            setup: str = "none", tpl_idx: int = -1, progress=None, message=None) -> dict:
    """Create a ready front: instance with root login by password -> all ports
    open -> static IP (not blacklisted) attached -> wait for SSH by password
    -> GOST record + pool entry («Запас для групп», ☁️) -> blocked IP swapped
    at once -> optional «Полная настройка» (GOST / iptables template).
    Returns {"ok", "ip", "instance", "error", "steps": [...]}."""
    res = {"ok": False, "ip": "", "instance": "", "error": "", "steps": []}

    async def say(line):
        res["steps"].append(line)
        if progress:
            try:
                await progress(line)
            except Exception:
                pass

    acc = aws_account(acc_id)
    pw = aws_root_password()
    bundle = next((b for b in AWS_BUNDLES if b[0] == bundle_key), None)
    if not acc or not pw or not bundle:
        res["error"] = "нет аккаунта, пароля root или тарифа"
        return res
    try:
        userdata = await asyncio.to_thread(aws_root_userdata, pw)
    except Exception as e:
        res["error"] = str(e)
        return res
    name = AWS_OWN_INSTANCE_PREFIX + os.urandom(4).hex()
    res["instance"] = name

    await say(f"🖥 Создаю сервер {name} ({bundle[2]}, {aws_region_label(region)})...")
    ok, err = await asyncio.to_thread(aws_create_instance, acc, region, name, bundle[1], userdata, label)
    if not ok:
        res["error"] = f"AWS не создал сервер: {err}"
        return res

    deadline = time.time() + 300
    while True:
        ok, state = await asyncio.to_thread(aws_get_instance_state, acc, region, name)
        if ok and state == "running":
            break
        if time.time() > deadline:
            res["error"] = f"сервер не запустился за 5 мин (состояние: {state})"
            return res
        await asyncio.sleep(8)
    await say("✅ Сервер запущен, открываю порты...")
    await asyncio.to_thread(aws_open_all_ports, acc, region, name)

    ip, sname = "", ""
    for _ in range(6):
        cand = AWS_OWN_IP_PREFIX + os.urandom(4).hex()
        ok, got = await asyncio.to_thread(aws_allocate_static_ip, acc, region, cand)
        if not ok:
            res["error"] = f"не удалось заказать IP: {got}"
            return res
        hit = bl_hit(got)
        if hit:
            await say(f"🚫 {got} — {hit}, беру другой")
            await asyncio.to_thread(aws_release_static_ip, acc, region, cand)
            continue
        ok, err = await asyncio.to_thread(aws_attach_static_ip, acc, region, cand, name)
        if not ok:
            await asyncio.to_thread(aws_release_static_ip, acc, region, cand)
            res["error"] = f"не удалось привязать IP: {err}"
            return res
        ip, sname = got, cand
        break
    if not ip:
        res["error"] = "AWS выдаёт только IP из чёрного списка"
        return res
    res["ip"] = ip
    await say(f"🌐 IP {ip} привязан, жду вход по root (до {AWS_CREATE_SSH_WAIT_S // 60} мин)...")

    status = "front_down"
    deadline = time.time() + AWS_CREATE_SSH_WAIT_S
    while time.time() < deadline:
        await asyncio.sleep(20)
        status, _ = await asyncio.to_thread(check_front_status, ip, "root", pw)
        if status != "front_down":
            break
    if status == "front_down":
        res["error"] = (f"сервер {ip} не пускает по root/паролю. Он создан — проверьте вручную "
                        f"или удалите через «🗑 Удалить сервер».")
    # register it even if SSH is late: the server and its IP exist and cost money
    servers = load_gost_servers()
    if ip not in servers:
        servers[ip] = {"ssh_user": "root", "ssh_pass": pw, "label": label, "rules": []}
        save_gost_servers(servers)
    pool = load_ip_pool()
    if not any(e["ip"] == ip for e in pool):
        pool.append({"ip": ip, "ssh_user": "root", "ssh_pass": pw, "label": label, "isp": "grp",
                     "aws": {"account": acc_id, "region": region, "instance": name, "static_ip_name": sname}})
        save_ip_pool(pool)
    rr_append_history(f"AWS: создан сервер {label} {ip} ({name})")
    if status == "front_down":
        return res
    await say("🔑 Вход по root работает. Добавлен в GOST и «Авто IP» (👥 Запас для групп, ☁️).")

    if status == "blocked":
        await say(f"🔴 {ip} уже заблокирован у TM — меняю...")
        bl_add(ip, "blocked", label)
        sw = await aws_swap_ip(ip, "manual", progress)
        if not sw["ok"]:
            res["error"] = f"рабочий IP не найден: {sw['error']}"
            res["ip"] = sw["new_ip"]
            return res
        ip = res["ip"] = sw["new_ip"]
        await say(f"✅ Новый рабочий IP: {ip}")

    res["ok"] = True
    if setup in ("gost", "ipt") and message is not None:
        await say("🚀 Полная настройка...")
        srv = load_gost_servers().get(ip)
        templates = load_gost_templates() if setup == "gost" else load_fwd_templates()
        if not templates:
            await say("⚠️ Нет шаблонов — настройте сервер вручную в «GOST серверах».")
        elif srv:
            tpl = templates[tpl_idx] if 0 <= tpl_idx < len(templates) else templates[0]
            if setup == "gost":
                await _wiz_full_gost_auto(message, ip, srv, tpl)
            else:
                await _wiz_full_ipt_auto(message, ip, srv, tpl)
    return res


async def aws_delete_server(ip: str) -> dict:
    """Delete the Lightsail instance behind pool IP `ip`, release its static
    IP, drop it from the pool and GOST. Refused while something is on it."""
    res = {"ok": False, "error": ""}
    e = next((x for x in load_ip_pool() if x["ip"] == ip), None)
    if not e or not e.get("aws"):
        res["error"] = "IP не привязан к AWS"
        return res
    who = ip_in_use(ip) + (["идёт замена IP в AWS"] if aws_is_swapping(ip) else [])
    if who:
        res["error"] = "сейчас в работе: " + ", ".join(who)
        return res
    link = e["aws"]
    acc = aws_account(link.get("account"))
    if not acc:
        res["error"] = "аккаунт AWS не найден в боте"
        return res
    region, name = link["region"], link["instance"]
    ok, statics = await asyncio.to_thread(aws_list_static_ips, acc, region)
    mine = [s for s in statics if s["attached_to"] == name] if ok else []
    for s in mine:
        await asyncio.to_thread(aws_detach_static_ip, acc, region, s["name"])
    ok, err = await asyncio.to_thread(aws_delete_instance, acc, region, name)
    if not ok and "NotFound" not in err and "DoesNotExist" not in err:
        for s in mine:   # instance stays: give it its IP back
            await asyncio.to_thread(aws_attach_static_ip, acc, region, s["name"], name)
        res["error"] = f"AWS не удалил сервер: {err}"
        return res
    for s in mine:
        await asyncio.to_thread(aws_release_static_ip, acc, region, s["name"])
    pool_remove_ip(ip, with_gost=True)
    rr_append_history(f"AWS: удалён сервер {e.get('label', '')} {ip} ({name})")
    res["ok"] = True
    return res


# --- UI ---

def _aws_back_kb(cb: str = "aws_menu", label: str = "◀️ AWS"):
    return InlineKeyboardMarkup([[InlineKeyboardButton(label, callback_data=cb)]])


async def aws_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, note: str = ""):
    q = update.callback_query
    accounts = load_aws_accounts()
    pool = load_ip_pool()
    linked = sum(1 for e in pool if e.get("aws"))
    lines = ["☁️ <b>AWS Lightsail</b>", ""]
    if note:
        lines += [note, ""]
    kb = []
    if _aws_boto3() is None:
        lines.append("⚠️ Библиотека <b>boto3</b> не установлена — без неё бот не может работать с AWS.")
        kb.append([InlineKeyboardButton("📦 Установить boto3", callback_data="aws_install")])
    lines.append(f"Аккаунтов: <b>{len(accounts)}</b>")
    for a in accounts:
        regions = ", ".join(aws_region_label(r) for r in (a.get("regions") or [AWS_DEFAULT_REGION]))
        lines.append(f"  {aws_acc_mark(a['id'])} {escape(a.get('note', a['id']))} — {regions} · ключ {_aws_mask(a.get('access_key'))}")
    lines.append(f"\nСерверов пула привязано к AWS: <b>{linked}</b> из {len(pool)}")
    auto_on = aws_settings().get("autoswap")
    lines.append(f"Автозамена при блоке/шейпинге: <b>{'🟢 ВКЛ' if auto_on else '🔴 ВЫКЛ'}</b>")
    if aws_swapping:
        lines.append(f"⏳ Сейчас меняется: {len(aws_swapping)}")
    kb.append([InlineKeyboardButton("➕ Добавить аккаунт", callback_data="aws_add"),
               InlineKeyboardButton("📋 Аккаунты", callback_data="aws_accs")])
    kb.append([InlineKeyboardButton("🔴 Выключить автозамену" if auto_on else "🟢 Включить автозамену",
                                    callback_data="aws_auto_toggle")])
    kb.append([InlineKeyboardButton("➕ Создать сервер", callback_data="aws_new"),
               InlineKeyboardButton("🗑 Удалить сервер", callback_data="aws_del")])
    kb.append([InlineKeyboardButton("🔑 Пароль root " + ("✅" if aws_root_password() else "❌"),
                                    callback_data="aws_rootpw")])
    kb.append([InlineKeyboardButton("🔁 Заменить IP сервера", callback_data="aws_swap"),
               InlineKeyboardButton("📜 Журнал замен", callback_data="aws_log")])
    bl_total = sum(len(v) for v in _bl_load().values())
    kb.append([InlineKeyboardButton("🔄 Сверить с AWS", callback_data="aws_sync"),
               InlineKeyboardButton(f"🚫 Чёрный список ({bl_total})", callback_data="aws_bl")])
    kb.append([InlineKeyboardButton("◀️ Авто IP", callback_data="aip_menu")])
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def aws_install(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await safe_edit_text(q, context, "📦 Устанавливаю boto3, это займёт до минуты...")
    import sys as _sys
    try:
        r = await asyncio.to_thread(
            subprocess.run,
            [_sys.executable, "-m", "pip", "install", "--break-system-packages", "boto3"],
            capture_output=True, text=True, timeout=300)
        tail = (r.stdout or r.stderr or "").strip().splitlines()[-3:]
        ok = r.returncode == 0
    except Exception as e:
        ok, tail = False, [str(e)]
    import importlib as _importlib
    _importlib.invalidate_caches()   # let the fresh install be importable now
    note = ("✅ boto3 установлен." if ok and _aws_boto3() is not None
            else "🔴 Не удалось установить boto3:\n<pre>" + escape("\n".join(tail)) + "</pre>")
    await aws_menu(update, context, note)


async def aws_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str = ""):
    """New account (acc_id="") or new keys for an existing one."""
    q = update.callback_query
    _clear_awaits(context)
    if acc_id:
        acc = aws_account(acc_id)
        if not acc:
            await aws_menu(update, context, "Аккаунт не найден.")
            return
        context.user_data['await_aws_add'] = {"step": "access", "id": acc_id, "note": acc.get("note", "")}
        text = (f"🔑 Новые ключи для <b>{escape(acc.get('note', acc_id))}</b>\n\n"
                f"Пришлите <b>Access Key ID</b> (начинается с AKIA):")
    else:
        context.user_data['await_aws_add'] = {"step": "note"}
        text = ("➕ <b>Новый аккаунт AWS</b>\n\n"
                "Шаг 1/3. Пришлите название (заметку), например: <code>Hajjah</code>")
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=_aws_back_kb("aws_menu", "❌ Отмена"))


async def aws_add_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    st = context.user_data.get('await_aws_add') or {}
    text = (update.message.text or "").strip()
    step = st.get("step")
    cancel_kb = _aws_back_kb("aws_menu", "❌ Отмена")

    if step == "note":
        if not text or len(text) > 40:
            await update.message.reply_text("Название 1–40 символов. Ещё раз:", reply_markup=cancel_kb)
            return
        st.update(step="access", note=text)
        context.user_data['await_aws_add'] = st
        await update.message.reply_text("Шаг 2/3. Пришлите <b>Access Key ID</b> (начинается с AKIA):",
                                        parse_mode="HTML", reply_markup=cancel_kb)
        return

    # keys: remove the user's message from the chat at once
    try:
        await update.message.delete()
    except Exception:
        pass

    if step == "access":
        if not _AWS_ACCESS_RE.match(text):
            await update.message.reply_text(
                "Это не похоже на Access Key ID (AKIA + 16 символов). Сообщение удалено. Ещё раз:",
                reply_markup=cancel_kb)
            return
        st.update(step="secret", access_key=text)
        context.user_data['await_aws_add'] = st
        await update.message.reply_text(
            f"Ключ {_aws_mask(text)} принят, сообщение удалено.\n"
            f"Шаг 3/3. Пришлите <b>Secret Access Key</b>:",
            parse_mode="HTML", reply_markup=cancel_kb)
        return

    if step == "secret":
        if len(text) != 40 or " " in text:
            await update.message.reply_text(
                "Secret Access Key — 40 символов без пробелов. Сообщение удалено. Ещё раз:",
                reply_markup=cancel_kb)
            return
        context.user_data.pop('await_aws_add', None)
        accounts = load_aws_accounts()
        old = next((a for a in accounts if a.get("id") == st.get("id")), None)
        acc = {
            "id": st.get("id") or uuid_hex6(),
            "note": st.get("note", ""),
            "access_key": st["access_key"],
            "secret_key": text,
            "regions": (old or {}).get("regions") or [AWS_DEFAULT_REGION],
            "added": (old or {}).get("added") or datetime.now(TM_TZ).strftime("%Y-%m-%d %H:%M"),
        }
        msg = await update.message.reply_text(
            "Сообщение удалено. 🔍 Проверяю ключи и ищу серверы во всех регионах...")
        ok, found, total = await asyncio.to_thread(aws_discover_regions, acc)
        if not ok:
            await msg.edit_text(
                f"🔴 Ключи не работают, аккаунт НЕ сохранён:\n<code>{escape(found)}</code>",
                parse_mode="HTML", reply_markup=_aws_back_kb())
            return
        # new account: regions where servers are; new keys: keep the old ones too
        old_regions = (old or {}).get("regions") or []
        regions = list(dict.fromkeys(old_regions + found)) or [AWS_DEFAULT_REGION]
        acc["regions"] = regions
        info = f"серверов: {total}, регионы: {', '.join(regions)}"
        if old:
            accounts[accounts.index(old)] = acc
        else:
            accounts.append(acc)
        save_aws_accounts(accounts)
        await msg.edit_text(
            f"✅ Аккаунт <b>{escape(acc['note'])}</b> {'обновлён' if old else 'добавлен'} "
            f"(ключ {_aws_mask(acc['access_key'])}, {info}).\n\n"
            f"Нажмите «🔄 Сверить с AWS», чтобы привязать его серверы к пулу.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Сверить с AWS", callback_data="aws_sync")],
                [InlineKeyboardButton("◀️ AWS", callback_data="aws_menu")]]))
        return

    context.user_data.pop('await_aws_add', None)


def uuid_hex6() -> str:
    used = {a.get("id") for a in load_aws_accounts()}
    while True:
        v = os.urandom(3).hex()
        if v not in used:
            return v


async def aws_accounts_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    accounts = load_aws_accounts()
    kb = [[InlineKeyboardButton(f"{aws_acc_mark(a['id'])} {a.get('note', a['id'])}",
                                callback_data=f"aws_acc:{a['id']}")]
          for a in accounts]
    kb.append([InlineKeyboardButton("◀️ AWS", callback_data="aws_menu")])
    text = "📋 <b>Аккаунты AWS</b>" if accounts else "Аккаунтов пока нет."
    await safe_edit_text(q, context, text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def aws_account_view(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str, note: str = ""):
    q = update.callback_query
    acc = aws_account(acc_id)
    if not acc:
        await aws_accounts_menu(update, context)
        return
    servers = [e for e in load_ip_pool() if (e.get("aws") or {}).get("account") == acc_id]
    stt = aws_acc_states().get(acc_id, {})
    if stt.get("ok") is not None:
        since = datetime.fromtimestamp(stt.get("since", 0), TM_TZ).strftime("%d.%m %H:%M")
        status = (f"🟢 работает с {since}" if stt["ok"] else f"🔴 недоступен с {since}")
    else:
        status = "⚪ ещё не проверялся фоном"
    lines = [f"☁️ <b>{escape(acc.get('note', acc_id))}</b>",
             f"Состояние: {status}",
             f"Ключ: {_aws_mask(acc.get('access_key'))}",
             "Регионы: " + ", ".join(aws_region_label(r, True) for r in (acc.get('regions') or [AWS_DEFAULT_REGION])),
             f"Добавлен: {acc.get('added', '?')}",
             "", f"Серверов в пуле: {len(servers)}"]
    for e in servers:
        lines.append(f"  • <code>{e['ip']}</code> ({escape(e.get('label', ''))}) — {escape(e['aws'].get('instance', ''))}")
    if note:
        lines += ["", note]
    kb = [[InlineKeyboardButton("🔍 Проверить", callback_data=f"aws_acc_check:{acc_id}"),
           InlineKeyboardButton("🔎 Найти регионы", callback_data=f"aws_acc_find:{acc_id}")],
          [InlineKeyboardButton("🌍 Регионы вручную", callback_data=f"aws_acc_reg:{acc_id}")],
          [InlineKeyboardButton("🔑 Заменить ключи", callback_data=f"aws_acc_rekey:{acc_id}"),
           InlineKeyboardButton("🗑 Удалить", callback_data=f"aws_acc_del:{acc_id}")],
          [InlineKeyboardButton("◀️ Аккаунты", callback_data="aws_accs")]]
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def aws_account_check(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str):
    acc = aws_account(acc_id)
    if not acc:
        await aws_accounts_menu(update, context)
        return
    ok, info = await asyncio.to_thread(aws_check_account, acc)
    note = f"✅ Ключи работают, {info}." if ok else f"🔴 Ошибка: <code>{escape(info)}</code>"
    await aws_account_view(update, context, acc_id, note)


async def aws_account_find_regions(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str):
    q = update.callback_query
    acc = aws_account(acc_id)
    if not acc:
        await aws_accounts_menu(update, context)
        return
    await safe_edit_text(q, context, "🔎 Ищу серверы во всех регионах Lightsail...")
    ok, found, total = await asyncio.to_thread(aws_discover_regions, acc)
    if not ok:
        await aws_account_view(update, context, acc_id, f"🔴 Ошибка: <code>{escape(found)}</code>")
        return
    if found:
        accounts = load_aws_accounts()
        for a in accounts:
            if a.get("id") == acc_id:
                a["regions"] = found
        save_aws_accounts(accounts)
        note = (f"✅ Серверов: {total}, регионы: <code>{', '.join(found)}</code>\n"
                f"Нажмите «🔄 Сверить с AWS», чтобы привязать их к пулу.")
    else:
        note = "Серверов не найдено ни в одном регионе — регионы не изменены."
    await aws_account_view(update, context, acc_id, note)


async def aws_account_regions_start(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str):
    q = update.callback_query
    acc = aws_account(acc_id)
    if not acc:
        await aws_accounts_menu(update, context)
        return
    _clear_awaits(context)
    context.user_data['await_aws_regions'] = acc_id
    await safe_edit_text(q, context,
        f"🌍 Регионы для <b>{escape(acc.get('note', acc_id))}</b>\n"
        f"Сейчас: <code>{', '.join(acc.get('regions') or [AWS_DEFAULT_REGION])}</code>\n\n"
        f"Пришлите регионы через пробел, например:\n<code>eu-central-1 eu-west-2</code>",
        parse_mode="HTML", reply_markup=_aws_back_kb(f"aws_acc:{acc_id}", "❌ Отмена"))


async def aws_account_regions_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    acc_id = context.user_data.pop('await_aws_regions', None)
    regions = [r for r in re.split(r"[\s,]+", (update.message.text or "").strip().lower()) if r]
    bad = [r for r in regions if not _AWS_REGION_RE.match(r)]
    if not regions or bad:
        context.user_data['await_aws_regions'] = acc_id
        await update.message.reply_text(f"Неверный регион: {', '.join(bad) or '—'}. Ещё раз:",
                                        reply_markup=_aws_back_kb(f"aws_acc:{acc_id}", "❌ Отмена"))
        return
    accounts = load_aws_accounts()
    for a in accounts:
        if a.get("id") == acc_id:
            a["regions"] = list(dict.fromkeys(regions))
    save_aws_accounts(accounts)
    await update.message.reply_text(f"✅ Регионы сохранены: {', '.join(regions)}",
                                    reply_markup=_aws_back_kb(f"aws_acc:{acc_id}", "◀️ Аккаунт"))


def ip_in_use(ip: str) -> list:
    """Who is pointed at `ip` right now: ['АГТС', 'группа g1', ...]. Such an
    IP must not vanish from the pool — Auto IP would stop watching it."""
    who = []
    for isp in ISP_LIST:
        if _get_current_isp_ip(isp) == ip:
            who.append(ISP_NAMES.get(isp, isp))
    for gid, g in load_ip_groups().items():
        if g.get("ip") == ip:
            who.append(f"группа {g.get('name', gid)}")
    if not auto_ip_state.get("isp_mode") and rr_read_file(RR_IP_FILE, "").strip() == ip:
        who.append("общий IP")
    return who


def _aws_account_footprint(acc_id: str) -> tuple:
    """Pool entries bound to the account, split into (free, busy).
    busy = [(entry, [who uses it])]."""
    free, busy = [], []
    for e in load_ip_pool():
        if (e.get("aws") or {}).get("account") != acc_id:
            continue
        who = ip_in_use(e["ip"])
        if who:
            busy.append((e, who))
        else:
            free.append(e)
    return free, busy


def aws_account_purge(acc_id: str) -> tuple:
    """Remove the account and every trace of its servers that is safe to
    remove: free pool entries and their GOST records go; entries something
    is still pointed at stay (only their AWS binding is dropped).
    Returns (removed_entries, kept_busy)."""
    free, busy = _aws_account_footprint(acc_id)
    save_aws_accounts([a for a in load_aws_accounts() if a.get("id") != acc_id])
    gone = {e["ip"] for e in free}
    pool = []
    for e in load_ip_pool():
        if e["ip"] in gone:
            continue
        if (e.get("aws") or {}).get("account") == acc_id:
            e.pop("aws", None)
        pool.append(e)
    save_ip_pool(pool)
    servers = load_gost_servers()
    if any(ip in servers for ip in gone):
        for ip in gone:
            servers.pop(ip, None)
        save_gost_servers(servers)
    for ip in gone:
        rr_append_history(f"POOL: {ip} удалён вместе с аккаунтом AWS {acc_id}")
    return free, busy


async def aws_account_delete(update: Update, context: ContextTypes.DEFAULT_TYPE, acc_id: str, confirmed: bool):
    q = update.callback_query
    acc = aws_account(acc_id)
    if not acc:
        await aws_accounts_menu(update, context)
        return
    name = escape(acc.get("note", acc_id))
    if not confirmed:
        free, busy = _aws_account_footprint(acc_id)
        lines = [f"🗑 Удалить аккаунт <b>{name}</b> из бота?", ""]
        if free:
            lines.append("Будут удалены из «Авто IP» и «GOST серверов»:")
            lines += [f"  • <code>{e['ip']}</code> ({escape(e.get('label', ''))})" for e in free]
        if busy:
            lines.append("")
            lines.append("⚠️ Останутся — на них сейчас сидят:")
            lines += [f"  • <code>{e['ip']}</code> ({escape(e.get('label', ''))}) — {escape(', '.join(w))}"
                      for e, w in busy]
            lines.append("Переведите их на другой IP и удалите вручную.")
        if not free and not busy:
            lines.append("Серверов этого аккаунта в пуле нет.")
        lines += ["", "В самом AWS ничего не удаляется — серверы и IP там остаются."]
        await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Да, удалить", callback_data=f"aws_acc_delyes:{acc_id}")],
                [InlineKeyboardButton("◀️ Нет", callback_data=f"aws_acc:{acc_id}")]]))
        return
    free, busy = aws_account_purge(acc_id)
    note = f"🗑 Аккаунт {name} удалён из бота."
    if free:
        note += "\nУдалены из Авто IP и GOST: " + ", ".join(f"<code>{e['ip']}</code>" for e in free)
    if busy:
        note += ("\n⚠️ Оставлены (в работе): " +
                 "; ".join(f"<code>{e['ip']}</code> — {escape(', '.join(w))}" for e, w in busy))
    await aws_menu(update, context, note)


async def aws_sync_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if _aws_boto3() is None:
        await aws_menu(update, context, "⚠️ Сначала установите boto3.")
        return
    if not load_aws_accounts():
        await aws_menu(update, context, "Аккаунтов нет — добавьте хотя бы один.")
        return
    await safe_edit_text(q, context, "🔄 Опрашиваю AWS...")
    instances, errors = await asyncio.to_thread(aws_fetch_all)
    rep = aws_apply_sync(instances)
    names = {a["id"]: a.get("note", a["id"]) for a in load_aws_accounts()}
    lines = ["🔄 <b>Сверка с AWS</b>", f"Серверов в AWS: {len(instances)}", ""]
    if rep["linked"]:
        lines.append("🔗 <b>Привязаны:</b>")
        lines += [f"  • <code>{ip}</code> ({escape(lb)})" for ip, lb in rep["linked"]]
    if rep["moved"]:
        lines.append("🔀 <b>IP изменился в AWS — пул обновлён:</b>")
        lines += [f"  • <code>{o}</code> → <code>{n}</code> ({escape(lb)})" for o, n, lb in rep["moved"]]
    if rep["missing"]:
        lines.append("❓ <b>Привязаны, но сервер не найден в AWS:</b>")
        lines += [f"  • <code>{ip}</code> ({escape(lb)}) — {escape(inst)}" for ip, lb, inst in rep["missing"]]
    if rep["unpooled"]:
        lines.append("➖ <b>Есть в AWS, нет в пуле Авто IP:</b>")
        lines += [f"  • <code>{ip}</code> — {escape(names.get(acc, acc))}" for ip, _i, acc in rep["unpooled"]]
    if errors:
        lines.append("🔴 <b>Ошибки:</b>")
        lines += [f"  • {escape(n)} / {r}: <code>{escape(t)}</code>" for n, r, t in errors]
    if not any(rep.values()) and not errors:
        lines.append("✅ Всё совпадает.")
    linked = sum(1 for e in load_ip_pool() if e.get("aws"))
    lines.append(f"\nПривязано к AWS: {linked}")
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML", reply_markup=_aws_back_kb())


# =====================================================================
#  AUTO IP — menu & handlers
# =====================================================================
async def auto_ip_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    text, kb = _auto_ip_text_and_kb()
    await safe_edit_text(q, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_compare(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Compare Auto IP pool with GOST servers — show mismatches."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    servers = load_gost_servers()

    pool_ips = {e["ip"] for e in pool}
    gost_ips = set(servers.keys())

    only_pool = pool_ips - gost_ips
    only_gost = gost_ips - pool_ips
    common = pool_ips & gost_ips

    lines = ["🔎 <b>Сверка: Авто IP ↔ GOST серверы</b>\n"]

    if not only_pool and not only_gost:
        lines.append("✅ Всё совпадает — все IP есть в обоих списках.")
    else:
        if only_pool:
            lines.append("⚠️ <b>Есть в Авто IP, нет в GOST:</b>")
            for ip in sorted(only_pool):
                entry = next((e for e in pool if e["ip"] == ip), {})
                label = entry.get("label", "")
                lines.append(f"  • <code>{ip}</code> ({label})")
            lines.append("")

        if only_gost:
            lines.append("⚠️ <b>Есть в GOST, нет в Авто IP:</b>")
            for ip in sorted(only_gost):
                label = servers[ip].get("label", "")
                lines.append(f"  • <code>{ip}</code> ({label})")
            lines.append("")

    # Check credential mismatches in common IPs
    cred_diff = []
    for ip in sorted(common):
        entry = next((e for e in pool if e["ip"] == ip), {})
        srv = servers[ip]
        if (entry.get("ssh_user", "") != srv.get("ssh_user", "") or
                entry.get("ssh_pass", "") != srv.get("ssh_pass", "")):
            label = srv.get("label", entry.get("label", ""))
            cred_diff.append(f"  • <code>{ip}</code> ({label})")

    if cred_diff:
        lines.append("🔑 <b>Разные логин/пароль:</b>")
        lines.extend(cred_diff)
        lines.append("")

    lines.append(f"\nАвто IP: {len(pool_ips)} шт.  |  GOST: {len(gost_ips)} шт.")

    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_replace_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show list of IPs to choose which one to replace."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool:
        await safe_edit_text(q, context, "Пул пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    kb = []
    for entry in pool:
        label = entry.get("label", "")
        name = f" ({label})" if label else ""
        kb.append([InlineKeyboardButton(f"{entry['ip']}{name}", callback_data=f"aip_rep:{entry['ip']}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context, "🔄 <b>Заменить IP</b>\nВыберите какой IP заменить:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

def pool_replace_ip(old_ip: str, new_ip: str, reason: str = "",
                    move_gost: bool = True, creds_from_gost: bool = False):
    """Same server, new address: move one pool entry from old_ip to new_ip and
    make everything that pointed at old_ip follow it.

      1) ip_pool.json — entry["ip"] = new_ip (label/creds/isp tag are kept);
         creds_from_gost=True also copies ssh_user/ssh_pass/label from the
         GOST record that already sits under new_ip (wizard flow)
      2) the general RR file (+ PPTP file when PPTP is on) if it held old_ip
      3) ISP files and IP groups via _replace_isp_current
      4) move_gost=True moves the GOST record old_ip -> new_ip
      5) reason != "" writes one history line

    Returns the updated pool entry, or None if old_ip is not in the pool
    (then nothing at all is changed)."""
    pool = load_ip_pool()
    entry = next((e for e in pool if e["ip"] == old_ip), None)
    if entry is None:
        return None
    entry["ip"] = new_ip
    if creds_from_gost:
        srv = load_gost_servers().get(new_ip)
        if srv:
            entry["ssh_user"] = srv["ssh_user"]
            entry["ssh_pass"] = srv["ssh_pass"]
            entry["label"] = srv.get("label", entry.get("label", ""))
    save_ip_pool(pool)
    current = rr_read_file(RR_IP_FILE, "").strip()
    if current == old_ip:
        rr_write_file(RR_IP_FILE, new_ip)
        if auto_ip_state.get("pptp"):
            rr_write_file(RR_PPTP_IP_FILE, new_ip)
    _replace_isp_current(old_ip, new_ip)
    if move_gost:
        servers = load_gost_servers()
        if old_ip in servers and new_ip not in servers:
            servers[new_ip] = servers.pop(old_ip)
            save_gost_servers(servers)
    if reason:
        rr_append_history(f"POOL: {old_ip} -> {new_ip} {reason}".strip())
    return entry


async def auto_ip_replace_start(update: Update, context: ContextTypes.DEFAULT_TYPE, old_ip: str):
    """Ask for the new IP to replace the old one."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    entry = None
    for e in pool:
        if e["ip"] == old_ip:
            entry = e
            break
    if not entry:
        await safe_edit_text(q, context, "IP не найден в пуле.")
        return
    label = entry.get("label", "")
    name = f" ({label})" if label else ""
    context.user_data['await_aip_replace'] = old_ip
    await safe_edit_text(q, context,
        f"🔄 Замена <code>{old_ip}</code>{name}\n\nВведите новый IP:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='aip_menu')]]))

async def auto_ip_replace_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Receive new IP and replace the old one in the pool."""
    old_ip = context.user_data.pop('await_aip_replace', None)
    if not old_ip:
        return
    new_ip = update.message.text.strip()
    if not is_valid_host(new_ip):
        await update.message.reply_text("Неверный IP/домен. Повторите или /start для отмены.")
        context.user_data['await_aip_replace'] = old_ip
        return
    # pool + RR/ISP/group files + GOST record, all in one place
    entry = pool_replace_ip(old_ip, new_ip)
    if entry is None:
        await update.message.reply_text(f"IP {old_ip} не найден в пуле.")
        return
    label = entry.get("label", "")
    name = f" ({label})" if label else ""
    await update.message.reply_text(
        f"✅ IP заменён:\n<code>{old_ip}</code> → <code>{new_ip}</code>{name}\n\nЛогин/пароль/название сохранены.",
        parse_mode="HTML")

async def auto_ip_toggle_isp(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Toggle ISP separation mode."""
    global auto_ip_state
    q = update.callback_query
    await q.answer()
    auto_ip_state["isp_mode"] = not auto_ip_state.get("isp_mode", False)
    _save_auto_ip_state(auto_ip_state)
    if auto_ip_state["isp_mode"]:
        # Initialize ISP files from current general IP if empty
        current_ip = rr_read_file(RR_IP_FILE, "").strip()
        pptp_ip = rr_read_file(RR_PPTP_IP_FILE, "").strip()
        for isp in ISP_LIST:
            if not _get_current_isp_ip(isp) and current_ip:
                _set_current_isp_ip(isp, current_ip)
                auto_ip_state[f"current_{isp}"] = current_ip
            # Initialize PPTP ISP files
            pptp_file = ISP_PPTP_FILES.get(isp)
            if pptp_file and pptp_ip:
                existing = rr_read_file(pptp_file, "").strip()
                if not existing:
                    rr_write_file(pptp_file, pptp_ip + "\n")
        _save_auto_ip_state(auto_ip_state)
    await auto_ip_menu(update, context)


async def auto_ip_switch_isp(update: Update, context: ContextTypes.DEFAULT_TYPE, isp: str):
    """Show picker to switch IP for a specific ISP."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    avail = _pool_for_isp(pool, isp)
    if not avail:
        await safe_edit_text(q, context,
            f"Нет IP в пуле для {ISP_NAMES.get(isp, isp)}.\n"
            f"Добавьте IP или поставьте тег '{ISP_NAMES.get(isp, isp)}' / 'АГТС+Телеком'.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    current = _get_current_isp_ip(isp)
    kb = []
    g_ips = group_ips()
    for entry in avail:
        ip = entry["ip"]
        label = entry.get("label", "")
        marker = " ◀️ (текущий)" if ip == current else ""
        if ip in g_ips:
            marker += f" [👥 {g_ips[ip]}]"
        kb.append([InlineKeyboardButton(
            f"{ip} ({label}){marker}",
            callback_data=f"aip_isp_set:{isp}:{ip}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context,
        f"Выберите IP для <b>{ISP_NAMES.get(isp, isp)}</b>:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_isp_set(update: Update, context: ContextTypes.DEFAULT_TYPE, isp: str, ip: str):
    """Set current IP for a specific ISP only (does NOT touch general file)."""
    global auto_ip_state
    q = update.callback_query
    await q.answer()
    old_ip = _get_current_isp_ip(isp)
    _apply_isp_ip(isp, ip)  # writes the PPTP file only when PPTP is on
    rr_append_history(f"ISP-{isp.upper()}: {old_ip} -> {ip}")
    what = "VPN + PPTP" if auto_ip_state.get("pptp") else "VPN (PPTP выкл — не трогали)"
    await safe_edit_text(q, context,
        f"✅ <b>{ISP_NAMES.get(isp, isp)}</b> IP сменён:\n"
        f"<code>{old_ip}</code> → <code>{ip}</code>\n"
        f"<i>Обновлено: {what} ({ISP_NAMES.get(isp, isp)}). Общий IP не изменён.</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')]]))


# =====================================================================
#  IP GROUPS — small groups of routers, each on its own front IP
# =====================================================================
# Tests on АГТС showed shaping is triggered by load on one IP: 26 routers on
# one address got shaped in 7-10 min, 4 routers on another held for hours.
# So routers are split into small groups, each pulling its own file
# current_vpn_ip_g_<id>.txt. When one IP gets shaped only that group moves.
# A router is in at most one group; outside groups it follows its ISP tag.
IP_GROUPS_FILE = "/root/monitor_bot/ip_groups.json"
_IPG_ID_RE = re.compile(r"^[a-z0-9]{1,12}$")


def load_ip_groups() -> dict:
    """{gid: {"name": str, "ip": str, "routers": [cn, ...]}}"""
    try:
        with open(IP_GROUPS_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_ip_groups(groups: dict):
    atomic_write(IP_GROUPS_FILE, json.dumps(groups, ensure_ascii=False, indent=1))


def group_ips() -> dict:
    """{ip: group name} for IPs pinned to IP groups. Auto IP must not hand
    these to a whole ISP — that would pile the load back onto one address."""
    out = {}
    for gid, g in load_ip_groups().items():
        if g.get("ip"):
            out[g["ip"]] = g.get("name", gid)
    return out


def ip_group_of(cn: str, groups: dict = None):
    groups = groups if groups is not None else load_ip_groups()
    for gid, g in groups.items():
        if cn in g.get("routers", []):
            return gid
    return None


def ip_group_file(gid: str) -> str:
    return f"/var/www/html/current_vpn_ip_g_{gid}.txt"


def router_ip_source(cn: str, groups: dict = None) -> tuple:
    """(vpn_path, pptp_path) this router should pull, as URL paths.

    Group wins over ISP tag. On these Padavan builds the "Remote VPN Server"
    field (vpnc_peer) is the PRIMARY remote for OpenVPN too — the script
    syncs that field from the PPTP source. So for OpenVPN routers the PPTP
    source must be the very same file as the VPN source, or OpenVPN keeps
    connecting to whatever the PPTP file says (seen: group IP in the
    extended config, but the tunnel sitting on an АГТС address from the
    field). Only real PPTP routers keep their own PPTP file."""
    routers = load_routers()
    r = routers.get(cn, {})
    isp = r.get("isp", "")
    isp_vpn = {"agts": "/current_vpn_ip_agts.txt", "telekom": "/current_vpn_ip_telekom.txt"}
    isp_pptp = {"agts": "/current_pptp_ip_agts.txt", "telekom": "/current_pptp_ip_telekom.txt"}
    vpn = isp_vpn.get(isp, "/current_vpn_ip.txt")
    pptp = isp_pptp.get(isp, "/current_pptp_ip.txt")
    gid = ip_group_of(cn, groups)
    if gid:
        vpn = f"/current_vpn_ip_g_{gid}.txt"
    if r.get("vpn_type") != "pptp":
        pptp = vpn
    return vpn, pptp


def _ip_source_shell(cn: str, groups: dict = None) -> str:
    """Shell that points the router at its IP source.

    Writes /etc/storage/rr_ip_source (read by update_script v9+, survives
    self-update) AND edits the SOURCE_PATH lines in the current script so
    routers still on v8 follow too. Replaces the old ISP sed, which only
    worked on a pristine script and was lost on every self-update."""
    vpn, pptp = router_ip_source(cn, groups)
    # The script only syncs vpnc_peer when the IP changes, so a router whose
    # extended config already matches would keep a stale field forever. We
    # know the target IP here, so set the field right away (OpenVPN routers).
    peer = ""
    if pptp == vpn:
        ip = rr_read_file("/var/www/html" + vpn, "").strip().split(":")[0]
        if ip and is_valid_host(ip):
            peer = f'nvram set vpnc_peer="{ip}" ; nvram commit >/dev/null 2>&1 ; '
    return (
        peer +
        f"printf '%s\\n%s\\n' '{vpn}' '{pptp}' > /etc/storage/rr_ip_source ; "
        f"sed -i 's|^SOURCE_PATH=\"/current_[a-z]*_ip[A-Za-z0-9_]*\\.txt\"|SOURCE_PATH=\"{vpn}\"|' "
        f"/etc/storage/update_script.sh ; "
        f"sed -i 's|^PPTP_SOURCE_PATH=\"/current_[a-z]*_ip[A-Za-z0-9_]*\\.txt\"|PPTP_SOURCE_PATH=\"{pptp}\"|' "
        f"/etc/storage/update_script.sh ; "
    )


IP_SRC_PENDING_FILE = "/root/monitor_bot/ip_src_pending.json"


def _ipsrc_pending_load() -> list:
    try:
        with open(IP_SRC_PENDING_FILE, encoding="utf-8") as f:
            return list(json.load(f))
    except Exception:
        return []


def _ipsrc_pending_update(ok: list, bad: list):
    """Remember routers whose IP source could not be applied (offline), so
    the watcher applies it when they come back. Successful ones drop out."""
    cur = set(_ipsrc_pending_load())
    cur = (cur - set(ok)) | set(bad)
    atomic_write(IP_SRC_PENDING_FILE, json.dumps(sorted(cur)))


def _ipsrc_push_cmd(cn: str, groups: dict) -> str:
    return (_ip_source_shell(cn, groups) +
            "mtd_storage.sh save >/dev/null 2>&1 && echo SRC_OK ; "
            "( sleep 2 ; /etc/storage/update_script.sh >/dev/null 2>&1 ) >/dev/null 2>&1 &")


async def ipsrc_pending_watcher(app):
    """Every 5 min: apply the IP source to routers that were offline when a
    group was changed. Without this a router switched on later keeps its old
    source and cron pulls the wrong IP (seen on ASTU)."""
    await asyncio.sleep(120)
    while True:
        try:
            pending = _ipsrc_pending_load()
            if pending:
                routers = load_routers()
                online = get_online_clients() | {cn for cn, v in routers.items()
                                                 if v.get("vpn_type") == "pptp"}
                groups = load_ip_groups()
                ok_names, gone = [], []
                for cn in pending:
                    if cn not in routers:
                        gone.append(cn)
                        continue
                    if cn not in online:
                        continue
                    try:
                        ok, out = await asyncio.to_thread(router_ssh_exec, cn, _ipsrc_push_cmd(cn, groups), 25)
                    except Exception:
                        ok, out = False, ""
                    if ok and "SRC_OK" in out:
                        ok_names.append(cn)
                if ok_names or gone:
                    _ipsrc_pending_update(ok_names + gone, [])
                if ok_names:
                    lines = []
                    for cn in ok_names:
                        gid = ip_group_of(cn, groups)
                        where = f"группа {groups[gid].get('name', gid)}" if gid else "IP провайдера"
                        lines.append(f"  • <b>{escape(cn)}</b> → {escape(where)}")
                    await app.bot.send_message(ADMIN_ID,
                        "👥 <b>Появились в сети — источник IP применён:</b>\n" + "\n".join(lines),
                        parse_mode="HTML")
        except Exception as e:
            logger.warning("ipsrc_pending_watcher: %s", e)
        await asyncio.sleep(300)


async def _ipg_push(q, context, cns: list, title: str) -> tuple:
    """Apply IP sources to routers over SSH, with a progress line.
    Runs the script in the background right away, so the router picks up
    its new IP now instead of on the next cron run."""
    groups = load_ip_groups()
    total = len(cns)
    ok_names, bad = [], []
    for i, cn in enumerate(cns, 1):
        try:
            await safe_edit_text(q, context, f"{title}\n⏳ {i}/{total} — <b>{escape(cn)}</b>",
                                 parse_mode="HTML")
        except Exception:
            pass
        cmd = _ipsrc_push_cmd(cn, groups)
        try:
            ok, out = await asyncio.to_thread(router_ssh_exec, cn, cmd, 25)
        except Exception as e:
            ok, out = False, str(e)
        if ok and "SRC_OK" in out:
            ok_names.append(cn)
        else:
            bad.append(cn)
    _ipsrc_pending_update(ok_names, bad)
    lines = []
    if ok_names:
        lines.append(f"✅ Применено: {', '.join(escape(c) for c in ok_names)}")
    if bad:
        lines.append(f"⏳ Не ответили (оффлайн / SSH): {', '.join(escape(c) for c in bad)}\n"
                     f"<i>Бот применит сам, как только они появятся в сети, и напишет.</i>")
    return "\n".join(lines), bad


def _ipg_text_kb(gid: str):
    groups = load_ip_groups()
    g = groups.get(gid)
    if not g:
        return "Группа не найдена.", [[InlineKeyboardButton("◀️ Группы", callback_data='ipg_menu')]]
    routers = load_routers()
    online = get_online_clients()
    rlines = []
    for cn in sorted(g.get("routers", []), key=_natural_key):
        st = "🟢" if cn in online else "🔴"
        icon = {"agts": "🏢", "telekom": "📡"}.get(routers.get(cn, {}).get("isp", ""), "")
        rlines.append(f"  {st} {icon} {escape(cn)}")
    text = (f"👥 <b>Группа {escape(g.get('name', gid))}</b>\n\n"
            f"IP: <code>{escape(g.get('ip') or 'не задан')}</code>\n"
            f"Файл: <code>current_vpn_ip_g_{gid}.txt</code>\n"
            f"Роутеров: <b>{len(g.get('routers', []))}</b>\n" +
            ("\n".join(rlines) if rlines else "  <i>пусто</i>"))
    kb = [
        [InlineKeyboardButton("☑️ Роутеры группы", callback_data=f'ipg_sel:{gid}')],
        [InlineKeyboardButton("🌐 Сменить IP группы", callback_data=f'ipg_ip:{gid}')],
        [InlineKeyboardButton("🔁 Применить на роутеры", callback_data=f'ipg_push:{gid}')],
        [InlineKeyboardButton("🗑 Удалить группу", callback_data=f'ipg_del:{gid}')],
        [InlineKeyboardButton("◀️ Группы", callback_data='ipg_menu')],
    ]
    return text, kb


async def ipg_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    groups = load_ip_groups()
    lines = ["👥 <b>Группы IP</b>\n",
             "Небольшие группы роутеров, у каждой свой фронт-IP.",
             "Шейпинг одного IP задевает только его группу.",
             "Роутер вне групп тянет IP своего провайдера.\n"]
    kb = []
    for gid, g in sorted(groups.items()):
        n = len(g.get("routers", []))
        kb.append([InlineKeyboardButton(
            f"👥 {g.get('name', gid)} · {n} роут. · {g.get('ip') or 'IP не задан'}",
            callback_data=f'ipg_view:{gid}')])
    if not groups:
        lines.append("<i>Групп пока нет.</i>")
    kb.append([InlineKeyboardButton("➕ Создать группу", callback_data='ipg_new')])
    kb.append([InlineKeyboardButton("🐌 Шейпинг: наблюдение и журнал", callback_data='shp_menu')])
    kb.append([InlineKeyboardButton("🔁 Прописать источник IP всем онлайн", callback_data='ipg_push_every')])
    kb.append([InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')])
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def ipg_push_every(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Write rr_ip_source on every online router (group or ISP file).

    Needed once before update_script v9 goes out: routers deployed earlier
    only carry the old in-script sed, which self-update wipes — without the
    file they would fall back to the general IP after updating."""
    q = update.callback_query
    routers = load_routers()
    online = get_online_clients()
    cns = [cn for cn in sorted(routers, key=_natural_key) if cn in online]
    if not cns:
        await safe_edit_text(q, context, "Нет онлайн роутеров."); return
    report, bad = await _ipg_push(q, context, cns, "🔁 Прописываю источник IP")
    await safe_edit_text(q, context,
        f"🔁 <b>Источник IP прописан</b>: {len(cns) - len(bad)}/{len(cns)}\n\n{report}",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("👥 Группы", callback_data='ipg_menu')]]))


async def ipg_view(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    text, kb = _ipg_text_kb(gid)
    await safe_edit_text(update.callback_query, context, text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def ipg_new_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    _clear_awaits(context)
    context.user_data['await_ipg_new'] = True
    await safe_edit_text(update.callback_query, context,
        "➕ <b>Новая группа</b>\n\nВведите имя группы: латиница и цифры, до 12 знаков.\n"
        "Например: <code>g1</code>, <code>gts2</code>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='ipg_menu')]]))


async def ipg_new_got(update: Update, context: ContextTypes.DEFAULT_TYPE):
    context.user_data.pop('await_ipg_new', None)
    name = update.message.text.strip()
    gid = name.lower()
    back = InlineKeyboardMarkup([[InlineKeyboardButton("👥 Группы", callback_data='ipg_menu')]])
    if not _IPG_ID_RE.match(gid):
        await update.message.reply_text("❌ Имя: только латиница и цифры, до 12 знаков.", reply_markup=back)
        return
    groups = load_ip_groups()
    if gid in groups:
        await update.message.reply_text("❌ Такая группа уже есть.", reply_markup=back)
        return
    groups[gid] = {"name": name, "ip": "", "routers": []}
    save_ip_groups(groups)
    text, kb = _ipg_text_kb(gid)
    await update.message.reply_text("✅ Группа создана. Теперь задайте IP и добавьте роутеры.\n\n" + text,
                                    parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ipg_select(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    """Checkbox list of all routers for one group."""
    q = update.callback_query
    groups = load_ip_groups()
    if gid not in groups:
        await safe_edit_text(q, context, "Группа не найдена."); return
    key = f'ipg_sel_{gid}'
    if key not in context.user_data:
        context.user_data[key] = list(groups[gid].get("routers", []))
    sel = context.user_data[key]
    routers = load_routers()
    online = get_online_clients()
    kb = []
    for cn in sorted(routers, key=_natural_key):
        other = ip_group_of(cn, groups)
        check = "☑️" if cn in sel else "☐"
        st = "🟢" if cn in online else "🔴"
        icon = {"agts": "🏢", "telekom": "📡"}.get(routers[cn].get("isp", ""), "")
        note = f" [{groups[other].get('name', other)}]" if other and other != gid else ""
        if len(f"ipg_tog:{gid}:{cn}") <= 64:
            kb.append([InlineKeyboardButton(f"{check} {st}{icon} {cn}{note}",
                                            callback_data=f"ipg_tog:{gid}:{cn}")])
    kb.append([InlineKeyboardButton(f"✅ Сохранить и применить ({len(sel)})", callback_data=f'ipg_save:{gid}')])
    kb.append([InlineKeyboardButton("◀️ Назад без сохранения", callback_data=f'ipg_view:{gid}')])
    await safe_edit_text(q, context,
        f"☑️ <b>Роутеры группы {escape(groups[gid].get('name', gid))}</b>\n"
        f"Выбрано: <b>{len(sel)}</b>. В [скобках] — уже в другой группе "
        f"(при сохранении перейдёт в эту).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ipg_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str, cn: str):
    key = f'ipg_sel_{gid}'
    sel = context.user_data.setdefault(key, list(load_ip_groups().get(gid, {}).get("routers", [])))
    if cn in sel:
        sel.remove(cn)
    else:
        sel.append(cn)
    await ipg_select(update, context, gid)


async def ipg_save(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    q = update.callback_query
    groups = load_ip_groups()
    if gid not in groups:
        await safe_edit_text(q, context, "Группа не найдена."); return
    sel = context.user_data.pop(f'ipg_sel_{gid}', None)
    if sel is None:
        await ipg_view(update, context, gid); return
    old = set(groups[gid].get("routers", []))
    new = set(sel)
    # A router lives in one group only: pull it out of any other group.
    for ogid, og in groups.items():
        if ogid != gid:
            og["routers"] = [c for c in og.get("routers", []) if c not in new]
    groups[gid]["routers"] = sorted(new, key=_natural_key)
    save_ip_groups(groups)
    changed = sorted((new - old) | (old - new), key=_natural_key)
    note = ""
    if not groups[gid].get("ip") and (new - old):
        note = ("\n\n⚠️ У группы ещё нет IP — до его задания роутеры этой группы "
                "получат пустой файл и останутся на прежнем адресе.")
    report = (await _ipg_push(q, context, changed, f"👥 Группа {escape(groups[gid].get('name', gid))}"))[0] \
        if changed else "Состав не изменился."
    text, kb = _ipg_text_kb(gid)
    await safe_edit_text(q, context, report + note + "\n\n" + text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def ipg_push_all(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    q = update.callback_query
    g = load_ip_groups().get(gid)
    if not g or not g.get("routers"):
        await safe_edit_text(q, context, "В группе нет роутеров.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data=f'ipg_view:{gid}')]]))
        return
    report, _bad = await _ipg_push(q, context, list(g["routers"]), f"👥 Группа {escape(g.get('name', gid))}")
    text, kb = _ipg_text_kb(gid)
    await safe_edit_text(q, context, report + "\n\n" + text, parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def ipg_ip_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    q = update.callback_query
    g = load_ip_groups().get(gid)
    if not g:
        await safe_edit_text(q, context, "Группа не найдена."); return
    used = {og.get("ip"): og.get("name", ogid) for ogid, og in load_ip_groups().items()
            if og.get("ip") and ogid != gid}
    kb = []
    for e in load_ip_pool():
        ip = e["ip"]
        mark = " ◀️" if ip == g.get("ip") else (f" [{used[ip]}]" if ip in used else "")
        kb.append([InlineKeyboardButton(f"{ip} ({e.get('label', '')}){mark}",
                                        callback_data=f"ipg_ipset:{gid}:{ip}")])
    kb.append([InlineKeyboardButton("✏️ Ввести IP вручную", callback_data=f'ipg_iptype:{gid}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data=f'ipg_view:{gid}')])
    await safe_edit_text(q, context,
        f"🌐 <b>IP для группы {escape(g.get('name', gid))}</b>\n"
        f"Сейчас: <code>{escape(g.get('ip') or 'не задан')}</code>\n\n"
        f"Выберите из пула Авто IP или введите вручную. [в скобках] — IP уже у "
        f"другой группы: лучше не ставить один IP двум группам, иначе на нём "
        f"снова соберётся много роутеров.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def ipg_set_ip(q_or_msg, context, gid: str, ip: str):
    groups = load_ip_groups()
    g = groups.get(gid)
    back = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Группа", callback_data=f'ipg_view:{gid}')]])
    if not g:
        text = "Группа не найдена."
    elif not is_valid_host(ip):
        text = f"❌ Неверный IP: {escape(ip)}"
    else:
        old = g.get("ip", "")
        g["ip"] = ip
        if ip != old:
            g["ip_since"] = time.time()
        save_ip_groups(groups)
        atomic_write(ip_group_file(gid), ip + "\n")
        rr_append_history(f"GROUP-{gid}: {old or '—'} -> {ip}")
        text = (f"✅ IP группы <b>{escape(g.get('name', gid))}</b>: "
                f"<code>{escape(old or '—')}</code> → <code>{escape(ip)}</code>\n"
                f"<i>Роутеры группы подхватят его в течение 5 минут.</i>")
    if hasattr(q_or_msg, "message") and hasattr(q_or_msg, "data"):
        await safe_edit_text(q_or_msg, context, text, parse_mode="HTML", reply_markup=back)
    else:
        await q_or_msg.reply_text(text, parse_mode="HTML", reply_markup=back)


async def ipg_del_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    g = load_ip_groups().get(gid, {})
    n = len(g.get("routers", []))
    await safe_edit_text(update.callback_query, context,
        f"🗑 Удалить группу <b>{escape(g.get('name', gid))}</b>?\n\n"
        f"{n} роутеров вернутся на IP своего провайдера (АГТС / Телеком / общий).",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Да, удалить", callback_data=f'ipg_delok:{gid}')],
            [InlineKeyboardButton("◀️ Назад", callback_data=f'ipg_view:{gid}')]]))


async def ipg_delete(update: Update, context: ContextTypes.DEFAULT_TYPE, gid: str):
    q = update.callback_query
    groups = load_ip_groups()
    g = groups.pop(gid, None)
    if g is None:
        await ipg_menu(update, context); return
    save_ip_groups(groups)   # routers are out of the group before we push
    members = list(g.get("routers", []))
    report, bad = (await _ipg_push(q, context, members, f"🗑 Удаляю группу {escape(g.get('name', gid))}")) \
        if members else ("", [])
    # Keep the group's IP file while some router still points at it (it was
    # offline): otherwise it would get a 404 and could not refresh its IP.
    if not bad:
        try:
            os.remove(ip_group_file(gid))
        except OSError:
            pass
    await safe_edit_text(q, context,
        f"🗑 Группа <b>{escape(g.get('name', gid))}</b> удалена.\n{report}",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("👥 Группы", callback_data='ipg_menu')]]))


# =====================================================================
#  SHAPING WATCH — catch a shaped front IP by speed, not by blocking
# =====================================================================
# Auto IP only notices a front that is blocked (ping fails). A shaped IP
# still answers — it is just slow, and nobody noticed g3 sitting at
# 0.7 Мбит/с for hours. Now that the UDP speed test reads true numbers,
# a light probe per group (and per ISP IP) every N minutes catches it:
# slow while the router's CPU is free, on two probes in a row = shaped.
# By default it only notifies; auto-replacement is a switch. Every hit is
# logged with the IP's age and traffic so far — that is how we find out
# what actually triggers the shaping.
SHAPING_FILE = "/root/monitor_bot/shaping.json"
SHAPING_LOG_FILE = "/root/monitor_bot/shaping_log.json"
SHAPING_PROBE_MBPS = 8      # enough to tell 0.7 from 5+, ~6 MB per probe
SHAPING_PROBE_S = 4
SHAPING_PROBE_WARMUP = 2
SHAPING_INTERVALS = (20, 30, 60)


def _shp_load() -> dict:
    try:
        with open(SHAPING_FILE, encoding="utf-8") as f:
            st = json.load(f)
    except Exception:
        st = {}
    st.setdefault("enabled", True)
    st.setdefault("auto_replace", False)
    st.setdefault("interval", 30)
    st.setdefault("threshold", 1.5)
    st.setdefault("strikes", {})     # key -> consecutive slow passes
    st.setdefault("alerted", {})     # key -> ip already reported
    st.setdefault("last", {})        # key -> {"ts", "ip", "probes": [[cn, mbps, cpu]]}
    st.setdefault("cpu", {})         # cn -> last seen CPU %, to pick idle probes
    st.setdefault("since", {})       # ip -> first time seen in use (for ISP IPs)
    st.setdefault("off", [])         # keys the admin chose not to watch
    return st


def _shp_save(st: dict):
    atomic_write(SHAPING_FILE, json.dumps(st, ensure_ascii=False))


def _shp_log_add(entry: dict):
    try:
        with open(SHAPING_LOG_FILE, encoding="utf-8") as f:
            log = json.load(f)
    except Exception:
        log = []
    log.append(entry)
    atomic_write(SHAPING_LOG_FILE, json.dumps(log[-200:], ensure_ascii=False))


def _shp_targets() -> list:
    """[(key, title, ip, [routers])] — every group, then each ISP's own IP
    with the routers that really pull it (not in a group)."""
    routers = load_routers()
    ipg = load_ip_groups()
    out = []
    for gid, g in sorted(ipg.items()):
        if g.get("ip") and g.get("routers"):
            out.append((f"g:{gid}", f"👥 {g.get('name', gid)}", g["ip"], list(g["routers"])))
    for isp in ISP_LIST:
        ip = _get_current_isp_ip(isp)
        members = [cn for cn, r in routers.items() if r.get("isp") == isp and not ip_group_of(cn, ipg)]
        if ip and members:
            icon = {"agts": "🏢", "telekom": "📡"}[isp]
            out.append((f"isp:{isp}", f"{icon} {ISP_NAMES[isp]}", ip, members))
    return out


def _fmt_age(seconds: float) -> str:
    h = int(seconds // 3600)
    m = int(seconds % 3600 // 60)
    return f"{h}ч {m}м" if h else f"{m}м"


def _ip_traffic_gb(routers_list: list) -> float:
    total = 0
    for cn in routers_list:
        v = traffic_usage.get(cn) if isinstance(traffic_usage, dict) else None
        if v:
            total += v.get("rx", 0) + v.get("tx", 0)
    return total / 1024 ** 3


async def _shp_probe(cn: str):
    """Light UDP probe of one router -> (mbps or None, cpu or None, reason)."""
    vpn_ip = get_router_ip(cn)
    if not vpn_ip:
        return None, None, "нет IP туннеля"
    stop = threading.Event()
    blaster = asyncio.create_task(asyncio.to_thread(_udp_blast, vpn_ip, SHAPING_PROBE_MBPS, stop))
    try:
        ok, out = await asyncio.wait_for(
            asyncio.to_thread(router_ssh_exec, cn,
                              _speed_udp_cmd(SHAPING_PROBE_S, SHAPING_PROBE_WARMUP), 30),
            timeout=40)
    except Exception:
        ok, out = False, ""
    finally:
        stop.set()
        try:
            await blaster
        except Exception:
            pass
    if not ok:
        return None, None, "SSH не ответил"
    cpu = _parse_cpu_busy(out)
    mbps, txt = _parse_speed(out)
    if "rx:" not in out:
        return None, cpu, "нет ответа скрипта"
    if txt == "нет туннеля":
        return None, cpu, "не найден интерфейс туннеля"
    return mbps, cpu, ""


async def _shp_swap_group(gid: str, reason_note: str = "") -> str:
    """Move a group to a spare IP that answers. Returns the new IP or ''.
    Then the shaped address gets a new IP on its AWS server — started only
    after the group file is written, so the two never edit it at once.
    No spare found: the group stays and follows the new address in place."""
    shaped = load_ip_groups().get(gid, {}).get("ip", "")
    new_ip = await _shp_swap_group_move(gid, reason_note)
    if shaped:
        aws_swap_bg(shaped, "shaping")
    return new_ip


async def _shp_swap_group_move(gid: str, reason_note: str = "") -> str:
    pool = load_ip_pool()
    groups = load_ip_groups()
    g = groups.get(gid)
    if not g:
        return ""
    for e in _group_spare_candidates(pool, gid):
        if e["ip"] == g.get("ip"):
            continue
        ok = await asyncio.to_thread(ping_via_ssh, e["ip"], e.get("ssh_user", "root"),
                                     e.get("ssh_pass", ""), AUTO_IP_TM_CHECK)
        if ok:
            old = g.get("ip", "")
            g["ip"] = e["ip"]
            g["ip_since"] = time.time()
            save_ip_groups(groups)
            atomic_write(ip_group_file(gid), e["ip"] + "\n")
            rr_append_history(f"SHAPING-GROUP-{gid}: {old} -> {e['ip']} {reason_note}".strip())
            return e["ip"]
    return ""


async def shaping_watch(app):
    await asyncio.sleep(240)
    while True:
        st = _shp_load()
        interval = st.get("interval", 30)
        if st.get("enabled"):
            try:
                await _shp_pass(app, st)
            except Exception as e:
                logger.warning("shaping_watch: %s", e)
        await asyncio.sleep(max(5, interval) * 60)


async def _shp_pass(app, st: dict):
    online = get_online_clients()
    now = time.time()
    thr = st.get("threshold", 1.5)
    ipg = load_ip_groups()
    off = set(st.get("off", []))
    for key, title, ip, members in _shp_targets():
        if key in off:
            continue   # unticked by the admin (e.g. АГТС — the answer is known)
        cands = [cn for cn in members if cn in online]
        if not cands:
            continue
        st["since"].setdefault(ip, now)
        # idle routers first: their reading is the line, not their own load
        cands.sort(key=lambda c: st["cpu"].get(c, 50))
        probes = []
        errs = []
        verdict = None   # True = slow, False = fine
        for cn in cands[:3]:
            mbps, cpu, why = await _shp_probe(cn)
            if cpu is not None:
                st["cpu"][cn] = cpu
            if mbps is None:
                errs.append(f"{cn}: {why}")
                continue
            probes.append([cn, round(mbps, 1), cpu])
            if mbps >= thr:
                verdict = False
                break
            if cpu is not None and cpu < SPEED_BUSY_CPU:
                verdict = True      # slow on a free router: believe it
                break
            # slow but busy router — try another one before deciding
        st["last"][key] = {"ts": now, "ip": ip, "probes": probes, "slow": verdict, "errs": errs}
        if verdict is None:
            continue
        if not verdict:
            st["strikes"][key] = 0
            if st["alerted"].get(key) == ip:
                st["alerted"].pop(key, None)   # recovered
            continue
        st["strikes"][key] = st["strikes"].get(key, 0) + 1
        if st["strikes"][key] < 2 or st["alerted"].get(key) == ip:
            continue
        # Two slow passes in a row on this IP — report (and maybe act)
        gid = key[2:] if key.startswith("g:") else ""
        since = (ipg.get(gid, {}).get("ip_since") if gid else None) or st["since"].get(ip, now)
        age = now - since
        traffic = _ip_traffic_gb(members)
        pr = ", ".join(f"{c} {m} Мбит/с" + (f" (CPU {u}%)" if u is not None else "") for c, m, u in probes)
        action = "уведомление"
        new_ip = ""
        if gid and st.get("auto_replace"):
            new_ip = await _shp_swap_group(gid, "(шейпинг)")
            action = f"автозамена → {new_ip}" if new_ip else "автозамена: нет свободного IP"
        _shp_log_add({"ts": now, "key": key, "title": title, "ip": ip, "age_s": int(age),
                      "traffic_gb": round(traffic, 2), "routers": len(members),
                      "probes": probes, "action": action})
        st["alerted"][key] = ip
        st["strikes"][key] = 0
        text = (f"🐌 <b>Шейпинг: {escape(title)}</b> · <code>{ip}</code>\n"
                f"{escape(pr)}\n"
                f"Два замера подряд ниже {thr} Мбит/с при свободном процессоре.\n"
                f"IP в работе: {_fmt_age(age)} · трафик за сегодня: {traffic:.1f} ГБ · "
                f"роутеров: {len(members)}")
        kb = []
        if new_ip:
            text += f"\n\n🔄 Группа переведена на <code>{new_ip}</code>, роутеры подхватят за 5 минут."
        elif gid:
            if st.get("auto_replace"):
                text += "\n\n⚠️ Свободного рабочего IP для замены нет — добавьте IP «Для групп»."
            kb.append([InlineKeyboardButton("🔄 Сменить IP группы на запасной", callback_data=f"shp_swap:{gid}")])
        else:
            kb.append([InlineKeyboardButton("🔄 Авто IP", callback_data="aip_menu")])
        kb.append([InlineKeyboardButton("🐌 Шейпинг", callback_data="shp_menu")])
        try:
            await app.bot.send_message(ADMIN_ID, text, parse_mode="HTML",
                                       reply_markup=InlineKeyboardMarkup(kb))
        except Exception:
            pass
    _shp_save(st)


async def shp_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    st = _shp_load()
    lines = ["🐌 <b>Наблюдение за шейпингом</b>\n",
             f"Раз в <b>{st['interval']} мин</b> лёгкий замер (~6 МБ) самого свободного "
             f"роутера каждой группы и каждого провайдера. Ниже {st['threshold']} Мбит/с "
             f"при свободном CPU два раза подряд = шейпинг.\n",
             f"Наблюдение: <b>{'вкл' if st['enabled'] else 'выкл'}</b> · "
             f"автозамена IP групп: <b>{'вкл' if st['auto_replace'] else 'выкл'}</b>\n",
             "<b>Последние замеры:</b>"]
    now = time.time()
    off = set(st.get("off", []))
    for key, title, ip, members in _shp_targets():
        if key in off:
            lines.append(f"  ☐ {escape(title)} · <code>{ip}</code> — не наблюдаем")
            continue
        last = st["last"].get(key)
        if not last:
            lines.append(f"  {escape(title)} · <code>{ip}</code> — ещё не мерили")
            continue
        mark = {True: "🐌", False: "✅", None: "❔"}[last.get("slow")]
        pr = ", ".join(f"{c} {m}" for c, m, _ in last.get("probes", [])) or \
            ("нет ответа: " + "; ".join(last.get("errs", [])[:2]) if last.get("errs") else "нет ответа")
        lines.append(f"  {mark} {escape(title)} · <code>{last.get('ip')}</code> — {escape(pr)} "
                     f"({_fmt_age(now - last['ts'])} назад)")
    kb = [
        [InlineKeyboardButton(f"{'🔔' if st['enabled'] else '🔕'} Наблюдение: {'вкл' if st['enabled'] else 'выкл'}",
                              callback_data="shp_toggle")],
        [InlineKeyboardButton(f"🔄 Автозамена IP групп: {'вкл' if st['auto_replace'] else 'выкл'}",
                              callback_data="shp_auto")],
        [InlineKeyboardButton(f"⏱ Интервал: {st['interval']} мин", callback_data="shp_int")],
        [InlineKeyboardButton("☑️ Что наблюдать", callback_data="shp_pick")],
        [InlineKeyboardButton("📜 Журнал срабатываний", callback_data="shp_log")],
        [InlineKeyboardButton("◀️ Группы IP", callback_data="ipg_menu")],
    ]
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                         reply_markup=InlineKeyboardMarkup(kb))


async def shp_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Tick which groups / ISPs to watch. Fewer targets = less probe traffic."""
    q = update.callback_query
    st = _shp_load()
    off = set(st.get("off", []))
    kb = []
    for key, title, ip, members in _shp_targets():
        mark = "☐" if key in off else "☑️"
        kb.append([InlineKeyboardButton(f"{mark} {title} · {ip} · {len(members)} роут.",
                                        callback_data=f"shp_tgl:{key}")])
    kb.append([InlineKeyboardButton("◀️ Шейпинг", callback_data="shp_menu")])
    n_on = sum(1 for t in _shp_targets() if t[0] not in off)
    await safe_edit_text(q, context,
        f"☑️ <b>Что наблюдать</b>\n\nОтмечено: <b>{n_on}</b>. Каждая отмеченная строка — "
        f"один лёгкий замер (~6 МБ) раз в {st['interval']} мин.\n"
        f"<i>Новые группы наблюдаются сразу, пока их не снять.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def shp_log_view(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    try:
        with open(SHAPING_LOG_FILE, encoding="utf-8") as f:
            log = json.load(f)
    except Exception:
        log = []
    lines = ["📜 <b>Журнал шейпинга</b> (последние 15)\n"]
    if not log:
        lines.append("<i>Срабатываний пока не было.</i>")
    for e in reversed(log[-15:]):
        t = datetime.fromtimestamp(e["ts"], TM_TZ).strftime("%d.%m %H:%M")
        lines.append(f"<b>{t}</b> {escape(e.get('title', ''))} · <code>{e.get('ip')}</code>\n"
                     f"  прожил {_fmt_age(e.get('age_s', 0))}, трафик {e.get('traffic_gb', 0)} ГБ, "
                     f"роутеров {e.get('routers', '?')} → {escape(e.get('action', ''))}")
    await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Шейпинг", callback_data="shp_menu")]]))


async def auto_ip_switch_both(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Pick one shared (АГТС+Телеком) IP and put both ISPs on it."""
    q = update.callback_query
    pool = load_ip_pool()
    g_ips = group_ips()
    shared = [e for e in pool if e.get("isp", "all") == "all" and e["ip"] not in g_ips]
    back = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]])
    if not shared:
        await safe_edit_text(q, context,
            "В пуле нет общих IP.\n\nПоставьте IP тег <b>🏢📡 АГТС+Телеком</b> "
            "(«🏷 Тег ISP»), если он работает без шейпинга у обоих провайдеров.",
            parse_mode="HTML", reply_markup=back)
        return
    cur = {i: _get_current_isp_ip(i) for i in ISP_LIST}
    kb = []
    for e in shared:
        ip = e["ip"]
        marks = "".join(m for i, m in (("agts", "🏢"), ("telekom", "📡")) if cur.get(i) == ip)
        kb.append([InlineKeyboardButton(
            f"{ip} ({e.get('label', '')}){' ' + marks if marks else ''}",
            callback_data=f"aip_both_set:{ip}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context,
        f"🏢📡 <b>Один IP для АГТС и Телекома</b>\n\n"
        f"Сейчас: 🏢 <code>{cur.get('agts') or '—'}</code>, "
        f"📡 <code>{cur.get('telekom') or '—'}</code>\n\n"
        f"Выберите общий IP — его получат оба провайдера (VPN + PPTP).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_both_set(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    pool = load_ip_pool()
    entry = next((e for e in pool if e["ip"] == ip), None)
    if not entry or entry.get("isp", "all") != "all":
        await safe_edit_text(q, context, "Этот IP не помечен как общий (АГТС+Телеком).",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')]]))
        return
    changes = []
    for isp in ISP_LIST:
        old = _get_current_isp_ip(isp)
        if old != ip:
            _apply_isp_ip(isp, ip)
            rr_append_history(f"ISP-{isp.upper()}: {old} -> {ip} (общий IP)")
        changes.append(f"{ISP_NAMES[isp]}: <code>{old or '—'}</code> → <code>{ip}</code>")
    await safe_edit_text(q, context,
        "✅ <b>Оба провайдера на одном IP</b>\n\n" + "\n".join(changes) +
        "\n\n<i>Роутеры подхватят в течение 5 минут. Общий IP (без тега) не изменён.</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')]]))


async def auto_ip_switch_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show picker to switch general IP (routers without ISP tag only)."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool:
        await safe_edit_text(q, context, "Пул пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    current = rr_read_file(RR_IP_FILE).strip()
    kb = []
    for entry in pool:
        ip = entry["ip"]
        label = entry.get("label", "")
        isp_tag = entry.get("isp", "all")
        isp_label = ISP_NAMES.get(isp_tag, isp_tag)
        marker = " ◀️" if ip == current else ""
        kb.append([InlineKeyboardButton(
            f"{ip} ({label}) [{isp_label}]{marker}",
            callback_data=f"aip_all_set:{ip}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context,
        f"✏️ <b>Сменить IP (общий)</b>\n"
        f"Текущий: <code>{current}</code>\n\n"
        f"Для роутеров <b>без ISP тега</b>.\n"
        f"АГТС/Телеком не изменятся.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_all_set(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Set chosen IP as general only (does NOT touch ISP files)."""
    global auto_ip_state
    q = update.callback_query
    await q.answer()
    old_ip = rr_read_file(RR_IP_FILE).strip()
    changed = []
    if auto_ip_state.get("ovpn"):
        rr_write_file(RR_IP_FILE, ip + "\n")
        changed.append("OVPN")
    if auto_ip_state.get("pptp"):
        rr_write_file(RR_PPTP_IP_FILE, ip + "\n")
        changed.append("PPTP")
    _save_auto_ip_state(auto_ip_state)
    rr_append_history(f"GENERAL: {old_ip} -> {ip} ({'+'.join(changed)})")
    await safe_edit_text(q, context,
        f"✅ <b>Общий IP сменён:</b>\n"
        f"<code>{old_ip}</code> → <code>{ip}</code>\n"
        f"<i>Только для роутеров без ISP тега.\nАГТС и Телеком не изменены.</i>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')]]))


async def auto_ip_set_isp_tag(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show pool entries to tag with ISP."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool:
        await safe_edit_text(q, context, "Пул пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    kb = []
    for i, entry in enumerate(pool):
        ip = entry["ip"]
        isp = entry.get("isp", "all")
        label = entry.get("label", "")
        isp_label = ISP_NAMES.get(isp, isp)
        kb.append([InlineKeyboardButton(
            f"{ip} ({label}) [{isp_label}]",
            callback_data=f"aip_tag_pick:{i}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context,
        "🏷 <b>Тег ISP</b>\nВыберите сервер для изменения тега:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_tag_pick(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    """Show ISP options for a pool entry."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if idx >= len(pool):
        await safe_edit_text(q, context, "Ошибка: индекс вне пула.")
        return
    entry = pool[idx]
    ip = entry["ip"]
    label = entry.get("label", "")
    kb = [
        [InlineKeyboardButton("🏢 АГТС", callback_data=f"aip_tag_set:{idx}:agts"),
         InlineKeyboardButton("📡 Телеком", callback_data=f"aip_tag_set:{idx}:telekom")],
        [InlineKeyboardButton("🏢📡 АГТС+Телеком", callback_data=f"aip_tag_set:{idx}:all")],
        [InlineKeyboardButton("👥 Для групп", callback_data=f"aip_tag_set:{idx}:grp")],
        [InlineKeyboardButton("◀️ Назад", callback_data='aip_set_isp')],
    ]
    await safe_edit_text(q, context,
        f"🏷 Тег для <code>{ip}</code> ({label}):\n\n"
        f"<i>🏢📡 АГТС+Телеком — для IP, который работает без шейпинга "
        f"у обоих провайдеров. При блокировке бот ставит такие IP первыми "
        f"и старается держать оба провайдера на одном IP: один блок — "
        f"один сгоревший IP вместо двух.\n"
        f"👥 Для групп — запас только для групп IP: провайдеры его не берут, "
        f"а при блокировке IP группы бот берёт замену отсюда.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def auto_ip_tag_set(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int, isp: str):
    """Apply ISP tag to a pool entry."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if idx >= len(pool):
        await safe_edit_text(q, context, "Ошибка: индекс вне пула.")
        return
    pool[idx]["isp"] = isp
    save_ip_pool(pool)
    ip = pool[idx]["ip"]
    label = pool[idx].get("label", "")
    isp_label = ISP_NAMES.get(isp, isp)
    await safe_edit_text(q, context,
        f"✅ <code>{ip}</code> ({label}) → тег: <b>{isp_label}</b>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Авто IP", callback_data='aip_menu')]]))


async def auto_ip_ping_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ping all IPs in the pool once and show results."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool:
        await safe_edit_text(q, context, "Пул пуст.")
        return
    await safe_edit_text(q, context, "📡 Пингую все IP...", parse_mode="HTML")
    results = []
    for entry in pool:
        ip = entry["ip"]
        label = entry.get("label", "")
        try:
            ok = await asyncio.to_thread(
                ping_via_ssh, ip, entry["ssh_user"], entry["ssh_pass"], AUTO_IP_TM_CHECK
            )
            icon = "🟢" if ok else "🔴"
        except Exception:
            icon = "🔴"
        name = f" ({label})" if label else ""
        results.append(f"{icon} {ip}{name}")
    text = "📡 <b>Пинг IP пула:</b>\n\n" + "\n".join(results)
    kb = [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]
    await q.message.edit_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def auto_ip_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE, mode: str = "ovpn"):
    global auto_ip_enabled, auto_ip_state
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool and not auto_ip_state.get(mode, False):
        await safe_edit_text(q, context, "Пул пуст. Сначала добавьте IP.",
                             reply_markup=InlineKeyboardMarkup(
                                 [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    auto_ip_state[mode] = not auto_ip_state[mode]
    auto_ip_enabled = auto_ip_state["ovpn"] or auto_ip_state["pptp"]
    _save_auto_ip_state(auto_ip_state)
    # Go back to menu to show updated state
    await auto_ip_menu(update, context)

async def auto_ip_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_aip_add'] = 'ip'
    await safe_edit_text(q, context,
        "➕ <b>Добавить сервер в пул</b>\n\n"
        "Введите IP адрес GOST-сервера:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='aip_menu')]]))

async def auto_ip_add_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Multi-step handler: ip -> user -> password -> label -> save."""
    step = context.user_data.get('await_aip_add')
    if not step:
        return
    text = update.message.text.strip()

    if step == 'ip':
        if not is_valid_host(text):
            await update.message.reply_text("Неверный IP/домен. Повторите.")
            return
        context.user_data['aip_new_ip'] = text
        context.user_data['await_aip_add'] = 'user'
        await update.message.reply_text("Введите SSH логин:")

    elif step == 'user':
        context.user_data['aip_new_user'] = text
        context.user_data['await_aip_add'] = 'pass'
        await update.message.reply_text("Введите SSH пароль:")

    elif step == 'pass':
        context.user_data['aip_new_pass'] = text
        context.user_data['await_aip_add'] = 'label'
        await update.message.reply_text("Введите название (метку), например 'Azure Backup 1':")

    elif step == 'label':
        pool = load_ip_pool()
        new_entry = {
            "ip": context.user_data.pop('aip_new_ip'),
            "ssh_user": context.user_data.pop('aip_new_user'),
            "ssh_pass": context.user_data.pop('aip_new_pass'),
            "label": text,
        }
        # Check duplicate
        for e in pool:
            if e["ip"] == new_entry["ip"]:
                context.user_data.pop('await_aip_add', None)
                await update.message.reply_text(f"IP {new_entry['ip']} уже в пуле.")
                return
        pool.append(new_entry)
        save_ip_pool(pool)
        context.user_data.pop('await_aip_add', None)
        await update.message.reply_text(
            f"✅ Добавлен: <code>{new_entry['ip']}</code> ({new_entry['label']})",
            parse_mode="HTML")

async def auto_ip_remove_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if not pool:
        await safe_edit_text(q, context, "Пул пуст.",
                             reply_markup=InlineKeyboardMarkup(
                                 [[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    kb = []
    for entry in pool:
        label = entry.get("label", entry["ip"])
        kb.append([InlineKeyboardButton(
            f"\U0001f5d1 {entry['ip']} ({label})",
            callback_data=f"aip_del:{entry['ip']}")])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context, "Выберите IP для удаления:",
                         reply_markup=InlineKeyboardMarkup(kb))

def pool_remove_ip(ip: str, with_gost: bool) -> bool:
    """Drop `ip` from the Auto IP pool (and its GOST record if asked).
    Callers check ip_in_use() first. Returns False if it was not in the pool."""
    pool = load_ip_pool()
    if not any(e["ip"] == ip for e in pool):
        return False
    save_ip_pool([e for e in pool if e["ip"] != ip])
    if with_gost:
        servers = load_gost_servers()
        if ip in servers:
            servers.pop(ip)
            save_gost_servers(servers)
    rr_append_history(f"POOL: {ip} удалён вручную" + (" (и из GOST)" if with_gost else ""))
    return True


async def auto_ip_remove_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str,
                               mode: str = ""):
    """mode "" = ask; "all" = pool + GOST; "pool" = pool only.
    An IP something is pointed at (ISP, group, general) is never removed:
    Auto IP would stop watching an address routers still pull."""
    q = update.callback_query
    await q.answer()
    back = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='aip_remove')]])
    entry = next((e for e in load_ip_pool() if e["ip"] == ip), None)
    if not entry:
        await safe_edit_text(q, context, f"<code>{ip}</code> уже нет в пуле.", parse_mode="HTML",
                             reply_markup=back)
        return
    label = escape(entry.get("label", ""))
    who = ip_in_use(ip)
    if aws_is_swapping(ip):
        who.append("идёт замена IP в AWS")
    if who:
        await safe_edit_text(q, context,
            f"⛔ <code>{ip}</code> ({label}) сейчас в работе: <b>{escape(', '.join(who))}</b>.\n\n"
            f"Сначала переведите их на другой IP, потом удаляйте.",
            parse_mode="HTML", reply_markup=back)
        return
    in_gost = ip in load_gost_servers()
    if not mode:
        kb = []
        if in_gost:
            kb.append([InlineKeyboardButton("🗑 Из Авто IP и GOST", callback_data=f"aip_delyes:all:{ip}")])
        kb.append([InlineKeyboardButton("🗑 Только из Авто IP" if in_gost else "🗑 Удалить",
                                        callback_data=f"aip_delyes:pool:{ip}")])
        kb.append([InlineKeyboardButton("◀️ Нет", callback_data='aip_remove')])
        extra = ("\nЕсть запись в «GOST серверах» — удалить и её?" if in_gost else "")
        if entry.get("aws"):
            extra += "\n☁️ Сервер в AWS не удаляется."
        await safe_edit_text(q, context, f"🗑 Удалить <code>{ip}</code> ({label}) из пула?{extra}",
                             parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    with_gost = mode == "all"
    pool_remove_ip(ip, with_gost)
    where = "из Авто IP и GOST" if with_gost else "из Авто IP"
    await safe_edit_text(q, context, f"\U0001f5d1 <code>{ip}</code> ({label}) удалён {where}.",
                         parse_mode="HTML", reply_markup=back)

async def auto_ip_reorder_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if len(pool) < 2:
        await safe_edit_text(q, context, "Нужно минимум 2 IP для перестановки.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')]]))
        return
    kb = []
    for i, entry in enumerate(pool):
        label = entry.get("label", entry["ip"])
        row = []
        if i > 0:
            row.append(InlineKeyboardButton("⬆️", callback_data=f'aip_move:{i}:up'))
        else:
            row.append(InlineKeyboardButton(" ", callback_data='aip_reorder'))
        row.append(InlineKeyboardButton(f"{i+1}. {label}", callback_data='aip_reorder'))
        if i < len(pool) - 1:
            row.append(InlineKeyboardButton("⬇️", callback_data=f'aip_move:{i}:down'))
        else:
            row.append(InlineKeyboardButton(" ", callback_data='aip_reorder'))
        kb.append(row)
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='aip_menu')])
    await safe_edit_text(q, context, "↕️ <b>Порядок IP в пуле</b>\nНажмите ⬆️/⬇️ для перемещения:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))

async def auto_ip_move(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int, direction: str):
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    if direction == 'up' and idx > 0:
        pool[idx], pool[idx-1] = pool[idx-1], pool[idx]
    elif direction == 'down' and idx < len(pool) - 1:
        pool[idx], pool[idx+1] = pool[idx+1], pool[idx]
    save_ip_pool(pool)
    await auto_ip_reorder_menu(update, context)

# =====================================================================
#  GOST MANAGEMENT — Functions
# =====================================================================

# -- GOST Templates --
def load_gost_templates() -> List[dict]:
    try:
        with open(GOST_TEMPLATES_FILE, "r") as f:
            return json.loads(f.read())
    except (FileNotFoundError, json.JSONDecodeError):
        return []

def save_gost_templates(templates: List[dict]):
    with open(GOST_TEMPLATES_FILE, "w") as f:
        f.write(json.dumps(templates, indent=2, ensure_ascii=False))


async def gost_tpl_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show saved GOST rule templates."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if not templates:
        lines = "<i>Нет сохранённых шаблонов.</i>"
    else:
        parts = []
        for i, t in enumerate(templates):
            name = t.get("name", f"Шаблон {i+1}")
            rules = t.get("rules", [])
            r_str = ", ".join(f"{r['proto']}:{r['local_port']}→{r['remote_ip']}:{r['remote_port']}"
                              for r in rules[:3])
            if len(rules) > 3:
                r_str += f" +{len(rules)-3}"
            parts.append(f"{i+1}. <b>{escape(name)}</b> ({len(rules)} правил)\n   {r_str}")
        lines = "\n".join(parts)
    kb = [
        [InlineKeyboardButton("➕ Добавить вручную", callback_data='gtpl_add_manual')],
        [InlineKeyboardButton("💾 Сохранить с сервера", callback_data='gtpl_save_pick')],
        [InlineKeyboardButton("📤 Применить шаблон", callback_data='gtpl_apply_pick')],
        [InlineKeyboardButton("🗑 Удалить шаблон", callback_data='gtpl_del')],
        [InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')],
    ]
    await safe_edit_text(q, context,
        f"📋 <b>Шаблоны GOST правил</b>\n\n{lines}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_save_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Pick a GOST server to save its rules as template."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    has_rules = {ip: s for ip, s in servers.items() if s.get("rules")}
    if not has_rules:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]
        await safe_edit_text(q, context,
            "❌ Нет серверов с настроенными правилами GOST.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for ip, s in sorted(has_rules.items()):
        label = s.get("label", ip)
        n = len(s.get("rules", []))
        kb.append([InlineKeyboardButton(f"💾 {label} ({ip}) — {n} правил",
                                        callback_data=f'gtpl_save:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')])
    await safe_edit_text(q, context,
        "💾 <b>Сохранить шаблон GOST</b>\n\nВыберите сервер-источник:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_add_manual_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Start manual template creation — ask for name first."""
    q = update.callback_query
    await q.answer()
    # Clear any conflicting GOST await states that sit above us in the text handler chain
    for k in ('await_gost_add', 'await_gost_edit_ip', 'await_gost_edit',
              'await_gost_rule', 'await_gost_addrule', 'await_gtpl_name'):
        context.user_data.pop(k, None)
    # Clear old draft backup
    _GTPL_DRAFT.pop(update.effective_user.id, None)
    context.user_data['await_gtpl_manual'] = {'step': 'name', 'rules': []}
    await safe_edit_text(q, context,
        "➕ <b>Новый шаблон GOST</b>\n\n"
        "Введите название шаблона:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gtpl_menu')]]))


async def gtpl_manual_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle multi-step manual template input: name → (proto → local_port → remote_ip → remote_port) × N."""
    data = context.user_data.get('await_gtpl_manual')
    if not data:
        return
    text = update.message.text.strip()
    step = data['step']

    if step == 'name':
        data['name'] = text[:50]
        data['step'] = 'proto'
        await update.message.reply_text(
            f"Шаблон: <b>{escape(data['name'])}</b>\n\n"
            "Введите протокол (tcp/udp/http/socks5/tls/ws/relay):",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data='gtpl_menu')]]))
    elif step == 'proto':
        data['proto'] = text.lower()
        data['step'] = 'local_port'
        await update.message.reply_text("Введите локальный порт:")
    elif step == 'local_port':
        if not text.isdigit() or not (1 <= int(text) <= 65535):
            await update.message.reply_text("Порт должен быть числом 1-65535. Повторите:")
            return
        data['local_port'] = int(text)
        data['step'] = 'remote_ip'
        await update.message.reply_text("Введите IP назначения (бэкенд):")
    elif step == 'remote_ip':
        parts = text.split(".")
        if len(parts) != 4 or not all(p.isdigit() and 0 <= int(p) <= 255 for p in parts):
            await update.message.reply_text("Неверный IP. Повторите:")
            return
        data['remote_ip'] = text
        data['step'] = 'remote_port'
        await update.message.reply_text("Введите порт назначения:")
    elif step == 'remote_port':
        if not text.isdigit() or not (1 <= int(text) <= 65535):
            await update.message.reply_text("Порт должен быть числом 1-65535. Повторите:")
            return
        rule = {
            "proto": data.get('proto', 'tcp'),
            "local_port": data.get('local_port', 0),
            "remote_ip": data.get('remote_ip', '0.0.0.0'),
            "remote_port": int(text),
        }
        # Clean up temp keys
        for k in ('proto', 'local_port', 'remote_ip'):
            data.pop(k, None)
        data['rules'].append(rule)
        data['step'] = 'more'
        # Backup to module-level dict in case user_data gets cleared
        uid = update.effective_user.id
        _GTPL_DRAFT[uid] = {'name': data['name'], 'rules': list(data['rules'])}
        logger.info("GTPL remote_port done: rules=%s, draft=%s, ud_keys=%s",
                     data['rules'], _GTPL_DRAFT.get(uid), [k for k in context.user_data if k.startswith('await_')])
        try:
            r_str = "\n".join(
                f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
                for r in data['rules'])
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ Ещё правило", callback_data='gtpl_manual_more')],
                [InlineKeyboardButton("✅ Сохранить", callback_data='gtpl_manual_done')],
                [InlineKeyboardButton("❌ Отмена", callback_data='gtpl_menu')],
            ])
            await update.message.reply_text(
                f"<b>{escape(data['name'])}</b> — правила:\n<code>{r_str}</code>\n\n"
                "Добавить ещё правило или сохранить?",
                parse_mode="HTML", reply_markup=kb)
            logger.info("GTPL remote_port: reply_text sent OK")
        except Exception as exc:
            logger.error("GTPL remote_port reply_text failed: %s", exc)
            # Fallback — buttons must still appear even if HTML formatting fails
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Сохранить", callback_data='gtpl_manual_done')],
                [InlineKeyboardButton("➕ Ещё правило", callback_data='gtpl_manual_more')],
                [InlineKeyboardButton("❌ Отмена", callback_data='gtpl_menu')],
            ])
            await update.message.reply_text(
                f"Правило добавлено ({len(data['rules'])} шт). Сохранить?",
                reply_markup=kb)


async def gtpl_manual_more(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Add another rule to manual template."""
    q = update.callback_query
    await q.answer()
    data = context.user_data.get('await_gtpl_manual')
    if not data:
        return
    data['step'] = 'proto'
    await safe_edit_text(q, context, "Введите протокол для нового правила:")


async def gtpl_manual_done(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Save manually created template."""
    q = update.callback_query
    await q.answer()
    uid = update.effective_user.id
    logger.warning("gtpl_manual_done CALLED: ud_keys=%s, await_gtpl_manual=%s, draft=%s",
                   [k for k in context.user_data if k.startswith('await_')],
                   repr(context.user_data.get('await_gtpl_manual')),
                   repr(_GTPL_DRAFT.get(uid)))
    data = context.user_data.pop('await_gtpl_manual', None)
    # Fallback: if user_data was cleared, use backup draft
    if not data or not data.get('rules'):
        data = _GTPL_DRAFT.pop(uid, None)
        if data:
            logger.warning("gtpl_manual_done: RECOVERED from _GTPL_DRAFT: %s", data)
    else:
        _GTPL_DRAFT.pop(uid, None)
    if not data or not data.get('rules'):
        logger.warning("gtpl_manual_done: FAIL data=%s", data)
        await safe_edit_text(q, context, "❌ Нет правил для сохранения.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    templates = load_gost_templates()
    tpl = {"name": data['name'], "rules": data['rules']}
    templates.append(tpl)
    save_gost_templates(templates)
    rr_append_history(f"GOST_TPL_ADD: {data['name']} ({len(data['rules'])} rules)")
    kb = [[InlineKeyboardButton("📋 Шаблоны GOST", callback_data='gtpl_menu')]]
    await safe_edit_text(q, context,
        f"✅ Шаблон <b>{escape(data['name'])}</b> сохранён ({len(data['rules'])} правил).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_save_name(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Prompt for GOST template name (save from server)."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv or not srv.get("rules"):
        await safe_edit_text(q, context, "❌ Нет правил на этом сервере.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    context.user_data['await_gtpl_name'] = ip
    rules = srv.get("rules", [])
    r_str = "\n".join(f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
                      for r in rules)
    await safe_edit_text(q, context,
        f"💾 <b>Сохранить шаблон GOST</b>\n\n"
        f"Правила ({len(rules)}):\n<code>{r_str}</code>\n\n"
        "Введите название шаблона:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='gtpl_menu')]]))


async def gtpl_save_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Save GOST rules template from server."""
    ip = context.user_data.pop('await_gtpl_name', None)
    if not ip:
        return
    name = update.message.text.strip()[:50]
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv or not srv.get("rules"):
        await update.message.reply_text("❌ Нет правил на сервере.")
        return
    templates = load_gost_templates()
    tpl = {
        "name": name,
        "rules": list(srv["rules"]),
    }
    templates.append(tpl)
    save_gost_templates(templates)
    rr_append_history(f"GOST_TPL_SAVE: {name} ({len(srv['rules'])} rules)")
    kb = [[InlineKeyboardButton("📋 Шаблоны GOST", callback_data='gtpl_menu')]]
    await update.message.reply_text(
        f"✅ Шаблон <b>{escape(name)}</b> сохранён ({len(srv['rules'])} правил).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_apply_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Pick a GOST template to apply."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if not templates:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]
        await safe_edit_text(q, context, "Нет шаблонов.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, t in enumerate(templates):
        name = t.get("name", f"Шаблон {i+1}")
        n = len(t.get("rules", []))
        kb.append([InlineKeyboardButton(f"📤 {name} ({n})", callback_data=f'gtpl_use:{i}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')])
    await safe_edit_text(q, context,
        "📤 <b>Применить шаблон GOST</b>\n\nВыберите шаблон:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_use_pick_server(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int):
    """After picking GOST template, pick server to apply."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    tpl = templates[tpl_idx]
    servers = load_gost_servers()
    if not servers:
        await safe_edit_text(q, context, "Нет GOST серверов.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    kb = []
    for ip, s in sorted(servers.items()):
        label = s.get("label", ip)
        kb.append([InlineKeyboardButton(f"🖥 {label} ({ip})", callback_data=f'gtpl_exec:{tpl_idx}:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')])
    rules = tpl.get("rules", [])
    r_str = "\n".join(f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
                      for r in rules)
    await safe_edit_text(q, context,
        f"📤 <b>Шаблон: {escape(tpl.get('name', ''))}</b>\n"
        f"Правил: {len(rules)}\n<code>{r_str}</code>\n\n"
        "Выберите сервер для применения:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int, front_ip: str):
    """Apply GOST template to a server — same as gost_rule_done but from template."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    tpl = templates[tpl_idx]
    rules = tpl.get("rules", [])
    if not rules:
        await safe_edit_text(q, context, "❌ Шаблон пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    servers = load_gost_servers()
    srv = servers.get(front_ip)
    if not srv:
        await safe_edit_text(q, context, "❌ Сервер не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return

    await safe_edit_text(q, context,
        f"⏳ Применяю шаблон <b>{escape(tpl.get('name', ''))}</b> на <code>{front_ip}</code>...",
        parse_mode="HTML")

    srv["rules"] = list(rules)
    save_gost_servers(servers)

    gost_ls = " ".join(
        f"-L={r['proto']}://:{r['local_port']}/{r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    service_content = (
        "[Unit]\\n"
        "Description=GO Simple Tunnel\\n"
        "After=network.target\\n"
        "Wants=network.target\\n"
        "\\n"
        "[Service]\\n"
        "Type=simple\\n"
        f"ExecStart={GOST_BIN} {gost_ls}\\n"
        "Restart=on-failure\\n"
        "\\n"
        "[Install]\\n"
        "WantedBy=multi-user.target"
    )
    cmd = (
        f"echo -e '{service_content}' > {GOST_SERVICE_PATH} && "
        "systemctl daemon-reload && systemctl enable gost && systemctl restart gost && echo GOST_CONF_OK"
    )
    ok, out = ssh_exec(front_ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    kb = [[InlineKeyboardButton("📋 Шаблоны GOST", callback_data='gtpl_menu'),
           InlineKeyboardButton("🌐 GOST", callback_data='gost_menu')]]
    if ok and "GOST_CONF_OK" in out:
        rr_append_history(f"GOST_TPL_APPLY: {tpl.get('name','')} -> {front_ip}")
        r_disp = "\n".join(
            f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
            for r in rules)
        await safe_edit_text(q, context,
            f"✅ Шаблон <b>{escape(tpl.get('name',''))}</b> применён на <code>{front_ip}</code>\n\n"
            f"<code>{r_disp}</code>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        await safe_edit_text(q, context,
            f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_del_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show GOST templates for deletion."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if not templates:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]
        await safe_edit_text(q, context, "Нет шаблонов.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, t in enumerate(templates):
        name = t.get("name", f"Шаблон {i+1}")
        kb.append([InlineKeyboardButton(f"❌ {name}", callback_data=f'gtpl_rm:{i}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')])
    await safe_edit_text(q, context,
        "🗑 <b>Удалить шаблон GOST</b>\n\nВыберите:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gtpl_del_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    """Delete GOST template."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if idx < 0 or idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='gtpl_menu')]]))
        return
    removed = templates.pop(idx)
    save_gost_templates(templates)
    rr_append_history(f"GOST_TPL_DEL: {removed.get('name','')}")
    kb = [[InlineKeyboardButton("📋 Шаблоны GOST", callback_data='gtpl_menu')]]
    await safe_edit_text(q, context,
        f"✅ Шаблон <b>{escape(removed.get('name',''))}</b> удалён.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gost_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    count = len(servers)
    gtpl_count = len(load_gost_templates())
    kb = [
        [InlineKeyboardButton(f"📋 Список серверов ({count})", callback_data='gost_list')],
        [InlineKeyboardButton("➕ Добавить сервер", callback_data='gost_add'),
         InlineKeyboardButton("🚀 Полная настройка", callback_data='wiz_full_start')],
        [InlineKeyboardButton("⚙️ Установить GOST", callback_data='gost_select_install')],
        [InlineKeyboardButton("📡 Настроить правила", callback_data='gost_select_rules')],
        [InlineKeyboardButton("➕ Добавить правило", callback_data='gost_select_addrule')],
        [InlineKeyboardButton("📄 Показать конфиг", callback_data='gost_select_showconf')],
        [InlineKeyboardButton(f"📋 Шаблоны ({gtpl_count})", callback_data='gtpl_menu')],
        [InlineKeyboardButton("📡 Пинг серверов", callback_data='gost_ping_all')],
        [InlineKeyboardButton("▶️ Старт", callback_data='gost_select_start'),
         InlineKeyboardButton("⏹ Стоп", callback_data='gost_select_stop'),
         InlineKeyboardButton("🔁 Рестарт", callback_data='gost_select_restart')],
        [InlineKeyboardButton("📊 Статус", callback_data='gost_select_status'),
         InlineKeyboardButton("📜 Лог", callback_data='gost_select_log')],
        [InlineKeyboardButton("💾 Бэкап", callback_data='gost_select_backup'),
         InlineKeyboardButton("📥 Восстановить", callback_data='gost_select_restore')],
        [InlineKeyboardButton("🚀 Ускорить TCP/UDP", callback_data='gost_select_optimize')],
        [InlineKeyboardButton("🔀 PPTP форвард (iptables)", callback_data='pptp_fwd_menu')],
        [InlineKeyboardButton("🗑️ Удалить GOST", callback_data='gost_select_uninstall')],
        [InlineKeyboardButton("🔐 Получить Root", callback_data='gost_getroot')],
        [InlineKeyboardButton("❓ Помощь GOST", callback_data='gost_help')],
        [InlineKeyboardButton("🏠 В главное меню", callback_data='home')],
    ]
    await safe_edit_text(q, context,
        f"🌐 <b>GOST Серверы</b> — управление\nСерверов: <b>{count}</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


def _sync_pool_to_gost() -> str:
    """Make every Auto IP pool server visible in GOST servers.

    Servers added straight to the pool (e.g. group IPs from the IP-finder
    bot) never got a GOST record, and "Заменить IP" in Auto IP never renamed
    the GOST one — the two lists drifted apart. For each pool IP missing in
    GOST: if a GOST record with the same label sits on an IP that is no
    longer in the pool, it is the same server with an old floating IP —
    rename it (rules kept). Otherwise add a record with the pool's SSH creds.
    Returns a short note of what was done, or ''."""
    servers = load_gost_servers()
    pool = load_ip_pool()
    pool_ips = {e["ip"] for e in pool}
    moved, added = [], []
    for e in pool:
        ip = e["ip"]
        if ip in servers:
            continue
        label = e.get("label", "")
        stale = [old for old, srv in servers.items()
                 if old not in pool_ips and label and srv.get("label") == label]
        if len(stale) == 1:
            servers[ip] = servers.pop(stale[0])
            moved.append(f"{stale[0]} → {ip}")
        else:
            servers[ip] = {"ssh_user": e.get("ssh_user", "root"), "ssh_pass": e.get("ssh_pass", ""),
                           "label": label or ip, "rules": []}
            added.append(ip)
    if not (moved or added):
        return ""
    save_gost_servers(servers)
    parts = []
    if moved:
        parts.append("обновлён IP: " + ", ".join(moved))
    if added:
        parts.append("добавлены из Авто IP: " + ", ".join(added))
    return "Синхронизировано с Авто IP — " + "; ".join(parts)


async def gost_list(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if not servers:
        await safe_edit_text(q, context, "Список серверов пуст.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("➕ Добавить", callback_data='gost_add'),
                  InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    sync_note = _sync_pool_to_gost()
    servers = load_gost_servers()
    # Classify like the Auto IP pool so both screens read the same
    pool = load_ip_pool()
    ip_isp_map = {e["ip"]: e.get("isp", "all") for e in pool}
    g_ips = group_ips()
    groups = {"_grp": [], "grp": [], "agts": [], "telekom": [], "all": [], "_none": []}
    for ip, info in servers.items():
        label = info.get("label", ip)
        rlabel = _gost_rules_label(info)
        if ip in g_ips:
            tag = "_grp"
            line = f"• <code>{ip}</code> — {label} ({rlabel}) 👥 <b>{escape(g_ips[ip])}</b>"
        else:
            tag = ip_isp_map.get(ip, "_none")
            line = f"• <code>{ip}</code> — {label} ({rlabel})"
        groups.setdefault(tag, []).append((ip, info, line))
    lines = []
    if sync_note:
        lines.append(f"<i>{sync_note}</i>\n")
    titles = [("_grp", "👥 <b>Закреплены за группами</b>"), ("grp", "👥 <b>Запас для групп</b>"),
              ("agts", "🏢 <b>АГТС</b>"), ("telekom", "📡 <b>Телеком</b>"),
              ("all", "🏢📡 <b>АГТС+Телеком</b>"), ("_none", "⚪ <b>Не в пуле Авто IP</b>")]
    has_isp = True
    for tag, title in titles:
        if groups.get(tag):
            lines.append(f"━━━ {title} ━━━")
            lines.extend(item[2] for item in groups[tag])
    # Build buttons in same ISP order
    kb = []
    if has_isp:
        for tag, _t in titles:
            for ip, info, _ in groups.get(tag, []):
                label = info.get("label", ip)
                isp_icon = {"agts": "🏢", "telekom": "📡", "_grp": "👥", "grp": "👥"}.get(tag, "")
                btn_label = f"✏️ {isp_icon} {ip} ({label})" if isp_icon else f"✏️ {ip} ({label})"
                kb.append([InlineKeyboardButton(btn_label, callback_data=f'gost_edit:{ip}'),
                           InlineKeyboardButton("🗑️", callback_data=f'gost_del:{ip}')])
    else:
        for ip, info in servers.items():
            label = info.get("label", ip)
            kb.append([InlineKeyboardButton(f"✏️ {ip} ({label})", callback_data=f'gost_edit:{ip}'),
                       InlineKeyboardButton("🗑️", callback_data=f'gost_del:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')])
    await safe_edit_text(q, context,
        "📋 <b>GOST серверы:</b>\n\n" + "\n".join(lines),
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gost_add_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    context.user_data['await_gost_add'] = 'ip'
    await safe_edit_text(q, context,
        "➕ <b>Добавить GOST-сервер</b>\n\nВведите IP адрес сервера:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


async def gost_add_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    step = context.user_data.get('await_gost_add')
    if not step:
        return
    text = update.message.text.strip()

    if step == 'ip':
        parts = text.split(".")
        valid = (len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts))
        if not valid:
            await update.message.reply_text("Неверный IP. Повторите.")
            return
        servers = load_gost_servers()
        if text in servers:
            context.user_data.pop('await_gost_add', None)
            await update.message.reply_text(f"Сервер {text} уже добавлен.")
            return
        context.user_data['gost_new_ip'] = text
        context.user_data['await_gost_add'] = 'user'
        await update.message.reply_text("Введите SSH логин (root):", reply_markup=None)

    elif step == 'user':
        context.user_data['gost_new_user'] = text
        context.user_data['await_gost_add'] = 'pass'
        await update.message.reply_text("Введите SSH пароль:")

    elif step == 'pass':
        context.user_data['gost_new_pass'] = text
        context.user_data['await_gost_add'] = 'label'
        await update.message.reply_text("Введите название (метку), например 'Front OVPN 1':")

    elif step == 'label':
        ip = context.user_data.pop('gost_new_ip')
        user = context.user_data.pop('gost_new_user')
        pwd = context.user_data.pop('gost_new_pass')
        context.user_data.pop('await_gost_add', None)
        servers = load_gost_servers()
        servers[ip] = {"ssh_user": user, "ssh_pass": pwd, "label": text, "rules": []}
        save_gost_servers(servers)
        # Wizard: offer next steps after adding server
        kb = [
            [InlineKeyboardButton("🌐 Настроить GOST", callback_data=f'wiz_setup:gost:{ip}')],
            [InlineKeyboardButton("🔀 Настроить iptables", callback_data=f'wiz_setup:ipt:{ip}')],
            [InlineKeyboardButton("⏭ Пропустить", callback_data='gost_menu')],
        ]
        await update.message.reply_text(
            f"✅ Сервер добавлен: <code>{ip}</code> ({text})\n\n"
            "🔧 <b>Настроить перенаправление?</b>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))


async def gost_edit_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Show edit sub-menu: change IP or change credentials."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_list')]]))
        return
    info = servers[ip]
    rlabel = _gost_rules_label(info)
    await safe_edit_text(q, context,
        f"✏️ <b>Редактирование {ip}</b>\n"
        f"Метка: {info.get('label', '-')}\n"
        f"Логин: <code>{info['ssh_user']}</code>\n"
        f"Правил: {rlabel}\n\n"
        f"Что изменить?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("📡 Сменить IP", callback_data=f'gost_editip:{ip}')],
            [InlineKeyboardButton("🔑 Логин/Пароль/Метка", callback_data=f'gost_editcreds:{ip}')],
            [InlineKeyboardButton("◀️ Назад", callback_data='gost_list')]]))


async def gost_edit_ip_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Ask for new IP address for a GOST server."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_list')]]))
        return
    _clear_awaits(context, keep='await_gost_edit_ip')
    context.user_data['await_gost_edit_ip'] = ip
    await safe_edit_text(q, context,
        f"📡 <b>Смена IP для {ip}</b>\n"
        f"Метка: {servers[ip].get('label', '-')}\n\n"
        f"Введите новый IP адрес:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data=f'gost_edit:{ip}')]]))


async def gost_edit_ip_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Process new IP: validate, re-key entry in gost_servers.json."""
    old_ip = context.user_data.pop('await_gost_edit_ip', None)
    if not old_ip:
        return
    text = update.message.text.strip()
    # Validate IP
    parts = text.split(".")
    valid = (len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts))
    if not valid:
        context.user_data['await_gost_edit_ip'] = old_ip  # keep state
        await update.message.reply_text("❌ Неверный IP. Повторите:")
        return
    new_ip = text
    if new_ip == old_ip:
        await update.message.reply_text("IP не изменился.")
        return
    servers = load_gost_servers()
    if old_ip not in servers:
        await update.message.reply_text("Сервер не найден.")
        return
    if new_ip in servers:
        context.user_data['await_gost_edit_ip'] = old_ip  # keep state
        await update.message.reply_text(f"❌ Сервер <code>{new_ip}</code> уже существует. Введите другой IP:", parse_mode="HTML")
        return
    # Re-key: move all data from old IP to new IP
    entry = servers.pop(old_ip)
    servers[new_ip] = entry
    save_gost_servers(servers)
    label = entry.get('label', '-')
    # Check if old IP was in Auto IP pool — offer to update
    pool = load_ip_pool()
    old_in_pool = any(e["ip"] == old_ip for e in pool)
    if old_in_pool:
        kb = [
            [InlineKeyboardButton("✅ Да, обновить", callback_data=f'wiz_aip_replace:{old_ip}:{new_ip}')],
            [InlineKeyboardButton("⏭ Нет", callback_data='gost_menu')],
        ]
        await update.message.reply_text(
            f"✅ IP изменён:\n<code>{old_ip}</code> → <code>{new_ip}</code>\n({label})\n\n"
            f"🔄 <b>Обновить IP в Авто IP?</b>\n"
            f"Старый IP <code>{old_ip}</code> найден в пуле.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))
    else:
        # Offer to add to Auto IP
        kb = [
            [InlineKeyboardButton("➕ Добавить в Авто IP", callback_data=f'wiz_aip_add:{new_ip}')],
            [InlineKeyboardButton("⏭ Нет", callback_data='gost_menu')],
        ]
        await update.message.reply_text(
            f"✅ IP изменён:\n<code>{old_ip}</code> → <code>{new_ip}</code>\n({label})\n\n"
            f"🔄 <b>Добавить в Авто IP?</b>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb))


async def gost_edit_creds_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Ask for new credentials/label for a GOST server."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_list')]]))
        return
    _clear_awaits(context, keep='await_gost_edit')
    context.user_data['await_gost_edit'] = ip
    info = servers[ip]
    await safe_edit_text(q, context,
        f"🔑 <b>Редактирование {ip}</b>\n"
        f"Логин: <code>{info['ssh_user']}</code>\n"
        f"Метка: {info.get('label', '-')}\n\n"
        f"Отправьте новые данные в формате:\n<code>логин:пароль:метка</code>\n"
        f"(можно частично: <code>пароль</code> или <code>логин:пароль</code>)",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data=f'gost_edit:{ip}')]]))


async def gost_edit_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    ip = context.user_data.pop('await_gost_edit', None)
    if not ip:
        return
    text = update.message.text.strip()
    servers = load_gost_servers()
    if ip not in servers:
        await update.message.reply_text("Сервер не найден.")
        return
    parts = text.split(":")
    if len(parts) == 1:
        servers[ip]["ssh_pass"] = parts[0]
    elif len(parts) == 2:
        servers[ip]["ssh_user"] = parts[0]
        servers[ip]["ssh_pass"] = parts[1]
    elif len(parts) >= 3:
        servers[ip]["ssh_user"] = parts[0]
        servers[ip]["ssh_pass"] = parts[1]
        servers[ip]["label"] = ":".join(parts[2:])
    save_gost_servers(servers)
    await update.message.reply_text(f"✅ Сервер <code>{ip}</code> обновлён.", parse_mode="HTML")


async def gost_delete(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str, mode: str = ""):
    """mode "" = ask; "all" = GOST + Auto IP pool; "gost" = GOST only.
    The pool part is refused while something is pointed at the IP (ISP,
    group, general, AWS swap) — same rule as «Удалить IP» in Auto IP."""
    q = update.callback_query
    await q.answer()
    back = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]])
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.", reply_markup=back)
        return
    label = escape(servers[ip].get("label", ""))
    in_pool = any(e["ip"] == ip for e in load_ip_pool())
    who = ip_in_use(ip) if in_pool else []
    if in_pool and aws_is_swapping(ip):
        who.append("идёт замена IP в AWS")
    if not mode:
        lines = [f"🗑️ Удалить <code>{ip}</code> ({label}) из «GOST серверов»?"]
        kb = []
        if in_pool and not who:
            lines.append("Этот IP есть и в «Авто IP» — удалить и там?")
            kb.append([InlineKeyboardButton("🗑️ Из GOST и Авто IP", callback_data=f"gost_delyes:all:{ip}")])
        elif in_pool:
            lines.append(f"⚠️ В «Авто IP» он сейчас в работе (<b>{escape(', '.join(who))}</b>) — "
                         f"оттуда удалить нельзя, только из GOST.")
        kb.append([InlineKeyboardButton("🗑️ Только из GOST" if in_pool else "🗑️ Удалить",
                                        callback_data=f"gost_delyes:gost:{ip}")])
        kb.append([InlineKeyboardButton("◀️ Нет", callback_data='gost_menu')])
        await safe_edit_text(q, context, "\n".join(lines), parse_mode="HTML",
                             reply_markup=InlineKeyboardMarkup(kb))
        return
    if mode == "all" and in_pool:
        if who:
            await safe_edit_text(q, context,
                f"⛔ <code>{ip}</code> в «Авто IP» сейчас в работе: <b>{escape(', '.join(who))}</b>. "
                f"Ничего не удалено.", parse_mode="HTML", reply_markup=back)
            return
        pool_remove_ip(ip, with_gost=True)
        await safe_edit_text(q, context, f"🗑️ <code>{ip}</code> ({label}) удалён из GOST и Авто IP.",
                             parse_mode="HTML", reply_markup=back)
        return
    servers.pop(ip, None)
    save_gost_servers(servers)
    rr_append_history(f"GOST: {ip} удалён вручную")
    await safe_edit_text(q, context, f"🗑️ <code>{ip}</code> ({label}) удалён из GOST.",
                         parse_mode="HTML", reply_markup=back)


def _gost_server_selector(servers: Dict, action: str, back: str = 'gost_menu') -> InlineKeyboardMarkup:
    """Build keyboard to select a GOST server for an action."""
    kb = []
    for ip, info in servers.items():
        label = info.get("label", ip)
        kb.append([InlineKeyboardButton(f"{ip} ({label})", callback_data=f'{action}:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data=back)])
    return InlineKeyboardMarkup(kb)


async def _gost_select_server(update: Update, context: ContextTypes.DEFAULT_TYPE,
                               action: str, title: str):
    """Show server selector for a given action."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if not servers:
        await safe_edit_text(q, context, "Нет серверов. Сначала добавьте сервер.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("➕ Добавить", callback_data='gost_add'),
                  InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    await safe_edit_text(q, context, title, parse_mode="HTML",
        reply_markup=_gost_server_selector(servers, action))


async def gost_install(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Install GOST on remote server via SSH (background + polling)."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    back_kb = InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]])
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.", reply_markup=back_kb)
        return
    await safe_edit_text(q, context, f"⏳ Устанавливаю GOST на <code>{ip}</code>...", parse_mode="HTML")
    install_script = (
        "#!/bin/bash\n"
        "apt-get update -qq && apt-get install -y -qq wget curl jq tar gzip > /dev/null 2>&1\n"
        f"VER=$(curl -s 'https://api.github.com/repos/{GOST_REPO}/releases/latest' | jq -r '.tag_name' | sed 's/^v//')\n"
        "ARCH=$(dpkg --print-architecture 2>/dev/null || echo amd64)\n"
        '[ "$ARCH" = "arm64" ] && ARCH="armv8"\n'
        '[ "$ARCH" = "armhf" ] && ARCH="armv7"\n'
        "cd /tmp\n"
        f"wget -q \"https://github.com/{GOST_REPO}/releases/download/v${{VER}}/gost_${{VER}}_linux_${{ARCH}}.tar.gz\" -O gost.tar.gz\n"
        "tar -xzf gost.tar.gz && chmod +x gost && mv gost /usr/local/bin/gost\n"
        "rm -f gost.tar.gz\n"
        'echo "GOST_OK:$VER"\n'
    )
    b64 = base64.b64encode(install_script.encode()).decode()
    start_cmd = (
        f"echo '{b64}' | base64 -d > /tmp/gost_install.sh && "
        "chmod +x /tmp/gost_install.sh && "
        "rm -f /tmp/gost_install.log && "
        "nohup bash /tmp/gost_install.sh > /tmp/gost_install.log 2>&1 & "
        "echo BG_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], start_cmd)
    if not ok or "BG_OK" not in out:
        await safe_edit_text(q, context,
            f"❌ Не удалось запустить установку на {ip}:\n<pre>{escape(out[:2000])}</pre>",
            parse_mode="HTML", reply_markup=back_kb)
        return
    # Poll for completion every 10 sec, max 5 min
    check_cmd = (
        "cat /tmp/gost_install.log 2>/dev/null; "
        "pgrep -f gost_install.sh > /dev/null 2>&1 && echo __RUNNING__ || echo __FINISHED__"
    )
    for attempt in range(30):
        await asyncio.sleep(10)
        elapsed = (attempt + 1) * 10
        ok2, log = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], check_cmd)
        if "GOST_OK:" in log:
            ver = log.split("GOST_OK:")[-1].split("\n")[0].split("__")[0].strip()
            await safe_edit_text(q, context,
                f"✅ GOST v{ver} установлен на <code>{ip}</code> ({elapsed} сек)",
                parse_mode="HTML", reply_markup=back_kb)
            return
        if "__FINISHED__" in log and "GOST_OK:" not in log:
            clean = log.replace("__FINISHED__", "").replace("__RUNNING__", "").strip()
            await safe_edit_text(q, context,
                f"❌ Ошибка установки на {ip}:\n<pre>{escape(clean[:2000])}</pre>",
                parse_mode="HTML", reply_markup=back_kb)
            return
        # Still running — update progress
        bars = "▓" * (attempt % 4 + 1) + "░" * (3 - attempt % 4)
        try:
            await safe_edit_text(q, context,
                f"⏳ Устанавливаю GOST на <code>{ip}</code>... {bars} ({elapsed} сек)",
                parse_mode="HTML")
        except Exception:
            pass
    # 5 min timeout — but GOST may still install
    await safe_edit_text(q, context,
        f"⏳ Установка на <code>{ip}</code> идёт дольше 5 мин.\n"
        "GOST может установиться позже — проверьте статус.",
        parse_mode="HTML", reply_markup=back_kb)


async def gost_configure_rules_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Start interactive rule configuration for a server."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    context.user_data['await_gost_rule'] = {'ip': ip, 'step': 'proto', 'rules': []}
    await safe_edit_text(q, context,
        f"⚙️ <b>Настройка правил для {ip}</b>\n\n"
        "Протоколы: tcp, udp, http, socks5, tls, ws, relay\n\n"
        "Введите протокол (например <code>tcp</code>):",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


async def gost_add_rule_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Add single rule to existing config."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    context.user_data['await_gost_addrule'] = {'ip': ip, 'step': 'proto'}
    await safe_edit_text(q, context,
        f"➕ <b>Добавить правило к {ip}</b>\n\n"
        "Введите протокол (tcp/udp/http/socks5/...):",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


async def gost_rule_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle multi-step rule input (configure rules / add rule)."""
    # Determine which flow
    rule_data = context.user_data.get('await_gost_rule')
    addrule_data = context.user_data.get('await_gost_addrule')
    data = rule_data or addrule_data
    if not data:
        return
    is_configure = rule_data is not None
    key = 'await_gost_rule' if is_configure else 'await_gost_addrule'

    text = update.message.text.strip()
    step = data['step']
    ip = data['ip']

    if step == 'proto':
        data['proto'] = text.lower()
        data['step'] = 'local_port'
        await update.message.reply_text("Введите локальный порт:")
    elif step == 'local_port':
        if not text.isdigit():
            await update.message.reply_text("Порт должен быть числом. Повторите:")
            return
        data['local_port'] = int(text)
        data['step'] = 'remote_ip'
        await update.message.reply_text("Введите IP назначения (бэкенд):")
    elif step == 'remote_ip':
        parts = text.split(".")
        valid = (len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts))
        if not valid:
            await update.message.reply_text("Неверный IP. Повторите:")
            return
        data['remote_ip'] = text
        data['step'] = 'remote_port'
        await update.message.reply_text("Введите порт назначения:")
    elif step == 'remote_port':
        if not text.isdigit():
            await update.message.reply_text("Порт должен быть числом. Повторите:")
            return
        rule = {
            "proto": data.pop('proto'),
            "local_port": data.pop('local_port'),
            "remote_ip": data.pop('remote_ip'),
            "remote_port": int(text),
        }
        if is_configure:
            data['rules'].append(rule)
            data['step'] = 'more'
            kb = InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ Ещё правило", callback_data='gost_rule_more')],
                [InlineKeyboardButton("✅ Готово — применить", callback_data='gost_rule_done')],
            ])
            rules_txt = "\n".join(
                f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
                for r in data['rules'])
            await update.message.reply_text(
                f"Правила для {ip}:\n{rules_txt}\n\nДобавить ещё или применить?",
                reply_markup=kb)
        else:
            # Single add rule — apply immediately
            context.user_data.pop(key, None)
            servers = load_gost_servers()
            srv = servers.get(ip)
            if not srv:
                await update.message.reply_text("Сервер не найден.")
                return
            srv.setdefault("rules", []).append(rule)
            save_gost_servers(servers)
            msg = await update.message.reply_text(f"⏳ Добавляю правило на {ip}...")
            new_l = f" -L={rule['proto']}://:{rule['local_port']}/{rule['remote_ip']}:{rule['remote_port']}"
            cmd = (
                f"sed -i '/^ExecStart=/ s|$|{new_l}|' {GOST_SERVICE_PATH} && "
                "systemctl daemon-reload && systemctl restart gost && echo RULE_ADDED_OK"
            )
            ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
            if ok and "RULE_ADDED_OK" in out:
                await msg.edit_text(
                    f"✅ Правило добавлено на {ip}:\n"
                    f"<code>{rule['proto']}://:{rule['local_port']} → {rule['remote_ip']}:{rule['remote_port']}</code>",
                    parse_mode="HTML")
            else:
                await msg.edit_text(f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML")


async def gost_rule_more(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """User wants to add another rule in configure flow."""
    q = update.callback_query
    await q.answer()
    data = context.user_data.get('await_gost_rule')
    if not data:
        return
    data['step'] = 'proto'
    await safe_edit_text(q, context, "Введите протокол для нового правила:")


async def gost_rule_done(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Apply all configured rules to server."""
    q = update.callback_query
    await q.answer()
    data = context.user_data.pop('await_gost_rule', None)
    if not data or not data.get('rules'):
        await safe_edit_text(q, context, "Нет правил для применения.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    ip = data['ip']
    rules = data['rules']
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    srv["rules"] = rules
    save_gost_servers(servers)
    msg = await safe_edit_text(q, context, f"⏳ Применяю {len(rules)} правил на <code>{ip}</code>...", parse_mode="HTML")
    gost_ls = " ".join(
        f"-L={r['proto']}://:{r['local_port']}/{r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    service_content = (
        "[Unit]\\n"
        "Description=GO Simple Tunnel\\n"
        "After=network.target\\n"
        "Wants=network.target\\n"
        "\\n"
        "[Service]\\n"
        "Type=simple\\n"
        f"ExecStart={GOST_BIN} {gost_ls}\\n"
        "Restart=on-failure\\n"
        "\\n"
        "[Install]\\n"
        "WantedBy=multi-user.target"
    )
    cmd = (
        f"echo -e '{service_content}' > {GOST_SERVICE_PATH} && "
        "systemctl daemon-reload && systemctl enable gost && systemctl restart gost && echo GOST_CONF_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok and "GOST_CONF_OK" in out:
        rules_txt = "\n".join(
            f"  <code>{r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}</code>"
            for r in rules)
        await safe_edit_text(q, context,
            f"✅ GOST настроен на <code>{ip}</code>:\n{rules_txt}",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_show_config(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ Читаю конфиг с <code>{ip}</code>...", parse_mode="HTML")
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], f"cat {GOST_SERVICE_PATH} 2>/dev/null || echo NO_SERVICE")
    if ok:
        await safe_edit_text(q, context,
            f"📄 <b>Конфиг GOST на {ip}:</b>\n<pre>{escape(out[:3500])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n{escape(out[:2000])}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_ping_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if not servers:
        await safe_edit_text(q, context, "Нет серверов.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, "📡 Пингую серверы...")
    results = []
    for ip, info in servers.items():
        label = info.get("label", ip)
        try:
            sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            sock.settimeout(3)
            sock.connect((ip, 22))
            sock.close()
            results.append(f"🟢 <code>{ip}</code> — {label}")
        except Exception:
            results.append(f"🔴 <code>{ip}</code> — {label}")
    await safe_edit_text(q, context,
        "📡 <b>Пинг GOST серверов:</b>\n\n" + "\n".join(results),
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def _gost_simple_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str,
                            cmd: str, success_msg: str, title: str):
    """Execute a simple SSH command on GOST server and show result."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ {title} <code>{ip}</code>...", parse_mode="HTML")
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok:
        await safe_edit_text(q, context,
            f"{success_msg}\n<pre>{escape(out[:3000])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_start_cmd(update, context, ip):
    await _gost_simple_cmd(update, context, ip,
        "systemctl start gost && systemctl is-active gost",
        f"▶️ GOST запущен на <code>{ip}</code>:", "Запускаю GOST на")

async def gost_stop_cmd(update, context, ip):
    await _gost_simple_cmd(update, context, ip,
        "systemctl stop gost && echo STOPPED",
        f"⏹ GOST остановлен на <code>{ip}</code>:", "Останавливаю GOST на")

async def gost_restart_cmd(update, context, ip):
    await _gost_simple_cmd(update, context, ip,
        "systemctl restart gost && systemctl is-active gost",
        f"🔁 GOST перезапущен на <code>{ip}</code>:", "Перезапускаю GOST на")

async def gost_status_cmd(update, context, ip):
    await _gost_simple_cmd(update, context, ip,
        "systemctl status gost --no-pager 2>&1 | head -20",
        f"📊 Статус GOST на <code>{ip}</code>:", "Проверяю статус на")

async def gost_log_cmd(update, context, ip):
    await _gost_simple_cmd(update, context, ip,
        "journalctl -u gost --no-pager -n 30 2>&1",
        f"📜 Лог GOST на <code>{ip}</code>:", "Читаю лог на")


async def gost_backup_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ Создаю бэкап на <code>{ip}</code>...", parse_mode="HTML")
    cmd = (
        f"mkdir -p {GOST_BACKUP_DIR} && "
        f"tar -czf {GOST_BACKUP_DIR}/gost-backup-$(date +%Y%m%d-%H%M%S).tar.gz "
        f"{GOST_BIN} {GOST_SERVICE_PATH} 2>/dev/null && "
        f"ls -1t {GOST_BACKUP_DIR}/*.tar.gz | head -5 && echo BACKUP_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok and "BACKUP_OK" in out:
        await safe_edit_text(q, context,
            f"💾 Бэкап создан на <code>{ip}</code>:\n<pre>{escape(out.replace('BACKUP_OK','').strip()[:2000])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_restore_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    # First list available backups
    msg = await safe_edit_text(q, context, f"⏳ Ищу бэкапы на <code>{ip}</code>...", parse_mode="HTML")
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"],
        f"ls -1t {GOST_BACKUP_DIR}/*.tar.gz 2>/dev/null")
    if not ok or not out.strip():
        await safe_edit_text(q, context, f"Бэкапы не найдены на {ip}.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    files = [f.strip() for f in out.strip().split("\n") if f.strip()]
    if not files:
        await safe_edit_text(q, context, f"Бэкапы не найдены на {ip}.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    kb = []
    for f in files[:10]:
        fname = f.split("/")[-1]
        kb.append([InlineKeyboardButton(fname, callback_data=f'gost_restore_apply:{ip}:{fname}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')])
    await safe_edit_text(q, context, f"📥 <b>Бэкапы на {ip}:</b>\nВыберите для восстановления:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def gost_restore_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str, fname: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ Восстанавливаю {fname} на <code>{ip}</code>...", parse_mode="HTML")
    cmd = (
        f"tar -xzf {GOST_BACKUP_DIR}/{fname} -C / && "
        "systemctl daemon-reload && systemctl restart gost && echo RESTORE_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok and "RESTORE_OK" in out:
        await safe_edit_text(q, context,
            f"✅ Бэкап {fname} восстановлен на <code>{ip}</code>, GOST перезапущен.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_optimize_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ Оптимизирую TCP/UDP на <code>{ip}</code>...", parse_mode="HTML")
    sysctl_content = (
        "net.ipv4.ip_forward = 1\\n"
        "net.core.default_qdisc = fq\\n"
        "net.core.rmem_max = 2500000\\n"
        "net.core.wmem_max = 2500000\\n"
        "net.core.optmem_max = 25165824\\n"
        "net.core.netdev_max_backlog = 5000\\n"
        "net.netfilter.nf_conntrack_udp_timeout = 60\\n"
        "net.netfilter.nf_conntrack_udp_timeout_stream = 180\\n"
        "net.ipv4.tcp_congestion_control = bbr\\n"
        "net.ipv4.tcp_fastopen = 3\\n"
        "net.ipv4.tcp_low_latency = 1"
    )
    cmd = (
        f"echo -e '{sysctl_content}' > /etc/sysctl.d/98-vpn-proxy.conf && "
        "modprobe nf_conntrack 2>/dev/null ; sysctl --system > /dev/null 2>&1 && "
        "sysctl net.ipv4.ip_forward net.core.default_qdisc net.ipv4.tcp_congestion_control "
        "net.ipv4.tcp_fastopen 2>/dev/null && echo OPTIMIZE_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok and "OPTIMIZE_OK" in out:
        await safe_edit_text(q, context,
            f"🚀 TCP/UDP оптимизация применена на <code>{ip}</code>:\n<pre>{escape(out.replace('OPTIMIZE_OK','').strip()[:2000])}</pre>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


async def gost_uninstall_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = await safe_edit_text(q, context, f"⏳ Удаляю GOST с <code>{ip}</code>...", parse_mode="HTML")
    cmd = (
        "systemctl stop gost 2>/dev/null ; systemctl disable gost 2>/dev/null ; "
        f"rm -f {GOST_BIN} {GOST_SERVICE_PATH} && systemctl daemon-reload && echo UNINSTALL_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)
    if ok and "UNINSTALL_OK" in out:
        await safe_edit_text(q, context, f"✅ GOST удалён с <code>{ip}</code>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
    else:
        await safe_edit_text(q, context, f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))


# =====================================================================
#  GOST — HELP
# =====================================================================

GOST_HELP_TEXT = """
🌐  GOST Серверы — Подробная справка
════════════════════════════════════

📋 Список серверов
  Показывает все добавленные GOST-серверы
  с IP, меткой и количеством правил.
  Серверы группируются по ISP (из Авто IP пула):
    ━━━ 🏢 АГТС ━━━ / ━━━ 📡 Телеком ━━━
  Правила с эмодзи по типу:
    👻 N — GOST правила (форвардинг)
    📊 N — iptables правила (PPTP + OpenVPN)
  Здесь же можно редактировать (✏️) логин/пароль/метку
  или удалить (🗑️) сервер из списка.

➕ Добавить сервер
  Добавить новый GOST-сервер в бот.
  Бот запросит: IP → SSH логин → SSH пароль → метку.
  Данные сохраняются в gost_servers.json.
  Все операции выполняются через SSH.

⚙️ Установить GOST
  Скачивает последнюю версию GOST с GitHub
  и устанавливает на выбранный сервер.
  Автоопределение архитектуры (amd64/arm64/armv7).
  После установки бинарник: /usr/local/bin/gost

📡 Настроить правила
  Полная (пере)настройка GOST на сервере.
  Создаёт systemd service с нуля.
  Бот спрашивает для каждого правила:
    • Протокол (tcp/udp/http/socks5/tls/ws/relay)
    • Локальный порт (на фронт-сервере)
    • IP назначения (бэкенд-сервер)
    • Порт назначения
  Можно добавить несколько правил за раз.
  ⚠️ Перезаписывает текущий конфиг!

  Примеры правил:
    TCP forward:  tcp :80 → 1.2.3.4:80  (nginx/http)
    UDP forward:  udp :443 → 1.2.3.4:443 (OpenVPN)
    HTTP proxy:   http :8080 (прокси без назначения)

➕ Добавить правило
  Добавляет одно правило к существующему конфигу
  без перезаписи. Правило дописывается в ExecStart.

📄 Показать конфиг
  Читает и показывает текущий файл
  /usr/lib/systemd/system/gost.service
  с удалённого сервера.

📡 Пинг серверов
  Проверяет доступность всех GOST-серверов
  (TCP подключение на порт 22).
  🟢 доступен / 🔴 недоступен

▶️ Старт / ⏹ Стоп / 🔁 Рестарт
  Управление systemd-сервисом gost:
    systemctl start/stop/restart gost

📊 Статус
  Показывает systemctl status gost
  (active/inactive, uptime, PID).

📜 Лог
  Последние 30 строк журнала GOST:
  journalctl -u gost -n 30

💾 Бэкап
  Создаёт tar.gz архив с бинарником gost
  и файлом gost.service на удалённом сервере.
  Сохраняется в /var/backups/gost-xsform/

📥 Восстановить
  Показывает список бэкапов на сервере
  и восстанавливает выбранный.
  После восстановления — автоперезапуск.

🚀 Ускорить TCP/UDP
  Применяет sysctl-оптимизации на сервере:
    • BBR congestion control
    • TCP Fast Open
    • Увеличенные буферы (rmem/wmem)
    • UDP conntrack таймауты
    • IP forwarding
    • fq qdisc
  Конфиг: /etc/sysctl.d/98-vpn-proxy.conf

🗑️ Удалить GOST
  Полное удаление GOST с сервера:
  остановка сервиса → disable → удаление
  бинарника и service-файла.

🚀 Полная настройка (Wizard)
  Автоматическая настройка нового сервера за один раз:
    1. Выбираешь тип: GOST или iptables
    2. Вводишь IP → логин → пароль → метку
    3. Бот сам:
       • Добавляет сервер в GOST серверы
       • Берёт готовый шаблон и применяет:
         — GOST: установит бинарник + systemd с правилами
         — iptables: настроит PPTP/DNAT форвард
       • Добавляет сервер в Авто IP

  ⚡ Если шаблон один — применяется автоматически.
     Если шаблонов несколько — предложит выбрать.
     Если шаблонов нет — предложит создать.

  💡 Совет: заранее создайте шаблон GOST (через
  Шаблоны в меню) или iptables (через PPTP форвард →
  Шаблоны), и тогда Полная настройка сделает всё
  за один раз без лишних вопросов.

  Также после обычного добавления сервера (➕)
  бот предложит настроить перенаправление
  и добавить в Авто IP пошагово (Yes/No).

  При смене IP существующего сервера бот
  автоматически предложит обновить IP в Авто IP.

📋 Шаблоны GOST
  Сохраняй настроенные правила как шаблон, чтобы
  потом в один клик применять на новых серверах.
  Меню: Шаблоны → Сохранить текущий / Применить / Удалить

📋 Шаблоны iptables (PPTP форвард)
  Сохраняй настройку PPTP+DNAT форварда как шаблон.
  Меню: PPTP форвард → Шаблоны → Сохранить / Применить / Удалить

🔐 Получить Root
  Для серверов с PEM-ключом (AWS, GCP, Azure):
    1. Отправляешь .pem / .key / .ppk файл в чат
    2. Вводишь IP сервера
    3. Вводишь SSH-пользователя (ubuntu/ec2-user)
    4. Вводишь желаемый пароль root
  Бот автоматически:
    • PPK файлы конвертируются в PEM (puttygen)
    • Подключается по PEM-ключу
    • Задаёт пароль root
    • Включает PermitRootLogin yes
    • Включает PasswordAuthentication yes
    • Фиксит все sshd_config.d/*.conf
    • Рестартует sshd
    • Проверяет вход root+пароль
  Ключ удаляется сразу после использования.
  После этого сервер добавляется обычным способом.
"""

async def gost_help_send(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Send GOST help as a text file."""
    q = update.callback_query
    await q.answer()
    help_bytes = GOST_HELP_TEXT.strip().encode("utf-8")
    await context.bot.send_document(
        chat_id=q.message.chat_id,
        document=help_bytes,
        filename="gost_help.txt",
        caption="📖 Справка — GOST Серверы")


# =====================================================================
#  WIZARD — setup flow (GOST/iptables + Auto IP) after adding server
# =====================================================================

def _wizard_auto_ip_add(ip: str, srv: dict) -> str:
    """Add a GOST server to Auto IP pool. Returns status message."""
    pool = load_ip_pool()
    for e in pool:
        if e["ip"] == ip:
            return f"IP <code>{ip}</code> уже в пуле Авто IP."
    pool.append({
        "ip": ip,
        "ssh_user": srv["ssh_user"],
        "ssh_pass": srv["ssh_pass"],
        "label": srv.get("label", ip),
    })
    save_ip_pool(pool)
    return f"✅ <code>{ip}</code> добавлен в Авто IP."


async def wiz_setup_gost(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Wizard step 2a: choose GOST template to apply on server, then proceed to Auto IP."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if not templates:
        # No templates — offer to install GOST only, then Auto IP
        kb = [
            [InlineKeyboardButton("⚙️ Установить GOST", callback_data=f'gost_install:{ip}')],
            [InlineKeyboardButton("➕ Добавить в Авто IP", callback_data=f'wiz_aip_add:{ip}')],
            [InlineKeyboardButton("⏭ Пропустить", callback_data='gost_menu')],
        ]
        await safe_edit_text(q, context,
            f"📋 <b>Нет сохранённых шаблонов GOST.</b>\n\n"
            f"Можно установить GOST на сервер, а правила настроить позже.\n"
            f"Или сразу добавить в Авто IP.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, t in enumerate(templates):
        name = t.get("name", f"Шаблон {i+1}")
        n = len(t.get("rules", []))
        kb.append([InlineKeyboardButton(f"📤 {name} ({n})", callback_data=f'wiz_gtpl:{i}:{ip}')])
    kb.append([InlineKeyboardButton("⏭ Пропустить → Авто IP", callback_data=f'wiz_aip_ask:{ip}')])
    kb.append([InlineKeyboardButton("⏭ Пропустить всё", callback_data='gost_menu')])
    await safe_edit_text(q, context,
        f"🌐 <b>Настройка GOST на {ip}</b>\n\n"
        "Выберите шаблон для применения:\n"
        "(установит GOST + настроит правила)",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_gtpl_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int, ip: str):
    """Wizard: apply GOST template on server, then ask about Auto IP."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    tpl = templates[tpl_idx]
    rules = tpl.get("rules", [])
    if not rules:
        await safe_edit_text(q, context, "❌ Шаблон пуст.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "❌ Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return

    await safe_edit_text(q, context,
        f"⏳ Устанавливаю GOST + применяю <b>{escape(tpl.get('name', ''))}</b> на <code>{ip}</code>...",
        parse_mode="HTML")

    # Step 1: Install GOST binary
    install_script = (
        "#!/bin/bash\n"
        "apt-get update -qq && apt-get install -y -qq wget curl jq tar gzip > /dev/null 2>&1\n"
        f"VER=$(curl -s 'https://api.github.com/repos/{GOST_REPO}/releases/latest' | jq -r '.tag_name' | sed 's/^v//')\n"
        "ARCH=$(dpkg --print-architecture 2>/dev/null || echo amd64)\n"
        '[ "$ARCH" = "arm64" ] && ARCH="armv8"\n'
        '[ "$ARCH" = "armhf" ] && ARCH="armv7"\n'
        "cd /tmp\n"
        f"wget -q \"https://github.com/{GOST_REPO}/releases/download/v${{VER}}/gost_${{VER}}_linux_${{ARCH}}.tar.gz\" -O gost.tar.gz\n"
        "tar -xzf gost.tar.gz && chmod +x gost && mv gost /usr/local/bin/gost\n"
        "rm -f gost.tar.gz\n"
        'echo "GOST_OK:$VER"\n'
    )
    b64 = base64.b64encode(install_script.encode()).decode()
    start_cmd = (
        f"echo '{b64}' | base64 -d > /tmp/gost_install.sh && "
        "chmod +x /tmp/gost_install.sh && "
        "bash /tmp/gost_install.sh"
    )
    ok, out = await asyncio.to_thread(
        ssh_exec, ip, 22, srv["ssh_user"], srv["ssh_pass"], start_cmd, 120)
    if not ok or "GOST_OK:" not in out:
        # Try anyway — maybe GOST already installed
        ok_check, out_check = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"],
                                        f"{GOST_BIN} -V 2>/dev/null && echo GOST_EXISTS || echo NO_GOST")
        if "GOST_EXISTS" not in out_check:
            kb = [[InlineKeyboardButton("◀️ GOST меню", callback_data='gost_menu')]]
            await q.message.edit_text(
                f"❌ Не удалось установить GOST на {ip}:\n<pre>{escape(out[:1000])}</pre>",
                parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
            return

    # Step 2: Apply template rules
    srv["rules"] = list(rules)
    save_gost_servers(servers)
    gost_ls = " ".join(
        f"-L={r['proto']}://:{r['local_port']}/{r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    service_content = (
        "[Unit]\\n"
        "Description=GO Simple Tunnel\\n"
        "After=network.target\\n"
        "Wants=network.target\\n"
        "\\n"
        "[Service]\\n"
        "Type=simple\\n"
        f"ExecStart={GOST_BIN} {gost_ls}\\n"
        "Restart=on-failure\\n"
        "\\n"
        "[Install]\\n"
        "WantedBy=multi-user.target"
    )
    cmd = (
        f"echo -e '{service_content}' > {GOST_SERVICE_PATH} && "
        "systemctl daemon-reload && systemctl enable gost && systemctl restart gost && echo GOST_CONF_OK"
    )
    ok2, out2 = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)

    r_disp = "\n".join(
        f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    if ok2 and "GOST_CONF_OK" in out2:
        status = f"✅ GOST установлен + шаблон <b>{escape(tpl.get('name', ''))}</b> применён\n\n<code>{r_disp}</code>"
    else:
        status = f"⚠️ GOST установлен, но ошибка при применении шаблона:\n<pre>{escape(out2[:500])}</pre>"

    # Ask about Auto IP
    kb = [
        [InlineKeyboardButton("➕ Добавить в Авто IP", callback_data=f'wiz_aip_add:{ip}')],
        [InlineKeyboardButton("✅ Готово", callback_data='gost_menu')],
    ]
    await q.message.edit_text(
        f"{status}\n\n🔄 <b>Добавить сервер в Авто IP?</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_setup_iptables(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Wizard step 2b: redirect to PPTP forward install, then Auto IP."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    # Store wizard context — after iptables setup, ask about Auto IP
    context.user_data['wiz_after_ipt'] = ip
    # Start PPTP forward install flow
    context.user_data['await_pptp_fwd_backend'] = {'ip': ip, 'action': 'install', 'step': 'pptp', 'ovpn_rules': []}
    await safe_edit_text(q, context,
        f"🔀 <b>Настройка iptables на {ip}</b>\n\n"
        "Введите IP адрес <b>PPTP бэкенда</b> (сервер с pptpd):",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


async def wiz_aip_ask(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Wizard: ask if user wants to add server to Auto IP."""
    q = update.callback_query
    await q.answer()
    pool = load_ip_pool()
    already = any(e["ip"] == ip for e in pool)
    if already:
        kb = [[InlineKeyboardButton("✅ Уже в пуле", callback_data='gost_menu')]]
        await safe_edit_text(q, context,
            f"IP <code>{ip}</code> уже в пуле Авто IP.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = [
        [InlineKeyboardButton("➕ Да, добавить", callback_data=f'wiz_aip_add:{ip}')],
        [InlineKeyboardButton("⏭ Нет", callback_data='gost_menu')],
    ]
    await safe_edit_text(q, context,
        f"🔄 <b>Добавить <code>{ip}</code> в Авто IP?</b>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_aip_add(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Wizard: add server to Auto IP using GOST server credentials."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден в GOST.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    msg = _wizard_auto_ip_add(ip, srv)
    kb = [[InlineKeyboardButton("🌐 GOST меню", callback_data='gost_menu'),
           InlineKeyboardButton("🔄 Авто IP", callback_data='aip_menu')]]
    await safe_edit_text(q, context, msg, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_aip_replace(update: Update, context: ContextTypes.DEFAULT_TYPE, old_ip: str, new_ip: str):
    """Wizard: replace old IP with new IP in Auto IP pool."""
    q = update.callback_query
    await q.answer()
    # GOST record is already under new_ip here: take creds from it, don't move it
    if pool_replace_ip(old_ip, new_ip, move_gost=False, creds_from_gost=True) is not None:
        msg = f"✅ Авто IP обновлён:\n<code>{old_ip}</code> → <code>{new_ip}</code>"
    else:
        msg = f"IP <code>{old_ip}</code> не найден в пуле Авто IP."
    kb = [[InlineKeyboardButton("🌐 GOST меню", callback_data='gost_menu'),
           InlineKeyboardButton("🔄 Авто IP", callback_data='aip_menu')]]
    await safe_edit_text(q, context, msg, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


# --- "Полная настройка" (Full Setup) flow ---

async def wiz_full_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Full setup wizard: GOST or iptables? → enter server details → install + template + Auto IP."""
    q = update.callback_query
    await q.answer()
    kb = [
        [InlineKeyboardButton("🌐 GOST", callback_data='wiz_full_type:gost')],
        [InlineKeyboardButton("🔀 iptables (PPTP форвард)", callback_data='wiz_full_type:ipt')],
        [InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')],
    ]
    await safe_edit_text(q, context,
        "🚀 <b>Полная настройка сервера</b>\n\n"
        "Этот мастер выполнит все шаги за один раз:\n"
        "1️⃣ Добавить сервер (IP/логин/пароль)\n"
        "2️⃣ Установить + настроить перенаправление\n"
        "3️⃣ Добавить в Авто IP\n\n"
        "Выберите тип перенаправления:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_full_type(update: Update, context: ContextTypes.DEFAULT_TYPE, fwd_type: str):
    """Full setup: chose type, now ask for IP."""
    q = update.callback_query
    await q.answer()
    _clear_awaits(context, keep='await_wiz_full')
    context.user_data['await_wiz_full'] = 'ip'
    context.user_data['wiz_full_type'] = fwd_type  # 'gost' or 'ipt'
    type_label = "GOST" if fwd_type == "gost" else "iptables"
    await safe_edit_text(q, context,
        f"🚀 <b>Полная настройка — {type_label}</b>\n\n"
        "Введите IP адрес нового сервера:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


async def wiz_full_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Multi-step handler for full setup wizard: ip → user → pass → label → auto-execute."""
    step = context.user_data.get('await_wiz_full')
    if not step:
        return
    text = update.message.text.strip()

    if step == 'ip':
        parts = text.split(".")
        valid = (len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts))
        if not valid:
            await update.message.reply_text("Неверный IP. Повторите.")
            return
        servers = load_gost_servers()
        if text in servers:
            context.user_data.pop('await_wiz_full', None)
            context.user_data.pop('wiz_full_type', None)
            await update.message.reply_text(
                f"Сервер <code>{text}</code> уже добавлен.\n"
                "Используйте редактирование из списка серверов.",
                parse_mode="HTML")
            return
        context.user_data['wiz_full_ip'] = text
        context.user_data['await_wiz_full'] = 'user'
        await update.message.reply_text("Введите SSH логин (root):")

    elif step == 'user':
        context.user_data['wiz_full_user'] = text
        context.user_data['await_wiz_full'] = 'pass'
        await update.message.reply_text("Введите SSH пароль:")

    elif step == 'pass':
        context.user_data['wiz_full_pass'] = text
        context.user_data['await_wiz_full'] = 'label'
        await update.message.reply_text("Введите название (метку):")

    elif step == 'label':
        ip = context.user_data.pop('wiz_full_ip')
        user = context.user_data.pop('wiz_full_user')
        pwd = context.user_data.pop('wiz_full_pass')
        fwd_type = context.user_data.pop('wiz_full_type', 'gost')
        context.user_data.pop('await_wiz_full', None)

        # Step 1: Save to GOST servers
        servers = load_gost_servers()
        servers[ip] = {"ssh_user": user, "ssh_pass": pwd, "label": text, "rules": []}
        save_gost_servers(servers)
        srv = servers[ip]

        if fwd_type == 'gost':
            templates = load_gost_templates()
            if not templates:
                kb = [
                    [InlineKeyboardButton("📋 Создать шаблон", callback_data='gtpl_menu')],
                    [InlineKeyboardButton("✅ Готово", callback_data='gost_menu')],
                ]
                await update.message.reply_text(
                    f"✅ Сервер <code>{ip}</code> ({escape(text)}) добавлен.\n\n"
                    "⚠️ Нет шаблонов GOST.\n"
                    "Создайте шаблон через меню, затем примените его на сервер.",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup(kb))
            elif len(templates) == 1:
                # Single template — auto-apply + auto AIP
                await _wiz_full_gost_auto(update.message, ip, srv, templates[0])
            else:
                # Multiple templates — picker
                kb = []
                for i, t in enumerate(templates):
                    name = t.get("name", f"Шаблон {i+1}")
                    n = len(t.get("rules", []))
                    kb.append([InlineKeyboardButton(
                        f"📤 {name} ({n})", callback_data=f'wiz_full_gtpl:{i}:{ip}')])
                kb.append([InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')])
                await update.message.reply_text(
                    f"✅ Сервер <code>{ip}</code> ({escape(text)}) добавлен.\n\n"
                    "🌐 <b>Выберите шаблон GOST:</b>\n"
                    "(установит GOST + применит правила + добавит в Авто IP)",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup(kb))
        else:
            # iptables flow — use templates instead of manual input
            templates = load_fwd_templates()
            if not templates:
                kb = [
                    [InlineKeyboardButton("📋 Создать шаблон", callback_data='fwd_tpl_menu')],
                    [InlineKeyboardButton("✅ Готово", callback_data='gost_menu')],
                ]
                await update.message.reply_text(
                    f"✅ Сервер <code>{ip}</code> ({escape(text)}) добавлен.\n\n"
                    "⚠️ Нет шаблонов iptables.\n"
                    "Создайте шаблон через PPTP форвард → Шаблоны, затем примените.",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup(kb))
            elif len(templates) == 1:
                # Single template — auto-apply + auto AIP
                await _wiz_full_ipt_auto(update.message, ip, srv, templates[0])
            else:
                # Multiple templates — picker
                kb = []
                for i, t in enumerate(templates):
                    name = t.get("name", f"Шаблон {i+1}")
                    pptp = t.get("pptp_backend", "?")
                    kb.append([InlineKeyboardButton(
                        f"📤 {name} (→{pptp})", callback_data=f'wiz_full_ftpl:{i}:{ip}')])
                kb.append([InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')])
                await update.message.reply_text(
                    f"✅ Сервер <code>{ip}</code> ({escape(text)}) добавлен.\n\n"
                    "🔀 <b>Выберите шаблон iptables:</b>\n"
                    "(установит iptables правила + добавит в Авто IP)",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup(kb))


# =====================================================================
#  "Полная настройка" — auto-apply helpers
# =====================================================================

async def _wiz_full_gost_auto(message, ip: str, srv: dict, tpl: dict):
    """Auto-apply GOST template + add to Auto IP. Called from wiz_full or callback."""
    rules = tpl.get("rules", [])
    tpl_name = escape(tpl.get("name", "Шаблон"))
    if not rules:
        kb = [[InlineKeyboardButton("✅ Готово", callback_data='gost_menu')]]
        await message.reply_text(
            f"⚠️ Шаблон <b>{tpl_name}</b> пуст — нет правил для применения.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return

    progress = await message.reply_text(
        f"⏳ Устанавливаю GOST + применяю <b>{tpl_name}</b> на <code>{ip}</code>...",
        parse_mode="HTML")

    # Step 1: Install GOST binary
    install_script = (
        "#!/bin/bash\n"
        "apt-get update -qq && apt-get install -y -qq wget curl jq tar gzip > /dev/null 2>&1\n"
        f"VER=$(curl -s 'https://api.github.com/repos/{GOST_REPO}/releases/latest' | jq -r '.tag_name' | sed 's/^v//')\n"
        "ARCH=$(dpkg --print-architecture 2>/dev/null || echo amd64)\n"
        '[ "$ARCH" = "arm64" ] && ARCH="armv8"\n'
        '[ "$ARCH" = "armhf" ] && ARCH="armv7"\n'
        "cd /tmp\n"
        f"wget -q \"https://github.com/{GOST_REPO}/releases/download/v${{VER}}/gost_${{VER}}_linux_${{ARCH}}.tar.gz\" -O gost.tar.gz\n"
        "tar -xzf gost.tar.gz && chmod +x gost && mv gost /usr/local/bin/gost\n"
        "rm -f gost.tar.gz\n"
        'echo "GOST_OK:$VER"\n'
    )
    b64 = base64.b64encode(install_script.encode()).decode()
    start_cmd = (
        f"echo '{b64}' | base64 -d > /tmp/gost_install.sh && "
        "chmod +x /tmp/gost_install.sh && "
        "bash /tmp/gost_install.sh"
    )
    ok, out = await asyncio.to_thread(
        ssh_exec, ip, 22, srv["ssh_user"], srv["ssh_pass"], start_cmd, 120)
    if not ok or "GOST_OK:" not in out:
        ok_check, out_check = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"],
                                        f"{GOST_BIN} -V 2>/dev/null && echo GOST_EXISTS || echo NO_GOST")
        if "GOST_EXISTS" not in out_check:
            kb = [[InlineKeyboardButton("◀️ GOST меню", callback_data='gost_menu')]]
            await progress.edit_text(
                f"❌ Не удалось установить GOST на {ip}:\n<pre>{escape(out[:1000])}</pre>",
                parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
            return

    # Step 2: Apply template rules
    servers = load_gost_servers()
    if ip in servers:
        servers[ip]["rules"] = list(rules)
        save_gost_servers(servers)
    gost_ls = " ".join(
        f"-L={r['proto']}://:{r['local_port']}/{r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    service_content = (
        "[Unit]\\n"
        "Description=GO Simple Tunnel\\n"
        "After=network.target\\n"
        "Wants=network.target\\n"
        "\\n"
        "[Service]\\n"
        "Type=simple\\n"
        f"ExecStart={GOST_BIN} {gost_ls}\\n"
        "Restart=on-failure\\n"
        "\\n"
        "[Install]\\n"
        "WantedBy=multi-user.target"
    )
    cmd = (
        f"echo -e '{service_content}' > {GOST_SERVICE_PATH} && "
        "systemctl daemon-reload && systemctl enable gost && systemctl restart gost && echo GOST_CONF_OK"
    )
    ok2, out2 = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], cmd)

    r_disp = "\n".join(
        f"  {r['proto']}://:{r['local_port']} → {r['remote_ip']}:{r['remote_port']}"
        for r in rules)
    if ok2 and "GOST_CONF_OK" in out2:
        gost_status = f"✅ GOST + шаблон <b>{tpl_name}</b> применён\n<code>{r_disp}</code>"
    else:
        gost_status = f"⚠️ GOST установлен, ошибка шаблона:\n<pre>{escape(out2[:500])}</pre>"

    # Step 3: Auto-add to Auto IP
    aip_msg = _wizard_auto_ip_add(ip, srv)

    kb = [[InlineKeyboardButton("🌐 GOST меню", callback_data='gost_menu'),
           InlineKeyboardButton("🔄 Авто IP", callback_data='aip_menu')]]
    await progress.edit_text(
        f"🚀 <b>Полная настройка завершена</b>\n\n"
        f"1️⃣ Сервер добавлен\n"
        f"2️⃣ {gost_status}\n"
        f"3️⃣ {aip_msg}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def _wiz_full_ipt_auto(message, ip: str, srv: dict, tpl: dict):
    """Auto-apply iptables/PPTP template + add to Auto IP."""
    backend = tpl.get("pptp_backend", "")
    ovpn_rules = tpl.get("ovpn_rules", [])
    tpl_name = escape(tpl.get("name", "Шаблон"))

    if not backend:
        kb = [[InlineKeyboardButton("✅ Готово", callback_data='gost_menu')]]
        await message.reply_text(
            f"⚠️ Шаблон <b>{tpl_name}</b> не содержит PPTP бэкенд IP.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
        return

    progress = await message.reply_text(
        f"⏳ Применяю шаблон <b>{tpl_name}</b> (iptables) на <code>{ip}</code>...",
        parse_mode="HTML")

    # Build iptables commands
    ovpn_flush = ""
    ovpn_add = ""
    for r in ovpn_rules:
        ovpn_flush += (
            f"iptables -t nat -D PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} 2>/dev/null ; "
        )
        ovpn_add += (
            f"iptables -t nat -A PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} ; "
        )

    install_cmd = (
        "sysctl -w net.ipv4.ip_forward=1 > /dev/null 2>&1 ; "
        "grep -q 'net.ipv4.ip_forward=1' /etc/sysctl.conf 2>/dev/null || "
        "echo 'net.ipv4.ip_forward=1' >> /etc/sysctl.conf ; "
        "modprobe nf_nat_pptp 2>/dev/null ; "
        "modprobe nf_conntrack_pptp 2>/dev/null ; "
        "modprobe ip_gre 2>/dev/null ; "
        "iptables -t nat -D PREROUTING -p tcp --dport 1723 -j DNAT --to-destination "
        f"{backend}:1723 2>/dev/null ; "
        "iptables -t nat -D PREROUTING -p gre ! -s "
        f"{backend} -j DNAT --to-destination {backend} 2>/dev/null ; "
        "iptables -t raw -D PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
        f"iptables -t nat -A PREROUTING -p tcp --dport 1723 -j DNAT --to-destination {backend}:1723 ; "
        f"iptables -t nat -A PREROUTING -p gre ! -s {backend} -j DNAT --to-destination {backend} ; "
        + ovpn_flush + ovpn_add +
        "iptables -t nat -C POSTROUTING -j MASQUERADE 2>/dev/null || "
        "iptables -t nat -A POSTROUTING -j MASQUERADE ; "
        "iptables -C FORWARD -j ACCEPT 2>/dev/null || "
        "iptables -A FORWARD -j ACCEPT ; "
        "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
        "grep -q nf_nat_pptp /etc/modules 2>/dev/null || echo nf_nat_pptp >> /etc/modules ; "
        "grep -q nf_conntrack_pptp /etc/modules 2>/dev/null || echo nf_conntrack_pptp >> /etc/modules ; "
        "grep -q ip_gre /etc/modules 2>/dev/null || echo ip_gre >> /etc/modules ; "
        "cat > /etc/rc.local << 'RCEOF'\n"
        "#!/bin/bash\n"
        "modprobe nf_nat_pptp\n"
        "modprobe nf_conntrack_pptp\n"
        "modprobe ip_gre\n"
        "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp\n"
        "exit 0\n"
        "RCEOF\n"
        "chmod +x /etc/rc.local ; "
        "systemctl enable rc-local 2>/dev/null ; "
        "iptables -t nat -S PREROUTING 2>/dev/null | grep -q '1723' && echo PPTP_FWD_OK || echo PPTP_FWD_FAIL ; "
        "which netfilter-persistent >/dev/null 2>&1 || "
        "DEBIAN_FRONTEND=noninteractive apt-get install -y -qq iptables-persistent 2>/dev/null || "
        "yum install -y -q iptables-services 2>/dev/null ; "
        "netfilter-persistent save 2>/dev/null || "
        "service iptables save 2>/dev/null"
    )
    ok, out = await asyncio.to_thread(
        ssh_exec, ip, 22, srv["ssh_user"], srv["ssh_pass"], install_cmd, 120)

    if ok and "PPTP_FWD_OK" in out:
        # Save to gost_servers
        servers = load_gost_servers()
        if ip in servers:
            servers[ip]["pptp_backend"] = backend
            if ovpn_rules:
                servers[ip]["ovpn_rules"] = ovpn_rules
                servers[ip]["ovpn_backend"] = ovpn_rules[0]['ip']
            save_gost_servers(servers)
        ovpn_disp = "\n".join(
            f"  DNAT {r['proto'].upper()} :{r['port']} → {r['ip']}:{r['port']}"
            for r in ovpn_rules)
        ipt_status = (f"✅ iptables шаблон <b>{tpl_name}</b> применён\n"
                      f"  PPTP → <code>{backend}</code>"
                      + (f"\n<code>{ovpn_disp}</code>" if ovpn_rules else ""))
    else:
        ipt_status = f"❌ Ошибка iptables:\n<pre>{escape(out[:500])}</pre>"

    # Step 3: Auto-add to Auto IP
    aip_msg = _wizard_auto_ip_add(ip, srv)

    kb = [[InlineKeyboardButton("🌐 GOST меню", callback_data='gost_menu'),
           InlineKeyboardButton("🔄 Авто IP", callback_data='aip_menu')]]
    await progress.edit_text(
        f"🚀 <b>Полная настройка завершена</b>\n\n"
        f"1️⃣ Сервер добавлен\n"
        f"2️⃣ {ipt_status}\n"
        f"3️⃣ {aip_msg}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def wiz_full_gtpl_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int, ip: str):
    """Callback handler: apply GOST template from 'Полная настройка' picker + auto AIP."""
    q = update.callback_query
    await q.answer()
    templates = load_gost_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "❌ Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    await safe_edit_text(q, context, "⏳ Запускаю полную настройку...", parse_mode="HTML")
    await _wiz_full_gost_auto(q.message, ip, srv, templates[tpl_idx])


async def wiz_full_ftpl_apply(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int, ip: str):
    """Callback handler: apply iptables template from 'Полная настройка' picker + auto AIP."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "❌ Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')]]))
        return
    await safe_edit_text(q, context, "⏳ Запускаю полную настройку...", parse_mode="HTML")
    await _wiz_full_ipt_auto(q.message, ip, srv, templates[tpl_idx])


# =====================================================================
#  GOST — GET ROOT (enable root SSH via PEM key)
# =====================================================================

async def gost_getroot_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Start the Get Root flow — ask user to send PEM file."""
    q = update.callback_query
    await q.answer()
    # Clear any stale GOST/SSH await flags
    for k in list(context.user_data.keys()):
        if k.startswith('await_'):
            context.user_data.pop(k, None)
    context.user_data['await_gost_getroot'] = 'pem'
    await safe_edit_text(q, context,
        "🔐 <b>Получить Root</b>\n\n"
        "Этот инструмент включит root SSH-доступ по паролю\n"
        "на серверах где вход только по PEM-ключу (AWS, GCP и т.д.)\n\n"
        "📎 <b>Отправьте файл ключа (.pem / .key / .ppk) в чат</b>",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='gost_menu')]]))


def _convert_ppk_to_pem(ppk_path: str, pem_path: str) -> Tuple[bool, str]:
    """Convert PuTTY PPK key to OpenSSH PEM format using puttygen."""
    # Ensure puttygen is available
    if not shutil.which('puttygen'):
        try:
            subprocess.run(['apt-get', 'install', '-y', 'putty-tools'],
                           capture_output=True, timeout=30)
        except Exception:
            pass
    if not shutil.which('puttygen'):
        return False, "puttygen не найден. Установите: apt-get install putty-tools"
    try:
        r = subprocess.run(
            ['puttygen', ppk_path, '-O', 'private-openssh', '-o', pem_path],
            capture_output=True, text=True, timeout=15)
        if r.returncode == 0 and os.path.exists(pem_path):
            os.chmod(pem_path, 0o600)
            return True, "OK"
        return False, r.stderr.strip() or f"puttygen exit code {r.returncode}"
    except Exception as e:
        return False, str(e)


async def gost_getroot_pem_received(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle PEM/PPK file upload — save and ask for IP."""
    doc = update.message.document
    if not doc.file_name.endswith(('.pem', '.key', '.ppk')):
        await update.message.reply_text(
            "⚠️ Отправьте файл с расширением .pem / .key / .ppk\n"
            "Или нажмите Отмена в меню выше.")
        return

    os.makedirs(GOST_KEYS_DIR, exist_ok=True)
    is_ppk = doc.file_name.lower().endswith('.ppk')
    raw_path = os.path.join(GOST_KEYS_DIR, f"temp_getroot_{update.effective_user.id}{'_raw.ppk' if is_ppk else '.pem'}")
    key_path = os.path.join(GOST_KEYS_DIR, f"temp_getroot_{update.effective_user.id}.pem")

    tg_file = await context.bot.get_file(doc.file_id)
    await tg_file.download_to_drive(raw_path)
    os.chmod(raw_path, 0o600)

    if is_ppk:
        ok, err = await asyncio.to_thread(_convert_ppk_to_pem, raw_path, key_path)
        try:
            os.remove(raw_path)
        except Exception:
            pass
        if not ok:
            await update.message.reply_text(
                f"❌ Ошибка конвертации PPK → PEM:\n<pre>{escape(err)}</pre>\n\n"
                "Попробуйте конвертировать вручную в PuTTYgen → Export OpenSSH key",
                parse_mode="HTML")
            return
    else:
        if raw_path != key_path:
            os.rename(raw_path, key_path)

    context.user_data['gost_getroot_key'] = key_path
    context.user_data['await_gost_getroot'] = 'ip'
    fmt = "PPK → PEM конвертирован" if is_ppk else "PEM-ключ получен"
    await update.message.reply_text(
        f"✅ {fmt}.\n\nВведите IP-адрес сервера:")


async def gost_getroot_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Multi-step text handler for getroot flow: ip → user → password."""
    step = context.user_data.get('await_gost_getroot')
    if not step or step == 'pem':
        return
    text = update.message.text.strip()

    if step == 'ip':
        parts = text.split(".")
        valid = (len(parts) == 4 and all(p.isdigit() and 0 <= int(p) <= 255 for p in parts))
        if not valid:
            await update.message.reply_text("Неверный IP. Повторите:")
            return
        context.user_data['gost_getroot_ip'] = text
        context.user_data['await_gost_getroot'] = 'user'
        await update.message.reply_text(
            "Введите SSH-пользователя (ubuntu / ec2-user / admin / ...):")

    elif step == 'user':
        context.user_data['gost_getroot_user'] = text
        context.user_data['await_gost_getroot'] = 'password'
        await update.message.reply_text(
            "Введите желаемый <b>пароль для root</b>:", parse_mode="HTML")

    elif step == 'password':
        root_pass = text
        ip = context.user_data.pop('gost_getroot_ip')
        user = context.user_data.pop('gost_getroot_user')
        key_path = context.user_data.pop('gost_getroot_key')
        context.user_data.pop('await_gost_getroot', None)

        msg = await update.message.reply_text(
            f"⏳ Подключаюсь к <code>{ip}</code> как <b>{user}</b>...\n"
            "Включаю root доступ...", parse_mode="HTML")

        # Build the enable-root command
        enable_root_cmd = (
            # Set root password
            f"echo 'root:{root_pass}' | chpasswd && "
            # Fix main sshd_config
            "sed -i 's/^#*PermitRootLogin.*/PermitRootLogin yes/' /etc/ssh/sshd_config ; "
            "sed -i 's/^#*PasswordAuthentication.*/PasswordAuthentication yes/' /etc/ssh/sshd_config ; "
            "grep -q '^PermitRootLogin' /etc/ssh/sshd_config || echo 'PermitRootLogin yes' >> /etc/ssh/sshd_config ; "
            "grep -q '^PasswordAuthentication' /etc/ssh/sshd_config || echo 'PasswordAuthentication yes' >> /etc/ssh/sshd_config ; "
            # Fix all sshd_config.d/*.conf files that might override
            "for f in /etc/ssh/sshd_config.d/*.conf; do "
            "  [ -f \"$f\" ] && "
            "  sed -i 's/^#*PermitRootLogin.*/PermitRootLogin yes/' \"$f\" && "
            "  sed -i 's/^#*PasswordAuthentication.*/PasswordAuthentication yes/' \"$f\" ; "
            "done 2>/dev/null ; "
            # Fix cloud-init override if exists
            "[ -f /etc/ssh/sshd_config.d/60-cloudimg-settings.conf ] && "
            "sed -i 's/^PasswordAuthentication no/PasswordAuthentication yes/' "
            "/etc/ssh/sshd_config.d/60-cloudimg-settings.conf ; "
            # Remove authorized_keys restrictions (no-port-forwarding, etc.)
            "[ -f /root/.ssh/authorized_keys ] && "
            "sed -i 's/^no-port-forwarding.*ssh-/ssh-/' /root/.ssh/authorized_keys 2>/dev/null ; "
            # Copy authorized_keys to root if needed
            f"[ ! -f /root/.ssh/authorized_keys ] && mkdir -p /root/.ssh && "
            f"cp /home/{user}/.ssh/authorized_keys /root/.ssh/ 2>/dev/null ; "
            # Restart sshd
            "systemctl restart sshd 2>/dev/null || systemctl restart ssh 2>/dev/null || "
            "service sshd restart 2>/dev/null ; "
            "echo ROOT_ENABLED_OK"
        )

        ok, out = ssh_exec_key(ip, 22, user, key_path, enable_root_cmd)

        # Clean up temp key
        try:
            os.remove(key_path)
        except Exception:
            pass

        if ok and "ROOT_ENABLED_OK" in out:
            # Wait for sshd to restart, then verify root login
            await asyncio.sleep(3)
            ok2, out2 = ssh_exec(ip, 22, "root", root_pass, "whoami")
            if not (ok2 and "root" in out2):
                # Retry once after extra wait
                await asyncio.sleep(3)
                ok2, out2 = ssh_exec(ip, 22, "root", root_pass, "whoami")
            if ok2 and "root" in out2:
                await msg.edit_text(
                    f"✅ <b>Root доступ включён на {ip}</b>\n\n"
                    f"Логин: <code>root</code>\n"
                    f"Пароль: <code>{escape(root_pass)}</code>\n\n"
                    f"Сервер готов к добавлению в GOST.",
                    parse_mode="HTML")
            else:
                await msg.edit_text(
                    f"⚠️ Команды выполнены на {ip}, но проверка root не прошла.\n"
                    f"Попробуйте подключиться вручную: <code>ssh root@{ip}</code>\n"
                    f"Вывод: <pre>{escape(out2[:1000])}</pre>",
                    parse_mode="HTML")
        else:
            await msg.edit_text(
                f"❌ Ошибка на {ip}:\n<pre>{escape(out[:2000])}</pre>",
                parse_mode="HTML")


# =====================================================================
#  PPTP IPTABLES FORWARD (on GOST front servers)
# =====================================================================

# -- PPTP Forward Templates --
def load_fwd_templates() -> List[dict]:
    try:
        with open(PPTP_FWD_TEMPLATES_FILE, "r") as f:
            return json.loads(f.read())
    except (FileNotFoundError, json.JSONDecodeError):
        return []

def save_fwd_templates(templates: List[dict]):
    with open(PPTP_FWD_TEMPLATES_FILE, "w") as f:
        f.write(json.dumps(templates, indent=2, ensure_ascii=False))


async def pptp_fwd_tpl_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show list of saved forwarding templates."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if not templates:
        lines = "<i>Нет сохранённых шаблонов.</i>"
    else:
        parts = []
        for i, t in enumerate(templates):
            name = t.get("name", f"Шаблон {i+1}")
            pptp = t.get("pptp_backend", "?")
            ovpn = t.get("ovpn_rules", [])
            ovpn_str = ", ".join(f"{r['proto'].upper()}:{r['port']}→{r['ip']}" for r in ovpn)
            parts.append(f"{i+1}. <b>{escape(name)}</b>\n   PPTP→<code>{pptp}</code>"
                         + (f"\n   {ovpn_str}" if ovpn_str else ""))
        lines = "\n".join(parts)
    kb = [
        [InlineKeyboardButton("➕ Сохранить текущий", callback_data='fwd_tpl_save_pick')],
        [InlineKeyboardButton("📤 Применить шаблон", callback_data='fwd_tpl_apply_pick')],
        [InlineKeyboardButton("🗑 Удалить шаблон", callback_data='fwd_tpl_del')],
        [InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')],
    ]
    await safe_edit_text(q, context,
        f"📋 <b>Шаблоны PPTP форварда</b>\n\n{lines}",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_save_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Pick a GOST server to save its current forwarding config as template."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    # Only show servers that have pptp_backend configured
    has_fwd = {ip: s for ip, s in servers.items() if s.get("pptp_backend")}
    if not has_fwd:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]
        await safe_edit_text(q, context,
            "❌ Нет серверов с настроенным PPTP форвардом.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for ip, s in sorted(has_fwd.items()):
        label = s.get("label", ip)
        kb.append([InlineKeyboardButton(f"💾 {label} ({ip})", callback_data=f'fwd_tpl_save:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')])
    await safe_edit_text(q, context,
        "💾 <b>Сохранить шаблон</b>\n\nВыберите сервер-источник:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_save_name(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Prompt for template name."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv or not srv.get("pptp_backend"):
        await safe_edit_text(q, context, "❌ Нет данных форварда.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return
    context.user_data['await_fwd_tpl_name'] = ip
    pptp = srv.get("pptp_backend", "?")
    ovpn = srv.get("ovpn_rules", [])
    ovpn_str = "\n".join(f"  {r['proto'].upper()} :{r['port']} → {r['ip']}" for r in ovpn)
    await safe_edit_text(q, context,
        f"💾 <b>Сохранить шаблон</b>\n\n"
        f"PPTP бэкенд: <code>{pptp}</code>\n"
        + (f"Правила DNAT:\n<code>{ovpn_str}</code>\n\n" if ovpn_str else "\n")
        + "Введите название шаблона:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Отмена", callback_data='fwd_tpl_menu')]]))


async def fwd_tpl_save_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Save the template with the given name."""
    ip = context.user_data.pop('await_fwd_tpl_name', None)
    if not ip:
        return
    name = update.message.text.strip()[:50]
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv or not srv.get("pptp_backend"):
        await update.message.reply_text("❌ Нет данных форварда.")
        return
    templates = load_fwd_templates()
    tpl = {
        "name": name,
        "pptp_backend": srv["pptp_backend"],
        "ovpn_rules": srv.get("ovpn_rules", []),
    }
    templates.append(tpl)
    save_fwd_templates(templates)
    rr_append_history(f"FWD_TPL_SAVE: {name}")
    kb = [[InlineKeyboardButton("📋 Шаблоны", callback_data='fwd_tpl_menu')]]
    await update.message.reply_text(
        f"✅ Шаблон <b>{escape(name)}</b> сохранён.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_apply_pick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Pick a template to apply."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if not templates:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]
        await safe_edit_text(q, context, "Нет шаблонов.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, t in enumerate(templates):
        name = t.get("name", f"Шаблон {i+1}")
        kb.append([InlineKeyboardButton(f"📤 {name}", callback_data=f'fwd_tpl_use:{i}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')])
    await safe_edit_text(q, context,
        "📤 <b>Применить шаблон</b>\n\nВыберите шаблон:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_use_pick_server(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int):
    """After picking template, pick which server to apply it to."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return
    tpl = templates[tpl_idx]
    servers = load_gost_servers()
    if not servers:
        await safe_edit_text(q, context, "Нет GOST серверов.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return
    kb = []
    for ip, s in sorted(servers.items()):
        label = s.get("label", ip)
        kb.append([InlineKeyboardButton(f"🖥 {label} ({ip})", callback_data=f'fwd_tpl_exec:{tpl_idx}:{ip}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')])
    name = tpl.get("name", f"Шаблон {tpl_idx+1}")
    pptp = tpl.get("pptp_backend", "?")
    ovpn = tpl.get("ovpn_rules", [])
    ovpn_str = "\n".join(f"  {r['proto'].upper()} :{r['port']} → {r['ip']}" for r in ovpn)
    await safe_edit_text(q, context,
        f"📤 <b>Шаблон: {escape(name)}</b>\n"
        f"PPTP→<code>{pptp}</code>\n"
        + (f"<code>{ovpn_str}</code>\n\n" if ovpn_str else "\n")
        + "Выберите сервер для установки:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, tpl_idx: int, front_ip: str):
    """Apply template to a server — same as pptp_fwd_apply but from template data."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if tpl_idx < 0 or tpl_idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return
    tpl = templates[tpl_idx]
    servers = load_gost_servers()
    srv = servers.get(front_ip)
    if not srv:
        await safe_edit_text(q, context, "❌ Сервер не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return

    backend = tpl["pptp_backend"]
    ovpn_rules = tpl.get("ovpn_rules", [])

    await safe_edit_text(q, context,
        f"⏳ Применяю шаблон <b>{escape(tpl.get('name', ''))}</b> на <code>{front_ip}</code>...",
        parse_mode="HTML")

    # Build DNAT commands
    ovpn_flush = ""
    ovpn_add = ""
    for r in ovpn_rules:
        ovpn_flush += (
            f"iptables -t nat -D PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} 2>/dev/null ; "
        )
        ovpn_add += (
            f"iptables -t nat -A PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} ; "
        )

    install_cmd = (
        "sysctl -w net.ipv4.ip_forward=1 > /dev/null 2>&1 ; "
        "grep -q 'net.ipv4.ip_forward=1' /etc/sysctl.conf 2>/dev/null || "
        "echo 'net.ipv4.ip_forward=1' >> /etc/sysctl.conf ; "
        "modprobe nf_nat_pptp 2>/dev/null ; "
        "modprobe nf_conntrack_pptp 2>/dev/null ; "
        "modprobe ip_gre 2>/dev/null ; "
        "iptables -t nat -D PREROUTING -p tcp --dport 1723 -j DNAT --to-destination "
        f"{backend}:1723 2>/dev/null ; "
        "iptables -t nat -D PREROUTING -p gre ! -s "
        f"{backend} -j DNAT --to-destination {backend} 2>/dev/null ; "
        "iptables -t raw -D PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
        f"iptables -t nat -A PREROUTING -p tcp --dport 1723 -j DNAT --to-destination {backend}:1723 ; "
        f"iptables -t nat -A PREROUTING -p gre ! -s {backend} -j DNAT --to-destination {backend} ; "
        + ovpn_flush + ovpn_add +
        "iptables -t nat -C POSTROUTING -j MASQUERADE 2>/dev/null || "
        "iptables -t nat -A POSTROUTING -j MASQUERADE ; "
        "iptables -C FORWARD -j ACCEPT 2>/dev/null || "
        "iptables -A FORWARD -j ACCEPT ; "
        "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
        "grep -q nf_nat_pptp /etc/modules 2>/dev/null || echo nf_nat_pptp >> /etc/modules ; "
        "grep -q nf_conntrack_pptp /etc/modules 2>/dev/null || echo nf_conntrack_pptp >> /etc/modules ; "
        "grep -q ip_gre /etc/modules 2>/dev/null || echo ip_gre >> /etc/modules ; "
        "cat > /etc/rc.local << 'RCEOF'\n"
        "#!/bin/bash\n"
        "modprobe nf_nat_pptp\n"
        "modprobe nf_conntrack_pptp\n"
        "modprobe ip_gre\n"
        "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp\n"
        "exit 0\n"
        "RCEOF\n"
        "chmod +x /etc/rc.local ; "
        "systemctl enable rc-local 2>/dev/null ; "
        "iptables -t nat -S PREROUTING 2>/dev/null | grep -q '1723' && echo PPTP_FWD_OK || echo PPTP_FWD_FAIL ; "
        "which netfilter-persistent >/dev/null 2>&1 || "
        "DEBIAN_FRONTEND=noninteractive apt-get install -y -qq iptables-persistent 2>/dev/null || "
        "yum install -y -q iptables-services 2>/dev/null ; "
        "netfilter-persistent save 2>/dev/null || "
        "service iptables save 2>/dev/null"
    )
    ok, out = ssh_exec(front_ip, 22, srv["ssh_user"], srv["ssh_pass"], install_cmd)
    kb = [[InlineKeyboardButton("📋 Шаблоны", callback_data='fwd_tpl_menu'),
           InlineKeyboardButton("🔀 PPTP форвард", callback_data='pptp_fwd_menu')]]
    if ok and "PPTP_FWD_OK" in out:
        srv["pptp_backend"] = backend
        if ovpn_rules:
            srv["ovpn_rules"] = ovpn_rules
            srv["ovpn_backend"] = ovpn_rules[0]['ip']
        save_gost_servers(servers)
        rr_append_history(f"FWD_TPL_APPLY: {tpl.get('name','')} -> {front_ip}")
        ovpn_disp = "\n".join(
            f"DNAT {r['proto'].upper()} :{r['port']} → <code>{r['ip']}:{r['port']}</code>"
            for r in ovpn_rules)
        await safe_edit_text(q, context,
            f"✅ Шаблон <b>{escape(tpl.get('name',''))}</b> применён на <code>{front_ip}</code>\n\n"
            f"PPTP (TCP:1723+GRE) → <code>{backend}</code>\n"
            + (ovpn_disp if ovpn_rules else ""),
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))
    else:
        await safe_edit_text(q, context,
            f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_del_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show templates for deletion."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if not templates:
        kb = [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]
        await safe_edit_text(q, context, "Нет шаблонов.",
            reply_markup=InlineKeyboardMarkup(kb))
        return
    kb = []
    for i, t in enumerate(templates):
        name = t.get("name", f"Шаблон {i+1}")
        kb.append([InlineKeyboardButton(f"❌ {name}", callback_data=f'fwd_tpl_rm:{i}')])
    kb.append([InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')])
    await safe_edit_text(q, context,
        "🗑 <b>Удалить шаблон</b>\n\nВыберите:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def fwd_tpl_del_exec(update: Update, context: ContextTypes.DEFAULT_TYPE, idx: int):
    """Delete a template by index."""
    q = update.callback_query
    await q.answer()
    templates = load_fwd_templates()
    if idx < 0 or idx >= len(templates):
        await safe_edit_text(q, context, "❌ Шаблон не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='fwd_tpl_menu')]]))
        return
    removed = templates.pop(idx)
    save_fwd_templates(templates)
    rr_append_history(f"FWD_TPL_DEL: {removed.get('name','')}")
    kb = [[InlineKeyboardButton("📋 Шаблоны", callback_data='fwd_tpl_menu')]]
    await safe_edit_text(q, context,
        f"✅ Шаблон <b>{escape(removed.get('name',''))}</b> удалён.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def pptp_fwd_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    tpl_count = len(load_fwd_templates())
    kb = [
        [InlineKeyboardButton("⚙️ Установить PPTP форвард", callback_data='pptp_fwd_select_install')],
        [InlineKeyboardButton("🔄 Сменить PPTP бэкенд", callback_data='pptp_fwd_select_change')],
        [InlineKeyboardButton("📊 Статус PPTP форварда", callback_data='pptp_fwd_select_status')],
        [InlineKeyboardButton("🗑️ Удалить PPTP форвард", callback_data='pptp_fwd_select_remove')],
        [InlineKeyboardButton(f"📋 Шаблоны ({tpl_count})", callback_data='fwd_tpl_menu')],
        [InlineKeyboardButton("◀️ Назад", callback_data='gost_menu')],
    ]
    await safe_edit_text(q, context,
        "🔀 <b>PPTP форвард (iptables)</b>\n\n"
        "Перенаправляет TCP:1723 + GRE на PPTP бэкенд.\n"
        "Можно добавить несколько DNAT правил (OpenVPN, и т.д.).",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def pptp_fwd_install_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Ask for backend IP, then install iptables PPTP forward."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return
    context.user_data['await_pptp_fwd_backend'] = {'ip': ip, 'action': 'install', 'step': 'pptp', 'ovpn_rules': []}
    await safe_edit_text(q, context,
        f"⚙️ <b>Установить форвард на {ip}</b>\n\n"
        "Введите IP адрес <b>PPTP бэкенда</b> (сервер с pptpd):",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')]]))


async def pptp_fwd_change_start(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Ask for new backend IP to change PPTP forward target."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    if ip not in servers:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return
    context.user_data['await_pptp_fwd_backend'] = {'ip': ip, 'action': 'change', 'step': 'pptp', 'ovpn_rules': []}
    await safe_edit_text(q, context,
        f"🔄 <b>Сменить бэкенды на {ip}</b>\n\n"
        "Введите <b>новый IP PPTP бэкенда</b>:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')]]))


async def pptp_fwd_backend_receive(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle backend IP input for install or change.
    Steps: 'pptp' → 'ovpn' (loop) → apply via callback."""
    data = context.user_data.get('await_pptp_fwd_backend')
    if not data:
        return
    text = update.message.text.strip()
    step = data.get('step', '')
    import re as _re

    if step == 'pptp':
        if not _re.match(r'^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$', text):
            await update.message.reply_text("❌ Неверный формат IP. Попробуйте снова.",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
            return
        data['pptp_backend'] = text
        data['ovpn_rules'] = []
        data['step'] = 'ovpn'
        await update.message.reply_text(
            f"✅ PPTP бэкенд: <code>{text}</code>\n\n"
            "Введите правило DNAT в формате:\n"
            "<code>IP ПОРТ ПРОТОКОЛ</code>\n"
            "Например: <code>95.141.35.71 443 udp</code>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')]]))
        return

    elif step == 'ovpn':
        parts = text.split()
        if len(parts) != 3:
            await update.message.reply_text(
                "❌ Формат: <code>IP ПОРТ ПРОТОКОЛ</code>\n"
                "Например: <code>95.141.35.71 443 udp</code>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')]]))
            return
        r_ip, r_port, r_proto = parts[0], parts[1], parts[2].lower()
        if not _re.match(r'^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$', r_ip):
            await update.message.reply_text("❌ Неверный IP. Попробуйте снова.")
            return
        if not r_port.isdigit() or not (1 <= int(r_port) <= 65535):
            await update.message.reply_text("❌ Порт должен быть 1-65535.")
            return
        if r_proto not in ('tcp', 'udp'):
            await update.message.reply_text("❌ Протокол: tcp или udp.")
            return
        data['ovpn_rules'].append({'ip': r_ip, 'port': r_port, 'proto': r_proto})
        rules_text = "\n".join(
            f"  {i+1}. {r['proto'].upper()} :{r['port']} → {r['ip']}:{r['port']}"
            for i, r in enumerate(data['ovpn_rules']))
        await update.message.reply_text(
            f"✅ Правило добавлено!\n\n"
            f"<b>Правила DNAT:</b>\n<code>{rules_text}</code>\n\n"
            f"Добавить ещё правило?",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ Добавить ещё", callback_data='pptp_fwd_add_more_ovpn')],
                [InlineKeyboardButton("✅ Применить", callback_data='pptp_fwd_apply')],
                [InlineKeyboardButton("❌ Отмена", callback_data='pptp_fwd_menu')],
            ]))
        return


async def pptp_fwd_apply_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Apply collected PPTP + OpenVPN DNAT rules to the front server."""
    q = update.callback_query
    await q.answer()
    data = context.user_data.pop('await_pptp_fwd_backend', None)
    if not data:
        await safe_edit_text(q, context, "❌ Нет данных для применения.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return
    front_ip = data['ip']
    action = data['action']
    backend = data.get('pptp_backend', '')
    ovpn_rules = data.get('ovpn_rules', [])
    servers = load_gost_servers()
    srv = servers.get(front_ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return

    # Build DNAT lines for all OpenVPN/custom rules
    ovpn_flush = ""
    ovpn_add = ""
    for r in ovpn_rules:
        ovpn_flush += (
            f"iptables -t nat -D PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} 2>/dev/null ; "
        )
        ovpn_add += (
            f"iptables -t nat -A PREROUTING -p {r['proto']} --dport {r['port']} "
            f"-j DNAT --to-destination {r['ip']}:{r['port']} ; "
        )

    rules_display = "\n".join(
        f"  {r['proto'].upper()} :{r['port']} → {r['ip']}:{r['port']}"
        for r in ovpn_rules)

    if action == 'install':
        msg = await safe_edit_text(q, context,
            f"⏳ Устанавливаю форвард на <code>{front_ip}</code>\n"
            f"PPTP бэкенд: <code>{backend}</code>\n"
            + (f"Правила DNAT:\n<code>{rules_display}</code>" if ovpn_rules else ""),
            parse_mode="HTML")
        install_cmd = (
            "sysctl -w net.ipv4.ip_forward=1 > /dev/null 2>&1 ; "
            "grep -q 'net.ipv4.ip_forward=1' /etc/sysctl.conf 2>/dev/null || "
            "echo 'net.ipv4.ip_forward=1' >> /etc/sysctl.conf ; "
            "modprobe nf_nat_pptp 2>/dev/null ; "
            "modprobe nf_conntrack_pptp 2>/dev/null ; "
            "modprobe ip_gre 2>/dev/null ; "
            "iptables -t nat -D PREROUTING -p tcp --dport 1723 -j DNAT --to-destination "
            f"{backend}:1723 2>/dev/null ; "
            "iptables -t nat -D PREROUTING -p gre ! -s "
            f"{backend} -j DNAT --to-destination {backend} 2>/dev/null ; "
            "iptables -t raw -D PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
            f"iptables -t nat -A PREROUTING -p tcp --dport 1723 -j DNAT --to-destination {backend}:1723 ; "
            f"iptables -t nat -A PREROUTING -p gre ! -s {backend} -j DNAT --to-destination {backend} ; "
            + ovpn_flush + ovpn_add +
            "iptables -t nat -C POSTROUTING -j MASQUERADE 2>/dev/null || "
            "iptables -t nat -A POSTROUTING -j MASQUERADE ; "
            "iptables -C FORWARD -j ACCEPT 2>/dev/null || "
            "iptables -A FORWARD -j ACCEPT ; "
            "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
            "grep -q nf_nat_pptp /etc/modules 2>/dev/null || echo nf_nat_pptp >> /etc/modules ; "
            "grep -q nf_conntrack_pptp /etc/modules 2>/dev/null || echo nf_conntrack_pptp >> /etc/modules ; "
            "grep -q ip_gre /etc/modules 2>/dev/null || echo ip_gre >> /etc/modules ; "
            "cat > /etc/rc.local << 'RCEOF'\n"
            "#!/bin/bash\n"
            "modprobe nf_nat_pptp\n"
            "modprobe nf_conntrack_pptp\n"
            "modprobe ip_gre\n"
            "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp\n"
            "exit 0\n"
            "RCEOF\n"
            "chmod +x /etc/rc.local ; "
            "systemctl enable rc-local 2>/dev/null ; "
            "iptables -t nat -S PREROUTING 2>/dev/null | grep -q '1723' && echo PPTP_FWD_OK || echo PPTP_FWD_FAIL ; "
            "which netfilter-persistent >/dev/null 2>&1 || "
            "DEBIAN_FRONTEND=noninteractive apt-get install -y -qq iptables-persistent 2>/dev/null || "
            "yum install -y -q iptables-services 2>/dev/null ; "
            "netfilter-persistent save 2>/dev/null || "
            "service iptables save 2>/dev/null"
        )
        ok, out = ssh_exec(front_ip, 22, srv["ssh_user"], srv["ssh_pass"], install_cmd)
        if ok and "PPTP_FWD_OK" in out:
            srv["pptp_backend"] = backend
            if ovpn_rules:
                srv["ovpn_rules"] = ovpn_rules
                srv["ovpn_backend"] = ovpn_rules[0]['ip']
            save_gost_servers(servers)
            result = (f"✅ Форвард установлен на <code>{front_ip}</code>\n\n"
                      f"PPTP (TCP:1723+GRE) → <code>{backend}</code>\n"
                      + ("\n".join(f"DNAT {r['proto'].upper()} :{r['port']} → <code>{r['ip']}:{r['port']}</code>"
                         for r in ovpn_rules) if ovpn_rules else ""))
            # Check if wizard context asks for Auto IP step
            wiz_ip = context.user_data.pop('wiz_after_ipt', None)
            if wiz_ip == front_ip:
                pool = load_ip_pool()
                already = any(e["ip"] == front_ip for e in pool)
                if not already:
                    result += "\n\n🔄 <b>Добавить в Авто IP?</b>"
                    await safe_edit_text(q, context, result, parse_mode="HTML",
                        reply_markup=InlineKeyboardMarkup([
                            [InlineKeyboardButton("➕ Добавить в Авто IP", callback_data=f'wiz_aip_add:{front_ip}')],
                            [InlineKeyboardButton("✅ Готово", callback_data='gost_menu')]]))
                    return
        else:
            result = f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>"
            context.user_data.pop('wiz_after_ipt', None)
        await safe_edit_text(q, context, result, parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))

    elif action == 'change':
        # Remove ALL old non-PPTP DNAT rules then re-add
        ovpn_change_flush = (
            "iptables -t nat -S PREROUTING 2>/dev/null | grep -vE '(--dport 1723|-p gre)' | "
            "grep '^-A' | sed 's/^-A/-D/' | while read rule; do iptables -t nat $rule 2>/dev/null; done ; "
        )
        msg = await safe_edit_text(q, context,
            f"⏳ Меняю бэкенды на <code>{front_ip}</code>\n"
            f"PPTP: <code>{backend}</code>\n"
            + (f"Правила DNAT:\n<code>{rules_display}</code>" if ovpn_rules else ""),
            parse_mode="HTML")
        change_cmd = (
            "iptables -t nat -S PREROUTING 2>/dev/null | grep -E '(--dport 1723|-p gre)' | "
            "sed 's/^-A/-D/' | while read rule; do iptables -t nat $rule 2>/dev/null; done ; "
            "iptables -t raw -S PREROUTING 2>/dev/null | grep '1723.*pptp' | "
            "sed 's/^-A/-D/' | while read rule; do iptables -t raw $rule 2>/dev/null; done ; "
            f"iptables -t nat -A PREROUTING -p tcp --dport 1723 -j DNAT --to-destination {backend}:1723 ; "
            f"iptables -t nat -A PREROUTING -p gre ! -s {backend} -j DNAT --to-destination {backend} ; "
            "iptables -t raw -A PREROUTING -p tcp --dport 1723 -j CT --helper pptp 2>/dev/null ; "
            + ovpn_change_flush + ovpn_add +
            "netfilter-persistent save 2>/dev/null || service iptables save 2>/dev/null ; "
            "iptables -t nat -S PREROUTING 2>/dev/null | grep -q '1723' && echo PPTP_CHANGE_OK || echo PPTP_CHANGE_FAIL"
        )
        ok, out = ssh_exec(front_ip, 22, srv["ssh_user"], srv["ssh_pass"], change_cmd)
        if ok and "PPTP_CHANGE_OK" in out:
            srv["pptp_backend"] = backend
            if ovpn_rules:
                srv["ovpn_rules"] = ovpn_rules
                srv["ovpn_backend"] = ovpn_rules[0]['ip']
            save_gost_servers(servers)
            result = (f"✅ Бэкенды изменены на <code>{front_ip}</code>\n"
                      f"PPTP: <code>{backend}</code>\n"
                      + ("\n".join(f"DNAT {r['proto'].upper()} :{r['port']} → <code>{r['ip']}:{r['port']}</code>"
                         for r in ovpn_rules) if ovpn_rules else ""))
        else:
            result = f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>"
        await safe_edit_text(q, context, result, parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))


async def pptp_fwd_remove(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Remove PPTP iptables forward from a server."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return
    msg = await safe_edit_text(q, context,
        f"⏳ Удаляю PPTP форвард с <code>{ip}</code>...", parse_mode="HTML")
    remove_cmd = (
        # Remove PPTP DNAT rules
        "iptables -t nat -S PREROUTING 2>/dev/null | grep -E '(--dport 1723|-p gre)' | "
        "sed 's/^-A/-D/' | while read rule; do iptables -t nat $rule 2>/dev/null; done ; "
        # Remove CT helper
        "iptables -t raw -S PREROUTING 2>/dev/null | grep '1723.*pptp' | "
        "sed 's/^-A/-D/' | while read rule; do iptables -t raw $rule 2>/dev/null; done ; "
        # Remove modules from /etc/modules
        "sed -i '/nf_nat_pptp/d; /nf_conntrack_pptp/d; /ip_gre/d' /etc/modules 2>/dev/null ; "
        # Clear rc.local
        "rm -f /etc/rc.local 2>/dev/null ; "
        # Save iptables
        "netfilter-persistent save 2>/dev/null || service iptables save 2>/dev/null ; "
        "echo PPTP_DEL_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], remove_cmd)
    if ok and "PPTP_DEL_OK" in out:
        srv.pop("pptp_backend", None)
        save_gost_servers(servers)
        result = f"✅ PPTP форвард удалён с <code>{ip}</code>"
    else:
        result = f"❌ Ошибка:\n<pre>{escape(out[:2000])}</pre>"
    await safe_edit_text(q, context, result, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))


async def pptp_fwd_status(update: Update, context: ContextTypes.DEFAULT_TYPE, ip: str):
    """Check PPTP forward status on a server."""
    q = update.callback_query
    await q.answer()
    servers = load_gost_servers()
    srv = servers.get(ip)
    if not srv:
        await safe_edit_text(q, context, "Сервер не найден.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))
        return
    msg = await safe_edit_text(q, context,
        f"⏳ Проверяю PPTP форвард на <code>{ip}</code>...", parse_mode="HTML")
    status_cmd = (
        "echo '=== NAT PREROUTING ===' ; "
        "iptables -t nat -L PREROUTING -n -v 2>/dev/null | grep -E '(1723|gre|443)' ; "
        "echo '=== RAW PREROUTING ===' ; "
        "iptables -t raw -L PREROUTING -n -v 2>/dev/null | grep -i pptp ; "
        "echo '=== MODULES ===' ; "
        "lsmod 2>/dev/null | grep -E '(pptp|gre)' ; "
        "echo '=== CONNTRACK ===' ; "
        "conntrack -C 2>/dev/null || echo 'conntrack N/A' ; "
        "echo STATUS_OK"
    )
    ok, out = ssh_exec(ip, 22, srv["ssh_user"], srv["ssh_pass"], status_cmd)
    saved_pptp = srv.get("pptp_backend", "не задан")
    saved_ovpn = srv.get("ovpn_backend", "не задан")
    if ok and "STATUS_OK" in out:
        has_pptp = "1723" in out and "gre" in out.lower()
        has_ovpn = "udp" in out.lower() and "443" in out
        pptp_icon = "🟢" if has_pptp else "🔴"
        ovpn_icon = "🟢" if has_ovpn else "🔴"
        result = (f"📊 <b>Форвард — {ip}</b>\n"
                  f"PPTP: {pptp_icon} {'Активен' if has_pptp else 'Не настроен'} → <code>{saved_pptp}</code>\n"
                  f"OpenVPN: {ovpn_icon} {'Активен' if has_ovpn else 'Не настроен'} → <code>{saved_ovpn}</code>\n\n"
                  f"<pre>{escape(out[:3000])}</pre>")
    else:
        result = f"❌ Ошибка подключения к {ip}:\n<pre>{escape(out[:2000])}</pre>"
    await safe_edit_text(q, context, result, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(
            [[InlineKeyboardButton("◀️ Назад", callback_data='pptp_fwd_menu')]]))


# =====================================================================
#  MAIN
# =====================================================================
async def post_init(application):
    await application.bot.set_my_commands([
        ("start", "Главное меню"),
    ])

def main():
    app = Application.builder().token(TOKEN).post_init(post_init).build()
    load_traffic_db()
    load_client_meta()
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("help", help_command))
    app.add_handler(CommandHandler("clients", clients_command))
    app.add_handler(CommandHandler("traffic", traffic_command))
    app.add_handler(CommandHandler("backup_now", cmd_backup_now))
    app.add_handler(CommandHandler("backup_list", cmd_backup_list))
    app.add_handler(CommandHandler("backup_restore", cmd_backup_restore))
    app.add_handler(CommandHandler("backup_restore_apply", cmd_backup_restore_apply))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, universal_text_handler))
    app.add_handler(MessageHandler(filters.Document.ALL, document_handler))
    app.add_handler(CallbackQueryHandler(button_handler))
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    loop.create_task(check_new_connections(app))
    loop.create_task(auto_ip_monitor(app))
    loop.create_task(domain_monitor(app))
    loop.create_task(lag_notify_monitor(app))
    loop.create_task(time_file_writer(app))
    loop.create_task(tunnel_watchdog(app))
    loop.create_task(ipsrc_pending_watcher(app))
    loop.create_task(shaping_watch(app))
    loop.create_task(aws_static_sweeper(app))
    loop.create_task(aws_account_watch(app))
    loop.create_task(oui_updater(app))
    app.run_polling()

if __name__ == '__main__':
    main()
