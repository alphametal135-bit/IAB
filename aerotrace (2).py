#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AeroTrace - Airline Baggage Tracing & Case Management System
Single-file edition: Python + Flask + SQLite, with the HTML/CSS/JS embedded.

Quick start:   pip install flask      then      python aerotrace.py
Full instructions are in the README comment at the end of this file.
"""
import argparse
import csv
import difflib
import functools
import decimal
import hashlib
import hmac
import io
import json
import os
import random
import re
import secrets
import socket
import sqlite3
import sys
import threading
import time
import unicodedata
import webbrowser
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone

try:
    from flask import Flask, Response, g, has_request_context, jsonify, request, session
    from markupsafe import escape
    from werkzeug.security import check_password_hash, generate_password_hash
except ImportError:
    sys.exit("AeroTrace needs Flask.  Install it with:  pip install flask")

# ======================================================================
# 1. CONFIGURATION & CONSTANTS
# ======================================================================
APP_NAME = "IAB aero"
VERSION = "1.0.0"
try:
    BASE_DIR = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE_DIR = os.getcwd()
DB_PATH = os.environ.get("AEROTRACE_DB") or os.path.join(BASE_DIR, "aerotrace.db")
PBKDF2_METHOD = "pbkdf2:sha256:480000"   # works on every Python build (incl. Android)
SESSION_HOURS = 12
IDLE_MINUTES = 60
MIN_MATCH_SCORE = 35                      # matches below this score are not proposed
LOGIN_MAX_FAILS = 5
LOGIN_LOCK_SECONDS = 300
OVERDUE_DAYS = {"DELAYED": 5, "MISSING": 21, "DAMAGED": 21, "FOUND": 14}

ROLES = ["Administrator", "Supervisor", "Baggage Agent", "Station Agent", "Auditor"]
CASE_TYPES = ["MISSING", "DELAYED", "DAMAGED", "FOUND"]
LOST_TYPES = ("MISSING", "DELAYED")
PRIORITIES = ["LOW", "NORMAL", "HIGH", "URGENT"]
CASE_STATUSES = ["OPEN", "MATCHED", "CONFIRMED", "IN_TRANSIT", "ARRIVED", "DELIVERED", "CLOSED"]
FOUND_STATUSES = ["UNMATCHED", "POTENTIAL", "MATCHED", "DELIVERED", "CLOSED"]
BAG_TYPES = ["SUITCASE_HARD", "SUITCASE_SOFT", "BACKPACK", "DUFFEL", "BRIEFCASE", "GARMENT", "SPORTS", "OTHER"]
BAG_SIZES = ["SMALL", "MEDIUM", "LARGE", "XL"]
EVENT_TYPES = ["REPORTED", "FOUND", "MATCHED", "CONFIRMED", "TRANSFERRED", "ARRIVED", "DELIVERED",
               "CLOSED", "REOPENED", "NOTE"]
EVENT_STATUS = {"REPORTED": "OPEN", "MATCHED": "MATCHED", "CONFIRMED": "CONFIRMED", "TRANSFERRED": "IN_TRANSIT",
                "ARRIVED": "ARRIVED", "DELIVERED": "DELIVERED", "CLOSED": "CLOSED", "REOPENED": "OPEN"}
MANUAL_EVENTS = ["FOUND", "TRANSFERRED", "ARRIVED", "NOTE", "CLOSED", "REOPENED"]
DELIVERY_STATUSES = ["PENDING", "OUT_FOR_DELIVERY", "DELIVERED", "FAILED", "RETURNED", "CANCELLED"]
DELIVERY_FLOW = {"PENDING": ["OUT_FOR_DELIVERY", "CANCELLED"], "OUT_FOR_DELIVERY": ["DELIVERED", "FAILED"],
                 "FAILED": ["OUT_FOR_DELIVERY", "RETURNED", "CANCELLED"], "DELIVERED": [], "RETURNED": [],
                 "CANCELLED": []}
PROOF_TYPES = ["SIGNATURE", "ID_CHECK", "OTP"]

PERMS = ["case.view", "case.create", "case.edit", "case.close", "found.view", "found.create", "found.edit",
         "match.run", "match.review", "event.add", "msg.view", "msg.send", "delivery.view", "delivery.manage",
         "report.view", "export", "audit.view", "user.manage", "refdata.manage", "demo.load",
         "airline.view", "airline.manage", "airline.delete", "activity.team", "activity.all", "activity.manage"]
_VIEW = {"case.view", "found.view", "msg.view", "delivery.view", "report.view", "airline.view"}
ROLE_PERMS = {
    "Administrator": set(PERMS),
    "Supervisor": set(PERMS) - {"user.manage", "refdata.manage", "demo.load", "audit.view", "airline.manage", "airline.delete",
                                  "activity.all", "activity.manage"},
    "Baggage Agent": {"case.view", "case.create", "case.edit", "found.view", "found.create", "found.edit",
                      "match.run", "match.review", "event.add", "msg.view", "msg.send", "delivery.view",
                      "delivery.manage", "report.view", "airline.view"},
    "Station Agent": {"case.view", "case.create", "found.view", "found.create", "event.add", "msg.view",
                      "msg.send", "delivery.view", "airline.view"},
    "Auditor": _VIEW | {"audit.view", "export", "activity.all"},
}

AIRLINES = [
    ("MS", "EgyptAir", "Egypt"), ("SV", "Saudia", "Saudi Arabia"), ("EK", "Emirates", "UAE"),
    ("QR", "Qatar Airways", "Qatar"), ("TK", "Turkish Airlines", "Turkiye"), ("LH", "Lufthansa", "Germany"),
    ("BA", "British Airways", "United Kingdom"), ("AF", "Air France", "France"), ("KL", "KLM", "Netherlands"),
    ("EY", "Etihad Airways", "UAE"), ("RJ", "Royal Jordanian", "Jordan"), ("ME", "Middle East Airlines", "Lebanon"),
    ("GF", "Gulf Air", "Bahrain"), ("WY", "Oman Air", "Oman"), ("KU", "Kuwait Airways", "Kuwait"),
    ("XY", "flynas", "Saudi Arabia"), ("G9", "Air Arabia", "UAE"), ("AT", "Royal Air Maroc", "Morocco"),
    ("NE", "Nesma Airlines", "Egypt"), ("UA", "United Airlines", "United States"),
]
AIRPORTS = [
    ("CAI", "Cairo International", "Cairo", "Egypt"), ("HBE", "Borg El Arab", "Alexandria", "Egypt"),
    ("SSH", "Sharm El Sheikh International", "Sharm El Sheikh", "Egypt"), ("HRG", "Hurghada International", "Hurghada", "Egypt"),
    ("LXR", "Luxor International", "Luxor", "Egypt"), ("ASW", "Aswan International", "Aswan", "Egypt"),
    ("RUH", "King Khalid International", "Riyadh", "Saudi Arabia"), ("JED", "King Abdulaziz International", "Jeddah", "Saudi Arabia"),
    ("MED", "Prince Mohammad bin Abdulaziz", "Madinah", "Saudi Arabia"), ("DMM", "King Fahd International", "Dammam", "Saudi Arabia"),
    ("DXB", "Dubai International", "Dubai", "UAE"), ("AUH", "Zayed International", "Abu Dhabi", "UAE"),
    ("SHJ", "Sharjah International", "Sharjah", "UAE"), ("DOH", "Hamad International", "Doha", "Qatar"),
    ("KWI", "Kuwait International", "Kuwait City", "Kuwait"), ("BAH", "Bahrain International", "Manama", "Bahrain"),
    ("MCT", "Muscat International", "Muscat", "Oman"), ("AMM", "Queen Alia International", "Amman", "Jordan"),
    ("BEY", "Rafic Hariri International", "Beirut", "Lebanon"), ("BGW", "Baghdad International", "Baghdad", "Iraq"),
    ("IST", "Istanbul Airport", "Istanbul", "Turkiye"), ("LHR", "Heathrow", "London", "United Kingdom"),
    ("CDG", "Charles de Gaulle", "Paris", "France"), ("FRA", "Frankfurt Airport", "Frankfurt", "Germany"),
    ("AMS", "Schiphol", "Amsterdam", "Netherlands"), ("MXP", "Malpensa", "Milan", "Italy"),
    ("FCO", "Fiumicino", "Rome", "Italy"), ("MAD", "Barajas", "Madrid", "Spain"),
    ("JFK", "John F. Kennedy International", "New York", "United States"), ("CMN", "Mohammed V International", "Casablanca", "Morocco"),
    ("TUN", "Tunis-Carthage", "Tunis", "Tunisia"), ("ALG", "Houari Boumediene", "Algiers", "Algeria"),
]

# ======================================================================
# 2. DATABASE
# ======================================================================
SCHEMA = """
CREATE TABLE IF NOT EXISTS airlines(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  iata_code TEXT NOT NULL UNIQUE,
  name TEXT NOT NULL,
  country TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS airports(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  iata_code TEXT NOT NULL UNIQUE,
  name TEXT NOT NULL,
  city TEXT NOT NULL DEFAULT '',
  country TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS users(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  username TEXT NOT NULL UNIQUE COLLATE NOCASE,
  full_name TEXT NOT NULL,
  email TEXT NOT NULL DEFAULT '',
  role TEXT NOT NULL CHECK(role IN ('Administrator','Supervisor','Baggage Agent','Station Agent','Auditor')),
  station_id INTEGER REFERENCES airports(id) ON DELETE SET NULL,
  password_hash TEXT NOT NULL,
  is_active INTEGER NOT NULL DEFAULT 1,
  perms_json TEXT,
  created_at TEXT NOT NULL,
  last_login TEXT
);
CREATE TABLE IF NOT EXISTS flights(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  flight_number TEXT NOT NULL,
  flight_date TEXT NOT NULL,
  airline_id INTEGER REFERENCES airlines(id) ON DELETE SET NULL,
  origin_id INTEGER NOT NULL REFERENCES airports(id),
  destination_id INTEGER NOT NULL REFERENCES airports(id),
  transit TEXT NOT NULL DEFAULT '',
  UNIQUE(flight_number, flight_date, origin_id, destination_id)
);
CREATE TABLE IF NOT EXISTS passengers(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  full_name TEXT NOT NULL,
  phone TEXT NOT NULL DEFAULT '',
  email TEXT NOT NULL DEFAULT '',
  booking_ref TEXT NOT NULL DEFAULT '',
  ticket_number TEXT NOT NULL DEFAULT '',
  airline_id INTEGER REFERENCES airlines(id) ON DELETE SET NULL,
  created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS baggage_cases(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  case_ref TEXT NOT NULL UNIQUE,
  case_type TEXT NOT NULL CHECK(case_type IN ('MISSING','DELAYED','DAMAGED','FOUND')),
  status TEXT NOT NULL DEFAULT 'OPEN' CHECK(status IN ('OPEN','MATCHED','CONFIRMED','IN_TRANSIT','ARRIVED','DELIVERED','CLOSED')),
  priority TEXT NOT NULL DEFAULT 'NORMAL' CHECK(priority IN ('LOW','NORMAL','HIGH','URGENT')),
  passenger_id INTEGER REFERENCES passengers(id) ON DELETE SET NULL,
  flight_id INTEGER REFERENCES flights(id) ON DELETE SET NULL,
  station_id INTEGER NOT NULL REFERENCES airports(id),
  created_by INTEGER REFERENCES users(id) ON DELETE SET NULL,
  damage_description TEXT NOT NULL DEFAULT '',
  notes TEXT NOT NULL DEFAULT '',
  due_date TEXT,
  created_at TEXT NOT NULL,
  updated_at TEXT NOT NULL,
  closed_at TEXT
);
CREATE TABLE IF NOT EXISTS baggage_items(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  case_id INTEGER NOT NULL REFERENCES baggage_cases(id) ON DELETE CASCADE,
  tag_number TEXT NOT NULL DEFAULT '',
  color TEXT NOT NULL DEFAULT '',
  bag_type TEXT NOT NULL DEFAULT 'OTHER',
  size TEXT NOT NULL DEFAULT '',
  brand TEXT NOT NULL DEFAULT '',
  weight_kg REAL,
  description TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS found_baggage(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  found_ref TEXT NOT NULL UNIQUE,
  case_id INTEGER REFERENCES baggage_cases(id) ON DELETE CASCADE,
  tag_number TEXT NOT NULL DEFAULT '',
  color TEXT NOT NULL DEFAULT '',
  bag_type TEXT NOT NULL DEFAULT 'OTHER',
  size TEXT NOT NULL DEFAULT '',
  brand TEXT NOT NULL DEFAULT '',
  weight_kg REAL,
  description TEXT NOT NULL DEFAULT '',
  airline_id INTEGER REFERENCES airlines(id) ON DELETE SET NULL,
  airport_id INTEGER NOT NULL REFERENCES airports(id),
  flight_number TEXT NOT NULL DEFAULT '',
  flight_date TEXT,
  found_date TEXT NOT NULL,
  owner_hint TEXT NOT NULL DEFAULT '',
  storage_location TEXT NOT NULL DEFAULT '',
  status TEXT NOT NULL DEFAULT 'UNMATCHED' CHECK(status IN ('UNMATCHED','POTENTIAL','MATCHED','DELIVERED','CLOSED')),
  registered_by INTEGER REFERENCES users(id) ON DELETE SET NULL,
  created_at TEXT NOT NULL,
  updated_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS baggage_matches(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  case_id INTEGER NOT NULL REFERENCES baggage_cases(id) ON DELETE CASCADE,
  item_id INTEGER NOT NULL REFERENCES baggage_items(id) ON DELETE CASCADE,
  found_id INTEGER NOT NULL REFERENCES found_baggage(id) ON DELETE CASCADE,
  score INTEGER NOT NULL,
  reasons_json TEXT NOT NULL DEFAULT '[]',
  status TEXT NOT NULL DEFAULT 'PENDING' CHECK(status IN ('PENDING','CONFIRMED','REJECTED')),
  created_at TEXT NOT NULL,
  reviewed_by INTEGER REFERENCES users(id) ON DELETE SET NULL,
  reviewed_at TEXT,
  review_note TEXT NOT NULL DEFAULT '',
  UNIQUE(item_id, found_id)
);
CREATE TABLE IF NOT EXISTS baggage_events(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  case_id INTEGER NOT NULL REFERENCES baggage_cases(id) ON DELETE CASCADE,
  event_type TEXT NOT NULL,
  event_time TEXT NOT NULL,
  airport_id INTEGER REFERENCES airports(id) ON DELETE SET NULL,
  user_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
  status TEXT NOT NULL,
  details TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS station_messages(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  from_station_id INTEGER NOT NULL REFERENCES airports(id),
  to_station_id INTEGER NOT NULL REFERENCES airports(id),
  from_user_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
  subject TEXT NOT NULL,
  body TEXT NOT NULL,
  priority TEXT NOT NULL DEFAULT 'NORMAL' CHECK(priority IN ('LOW','NORMAL','HIGH','URGENT')),
  case_id INTEGER REFERENCES baggage_cases(id) ON DELETE SET NULL,
  parent_id INTEGER REFERENCES station_messages(id) ON DELETE SET NULL,
  created_at TEXT NOT NULL,
  read_at TEXT,
  ack_at TEXT,
  ack_by INTEGER REFERENCES users(id) ON DELETE SET NULL
);
CREATE TABLE IF NOT EXISTS delivery_orders(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  order_no TEXT NOT NULL UNIQUE,
  case_id INTEGER NOT NULL REFERENCES baggage_cases(id) ON DELETE CASCADE,
  recipient_name TEXT NOT NULL,
  address TEXT NOT NULL,
  phone TEXT NOT NULL,
  courier TEXT NOT NULL,
  courier_ref TEXT NOT NULL DEFAULT '',
  status TEXT NOT NULL DEFAULT 'PENDING' CHECK(status IN ('PENDING','OUT_FOR_DELIVERY','DELIVERED','FAILED','RETURNED','CANCELLED')),
  proof_type TEXT NOT NULL DEFAULT '',
  proof_note TEXT NOT NULL DEFAULT '',
  received_by TEXT NOT NULL DEFAULT '',
  signature TEXT NOT NULL DEFAULT '',
  delivered_at TEXT,
  created_by INTEGER REFERENCES users(id) ON DELETE SET NULL,
  created_at TEXT NOT NULL,
  updated_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS audit_logs(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  user_id INTEGER,
  username TEXT NOT NULL DEFAULT '',
  action TEXT NOT NULL,
  entity TEXT NOT NULL DEFAULT '',
  entity_id INTEGER,
  details TEXT NOT NULL DEFAULT '',
  ip TEXT NOT NULL DEFAULT '',
  created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT NOT NULL);

CREATE INDEX IF NOT EXISTS ix_cases_type ON baggage_cases(case_type);
CREATE INDEX IF NOT EXISTS ix_cases_status ON baggage_cases(status);
CREATE INDEX IF NOT EXISTS ix_cases_created ON baggage_cases(created_at);
CREATE INDEX IF NOT EXISTS ix_cases_station ON baggage_cases(station_id);
CREATE INDEX IF NOT EXISTS ix_cases_passenger ON baggage_cases(passenger_id);
CREATE INDEX IF NOT EXISTS ix_cases_flight ON baggage_cases(flight_id);
CREATE INDEX IF NOT EXISTS ix_items_case ON baggage_items(case_id);
CREATE INDEX IF NOT EXISTS ix_items_tag ON baggage_items(tag_number);
CREATE INDEX IF NOT EXISTS ix_found_tag ON found_baggage(tag_number);
CREATE INDEX IF NOT EXISTS ix_found_status ON found_baggage(status);
CREATE INDEX IF NOT EXISTS ix_found_case ON found_baggage(case_id);
CREATE INDEX IF NOT EXISTS ix_matches_case ON baggage_matches(case_id);
CREATE INDEX IF NOT EXISTS ix_matches_found ON baggage_matches(found_id);
CREATE INDEX IF NOT EXISTS ix_matches_status ON baggage_matches(status);
CREATE INDEX IF NOT EXISTS ix_events_case ON baggage_events(case_id, event_time);
CREATE INDEX IF NOT EXISTS ix_msgs_to ON station_messages(to_station_id, created_at);
CREATE INDEX IF NOT EXISTS ix_msgs_from ON station_messages(from_station_id, created_at);
CREATE INDEX IF NOT EXISTS ix_msgs_case ON station_messages(case_id);
CREATE INDEX IF NOT EXISTS ix_deliv_case ON delivery_orders(case_id);
CREATE INDEX IF NOT EXISTS ix_audit_created ON audit_logs(created_at);
CREATE INDEX IF NOT EXISTS ix_audit_action ON audit_logs(action);
CREATE INDEX IF NOT EXISTS ix_flights_no ON flights(flight_number, flight_date);
CREATE INDEX IF NOT EXISTS ix_pass_name ON passengers(full_name);
CREATE INDEX IF NOT EXISTS ix_pass_booking ON passengers(booking_ref);
"""

app = Flask(__name__)
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax",
                  MAX_CONTENT_LENGTH=2 * 1024 * 1024, JSON_AS_ASCII=False)
try:
    app.json.ensure_ascii = False
except Exception:
    pass


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def today():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


# ---- PostgreSQL (Supabase) support: enabled only when DATABASE_URL is set ----------------------
# DATABASE_URL (set by hand) or POSTGRES_URL (set by the Supabase <-> Vercel integration).
# The integration appends "supa=...", which libpq rejects, so it is removed.
DATABASE_URL = (os.environ.get("DATABASE_URL") or os.environ.get("POSTGRES_URL") or "").strip().strip("\"'")
DATABASE_URL = re.sub(r"([?&])supa=[^&]*&?", r"\1", DATABASE_URL).rstrip("?&")
USE_PG = bool(DATABASE_URL)
try:
    import psycopg
except ImportError:                                   # SQLite-only installs do not need it
    psycopg = None
DB_INTEGRITY = (sqlite3.IntegrityError,) + ((psycopg.errors.IntegrityError,) if psycopg else ())
DB_OPERATIONAL = (sqlite3.OperationalError,) + ((psycopg.OperationalError,) if psycopg else ())
DB_ERROR = (sqlite3.Error,) + ((psycopg.Error,) if psycopg else ())
PG_ID_TABLES = {"airlines", "airports", "users", "flights", "passengers", "baggage_cases", "baggage_items", "found_baggage",
                "baggage_matches", "baggage_events", "station_messages", "delivery_orders", "audit_logs", "work_sessions"}
PG_SCHEMA_VER = "2"


class PgRow(dict):
    """dict row that also supports row[0] like sqlite3.Row"""
    def __getitem__(self, k):
        return list(self.values())[k] if isinstance(k, int) else dict.__getitem__(self, k)


def _num(v):
    if isinstance(v, decimal.Decimal):
        return int(v) if v == v.to_integral_value() else float(v)
    return v


def _pg_rows(cursor):
    cols = [d.name for d in cursor.description] if cursor.description else []
    return lambda vals: PgRow((c, _num(v)) for c, v in zip(cols, vals))


def pg_sql(sql, has_params):
    """Translate the app's SQLite dialect to PostgreSQL."""
    s = sql.strip().rstrip(";")
    ignore = bool(re.match(r"INSERT\s+OR\s+IGNORE\s+INTO", s, re.I))
    if ignore:
        s = re.sub(r"INSERT\s+OR\s+IGNORE\s+INTO", "INSERT INTO", s, count=1, flags=re.I) + " ON CONFLICT DO NOTHING"
    if re.match(r"INSERT\s+OR\s+REPLACE\s+INTO\s+settings", s, re.I):
        s = re.sub(r"INSERT\s+OR\s+REPLACE\s+INTO", "INSERT INTO", s, count=1, flags=re.I) + \
            " ON CONFLICT (key) DO UPDATE SET value=EXCLUDED.value"
    s = re.sub(r"\bdatetime\(", "sqlite_datetime(", s)
    s = re.sub(r"(?<![\w.])date\(", "sqlite_date(", s)
    s = re.sub(r"\bgroup_concat\(", "string_agg(", s)
    s = s.replace(" LIKE ", " ILIKE ")
    if has_params:
        s = s.replace("%", "%%")
    return s.replace("?", "%s")


def pg_ddl(stmt):
    s = stmt.replace("INTEGER PRIMARY KEY AUTOINCREMENT", "SERIAL PRIMARY KEY")
    s = s.replace("TEXT NOT NULL UNIQUE COLLATE NOCASE", "CITEXT NOT NULL UNIQUE")
    return re.sub(r"\bREAL\b", "DOUBLE PRECISION", s)


class PgCursor:
    def __init__(self, cur, lastrowid=None):
        self._c, self.lastrowid = cur, lastrowid
    rowcount = property(lambda self: self._c.rowcount)
    def fetchone(self):
        return self._c.fetchone()
    def fetchall(self):
        return self._c.fetchall()
    def __iter__(self):
        return iter(self._c.fetchall())


class _NoRows:
    rowcount = 0
    def fetchone(self): return None
    def fetchall(self): return []


class PgConn:
    def __init__(self):
        if psycopg is None:
            raise RuntimeError("DATABASE_URL is set but psycopg is not installed (pip install 'psycopg[binary]')")
        self.raw = psycopg.connect(DATABASE_URL, autocommit=True, prepare_threshold=None, row_factory=_pg_rows)

    in_transaction = property(lambda self: self.raw.info.transaction_status != psycopg.pq.TransactionStatus.IDLE)

    def execute(self, sql, params=()):
        up = sql.strip().upper().rstrip(";")
        if up.startswith("PRAGMA"):
            return PgCursor(_NoRows())
        if up in ("BEGIN", "BEGIN IMMEDIATE"):
            return PgCursor(self.raw.execute("BEGIN"))
        if up in ("COMMIT", "ROLLBACK"):
            return PgCursor(self.raw.execute(up))
        params = tuple(int(x) if isinstance(x, bool) else x for x in (params or ()))
        t = pg_sql(sql, bool(params))
        m = re.match(r"\s*INSERT\s+INTO\s+(\w+)", t, re.I)
        ret = bool(m and m.group(1).lower() in PG_ID_TABLES and "ON CONFLICT" not in t.upper() and "RETURNING" not in t.upper())
        cur = self.raw.execute(t + (" RETURNING id" if ret else ""), params or None)
        last = None
        if ret:
            row = cur.fetchone()
            last = row["id"] if row else None
        return PgCursor(cur, last)

    def executemany(self, sql, seq):
        with self.raw.cursor() as cur:
            cur.executemany(pg_sql(sql, True), [tuple(r) for r in seq])

    def executescript(self, script):
        for st in script.split(";"):
            if st.strip():
                self.raw.execute(pg_ddl(st))

    def close(self):
        self.raw.close()


PG_FUNCS = [
    "CREATE EXTENSION IF NOT EXISTS citext",
    """CREATE OR REPLACE FUNCTION julianday(t text) RETURNS double precision LANGUAGE sql IMMUTABLE AS
       $$ SELECT extract(epoch FROM t::timestamp) / 86400.0 + 2440587.5 $$""",
    """CREATE OR REPLACE FUNCTION sqlite_datetime(t text, m text DEFAULT NULL) RETURNS text LANGUAGE plpgsql AS $$
       DECLARE b timestamp; mm text[];
       BEGIN
         IF t IS NULL THEN RETURN NULL; END IF;
         IF lower(t) = 'now' THEN b := now() AT TIME ZONE 'utc'; ELSE b := t::timestamp; END IF;
         IF m IS NOT NULL THEN
           mm := regexp_match(trim(m), '^([+-]?[0-9]+)[[:space:]]*(second|minute|hour|day)s?$');
           IF mm IS NOT NULL THEN b := b + (mm[1] || ' ' || mm[2])::interval; END IF;
         END IF;
         RETURN to_char(b, 'YYYY-MM-DD HH24:MI:SS');
       END $$""",
    """CREATE OR REPLACE FUNCTION sqlite_date(t text, m text DEFAULT NULL) RETURNS text LANGUAGE sql AS
       $$ SELECT substr(sqlite_datetime(t, m), 1, 10) $$""",
    """CREATE OR REPLACE FUNCTION audit_guard() RETURNS trigger LANGUAGE plpgsql AS $$
       BEGIN
         IF TG_OP = 'UPDATE' THEN RAISE EXCEPTION 'audit log is append-only'; END IF;
         IF COALESCE((SELECT value FROM settings WHERE key = 'audit_purge'), '0') <> '1' THEN
           RAISE EXCEPTION 'audit log is append-only'; END IF;
         RETURN OLD;
       END $$""",
]


def pg_ready(c):
    ok = c.execute("SELECT 1 FROM information_schema.tables WHERE table_schema=current_schema() AND table_name='settings'").fetchone()
    if not ok:
        return False
    v = c.execute("SELECT value FROM settings WHERE key='schema_ver'").fetchone()
    k = c.execute("SELECT value FROM settings WHERE key='secret_key'").fetchone()
    return bool(v and k and v[0] == PG_SCHEMA_VER)


def raw_connect():
    if USE_PG:
        return PgConn()
    c = sqlite3.connect(DB_PATH, timeout=20, isolation_level=None)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA foreign_keys=ON")
    return c


def gen_password(n=12):
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnpqrstuvwxyz23456789"
    while True:
        pw = "".join(secrets.choice(alphabet) for _ in range(n))
        if re.search("[a-z]", pw) and re.search("[A-Z]", pw) and re.search("[0-9]", pw):
            return pw


def hash_pw(pw):
    return generate_password_hash(pw, method=PBKDF2_METHOD)


WORK_SQL = """
CREATE TABLE IF NOT EXISTS work_sessions(
  id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, username TEXT NOT NULL DEFAULT '',
  station TEXT NOT NULL DEFAULT '', started_at TEXT NOT NULL, last_activity_at TEXT NOT NULL, ended_at TEXT, end_reason TEXT,
  active_seconds INTEGER NOT NULL DEFAULT 0, idle_seconds INTEGER NOT NULL DEFAULT 0, ops INTEGER NOT NULL DEFAULT 0);
CREATE INDEX IF NOT EXISTS ix_ws_user ON work_sessions(user_id, started_at);
CREATE INDEX IF NOT EXISTS ix_audit_user ON audit_logs(user_id, created_at);
CREATE TRIGGER IF NOT EXISTS audit_no_update BEFORE UPDATE ON audit_logs
  BEGIN SELECT RAISE(ABORT, 'audit log is append-only'); END;
CREATE TRIGGER IF NOT EXISTS audit_no_delete BEFORE DELETE ON audit_logs
  WHEN COALESCE((SELECT value FROM settings WHERE key='audit_purge'),'0')<>'1'
  BEGIN SELECT RAISE(ABORT, 'audit log is append-only'); END;
"""


def migrate(c):
    """Additive, idempotent upgrades: airline management fields, richer audit trail, work sessions."""
    for tbl, cols in (
        ("airlines", (("phone", "TEXT NOT NULL DEFAULT ''"), ("email", "TEXT NOT NULL DEFAULT ''"),
                      ("status", "TEXT NOT NULL DEFAULT 'ACTIVE'"), ("created_at", "TEXT"), ("created_by", "INTEGER"),
                      ("created_by_name", "TEXT NOT NULL DEFAULT ''"), ("updated_at", "TEXT"))),
        ("audit_logs", (("station", "TEXT NOT NULL DEFAULT ''"), ("section", "TEXT NOT NULL DEFAULT ''"),
                        ("role", "TEXT NOT NULL DEFAULT ''"), ("result", "TEXT NOT NULL DEFAULT 'OK'"),
                        ("old_value", "TEXT"), ("new_value", "TEXT"), ("prev_hash", "TEXT NOT NULL DEFAULT ''"),
                        ("row_hash", "TEXT NOT NULL DEFAULT ''")))):
        if USE_PG:
            have = {r["column_name"] for r in c.execute("SELECT column_name FROM information_schema.columns "
                                                         "WHERE table_schema=current_schema() AND table_name=?", (tbl,)).fetchall()}
        else:
            have = {r[1] for r in c.execute("PRAGMA table_info(%s)" % tbl)}
        for name, ddl in cols:
            if name not in have:
                c.execute("ALTER TABLE %s ADD COLUMN %s %s" % (tbl, name, ddl))
    if USE_PG:
        c.executescript(WORK_SQL.split("CREATE TRIGGER")[0].replace("AUTOINCREMENT", "AUTOINCREMENT"))
        c.execute("DROP TRIGGER IF EXISTS audit_guard_trg ON audit_logs")
        c.execute("CREATE TRIGGER audit_guard_trg BEFORE UPDATE OR DELETE ON audit_logs FOR EACH ROW EXECUTE FUNCTION audit_guard()")
        for t in sorted(PG_ID_TABLES | {"settings"}):            # keep Supabase's public REST API closed: RLS on, no policies
            c.execute("ALTER TABLE %s ENABLE ROW LEVEL SECURITY" % t)
    else:
        c.executescript(WORK_SQL)


def init_db():
    """Create the database, all tables, reference data and the signing key."""
    c = raw_connect()
    try:
        if USE_PG:
            if pg_ready(c):                      # fast path for serverless cold starts
                app.secret_key = c.execute("SELECT value FROM settings WHERE key='secret_key'").fetchone()[0]
                return
            for fn in PG_FUNCS:
                c.raw.execute(fn)      # untranslated: pg_sql() would turn the regex '?' into placeholders
        c.executescript(SCHEMA)
        migrate(c)
        c.execute("BEGIN")
        c.executemany("INSERT OR IGNORE INTO airlines(iata_code,name,country) VALUES(?,?,?)", AIRLINES)
        c.executemany("INSERT OR IGNORE INTO airports(iata_code,name,city,country) VALUES(?,?,?,?)", AIRPORTS)
        c.execute("UPDATE airlines SET created_at=COALESCE(created_at, ?), created_by_name=CASE WHEN created_by_name='' THEN 'System' ELSE created_by_name END", (now(),))
        row = c.execute("SELECT value FROM settings WHERE key='secret_key'").fetchone()
        if row:
            key = row[0]
        else:
            key = secrets.token_hex(32)
            c.execute("INSERT INTO settings(key,value) VALUES('secret_key',?)", (key,))
        if USE_PG:
            c.execute("INSERT INTO settings(key,value) VALUES('schema_ver',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                      (PG_SCHEMA_VER,))
        c.execute("COMMIT")
        app.secret_key = key
    finally:
        c.close()


def ensure_admin(reset=False):
    """First run only: create the Administrator. Returns the password if one was set."""
    c = raw_connect()
    try:
        total = c.execute("SELECT COUNT(*) FROM users").fetchone()[0]
        if total and not reset:
            return None
        pw = os.environ.get("AEROTRACE_ADMIN_PASSWORD") or gen_password()
        row = c.execute("SELECT id FROM users WHERE username='admin'").fetchone()
        if row:
            c.execute("UPDATE users SET password_hash=?, is_active=1, role='Administrator' WHERE id=?",
                      (hash_pw(pw), row[0]))
        else:
            c.execute("INSERT INTO users(username,full_name,email,role,password_hash,created_at) "
                      "VALUES('admin','System Administrator','','Administrator',?,?)", (hash_pw(pw), now()))
        return pw
    finally:
        c.close()


def get_db():
    if "db" not in g:
        g.db = raw_connect()
    return g.db


@app.teardown_appcontext
def close_db(_exc):
    c = g.pop("db", None)
    if c is not None:
        c.close()


@contextmanager
def tx():
    """Explicit transaction: commit on success, rollback on any error."""
    c = get_db()
    c.execute("BEGIN IMMEDIATE")
    try:
        yield c
        c.execute("COMMIT")
    except BaseException:
        try:
            c.execute("ROLLBACK")
        except DB_ERROR:
            pass
        raise


def q(sql, a=()):
    return [dict(r) for r in get_db().execute(sql, a).fetchall()]


def q1(sql, a=()):
    r = get_db().execute(sql, a).fetchone()
    return dict(r) if r else None


def ex(sql, a=()):
    return get_db().execute(sql, a)


# ======================================================================
# 3. REQUEST PLUMBING: errors, auth, permissions, audit, validation
# ======================================================================
class ApiError(Exception):
    def __init__(self, en, ar=None, status=400, field=None):
        super().__init__(en)
        self.en, self.ar, self.status, self.field = en, ar or en, status, field


def jerr(en, ar=None, status=400, field=None):
    return jsonify(error={"en": en, "ar": ar or en, "field": field}), status


def body():
    d = request.get_json(silent=True)
    if not isinstance(d, dict):
        raise ApiError("Invalid or missing JSON body", "جسم الطلب غير صالح")
    return d


def client_ip():
    return (request.remote_addr or "") if has_request_context() else "cli"


def current_user():
    if hasattr(g, "_cu"):
        return g._cu
    u = None
    uid = session.get("uid")
    if uid:
        t = time.time()
        if t - session.get("ts", 0) > IDLE_MINUTES * 60 or t - session.get("t0", 0) > SESSION_HOURS * 3600:
            session.clear()
        else:
            u = q1("SELECT u.*, a.iata_code AS station_code FROM users u "
                   "LEFT JOIN airports a ON a.id=u.station_id WHERE u.id=? AND u.is_active=1", (uid,))
            if u:
                if request.endpoint != "api_notifications":   # background polling must not keep sessions alive
                    session["ts"] = t
            else:
                session.clear()
    g._cu = u
    return u


def user_perms(u):
    if u["role"] == "Administrator":
        return set(PERMS)
    if u.get("perms_json"):
        try:
            return set(json.loads(u["perms_json"])) & set(PERMS)
        except (ValueError, TypeError):
            pass
    return set(ROLE_PERMS.get(u["role"], ()))


def has_perm(u, p):
    return bool(u) and p in user_perms(u)


def need_perm(p):
    if not has_perm(current_user(), p):
        raise ApiError("Permission denied", "ليست لديك صلاحية لهذا الإجراء", 403)


def csrf_ok():
    return hmac.compare_digest(request.headers.get("X-CSRF-Token", ""), session.get("csrf", "") or "-")


def api(rule, methods=("GET",), perm=None, public=False):
    """Route decorator: authentication, permission, CSRF and uniform JSON errors."""
    def deco(fn):
        @functools.wraps(fn)
        def wrapper(*a, **kw):
            try:
                if not public:
                    u = current_user()
                    if not u:
                        return jerr("Authentication required", "يجب تسجيل الدخول", 401)
                    if perm and not has_perm(u, perm):
                        log_fail("Permission denied")
                        return jerr("Permission denied", "ليست لديك صلاحية لهذا الإجراء", 403)
                    if request.method not in ("GET", "HEAD") and not csrf_ok():
                        return jerr("Invalid CSRF token - reload the page", "رمز الحماية غير صالح - أعد تحميل الصفحة", 403)
                    touch_activity(u)
                return fn(*a, **kw)
            except ApiError as e:
                log_fail(e.en)
                return jerr(e.en, e.ar, e.status, e.field)
            except DB_INTEGRITY as e:
                app.logger.warning("integrity error: %s", e)
                return jerr("Conflict: the record already exists or is in use", "تعارض: السجل موجود مسبقًا أو مستخدم", 409)
            except DB_OPERATIONAL as e:
                app.logger.exception("database error")
                return jerr("Database busy or unavailable, try again", "قاعدة البيانات مشغولة، حاول مجددًا", 503)
            except Exception:
                app.logger.exception("unhandled error")
                return jerr("Internal error", "خطأ داخلي في النظام", 500)
        app.add_url_rule(rule, endpoint=fn.__name__, view_func=wrapper, methods=list(methods))
        return wrapper
    return deco


SECTIONS = {"case": "cases", "found": "found bags", "match": "matching", "delivery": "deliveries", "user": "users",
            "airline": "airlines", "airport": "reference data", "message": "messages", "system": "system"}


def audit_hash(r):
    parts = [r.get("prev_hash") or "", r.get("user_id"), r.get("username"), r.get("action"), r.get("entity"), r.get("entity_id"),
             r.get("details"), r.get("ip"), r.get("created_at"), r.get("station"), r.get("section"), r.get("role"),
             r.get("result"), r.get("old_value") or "", r.get("new_value") or ""]
    return hashlib.sha256("|".join("" if x is None else str(x) for x in parts).encode("utf-8")).hexdigest()


def audit(action, entity="", entity_id=None, details="", user=None, old=None, new=None, result="OK", section=None):
    """Append-only, hash-chained audit record (who / what / where / when / result / before-after)."""
    u = user or (current_user() if has_request_context() else None)
    c = get_db()
    own = not c.in_transaction
    if own:
        c.execute("BEGIN IMMEDIATE")
    try:
        if USE_PG:
            c.execute("SELECT pg_advisory_xact_lock(424242)")
        prev = c.execute("SELECT row_hash FROM audit_logs ORDER BY id DESC LIMIT 1").fetchone()
        row = {"prev_hash": prev[0] if prev else "", "user_id": u["id"] if u and u.get("id") else None,
               "username": u["username"] if u else "-", "action": action, "entity": entity, "entity_id": entity_id,
               "details": str(details)[:1500], "ip": client_ip(), "created_at": now(),
               "station": (u.get("station_code") or "") if u else "",
               "section": section or SECTIONS.get(entity) or entity or ("auth" if action.startswith("LOGIN") or action == "LOGOUT" else "system"),
               "role": u.get("role", "") if u else "", "result": result,
               "old_value": json.dumps(redact(old), ensure_ascii=False, sort_keys=True, default=str) if old else None,
               "new_value": json.dumps(redact(new), ensure_ascii=False, sort_keys=True, default=str) if new else None}
        row["row_hash"] = audit_hash(row)
        cols = list(row)
        c.execute("INSERT INTO audit_logs(%s) VALUES(%s)" % (",".join(cols), ",".join("?" * len(cols))), [row[k] for k in cols])
        if row["user_id"] and result == "OK" and has_request_context() and session.get("wsid") and action not in ("LOGIN", "LOGOUT"):
            c.execute("UPDATE work_sessions SET ops=ops+1 WHERE id=?", (session["wsid"],))
    except BaseException:
        if own:
            c.execute("ROLLBACK")
        raise
    else:
        if own:
            c.execute("COMMIT")


@app.after_request
def secure_headers(resp):
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "DENY"
    resp.headers["Referrer-Policy"] = "no-referrer"
    resp.headers["Content-Security-Policy"] = ("default-src 'self'; img-src 'self' data:; style-src 'self' 'unsafe-inline'; "
                                               "script-src 'self' 'unsafe-inline'; frame-ancestors 'none'")
    if request.path.startswith(("/api/", "/export/", "/print/")) or request.path == "/":
        resp.headers["Cache-Control"] = "no-store"
    return resp


# ---- validation helpers -------------------------------------------------
RE_EMAIL = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]{2,}$")
RE_PHONE = re.compile(r"^\+?[0-9][0-9 ()\-]{5,19}$")
RE_PNR = re.compile(r"^[A-Z0-9]{5,8}$")
RE_TICKET = re.compile(r"^[0-9]{10,14}$")
RE_FLIGHT = re.compile(r"^[A-Z0-9]{2}[0-9]{1,4}[A-Z]?$")
RE_TAG = re.compile(r"^[A-Z0-9]{6,12}$")
RE_IATA3 = re.compile(r"^[A-Z]{3}$")
RE_IATA2 = re.compile(r"^[A-Z0-9]{2}$")
RE_USER = re.compile(r"^[A-Za-z0-9._-]{3,30}$")


def s(v, n=200):
    """Single-line trimmed string."""
    return re.sub(r"\s+", " ", str(v)).strip()[:n] if v is not None else ""


def txt(v, n=1000):
    """Multi-line trimmed string."""
    return str(v).strip()[:n] if v is not None else ""


def num(v, field, lo, hi, en, ar):
    if v in (None, ""):
        return None
    try:
        x = float(v)
    except (TypeError, ValueError):
        raise ApiError(en, ar, field=field)
    if not lo <= x <= hi:
        raise ApiError(en, ar, field=field)
    return round(x, 1)


def pdate(v, field, required=True, future_ok=False):
    v = s(v, 10)
    if not v:
        if required:
            raise ApiError("Date is required", "التاريخ مطلوب", field=field)
        return None
    try:
        d = datetime.strptime(v, "%Y-%m-%d").date()
    except ValueError:
        raise ApiError("Invalid date (use YYYY-MM-DD)", "تاريخ غير صالح", field=field)
    if d.year < 2000:
        raise ApiError("Date is too old", "التاريخ قديم جدًا", field=field)
    if not future_ok and d > datetime.now(timezone.utc).date() + timedelta(days=1):
        raise ApiError("Date cannot be in the future", "لا يمكن أن يكون التاريخ في المستقبل", field=field)
    return d.isoformat()


def airport_id(code, field, required=True):
    code = s(code, 3).upper()
    if not code:
        if required:
            raise ApiError("Airport code is required", "رمز المطار مطلوب", field=field)
        return None
    row = q1("SELECT id FROM airports WHERE iata_code=?", (code,)) if RE_IATA3.match(code) else None
    if not row:
        raise ApiError("Unknown airport code: " + code, "رمز مطار غير معروف: " + code, field=field)
    return row["id"]


def airline_id(code, field, required=True):
    code = s(code, 2).upper()
    if not code:
        if required:
            raise ApiError("Airline is required", "شركة الطيران مطلوبة", field=field)
        return None
    row = q1("SELECT id, status FROM airlines WHERE iata_code=?", (code,))
    if row and row["status"] == "SUSPENDED" and row["id"] != getattr(g, "_keep_airline", None):
        raise ApiError("Airline is suspended: " + code, "شركة الطيران موقوفة: " + code, field=field)
    if not row:
        raise ApiError("Unknown airline: " + code, "شركة طيران غير معروفة: " + code, field=field)
    return row["id"]


def one_of(v, allowed, field, default=None):
    v = s(v, 40).upper()
    if not v and default is not None:
        return default
    if v not in allowed:
        raise ApiError("Invalid value for " + field, "قيمة غير صالحة: " + field, field=field)
    return v


def lk(v):
    return "%" + str(v).replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_") + "%"


def like(col):
    return col + " LIKE ? ESCAPE '\\'"


def page_args(default=25):
    try:
        page = max(1, int(request.args.get("page", 1)))
    except ValueError:
        page = 1
    try:
        per = int(request.args.get("per_page", default))
    except ValueError:
        per = default
    return page, (per if per in (10, 25, 50, 100) else default)


def order_clause(allowed, default, tie):
    key = request.args.get("sort", default)
    col = allowed.get(key) or allowed[default]
    d = "ASC" if request.args.get("dir", "desc").lower() == "asc" else "DESC"
    return "%s %s, %s" % (col, d, tie)


def paged(frm, where, params, select, order):
    page, per = page_args()
    total = q1("SELECT COUNT(*) n " + frm + where, params)["n"]
    pages = max(1, -(-total // per))
    page = min(page, pages)
    rows = q("SELECT " + select + " " + frm + where + " ORDER BY " + order + " LIMIT ? OFFSET ?",
             list(params) + [per, (page - 1) * per])
    return {"rows": rows, "total": total, "page": page, "pages": pages, "per_page": per}


# ======================================================================
# 4. BUSINESS LOGIC: cases, found bags, events
# ======================================================================
def station_for(u, payload_code, field="station"):
    """Agents are locked to their own station; other roles may choose one."""
    if u.get("station_id") and u["role"] in ("Baggage Agent", "Station Agent"):
        return u["station_id"]
    code = s(payload_code, 3).upper() or (u.get("station_code") or "")
    if not code:
        raise ApiError("Station is required", "المحطة مطلوبة", field=field)
    return airport_id(code, field)


def clean_items(items):
    if not isinstance(items, list) or not items:
        raise ApiError("Add at least one bag", "أضف حقيبة واحدة على الأقل", field="tag_number")
    if len(items) > 10:
        raise ApiError("A report can hold at most 10 bags", "الحد الأقصى 10 حقائب في البلاغ")
    out = []
    for it in items:
        if not isinstance(it, dict):
            raise ApiError("Invalid bag data", "بيانات الحقيبة غير صالحة")
        tag = re.sub(r"[\s-]", "", s(it.get("tag_number"), 20)).upper()
        if tag and not RE_TAG.match(tag):
            raise ApiError("Baggage tag must be 6-12 letters/digits", "رقم بطاقة الحقيبة يجب أن يكون 6-12 حرفًا/رقمًا", field="tag_number")
        d = {"id": it.get("id"), "tag_number": tag, "color": s(it.get("color"), 40),
             "bag_type": one_of(it.get("bag_type"), BAG_TYPES, "bag_type", "OTHER"),
             "size": s(it.get("size"), 10).upper(), "brand": s(it.get("brand"), 40),
             "weight_kg": num(it.get("weight_kg"), "weight_kg", 0.1, 80, "Weight must be between 0.1 and 80 kg", "الوزن بين 0.1 و 80 كجم"),
             "description": txt(it.get("description"), 500)}
        if d["size"] and d["size"] not in BAG_SIZES:
            raise ApiError("Invalid bag size", "حجم الحقيبة غير صالح", field="size")
        if not (d["tag_number"] or d["color"] or d["brand"] or d["description"]):
            raise ApiError("Describe each bag (tag, colour, brand or description)", "صف كل حقيبة (البطاقة أو اللون أو العلامة أو الوصف)", field="color")
        out.append(d)
    return out


def clean_case(p, u):
    ctype = one_of(p.get("case_type"), ("MISSING", "DELAYED", "DAMAGED"), "case_type")
    pa = p.get("passenger") if isinstance(p.get("passenger"), dict) else {}
    fl = p.get("flight") if isinstance(p.get("flight"), dict) else {}
    name = s(pa.get("full_name"), 120)
    if len(name) < 2:
        raise ApiError("Passenger name is required", "اسم الراكب مطلوب", field="full_name")
    phone, email = s(pa.get("phone"), 25), s(pa.get("email"), 120)
    if not phone and not email:
        raise ApiError("A phone number or e-mail is required", "رقم الهاتف أو البريد الإلكتروني مطلوب", field="phone")
    if phone and not RE_PHONE.match(phone):
        raise ApiError("Invalid phone number", "رقم هاتف غير صالح", field="phone")
    if email and not RE_EMAIL.match(email):
        raise ApiError("Invalid e-mail address", "بريد إلكتروني غير صالح", field="email")
    pnr = re.sub(r"\s", "", s(pa.get("booking_ref"), 12)).upper()
    if pnr and not RE_PNR.match(pnr):
        raise ApiError("Booking reference must be 5-8 letters/digits", "رقم الحجز يجب أن يكون 5-8 أحرف/أرقام", field="booking_ref")
    ticket = re.sub(r"[\s-]", "", s(pa.get("ticket_number"), 20))
    if ticket and not RE_TICKET.match(ticket):
        raise ApiError("Ticket number must be 10-14 digits", "رقم التذكرة يجب أن يكون 10-14 رقمًا", field="ticket_number")
    fno = re.sub(r"\s", "", s(fl.get("flight_number"), 8)).upper()
    if not RE_FLIGHT.match(fno):
        raise ApiError("Invalid flight number (e.g. MS777)", "رقم الرحلة غير صالح (مثال MS777)", field="flight_number")
    origin = airport_id(fl.get("origin"), "origin")
    dest = airport_id(fl.get("destination"), "destination")
    if origin == dest:
        raise ApiError("Departure and arrival airports must differ", "مطار المغادرة والوصول يجب أن يختلفا", field="destination")
    transit = []
    for code in re.split(r"[,\s;/]+", s(fl.get("transit"), 40).upper()):
        if code:
            airport_id(code, "transit")
            if code not in transit:
                transit.append(code)
    if len(transit) > 4:
        raise ApiError("At most 4 transit stations", "الحد الأقصى 4 محطات ترانزيت", field="transit")
    if ctype == "DAMAGED" and len(txt(p.get("damage_description"), 500)) < 3:
        raise ApiError("Describe the damage", "صف الضرر", field="damage_description")
    return {"type": ctype, "priority": one_of(p.get("priority"), PRIORITIES, "priority", "NORMAL"),
            "station_id": station_for(u, p.get("station")),
            "passenger": {"full_name": name, "phone": phone, "email": email, "booking_ref": pnr, "ticket_number": ticket,
                          "airline_id": airline_id(pa.get("airline"), "airline")},
            "flight": {"flight_number": fno, "flight_date": pdate(fl.get("flight_date"), "flight_date"),
                       "origin_id": origin, "destination_id": dest, "transit": ",".join(transit)},
            "items": clean_items(p.get("items")), "damage": txt(p.get("damage_description"), 500),
            "notes": txt(p.get("notes"), 1000)}


def get_or_create_flight(f, airline):
    row = q1("SELECT id FROM flights WHERE flight_number=? AND flight_date=? AND origin_id=? AND destination_id=?",
             (f["flight_number"], f["flight_date"], f["origin_id"], f["destination_id"]))
    if row:
        ex("UPDATE flights SET airline_id=?, transit=? WHERE id=?", (airline, f["transit"], row["id"]))
        return row["id"]
    return ex("INSERT INTO flights(flight_number,flight_date,airline_id,origin_id,destination_id,transit) VALUES(?,?,?,?,?,?)",
              (f["flight_number"], f["flight_date"], airline, f["origin_id"], f["destination_id"], f["transit"])).lastrowid


def due_for(ctype):
    return (datetime.now(timezone.utc) + timedelta(days=OVERDUE_DAYS[ctype])).strftime("%Y-%m-%d")


def code_of(table, rid):
    row = q1("SELECT iata_code c FROM %s WHERE id=?" % table, (rid,)) if rid else None
    return row["c"] if row else ""


def add_event(case_id, etype, apt_id, new_status=None, details="", user=None):
    u = user or current_user()
    cur = q1("SELECT status FROM baggage_cases WHERE id=?", (case_id,))["status"]
    status = new_status or cur
    ex("INSERT INTO baggage_events(case_id,event_type,event_time,airport_id,user_id,status,details) VALUES(?,?,?,?,?,?,?)",
       (case_id, etype, now(), apt_id, u["id"] if u else None, status, details[:500]))
    if new_status:
        ex("UPDATE baggage_cases SET status=?, updated_at=?, closed_at=? WHERE id=?",
           (new_status, now(), now() if new_status == "CLOSED" else None, case_id))
    else:
        ex("UPDATE baggage_cases SET updated_at=? WHERE id=?", (now(), case_id))


def insert_items(case_id, items):
    for it in items:
        ex("INSERT INTO baggage_items(case_id,tag_number,color,bag_type,size,brand,weight_kg,description) VALUES(?,?,?,?,?,?,?,?)",
           (case_id, it["tag_number"], it["color"], it["bag_type"], it["size"], it["brand"], it["weight_kg"], it["description"]))


def create_case(c, u):
    pa = c["passenger"]
    pid = ex("INSERT INTO passengers(full_name,phone,email,booking_ref,ticket_number,airline_id,created_at) VALUES(?,?,?,?,?,?,?)",
             (pa["full_name"], pa["phone"], pa["email"], pa["booking_ref"], pa["ticket_number"], pa["airline_id"], now())).lastrowid
    fid = get_or_create_flight(c["flight"], pa["airline_id"])
    cid = ex("INSERT INTO baggage_cases(case_ref,case_type,status,priority,passenger_id,flight_id,station_id,created_by,"
             "damage_description,notes,due_date,created_at,updated_at) VALUES(?,?,'OPEN',?,?,?,?,?,?,?,?,?,?)",
             ("TMP" + secrets.token_hex(6), c["type"], c["priority"], pid, fid, c["station_id"], u["id"], c["damage"],
              c["notes"], due_for(c["type"]), now(), now())).lastrowid
    ref = "%s%s%05d" % (code_of("airports", c["station_id"]), code_of("airlines", pa["airline_id"]), cid)
    ex("UPDATE baggage_cases SET case_ref=? WHERE id=?", (ref, cid))
    insert_items(cid, c["items"])
    add_event(cid, "REPORTED", c["station_id"], "OPEN", "%s report filed" % c["type"].title(), u)
    audit("CASE_CREATE", "case", cid, "%s %s" % (ref, c["type"]), u)
    return cid, ref


def clean_found(p, u):
    items = clean_items([p])
    it = items[0]
    fno = re.sub(r"\s", "", s(p.get("flight_number"), 8)).upper()
    if fno and not RE_FLIGHT.match(fno):
        raise ApiError("Invalid flight number (e.g. MS777)", "رقم الرحلة غير صالح (مثال MS777)", field="flight_number")
    owner = s(p.get("owner_hint"), 100)
    if not (it["tag_number"] or it["color"] or it["brand"] or it["description"] or owner):
        raise ApiError("Describe the bag", "صف الحقيبة", field="color")
    it.update({"airline_id": airline_id(p.get("airline"), "airline", False),
               "airport_id": station_for(u, p.get("airport"), "airport"),
               "flight_number": fno, "flight_date": pdate(p.get("flight_date"), "flight_date", False),
               "found_date": pdate(p.get("found_date") or today(), "found_date"),
               "owner_hint": owner, "storage_location": s(p.get("storage_location"), 80),
               "notes": txt(p.get("notes"), 500)})
    return it


def create_found(f, u):
    cid = ex("INSERT INTO baggage_cases(case_ref,case_type,status,priority,station_id,created_by,notes,due_date,created_at,updated_at) "
             "VALUES(?,'FOUND','OPEN','NORMAL',?,?,?,?,?,?)",
             ("TMP" + secrets.token_hex(6), f["airport_id"], u["id"], f["notes"], due_for("FOUND"), now(), now())).lastrowid
    ref = "%sFND%05d" % (code_of("airports", f["airport_id"]), cid)
    ex("UPDATE baggage_cases SET case_ref=? WHERE id=?", (ref, cid))
    fid = ex("INSERT INTO found_baggage(found_ref,case_id,tag_number,color,bag_type,size,brand,weight_kg,description,airline_id,"
             "airport_id,flight_number,flight_date,found_date,owner_hint,storage_location,status,registered_by,created_at,updated_at) "
             "VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?, 'UNMATCHED',?,?,?)",
             (ref, cid, f["tag_number"], f["color"], f["bag_type"], f["size"], f["brand"], f["weight_kg"], f["description"],
              f["airline_id"], f["airport_id"], f["flight_number"], f["flight_date"], f["found_date"], f["owner_hint"],
              f["storage_location"], u["id"], now(), now())).lastrowid
    add_event(cid, "REPORTED", f["airport_id"], "OPEN", "Found-bag report registered", u)
    add_event(cid, "FOUND", f["airport_id"], None, "Bag located at %s%s" % (code_of("airports", f["airport_id"]),
              (" - " + f["storage_location"]) if f["storage_location"] else ""), u)
    audit("FOUND_CREATE", "found", fid, ref, u)
    return cid, fid, ref


# ======================================================================
# 5. MATCHING ENGINE
# ======================================================================
W = {"tag": 50, "color": 10, "type": 8, "brand": 8, "desc": 10, "airline": 6, "airport": 5, "date": 3}


def norm_text(v):
    v = unicodedata.normalize("NFKD", str(v or "")).lower()
    v = "".join(ch for ch in v if not unicodedata.combining(ch))
    v = v.replace("\u0649", "\u064a").replace("\u0629", "\u0647").replace("\u0640", "")
    return re.sub(r"[^0-9a-z\u0600-\u06ff]+", " ", v).strip()


_COLOR_SRC = {
    "black": "black blk \u0623\u0633\u0648\u062f", "white": "white \u0623\u0628\u064a\u0636", "red": "red \u0623\u062d\u0645\u0631",
    "blue": "blue \u0623\u0632\u0631\u0642", "navy": "navy \u0643\u062d\u0644\u064a", "green": "green \u0623\u062e\u0636\u0631",
    "grey": "grey gray \u0631\u0645\u0627\u062f\u064a", "silver": "silver \u0641\u0636\u064a", "brown": "brown \u0628\u0646\u064a",
    "beige": "beige khaki \u0628\u064a\u062c \u0643\u0627\u0643\u064a", "pink": "pink \u0648\u0631\u062f\u064a \u0632\u0647\u0631\u064a",
    "purple": "purple violet \u0628\u0646\u0641\u0633\u062c\u064a", "orange": "orange \u0628\u0631\u062a\u0642\u0627\u0644\u064a",
    "yellow": "yellow \u0623\u0635\u0641\u0631", "gold": "gold \u0630\u0647\u0628\u064a",
    "burgundy": "burgundy maroon \u0639\u0646\u0627\u0628\u064a",
}
COLOR_MAP = {norm_text(w): k for k, ws in _COLOR_SRC.items() for w in ws.split()}
CLOSE_COLORS = [{"black", "grey"}, {"black", "navy"}, {"grey", "silver"}, {"blue", "navy"}, {"brown", "beige"},
                {"red", "pink"}, {"red", "burgundy"}, {"gold", "yellow"}, {"gold", "beige"}, {"purple", "pink"}]
CLOSE_TYPES = [{"SUITCASE_HARD", "SUITCASE_SOFT"}, {"DUFFEL", "SPORTS"}, {"BACKPACK", "DUFFEL"}, {"BRIEFCASE", "BACKPACK"}]
STOP = {norm_text(w) for w in ("the a an with and of bag luggage suitcase has have on in \u0648 \u0641\u064a \u0645\u0639 \u0645\u0646 "
                               "\u062d\u0642\u064a\u0628\u0647 \u0634\u0646\u0637\u0647 \u0627\u0644\u062d\u0642\u064a\u0628\u0647 \u0627\u0644\u0634\u0646\u0637\u0647").split()}


def canon_color(text):
    for tok in norm_text(text).split():
        if tok in COLOR_MAP:
            return COLOR_MAP[tok]
        if tok.startswith("\u0627\u0644") and tok[2:] in COLOR_MAP:
            return COLOR_MAP[tok[2:]]
    return None


def tokens(text):
    return {t for t in norm_text(text).split() if len(t) > 1 and t not in STOP}


def score_pair(L, F, with_desc=True):
    """Compare a lost bag (L) with a found bag (F). Returns (score 0-100, reasons)."""
    R = []

    def add(k, frac, lvl):
        R.append({"k": k, "pts": int(round(W[k] * frac)), "max": W[k], "lvl": lvl})

    lt = re.sub(r"[^A-Z0-9]", "", (L.get("tag") or "").upper())
    ft = re.sub(r"[^A-Z0-9]", "", (F.get("tag") or "").upper())
    if not lt or not ft:
        add("tag", 0, "unknown")
    elif lt == ft:
        add("tag", 1, "exact")
    elif len(lt) >= 6 and len(ft) >= 6 and lt[-6:] == ft[-6:]:
        add("tag", 0.76, "partial")
    elif difflib.SequenceMatcher(None, lt, ft).ratio() >= 0.85:
        add("tag", 0.4, "close")
    else:
        add("tag", 0, "none")

    if not (L.get("color") or "").strip() or not (F.get("color") or "").strip():
        add("color", 0, "unknown")
    else:
        a, b = canon_color(L["color"]), canon_color(F["color"])
        if (a and a == b) or (not a and not b and norm_text(L["color"]) == norm_text(F["color"])):
            add("color", 1, "exact")
        elif a and b and {a, b} in CLOSE_COLORS:
            add("color", 0.5, "close")
        else:
            add("color", 0, "none")

    a, b = L.get("bag_type") or "OTHER", F.get("bag_type") or "OTHER"
    if a == "OTHER" or b == "OTHER":
        add("type", 0, "unknown")
    elif a == b:
        add("type", 1, "exact")
    elif {a, b} in CLOSE_TYPES:
        add("type", 0.5, "close")
    else:
        add("type", 0, "none")

    a, b = re.sub(r"[^0-9a-z\u0600-\u06ff]", "", norm_text(L.get("brand"))), re.sub(r"[^0-9a-z\u0600-\u06ff]", "", norm_text(F.get("brand")))
    if not a or not b:
        add("brand", 0, "unknown")
    elif a == b:
        add("brand", 1, "exact")
    elif (len(a) >= 3 and a in b) or (len(b) >= 3 and b in a):
        add("brand", 0.8, "partial")
    elif difflib.SequenceMatcher(None, a, b).ratio() >= 0.8:
        add("brand", 0.6, "close")
    else:
        add("brand", 0, "none")

    if with_desc:
        ta, tb = tokens(L.get("description")), tokens(F.get("description"))
        if not ta or not tb:
            add("desc", 0, "unknown")
        else:
            jac = len(ta & tb) / len(ta | tb)
            rat = difflib.SequenceMatcher(None, " ".join(sorted(ta)), " ".join(sorted(tb))).ratio()
            sim = min(1.0, max(jac * 1.25, rat * 0.75))
            add("desc", sim, "exact" if sim >= 0.6 else ("partial" if sim >= 0.3 else "none"))
    else:
        add("desc", 0, "unknown")

    if not L.get("airline") or not F.get("airline"):
        add("airline", 0, "unknown")
    elif L["airline"] == F["airline"]:
        add("airline", 1, "exact")
    else:
        add("airline", 0, "none")

    ap = F.get("airport")
    transit = [x for x in (L.get("transit") or "").split(",") if x]
    if not ap:
        add("airport", 0, "unknown")
    elif ap == L.get("destination"):
        add("airport", 1, "exact")
    elif ap in transit:
        add("airport", 0.8, "partial")
    elif ap in (L.get("origin"), L.get("station")):
        add("airport", 0.6, "close")
    else:
        add("airport", 0, "none")

    fd, ld = F.get("flight_date") or F.get("found_date"), L.get("flight_date")
    if not fd or not ld:
        add("date", 0, "unknown")
    elif F.get("flight_number") and F.get("flight_number") == L.get("flight_number") and F.get("flight_date") == ld:
        add("date", 1, "exact")
    elif F.get("flight_date") == ld:
        add("date", 0.7, "partial")
    elif ld <= fd <= (datetime.strptime(ld, "%Y-%m-%d") + timedelta(days=10)).strftime("%Y-%m-%d"):
        add("date", 0.5, "close")
    else:
        add("date", 0, "none")

    total = sum(r["pts"] for r in R)
    if R[0]["lvl"] == "none":          # two different tag numbers: strong evidence against
        total = min(total, 70)
    return max(0, min(100, total)), R


def lost_bags(case_id=None):
    sql = ("SELECT i.id AS item_id, c.id AS case_id, c.case_ref, c.status AS case_status, i.tag_number AS tag, i.color, i.bag_type, "
           "i.brand, i.description, pal.iata_code AS airline, f.flight_number, f.flight_date, ao.iata_code AS origin, "
           "ad.iata_code AS destination, f.transit, st.iata_code AS station "
           "FROM baggage_items i JOIN baggage_cases c ON c.id=i.case_id "
           "LEFT JOIN passengers p ON p.id=c.passenger_id LEFT JOIN airlines pal ON pal.id=p.airline_id "
           "LEFT JOIN flights f ON f.id=c.flight_id LEFT JOIN airports ao ON ao.id=f.origin_id "
           "LEFT JOIN airports ad ON ad.id=f.destination_id JOIN airports st ON st.id=c.station_id "
           "WHERE c.case_type IN ('MISSING','DELAYED') AND c.status IN ('OPEN','MATCHED') "
           "AND NOT EXISTS(SELECT 1 FROM baggage_matches m WHERE m.item_id=i.id AND m.status='CONFIRMED')")
    return q(sql + (" AND c.id=?" if case_id else ""), (case_id,) if case_id else ())


def found_bags(found_id=None):
    sql = ("SELECT fb.id AS found_id, fb.found_ref, fb.case_id AS found_case_id, fb.tag_number AS tag, fb.color, fb.bag_type, "
           "fb.brand, fb.description, fa.iata_code AS airline, ap.iata_code AS airport, fb.airport_id, fb.flight_number, "
           "fb.flight_date, fb.found_date FROM found_baggage fb JOIN airports ap ON ap.id=fb.airport_id "
           "LEFT JOIN airlines fa ON fa.id=fb.airline_id WHERE fb.status IN ('UNMATCHED','POTENTIAL')")
    return q(sql + (" AND fb.id=?" if found_id else ""), (found_id,) if found_id else ())


def announce_match(L, F, score, u):
    """Write the 'potential match' trail on both cases. Never confirms anything."""
    if not q1("SELECT 1 x FROM baggage_events WHERE case_id=? AND event_type='FOUND'", (L["case_id"],)):
        add_event(L["case_id"], "FOUND", F["airport_id"], None, "Candidate bag %s located at %s" % (F["found_ref"], F["airport"]), u)
    cur = q1("SELECT status FROM baggage_cases WHERE id=?", (L["case_id"],))["status"]
    add_event(L["case_id"], "MATCHED", F["airport_id"], "MATCHED" if cur == "OPEN" else None,
              "Potential match with %s (score %d) - awaiting staff review" % (F["found_ref"], score), u)
    ex("UPDATE found_baggage SET status='POTENTIAL', updated_at=? WHERE id=? AND status='UNMATCHED'", (now(), F["found_id"]))
    fc = q1("SELECT status FROM baggage_cases WHERE id=?", (F["found_case_id"],))["status"]
    add_event(F["found_case_id"], "MATCHED", F["airport_id"], "MATCHED" if fc == "OPEN" else None,
              "Potential match with case %s (score %d) - awaiting staff review" % (L["case_ref"], score), u)


def run_matching(u, case_id=None, found_id=None):
    """Score every open lost bag against every unmatched found bag; store proposals as PENDING."""
    lost, found = lost_bags(case_id), found_bags(found_id)
    existing = {(m["item_id"], m["found_id"]): m for m in q("SELECT id,item_id,found_id,status,score FROM baggage_matches")}
    stats = {"pairs": 0, "new": 0, "updated": 0}
    for L in lost:
        for F in found:
            stats["pairs"] += 1
            sc, R = score_pair(L, F, with_desc=False)
            if sum(r["pts"] for r in R[:4]) < 8:       # no tag/colour/type/brand evidence: skip the costly text compare
                continue
            sc, R = score_pair(L, F)
            if sc < MIN_MATCH_SCORE:
                continue
            key = (L["item_id"], F["found_id"])
            old = existing.get(key)
            if old:
                if old["status"] == "PENDING" and old["score"] != sc:
                    ex("UPDATE baggage_matches SET score=?, reasons_json=? WHERE id=?", (sc, json.dumps(R), old["id"]))
                    stats["updated"] += 1
                continue
            ex("INSERT INTO baggage_matches(case_id,item_id,found_id,score,reasons_json,status,created_at) VALUES(?,?,?,?,?,'PENDING',?)",
               (L["case_id"], L["item_id"], F["found_id"], sc, json.dumps(R), now()))
            announce_match(L, F, sc, u)
            stats["new"] += 1
    audit("MATCH_RUN", "match", None, "case=%s found=%s -> %s" % (case_id, found_id, stats), u)
    return stats


def tidy_after_review(case_ids, found_ids, u):
    """If a case/found bag no longer has pending proposals, put it back to its idle status."""
    for cid in set(case_ids):
        row = q1("SELECT status FROM baggage_cases WHERE id=?", (cid,))
        if row and row["status"] == "MATCHED" and not q1(
                "SELECT 1 x FROM baggage_matches WHERE status='PENDING' AND (case_id=? OR found_id IN "
                "(SELECT id FROM found_baggage WHERE case_id=?))", (cid, cid)):
            add_event(cid, "NOTE", None, "OPEN", "No pending matches remain", u)
    for fid in set(found_ids):
        if not q1("SELECT 1 x FROM baggage_matches WHERE status='PENDING' AND found_id=?", (fid,)):
            ex("UPDATE found_baggage SET status='UNMATCHED', updated_at=? WHERE id=? AND status='POTENTIAL'", (now(), fid))


MATCH_SQL = (
    "SELECT m.id, m.score, m.reasons_json, m.status, m.created_at, m.review_note, m.reviewed_at, m.case_id, c.case_ref, "
    "c.case_type, p.full_name AS passenger, i.id AS item_id, i.tag_number AS lost_tag, i.color AS lost_color, "
    "i.bag_type AS lost_type, i.brand AS lost_brand, i.size AS lost_size, i.weight_kg AS lost_weight, i.description AS lost_desc, "
    "fb.id AS found_id, fb.found_ref, fb.case_id AS found_case_id, fb.tag_number AS found_tag, fb.color AS found_color, "
    "fb.bag_type AS found_type, fb.brand AS found_brand, fb.size AS found_size, fb.weight_kg AS found_weight, "
    "fb.description AS found_desc, fap.iata_code AS found_airport, fb.status AS found_status, ru.full_name AS reviewer "
    "FROM baggage_matches m JOIN baggage_cases c ON c.id=m.case_id LEFT JOIN passengers p ON p.id=c.passenger_id "
    "JOIN baggage_items i ON i.id=m.item_id JOIN found_baggage fb ON fb.id=m.found_id "
    "JOIN airports fap ON fap.id=fb.airport_id LEFT JOIN users ru ON ru.id=m.reviewed_by ")


def match_rows(where="", params=(), limit=300):
    rows = q(MATCH_SQL + where + " ORDER BY (m.status='PENDING') DESC, m.score DESC, m.id DESC LIMIT ?", list(params) + [limit])
    for r in rows:
        try:
            r["reasons"] = json.loads(r.pop("reasons_json"))
        except ValueError:
            r["reasons"] = []
    return rows


def review_match(mid, decision, note, u):
    m = q1("SELECT * FROM baggage_matches WHERE id=?", (mid,))
    if not m:
        raise ApiError("Match not found", "المطابقة غير موجودة", 404)
    if m["status"] != "PENDING":
        raise ApiError("This match was already reviewed", "تمت مراجعة هذه المطابقة مسبقًا", 409)
    fb = q1("SELECT * FROM found_baggage WHERE id=?", (m["found_id"],))
    case = q1("SELECT * FROM baggage_cases WHERE id=?", (m["case_id"],))
    note = txt(note, 300)
    if decision == "REJECT":
        ex("UPDATE baggage_matches SET status='REJECTED', reviewed_by=?, reviewed_at=?, review_note=? WHERE id=?", (u["id"], now(), note, mid))
        add_event(case["id"], "NOTE", fb["airport_id"], None, "Match with %s rejected%s" % (fb["found_ref"], (": " + note) if note else ""), u)
        tidy_after_review([case["id"], fb["case_id"]], [fb["id"]], u)
        audit("MATCH_REJECT", "match", mid, "%s vs %s" % (case["case_ref"], fb["found_ref"]), u)
        return
    if fb["status"] not in ("UNMATCHED", "POTENTIAL"):
        raise ApiError("The found bag is no longer available", "الحقيبة الموجودة لم تعد متاحة", 409)
    if case["status"] not in ("OPEN", "MATCHED"):
        raise ApiError("The case is not open for matching", "البلاغ غير مفتوح للمطابقة", 409)
    ex("UPDATE baggage_matches SET status='CONFIRMED', reviewed_by=?, reviewed_at=?, review_note=? WHERE id=?", (u["id"], now(), note, mid))
    others = q("SELECT id, case_id, found_id FROM baggage_matches WHERE status='PENDING' AND id<>? AND (item_id=? OR found_id=?)",
               (mid, m["item_id"], m["found_id"]))
    for o in others:
        ex("UPDATE baggage_matches SET status='REJECTED', reviewed_by=?, reviewed_at=?, review_note=? WHERE id=?",
           (u["id"], now(), "Superseded by confirmed match", o["id"]))
    ex("UPDATE found_baggage SET status='MATCHED', updated_at=? WHERE id=?", (now(), fb["id"]))
    add_event(case["id"], "CONFIRMED", fb["airport_id"], "CONFIRMED", "Match with %s confirmed by %s%s" % (fb["found_ref"], u["full_name"], (": " + note) if note else ""), u)
    add_event(fb["case_id"], "CONFIRMED", fb["airport_id"], "CONFIRMED", "Matched to case %s - confirmed by %s" % (case["case_ref"], u["full_name"]), u)
    tidy_after_review([o["case_id"] for o in others], [o["found_id"] for o in others], u)
    audit("MATCH_CONFIRM", "match", mid, "%s <-> %s score=%s" % (case["case_ref"], fb["found_ref"], m["score"]), u)


# ======================================================================
# 6. API: authentication, metadata, dashboard
# ======================================================================
LOGIN_FAILS = {}
_DUMMY = []


def check_policy(pw, field="new"):
    if len(pw) < 8 or not re.search("[A-Za-z]", pw) or not re.search("[0-9]", pw):
        raise ApiError("Password needs 8+ characters with letters and digits",
                       "كلمة المرور 8 أحرف على الأقل وتحتوي حروفًا وأرقامًا", field=field)


def public_user(u):
    return {"id": u["id"], "username": u["username"], "full_name": u["full_name"], "role": u["role"],
            "station": u.get("station_code"), "station_id": u.get("station_id"), "perms": sorted(user_perms(u))}


@app.route("/")
def index():
    return Response(INDEX_HTML, mimetype="text/html")


@api("/api/me", public=True)
def api_me():
    u = current_user()
    if not u:
        return jsonify(user=None)
    if not session.get("csrf"):
        session["csrf"] = secrets.token_hex(16)
    return jsonify(user=public_user(u), csrf=session["csrf"])


@api("/api/login", ("POST",), public=True)
def api_login():
    d = body()
    username, pw = s(d.get("username"), 40), str(d.get("password") or "")
    key = (request.remote_addr, username.lower())
    rec = LOGIN_FAILS.get(key)
    if rec and rec[0] >= LOGIN_MAX_FAILS and time.time() - rec[1] < LOGIN_LOCK_SECONDS:
        raise ApiError("Too many failed attempts. Try again in a few minutes.", "محاولات فاشلة كثيرة، حاول بعد دقائق", 429)
    u = q1("SELECT u.*, a.iata_code AS station_code FROM users u LEFT JOIN airports a ON a.id=u.station_id "
           "WHERE u.username=?", (username,))
    if u:
        ok = bool(u["is_active"]) and check_password_hash(u["password_hash"], pw)
    else:
        if not _DUMMY:
            _DUMMY.append(hash_pw(secrets.token_hex(8)))
        check_password_hash(_DUMMY[0], pw)       # equalise timing for unknown users
        ok = False
    if not ok:
        rec = LOGIN_FAILS.get(key)
        if not rec or time.time() - rec[1] > LOGIN_LOCK_SECONDS:
            rec = LOGIN_FAILS[key] = [0, time.time()]
        rec[0] += 1
        rec[1] = time.time()
        with tx():
            audit("LOGIN_FAILED", "user", None, username, {"id": None, "username": username or "-"})
        raise ApiError("Invalid username or password", "اسم المستخدم أو كلمة المرور غير صحيحة", 401)
    LOGIN_FAILS.pop(key, None)
    session.clear()
    session.update(uid=u["id"], csrf=secrets.token_hex(16), t0=time.time(), ts=time.time())
    with tx():
        ex("UPDATE users SET last_login=? WHERE id=?", (now(), u["id"]))
        audit("LOGIN", "user", u["id"], "", u)
        start_work_session(u)
    return jsonify(user=public_user(u), csrf=session["csrf"])


@api("/api/logout", ("POST",))
def api_logout():
    with tx():
        audit("LOGOUT", "user", current_user()["id"])
        end_work_session("LOGOUT")
    session.clear()
    return jsonify(ok=True)


@api("/api/me/password", ("POST",))
def api_change_password():
    d, u = body(), current_user()
    if not check_password_hash(u["password_hash"], str(d.get("current") or "")):
        raise ApiError("Current password is incorrect", "كلمة المرور الحالية غير صحيحة", field="current")
    new = str(d.get("new") or "")
    check_policy(new)
    with tx():
        ex("UPDATE users SET password_hash=? WHERE id=?", (hash_pw(new), u["id"]))
        audit("PASSWORD_CHANGE", "user", u["id"])
    return jsonify(ok=True)


@api("/api/meta")
def api_meta():
    return jsonify(
        airlines=q("SELECT id, iata_code, name, country, status FROM airlines ORDER BY iata_code"), db=("postgres" if USE_PG else "sqlite"),
        airports=q("SELECT id, iata_code, name, city, country FROM airports ORDER BY iata_code"),
        enums={"case_types": CASE_TYPES, "statuses": CASE_STATUSES, "priorities": PRIORITIES, "bag_types": BAG_TYPES,
               "bag_sizes": BAG_SIZES, "events": EVENT_TYPES, "manual_events": MANUAL_EVENTS,
               "found_statuses": FOUND_STATUSES, "delivery_statuses": DELIVERY_STATUSES, "delivery_flow": DELIVERY_FLOW,
               "proofs": PROOF_TYPES},
        roles=ROLES, perms=PERMS, role_perms={r: sorted(p) for r, p in ROLE_PERMS.items()},
        overdue_days=OVERDUE_DAYS, version=VERSION)


@api("/api/dashboard", perm="case.view")
def api_dashboard():
    act = "c.status NOT IN ('DELIVERED','CLOSED')"
    k = {"total": q1("SELECT COUNT(*) n FROM baggage_cases")["n"]}
    for t in ("MISSING", "DELAYED", "DAMAGED"):
        k[t.lower()] = q1("SELECT COUNT(*) n FROM baggage_cases c WHERE c.case_type=? AND " + act, (t,))["n"]
    k["found"] = q1("SELECT COUNT(*) n FROM found_baggage WHERE status IN ('UNMATCHED','POTENTIAL')")["n"]
    k["potential"] = q1("SELECT COUNT(*) n FROM baggage_matches WHERE status='PENDING'")["n"]
    k["confirmed"] = q1("SELECT COUNT(*) n FROM baggage_cases WHERE case_type<>'FOUND' AND status='CONFIRMED'")["n"]
    k["in_transit"] = q1("SELECT COUNT(*) n FROM baggage_cases WHERE case_type<>'FOUND' AND status='IN_TRANSIT'")["n"]
    k["delivered"] = q1("SELECT COUNT(DISTINCT e.case_id) n FROM baggage_events e JOIN baggage_cases c ON c.id=e.case_id "
                        "WHERE e.event_type='DELIVERED' AND c.case_type<>'FOUND'")["n"]
    k["overdue"] = q1("SELECT COUNT(*) n FROM baggage_cases c WHERE " + act + " AND c.due_date < date('now')")["n"]
    by_status = {r["status"]: r["n"] for r in q("SELECT status, COUNT(*) n FROM baggage_cases GROUP BY status")}
    by_type = {r["case_type"]: r["n"] for r in q("SELECT case_type, COUNT(*) n FROM baggage_cases GROUP BY case_type")}
    days = [(datetime.now(timezone.utc) - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(13, -1, -1)]
    cr = {r["d"]: r["n"] for r in q("SELECT date(created_at) d, COUNT(*) n FROM baggage_cases WHERE created_at >= date('now','-13 day') GROUP BY d")}
    dl = {r["d"]: r["n"] for r in q("SELECT date(event_time) d, COUNT(*) n FROM baggage_events WHERE event_type='DELIVERED' "
                                    "AND event_time >= date('now','-13 day') GROUP BY d")}
    return jsonify(
        kpi=k, by_status=by_status, by_type=by_type,
        daily={"days": days, "created": [cr.get(d, 0) for d in days], "delivered": [dl.get(d, 0) for d in days]},
        top_airlines=q("SELECT al.iata_code code, COUNT(*) n FROM baggage_cases c JOIN passengers p ON p.id=c.passenger_id "
                       "JOIN airlines al ON al.id=p.airline_id GROUP BY al.id ORDER BY n DESC LIMIT 6"),
        overdue_cases=q("SELECT c.id, c.case_ref, c.case_type, c.status, c.due_date, p.full_name AS passenger FROM baggage_cases c "
                        "LEFT JOIN passengers p ON p.id=c.passenger_id WHERE " + act + " AND c.due_date < date('now') "
                        "ORDER BY c.due_date LIMIT 8"),
        recent=q("SELECT e.event_type, e.event_time, e.details, c.id AS case_id, c.case_ref, ap.iata_code AS airport, u.full_name AS user_name "
                 "FROM baggage_events e JOIN baggage_cases c ON c.id=e.case_id LEFT JOIN airports ap ON ap.id=e.airport_id "
                 "LEFT JOIN users u ON u.id=e.user_id ORDER BY e.id DESC LIMIT 10"))


@api("/api/notifications")
def api_notifications():
    u = current_user()
    p = user_perms(u)
    out = {"unread": 0, "pending_matches": 0, "overdue": 0, "latest": []}
    if "msg.send" in p:
        cond, args = "", []
        if u.get("station_id"):
            cond, args = " AND m.to_station_id=?", [u["station_id"]]
        out["unread"] = q1("SELECT COUNT(*) n FROM station_messages m WHERE m.read_at IS NULL" + cond, args)["n"]
        out["latest"] = q("SELECT m.id, m.subject, m.priority, fs.iata_code AS from_code FROM station_messages m "
                          "JOIN airports fs ON fs.id=m.from_station_id WHERE m.read_at IS NULL" + cond + " ORDER BY m.id DESC LIMIT 5", args)
    if "case.view" in p:
        out["pending_matches"] = q1("SELECT COUNT(*) n FROM baggage_matches WHERE status='PENDING'")["n"]
        out["overdue"] = q1("SELECT COUNT(*) n FROM baggage_cases c WHERE c.status NOT IN ('DELIVERED','CLOSED') AND c.due_date < date('now')")["n"]
    return jsonify(out)


# ======================================================================
# 7. API: cases, events, found bags, matching
# ======================================================================
CASE_FROM = ("FROM baggage_cases c LEFT JOIN passengers p ON p.id=c.passenger_id LEFT JOIN flights f ON f.id=c.flight_id "
             "LEFT JOIN airports ao ON ao.id=f.origin_id LEFT JOIN airports ad ON ad.id=f.destination_id "
             "JOIN airports st ON st.id=c.station_id LEFT JOIN airlines al ON al.id=p.airline_id "
             "LEFT JOIN found_baggage fb ON fb.case_id=c.id LEFT JOIN airlines fal ON fal.id=fb.airline_id ")
CASE_SEL = ("c.id, c.case_ref, c.case_type, c.status, c.priority, c.created_at, c.due_date, p.full_name AS passenger, p.phone, "
            "p.email, p.booking_ref, p.ticket_number, f.flight_number, f.flight_date, f.transit, ao.iata_code AS origin, "
            "ad.iata_code AS dest, st.iata_code AS station, COALESCE(al.iata_code, fal.iata_code) AS airline, "
            "COALESCE((SELECT group_concat(tag_number, ', ') FROM baggage_items WHERE case_id=c.id AND tag_number<>''), fb.tag_number, '') AS tags, "
            "(c.status NOT IN ('DELIVERED','CLOSED') AND c.due_date < date('now')) AS overdue, "
            "(SELECT COUNT(*) FROM baggage_matches m WHERE m.status='PENDING' AND (m.case_id=c.id OR m.found_id=fb.id)) AS pending_matches")
PRIO_SORT = "CASE c.priority WHEN 'URGENT' THEN 4 WHEN 'HIGH' THEN 3 WHEN 'NORMAL' THEN 2 ELSE 1 END"


def multi(col, val, allowed, add):
    vals = [v for v in (s(val, 120).upper().split(",") if val else []) if v in allowed]
    if vals:
        add("%s IN (%s)" % (col, ",".join("?" * len(vals))), *vals)


def case_filters(a):
    w, p = [], []

    def add(cond, *vals):
        w.append(cond)
        p.extend(vals)

    qv = s(a.get("q"), 80)
    if qv:
        cols = ["c.case_ref", "p.full_name", "f.flight_number", "p.booking_ref", "fb.tag_number", "fb.owner_hint"]
        conds = [like(x) for x in cols] + ["EXISTS(SELECT 1 FROM baggage_items i WHERE i.case_id=c.id AND " + like("i.tag_number") + ")"]
        add("(" + " OR ".join(conds) + ")", *([lk(qv)] * len(conds)))
    v = s(a.get("case_ref"), 30)
    if v:
        add(like("c.case_ref"), lk(v))
    v = re.sub(r"[\s-]", "", s(a.get("tag"), 20)).upper()
    if v:
        add("(EXISTS(SELECT 1 FROM baggage_items i WHERE i.case_id=c.id AND " + like("i.tag_number") + ") OR " + like("fb.tag_number") + ")", lk(v), lk(v))
    v = s(a.get("passenger"), 60)
    if v:
        add("(" + like("p.full_name") + " OR " + like("fb.owner_hint") + ")", lk(v), lk(v))
    v = re.sub(r"\s", "", s(a.get("flight"), 8)).upper()
    if v:
        add(like("f.flight_number"), lk(v))
    v = re.sub(r"\s", "", s(a.get("booking"), 12)).upper()
    if v:
        add(like("p.booking_ref"), lk(v))
    v = s(a.get("airport"), 3).upper()
    if v:
        if RE_IATA3.match(v):
            add("(ao.iata_code=? OR ad.iata_code=? OR st.iata_code=? OR (',' || COALESCE(f.transit,'') || ',') LIKE ?)", v, v, v, "%%,%s,%%" % v)
        else:
            add("1=0")
    v = s(a.get("desc"), 60)
    if v:
        L = lk(v)
        add("(EXISTS(SELECT 1 FROM baggage_items i WHERE i.case_id=c.id AND (%s)) OR %s)" % (
            " OR ".join(like(x) for x in ("i.description", "i.brand", "i.color")),
            " OR ".join(like(x) for x in ("fb.description", "fb.brand", "fb.color"))), *([L] * 6))
    df, dt = pdate(a.get("date_from"), "date_from", False, True), pdate(a.get("date_to"), "date_to", False, True)
    col = "f.flight_date" if a.get("date_field") == "flight" else "date(c.created_at)"
    if df:
        add(col + " >= ?", df)
    if dt:
        add(col + " <= ?", dt)
    multi("c.case_type", a.get("type"), CASE_TYPES, add)
    multi("c.status", a.get("status"), CASE_STATUSES, add)
    multi("c.priority", a.get("priority"), PRIORITIES, add)
    v = s(a.get("airline"), 2).upper()
    if v:
        add("COALESCE(al.iata_code, fal.iata_code)=?", v)
    v = s(a.get("station"), 3).upper()
    if v:
        add("st.iata_code=?", v)
    if a.get("overdue") == "1":
        add("c.status NOT IN ('DELIVERED','CLOSED') AND c.due_date < date('now')")
    if a.get("active") == "1":
        add("c.status NOT IN ('DELIVERED','CLOSED')")
    if a.get("pending") == "1":
        add("EXISTS(SELECT 1 FROM baggage_matches m WHERE m.status='PENDING' AND (m.case_id=c.id OR m.found_id=fb.id))")
    return (" WHERE " + " AND ".join("(%s)" % x for x in w)) if w else "", p


CASE_SORTS = {"created_at": "c.created_at", "case_ref": "c.case_ref", "status": "c.status", "type": "c.case_type",
              "priority": PRIO_SORT, "flight_date": "f.flight_date", "passenger": "p.full_name", "due_date": "c.due_date",
              "station": "st.iata_code"}


@api("/api/cases", perm="case.view")
def api_cases():
    where, params = case_filters(request.args)
    return jsonify(paged(CASE_FROM, where, params, CASE_SEL, order_clause(CASE_SORTS, "created_at", "c.id DESC")))


@api("/api/cases", ("POST",), perm="case.create")
def api_case_create():
    u = current_user()
    c = clean_case(body(), u)
    with tx():
        cid, ref = create_case(c, u)
        stats = run_matching(u, case_id=cid) if c["type"] in LOST_TYPES else None
    return jsonify(id=cid, case_ref=ref, matching=stats), 201


def load_case(cid):
    c = q1("SELECT c.*, st.iata_code AS station_code, st.name AS station_name, u.full_name AS created_by_name FROM baggage_cases c "
           "JOIN airports st ON st.id=c.station_id LEFT JOIN users u ON u.id=c.created_by WHERE c.id=?", (cid,))
    if not c:
        raise ApiError("Case not found", "البلاغ غير موجود", 404)
    return c


@api("/api/cases/<int:cid>", perm="case.view")
def api_case_get(cid):
    c = load_case(cid)
    u = current_user()
    p = user_perms(u)
    passenger = q1("SELECT p.*, al.iata_code AS airline_code, al.name AS airline_name FROM passengers p "
                   "LEFT JOIN airlines al ON al.id=p.airline_id WHERE p.id=?", (c["passenger_id"],)) if c["passenger_id"] else None
    flight = q1("SELECT f.*, ao.iata_code AS origin, ad.iata_code AS destination, al.iata_code AS airline_code FROM flights f "
                "JOIN airports ao ON ao.id=f.origin_id JOIN airports ad ON ad.id=f.destination_id "
                "LEFT JOIN airlines al ON al.id=f.airline_id WHERE f.id=?", (c["flight_id"],)) if c["flight_id"] else None
    found = q1("SELECT fb.*, ap.iata_code AS airport, al.iata_code AS airline_code FROM found_baggage fb "
               "JOIN airports ap ON ap.id=fb.airport_id LEFT JOIN airlines al ON al.id=fb.airline_id WHERE fb.case_id=?", (cid,))
    out = {"case": c, "passenger": passenger, "flight": flight, "found": found,
           "items": q("SELECT * FROM baggage_items WHERE case_id=? ORDER BY id", (cid,)),
           "events": q("SELECT e.*, ap.iata_code AS airport, u.full_name AS user_name FROM baggage_events e "
                       "LEFT JOIN airports ap ON ap.id=e.airport_id LEFT JOIN users u ON u.id=e.user_id "
                       "WHERE e.case_id=? ORDER BY e.event_time, e.id", (cid,)),
           "matches": match_rows("WHERE m.case_id=? OR fb.case_id=?", (cid, cid)),
           "messages": [], "deliveries": [],
           "overdue": c["status"] not in ("DELIVERED", "CLOSED") and (c["due_date"] or "9") < today()}
    if "msg.view" in p:
        out["messages"] = q("SELECT m.id, m.subject, m.priority, m.created_at, m.ack_at, m.read_at, fs.iata_code AS from_code, "
                            "ts.iata_code AS to_code FROM station_messages m JOIN airports fs ON fs.id=m.from_station_id "
                            "JOIN airports ts ON ts.id=m.to_station_id WHERE m.case_id=? ORDER BY m.id DESC", (cid,))
    if "delivery.view" in p:
        out["deliveries"] = q("SELECT id, order_no, recipient_name, address, phone, courier, courier_ref, status, proof_type, proof_note, "
                              "received_by, delivered_at, created_at, (signature<>'') AS has_signature FROM delivery_orders "
                              "WHERE case_id=? ORDER BY id DESC", (cid,))
    return jsonify(out)


@api("/api/cases/<int:cid>", ("PUT",), perm="case.edit")
def api_case_update(cid):
    u = current_user()
    case = load_case(cid)
    if case["case_type"] == "FOUND":
        raise ApiError("Edit found-bag reports from the Found Bags screen", "عدّل بلاغات الحقائب الموجودة من شاشة الحقائب الموجودة")
    if case["status"] in ("DELIVERED", "CLOSED"):
        raise ApiError("Delivered or closed cases cannot be edited", "لا يمكن تعديل بلاغ مُسلَّم أو مغلق", 409)
    d = body()
    d["case_type"], d["station"] = case["case_type"], case["station_code"]
    _pr = q1("SELECT airline_id FROM passengers WHERE id=?", (case["passenger_id"],))
    g._keep_airline = _pr["airline_id"] if _pr else None
    c = clean_case(d, u)
    pa = c["passenger"]
    with tx():
        _old = snap_case(cid)
        ex("UPDATE passengers SET full_name=?,phone=?,email=?,booking_ref=?,ticket_number=?,airline_id=? WHERE id=?",
           (pa["full_name"], pa["phone"], pa["email"], pa["booking_ref"], pa["ticket_number"], pa["airline_id"], case["passenger_id"]))
        fid = get_or_create_flight(c["flight"], pa["airline_id"])
        ex("UPDATE baggage_cases SET priority=?, flight_id=?, damage_description=?, notes=?, updated_at=? WHERE id=?",
           (c["priority"], fid, c["damage"], c["notes"], now(), cid))
        for it in c["items"]:
            try:
                iid = int(it["id"]) if it.get("id") else None
            except (TypeError, ValueError):
                iid = None
            if iid:
                if not q1("SELECT id FROM baggage_items WHERE id=? AND case_id=?", (iid, cid)):
                    raise ApiError("Bag does not belong to this case", "الحقيبة لا تتبع هذا البلاغ")
                ex("UPDATE baggage_items SET tag_number=?,color=?,bag_type=?,size=?,brand=?,weight_kg=?,description=? WHERE id=?",
                   (it["tag_number"], it["color"], it["bag_type"], it["size"], it["brand"], it["weight_kg"], it["description"], iid))
            else:
                insert_items(cid, [it])
        add_event(cid, "NOTE", case["station_id"], None, "Case details updated", u)
        _o, _n = diff(_old, snap_case(cid))
        audit("CASE_UPDATE", "case", cid, case["case_ref"], u, old=_o, new=_n)
        stats = run_matching(u, case_id=cid) if case["case_type"] in LOST_TYPES else None
    return jsonify(ok=True, matching=stats)


def close_effects(cid, u):
    pend = q("SELECT id, case_id, found_id FROM baggage_matches WHERE status='PENDING' AND "
             "(case_id=? OR found_id IN (SELECT id FROM found_baggage WHERE case_id=?))", (cid, cid))
    for m in pend:
        ex("UPDATE baggage_matches SET status='REJECTED', reviewed_by=?, reviewed_at=?, review_note='Case closed' WHERE id=?",
           (u["id"], now(), m["id"]))
    ex("UPDATE found_baggage SET status='CLOSED', updated_at=? WHERE case_id=? AND status IN ('UNMATCHED','POTENTIAL')", (now(), cid))
    tidy_after_review([m["case_id"] for m in pend if m["case_id"] != cid], [m["found_id"] for m in pend], u)


@api("/api/cases/<int:cid>/events", ("POST",), perm="event.add")
def api_case_event(cid):
    u, d = current_user(), body()
    case = load_case(cid)
    et = one_of(d.get("event_type"), MANUAL_EVENTS, "event_type")
    details = txt(d.get("details"), 500)
    apt = airport_id(d.get("airport") or u.get("station_code") or case["station_code"], "airport")
    st = case["status"]
    if et in ("CLOSED", "REOPENED"):
        need_perm("case.close")
    if et == "CLOSED" and len(details) < 3:
        raise ApiError("A closing reason is required", "سبب الإغلاق مطلوب", field="details")
    if et == "NOTE" and not details:
        raise ApiError("Write the note text", "اكتب نص الملاحظة", field="details")
    if st == "CLOSED" and et not in ("REOPENED", "NOTE"):
        raise ApiError("The case is closed - reopen it first", "البلاغ مغلق - أعد فتحه أولًا", 409)
    if et == "REOPENED" and st not in ("CLOSED", "DELIVERED"):
        raise ApiError("Only closed or delivered cases can be reopened", "يمكن إعادة فتح البلاغ المغلق أو المُسلَّم فقط", 409)
    if et in ("TRANSFERRED", "ARRIVED") and st == "DELIVERED":
        raise ApiError("The bag was already delivered", "تم تسليم الحقيبة بالفعل", 409)
    with tx():
        add_event(cid, et, apt, EVENT_STATUS.get(et), details, u)
        if et == "CLOSED":
            close_effects(cid, u)
        if et == "REOPENED":
            ex("UPDATE found_baggage SET status='UNMATCHED', updated_at=? WHERE case_id=? AND status='CLOSED' AND NOT EXISTS("
               "SELECT 1 FROM baggage_matches m WHERE m.found_id=found_baggage.id AND m.status='CONFIRMED')", (now(), cid))
        audit("CASE_" + et, "case", cid, case["case_ref"] + (": " + details if details else ""), u)
    return jsonify(ok=True)


# ---- found bags -----------------------------------------------------------
FOUND_FROM = "FROM found_baggage fb JOIN airports ap ON ap.id=fb.airport_id LEFT JOIN airlines al ON al.id=fb.airline_id "
FOUND_SEL = ("fb.id, fb.found_ref, fb.case_id, fb.tag_number, fb.color, fb.bag_type, fb.size, fb.brand, fb.weight_kg, fb.description, "
             "fb.found_date, fb.flight_number, fb.flight_date, fb.owner_hint, fb.storage_location, fb.status, fb.created_at, "
             "ap.iata_code AS airport, al.iata_code AS airline, "
             "(SELECT COUNT(*) FROM baggage_matches m WHERE m.found_id=fb.id AND m.status='PENDING') AS pending_matches")
FOUND_SORTS = {"found_date": "fb.found_date", "found_ref": "fb.found_ref", "status": "fb.status", "airport": "ap.iata_code",
               "tag": "fb.tag_number", "created_at": "fb.created_at"}


def found_filters(a):
    w, p = [], []

    def add(cond, *vals):
        w.append(cond)
        p.extend(vals)

    qv = s(a.get("q"), 60)
    if qv:
        cols = ["fb.found_ref", "fb.tag_number", "fb.description", "fb.brand", "fb.color", "fb.owner_hint"]
        add("(" + " OR ".join(like(x) for x in cols) + ")", *([lk(qv)] * len(cols)))
    v = re.sub(r"[\s-]", "", s(a.get("tag"), 20)).upper()
    if v:
        add(like("fb.tag_number"), lk(v))
    v = s(a.get("ref"), 30)
    if v:
        add(like("fb.found_ref"), lk(v))
    v = s(a.get("desc"), 60)
    if v:
        add("(" + " OR ".join(like(x) for x in ("fb.description", "fb.brand", "fb.color")) + ")", *([lk(v)] * 3))
    v = s(a.get("airport"), 3).upper()
    if v:
        add("ap.iata_code=?", v)
    v = s(a.get("airline"), 2).upper()
    if v:
        add("al.iata_code=?", v)
    df, dt = pdate(a.get("date_from"), "date_from", False, True), pdate(a.get("date_to"), "date_to", False, True)
    if df:
        add("fb.found_date >= ?", df)
    if dt:
        add("fb.found_date <= ?", dt)
    multi("fb.status", a.get("status"), FOUND_STATUSES, add)
    return (" WHERE " + " AND ".join("(%s)" % x for x in w)) if w else "", p


@api("/api/found", perm="found.view")
def api_found_list():
    where, params = found_filters(request.args)
    return jsonify(paged(FOUND_FROM, where, params, FOUND_SEL, order_clause(FOUND_SORTS, "found_date", "fb.id DESC")))


@api("/api/found", ("POST",), perm="found.create")
def api_found_create():
    u = current_user()
    f = clean_found(body(), u)
    with tx():
        cid, fid, ref = create_found(f, u)
        stats = run_matching(u, found_id=fid)
    return jsonify(id=cid, found_id=fid, case_ref=ref, matching=stats), 201


@api("/api/found/<int:fid>", ("PUT",), perm="found.edit")
def api_found_update(fid):
    u = current_user()
    row = q1("SELECT * FROM found_baggage WHERE id=?", (fid,))
    if not row:
        raise ApiError("Found bag not found", "الحقيبة الموجودة غير موجودة", 404)
    if row["status"] not in ("UNMATCHED", "POTENTIAL"):
        raise ApiError("Matched, delivered or closed bags cannot be edited", "لا يمكن تعديل حقيبة تمت مطابقتها أو تسليمها أو إغلاقها", 409)
    d = body()
    d["airport"] = code_of("airports", row["airport_id"])
    g._keep_airline = row["airline_id"]
    f = clean_found(d, u)
    f["airport_id"] = row["airport_id"]
    with tx():
        _old = snap_found(fid)
        ex("UPDATE found_baggage SET tag_number=?,color=?,bag_type=?,size=?,brand=?,weight_kg=?,description=?,airline_id=?,flight_number=?,"
           "flight_date=?,found_date=?,owner_hint=?,storage_location=?,updated_at=? WHERE id=?",
           (f["tag_number"], f["color"], f["bag_type"], f["size"], f["brand"], f["weight_kg"], f["description"], f["airline_id"],
            f["flight_number"], f["flight_date"], f["found_date"], f["owner_hint"], f["storage_location"], now(), fid))
        add_event(row["case_id"], "NOTE", row["airport_id"], None, "Found-bag details updated", u)
        _o, _n = diff(_old, snap_found(fid))
        audit("FOUND_UPDATE", "found", fid, row["found_ref"], u, old=_o, new=_n)
        stats = run_matching(u, found_id=fid)
    return jsonify(ok=True, matching=stats)


# ---- matching -------------------------------------------------------------
@api("/api/matching/run", ("POST",), perm="match.run")
def api_matching_run():
    d = body()
    try:
        cid = int(d["case_id"]) if d.get("case_id") else None
    except (TypeError, ValueError):
        raise ApiError("Invalid case id", "رقم البلاغ غير صالح")
    with tx():
        stats = run_matching(current_user(), case_id=cid)
    return jsonify(stats)


@api("/api/matches", perm="case.view")
def api_matches():
    w, p = [], []
    st = s(request.args.get("status"), 10).upper()
    if st in ("PENDING", "CONFIRMED", "REJECTED"):
        w.append("m.status=?")
        p.append(st)
    cid = request.args.get("case_id")
    if cid and cid.isdigit():
        w.append("(m.case_id=? OR fb.case_id=?)")
        p += [int(cid), int(cid)]
    mn = request.args.get("min_score")
    if mn and mn.isdigit():
        w.append("m.score>=?")
        p.append(int(mn))
    return jsonify(rows=match_rows((" WHERE " + " AND ".join(w)) if w else "", p))


@api("/api/matches", ("POST",), perm="match.run")
def api_match_manual():
    u, d = current_user(), body()
    try:
        cid = int(d.get("case_id"))
    except (TypeError, ValueError):
        raise ApiError("Case is required", "البلاغ مطلوب", field="case_id")
    case = load_case(cid)
    ref = s(d.get("found_ref"), 30).upper()
    fb = q1("SELECT id FROM found_baggage WHERE found_ref=?", (ref,))
    if not fb:
        raise ApiError("Found bag not found: " + ref, "الحقيبة الموجودة غير موجودة: " + ref, 404, "found_ref")
    if case["case_type"] not in LOST_TYPES or case["status"] not in ("OPEN", "MATCHED"):
        raise ApiError("Only open missing/delayed cases can be matched", "يمكن مطابقة البلاغات المفتوحة المفقودة/المتأخرة فقط", 409)
    F = next((x for x in found_bags(fb["id"])), None)
    if not F:
        raise ApiError("This found bag is not available for matching", "هذه الحقيبة غير متاحة للمطابقة", 409, "found_ref")
    lost = [x for x in lost_bags(cid) if not d.get("item_id") or str(x["item_id"]) == str(d.get("item_id"))]
    if not lost:
        raise ApiError("No open bag in this case", "لا توجد حقيبة مفتوحة في هذا البلاغ", 409)
    L = lost[0]
    sc, R = score_pair(L, F)
    with tx():
        old = q1("SELECT id, status FROM baggage_matches WHERE item_id=? AND found_id=?", (L["item_id"], F["found_id"]))
        if old and old["status"] == "CONFIRMED":
            raise ApiError("Already confirmed", "تمت المطابقة وتأكيدها مسبقًا", 409)
        if old and old["status"] == "PENDING":
            mid = old["id"]
        elif old:
            ex("UPDATE baggage_matches SET status='PENDING', score=?, reasons_json=?, reviewed_by=NULL, reviewed_at=NULL WHERE id=?",
               (sc, json.dumps(R), old["id"]))
            mid = old["id"]
            announce_match(L, F, sc, u)
        else:
            mid = ex("INSERT INTO baggage_matches(case_id,item_id,found_id,score,reasons_json,status,created_at) VALUES(?,?,?,?,?,'PENDING',?)",
                     (cid, L["item_id"], F["found_id"], sc, json.dumps(R), now())).lastrowid
            announce_match(L, F, sc, u)
        audit("MATCH_MANUAL", "match", mid, "%s <-> %s score=%s" % (case["case_ref"], ref, sc), u)
    return jsonify(id=mid, score=sc), 201


@api("/api/matches/<int:mid>/review", ("POST",), perm="match.review")
def api_match_review(mid):
    d, u = body(), current_user()
    dec = one_of(d.get("decision"), ("CONFIRM", "REJECT"), "decision")
    with tx():
        review_match(mid, dec, d.get("note"), u)
    return jsonify(ok=True)


# ======================================================================
# 8. API: station messages & deliveries
# ======================================================================
MSG_FROM = ("FROM station_messages m JOIN airports fs ON fs.id=m.from_station_id JOIN airports ts ON ts.id=m.to_station_id "
            "LEFT JOIN users fu ON fu.id=m.from_user_id LEFT JOIN baggage_cases c ON c.id=m.case_id ")
MSG_COLS = ("m.id, m.subject, m.priority, m.created_at, m.read_at, m.ack_at, m.parent_id, m.case_id, c.case_ref, "
            "fs.iata_code AS from_code, ts.iata_code AS to_code, fu.full_name AS from_user")
AGENT_ROLES = ("Baggage Agent", "Station Agent")


def my_station(u, code):
    """Agents are locked to their own station; other roles may look at any station."""
    if u["role"] in AGENT_ROLES and u.get("station_id"):
        return u["station_id"]
    code = s(code, 3).upper()
    return airport_id(code, "station") if code else u.get("station_id")


@api("/api/messages", perm="msg.view")
def api_messages():
    u = current_user()
    box = "outbox" if request.args.get("box") == "outbox" else "inbox"
    stn = my_station(u, request.args.get("station"))
    w, p = [], []
    if stn:
        w.append(("m.to_station_id" if box == "inbox" else "m.from_station_id") + "=?")
        p.append(stn)
    pr = s(request.args.get("priority"), 8).upper()
    if pr in PRIORITIES:
        w.append("m.priority=?")
        p.append(pr)
    if request.args.get("unread") == "1":
        w.append("m.read_at IS NULL")
    qv = s(request.args.get("q"), 60)
    if qv:
        w.append("(" + like("m.subject") + " OR " + like("c.case_ref") + ")")
        p += [lk(qv), lk(qv)]
    where = (" WHERE " + " AND ".join(w)) if w else ""
    res = paged(MSG_FROM, where, p, MSG_COLS, "m.id DESC")
    res["station"] = code_of("airports", stn)
    return jsonify(res)


@api("/api/messages/<int:mid>", perm="msg.view")
def api_message_get(mid):
    u = current_user()
    m = q1("SELECT * FROM station_messages WHERE id=?", (mid,))
    if not m:
        raise ApiError("Message not found", "الرسالة غير موجودة", 404)
    if u["role"] in AGENT_ROLES and u.get("station_id") not in (m["from_station_id"], m["to_station_id"]):
        raise ApiError("Permission denied", "ليست لديك صلاحية لهذا الإجراء", 403)
    root, seen = mid, set()
    while True:
        par = q1("SELECT parent_id FROM station_messages WHERE id=?", (root,))
        if not par or not par["parent_id"] or par["parent_id"] in seen:
            break
        seen.add(root)
        root = par["parent_id"]
    thread = q("WITH RECURSIVE t(id) AS (SELECT CAST(? AS INTEGER) UNION ALL SELECT x.id FROM station_messages x JOIN t ON x.parent_id=t.id) "
               "SELECT m.*, c.case_ref, fs.iata_code AS from_code, ts.iata_code AS to_code, fu.full_name AS from_user, au.full_name AS ack_user "
               + MSG_FROM + "LEFT JOIN users au ON au.id=m.ack_by WHERE m.id IN (SELECT id FROM t) ORDER BY m.created_at, m.id", (root,))
    my = u.get("station_id")
    if "msg.send" in user_perms(u) and (my or u["role"] in ("Administrator", "Supervisor")):
        unread = [t["id"] for t in thread if t["read_at"] is None and (not my or t["to_station_id"] == my)]
        if unread:
            with tx():
                ex("UPDATE station_messages SET read_at=? WHERE id IN (%s)" % ",".join("?" * len(unread)), [now()] + unread)
            for t in thread:
                if t["id"] in unread:
                    t["read_at"] = now()
    return jsonify(thread=thread, current=mid)


@api("/api/messages", ("POST",), perm="msg.send")
def api_message_send():
    u, d = current_user(), body()
    parent, case_id = None, None
    if d.get("parent_id"):
        parent = q1("SELECT * FROM station_messages WHERE id=?", (d.get("parent_id"),))
        if not parent:
            raise ApiError("Original message not found", "الرسالة الأصلية غير موجودة", 404)
    frm = u.get("station_id")
    if parent:
        if frm == parent["to_station_id"]:
            to = parent["from_station_id"]
        elif frm == parent["from_station_id"]:
            to = parent["to_station_id"]
        else:
            frm, to = frm or parent["to_station_id"], parent["from_station_id"]
        case_id = parent["case_id"]
    else:
        frm = frm or airport_id(d.get("from"), "from")
        to = airport_id(d.get("to"), "to")
    if frm == to:
        raise ApiError("Sender and recipient stations must differ", "يجب أن تختلف محطة المرسل عن المستلم", field="to")
    subject = s(d.get("subject"), 150) or (("RE: " + parent["subject"])[:150] if parent else "")
    text = txt(d.get("body"), 4000)
    if len(subject) < 3:
        raise ApiError("Subject is required (3+ characters)", "الموضوع مطلوب (3 أحرف على الأقل)", field="subject")
    if not text:
        raise ApiError("Message text is required", "نص الرسالة مطلوب", field="body")
    ref = s(d.get("case_ref"), 30).upper()
    if ref:
        row = q1("SELECT id FROM baggage_cases WHERE case_ref=?", (ref,))
        if not row:
            raise ApiError("Case reference not found: " + ref, "رقم البلاغ غير موجود: " + ref, field="case_ref")
        case_id = row["id"]
    with tx():
        mid = ex("INSERT INTO station_messages(from_station_id,to_station_id,from_user_id,subject,body,priority,case_id,parent_id,created_at) "
                 "VALUES(?,?,?,?,?,?,?,?,?)",
                 (frm, to, u["id"], subject, text, one_of(d.get("priority"), PRIORITIES, "priority", "NORMAL"), case_id,
                  parent["id"] if parent else None, now())).lastrowid
        audit("MSG_SEND", "message", mid, "%s -> %s: %s" % (code_of("airports", frm), code_of("airports", to), subject), u)
    return jsonify(id=mid), 201


@api("/api/messages/<int:mid>/ack", ("POST",), perm="msg.send")
def api_message_ack(mid):
    u = current_user()
    m = q1("SELECT * FROM station_messages WHERE id=?", (mid,))
    if not m:
        raise ApiError("Message not found", "الرسالة غير موجودة", 404)
    my = u.get("station_id")
    if (my and my != m["to_station_id"]) or (not my and u["role"] not in ("Administrator", "Supervisor")):
        raise ApiError("Only the receiving station can acknowledge", "المحطة المستلمة فقط تستطيع تأكيد الاستلام", 403)
    with tx():
        ex("UPDATE station_messages SET ack_at=COALESCE(ack_at,?), ack_by=COALESCE(ack_by,?), read_at=COALESCE(read_at,?) WHERE id=?",
           (now(), u["id"], now(), mid))
        audit("MSG_ACK", "message", mid, m["subject"], u)
    return jsonify(ok=True)


DELIV_FROM = "FROM delivery_orders d JOIN baggage_cases c ON c.id=d.case_id "
DELIV_SEL = ("d.id, d.order_no, d.case_id, c.case_ref, d.recipient_name, d.address, d.phone, d.courier, d.courier_ref, d.status, "
             "d.proof_type, d.received_by, d.delivered_at, d.created_at")


def deliv_filters(a):
    w, p = [], []
    multi("d.status", a.get("status"), DELIVERY_STATUSES, lambda cond, *v: (w.append(cond), p.extend(v)))
    qv = s(a.get("q"), 60)
    if qv:
        cols = ["d.order_no", "d.recipient_name", "c.case_ref", "d.courier", "d.courier_ref", "d.phone"]
        w.append("(" + " OR ".join(like(x) for x in cols) + ")")
        p += [lk(qv)] * len(cols)
    return (" WHERE " + " AND ".join(w)) if w else "", p


@api("/api/deliveries", perm="delivery.view")
def api_deliveries():
    where, params = deliv_filters(request.args)
    return jsonify(paged(DELIV_FROM, where, params, DELIV_SEL, "d.id DESC"))


@api("/api/deliveries/<int:did>", perm="delivery.view")
def api_delivery_get(did):
    row = q1("SELECT d.*, c.case_ref, c.status AS case_status, u.full_name AS created_by_name FROM delivery_orders d "
             "JOIN baggage_cases c ON c.id=d.case_id LEFT JOIN users u ON u.id=d.created_by WHERE d.id=?", (did,))
    if not row:
        raise ApiError("Delivery order not found", "طلب التسليم غير موجود", 404)
    return jsonify(row)


@api("/api/deliveries", ("POST",), perm="delivery.manage")
def api_delivery_create():
    u, d = current_user(), body()
    try:
        case = load_case(int(d.get("case_id")))
    except (TypeError, ValueError):
        raise ApiError("Case is required", "البلاغ مطلوب", field="case_id")
    ok_status = ("CONFIRMED", "IN_TRANSIT", "ARRIVED") + (("OPEN",) if case["case_type"] in ("DELAYED", "DAMAGED") else ())
    if case["case_type"] == "FOUND" or case["status"] not in ok_status:
        raise ApiError("The bag must be confirmed or located before a delivery can be arranged",
                       "يجب تأكيد الحقيبة أو تحديد مكانها قبل ترتيب التسليم", 409)
    if q1("SELECT 1 x FROM delivery_orders WHERE case_id=? AND status IN ('PENDING','OUT_FOR_DELIVERY')", (case["id"],)):
        raise ApiError("This case already has an active delivery order", "يوجد طلب تسليم نشط لهذا البلاغ", 409)
    name, addr, phone = s(d.get("recipient_name"), 120), s(d.get("address"), 300), s(d.get("phone"), 25)
    if len(name) < 2:
        raise ApiError("Recipient name is required", "اسم المستلم مطلوب", field="recipient_name")
    if len(addr) < 6:
        raise ApiError("Delivery address is required", "عنوان التسليم مطلوب", field="address")
    if not RE_PHONE.match(phone):
        raise ApiError("Invalid phone number", "رقم هاتف غير صالح", field="phone")
    courier = s(d.get("courier"), 60)
    if len(courier) < 2:
        raise ApiError("Courier company is required", "شركة التوصيل مطلوبة", field="courier")
    with tx():
        did = ex("INSERT INTO delivery_orders(order_no,case_id,recipient_name,address,phone,courier,courier_ref,status,created_by,created_at,updated_at) "
                 "VALUES(?,?,?,?,?,?,?,'PENDING',?,?,?)", ("TMP" + secrets.token_hex(5), case["id"], name, addr, phone, courier,
                                                          s(d.get("courier_ref"), 40), u["id"], now(), now())).lastrowid
        no = "DLV%s%05d" % (today().replace("-", "")[2:], did)
        ex("UPDATE delivery_orders SET order_no=? WHERE id=?", (no, did))
        add_event(case["id"], "NOTE", u.get("station_id") or case["station_id"], None, "Delivery order %s created (%s)" % (no, courier), u)
        audit("DELIVERY_CREATE", "delivery", did, "%s %s" % (no, case["case_ref"]), u)
    return jsonify(id=did, order_no=no), 201


@api("/api/deliveries/<int:did>/status", ("POST",), perm="delivery.manage")
def api_delivery_status(did):
    u, d = current_user(), body()
    row = q1("SELECT * FROM delivery_orders WHERE id=?", (did,))
    if not row:
        raise ApiError("Delivery order not found", "طلب التسليم غير موجود", 404)
    new = one_of(d.get("status"), DELIVERY_STATUSES, "status")
    if new not in DELIVERY_FLOW[row["status"]]:
        raise ApiError("Cannot move from %s to %s" % (row["status"], new), "لا يمكن الانتقال من %s إلى %s" % (row["status"], new), 409)
    case = load_case(row["case_id"])
    received = proof = note = sig = ""
    if new == "DELIVERED":
        received = s(d.get("received_by"), 120)
        if len(received) < 2:
            raise ApiError("Name of the person who received the bag is required", "اسم المستلم الفعلي مطلوب", field="received_by")
        proof = one_of(d.get("proof_type"), PROOF_TYPES, "proof_type")
        note, sig = txt(d.get("proof_note"), 300), str(d.get("signature") or "")
        if proof == "SIGNATURE":
            if not sig.startswith("data:image/png;base64,") or len(sig) > 400000:
                raise ApiError("A signature is required as proof", "التوقيع مطلوب كإثبات تسليم", field="signature")
        elif not note:
            raise ApiError("Enter the ID number / code used as proof", "أدخل رقم الهوية/الرمز المستخدم كإثبات", field="proof_note")
    apt = u.get("station_id") or case["station_id"]
    with tx():
        ex("UPDATE delivery_orders SET status=?, updated_at=?, proof_type=?, proof_note=?, received_by=?, signature=?, delivered_at=? WHERE id=?",
           (new, now(), proof or row["proof_type"], note or row["proof_note"], received or row["received_by"],
            sig or row["signature"], now() if new == "DELIVERED" else row["delivered_at"], did))
        if new == "DELIVERED":
            add_event(case["id"], "DELIVERED", apt, "DELIVERED", "Order %s delivered to %s (proof: %s)" % (row["order_no"], received, proof), u)
            for fb in q("SELECT fb.id, fb.case_id FROM baggage_matches m JOIN found_baggage fb ON fb.id=m.found_id "
                        "WHERE m.case_id=? AND m.status='CONFIRMED'", (case["id"],)):
                ex("UPDATE found_baggage SET status='DELIVERED', updated_at=? WHERE id=?", (now(), fb["id"]))
                add_event(fb["case_id"], "DELIVERED", apt, "DELIVERED", "Delivered with case %s" % case["case_ref"], u)
        else:
            add_event(case["id"], "NOTE", apt, None, "Delivery %s: %s" % (row["order_no"], new.replace("_", " ").lower()), u)
        audit("DELIVERY_" + new, "delivery", did, row["order_no"], u)
    return jsonify(ok=True)


# ======================================================================
# 9. API: reports, users, audit, reference data, exports
# ======================================================================
def report_data(a):
    df, dt = pdate(a.get("date_from"), "date_from", False, True), pdate(a.get("date_to"), "date_to", False, True)
    w, p = ["1=1"], []
    if df:
        w.append("date(c.created_at) >= ?")
        p.append(df)
    if dt:
        w.append("date(c.created_at) <= ?")
        p.append(dt)
    where = " AND ".join(w)
    t = q1("SELECT COUNT(*) total, SUM(CASE WHEN c.case_type='MISSING' THEN 1 ELSE 0 END) missing, SUM(CASE WHEN c.case_type='DELAYED' THEN 1 ELSE 0 END) delayed, SUM(CASE WHEN c.case_type='DAMAGED' THEN 1 ELSE 0 END) damaged, "
           "SUM(CASE WHEN c.case_type='FOUND' THEN 1 ELSE 0 END) found, SUM(CASE WHEN c.status IN ('DELIVERED','CLOSED') THEN 1 ELSE 0 END) resolved, "
           "SUM(CASE WHEN c.status NOT IN ('DELIVERED','CLOSED') AND c.due_date < date('now') THEN 1 ELSE 0 END) overdue FROM baggage_cases c WHERE " + where, p)
    avg = q1("SELECT AVG((julianday(c.closed_at)-julianday(c.created_at))*24) h FROM baggage_cases c WHERE c.closed_at IS NOT NULL AND " + where, p)
    return {
        "range": {"from": df, "to": dt},
        "totals": {k: (v or 0) for k, v in t.items()},
        "avg_close_hours": round(avg["h"], 1) if avg and avg["h"] is not None else None,
        "by_airline": q("SELECT al.iata_code AS code, al.name, COUNT(*) total, SUM(CASE WHEN c.case_type='MISSING' THEN 1 ELSE 0 END) missing, SUM(CASE WHEN c.case_type='DELAYED' THEN 1 ELSE 0 END) delayed, "
                        "SUM(CASE WHEN c.case_type='DAMAGED' THEN 1 ELSE 0 END) damaged, SUM(CASE WHEN c.status IN ('DELIVERED','CLOSED') THEN 1 ELSE 0 END) resolved FROM baggage_cases c "
                        "JOIN passengers p ON p.id=c.passenger_id JOIN airlines al ON al.id=p.airline_id WHERE " + where +
                        " GROUP BY al.id ORDER BY total DESC", p),
        "by_station": q("SELECT st.iata_code AS code, st.name, COUNT(*) total, SUM(CASE WHEN c.case_type='FOUND' THEN 1 ELSE 0 END) found, "
                        "SUM(CASE WHEN c.case_type<>'FOUND' THEN 1 ELSE 0 END) lost, SUM(CASE WHEN c.status IN ('DELIVERED','CLOSED') THEN 1 ELSE 0 END) resolved, "
                        "SUM(CASE WHEN c.status NOT IN ('DELIVERED','CLOSED') AND c.due_date < date('now') THEN 1 ELSE 0 END) overdue FROM baggage_cases c "
                        "JOIN airports st ON st.id=c.station_id WHERE " + where + " GROUP BY st.id ORDER BY total DESC", p),
        "matrix": q("SELECT c.case_type, c.status, COUNT(*) n FROM baggage_cases c WHERE " + where + " GROUP BY c.case_type, c.status", p)}


@api("/api/reports/summary", perm="report.view")
def api_report():
    return jsonify(report_data(request.args))


def user_rows():
    rows = q("SELECT u.id, u.username, u.full_name, u.email, u.role, a.iata_code AS station, u.is_active, u.last_login, "
             "u.created_at, u.perms_json FROM users u LEFT JOIN airports a ON a.id=u.station_id ORDER BY u.username")
    for r in rows:
        r["custom_perms"] = json.loads(r["perms_json"]) if r["perms_json"] else None
        del r["perms_json"]
    return rows


@api("/api/users", perm="user.manage")
def api_users():
    return jsonify(rows=user_rows())


def clean_user(d, creating):
    out = {}
    if creating:
        out["username"] = s(d.get("username"), 30)
        if not RE_USER.match(out["username"]):
            raise ApiError("Username: 3-30 letters, digits, . _ -", "اسم المستخدم: 3-30 حرفًا/رقمًا أو . _ -", field="username")
    out["full_name"] = s(d.get("full_name"), 100)
    if len(out["full_name"]) < 2:
        raise ApiError("Full name is required", "الاسم الكامل مطلوب", field="full_name")
    out["email"] = s(d.get("email"), 120)
    if out["email"] and not RE_EMAIL.match(out["email"]):
        raise ApiError("Invalid e-mail address", "بريد إلكتروني غير صالح", field="email")
    out["role"] = one_of(d.get("role"), [r.upper() for r in ROLES], "role")
    out["role"] = next(r for r in ROLES if r.upper() == out["role"])
    out["station_id"] = airport_id(d.get("station"), "station", out["role"] in AGENT_ROLES)
    perms = d.get("perms")
    if perms is None or out["role"] == "Administrator":
        out["perms_json"] = None
    else:
        if not isinstance(perms, list) or any(x not in PERMS for x in perms):
            raise ApiError("Invalid permission list", "قائمة صلاحيات غير صالحة", field="perms")
        out["perms_json"] = json.dumps(sorted(set(perms)))
    return out


def admins_left(excluding=None):
    return q1("SELECT COUNT(*) n FROM users WHERE role='Administrator' AND is_active=1 AND id<>?", (excluding or 0,))["n"]


@api("/api/users", ("POST",), perm="user.manage")
def api_user_create():
    u, d = current_user(), body()
    c = clean_user(d, True)
    pw = str(d.get("password") or "")
    generated = not pw
    if generated:
        pw = gen_password()
    else:
        check_policy(pw, "password")
    with tx():
        uid = ex("INSERT INTO users(username,full_name,email,role,station_id,password_hash,is_active,perms_json,created_at) VALUES(?,?,?,?,?,?,1,?,?)",
                 (c["username"], c["full_name"], c["email"], c["role"], c["station_id"], hash_pw(pw), c["perms_json"], now())).lastrowid
        audit("USER_CREATE", "user", uid, "%s (%s)" % (c["username"], c["role"]), u)
    return jsonify(id=uid, password=pw if generated else None), 201


@api("/api/users/<int:uid>", ("PUT",), perm="user.manage")
def api_user_update(uid):
    u, d = current_user(), body()
    row = q1("SELECT * FROM users WHERE id=?", (uid,))
    if not row:
        raise ApiError("User not found", "المستخدم غير موجود", 404)
    c = clean_user(d, False)
    active = 1 if d.get("is_active", True) else 0
    if uid == u["id"] and (c["role"] != "Administrator" or not active):
        raise ApiError("You cannot demote or deactivate your own account", "لا يمكنك تخفيض أو تعطيل حسابك", 409)
    if row["role"] == "Administrator" and (c["role"] != "Administrator" or not active) and admins_left(uid) < 1:
        raise ApiError("At least one active Administrator is required", "يجب بقاء مدير نشط واحد على الأقل", 409)
    with tx():
        ex("UPDATE users SET full_name=?, email=?, role=?, station_id=?, perms_json=?, is_active=? WHERE id=?",
           (c["full_name"], c["email"], c["role"], c["station_id"], c["perms_json"], active, uid))
        audit("USER_UPDATE", "user", uid, "%s role=%s active=%s custom_perms=%s" % (row["username"], c["role"], active, bool(c["perms_json"])), u,
              old=snap_user_old(row), new=snap_user_new(c, active))
    return jsonify(ok=True)


@api("/api/users/<int:uid>/reset-password", ("POST",), perm="user.manage")
def api_user_reset(uid):
    u = current_user()
    row = q1("SELECT username FROM users WHERE id=?", (uid,))
    if not row:
        raise ApiError("User not found", "المستخدم غير موجود", 404)
    pw = gen_password()
    with tx():
        ex("UPDATE users SET password_hash=? WHERE id=?", (hash_pw(pw), uid))
        audit("USER_PASSWORD_RESET", "user", uid, row["username"], u)
    return jsonify(password=pw)


def audit_filters(a):
    w, p = [], []
    qv = s(a.get("q"), 60)
    if qv:
        w.append("(" + " OR ".join(like(x) for x in ("a.details", "a.entity", "a.action")) + ")")
        p += [lk(qv)] * 3
    if s(a.get("action"), 40):
        w.append("a.action=?")
        p.append(s(a.get("action"), 40).upper())
    if s(a.get("user"), 40):
        w.append(like("a.username"))
        p.append(lk(s(a.get("user"), 40)))
    df, dt = pdate(a.get("date_from"), "date_from", False, True), pdate(a.get("date_to"), "date_to", False, True)
    if df:
        w.append("date(a.created_at) >= ?")
        p.append(df)
    if dt:
        w.append("date(a.created_at) <= ?")
        p.append(dt)
    return (" WHERE " + " AND ".join(w)) if w else "", p


@api("/api/audit", perm="audit.view")
def api_audit():
    where, params = audit_filters(request.args)
    res = paged("FROM audit_logs a", where, params, "a.id, a.username, a.action, a.entity, a.entity_id, a.details, a.ip, a.created_at, a.station, a.result, a.section", "a.id DESC")
    res["actions"] = [r["action"] for r in q("SELECT DISTINCT action FROM audit_logs ORDER BY action")]
    return jsonify(res)


@api("/api/refdata/airlines", ("POST",), perm="refdata.manage")
def api_ref_airline():
    u, d = current_user(), body()
    code, name = s(d.get("iata_code"), 2).upper(), s(d.get("name"), 60)
    if not RE_IATA2.match(code):
        raise ApiError("Airline code: 2 letters/digits", "رمز شركة الطيران: حرفان/رقمان", field="iata_code")
    if len(name) < 2:
        raise ApiError("Name is required", "الاسم مطلوب", field="name")
    with tx():
        if q1("SELECT id FROM airlines WHERE iata_code=?", (code,)):
            ex("UPDATE airlines SET name=?, country=? WHERE iata_code=?", (name, s(d.get("country"), 40), code))
        else:
            ex("INSERT INTO airlines(iata_code,name,country,status,created_at,created_by,created_by_name) VALUES(?,?,?,?,?,?,?)",
               (code, name, s(d.get("country"), 40), "ACTIVE", now(), u["id"], u["full_name"]))
        audit("REFDATA_AIRLINE", "airline", None, "%s %s" % (code, name), u)
    return jsonify(ok=True)


@api("/api/refdata/airports", ("POST",), perm="refdata.manage")
def api_ref_airport():
    u, d = current_user(), body()
    code, name = s(d.get("iata_code"), 3).upper(), s(d.get("name"), 80)
    if not RE_IATA3.match(code):
        raise ApiError("Airport code: 3 letters", "رمز المطار: 3 أحرف", field="iata_code")
    if len(name) < 2:
        raise ApiError("Name is required", "الاسم مطلوب", field="name")
    with tx():
        if q1("SELECT id FROM airports WHERE iata_code=?", (code,)):
            ex("UPDATE airports SET name=?, city=?, country=? WHERE iata_code=?", (name, s(d.get("city"), 60), s(d.get("country"), 40), code))
        else:
            ex("INSERT INTO airports(iata_code,name,city,country) VALUES(?,?,?,?)", (code, name, s(d.get("city"), 60), s(d.get("country"), 40)))
        audit("REFDATA_AIRPORT", "airport", None, "%s %s" % (code, name), u)
    return jsonify(ok=True)


# ======================================================================
# 8b. AIRLINE MANAGEMENT + EMPLOYEE ACTIVITY MONITORING
# ======================================================================
def get_setting(key, default=None):
    r = q1("SELECT value FROM settings WHERE key=?", (key,))
    return r["value"] if r else default


def idle_seconds():
    try:
        return max(60, int(get_setting("idle_seconds", "600")))
    except ValueError:
        return 600


def _ts(v):
    try:
        return datetime.strptime(v, "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc).timestamp()
    except (TypeError, ValueError):
        return 0


def start_work_session(u):
    t = now()
    cur = ex("INSERT INTO work_sessions(user_id,username,station,started_at,last_activity_at) VALUES(?,?,?,?,?)",
             (u["id"], u["username"], u.get("station_code") or "", t, t))
    session["wsid"] = cur.lastrowid


def end_work_session(reason):
    if session.get("wsid"):
        ex("UPDATE work_sessions SET ended_at=?, end_reason=? WHERE id=? AND ended_at IS NULL", (now(), reason, session["wsid"]))


def touch_activity(u):
    """Real interaction timer: time between two interactions counts as ACTIVE if it is within the idle
    threshold, otherwise as IDLE. Background polling never counts."""
    if request.endpoint in ("api_notifications",):
        return
    wid = session.get("wsid")
    ws = q1("SELECT id,last_activity_at FROM work_sessions WHERE id=? AND user_id=? AND ended_at IS NULL",
            (wid, u["id"])) if wid else None
    if not ws:
        start_work_session(u)
        return
    t = now()
    gap = _ts(t) - _ts(ws["last_activity_at"])
    if gap < 1:
        return
    col = "active_seconds" if gap <= idle_seconds() else "idle_seconds"
    ex("UPDATE work_sessions SET last_activity_at=?, %s=%s+? WHERE id=?" % (col, col), (t, int(gap), ws["id"]))


def log_fail(msg):
    """Record a failed / refused write operation (the transaction has already been rolled back)."""
    try:
        u = current_user()
        if u and request.method in ("POST", "PUT", "DELETE", "PATCH") and request.endpoint != "api_login":
            with tx():
                audit("FAILED_OPERATION", "", None, "%s %s: %s" % (request.method, request.path, msg), u, result="FAIL")
    except Exception:
        app.logger.exception("could not log failed operation")


SENSITIVE = ("password", "hash", "secret", "token", "csrf")


def redact(d):
    out = {}
    for k, v in (d or {}).items():
        if any(x in k.lower() for x in SENSITIVE):
            continue
        out[k] = v
    return out


def diff(o, n):
    ks = [k for k in n if o.get(k) != n.get(k)]
    return {k: o.get(k) for k in ks}, {k: n.get(k) for k in ks}


def snap_case(cid):
    r = q1("SELECT c.priority, c.notes, c.damage_description AS damage, p.full_name AS passenger, p.phone, p.email, "
           "p.booking_ref, p.ticket_number, al.iata_code AS airline, f.flight_number AS flight, f.flight_date "
           "FROM baggage_cases c LEFT JOIN passengers p ON p.id=c.passenger_id LEFT JOIN airlines al ON al.id=p.airline_id "
           "LEFT JOIN flights f ON f.id=c.flight_id WHERE c.id=?", (cid,)) or {}
    r["bags"] = "; ".join("%s/%s/%s/%s" % (x["tag_number"], x["color"], x["bag_type"], x["brand"])
                          for x in q("SELECT tag_number,color,bag_type,brand FROM baggage_items WHERE case_id=? ORDER BY id", (cid,)))
    return r


def snap_found(fid):
    return q1("SELECT fb.tag_number, fb.color, fb.bag_type, fb.size, fb.brand, fb.weight_kg, fb.description, fb.flight_number, "
              "fb.flight_date, fb.found_date, fb.owner_hint, fb.storage_location, al.iata_code AS airline "
              "FROM found_baggage fb LEFT JOIN airlines al ON al.id=fb.airline_id WHERE fb.id=?", (fid,)) or {}


def snap_user_old(row):
    return {"full_name": row["full_name"], "email": row["email"], "role": row["role"], "station_id": row["station_id"],
            "active": row["is_active"], "permissions": row["perms_json"]}


def snap_user_new(c, active):
    return {"full_name": c["full_name"], "email": c["email"], "role": c["role"], "station_id": c["station_id"],
            "active": active, "permissions": c["perms_json"]}


# ---- airline management -------------------------------------------------
AL_SEL = ("SELECT a.id, a.iata_code, a.name, a.country, a.phone, a.email, a.status, a.created_at, a.created_by_name, "
          "(SELECT COUNT(*) FROM passengers p WHERE p.airline_id=a.id)+(SELECT COUNT(*) FROM flights f WHERE f.airline_id=a.id)"
          "+(SELECT COUNT(*) FROM found_baggage b WHERE b.airline_id=a.id) AS used FROM airlines a")


def al_row(aid):
    r = q1(AL_SEL + " WHERE a.id=?", (aid,))
    if not r:
        raise ApiError("Airline not found", "شركة الطيران غير موجودة", 404)
    return r


def clean_airline(d, aid=None):
    code = s(d.get("iata_code"), 2).upper()
    if not RE_IATA2.match(code):
        raise ApiError("Airline code: 2 letters/digits", "رمز شركة الطيران: حرفان/رقمان", field="iata_code")
    name = s(d.get("name"), 80)
    if len(name) < 2:
        raise ApiError("Official name is required", "الاسم الرسمي مطلوب", field="name")
    phone, email = s(d.get("phone"), 25), s(d.get("email"), 80)
    if phone and not RE_PHONE.match(phone):
        raise ApiError("Invalid phone number", "رقم التواصل غير صالح", field="phone")
    if email and not RE_EMAIL.match(email):
        raise ApiError("Invalid email address", "البريد الإلكتروني غير صالح", field="email")
    dup = q1("SELECT id FROM airlines WHERE iata_code=?" + (" AND id<>?" if aid else ""), (code, aid) if aid else (code,))
    if dup:
        raise ApiError("This airline code is already registered", "رمز الشركة مسجل مسبقًا", 409, field="iata_code")
    return {"iata_code": code, "name": name, "country": s(d.get("country"), 40), "phone": phone, "email": email}


@api("/api/airlines", perm="airline.view")
def api_airlines():
    w, p = [], []
    qv = s(request.args.get("q"), 60)
    if qv:
        w.append("(" + " OR ".join(like(x) for x in ("a.iata_code", "a.name", "a.country", "a.email")) + ")")
        p += [lk(qv)] * 4
    st = s(request.args.get("status"), 10).upper()
    if st in ("ACTIVE", "SUSPENDED"):
        w.append("a.status=?")
        p.append(st)
    rows = q(AL_SEL + ((" WHERE " + " AND ".join(w)) if w else "") + " ORDER BY a.iata_code", p)
    return jsonify(rows=rows, total=len(rows))


@api("/api/airlines", ("POST",), perm="airline.manage")
def api_airline_create():
    u, c = current_user(), clean_airline(body())
    with tx():
        aid = ex("INSERT INTO airlines(iata_code,name,country,phone,email,status,created_at,created_by,created_by_name) "
                 "VALUES(?,?,?,?,?,'ACTIVE',?,?,?)", (c["iata_code"], c["name"], c["country"], c["phone"], c["email"],
                                                      now(), u["id"], u["full_name"])).lastrowid
        audit("AIRLINE_CREATE", "airline", aid, "%s %s" % (c["iata_code"], c["name"]), u, new=c)
    return jsonify(ok=True, id=aid)


@api("/api/airlines/<int:aid>", ("PUT",), perm="airline.manage")
def api_airline_update(aid):
    u, old = current_user(), al_row(aid)
    c = clean_airline(body(), aid)
    with tx():
        ex("UPDATE airlines SET iata_code=?,name=?,country=?,phone=?,email=?,updated_at=? WHERE id=?",
           (c["iata_code"], c["name"], c["country"], c["phone"], c["email"], now(), aid))
        o, n = diff(old, c)
        audit("AIRLINE_UPDATE", "airline", aid, "%s %s" % (c["iata_code"], c["name"]), u, old=o, new=n)
    return jsonify(ok=True)


def _al_status(aid, new, action):
    u, row = current_user(), al_row(aid)
    if row["status"] == new:
        raise ApiError("Airline is already " + new.lower(), "الحالة كما هي بالفعل", 409)
    with tx():
        ex("UPDATE airlines SET status=?, updated_at=? WHERE id=?", (new, now(), aid))
        audit(action, "airline", aid, "%s %s" % (row["iata_code"], row["name"]), u, old={"status": row["status"]}, new={"status": new})
    return jsonify(ok=True)


@api("/api/airlines/<int:aid>/suspend", ("POST",), perm="airline.manage")
def api_airline_suspend(aid):
    return _al_status(aid, "SUSPENDED", "AIRLINE_SUSPEND")


@api("/api/airlines/<int:aid>/activate", ("POST",), perm="airline.manage")
def api_airline_activate(aid):
    return _al_status(aid, "ACTIVE", "AIRLINE_ACTIVATE")


@api("/api/airlines/<int:aid>", ("DELETE",), perm="airline.delete")
def api_airline_delete(aid):
    u, row = current_user(), al_row(aid)
    if row["used"]:
        raise ApiError("This airline is linked to reports, flights or found bags and cannot be deleted. Suspend it instead.",
                       "الشركة مرتبطة ببلاغات أو رحلات أو حقائب ولا يمكن حذفها. أوقفها بدلًا من ذلك.", 409)
    with tx():
        ex("DELETE FROM airlines WHERE id=?", (aid,))
        audit("AIRLINE_DELETE", "airline", aid, "%s %s" % (row["iata_code"], row["name"]), u,
              old={k: row[k] for k in ("iata_code", "name", "country", "phone", "email", "status")})
    return jsonify(ok=True)


# ---- activity monitoring --------------------------------------------------
def act_scope(u):
    if has_perm(u, "activity.all"):
        return "all", None
    if has_perm(u, "activity.team") and u.get("station_id"):
        return "team", u["station_id"]
    return "self", u["id"]


def scope_sql(u, alias="u"):
    k, v = act_scope(u)
    if k == "all":
        return "1=1", []
    return ("%s.station_id=?" if k == "team" else "%s.id=?") % alias, [v]


def act_log_where(u, a):
    sc, sp = scope_sql(u, "x")
    w, p = ["a.user_id IN (SELECT x.id FROM users x WHERE %s)" % sc], list(sp)
    uf = s(a.get("user"), 40)
    if uf.isdigit():
        w.append("a.user_id=?")
        p.append(int(uf))
    elif uf:
        w.append("(" + like("a.username") + ")")
        p.append(lk(uf))
    for col, key, n in (("a.station", "station", 3), ("a.role", "role", 30), ("a.action", "action", 40), ("a.result", "result", 4)):
        v = s(a.get(key), n)
        if v:
            w.append(col + "=?")
            p.append(v.upper() if key in ("station", "action", "result") else v)
    qv = s(a.get("q"), 60)
    if qv:
        w.append("(" + " OR ".join(like(x) for x in ("a.details", "a.entity", "a.section")) + ")")
        p += [lk(qv)] * 3
    df, dt_ = pdate(a.get("date_from"), "date_from", False, True), pdate(a.get("date_to"), "date_to", False, True)
    if df:
        w.append("date(a.created_at) >= ?")
        p.append(df)
    if dt_:
        w.append("date(a.created_at) <= ?")
        p.append(dt_)
    return " WHERE " + " AND ".join(w), p


@api("/api/activity/log")
def api_act_log():
    u = current_user()
    where, params = act_log_where(u, request.args)
    res = paged("FROM audit_logs a", where, params,
                "a.id, a.user_id, a.username, a.role, a.station, a.section, a.action, a.entity, a.entity_id, a.details, "
                "a.result, a.old_value, a.new_value, a.created_at", "a.id DESC")
    sc, sp = scope_sql(u)
    res["actions"] = [r["action"] for r in q("SELECT DISTINCT action FROM audit_logs ORDER BY action")]
    res["users"] = q("SELECT u.id, u.full_name, u.username FROM users u WHERE " + sc + " ORDER BY u.full_name", sp)
    res["scope"] = act_scope(u)[0]
    return jsonify(res)


def overdue_count(df, dt_, ids):
    """Open cases touched by these users in the window that are already past their due period."""
    if not ids:
        return {}
    rows = q("SELECT DISTINCT e.user_id, c.id, c.case_type, c.created_at FROM baggage_events e JOIN baggage_cases c ON c.id=e.case_id "
             "WHERE date(e.event_time) BETWEEN ? AND ? AND c.status NOT IN ('DELIVERED','CLOSED') AND e.user_id IN (%s)"
             % ",".join("?" * len(ids)), [df, dt_] + ids)
    out, t = {}, time.time()
    for r in rows:
        if t - _ts(r["created_at"]) > OVERDUE_DAYS.get(r["case_type"], 14) * 86400:
            out[r["user_id"]] = out.get(r["user_id"], 0) + 1
    return out


def user_metrics(df, dt_, ids):
    if not ids:
        return {}
    ph, M = ",".join("?" * len(ids)), {i: {"ops": 0, "created": 0, "matches": 0, "delivered": 0, "failed": 0, "handled": 0,
                                           "closed_n": 0, "avg_hours": None, "logged": 0, "active": 0, "idle": 0, "review": 0}
                                       for i in ids}
    for r in q("SELECT user_id, SUM(CASE WHEN result='OK' AND action NOT IN ('LOGIN','LOGOUT','FAILED_OPERATION') THEN 1 ELSE 0 END) ops, "
               "SUM(CASE WHEN action='CASE_CREATE' AND result='OK' THEN 1 ELSE 0 END) created, SUM(CASE WHEN action IN ('MATCH_CONFIRM','MATCH_REJECT','MATCH_MANUAL') THEN 1 ELSE 0 END) matches, "
               "SUM(CASE WHEN action='DELIVERY_DELIVERED' THEN 1 ELSE 0 END) delivered, SUM(CASE WHEN result='FAIL' THEN 1 ELSE 0 END) failed FROM audit_logs "
               "WHERE date(created_at) BETWEEN ? AND ? AND user_id IN (%s) GROUP BY user_id" % ph, [df, dt_] + ids):
        M[r["user_id"]].update({k: r[k] or 0 for k in ("ops", "created", "matches", "delivered", "failed")})
    for r in q("SELECT user_id, COUNT(DISTINCT case_id) n FROM baggage_events WHERE date(event_time) BETWEEN ? AND ? "
               "AND event_type<>'REPORTED' AND user_id IN (%s) GROUP BY user_id" % ph, [df, dt_] + ids):
        M[r["user_id"]]["handled"] = r["n"]
    for r in q("SELECT e.user_id, COUNT(*) n, AVG((julianday(e.event_time)-julianday(c.created_at))*24) h FROM baggage_events e "
               "JOIN baggage_cases c ON c.id=e.case_id WHERE e.event_type='CLOSED' AND date(e.event_time) BETWEEN ? AND ? "
               "AND e.user_id IN (%s) GROUP BY e.user_id" % ph, [df, dt_] + ids):
        M[r["user_id"]].update(closed_n=r["n"], avg_hours=round(r["h"], 1) if r["h"] is not None else None)
    for r in q("SELECT user_id, SUM(active_seconds) a, SUM(idle_seconds) i, SUM(CAST((julianday(COALESCE(ended_at,last_activity_at))"
               "-julianday(started_at))*86400 AS INTEGER)) l FROM work_sessions WHERE date(started_at) BETWEEN ? AND ? "
               "AND user_id IN (%s) GROUP BY user_id" % ph, [df, dt_] + ids):
        M[r["user_id"]].update(active=r["a"] or 0, idle=r["i"] or 0, logged=r["l"] or 0)
    for uid, n in overdue_count(df, dt_, ids).items():
        M[uid]["review"] = n
    return M


def close_stale_sessions():
    with tx():
        ex("UPDATE work_sessions SET ended_at=last_activity_at, end_reason='TIMEOUT' WHERE ended_at IS NULL "
           "AND last_activity_at < datetime('now', ?)", ("-%d minutes" % IDLE_MINUTES,))


@api("/api/activity/overview")
def api_act_overview():
    u = current_user()
    close_stale_sessions()
    day = pdate(request.args.get("date"), "date", False, True) or today()
    sc, sp = scope_sql(u)
    w, p = [sc], list(sp)
    st, role, nm = s(request.args.get("station"), 3).upper(), s(request.args.get("role"), 30), s(request.args.get("user"), 40)
    if st:
        w.append("ap.iata_code=?")
        p.append(st)
    if role in ROLES:
        w.append("u.role=?")
        p.append(role)
    if nm:
        w.append("(" + like("u.full_name") + " OR " + like("u.username") + ")")
        p += [lk(nm)] * 2
    users = q("SELECT u.id,u.username,u.full_name,u.role,u.is_active,u.last_login,ap.iata_code AS station FROM users u "
              "LEFT JOIN airports ap ON ap.id=u.station_id WHERE " + " AND ".join(w) + " ORDER BY u.full_name", p)
    ids = [x["id"] for x in users]
    M = user_metrics(day, day, ids)
    last = {}
    if ids:
        ph = ",".join("?" * len(ids))
        for r in q("SELECT w.user_id, w.started_at, w.last_activity_at, w.ended_at FROM work_sessions w JOIN "
                   "(SELECT user_id, MAX(id) mid FROM work_sessions WHERE user_id IN (%s) GROUP BY user_id) m ON m.mid=w.id" % ph, ids):
            last[r["user_id"]] = r
        lo = {r["user_id"]: r["lo"] for r in q("SELECT user_id, MAX(ended_at) lo FROM work_sessions WHERE end_reason='LOGOUT' "
                                               "AND user_id IN (%s) GROUP BY user_id" % ph, ids)}
    else:
        lo = {}
    idle, sess, t = idle_seconds(), IDLE_MINUTES * 60, time.time()
    summ = {"online": 0, "idle": 0, "offline": 0}
    for x in users:
        ws = last.get(x["id"])
        status = "OFFLINE"
        if ws and not ws["ended_at"]:
            gap = t - _ts(ws["last_activity_at"])
            status = "ONLINE" if gap <= idle else ("IDLE" if gap <= sess else "OFFLINE")
        summ[status.lower()] += 1
        x.update(M[x["id"]], status=status, last_activity=ws["last_activity_at"] if ws else None, last_logout=lo.get(x["id"]))
    return jsonify(rows=users, date=day, summary=summ, scope=act_scope(u)[0],
                   settings={"idle_minutes": idle // 60, "retention_days": int(get_setting("audit_retention_days", "0") or 0)})


def _window(period, date):
    n = {"day": 1, "week": 7, "month": 30}[period]
    end = datetime.strptime(date, "%Y-%m-%d").date()
    start = end - timedelta(days=n - 1)
    pe = start - timedelta(days=1)
    return start.isoformat(), end.isoformat(), (pe - timedelta(days=n - 1)).isoformat(), pe.isoformat()


def _tot(M):
    keys = ("ops", "created", "matches", "delivered", "failed", "handled", "review", "logged", "active", "idle", "closed_n")
    t = {k: sum(m[k] for m in M.values()) for k in keys}
    cn = sum(m["closed_n"] for m in M.values())
    t["avg_hours"] = round(sum((m["avg_hours"] or 0) * m["closed_n"] for m in M.values()) / cn, 1) if cn else None
    return t


@api("/api/activity/report")
def api_act_report():
    u = current_user()
    period = s(request.args.get("period"), 5) or "day"
    if period not in ("day", "week", "month"):
        raise ApiError("Invalid period", "فترة غير صالحة", field="period")
    date = pdate(request.args.get("date"), "date", False, True) or today()
    df, dt_, pdf, pdt = _window(period, date)
    sc, sp = scope_sql(u)
    w, p = [sc], list(sp)
    st, uid = s(request.args.get("station"), 3).upper(), s(request.args.get("user"), 12)
    if st:
        w.append("ap.iata_code=?")
        p.append(st)
    if uid.isdigit():
        w.append("u.id=?")
        p.append(int(uid))
    users = q("SELECT u.id,u.full_name,u.username,u.role,u.station_id,ap.iata_code AS station FROM users u "
              "LEFT JOIN airports ap ON ap.id=u.station_id WHERE " + " AND ".join(w) + " ORDER BY u.full_name", p)
    ids = [x["id"] for x in users]
    cur, prev = user_metrics(df, dt_, ids), user_metrics(pdf, pdt, ids)
    open_by_st = {r["station_id"]: r["n"] for r in q("SELECT station_id, COUNT(*) n FROM baggage_cases WHERE status NOT IN "
                                                       "('DELIVERED','CLOSED') GROUP BY station_id")}
    for x in users:   # workload context: open cases at the employee's station, so output is read against available work
        x.update(cur[x["id"]], station_open=open_by_st.get(x["station_id"], 0))
    return jsonify(period=period, window={"from": df, "to": dt_}, previous={"from": pdf, "to": pdt},
                   current=_tot(cur), prev=_tot(prev), rows=users, scope=act_scope(u)[0])


@api("/api/activity/ping", ("POST",))
def api_act_ping():
    return jsonify(ok=True)    # touch_activity() already ran in the request wrapper


@api("/api/activity/settings", ("POST",), perm="activity.manage")
def api_act_settings():
    u, d = current_user(), body()
    try:
        im, rd = int(d.get("idle_minutes")), int(d.get("retention_days") or 0)
    except (TypeError, ValueError):
        raise ApiError("Numbers are required", "أدخل أرقامًا صحيحة")
    if not 1 <= im <= 120:
        raise ApiError("Idle threshold: 1 to 120 minutes", "حد الخمول: من 1 إلى 120 دقيقة", field="idle_minutes")
    if rd != 0 and not 30 <= rd <= 3650:
        raise ApiError("Retention: 0 (keep forever) or 30 to 3650 days", "مدة الاحتفاظ: 0 (دائمًا) أو من 30 إلى 3650 يومًا", field="retention_days")
    with tx():
        for k, v in (("idle_seconds", im * 60), ("audit_retention_days", rd)):
            ex("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (k, str(v)))
        audit("ACTIVITY_SETTINGS", "system", None, "idle=%dmin retention=%sd" % (im, rd), u)
    return jsonify(ok=True)


@api("/api/admin/backup", perm="user.manage")
def api_backup():
    if USE_PG:
        raise ApiError("Backups are managed by Supabase (Dashboard > Database > Backups)",
                       "النسخ الاحتياطي يتم من لوحة Supabase (Database ثم Backups)", 501)
    import tempfile
    fd, path = tempfile.mkstemp(suffix=".db")
    os.close(fd)
    try:
        dst = sqlite3.connect(path)
        get_db().backup(dst)
        dst.close()
        with open(path, "rb") as fh:
            data = fh.read()
    finally:
        os.remove(path)
    with tx():
        audit("DB_BACKUP", "system", None, "database backup downloaded", current_user())
    return Response(data, mimetype="application/octet-stream",
                    headers={"Content-Disposition": 'attachment; filename="iabaero_backup_%s.db"' % today()})


@api("/api/audit/verify", perm="audit.view")
def api_audit_verify():
    prev, checked = None, 0
    for r in get_db().execute("SELECT * FROM audit_logs WHERE row_hash<>'' ORDER BY id"):
        r = dict(r)
        if prev is not None and r["prev_hash"] != prev:
            return jsonify(ok=False, checked=checked, broken_at=r["id"], reason="chain")
        if audit_hash(r) != r["row_hash"]:
            return jsonify(ok=False, checked=checked, broken_at=r["id"], reason="content")
        prev, checked = r["row_hash"], checked + 1
    return jsonify(ok=True, checked=checked)


@api("/api/audit/purge", ("POST",), perm="activity.manage")
def api_audit_purge():
    u = current_user()
    days = int(get_setting("audit_retention_days", "0") or 0)
    if days < 30:
        raise ApiError("Set a retention period (30 days or more) first", "حدد مدة احتفاظ (30 يومًا أو أكثر) أولًا", 409)
    cut = "-%d days" % days
    with tx():
        ex("INSERT OR REPLACE INTO settings(key,value) VALUES('audit_purge','1')")
        n = ex("DELETE FROM audit_logs WHERE created_at < datetime('now', ?)", (cut,)).rowcount
        ex("DELETE FROM work_sessions WHERE ended_at IS NOT NULL AND ended_at < datetime('now', ?)", (cut,))
        ex("DELETE FROM settings WHERE key='audit_purge'")
        audit("AUDIT_PURGE", "system", None, "%d rows older than %d days" % (n, days), u)
    return jsonify(ok=True, deleted=n)


def csv_safe(v):
    if v is None:
        return ""
    v = str(v)
    if v[:1] in ("=", "@", "\t", "\r") or (v[:1] in ("+", "-") and v[1:2] and not (v[1:2].isdigit() or v[1:2] == " ")):
        return "'" + v
    return v


def csv_response(name, header, rows):
    buf = io.StringIO()
    wr = csv.writer(buf)
    wr.writerow(header)
    for r in rows:
        wr.writerow([csv_safe(x) for x in r])
    return Response("\ufeff" + buf.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition": 'attachment; filename="iabaero_%s_%s.csv"' % (name, today().replace("-", ""))})


@api("/export/<kind>.csv", perm="export")
def api_export(kind):
    u = current_user()
    if kind == "cases":
        need_perm("case.view")
        where, params = case_filters(request.args)
        rows = q("SELECT " + CASE_SEL + " " + CASE_FROM + where + " ORDER BY c.created_at DESC LIMIT 20000", params)
        head = ["Case Ref", "Type", "Status", "Priority", "Passenger", "Phone", "Email", "Booking Ref", "Ticket", "Airline", "Flight",
                "Flight Date", "Origin", "Destination", "Transit", "Station", "Bag Tags", "Created (UTC)", "Due", "Overdue"]
        data = [[r["case_ref"], r["case_type"], r["status"], r["priority"], r["passenger"], r["phone"], r["email"], r["booking_ref"],
                 r["ticket_number"], r["airline"], r["flight_number"], r["flight_date"], r["origin"], r["dest"], r["transit"],
                 r["station"], r["tags"], r["created_at"], r["due_date"], "YES" if r["overdue"] else ""] for r in rows]
    elif kind == "found":
        need_perm("found.view")
        where, params = found_filters(request.args)
        rows = q("SELECT " + FOUND_SEL + " " + FOUND_FROM + where + " ORDER BY fb.found_date DESC LIMIT 20000", params)
        head = ["Found Ref", "Status", "Tag", "Color", "Type", "Brand", "Size", "Weight kg", "Description", "Airline", "Airport",
                "Flight", "Flight Date", "Found Date", "Name on tag", "Storage"]
        data = [[r["found_ref"], r["status"], r["tag_number"], r["color"], r["bag_type"], r["brand"], r["size"], r["weight_kg"],
                 r["description"], r["airline"], r["airport"], r["flight_number"], r["flight_date"], r["found_date"], r["owner_hint"],
                 r["storage_location"]] for r in rows]
    elif kind == "deliveries":
        need_perm("delivery.view")
        where, params = deliv_filters(request.args)
        rows = q("SELECT " + DELIV_SEL + " " + DELIV_FROM + where + " ORDER BY d.id DESC LIMIT 20000", params)
        head = ["Order No", "Case Ref", "Recipient", "Address", "Phone", "Courier", "Courier Ref", "Status", "Proof", "Received by", "Delivered (UTC)", "Created (UTC)"]
        data = [[r["order_no"], r["case_ref"], r["recipient_name"], r["address"], r["phone"], r["courier"], r["courier_ref"], r["status"],
                 r["proof_type"], r["received_by"], r["delivered_at"], r["created_at"]] for r in rows]
    elif kind == "audit":
        need_perm("audit.view")
        where, params = audit_filters(request.args)
        rows = q("SELECT a.* FROM audit_logs a" + where + " ORDER BY a.id DESC LIMIT 50000", params)
        head = ["ID", "Time (UTC)", "User", "Action", "Entity", "Entity ID", "Details", "IP"]
        data = [[r["id"], r["created_at"], r["username"], r["action"], r["entity"], r["entity_id"], r["details"], r["ip"]] for r in rows]
    elif kind == "activity":
        where, params = act_log_where(u, request.args)
        rows = q("SELECT a.* FROM audit_logs a" + where + " ORDER BY a.id DESC LIMIT 50000", params)
        head = ["ID", "Time (UTC)", "Employee ID", "Employee", "Role", "Station", "Section", "Action", "Entity", "Entity ID",
                "Description", "Result", "Previous values", "New values"]
        data = [[r["id"], r["created_at"], r["user_id"], r["username"], r["role"], r["station"], r["section"], r["action"],
                 r["entity"], r["entity_id"], r["details"], r["result"], r["old_value"], r["new_value"]] for r in rows]
    else:
        raise ApiError("Unknown export", "تصدير غير معروف", 404)
    with tx():
        audit("EXPORT", kind, None, "%d rows" % len(data), u)
    return csv_response(kind, head, data)


# ---- printable pages (browser "Print / Save as PDF") --------------------------
PRINT_CSS = ("body{font:13px/1.5 'Segoe UI',Tahoma,Arial,sans-serif;margin:22px;color:#111}h1{font-size:20px;margin:0 0 2px}"
             "h2{font-size:14px;border-bottom:2px solid #111;padding-bottom:3px;margin:18px 0 6px}table{border-collapse:collapse;width:100%}"
             "td,th{border:1px solid #888;padding:4px 7px;text-align:start;vertical-align:top}th{background:#eee}td.k{width:28%;background:#f5f5f5;font-weight:600}"
             ".btn{position:fixed;top:10px;inset-inline-end:10px;padding:8px 14px;font:inherit;cursor:pointer}.sub{color:#555;margin-bottom:8px}"
             "@media print{.btn{display:none}body{margin:8mm}}")


def e(v):
    return str(escape("" if v is None else v))


def kv(rows):
    return "<table>" + "".join("<tr><td class=k>%s</td><td>%s</td></tr>" % (e(k), e(v)) for k, v in rows) + "</table>"


def grid(head, rows):
    return ("<table><tr>" + "".join("<th>%s</th>" % e(h) for h in head) + "</tr>" +
            "".join("<tr>" + "".join("<td>%s</td>" % e(c) for c in r) + "</tr>" for r in rows) + "</table>")


def print_page(title, inner):
    return Response("<!doctype html><html><head><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'>"
                    "<title>%s</title><style>%s</style></head><body><button class=btn onclick='window.print()'>Print / Save as PDF - \u0637\u0628\u0627\u0639\u0629</button>"
                    "<h1>IAB aero - %s</h1><div class=sub>%s UTC</div>%s</body></html>" % (e(title), PRINT_CSS, e(title), now(), inner),
                    mimetype="text/html")


@api("/print/case/<int:cid>", perm="case.view")
def print_case(cid):
    d = api_case_get.__wrapped__(cid).get_json()
    c, pa, fl, fb = d["case"], d["passenger"] or {}, d["flight"] or {}, d["found"]
    h = "<h2>Case / \u0627\u0644\u0628\u0644\u0627\u063a</h2>" + kv([
        ("Case Reference", c["case_ref"]), ("Type", c["case_type"]), ("Status", c["status"]), ("Priority", c["priority"]),
        ("Station", c["station_code"]), ("Created (UTC)", c["created_at"]), ("Due", c["due_date"]), ("Created by", c["created_by_name"]),
        ("Damage", c["damage_description"]), ("Notes", c["notes"])])
    if pa:
        h += "<h2>Passenger / \u0627\u0644\u0631\u0627\u0643\u0628</h2>" + kv([
            ("Name", pa["full_name"]), ("Phone", pa["phone"]), ("E-mail", pa["email"]), ("Booking ref", pa["booking_ref"]),
            ("Ticket", pa["ticket_number"]), ("Airline", "%s %s" % (pa.get("airline_code") or "", pa.get("airline_name") or ""))])
    if fl:
        h += "<h2>Flight / \u0627\u0644\u0631\u062d\u0644\u0629</h2>" + kv([
            ("Flight", fl["flight_number"]), ("Date", fl["flight_date"]), ("From", fl["origin"]), ("To", fl["destination"]), ("Transit", fl["transit"])])
    if d["items"]:
        h += "<h2>Bags / \u0627\u0644\u062d\u0642\u0627\u0626\u0628</h2>" + grid(["Tag", "Colour", "Type", "Size", "Brand", "Kg", "Description"],
             [[i["tag_number"], i["color"], i["bag_type"], i["size"], i["brand"], i["weight_kg"], i["description"]] for i in d["items"]])
    if fb:
        h += "<h2>Found bag / \u062d\u0642\u064a\u0628\u0629 \u0645\u0648\u062c\u0648\u062f\u0629</h2>" + kv([
            ("Tag", fb["tag_number"]), ("Colour", fb["color"]), ("Type", fb["bag_type"]), ("Brand", fb["brand"]), ("Description", fb["description"]),
            ("Found at", fb["airport"]), ("Found on", fb["found_date"]), ("Storage", fb["storage_location"]), ("Status", fb["status"])])
    if d["matches"]:
        h += "<h2>Matches / \u0627\u0644\u0645\u0637\u0627\u0628\u0642\u0627\u062a</h2>" + grid(["Case", "Found bag", "Score", "Status", "Note"],
             [[m["case_ref"], m["found_ref"], m["score"], m["status"], m["review_note"]] for m in d["matches"]])
    h += "<h2>Timeline / \u0627\u0644\u062a\u062a\u0628\u0639</h2>" + grid(["Date (UTC)", "Event", "Airport", "User", "Status", "Details"],
         [[x["event_time"], x["event_type"], x["airport"], x["user_name"], x["status"], x["details"]] for x in d["events"]])
    if d["deliveries"]:
        h += "<h2>Delivery / \u0627\u0644\u062a\u0633\u0644\u064a\u0645</h2>" + grid(["Order", "Recipient", "Address", "Courier", "Status", "Received by", "Proof"],
             [[x["order_no"], x["recipient_name"], x["address"], x["courier"], x["status"], x["received_by"], x["proof_type"]] for x in d["deliveries"]])
    with tx():
        audit("PRINT_CASE", "case", cid, c["case_ref"])
    return print_page("Case " + c["case_ref"], h)


@api("/print/report", perm="report.view")
def print_report():
    r = report_data(request.args)
    t = r["totals"]
    h = "<h2>Summary / \u0645\u0644\u062e\u0635</h2>" + kv([
        ("Period", "%s - %s" % (r["range"]["from"] or "...", r["range"]["to"] or "...")), ("Total cases", t["total"]),
        ("Missing / Delayed / Damaged / Found", "%s / %s / %s / %s" % (t["missing"], t["delayed"], t["damaged"], t["found"])),
        ("Resolved", t["resolved"]), ("Overdue", t["overdue"]), ("Avg. hours to close", r["avg_close_hours"])])
    h += "<h2>By airline</h2>" + grid(["Airline", "Name", "Total", "Missing", "Delayed", "Damaged", "Resolved"],
         [[x["code"], x["name"], x["total"], x["missing"], x["delayed"], x["damaged"], x["resolved"]] for x in r["by_airline"]])
    h += "<h2>By station</h2>" + grid(["Station", "Name", "Total", "Found", "Lost", "Resolved", "Overdue"],
         [[x["code"], x["name"], x["total"], x["found"], x["lost"], x["resolved"], x["overdue"]] for x in r["by_station"]])
    return print_page("Operations report", h)


# ======================================================================
# 10. OPTIONAL DEMO DATA
# ======================================================================
def backdate(cid, days):
    if days <= 0:
        return
    d = "-%d days" % days
    ex("UPDATE baggage_events SET event_time=datetime(event_time, ?) WHERE case_id=?", (d, cid))
    ex("UPDATE baggage_cases SET created_at=datetime(created_at, ?), updated_at=datetime(updated_at, ?), "
       "closed_at=CASE WHEN closed_at IS NULL THEN NULL ELSE datetime(closed_at, ?) END WHERE id=?", (d, d, d, cid))
    ex("UPDATE baggage_cases SET due_date=date(created_at, '+' || (CASE case_type WHEN 'DELAYED' THEN 5 WHEN 'FOUND' THEN 14 ELSE 21 END) || ' days') WHERE id=?", (cid,))


def load_demo(u):
    """Fill an empty register with realistic sample data (users, cases, found bags, matches, messages, deliveries)."""
    if q1("SELECT COUNT(*) n FROM baggage_cases")["n"] > 0:
        raise ApiError("Demo data can only be loaded while the case register is empty",
                       "يمكن تحميل البيانات التجريبية فقط عندما يكون سجل البلاغات فارغًا", 409)
    rnd = random.Random(2026)
    pw, ph = gen_password(), None
    ph = hash_pw(pw)
    apt = {r["iata_code"]: r["id"] for r in q("SELECT id, iata_code FROM airports")}
    air = {r["iata_code"]: r["id"] for r in q("SELECT id, iata_code FROM airlines")}
    people = [("supervisor1", "Supervisor", "Mona Fouad", "CAI"), ("agent1", "Baggage Agent", "Hossam Nabil", "CAI"),
              ("agent2", "Baggage Agent", "Rania Salem", "DXB"), ("station1", "Station Agent", "Yara Tamer", "JED"),
              ("auditor1", "Auditor", "Amr Lotfy", None)]
    users = {}
    for un, role, fn, st in people:
        row = q1("SELECT id FROM users WHERE username=?", (un,))
        uid = row["id"] if row else ex(
            "INSERT INTO users(username,full_name,email,role,station_id,password_hash,created_at) VALUES(?,?,?,?,?,?,?)",
            (un, fn, un + "@aerotrace.local", role, apt[st] if st else None, ph, now())).lastrowid
        users[un] = q1("SELECT u.*, a.iata_code AS station_code FROM users u LEFT JOIN airports a ON a.id=u.station_id WHERE u.id=?", (uid,))
    names = ["Ahmed Hassan", "Sara Ibrahim", "Omar Khaled", "Layla Mansour", "Youssef Adel", "Mariam Saad", "Khaled Mostafa", "Hana Fathy",
             "John Smith", "Emma Wilson", "Faisal Al-Otaibi", "\u0623\u062d\u0645\u062f \u0633\u0639\u064a\u062f", "\u0645\u0646\u0649 \u0639\u0628\u062f \u0627\u0644\u0644\u0647",
             "Tarek Samir"]
    flights = [("MS777", "CAI", "DXB", ""), ("SV302", "JED", "CAI", ""), ("EK928", "DXB", "CAI", ""), ("QR1301", "DOH", "CAI", ""),
               ("TK693", "IST", "CAI", ""), ("LH582", "FRA", "CAI", "IST"), ("MS985", "CAI", "JFK", "FRA"), ("BA155", "LHR", "CAI", ""),
               ("MS904", "CAI", "LHR", ""), ("RJ501", "AMM", "CAI", ""), ("KU104", "KWI", "CAI", "")]
    bags = [("Black", "SUITCASE_HARD", "Samsonite", "hard shell black suitcase with red ribbon on handle"),
            ("Navy blue", "SUITCASE_SOFT", "American Tourister", "soft navy suitcase with yellow luggage strap"),
            ("\u0623\u062d\u0645\u0631", "SUITCASE_HARD", "Delsey", "\u062d\u0642\u064a\u0628\u0629 \u062d\u0645\u0631\u0627\u0621 \u0628\u0647\u0627 \u0645\u0644\u0635\u0642 \u0639\u0644\u0645 \u0645\u0635\u0631"),
            ("Silver", "SUITCASE_HARD", "Rimowa", "aluminium silver suitcase with dents and stickers"),
            ("Grey", "BACKPACK", "Nike", "grey backpack with name tag"), ("Green", "DUFFEL", "Adidas", "green duffel sports bag"),
            ("Brown", "BRIEFCASE", "Tumi", "brown leather briefcase with gold lock"),
            ("Pink", "SUITCASE_HARD", "Samsonite", "pink hard suitcase with butterfly sticker"),
            ("Black", "SUITCASE_SOFT", "Victorinox", "black soft suitcase with orange tag"),
            ("Blue", "SUITCASE_HARD", "Delsey", "blue hard suitcase with broken wheel"),
            ("Beige", "GARMENT", "Hugo Boss", "beige garment bag"),
            ("\u0623\u0633\u0648\u062f", "SUITCASE_SOFT", "Samsonite", "\u062d\u0642\u064a\u0628\u0629 \u0633\u0648\u062f\u0627\u0621 \u0643\u0628\u064a\u0631\u0629 \u0628\u062d\u0632\u0627\u0645 \u0628\u0631\u062a\u0642\u0627\u0644\u064a"),
            ("Red", "DUFFEL", "Puma", "red duffel bag with white logo"), ("Silver", "SUITCASE_SOFT", "Antler", "silver soft case with blue handle")]
    day0 = datetime.now(timezone.utc).date()
    kinds = ["MISSING"] * 6 + ["DELAYED"] * 5 + ["DAMAGED"] * 3
    cases = []
    for i, kind in enumerate(kinds):
        fno, o, dst, tr = flights[i % len(flights)]
        age = 24 if i == 3 else rnd.randint(0, 16)
        fdate = (day0 - timedelta(days=age)).isoformat()
        color, btype, brand, desc = bags[i % len(bags)]
        tag = str(rnd.randint(10 ** 9, 10 ** 10 - 1))
        agent = users["agent1"] if dst == "CAI" else (users["agent2"] if dst == "DXB" else users["supervisor1"])
        name = names[i % len(names)]
        c = {"type": kind, "priority": rnd.choice(["NORMAL", "NORMAL", "HIGH", "URGENT", "LOW"]), "station_id": apt[dst],
             "passenger": {"full_name": name, "phone": "+20 10%08d" % rnd.randint(0, 99999999),
                           "email": "" if i % 3 == 0 else "pax%d@example.com" % i,
                           "booking_ref": "".join(rnd.choice("ABCDEFGHJKLMNPQRSTUVWXYZ23456789") for _ in range(6)),
                           "ticket_number": "%013d" % rnd.randint(10 ** 12, 10 ** 13 - 1), "airline_id": air[fno[:2]]},
             "flight": {"flight_number": fno, "flight_date": fdate, "origin_id": apt[o], "destination_id": apt[dst], "transit": tr},
             "items": [{"tag_number": tag, "color": color, "bag_type": btype, "size": rnd.choice(["MEDIUM", "LARGE"]), "brand": brand,
                        "weight_kg": rnd.choice([18.5, 21.0, 23.0, 9.5]), "description": desc}],
             "damage": "Handle broken and shell cracked on arrival" if kind == "DAMAGED" else "", "notes": ""}
        cid, ref = create_case(c, agent)
        cases.append({"id": cid, "ref": ref, "kind": kind, "tag": tag, "color": color, "btype": btype, "brand": brand, "desc": desc,
                      "flight": fno, "fdate": fdate, "age": age, "dest": dst, "agent": agent, "name": name})

    def found_from(c, mode):
        f = {"tag_number": "", "color": c["color"], "bag_type": c["btype"], "size": "", "brand": c["brand"],
             "weight_kg": rnd.choice([None, 18.5, 23.0]), "description": c["desc"], "airline_id": air[c["flight"][:2]],
             "airport_id": apt[c["dest"]], "flight_number": c["flight"], "flight_date": c["fdate"],
             "found_date": min(day0, datetime.strptime(c["fdate"], "%Y-%m-%d").date() + timedelta(days=1)).isoformat(),
             "owner_hint": "", "storage_location": "Shelf B-%d" % rnd.randint(1, 20), "notes": ""}
        if mode == 0:
            f["tag_number"] = c["tag"]
        elif mode == 1:
            f["tag_number"] = "7777" + c["tag"][-6:]
            f["flight_number"] = ""
        elif mode == 2:
            f["description"] = c["desc"] + ", slightly scratched"
            f["airline_id"] = None
        else:
            f["tag_number"] = "0" + str(rnd.randint(10 ** 8, 10 ** 9 - 1))
            f["brand"] = ""
        return f

    for i, c in enumerate(cases[:5]):
        create_found(found_from(c, i % 4 if i < 4 else 2), users["agent1"] if c["dest"] == "CAI" else users["supervisor1"])
    for i in (6, 7):
        create_found(found_from(cases[i], 0 if i == 6 else 1), users["agent1"])
    for i in range(5):
        color, btype, brand, desc = bags[(i * 5 + 3) % len(bags)]
        code = rnd.choice(["CAI", "DXB", "JED", "IST"])
        create_found({"tag_number": str(rnd.randint(10 ** 9, 10 ** 10 - 1)) if i % 2 else "", "color": color, "bag_type": btype, "size": "",
                      "brand": "" if i % 2 else brand, "weight_kg": None, "description": "unclaimed " + desc, "airline_id": air[rnd.choice(["MS", "EK", "SV", "TK"])],
                      "airport_id": apt[code], "flight_number": "", "flight_date": None,
                      "found_date": (day0 - timedelta(days=rnd.randint(0, 6))).isoformat(), "owner_hint": "", "storage_location": "Lost & Found office",
                      "notes": ""}, users["agent1"])
    sup = users["supervisor1"]
    run_matching(sup)

    def best_match(cid):
        return q1("SELECT id FROM baggage_matches WHERE case_id=? AND status='PENDING' ORDER BY score DESC", (cid,))

    def confirm(c):
        m = best_match(c["id"])
        if m:
            review_match(m["id"], "CONFIRM", "Tag and description verified", sup)

    def make_delivery(c, final, user):
        did = ex("INSERT INTO delivery_orders(order_no,case_id,recipient_name,address,phone,courier,courier_ref,status,created_by,created_at,updated_at) "
                 "VALUES(?,?,?,?,?,?,?,'PENDING',?,?,?)", ("TMP" + secrets.token_hex(5), c["id"], c["name"], "12 Nile Corniche, Giza",
                                                         "+20 100 555 0188", "Aramex", "ARX%06d" % rnd.randint(0, 999999), user["id"], now(), now())).lastrowid
        no = "DLV%s%05d" % (today().replace("-", "")[2:], did)
        ex("UPDATE delivery_orders SET order_no=? WHERE id=?", (no, did))
        add_event(c["id"], "NOTE", apt[c["dest"]], None, "Delivery order %s created (Aramex)" % no, user)
        if final in ("OUT_FOR_DELIVERY", "DELIVERED"):
            ex("UPDATE delivery_orders SET status='OUT_FOR_DELIVERY' WHERE id=?", (did,))
        if final == "DELIVERED":
            ex("UPDATE delivery_orders SET status='DELIVERED', proof_type='ID_CHECK', proof_note='ID checked at the door', received_by=?, delivered_at=? WHERE id=?",
               (c["name"], now(), did))
            add_event(c["id"], "DELIVERED", apt[c["dest"]], "DELIVERED", "Order %s delivered to %s (proof: ID_CHECK)" % (no, c["name"]), user)
            for fb in q("SELECT fb.id, fb.case_id FROM baggage_matches m JOIN found_baggage fb ON fb.id=m.found_id WHERE m.case_id=? AND m.status='CONFIRMED'", (c["id"],)):
                ex("UPDATE found_baggage SET status='DELIVERED', updated_at=? WHERE id=?", (now(), fb["id"]))
                add_event(fb["case_id"], "DELIVERED", apt[c["dest"]], "DELIVERED", "Delivered with case %s" % c["ref"], user)

    confirm(cases[0])
    add_event(cases[0]["id"], "TRANSFERRED", apt["IST"], "IN_TRANSIT", "Sent on next flight to destination", sup)
    add_event(cases[0]["id"], "ARRIVED", apt[cases[0]["dest"]], "ARRIVED", "Bag arrived at destination", cases[0]["agent"])
    make_delivery(cases[0], "DELIVERED", users["agent1"])
    confirm(cases[1])
    add_event(cases[1]["id"], "TRANSFERRED", apt["CAI"], "IN_TRANSIT", "Loaded on MS flight", sup)
    confirm(cases[2])
    add_event(cases[2]["id"], "TRANSFERRED", apt["DXB"], "IN_TRANSIT", "Transferred", sup)
    add_event(cases[2]["id"], "ARRIVED", apt[cases[2]["dest"]], "ARRIVED", "Bag arrived at destination", cases[2]["agent"])
    make_delivery(cases[2], "OUT_FOR_DELIVERY", users["agent1"])
    add_event(cases[5]["id"], "CLOSED", apt[cases[5]["dest"]], "CLOSED", "Bag not located after search - claim settled", sup)
    close_effects(cases[5]["id"], sup)
    cmap = {c["id"]: c for c in cases}
    for c in cases:
        backdate(c["id"], c["age"])
    for r in q("SELECT case_id FROM found_baggage"):
        backdate(r["case_id"], rnd.randint(0, 3))

    def msg(frm, to, prio, subj, text, case, parent=None, ack=False, read=False, user="agent1"):
        mid = ex("INSERT INTO station_messages(from_station_id,to_station_id,from_user_id,subject,body,priority,case_id,parent_id,created_at,read_at,ack_at,ack_by) "
                 "VALUES(?,?,?,?,?,?,?,?,?,?,?,?)",
                 (apt[frm], apt[to], users[user]["id"], subj, text, prio, case["id"] if case else None, parent, now(),
                  now() if (read or ack) else None, now() if ack else None, users["agent2"]["id"] if ack else None)).lastrowid
        return mid
    m1 = msg("CAI", "DXB", "URGENT", "Please hold bag for transfer", "Passenger is waiting at CAI - please send the bag on the first available flight.", cases[1], read=True)
    msg("DXB", "CAI", "NORMAL", "RE: Please hold bag for transfer", "Bag located and tagged for the 06:40 flight.", cases[1], parent=m1, user="agent2")
    msg("JED", "CAI", "HIGH", "Delayed bag - tag details needed", "Can you confirm the tag number printed on the passenger's receipt?", cases[7], user="station1")
    msg("CAI", "JED", "LOW", "Weekly mishandled-baggage statistics", "Attached to the shared report. Please acknowledge receipt.", None, ack=True)
    audit("DEMO_LOAD", "system", None, "%d cases" % len(cases), u)
    return {"cases": len(cases), "password": pw, "users": [p[0] for p in people]}


@api("/api/admin/demo", ("POST",), perm="demo.load")
def api_demo():
    with tx():
        res = load_demo(current_user())
    return jsonify(res)


# ======================================================================
# 11. EMBEDDED USER INTERFACE (HTML + CSS + JavaScript, no external files)
# ======================================================================
APP_CSS = r""":root{--ink:#10253a;--ink2:#1b3a57;--paper:#eceff3;--card:#fff;--line:#d5dce4;--text:#16212c;--muted:#5b6a7a;--amber:#f5b301;--blue:#1565a8;--blue2:#0e4f87;--red:#c62828;--green:#1b7f4b;--violet:#6a3fb5;--teal:#0b7f86;--orange:#d9730d;--grey:#6b7785;--r:6px;--font:"Segoe UI",Tahoma,"Noto Sans Arabic","Noto Sans",Arial,sans-serif;--mono:ui-monospace,"SF Mono",Consolas,"Roboto Mono",monospace}
*{box-sizing:border-box}
html,body{margin:0;height:100%}
body{font:13px/1.45 var(--font);color:var(--text);background:var(--paper);-webkit-text-size-adjust:100%}
a{color:var(--blue);text-decoration:none}a:hover{text-decoration:underline}
button,input,select,textarea{font:inherit;color:inherit}
[hidden]{display:none!important}
h2,h3{font-weight:700}
#top{height:48px;background:var(--ink);color:#fff;display:flex;align-items:center;gap:10px;padding:0 12px;position:sticky;top:0;z-index:30}
.logo{display:flex;align-items:center;gap:8px;font-weight:700;font-size:16px;color:#fff;white-space:nowrap}
.logo svg{width:22px;height:22px;stroke:var(--amber);fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
#qs{flex:1;max-width:420px;background:#1b3a57;border:1px solid #2c5278;color:#fff;border-radius:var(--r);padding:6px 10px}
#qs::placeholder{color:#9db3c8}
.sp{flex:1}
.tb{background:none;border:0;color:#cfe0ef;cursor:pointer;padding:6px 8px;border-radius:var(--r);position:relative;display:inline-flex;align-items:center;gap:6px}
.tb:hover{background:#1b3a57;color:#fff}
.tb svg,#side svg,.btn svg{width:17px;height:17px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round;flex:none}
.dot{position:absolute;top:0;inset-inline-end:0;background:var(--red);color:#fff;border-radius:9px;min-width:16px;height:16px;font-size:10px;line-height:16px;text-align:center;padding:0 4px}
.chip{background:#1b3a57;border-radius:12px;padding:2px 9px;font-size:12px;color:#cfe0ef;white-space:nowrap}
.pop{position:absolute;top:44px;inset-inline-end:8px;background:#fff;color:var(--text);border:1px solid var(--line);border-radius:8px;box-shadow:0 8px 28px rgba(0,0,0,.25);min-width:250px;z-index:40;padding:6px 0}
.pop a,.pop button{display:flex;width:100%;justify-content:space-between;gap:10px;padding:8px 14px;color:var(--text);background:none;border:0;text-align:start;cursor:pointer}
.pop a:hover,.pop button:hover{background:#f1f5f9;text-decoration:none}
.pop hr{border:0;border-top:1px solid var(--line);margin:4px 0}.pop .hd{padding:6px 14px;color:var(--muted);font-size:12px}
#shell{display:flex;min-height:calc(100% - 48px)}
#side{width:208px;background:var(--ink);padding:8px 0;flex:none;position:sticky;top:48px;height:calc(100vh - 48px);overflow:auto}
#side a{display:flex;align-items:center;gap:10px;padding:9px 16px;color:#b9cbdc;border-inline-start:3px solid transparent}
#side a:hover{background:#17334d;color:#fff;text-decoration:none}
#side a.on{background:#17334d;color:#fff;border-inline-start-color:var(--amber)}
#side .sep{height:1px;background:#24425f;margin:8px 14px}
#main{flex:1;min-width:0;padding:14px 16px 40px}
#menu{display:none}
.card{background:var(--card);border:1px solid var(--line);border-radius:var(--r);padding:12px 14px;margin-bottom:12px}
.card h3{margin:0 0 10px;font-size:13px}
.ph{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap;margin-bottom:12px}
.ph h2{margin:0;font-size:18px}.acts{display:flex;gap:6px;flex-wrap:wrap}
.g2,.g3,.g4{display:grid;gap:10px 12px}
.g2{grid-template-columns:repeat(auto-fit,minmax(260px,1fr))}.g3{grid-template-columns:repeat(auto-fit,minmax(190px,1fr))}.g4{grid-template-columns:repeat(auto-fit,minmax(140px,1fr))}
.kpis{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:10px;margin-bottom:12px}
.kpi{background:var(--card);border:1px solid var(--line);border-top:3px solid var(--c,var(--blue));border-radius:var(--r);padding:10px 12px;color:var(--text);display:block}
.kpi:hover{text-decoration:none;box-shadow:0 2px 8px rgba(16,37,58,.14)}
.kpi b{display:block;font-size:26px;line-height:1.15;font-variant-numeric:tabular-nums}.kpi span{color:var(--muted);font-size:12px}
.btn{display:inline-flex;align-items:center;gap:6px;border:1px solid #b9c4cf;background:#fff;border-radius:var(--r);padding:6px 12px;cursor:pointer;white-space:nowrap;color:var(--text)}
.btn:hover{background:#f1f5f9;text-decoration:none}
.btn.p{background:var(--blue);border-color:var(--blue);color:#fff}.btn.p:hover{background:var(--blue2)}
.btn.g{background:var(--green);border-color:var(--green);color:#fff}.btn.d{background:var(--red);border-color:var(--red);color:#fff}
.btn.s{padding:3px 8px;font-size:12px}.btn:disabled{opacity:.55;cursor:not-allowed}
label.f{display:flex;flex-direction:column;gap:3px;min-width:0}
label.f>span{font-size:12px;color:var(--muted);font-weight:600}
.rq{color:var(--red);font-style:normal}
input,select,textarea{border:1px solid #b9c4cf;border-radius:var(--r);padding:6px 8px;background:#fff;width:100%;min-width:0}
input:focus,select:focus,textarea:focus,.btn:focus-visible,button:focus-visible{outline:2px solid var(--amber);outline-offset:0}
.err{border-color:var(--red)!important;background:#fff4f4!important}
input[type=checkbox],input[type=radio]{width:auto}
.ck{display:flex;align-items:center;gap:6px}.full{grid-column:1/-1}.span2{grid-column:span 2}
details>summary{cursor:pointer;font-weight:600;color:var(--blue);margin:8px 0}
.tw{overflow:auto;border:1px solid var(--line);border-radius:var(--r);background:#fff}
table.dt{border-collapse:collapse;width:100%;font-size:12.5px}
.dt th{position:sticky;top:0;background:#e3e9ef;text-align:start;padding:6px 8px;font-weight:700;white-space:nowrap;border-bottom:1px solid var(--line)}
.dt th[data-sort]{cursor:pointer}.dt th.sorted::after{content:" \25BE"}.dt th.sorted.asc::after{content:" \25B4"}
.dt td{padding:5px 8px;border-bottom:1px solid #edf0f3;vertical-align:top}
.dt tbody tr:hover{background:#f4f8fc}.dt tr.click{cursor:pointer}.dt td.late{border-inline-start:3px solid var(--red)}
.mono{font-family:var(--mono);font-size:12px;font-variant-numeric:tabular-nums}
.empty,.load{padding:28px;text-align:center;color:var(--muted)}
.muted{color:var(--muted)}.red{color:var(--red);font-weight:600}.nb{white-space:nowrap}
.pg{display:flex;gap:4px;align-items:center;justify-content:space-between;margin-top:8px;flex-wrap:wrap;color:var(--muted)}
.b{display:inline-block;border-radius:3px;padding:1px 7px;font-size:11.5px;font-weight:600;background:#e4e9ee;color:#31404f;white-space:nowrap}
.b-OPEN,.b-PENDING{background:#dbeafe;color:#1e4e8c}.b-MATCHED,.b-POTENTIAL{background:#ede4fb;color:#5b34a3}
.b-CONFIRMED,.b-FOUND,.b-UNMATCHED{background:#d6f3e5;color:#146c43}.b-IN_TRANSIT,.b-OUT_FOR_DELIVERY,.b-DELAYED,.b-HIGH{background:#fdebc4;color:#8a5a00}
.b-ARRIVED{background:#d4f1f4;color:#0b6b72}.b-DELIVERED{background:#c2ebd3;color:#0d5c32}.b-CLOSED,.b-RETURNED,.b-CANCELLED,.b-LOW,.b-REJECTED{background:#e3e6ea;color:#4a5561}
.b-MISSING,.b-FAILED,.b-URGENT,.b-late{background:#fde0e0;color:#a31515}.b-DAMAGED{background:#fde4cf;color:#a14a07}.b-NORMAL{background:#e9eef3;color:#3b4b5b}
.tabs{display:flex;gap:2px;border-bottom:2px solid var(--line);margin-bottom:12px;overflow-x:auto}
.tabs button{background:none;border:0;padding:8px 14px;cursor:pointer;border-bottom:3px solid transparent;margin-bottom:-2px;color:var(--muted);font-weight:600;white-space:nowrap}
.tabs button.on{color:var(--ink);border-bottom-color:var(--amber)}.tabs button:disabled{opacity:.45;cursor:not-allowed}
.tabs .n{background:var(--ink2);color:#fff;border-radius:9px;padding:0 6px;font-size:11px;margin-inline-start:4px}
.tagcard{display:flex;background:#fff;border:1px solid var(--line);border-radius:10px;margin-bottom:12px;overflow:visible}
.tagcard .stub{background:var(--amber);color:var(--ink);padding:12px 18px;display:flex;flex-direction:column;justify-content:center;min-width:150px;border-inline-end:2px dashed rgba(16,37,58,.5);position:relative;border-start-start-radius:9px;border-end-start-radius:9px}
.tagcard .stub::before,.tagcard .stub::after{content:"";position:absolute;inset-inline-end:-10px;width:18px;height:18px;border-radius:50%;background:var(--paper);border:1px solid var(--line)}
.tagcard .stub::before{top:-10px}.tagcard .stub::after{bottom:-10px}
.tagcard .stub small{font-weight:600;font-size:11px}.tagcard .stub b{font:700 19px var(--mono);word-break:break-all}
.tagcard .body{padding:10px 16px;flex:1;min-width:0}.tagcard .meta{display:flex;gap:6px 16px;flex-wrap:wrap;color:var(--muted);margin:6px 0 8px}
.journey{display:flex;list-style:none;margin:0 0 14px;padding:0;overflow-x:auto}
.journey li{flex:1;min-width:86px;text-align:center;position:relative;padding-top:24px;color:var(--muted);font-size:12px}
.journey li::before{content:"";position:absolute;top:9px;inset-inline:0;height:3px;background:var(--line)}
.journey li.done::before{background:var(--ink2)}
.journey li i{position:absolute;top:2px;left:50%;margin-left:-8px;width:17px;height:17px;border-radius:50%;background:#fff;border:3px solid var(--line);z-index:1}
.journey li.done i{background:var(--ink2);border-color:var(--ink2)}.journey li.now i{background:var(--amber);border-color:var(--ink)}
.journey li.now b{color:var(--ink)}.journey small{display:block;font-size:11px}
.ev{display:grid;grid-template-columns:130px 1fr;gap:2px 12px;padding:8px 0;border-bottom:1px solid #edf0f3}.ev:last-child{border:0}
.kv{display:grid;grid-template-columns:120px 1fr;gap:4px 10px;margin:0}.kv dt{color:var(--muted)}.kv dd{margin:0;word-break:break-word}
.sc{display:flex;align-items:center;gap:6px;min-width:110px}.sc .tr{flex:1;height:8px;background:#e5eaef;border-radius:4px;overflow:hidden}.sc i{display:block;height:100%}.sc b{min-width:26px;font-variant-numeric:tabular-nums}
.cmp td.ok{background:#e3f6ec}.cmp td.no{background:#fdecec}.cmp td:first-child{color:var(--muted);width:24%}
.bagcard{border:1px solid var(--line);border-radius:var(--r);padding:10px;margin-bottom:10px;background:#fafbfc}
.bagcard .top{display:flex;justify-content:space-between;margin-bottom:8px;font-weight:700}
.chart{width:100%;height:auto;display:block}.ct{font-size:10px;fill:var(--muted)}.cv{font-size:11px;font-weight:700;fill:var(--text)}
.lg{display:flex;gap:12px;flex-wrap:wrap;margin-top:6px;font-size:12px;color:var(--muted)}.lg i{display:inline-block;width:10px;height:10px;border-radius:2px;margin-inline-end:5px}
.donut{display:flex;align-items:center;gap:14px;flex-wrap:wrap}.donut svg{width:150px;height:150px;flex:none}
.mask{position:fixed;inset:0;background:rgba(10,22,35,.55);z-index:50;display:flex;align-items:flex-start;justify-content:center;padding:4vh 10px;overflow:auto}
.modal{background:#fff;border-radius:8px;width:min(540px,100%);box-shadow:0 12px 40px rgba(0,0,0,.35)}.modal.wide{width:min(900px,100%)}
.mh{display:flex;align-items:center;justify-content:space-between;padding:10px 14px;border-bottom:1px solid var(--line)}.mh h3{margin:0;font-size:15px}
.x{background:none;border:0;font-size:24px;cursor:pointer;line-height:1;color:var(--muted)}
.mb{padding:14px}.mf{display:flex;gap:8px;justify-content:flex-end;margin-top:12px;flex-wrap:wrap}
#toasts{position:fixed;bottom:14px;inset-inline-end:14px;display:flex;flex-direction:column;gap:8px;z-index:80;max-width:min(380px,calc(100vw - 28px))}
.toast{background:var(--ink);color:#fff;padding:10px 14px;border-radius:var(--r);border-inline-start:5px solid var(--green);box-shadow:0 4px 18px rgba(0,0,0,.3)}.toast.err{border-color:var(--red)}.toast.warn{border-color:var(--amber)}
.sig{border:1px dashed #8a99a8;border-radius:var(--r);background:#fcfdfe;width:100%;height:120px;touch-action:none;display:block}
.msg{border:1px solid var(--line);border-radius:var(--r);padding:8px 10px;margin-bottom:8px;background:#fafbfc}.msg.cur{border-color:var(--ink2)}.msg pre{margin:6px 0 0;white-space:pre-wrap;font:inherit}
.loginwrap{min-height:100vh;display:grid;place-items:center;background:linear-gradient(160deg,#10253a 0%,#183450 60%,#1d4067 100%);padding:16px}
.login{background:#fff;border-radius:10px;width:min(380px,100%);padding:0 0 18px;overflow:hidden}
.login .strip{background:var(--amber);color:var(--ink);padding:8px 22px;font:700 12px var(--mono);display:flex;justify-content:space-between}
.login .in{padding:20px 24px 4px;display:grid;gap:12px}.login h1{margin:0;font-size:24px;color:var(--ink)}.login p{margin:0;color:var(--muted)}
.login .ft{padding:6px 24px 0;display:flex;justify-content:space-between;align-items:center;color:var(--muted)}
.perm{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:4px 10px}
@media(max-width:820px){#menu{display:inline-flex}#qs{display:none}.sp{display:block}#um{max-width:104px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.chip.hide{display:none}
#side{position:fixed;inset-inline-start:0;top:48px;z-index:35;transform:translateX(-105%);transition:transform .18s}[dir=rtl] #side{transform:translateX(105%)}#side.open{transform:none!important}
#main{padding:10px 8px 40px}.tagcard{flex-direction:column}.tagcard .stub{border-inline-end:0;border-bottom:2px dashed rgba(16,37,58,.5);border-radius:9px 9px 0 0}.tagcard .stub::before,.tagcard .stub::after{display:none}.ev{grid-template-columns:1fr}}
@media(prefers-reduced-motion:reduce){*{transition:none!important}}
@media print{#top,#side,.acts,.tabs{display:none!important}#main{padding:0}}
.logo .lt{display:flex;flex-direction:column;align-items:center;line-height:1.15}.logo .lt small{font-size:10px;font-weight:500;color:#9db3c8}
@media(max-width:480px){.logo .lt small{display:none}}
html{color-scheme:light}
html[data-theme=dark]{color-scheme:dark;--paper:#0e1620;--card:#16202b;--line:#2b3a4a;--text:#e6edf3;--muted:#9fb0c0;--ink2:#244764}
html[data-theme=dark] .pop,html[data-theme=dark] .modal,html[data-theme=dark] .tw,html[data-theme=dark] .tagcard,html[data-theme=dark] .login{background:var(--card)}
html[data-theme=dark] .btn{background:#1d2a38;border-color:#33465a}
html[data-theme=dark] .btn.p{background:var(--blue);border-color:var(--blue)}html[data-theme=dark] .btn.g{background:var(--green);border-color:var(--green)}html[data-theme=dark] .btn.d{background:var(--red);border-color:var(--red)}
html[data-theme=dark] .pop a:hover,html[data-theme=dark] .pop button:hover,html[data-theme=dark] .btn:hover{background:#223244}
html[data-theme=dark] .btn.p:hover{background:var(--blue2)}
html[data-theme=dark] input,html[data-theme=dark] select,html[data-theme=dark] textarea{background:#101923;border-color:#33465a}
html[data-theme=dark] .err{background:#3a1d1d!important}
html[data-theme=dark] .dt th{background:#1f2c3a}html[data-theme=dark] .dt td,html[data-theme=dark] .ev{border-bottom-color:#243342}html[data-theme=dark] .dt tbody tr:hover{background:#1a2735}
html[data-theme=dark] .journey li i{background:var(--card)}html[data-theme=dark] .sc .tr{background:#243342}
html[data-theme=dark] .cmp td.ok{background:#12301f}html[data-theme=dark] .cmp td.no{background:#3a1d1d}
html[data-theme=dark] .bagcard,html[data-theme=dark] .msg{background:#1a2531}
html[data-theme=dark] .b{background:#2a3948;color:#cfd9e3}
html[data-theme=dark] .b-OPEN,html[data-theme=dark] .b-PENDING{background:#17304f;color:#8ec1ff}
html[data-theme=dark] .b-MATCHED,html[data-theme=dark] .b-POTENTIAL{background:#2b2147;color:#c3a8ff}
html[data-theme=dark] .b-CONFIRMED,html[data-theme=dark] .b-FOUND,html[data-theme=dark] .b-UNMATCHED{background:#13362a;color:#7fdcab}
html[data-theme=dark] .b-IN_TRANSIT,html[data-theme=dark] .b-OUT_FOR_DELIVERY,html[data-theme=dark] .b-DELAYED,html[data-theme=dark] .b-HIGH{background:#3d2f0e;color:#f3c562}
html[data-theme=dark] .b-ARRIVED{background:#103a40;color:#7fd8e2}html[data-theme=dark] .b-DELIVERED{background:#16402a;color:#8be3b0}
html[data-theme=dark] .b-CLOSED,html[data-theme=dark] .b-RETURNED,html[data-theme=dark] .b-CANCELLED,html[data-theme=dark] .b-LOW,html[data-theme=dark] .b-REJECTED,html[data-theme=dark] .b-NORMAL{background:#28323d;color:#aab6c2}
html[data-theme=dark] .b-MISSING,html[data-theme=dark] .b-FAILED,html[data-theme=dark] .b-URGENT,html[data-theme=dark] .b-late{background:#451d1d;color:#ff9a9a}
html[data-theme=dark] .b-DAMAGED{background:#432712;color:#f5a96a}
html[data-theme=dark] .tabs button.on,html[data-theme=dark] .journey li.now b,html[data-theme=dark] .login h1{color:var(--text)}
html[data-theme=dark] .red{color:#ff7b7b}html[data-theme=dark] details>summary{color:#6db3f2}
html[data-theme=dark] #main a:not(.btn):not(.kpi){color:#6db3f2}
html[data-theme=dark] .donut circle[stroke="#e5eaef"]{stroke:#2b3a4a}
html[data-theme=dark] #at-menu{background:#16202b!important;color:#e6edf3!important;border-color:#33465a!important}
html[data-theme=dark] #at-menu button,html[data-theme=dark] #at-menu label{background:#1d2a38;color:#e6edf3;border:1px solid #33465a;border-radius:4px;padding:4px 8px}
"""

APP_JS = r"""const EN={'mk.tag':'Baggage tag','mk.color':'Colour','mk.type':'Bag type','mk.brand':'Brand','mk.desc':'Description','mk.airline':'Airline','mk.airport':'Airport','mk.date':'Flight date',
'ml.exact':'Exact match','ml.partial':'Partial match','ml.close':'Close','ml.none':'No match','ml.unknown':'No data',
'bag.SUITCASE_HARD':'Hard suitcase','bag.SUITCASE_SOFT':'Soft suitcase','dst.OUT_FOR_DELIVERY':'Out for delivery','proof.SIGNATURE':'Signature','proof.ID_CHECK':'ID check','proof.OTP':'One-time code',
'perm.case.view':'View cases','perm.case.create':'Create cases','perm.case.edit':'Edit cases','perm.case.close':'Close / reopen cases','perm.found.view':'View found bags','perm.found.create':'Register found bags','perm.found.edit':'Edit found bags','perm.match.run':'Run matching','perm.match.review':'Review & confirm matches','perm.event.add':'Add tracking events','perm.msg.view':'View messages','perm.msg.send':'Send messages','perm.delivery.view':'View deliveries','perm.delivery.manage':'Manage deliveries','perm.report.view':'View reports','perm.export':'Export data','perm.audit.view':'View audit log','perm.user.manage':'Manage users','perm.refdata.manage':'Manage reference data','perm.demo.load':'Load demo data'};
const AR={
'status.OPEN':'مفتوح','status.MATCHED':'مطابقة محتملة','status.CONFIRMED':'مؤكد','status.IN_TRANSIT':'قيد النقل','status.ARRIVED':'وصلت','status.DELIVERED':'تم التسليم','status.CLOSED':'مغلق','status.PENDING':'بانتظار المراجعة','status.REJECTED':'مرفوض',
'type.MISSING':'مفقودة','type.DELAYED':'متأخرة','type.DAMAGED':'متضررة','type.FOUND':'موجودة',
'prio.LOW':'منخفضة','prio.NORMAL':'عادية','prio.HIGH':'عالية','prio.URGENT':'عاجلة',
'role.Administrator':'مدير النظام','role.Supervisor':'مشرف','role.Baggage Agent':'موظف أمتعة','role.Station Agent':'موظف محطة','role.Auditor':'مدقق',
'event.REPORTED':'تسجيل البلاغ','event.FOUND':'العثور على الحقيبة','event.MATCHED':'المطابقة','event.CONFIRMED':'التأكيد','event.TRANSFERRED':'النقل','event.ARRIVED':'الوصول','event.DELIVERED':'التسليم','event.CLOSED':'إغلاق البلاغ','event.REOPENED':'إعادة الفتح','event.NOTE':'ملاحظة',
'bag.SUITCASE_HARD':'حقيبة سفر صلبة','bag.SUITCASE_SOFT':'حقيبة سفر قماشية','bag.BACKPACK':'حقيبة ظهر','bag.DUFFEL':'حقيبة دفل','bag.BRIEFCASE':'حقيبة أوراق','bag.GARMENT':'حقيبة ملابس','bag.SPORTS':'حقيبة رياضية','bag.OTHER':'أخرى',
'size.SMALL':'صغيرة','size.MEDIUM':'متوسطة','size.LARGE':'كبيرة','size.XL':'كبيرة جدًا',
'dst.PENDING':'قيد الانتظار','dst.OUT_FOR_DELIVERY':'خرج للتسليم','dst.DELIVERED':'تم التسليم','dst.FAILED':'فشل التسليم','dst.RETURNED':'أُعيدت','dst.CANCELLED':'ملغي',
'fst.UNMATCHED':'غير مطابقة','fst.POTENTIAL':'مطابقة محتملة','fst.MATCHED':'تمت المطابقة','fst.DELIVERED':'تم التسليم','fst.CLOSED':'مغلقة',
'proof.SIGNATURE':'توقيع المستلم','proof.ID_CHECK':'التحقق من الهوية','proof.OTP':'رمز تحقق',
'perm.case.view':'عرض البلاغات','perm.case.create':'إنشاء بلاغات','perm.case.edit':'تعديل البلاغات','perm.case.close':'إغلاق / إعادة فتح البلاغات','perm.found.view':'عرض الحقائب الموجودة','perm.found.create':'تسجيل حقائب موجودة','perm.found.edit':'تعديل الحقائب الموجودة','perm.match.run':'تشغيل المطابقة','perm.match.review':'مراجعة المطابقات وتأكيدها','perm.event.add':'إضافة أحداث التتبع','perm.msg.view':'عرض الرسائل','perm.msg.send':'إرسال الرسائل','perm.delivery.view':'عرض التسليم','perm.delivery.manage':'إدارة التسليم','perm.report.view':'عرض التقارير','perm.export':'تصدير البيانات','perm.audit.view':'عرض سجل التدقيق','perm.user.manage':'إدارة المستخدمين','perm.refdata.manage':'إدارة البيانات المرجعية','perm.demo.load':'تحميل البيانات التجريبية',
'mk.tag':'بطاقة الحقيبة','mk.color':'اللون','mk.type':'نوع الحقيبة','mk.brand':'العلامة التجارية','mk.desc':'الوصف','mk.airline':'شركة الطيران','mk.airport':'المطار','mk.date':'الرحلة / التاريخ',
'ml.exact':'مطابق تمامًا','ml.partial':'مطابق جزئيًا','ml.close':'متقارب','ml.none':'غير مطابق','ml.unknown':'بيانات غير متوفرة',
'A match is never confirmed automatically — a staff member must decide.':'لا تتم أي مطابقة تلقائيًا — يجب أن يراجعها موظف ويقرر.',
'A report can hold at most 10 bags':'الحد الأقصى 10 حقائب في البلاغ الواحد','A signature is required as proof':'التوقيع مطلوب كإثبات تسليم',
'Account active':'الحساب نشط','Action':'الإجراء','Active':'نشط','Add':'إضافة','Add bag':'إضافة حقيبة','Add event':'إضافة حدث','Add match for review':'إضافة مطابقة للمراجعة','Add to timeline':'إضافة إلى المسار',
'Advanced search':'بحث متقدم','Airline':'شركة الطيران','Airline (if known)':'شركة الطيران (إن عُرفت)','Airlines':'شركات الطيران','Airport':'المطار','Airports':'المطارات','All':'الكل','Apply':'تطبيق',
'Arrange delivery':'ترتيب التسليم','Arrival airport':'مطار الوصول','Audit log':'سجل التدقيق','Avg. hours to close':'متوسط ساعات الإغلاق',
'Bag':'حقيبة','Bag description':'وصف الحقيبة','Bag tags':'بطاقات الحقائب','Bag type':'نوع الحقيبة','Baggage tag':'بطاقة الحقيبة','Baggage tracing & case management':'تتبع الأمتعة وإدارة البلاغات','Bags':'الحقائب',
'Booking reference':'رقم الحجز','Booking reference (PNR)':'رقم الحجز (PNR)','Brand':'العلامة التجارية','By airline':'حسب شركة الطيران','By station':'حسب المحطة',
'Cancel':'إلغاء','Cannot reach the server':'تعذر الاتصال بالخادم','Case':'البلاغ','Case ref':'رقم البلاغ','Case reference':'رقم البلاغ','Cases & search':'البلاغات والبحث','Change password':'تغيير كلمة المرور','Change the delivery status?':'تغيير حالة التسليم؟','City':'المدينة','Clear signature':'مسح التوقيع','Colour':'اللون',
'Confirm delivery':'تأكيد التسليم','Confirm match':'تأكيد المطابقة','Confirm receipt':'تأكيد الاستلام','Confirmed':'تم التأكيد','Confirmed bags':'الحقائب المؤكدة','Country':'الدولة','Courier':'شركة التوصيل','Courier company':'شركة التوصيل','Courier reference':'رقم شحنة التوصيل',
'Create order':'إنشاء الطلب','Create report':'إنشاء البلاغ','Created':'تاريخ الإنشاء','Created by':'أنشأه','Criterion':'المعيار','Current password':'كلمة المرور الحالية','Custom permissions':'صلاحيات مخصصة',
'Damage description':'وصف الضرر','Damaged':'متضررة','Damaged bags':'حقائب متضررة','Dashboard':'لوحة التحكم','Date':'التاريخ','Date applies to':'التاريخ يخص','Delayed':'متأخرة','Delayed bags':'حقائب متأخرة',
'Delivered':'تم التسليم','Delivered at':'وقت التسليم','Deliveries':'التسليم','Delivery':'التسليم','Delivery address':'عنوان التسليم','Delivery confirmed':'تم تأكيد التسليم','Delivery order':'طلب التسليم','Delivery order {n} created':'تم إنشاء طلب التسليم {n}',
'Demo data loaded':'تم تحميل البيانات التجريبية','Demo users:':'مستخدمو التجربة:','Departure airport':'مطار المغادرة','Description':'الوصف','Details':'التفاصيل','Disabled':'معطل','Distinguishing marks, straps, stickers…':'علامات مميزة، أحزمة، ملصقات…','Due':'الاستحقاق',
'E-mail':'البريد الإلكتروني','Edit':'تعديل','Edit report':'تعديل البلاغ','Edit user':'تعديل المستخدم','Entity':'الكيان','Event':'الحدث','Event added':'تمت إضافة الحدث','Event history':'سجل الأحداث','Export CSV':'تصدير CSV',
'Find matches':'البحث عن مطابقات','Flight':'الرحلة','Flight date':'تاريخ الرحلة','Flight date (if known)':'تاريخ الرحلة (إن عُرف)','Flight number':'رقم الرحلة','Flight number (if known)':'رقم الرحلة (إن عُرف)',
'Found':'موجودة','Found at':'مكان العثور','Found at airport':'مطار العثور','Found bag':'حقيبة موجودة','Found bags':'الحقائب الموجودة','Found on':'تاريخ العثور','Found ref':'رقم الحقيبة','Found reference':'رقم الحقيبة الموجودة','Found-bag reports':'بلاغات الحقائب الموجودة',
'From':'من','To':'إلى','From date':'من تاريخ','From station':'من محطة','Full name':'الاسم الكامل',
'IATA code':'رمز IATA','ID number / code / note':'رقم الهوية / الرمز / ملاحظة','In transit':'قيد النقل','Inbox':'الوارد',
'Last 14 days':'آخر 14 يومًا','Last sign-in':'آخر دخول','Link a found bag manually':'ربط حقيبة موجودة يدويًا','Linked case (optional)':'البلاغ المرتبط (اختياري)','Load demo data':'تحميل بيانات تجريبية',
'Load sample users, cases, found bags, messages and deliveries?':'تحميل مستخدمين وبلاغات وحقائب موجودة ورسائل وطلبات تسليم تجريبية؟','Loading…':'جارٍ التحميل…','Lost':'مفقودة','Lost bag':'الحقيبة المفقودة','Lost case':'بلاغ الفقد',
'Match added for review (score {n})':'تمت إضافة المطابقة للمراجعة (الدرجة {n})','Match confirmed':'تم تأكيد المطابقة','Match rejected':'تم رفض المطابقة','Match review':'مراجعة المطابقة','Matches':'المطابقات','Matches awaiting review':'مطابقات بانتظار المراجعة','Matching':'المطابقة',
'Matching finished: {n} new, {u} updated ({p} pairs checked)':'اكتملت المطابقة: {n} جديدة، {u} محدّثة (تم فحص {p} زوجًا)','Message':'الرسالة','Message sent':'تم إرسال الرسالة','Message station':'مراسلة محطة','Messages':'الرسائل','Missing':'مفقودة','Missing bags':'حقائب مفقودة',
'Name':'الاسم','Name on tag / label':'الاسم على البطاقة / الملصق','New':'جديد','New message':'رسالة جديدة','New message received':'وصلت رسالة جديدة','New password':'كلمة المرور الجديدة','New report':'بلاغ جديد','New reports':'بلاغات جديدة','New user':'مستخدم جديد',
'No delivery orders yet':'لا توجد طلبات تسليم بعد','No found bags match your search':'لا توجد حقائب موجودة تطابق بحثك','No matches yet':'لا توجد مطابقات بعد','No messages':'لا توجد رسائل','No messages linked to this case':'لا توجد رسائل مرتبطة بهذا البلاغ','No overdue cases':'لا توجد بلاغات متأخرة','No reports match your search':'لا توجد بلاغات تطابق بحثك',
'Not yet confirmed':'لم يتم التأكيد بعد','Notes':'ملاحظات','Nothing to show':'لا يوجد ما يمكن عرضه','Notifications':'الإشعارات',
'Open':'فتح','Order no.':'رقم الطلب','Order, case, recipient, courier…':'الطلب، البلاغ، المستلم، شركة التوصيل…','Outbox':'الصادر','Overdue':'متأخر','Overdue cases':'بلاغات متأخرة','Overdue only':'المتأخرة فقط','Overview':'نظرة عامة',
'Passenger':'الراكب','Passenger name':'اسم الراكب','Password':'كلمة المرور','Password (leave empty to generate)':'كلمة المرور (اتركها فارغة للتوليد التلقائي)','Password changed':'تم تغيير كلمة المرور','Password for all demo users (shown once):':'كلمة مرور جميع مستخدمي التجربة (تظهر مرة واحدة):','Password reset':'إعادة تعيين كلمة المرور','Passwords do not match':'كلمتا المرور غير متطابقتين',
'Phone':'الهاتف','Points':'النقاط','Potential matches':'مطابقات محتملة','Print / PDF':'طباعة / PDF','Priority':'الأولوية','Proof of delivery':'إثبات التسليم','Proof type':'نوع الإثبات',
'Proposed matches compare lost bags with found bags. Nothing is confirmed until a staff member reviews it.':'تقارن المطابقات المقترحة الحقائب المفقودة بالحقائب الموجودة. لا يتم تأكيد شيء حتى يراجعه موظف.',
'Quick search':'بحث سريع','Read':'مقروءة','Receipt':'الاستلام','Receipt confirmed':'تم تأكيد الاستلام','Received by':'استلمها','Recent activity':'النشاط الأخير','Recipient':'المستلم','Recipient name':'اسم المستلم','Reference data':'البيانات المرجعية',
'Reference, tag, colour, brand…':'الرقم، البطاقة، اللون، العلامة…','Reference, tag, passenger, flight…':'الرقم، البطاقة، الراكب، الرحلة…','Register found bag':'تسجيل حقيبة موجودة','Reject':'رفض','Remove':'حذف','Repeat new password':'أعد كتابة كلمة المرور الجديدة','Reply':'الرد',
'Report':'البلاغ','Report date':'تاريخ البلاغ','Report type':'نوع البلاغ','Reported':'تاريخ التسجيل','Reporting station':'محطة التسجيل','Reports':'التقارير','Reports by airline':'البلاغات حسب شركة الطيران','Reports by status':'البلاغات حسب الحالة','Reports by type':'البلاغات حسب النوع','Reports by type and status':'البلاغات حسب النوع والحالة',
'Request failed':'فشل الطلب','Reset':'إعادة ضبط','Reset password':'إعادة تعيين كلمة المرور','Reset the password of {u}?':'إعادة تعيين كلمة مرور {u}؟','Resolved':'تمت المعالجة','Result':'النتيجة','Review':'مراجعة','Review note':'ملاحظة المراجعة','Role':'الدور','Route':'المسار','Rows per page':'عدد الصفوف','Run matching':'تشغيل المطابقة',
'Save':'حفظ','Save changes':'حفظ التعديلات','Saved':'تم الحفظ','Saved — {n} potential match(es) found':'تم الحفظ — تم العثور على {n} مطابقة محتملة','Score':'الدرجة','Search':'بحث','Search case, tag, passenger, flight…':'ابحث برقم البلاغ أو البطاقة أو الراكب أو الرحلة…','Search details':'بحث في التفاصيل','Search subject / case':'بحث في الموضوع / البلاغ',
'Send':'إرسال','Send reply':'إرسال الرد','Session expired, please sign in again':'انتهت الجلسة، سجّل الدخول مرة أخرى','Shelf / office':'الرف / المكتب','Sign in':'تسجيل الدخول','Sign out':'تسجيل الخروج','Size':'الحجم','Station':'المحطة','Station messages':'رسائل المحطات','Status':'الحالة','Status updated':'تم تحديث الحالة','Storage location':'مكان التخزين','Subject':'الموضوع',
'Temporary password (shown once):':'كلمة مرور مؤقتة (تظهر مرة واحدة):','The register is empty.':'سجل البلاغات فارغ.','Ticket number':'رقم التذكرة','Time':'الوقت','Timeline':'التتبع','To date':'إلى تاريخ','To station':'إلى محطة','Total':'الإجمالي','Total reports':'إجمالي البلاغات','Transit stations':'محطات الترانزيت','Type':'النوع',
'Unread messages':'رسائل غير مقروءة','Unread only':'غير المقروءة فقط','Use the role’s default permissions':'استخدام الصلاحيات الافتراضية للدور','User':'المستخدم','User created':'تم إنشاء المستخدم','Username':'اسم المستخدم','Users':'المستخدمون','View':'عرض',
'Weight (kg)':'الوزن (كجم)','Where and when it was found':'أين ومتى تم العثور عليها','Why this match was proposed':'سبب اقتراح هذه المطابقة','You do not have permission to create reports':'ليست لديك صلاحية إنشاء بلاغات','{n} cases created.':'تم إنشاء {n} بلاغًا.'};

'use strict';
const $=(s,r=document)=>r.querySelector(s),$$=(s,r=document)=>Array.from(r.querySelectorAll(s));
const esc=v=>String(v==null?'':v).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const S={user:null,csrf:'',meta:null,lang:'ar',notif:null,timers:[],tok:0,pollTimer:null};
try{S.lang=localStorage.getItem('at_lang')||'ar'}catch(e){}
const can=p=>!!S.user&&S.user.perms.indexOf(p)>=0;
const PFX=/^(status|type|prio|role|event|bag|size|dst|fst|proof|perm|mk|ml)\.(.+)$/;
const human=x=>{x=x.replace(/[._]/g,' ');if(/^[A-Z ]+$/.test(x))x=x.toLowerCase();return x.charAt(0).toUpperCase()+x.slice(1)};
(function(){
const AR2={'Add airline':'إضافة شركة طيران','Edit airline':'تعديل شركة طيران','Airline code':'رمز الشركة','Official name':'الاسم الرسمي','Country':'الدولة','Contact phone':'رقم التواصل','Email':'البريد الإلكتروني','Search':'بحث','Code, name, country, email':'الرمز أو الاسم أو الدولة أو البريد','Status':'الحالة','Active':'نشطة','Suspended':'موقوفة','Added by':'أضافها','Linked records':'سجلات مرتبطة','Code':'الرمز','Edit':'تعديل','Suspend':'إيقاف','Reactivate':'إعادة تفعيل','Delete':'حذف','Saved':'تم الحفظ',
'Suspend {a}? Existing records are kept, but it can no longer be used in new reports.':'إيقاف {a}؟ تبقى السجلات الحالية كما هي، لكن لا يمكن استخدامها في بلاغات جديدة.','Reactivate {a}?':'إعادة تفعيل {a}؟','Delete {a}? This cannot be undone.':'حذف {a}؟ لا يمكن التراجع.',
'Employee activity':'نشاط الموظفين','Overview':'نظرة عامة','Activity log':'سجل النشاط','Performance report':'تقرير الأداء','Online':'متصل','Idle':'خامل','Offline':'غير متصل','Success':'ناجحة','Failed':'فاشلة','Date':'التاريخ','Station':'المحطة','Role':'الدور','Employee':'الموظف','Reset':'إعادة ضبط','Last sign-in':'آخر دخول','Last activity':'آخر نشاط','Last sign-out':'آخر خروج','Logged in (min)':'مدة الدخول (د)','Active (min)':'نشاط فعلي (د)','Idle (min)':'خمول (د)','Operations':'العمليات','Reports added':'بلاغات أضافها','Cases handled':'بلاغات عالجها','Matches reviewed':'مطابقات راجعها','Deliveries':'التسليمات','Failed / review':'فاشلة / مراجعة',
'Active time counts only real interaction with the system. A long gap is shown as idle time, not as proof that the employee is not working.':'النشاط الفعلي يُحسب من التفاعل الحقيقي مع النظام فقط. الفجوة الطويلة تظهر كخمول وليست دليلًا على أن الموظف لا يعمل.',
'Activity settings':'إعدادات النشاط','Idle threshold (minutes)':'حد الخمول (دقائق)','Keep logs for (days, 0 = forever)':'مدة الاحتفاظ بالسجلات (أيام، 0 = دائمًا)','Save':'حفظ','Verify log integrity':'فحص سلامة السجل','Purge old logs':'حذف السجلات القديمة','Log integrity verified: {n} records, chain intact.':'سلامة السجل سليمة: {n} سجل والسلسلة متصلة.','Integrity check FAILED at record {id}.':'فشل فحص السلامة عند السجل {id}.','Purged {n} old records.':'تم حذف {n} سجل قديم.','Delete log records older than the retention period? This cannot be undone.':'حذف السجلات الأقدم من مدة الاحتفاظ؟ لا يمكن التراجع.',
'Search details':'بحث في التفاصيل','Action':'العملية','Result':'النتيجة','From date':'من تاريخ','To date':'إلى تاريخ','records':'سجل','Time':'الوقت','Section':'القسم','Description':'الوصف','Export CSV':'تصدير CSV','Period':'الفترة','Daily':'يومي','Weekly (7 days)':'أسبوعي (7 أيام)','Monthly (30 days)':'شهري (30 يومًا)','Ending on':'تنتهي في','Show':'عرض','compared with':'مقارنة بـ','Failed operations':'عمليات فاشلة','Overdue cases touched':'بلاغات متأخرة تم التعامل معها','Avg processing (h)':'متوسط وقت المعالجة (ساعة)','Open cases at station':'بلاغات مفتوحة بالمحطة',
'Read these figures against the station workload and the employee role. They are not a click count, and work done outside the system is not visible here.':'اقرأ هذه الأرقام بالنسبة لحجم العمل في المحطة ودور الموظف. فهي ليست عدد نقرات، والعمل خارج النظام لا يظهر هنا.',
'Download database backup':'تنزيل نسخة احتياطية من القاعدة','perm.airline.view':'عرض شركات الطيران','perm.airline.manage':'إدارة شركات الطيران (إضافة/تعديل/إيقاف)','perm.airline.delete':'حذف شركات الطيران','perm.activity.team':'عرض نشاط موظفي المحطة','perm.activity.all':'عرض نشاط جميع الموظفين','perm.activity.manage':'إعدادات النشاط وسجلات الاحتفاظ'};
for(const k in AR2)if(AR[k]===undefined)AR[k]=AR2[k];
Object.assign(EN,{'perm.airline.view':'View airlines','perm.airline.manage':'Manage airlines (add / edit / suspend)','perm.airline.delete':'Delete airlines','perm.activity.team':'View station team activity','perm.activity.all':'View all employee activity','perm.activity.manage':'Activity settings & log retention'});
})();
const t=k=>{if(S.lang==='ar'&&AR[k]!==undefined)return AR[k];if(EN[k]!==undefined)return EN[k];const m=PFX.exec(k);return m?human(m[2]):k};
const tf=(k,o)=>{let s=t(k);for(const n in o)s=s.split('{'+n+'}').join(o[n]);return s};
const IC={
dash:'<rect x="3" y="3" width="7" height="7"/><rect x="14" y="3" width="7" height="7"/><rect x="14" y="14" width="7" height="7"/><rect x="3" y="14" width="7" height="7"/>',
plus:'<line x1="12" y1="5" x2="12" y2="19"/><line x1="5" y1="12" x2="19" y2="12"/>',
search:'<circle cx="11" cy="11" r="7"/><line x1="21" y1="21" x2="16.65" y2="16.65"/>',
box:'<path d="M21 8l-9-5-9 5v8l9 5 9-5z"/><path d="M3 8l9 5 9-5M12 13v8"/>',
link:'<path d="M10 13a5 5 0 0 0 7.5.5l3-3a5 5 0 0 0-7-7l-1.7 1.7"/><path d="M14 11a5 5 0 0 0-7.5-.5l-3 3a5 5 0 0 0 7 7l1.7-1.7"/>',
mail:'<rect x="3" y="5" width="18" height="14" rx="2"/><polyline points="3,7 12,13 21,7"/>',
truck:'<rect x="1" y="6" width="14" height="10"/><path d="M15 9h4l3 3v4h-7z"/><circle cx="6" cy="18" r="2"/><circle cx="18" cy="18" r="2"/>',
chart:'<line x1="6" y1="20" x2="6" y2="11"/><line x1="12" y1="20" x2="12" y2="4"/><line x1="18" y1="20" x2="18" y2="14"/>',
users:'<circle cx="9" cy="8" r="4"/><path d="M2 21v-1a6 6 0 0 1 6-6h2a6 6 0 0 1 6 6v1"/><path d="M17 4a4 4 0 0 1 0 8M22 21v-1a6 6 0 0 0-4-5.6"/>',
shield:'<path d="M12 3l8 3v6c0 5-3.5 8-8 9-4.5-1-8-4-8-9V6z"/>',
db:'<ellipse cx="12" cy="5" rx="8" ry="3"/><path d="M4 5v14c0 1.7 3.6 3 8 3s8-1.3 8-3V5"/><path d="M4 12c0 1.7 3.6 3 8 3s8-1.3 8-3"/>',
bell:'<path d="M6 17V11a6 6 0 0 1 12 0v6l2 2H4z"/><path d="M10 21a2 2 0 0 0 4 0"/>',
globe:'<circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c3 3 3 15 0 18M12 3c-3 3-3 15 0 18"/>',
menu:'<line x1="3" y1="6" x2="21" y2="6"/><line x1="3" y1="12" x2="21" y2="12"/><line x1="3" y1="18" x2="21" y2="18"/>',
edit:'<path d="M12 20h9"/><path d="M16.5 3.5a2.1 2.1 0 0 1 3 3L7 19l-4 1 1-4z"/>',
print:'<rect x="6" y="3" width="12" height="6"/><rect x="4" y="9" width="16" height="9" rx="1"/><rect x="7" y="14" width="10" height="7"/>',
down:'<path d="M12 4v11M7 11l5 5 5-5M5 20h14"/>',
pulse:'<polyline points="3,12 7,12 10,4 14,20 17,12 21,12"/>',
plane:'<path d="M2 16l9-3V7a2 2 0 0 1 4 0v6l7 3v2l-7-2v3l2 2v1l-4-1-4 1v-1l2-2v-3l-9 2z"/>'};
const ico=n=>'<svg viewBox="0 0 24 24" aria-hidden="true">'+(IC[n]||'')+'</svg>';
const LOC=()=>S.lang==='ar'?'ar-EG-u-nu-latn':'en-GB';
const dt=s=>{if(!s)return '';const d=new Date(String(s).replace(' ','T')+'Z');return isNaN(d)?esc(s):d.toLocaleString(LOC(),{day:'2-digit',month:'short',year:'numeric',hour:'2-digit',minute:'2-digit'})};
const dd=s=>{if(!s)return '';const d=new Date(String(s).slice(0,10)+'T00:00:00Z');return isNaN(d)?esc(s):d.toLocaleDateString(LOC(),{day:'2-digit',month:'short',year:'numeric',timeZone:'UTC'})};
const bd=(k,v)=>v?'<span class="b b-'+esc(v)+'">'+esc(t(k+'.'+v))+'</span>':'';
const mono=v=>v?'<span class="mono">'+esc(v)+'</span>':'';
const todayStr=()=>new Date().toISOString().slice(0,10);
const qstr=o=>{const p=new URLSearchParams();for(const k in o){const v=o[k];if(v!==''&&v!=null&&v!==false)p.set(k,v===true?'1':v)}return p.toString()};
function go(path,o){const qs=o?qstr(o):'';const h='#'+path+(qs?'?'+qs:'');if(location.hash===h)route();else location.hash=h}
function main(h,tk){if(tk!==undefined&&tk!==S.tok)return false;$('#main').innerHTML=h;return true}
async function api(method,url,body){
  const o={method:method,headers:{Accept:'application/json'},credentials:'same-origin'};
  if(method!=='GET'){o.headers['Content-Type']='application/json';o.headers['X-CSRF-Token']=S.csrf;o.body=JSON.stringify(body||{})}
  let r;try{r=await fetch(url,o)}catch(e){throw Object.assign(new Error(t('Cannot reach the server')),{network:1})}
  let d=null;try{d=await r.json()}catch(e){}
  if(!r.ok){const er=(d&&d.error)||{en:'Request failed',ar:'فشل الطلب'};
    const exp=r.status===401&&!!S.user;if(exp){S.user=null;showLogin(t('Session expired, please sign in again'))}
    throw Object.assign(new Error(er[S.lang]||er.en),{field:er.field,status:r.status,expired:exp})}
  return d}
function toast(m,k){const el=document.createElement('div');el.className='toast '+(k||'');el.textContent=m;$('#toasts').appendChild(el);setTimeout(()=>el.remove(),k==='err'?6500:3800)}
function markField(n,root){const el=$('[name="'+n+'"]',root||document);if(el){el.classList.add('err');el.focus();el.scrollIntoView({block:'center'});el.addEventListener('input',()=>el.classList.remove('err'),{once:true})}}
async function run(fn,btn,root){if(btn)btn.disabled=true;try{return await fn()}catch(e){if(e.expired)return;if(e.field)markField(e.field,root);toast(e.message,'err')}finally{if(btn)btn.disabled=false}}
function modal(title,html,o){o=o||{};const root=$('#modal-root');
  root.insertAdjacentHTML('beforeend','<div class="mask"><div class="modal'+(o.wide?' wide':'')+'" role="dialog" aria-modal="true"><div class="mh"><h3>'+title+'</h3><button type="button" class="x" data-close aria-label="close">&times;</button></div><div class="mb">'+html+'</div></div></div>');
  const el=root.lastElementChild;const close=()=>{el.remove();if(o.onclose)o.onclose()};
  el.addEventListener('mousedown',e=>{if(e.target===el)close()});
  $$('[data-close]',el).forEach(b=>b.addEventListener('click',close));
  const f=$('input:not([type=hidden]),select,textarea',el);if(f&&!o.nofocus)f.focus();
  return{el:el,close:close,$:s=>$(s,el),$$:s=>$$(s,el)}}
document.addEventListener('keydown',e=>{if(e.key==='Escape'){const m=$$('.mask');if(m.length){const b=$('[data-close]',m[m.length-1]);if(b)b.click()}}});
function fld(name,label,o){o=o||{};
  let opts=o.opts;
  if(opts&&o.val&&!opts.some(x=>String(Array.isArray(x)?x[0]:x)===String(o.val)))opts=opts.concat([[o.val,o.val]]);
  const req=o.req?' <i class="rq">*</i>':'';let inp;
  if(opts)inp='<select name="'+name+'"'+(o.attrs?' '+o.attrs:'')+'>'+(o.req?'':'<option value=""></option>')+opts.map(x=>{const v=Array.isArray(x)?x[0]:x,l=Array.isArray(x)?x[1]:x;return '<option value="'+esc(v)+'"'+(String(o.val==null?'':o.val)===String(v)?' selected':'')+'>'+esc(l)+'</option>'}).join('')+'</select>';
  else if(o.rows)inp='<textarea name="'+name+'" rows="'+o.rows+'" maxlength="'+(o.max||500)+'" placeholder="'+esc(o.ph||'')+'">'+esc(o.val==null?'':o.val)+'</textarea>';
  else inp='<input name="'+name+'" type="'+(o.type||'text')+'" value="'+esc(o.val==null?'':o.val)+'"'+(o.list?' list="'+o.list+'"':'')+' placeholder="'+esc(o.ph||'')+'" maxlength="'+(o.max||120)+'"'+(o.up?' style="text-transform:uppercase"':'')+(o.attrs?' '+o.attrs:'')+' autocomplete="off">';
  return '<label class="f '+(o.cls||'')+'"><span>'+label+req+'</span>'+inp+'</label>'}
function val(root){const o={};$$('input[name],select[name],textarea[name]',root).forEach(e=>{o[e.name]=e.type==='checkbox'?e.checked:e.value.trim()});return o}
const enumOpts=(p,l)=>l.map(x=>[x,t(p+'.'+x)]);
const airlineOpts=(all,cur)=>S.meta.airlines.filter(a=>all||a.status!=='SUSPENDED'||a.iata_code===cur).map(a=>[a.iata_code,a.iata_code+' — '+a.name+(a.status==='SUSPENDED'?' ('+t('Suspended')+')':'')]);
const COLORS=['Black','White','Red','Blue','Navy blue','Green','Grey','Silver','Brown','Beige','Pink','Purple','Orange','Yellow','Gold','Burgundy','أسود','أبيض','أحمر','أزرق','كحلي','أخضر','رمادي','فضي','بني','بيج','وردي','بنفسجي','برتقالي','أصفر','ذهبي'];
function buildLists(){$('#lists').innerHTML='<datalist id="dl-airports">'+S.meta.airports.map(a=>'<option value="'+a.iata_code+'" label="'+esc(a.city+' - '+a.name)+'"></option>').join('')+'</datalist><datalist id="dl-colors">'+COLORS.map(c=>'<option value="'+c+'"></option>').join('')+'</datalist><datalist id="dl-couriers"><option value="Airport pickup"></option><option value="Aramex"></option><option value="DHL"></option><option value="FedEx"></option><option value="SMSA"></option><option value="Bosta"></option></datalist>'}
function pager(res){
  if(!res.total)return '';const from=(res.page-1)*res.per_page+1,to=Math.min(res.total,res.page*res.per_page),ar=S.lang==='ar';
  return '<div class="pg"><span>'+from+'–'+to+' / '+res.total+'</span><span class="acts"><button class="btn s" data-pg="'+(res.page-1)+'"'+(res.page<=1?' disabled':'')+'>'+(ar?'›':'‹')+'</button><span>'+res.page+' / '+res.pages+'</span><button class="btn s" data-pg="'+(res.page+1)+'"'+(res.page>=res.pages?' disabled':'')+'>'+(ar?'‹':'›')+'</button></span></div>'}
function th(label,key,q,def){const on=(q.sort||def)===key;return '<th data-sort="'+key+'" class="'+(on?'sorted '+((q.dir||'desc')==='asc'?'asc':''):'')+'">'+t(label)+'</th>'}
function bindList(root,path,q,def){
  $$('[data-pg]',root).forEach(b=>b.addEventListener('click',()=>go(path,Object.assign({},q,{page:b.dataset.pg}))));
  $$('th[data-sort]',root).forEach(h=>h.addEventListener('click',()=>{const k=h.dataset.sort,cur=q.sort||def,d=(q.dir||'desc')==='desc'&&cur===k?'asc':'desc';go(path,Object.assign({},q,{sort:k,dir:d,page:1}))}));
  $$('tr[data-href]',root).forEach(r=>r.addEventListener('click',e=>{if(e.target.closest('a,button'))return;location.hash=r.dataset.href}))}
const scoreBar=n=>{const c=n>=80?'#1b7f4b':n>=60?'#d99a00':'#6b7785';return '<span class="sc"><span class="tr"><i style="width:'+n+'%;background:'+c+'"></i></span><b>'+n+'</b></span>'};
const kv=rows=>'<dl class="kv">'+rows.map(r=>'<dt>'+t(r[0])+'</dt><dd>'+(r[1]||'<span class="muted">—</span>')+'</dd>').join('')+'</dl>';
const empty=m=>'<div class="empty">'+t(m||'Nothing to show')+'</div>';
/* ---------- charts (pure SVG) ---------- */
function svgBars(items){const W=320,H=170,mx=Math.max(1,...items.map(i=>i.v)),n=items.length,bw=W/n-16;
  return '<svg class="chart" viewBox="0 0 '+W+' '+H+'">'+items.map((it,i)=>{const h=(H-44)*it.v/mx,x=i*(W/n)+8;return '<rect x="'+x+'" y="'+(H-22-h)+'" width="'+bw+'" height="'+Math.max(h,1)+'" rx="2" fill="'+it.c+'"/><text x="'+(x+bw/2)+'" y="'+(H-8)+'" text-anchor="middle" class="ct">'+esc(it.l)+'</text><text x="'+(x+bw/2)+'" y="'+(H-26-h)+'" text-anchor="middle" class="cv">'+it.v+'</text>'}).join('')+'</svg>'}
function svgDonut(items){const R=58,C=2*Math.PI*R,tot=items.reduce((a,b)=>a+b.v,0);let off=0;
  const arcs=items.filter(i=>i.v).map(i=>{const len=C*i.v/(tot||1),s='<circle r="'+R+'" cx="80" cy="80" fill="none" stroke="'+i.c+'" stroke-width="22" stroke-dasharray="'+len+' '+(C-len)+'" stroke-dashoffset="'+(-off)+'" transform="rotate(-90 80 80)"/>';off+=len;return s}).join('');
  return '<div class="donut"><svg viewBox="0 0 160 160"><circle r="'+R+'" cx="80" cy="80" fill="none" stroke="#e5eaef" stroke-width="22"/>'+arcs+'<text x="80" y="86" text-anchor="middle" style="font:700 22px sans-serif;fill:#16212c">'+tot+'</text></svg><div class="lg" style="flex-direction:column;gap:5px">'+items.map(i=>'<span><i style="background:'+i.c+'"></i>'+esc(i.l)+' — <b>'+i.v+'</b></span>').join('')+'</div></div>'}
function svgLines(days,series){const W=340,H=170,L=26,mx=Math.max(1,...series.flatMap(s=>s.v)),n=days.length,x=i=>L+i*(W-L-8)/(n-1),y=v=>H-24-(H-44)*v/mx;
  let g='';for(let i=0;i<=3;i++){const v=Math.round(mx*i/3),yy=y(v);g+='<line x1="'+L+'" x2="'+(W-6)+'" y1="'+yy+'" y2="'+yy+'" stroke="#e5eaef"/><text x="'+(L-4)+'" y="'+(yy+3)+'" text-anchor="end" class="ct">'+v+'</text>'}
  days.forEach((d,i)=>{if(i%3===0)g+='<text x="'+x(i)+'" y="'+(H-8)+'" text-anchor="middle" class="ct">'+d.slice(5)+'</text>'});
  series.forEach(s=>{g+='<polyline fill="none" stroke="'+s.c+'" stroke-width="2.4" stroke-linejoin="round" points="'+s.v.map((v,i)=>x(i)+','+y(v)).join(' ')+'"/>'+s.v.map((v,i)=>'<circle cx="'+x(i)+'" cy="'+y(v)+'" r="2.6" fill="'+s.c+'"/>').join('')});
  return '<svg class="chart" viewBox="0 0 '+W+' '+H+'">'+g+'</svg><div class="lg">'+series.map(s=>'<span><i style="background:'+s.c+'"></i>'+esc(s.l)+'</span>').join('')+'</div>'}
/* ---------- shell, router ---------- */
const NAV=[['dashboard','dash','Dashboard','case.view'],['new','plus','New report','case.create|found.create'],['cases','search','Cases & search','case.view'],['found','box','Found bags','found.view'],['matching','link','Matching','case.view'],['messages','mail','Messages','msg.view'],['deliveries','truck','Deliveries','delivery.view'],['reports','chart','Reports','report.view'],['airlines','plane','Airlines','airline.view'],['activity','pulse','Employee activity','case.view|audit.view|activity.team|activity.all'],null,['users','users','Users','user.manage'],['audit','shield','Audit log','audit.view'],['refdata','db','Reference data','refdata.manage']];
const canAny=s=>s.split('|').some(can);
const applyDir=()=>{document.documentElement.dir=S.lang==='ar'?'rtl':'ltr';document.documentElement.lang=S.lang};
function setLang(l){S.lang=l;try{localStorage.setItem('at_lang',l)}catch(e){}applyDir();if(S.user){showApp();route();poll()}else showLogin()}
function showLogin(msg){
  applyDir();S.user=null;clearInterval(S.pollTimer);
  $('#root').innerHTML='<div class="loginwrap"><form class="login" id="lf"><div class="strip"><span>IAB AERO</span><span>BAG-OPS</span></div><div class="in"><div style="text-align:center"><h1>IAB aero</h1><p style="margin:3px 0 6px;font-size:12px;font-weight:500">made by: Ahmed yahia and zaatar ai</p><p>'+t('Baggage tracing & case management')+'</p></div>'+(msg?'<div class="b b-URGENT" style="white-space:normal;padding:6px 9px">'+esc(msg)+'</div>':'')+'<label class="f"><span>'+t('Username')+'</span><input name="username" autocomplete="username" required autofocus></label><label class="f"><span>'+t('Password')+'</span><input name="password" type="password" autocomplete="current-password" required></label><button class="btn p" style="justify-content:center">'+t('Sign in')+'</button></div><div class="ft"><span></span><button type="button" class="btn s" id="ll">'+(S.lang==='ar'?'English':'العربية')+'</button></div></form></div>';
  $('#ll').onclick=()=>setLang(S.lang==='ar'?'en':'ar');
  $('#lf').onsubmit=e=>{e.preventDefault();const f=e.target;run(async()=>{const d=await api('POST','/api/login',{username:f.username.value,password:f.password.value});S.user=d.user;S.csrf=d.csrf;await start()},$('button.p',f),f)}}
function showApp(){
  const u=S.user;
  $('#root').innerHTML='<header id="top"><button class="tb" id="menu" aria-label="menu">'+ico('menu')+'</button><a class="logo" href="#/dashboard">'+ico('plane')+'<span class="lt">IAB aero<small>made by: Ahmed yahia and zaatar ai</small></span></a><input id="qs" type="search" placeholder="'+esc(t('Search case, tag, passenger, flight…'))+'"><span class="sp"></span>'+(u.station?'<span class="chip hide">'+esc(u.station)+'</span>':'')+'<button class="tb" id="bell" aria-label="notifications">'+ico('bell')+'<span class="dot" hidden></span></button><button class="tb" id="lang">'+ico('globe')+(S.lang==='ar'?'EN':'عربي')+'</button><button class="tb" id="um">'+esc(u.full_name)+' ▾</button></header><div id="shell"><nav id="side">'+NAV.map(n=>n===null?'<div class="sep"></div>':(canAny(n[3])?'<a href="#/'+n[0]+'" data-r="'+n[0]+'">'+ico(n[1])+'<span>'+t(n[2])+'</span></a>':'')).join('')+'</nav><main id="main"></main></div>';
  $('#menu').onclick=()=>$('#side').classList.toggle('open');
  $('#lang').onclick=()=>setLang(S.lang==='ar'?'en':'ar');
  $('#qs').addEventListener('keydown',e=>{if(e.key==='Enter'&&e.target.value.trim()){go('/cases',{q:e.target.value.trim()});e.target.value=''}});
  $('#bell').onclick=e=>{e.stopPropagation();const n=S.notif||{unread:0,pending_matches:0,overdue:0,latest:[]};
    popup('<div class="hd">'+t('Notifications')+'</div><a href="#/messages?box=inbox&unread=1"><span>'+t('Unread messages')+'</span><b>'+n.unread+'</b></a><a href="#/matching"><span>'+t('Matches awaiting review')+'</span><b>'+n.pending_matches+'</b></a><a href="#/cases?overdue=1"><span>'+t('Overdue cases')+'</span><b>'+n.overdue+'</b></a>'+(n.latest.length?'<hr>'+n.latest.map(m=>'<a href="#/messages?box=inbox"><span>'+esc(m.from_code)+' · '+esc(m.subject)+'</span>'+bd('prio',m.priority)+'</a>').join(''):''))};
  $('#um').onclick=e=>{e.stopPropagation();const p=popup('<div class="hd">'+esc(u.username)+' · '+t('role.'+u.role)+'</div><button data-a="pw">'+t('Change password')+'</button><hr><button data-a="out">'+t('Sign out')+'</button>');
    $('[data-a=pw]',p).onclick=pwModal;$('[data-a=out]',p).onclick=()=>run(async()=>{await api('POST','/api/logout');showLogin()})}}
function popup(html){closePop();const d=document.createElement('div');d.className='pop';d.id='pop';d.innerHTML=html;$('#top').appendChild(d);setTimeout(()=>document.addEventListener('click',closePop,{once:true}),0);return d}
function closePop(){const p=$('#pop');if(p)p.remove()}
function pwModal(){const m=modal(t('Change password'),'<form class="g2" style="grid-template-columns:1fr">'+fld('current',t('Current password'),{type:'password',req:1})+fld('new',t('New password'),{type:'password',req:1})+fld('again',t('Repeat new password'),{type:'password',req:1})+'<div class="mf"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Save')+'</button></div></form>');
  $('form',m.el).onsubmit=e=>{e.preventDefault();const v=val(e.target);if(v.new!==v.again)return toast(t('Passwords do not match'),'err');run(async()=>{await api('POST','/api/me/password',{current:v.current,new:v.new});m.close();toast(t('Password changed'))},$('.p',e.target),e.target)}}
async function poll(){if(!S.user||!(can('msg.view')||can('case.view')))return;try{const n=await api('GET','/api/notifications'),p=S.notif;S.notif=n;const tot=n.unread+n.pending_matches,dot=$('#bell .dot');if(dot){dot.hidden=!tot;dot.textContent=tot}if(p&&n.unread>p.unread)toast(t('New message received'),'warn')}catch(e){}}
async function start(){S.meta=await api('GET','/api/meta');buildLists();showApp();poll();clearInterval(S.pollTimer);S.pollTimer=setInterval(poll,45000);if(!location.hash||location.hash==='#')location.hash='#/dashboard';else route()}
function parse(){const h=(location.hash||'').replace(/^#/,'')||'/dashboard',i=h.indexOf('?');return{p:(i<0?h:h.slice(0,i)).split('/').filter(Boolean),q:Object.fromEntries(new URLSearchParams(i<0?'':h.slice(i+1)))}}
async function route(){
  S.timers.forEach(clearInterval);S.timers=[];closePop();
  const r=parse(),name=r.p[0]||'dashboard',tk=++S.tok;
  $$('#side a').forEach(a=>a.classList.toggle('on',a.dataset.r===name||(name==='case'&&a.dataset.r==='cases')));
  const sd=$('#side');if(sd)sd.classList.remove('open');
  main('<div class="load">'+t('Loading…')+'</div>');
  try{if(name==='cases'&&r.p[1])await vCase(+r.p[1],r.q);else{const f=V[name];if(!f){go('/dashboard');return}await f(r.q)}}
  catch(e){if(tk===S.tok&&e.status!==401)main('<div class="card"><p class="red">'+esc(e.message)+'</p></div>')}}
window.addEventListener('hashchange',()=>{if(S.user)route()});

const V={};
const CASE_T=['MISSING','DELAYED','DAMAGED','FOUND'];
function loadDemo(){if(!confirm(t('Load sample users, cases, found bags, messages and deliveries?')))return;
  run(async()=>{const r=await api('POST','/api/admin/demo');
    modal(t('Demo data loaded'),'<p>'+tf('{n} cases created.',{n:r.cases})+'</p><p>'+t('Demo users:')+' <span class="mono">'+r.users.map(esc).join(', ')+'</span></p><p>'+t('Password for all demo users (shown once):')+' <b class="mono">'+esc(r.password)+'</b></p><div class="mf"><button class="btn p" data-close>OK</button></div>',{onclose:route})})}
V.dashboard=async function(){
  const tk=S.tok,d=await api('GET','/api/dashboard'),k=d.kpi;
  const C={blue:'#1565a8',red:'#c62828',green:'#1b7f4b',amber:'#d99a00',violet:'#6a3fb5',teal:'#0b7f86',orange:'#d9730d',grey:'#6b7785'};
  const cards=[['Total reports',k.total,'/cases',{},C.blue],['Missing bags',k.missing,'/cases',{type:'MISSING',active:1},C.red],['Delayed bags',k.delayed,'/cases',{type:'DELAYED',active:1},C.amber],['Damaged bags',k.damaged,'/cases',{type:'DAMAGED',active:1},C.orange],['Found bags',k.found,'/found',{status:'UNMATCHED,POTENTIAL'},C.green],['Potential matches',k.potential,'/matching',{},C.violet],['Confirmed bags',k.confirmed,'/cases',{status:'CONFIRMED',type:'MISSING,DELAYED,DAMAGED'},C.teal],['In transit',k.in_transit,'/cases',{status:'IN_TRANSIT'},C.amber],['Delivered',k.delivered,'/cases',{status:'DELIVERED'},C.green],['Overdue cases',k.overdue,'/cases',{overdue:1},C.red]];
  const tc={MISSING:C.red,DELAYED:C.amber,DAMAGED:C.orange,FOUND:C.green},sc={OPEN:C.blue,MATCHED:C.violet,CONFIRMED:C.teal,IN_TRANSIT:C.amber,ARRIVED:'#0b9db0',DELIVERED:C.green,CLOSED:C.grey};
  const ov=d.overdue_cases.length?'<div class="tw"><table class="dt"><tbody>'+d.overdue_cases.map(c=>'<tr class="click" data-href="#/cases/'+c.id+'"><td class="late"><a class="mono" href="#/cases/'+c.id+'">'+esc(c.case_ref)+'</a></td><td>'+bd('type',c.case_type)+'</td><td>'+esc(c.passenger||'')+'</td><td class="red nb">'+dd(c.due_date)+'</td></tr>').join('')+'</tbody></table></div>':empty('No overdue cases');
  const rc=d.recent.length?d.recent.map(e=>'<div class="ev"><span class="muted nb">'+dt(e.event_time)+'</span><span>'+bd('event',e.event_type)+' <a class="mono" href="#/cases/'+e.case_id+'">'+esc(e.case_ref)+'</a> '+esc(e.airport||'')+' <span class="muted">'+esc(e.details||'')+'</span></span></div>').join(''):empty();
  if(!main((k.total===0&&can('demo.load')?'<div class="card"><b>'+t('The register is empty.')+'</b> <button class="btn p" id="demo">'+t('Load demo data')+'</button></div>':'')+'<div class="ph"><h2>'+t('Dashboard')+'</h2><div class="acts">'+(can('match.run')?'<button class="btn" id="rm">'+ico('link')+t('Run matching')+'</button>':'')+(can('case.create')||can('found.create')?'<a class="btn p" href="#/new">'+ico('plus')+t('New report')+'</a>':'')+'</div></div><div class="kpis">'+cards.map(c=>'<a class="kpi" style="--c:'+c[4]+'" href="#'+c[2]+(qstr(c[3])?'?'+qstr(c[3]):'')+'"><b>'+c[1]+'</b><span>'+t(c[0])+'</span></a>').join('')+'</div><div class="g3" style="grid-template-columns:repeat(auto-fit,minmax(300px,1fr))"><div class="card"><h3>'+t('Reports by type')+'</h3>'+svgBars(CASE_T.map(x=>({l:t('type.'+x),v:d.by_type[x]||0,c:tc[x]})))+'</div><div class="card"><h3>'+t('Reports by status')+'</h3>'+svgDonut(Object.keys(sc).map(x=>({l:t('status.'+x),v:d.by_status[x]||0,c:sc[x]})))+'</div><div class="card"><h3>'+t('Last 14 days')+'</h3>'+svgLines(d.daily.days,[{l:t('New reports'),v:d.daily.created,c:C.blue},{l:t('Deliveries'),v:d.daily.delivered,c:C.green}])+'</div></div><div class="g2"><div class="card"><h3>'+t('Overdue cases')+'</h3>'+ov+'</div><div class="card"><h3>'+t('Recent activity')+'</h3>'+rc+'</div></div>'+(d.top_airlines.length?'<div class="card"><h3>'+t('Reports by airline')+'</h3>'+svgBars(d.top_airlines.map(a=>({l:a.code,v:a.n,c:'#1b3a57'})))+'</div>':''),tk))return;
  bindList($('#main'),'/dashboard',{},'');
  const dm=$('#demo');if(dm)dm.onclick=loadDemo;
  const rm=$('#rm');if(rm)rm.onclick=()=>runMatching(null,rm);
  S.timers.push(setInterval(()=>{if(!document.querySelector('.mask'))route()},60000))};
function runMatching(caseId,btn,after){run(async()=>{const r=await api('POST','/api/matching/run',caseId?{case_id:caseId}:{});toast(tf('Matching finished: {n} new, {u} updated ({p} pairs checked)',{n:r.new,u:r.updated,p:r.pairs}));(after||route)()},btn)}
/* ---------- case list / advanced search ---------- */
V.cases=async function(q){
  const tk=S.tok,res=await api('GET','/api/cases?'+qstr(q)),E=S.meta.enums;
  const adv=['case_ref','tag','passenger','flight','booking','airport','desc','date_from','date_to','airline','priority','date_field','overdue'].some(k=>q[k]);
  const form='<form id="sf" class="card"><div class="g4">'+fld('q',t('Quick search'),{val:q.q,ph:t('Reference, tag, passenger, flight…')})+fld('type',t('Report type'),{opts:enumOpts('type',E.case_types),val:q.type})+fld('status',t('Status'),{opts:enumOpts('status',E.statuses),val:q.status})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div><details'+(adv?' open':'')+'><summary>'+t('Advanced search')+'</summary><div class="g4">'+fld('case_ref',t('Case reference'),{val:q.case_ref,up:1})+fld('tag',t('Baggage tag'),{val:q.tag,up:1})+fld('passenger',t('Passenger name'),{val:q.passenger})+fld('flight',t('Flight number'),{val:q.flight,up:1})+fld('booking',t('Booking reference'),{val:q.booking,up:1})+fld('airport',t('Airport'),{val:q.airport,up:1,list:'dl-airports',max:3})+fld('desc',t('Bag description'),{val:q.desc})+fld('airline',t('Airline'),{opts:airlineOpts(1),val:q.airline})+fld('priority',t('Priority'),{opts:enumOpts('prio',E.priorities),val:q.priority})+fld('date_field',t('Date applies to'),{opts:[['created',t('Report date')],['flight',t('Flight date')]],val:q.date_field||'created',req:1})+fld('date_from',t('From date'),{type:'date',val:q.date_from})+fld('date_to',t('To date'),{type:'date',val:q.date_to})+fld('per_page',t('Rows per page'),{opts:[10,25,50,100],val:q.per_page||25,req:1})+'<label class="ck" style="align-self:end"><input type="checkbox" name="overdue"'+(q.overdue?' checked':'')+'>'+t('Overdue only')+'</label></div></details></form>';
  const ex=Object.assign({},q);delete ex.page;
  const rows=res.rows.map(r=>'<tr class="click" data-href="#/cases/'+r.id+'"><td class="'+(r.overdue?'late':'')+' nb"><a class="mono" href="#/cases/'+r.id+'">'+esc(r.case_ref)+'</a></td><td>'+bd('type',r.case_type)+'</td><td>'+bd('status',r.status)+'</td><td>'+bd('prio',r.priority)+'</td><td>'+esc(r.passenger||'—')+'</td><td class="nb">'+mono(r.flight_number)+(r.flight_date?' <span class="muted">'+dd(r.flight_date)+'</span>':'')+'</td><td class="nb" dir="ltr">'+(r.origin?esc(r.origin)+' → '+esc(r.dest):'')+'</td><td>'+mono(r.tags)+'</td><td>'+esc(r.station)+'</td><td class="nb">'+dd(r.created_at)+'</td><td class="nb'+(r.overdue?' red':'')+'">'+dd(r.due_date)+'</td><td>'+(r.pending_matches?'<span class="b b-MATCHED">'+r.pending_matches+'</span>':'')+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Cases & search')+' <span class="muted">('+res.total+')</span></h2><div class="acts">'+(can('export')?'<a class="btn" href="/export/cases.csv?'+qstr(ex)+'">'+ico('down')+t('Export CSV')+'</a>':'')+(can('case.create')?'<a class="btn p" href="#/new">'+ico('plus')+t('New report')+'</a>':'')+'</div></div>'+form+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr>'+th('Case ref','case_ref',q,'created_at')+th('Type','type',q,'created_at')+th('Status','status',q,'created_at')+th('Priority','priority',q,'created_at')+th('Passenger','passenger',q,'created_at')+th('Flight','flight_date',q,'created_at')+'<th>'+t('Route')+'</th><th>'+t('Bag tags')+'</th>'+th('Station','station',q,'created_at')+th('Reported','created_at',q,'created_at')+th('Due','due_date',q,'created_at')+'<th>'+t('Matches')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty('No reports match your search')),tk))return;
  const f=$('#sf');f.onsubmit=e=>{e.preventDefault();const v=val(f);v.page=1;if(q.sort){v.sort=q.sort;v.dir=q.dir}go('/cases',v)};$('#rs').onclick=()=>go('/cases');
  bindList($('#main'),'/cases',q,'created_at')};
/* ---------- new / edit report ---------- */
const bagCard=(it,n)=>'<div class="bagcard" data-id="'+(it.id||'')+'"><div class="top"><span>'+t('Bag')+' '+n+'</span>'+(n>1&&!it.id?'<button type="button" class="btn s" data-rm>'+t('Remove')+'</button>':'')+'</div><div class="g4">'+fld('tag_number',t('Baggage tag'),{val:it.tag_number,up:1,max:14,ph:'0123456789'})+fld('color',t('Colour'),{val:it.color,list:'dl-colors',max:40})+fld('bag_type',t('Bag type'),{opts:enumOpts('bag',S.meta.enums.bag_types),val:it.bag_type||'SUITCASE_HARD',req:1})+fld('size',t('Size'),{opts:enumOpts('size',S.meta.enums.bag_sizes),val:it.size})+fld('brand',t('Brand'),{val:it.brand,max:40})+fld('weight_kg',t('Weight (kg)'),{type:'number',val:it.weight_kg,attrs:'min="0.1" max="80" step="0.1"'})+fld('description',t('Description'),{rows:2,val:it.description,cls:'span2',max:500,ph:t('Distinguishing marks, straps, stickers…')})+'</div></div>';
const fromCase=e=>({priority:e.case.priority,station:e.case.station_code,passenger:{full_name:e.passenger.full_name,phone:e.passenger.phone,email:e.passenger.email,booking_ref:e.passenger.booking_ref,ticket_number:e.passenger.ticket_number,airline:e.passenger.airline_code},flight:{flight_number:e.flight.flight_number,flight_date:e.flight.flight_date,origin:e.flight.origin,destination:e.flight.destination,transit:(e.flight.transit||'').split(',').join(', ')},items:e.items,damage_description:e.case.damage_description,notes:e.case.notes});
const fromFound=(f,c)=>({tag_number:f.tag_number,color:f.color,bag_type:f.bag_type,size:f.size,brand:f.brand,weight_kg:f.weight_kg,description:f.description,airline:f.airline_code,airport:f.airport,flight_number:f.flight_number,flight_date:f.flight_date,found_date:f.found_date,owner_hint:f.owner_hint,storage_location:f.storage_location,notes:c.notes});
V.new=async function(q){
  const tk=S.tok;let edit=null;if(q.edit)edit=await api('GET','/api/cases/'+q.edit);
  const types=edit?[edit.case.case_type]:CASE_T.filter(x=>x==='FOUND'?can('found.create'):can('case.create'));
  if(!types.length){main('<div class="card">'+t('You do not have permission to create reports')+'</div>',tk);return}
  let type=types.indexOf(q.type)>=0?q.type:types[0];
  let draft=edit?(type==='FOUND'?fromFound(edit.found,edit.case):fromCase(edit)):null;
  const lock=!!edit||(S.user.station&&['Baggage Agent','Station Agent'].indexOf(S.user.role)>=0);
  const mx='max="'+todayStr()+'"';
  const lostForm=d=>{const p=d.passenger||{},f=d.flight||{},items=d.items&&d.items.length?d.items:[{}];
    return '<div id="mainf"><div class="card"><h3>'+t('Report')+'</h3><div class="g4">'+fld('priority',t('Priority'),{opts:enumOpts('prio',S.meta.enums.priorities),val:d.priority||'NORMAL',req:1})+fld('station',t('Reporting station'),{val:d.station||S.user.station||'',up:1,max:3,list:'dl-airports',req:1,attrs:lock?'readonly':''})+'</div></div><div class="card"><h3>'+t('Passenger')+'</h3><div class="g3">'+fld('full_name',t('Full name'),{val:p.full_name,req:1})+fld('phone',t('Phone'),{val:p.phone,type:'tel',max:25})+fld('email',t('E-mail'),{val:p.email,type:'email'})+fld('booking_ref',t('Booking reference (PNR)'),{val:p.booking_ref,up:1,max:8})+fld('ticket_number',t('Ticket number'),{val:p.ticket_number,max:20})+fld('airline',t('Airline'),{opts:airlineOpts(0,p.airline),val:p.airline,req:1})+'</div></div><div class="card"><h3>'+t('Flight')+'</h3><div class="g3">'+fld('flight_number',t('Flight number'),{val:f.flight_number,up:1,max:8,req:1,ph:'MS777'})+fld('flight_date',t('Flight date'),{type:'date',val:f.flight_date,req:1,attrs:mx})+fld('origin',t('Departure airport'),{val:f.origin,up:1,max:3,list:'dl-airports',req:1})+fld('destination',t('Arrival airport'),{val:f.destination,up:1,max:3,list:'dl-airports',req:1})+fld('transit',t('Transit stations'),{val:f.transit,up:1,max:40,ph:'IST, FRA'})+'</div></div></div><div class="card"><h3>'+t('Bags')+'</h3><div id="bags">'+items.map((it,i)=>bagCard(it,i+1)).join('')+'</div><button type="button" class="btn" id="addbag">'+ico('plus')+t('Add bag')+'</button></div><div id="extraf" class="card"><div class="g2">'+(type==='DAMAGED'?fld('damage_description',t('Damage description'),{rows:3,val:d.damage_description,req:1}):'')+fld('notes',t('Notes'),{rows:3,val:d.notes,max:1000})+'</div></div>'};
  const foundForm=d=>'<div class="card"><h3>'+t('Found bag')+'</h3><div class="g4">'+fld('tag_number',t('Baggage tag'),{val:d.tag_number,up:1,max:14})+fld('color',t('Colour'),{val:d.color,list:'dl-colors',max:40})+fld('bag_type',t('Bag type'),{opts:enumOpts('bag',S.meta.enums.bag_types),val:d.bag_type||'SUITCASE_HARD',req:1})+fld('size',t('Size'),{opts:enumOpts('size',S.meta.enums.bag_sizes),val:d.size})+fld('brand',t('Brand'),{val:d.brand,max:40})+fld('weight_kg',t('Weight (kg)'),{type:'number',val:d.weight_kg,attrs:'min="0.1" max="80" step="0.1"'})+fld('owner_hint',t('Name on tag / label'),{val:d.owner_hint,max:100})+fld('description',t('Description'),{rows:2,val:d.description,cls:'span2',max:500})+'</div></div><div class="card"><h3>'+t('Where and when it was found')+'</h3><div class="g4">'+fld('airport',t('Found at airport'),{val:d.airport||S.user.station||'',up:1,max:3,list:'dl-airports',req:1,attrs:lock?'readonly':''})+fld('found_date',t('Found on'),{type:'date',val:d.found_date||todayStr(),req:1,attrs:mx})+fld('storage_location',t('Storage location'),{val:d.storage_location,max:80,ph:t('Shelf / office')})+fld('airline',t('Airline (if known)'),{opts:airlineOpts(0,d.airline),val:d.airline})+fld('flight_number',t('Flight number (if known)'),{val:d.flight_number,up:1,max:8})+fld('flight_date',t('Flight date (if known)'),{type:'date',val:d.flight_date,attrs:mx})+fld('notes',t('Notes'),{rows:2,val:d.notes,cls:'span2',max:500})+'</div></div>';
  const collectLost=()=>{const m=val($('#mainf')),x=$('#extraf')?val($('#extraf')):{};return{case_type:type,priority:m.priority,station:m.station,passenger:{full_name:m.full_name,phone:m.phone,email:m.email,booking_ref:m.booking_ref,ticket_number:m.ticket_number,airline:m.airline},flight:{flight_number:m.flight_number,flight_date:m.flight_date,origin:m.origin,destination:m.destination,transit:m.transit},items:$$('.bagcard').map(c=>Object.assign(val(c),{id:c.dataset.id||undefined})),damage_description:x.damage_description||'',notes:x.notes||''}};
  const doneMsg=r=>r.matching&&r.matching.new?tf('Saved — {n} potential match(es) found',{n:r.matching.new}):t('Saved');
  const draw=()=>{
    const isF=type==='FOUND';
    if(!main('<div class="ph"><h2>'+t(edit?'Edit report':'New report')+(edit?' · <span class="mono">'+esc(edit.case.case_ref)+'</span>':'')+'</h2></div>'+(types.length>1?'<div class="tabs" id="tt">'+types.map(x=>'<button type="button" data-t="'+x+'" class="'+(x===type?'on':'')+'">'+t('type.'+x)+'</button>').join('')+'</div>':'')+'<form id="nf" novalidate>'+(isF?foundForm(draft||{}):lostForm(draft||{}))+'<div class="acts"><button class="btn p">'+t(edit?'Save changes':(isF?'Register found bag':'Create report'))+'</button><a class="btn" href="#/'+(edit?'cases/'+edit.case.id:'cases')+'">'+t('Cancel')+'</a></div></form>',tk))return;
    $$('#tt button').forEach(b=>b.onclick=()=>{draft=type==='FOUND'||b.dataset.t==='FOUND'?null:collectLost();type=b.dataset.t;draw()});
    const renum=()=>$$('.bagcard').forEach((c,i)=>{$('.top span',c).textContent=t('Bag')+' '+(i+1)});
    const bindRm=()=>$$('[data-rm]').forEach(b=>{b.onclick=()=>{b.closest('.bagcard').remove();renum()}});
    bindRm();
    const ab=$('#addbag');if(ab)ab.onclick=()=>{const n=$$('.bagcard').length;if(n>=10)return toast(t('A report can hold at most 10 bags'),'err');$('#bags').insertAdjacentHTML('beforeend',bagCard({},n+1));bindRm()};
    $('#nf').onsubmit=e=>{e.preventDefault();run(async()=>{
      if(isF){const pl=val($('#nf')),r=edit?await api('PUT','/api/found/'+edit.found.id,pl):await api('POST','/api/found',pl);toast(doneMsg(r));go('/cases/'+(edit?edit.case.id:r.id))}
      else{const pl=collectLost(),r=edit?await api('PUT','/api/cases/'+edit.case.id,pl):await api('POST','/api/cases',pl);toast(doneMsg(r));go('/cases/'+(edit?edit.case.id:r.id))}},$('.p',e.target),$('#nf'))}};
  draw()};
/* ---------- found bags ---------- */
V.found=async function(q){
  const tk=S.tok,res=await api('GET','/api/found?'+qstr(q)),E=S.meta.enums;
  const adv=['tag','ref','airport','airline','desc','date_from','date_to'].some(k=>q[k]);
  const form='<form id="sf" class="card"><div class="g4">'+fld('q',t('Quick search'),{val:q.q,ph:t('Reference, tag, colour, brand…')})+fld('status',t('Status'),{opts:enumOpts('fst',E.found_statuses),val:q.status})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div><details'+(adv?' open':'')+'><summary>'+t('Advanced search')+'</summary><div class="g4">'+fld('ref',t('Found reference'),{val:q.ref,up:1})+fld('tag',t('Baggage tag'),{val:q.tag,up:1})+fld('desc',t('Bag description'),{val:q.desc})+fld('airport',t('Found at airport'),{val:q.airport,up:1,max:3,list:'dl-airports'})+fld('airline',t('Airline'),{opts:airlineOpts(1),val:q.airline})+fld('date_from',t('From date'),{type:'date',val:q.date_from})+fld('date_to',t('To date'),{type:'date',val:q.date_to})+fld('per_page',t('Rows per page'),{opts:[10,25,50,100],val:q.per_page||25,req:1})+'</div></details></form>';
  const ex=Object.assign({},q);delete ex.page;
  const rows=res.rows.map(r=>'<tr class="click" data-href="#/cases/'+r.case_id+'"><td class="nb"><a class="mono" href="#/cases/'+r.case_id+'">'+esc(r.found_ref)+'</a></td><td>'+bd('fst',r.status)+'</td><td>'+mono(r.tag_number)+'</td><td>'+esc(r.color)+'</td><td>'+esc(t('bag.'+r.bag_type))+'</td><td>'+esc(r.brand)+'</td><td class="mono">'+esc(r.airport)+'</td><td class="nb">'+dd(r.found_date)+'</td><td>'+esc(r.airline||'')+'</td><td>'+esc(r.storage_location)+'</td><td>'+(r.pending_matches?'<span class="b b-MATCHED">'+r.pending_matches+'</span>':'')+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Found bags')+' <span class="muted">('+res.total+')</span></h2><div class="acts">'+(can('export')?'<a class="btn" href="/export/found.csv?'+qstr(ex)+'">'+ico('down')+t('Export CSV')+'</a>':'')+(can('found.create')?'<a class="btn p" href="#/new?type=FOUND">'+ico('plus')+t('Register found bag')+'</a>':'')+'</div></div>'+form+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr>'+th('Found ref','found_ref',q,'found_date')+th('Status','status',q,'found_date')+th('Baggage tag','tag',q,'found_date')+'<th>'+t('Colour')+'</th><th>'+t('Bag type')+'</th><th>'+t('Brand')+'</th>'+th('Airport','airport',q,'found_date')+th('Found on','found_date',q,'found_date')+'<th>'+t('Airline')+'</th><th>'+t('Storage location')+'</th><th>'+t('Matches')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty('No found bags match your search')),tk))return;
  const f=$('#sf');f.onsubmit=e=>{e.preventDefault();const v=val(f);v.page=1;go('/found',v)};$('#rs').onclick=()=>go('/found');
  bindList($('#main'),'/found',q,'found_date')};

/* ---------- matches ---------- */
const bagLine=(c,ty,b,tag)=>'<span>'+esc([c,ty?t('bag.'+ty):'',b].filter(Boolean).join(' · ')||'—')+'</span>'+(tag?'<br>'+mono(tag):'');
function matchTable(rows){
  if(!rows.length)return empty('No matches yet');
  return '<div class="tw"><table class="dt"><thead><tr><th>'+t('Score')+'</th><th>'+t('Lost case')+'</th><th>'+t('Lost bag')+'</th><th>'+t('Found bag')+'</th><th>'+t('Found at')+'</th><th>'+t('Status')+'</th><th></th></tr></thead><tbody>'+rows.map(m=>'<tr class="click" data-m="'+m.id+'"><td>'+scoreBar(m.score)+'</td><td><a class="mono" href="#/cases/'+m.case_id+'">'+esc(m.case_ref)+'</a><br><span class="muted">'+esc(m.passenger||'')+'</span></td><td>'+bagLine(m.lost_color,m.lost_type,m.lost_brand,m.lost_tag)+'</td><td><a class="mono" href="#/cases/'+m.found_case_id+'">'+esc(m.found_ref)+'</a><br>'+bagLine(m.found_color,m.found_type,m.found_brand,m.found_tag)+'</td><td class="mono">'+esc(m.found_airport)+'</td><td>'+bd('status',m.status)+'</td><td><button class="btn s">'+t(m.status==='PENDING'&&can('match.review')?'Review':'View')+'</button></td></tr>').join('')+'</tbody></table></div>'}
function bindMatches(root,rows,done){$$('tr[data-m]',root).forEach(r=>r.addEventListener('click',e=>{if(e.target.closest('a'))return;reviewModal(rows.find(x=>String(x.id)===r.dataset.m),done)}))}
function reviewModal(m,done){
  const eq=(a,b)=>{a=String(a==null?'':a).trim().toLowerCase();b=String(b==null?'':b).trim().toLowerCase();return a&&b?(a===b?'ok':'no'):''};
  const row=(lab,a,b,f)=>{const c=eq(a,b),sh=v=>v==null||v===''?'—':esc(f?f(v):v);return '<tr><td>'+t(lab)+'</td><td class="'+c+'">'+sh(a)+'</td><td class="'+c+'">'+sh(b)+'</td></tr>'};
  const rows=row('Baggage tag',m.lost_tag,m.found_tag)+row('Colour',m.lost_color,m.found_color)+row('Bag type',m.lost_type,m.found_type,v=>t('bag.'+v))+row('Brand',m.lost_brand,m.found_brand)+row('Size',m.lost_size,m.found_size,v=>t('size.'+v))+row('Weight (kg)',m.lost_weight,m.found_weight)+row('Description',m.lost_desc,m.found_desc);
  const why=m.reasons.map(r=>'<tr><td>'+t('mk.'+r.k)+'</td><td class="nb">'+r.pts+' / '+r.max+'</td><td style="min-width:90px">'+scoreBar(Math.round(100*r.pts/r.max))+'</td><td>'+t('ml.'+r.lvl)+'</td></tr>').join('');
  const pend=m.status==='PENDING'&&can('match.review');
  const mod=modal(t('Match review')+' · '+m.score+'/100','<p><b class="mono">'+esc(m.case_ref)+'</b> ('+esc(m.passenger||'')+') ⇄ <b class="mono">'+esc(m.found_ref)+'</b> · '+esc(m.found_airport)+' '+bd('status',m.status)+'</p><div class="tw"><table class="dt cmp"><thead><tr><th></th><th>'+t('Lost bag')+'</th><th>'+t('Found bag')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div><h3 style="margin:14px 0 6px">'+t('Why this match was proposed')+'</h3><div class="tw"><table class="dt"><thead><tr><th>'+t('Criterion')+'</th><th>'+t('Points')+'</th><th></th><th>'+t('Result')+'</th></tr></thead><tbody>'+why+'</tbody></table></div>'+(pend?'<p class="muted">'+t('A match is never confirmed automatically — a staff member must decide.')+'</p>'+fld('note',t('Review note'),{rows:2,max:300})+'<div class="mf"><button class="btn d" data-d="REJECT">'+t('Reject')+'</button><button class="btn g" data-d="CONFIRM">'+t('Confirm match')+'</button></div>':(m.reviewed_at?'<p class="muted">'+esc(m.reviewer||'')+' · '+dt(m.reviewed_at)+(m.review_note?' — '+esc(m.review_note):'')+'</p>':'')),{wide:true,nofocus:true});
  $$('[data-d]',mod.el).forEach(b=>b.onclick=()=>run(async()=>{await api('POST','/api/matches/'+m.id+'/review',{decision:b.dataset.d,note:$('[name=note]',mod.el).value});mod.close();toast(t(b.dataset.d==='CONFIRM'?'Match confirmed':'Match rejected'));if(done)done()},b))}
V.matching=async function(q){
  const tk=S.tok,st=q.status||'PENDING',res=await api('GET','/api/matches?'+qstr({status:st==='ALL'?'':st,min_score:q.min_score}));
  if(!main('<div class="ph"><h2>'+t('Matching')+' <span class="muted">('+res.rows.length+')</span></h2><div class="acts">'+(can('match.run')?'<button class="btn p" id="rm">'+ico('link')+t('Run matching')+'</button>':'')+'</div></div><p class="muted">'+t('Proposed matches compare lost bags with found bags. Nothing is confirmed until a staff member reviews it.')+'</p><div class="tabs">'+['PENDING','CONFIRMED','REJECTED','ALL'].map(x=>'<button data-s="'+x+'" class="'+(x===st?'on':'')+'">'+t(x==='ALL'?'All':'status.'+x)+'</button>').join('')+'</div>'+matchTable(res.rows),tk))return;
  $$('.tabs [data-s]').forEach(b=>b.onclick=()=>go('/matching',{status:b.dataset.s,min_score:q.min_score}));
  const rm=$('#rm');if(rm)rm.onclick=()=>runMatching(null,rm);
  bindMatches($('#main'),res.rows,route)};
/* ---------- case detail ---------- */
const STAGES=['REPORTED','FOUND','MATCHED','CONFIRMED','TRANSFERRED','ARRIVED','DELIVERED','CLOSED'];
async function vCase(id,q){
  const tk=S.tok;let D=await api('GET','/api/cases/'+id),tab=q.tab||'overview';
  const reload=async()=>{D=await api('GET','/api/cases/'+id);draw()};
  function draw(){
    const c=D.case,isF=c.case_type==='FOUND',closed=c.status==='DELIVERED'||c.status==='CLOSED',lostT=c.case_type==='MISSING'||c.case_type==='DELAYED';
    const canEdit=!closed&&can(isF?'found.edit':'case.edit')&&(!isF||(D.found&&(D.found.status==='UNMATCHED'||D.found.status==='POTENTIAL')));
    const delOk=!isF&&can('delivery.manage')&&['CONFIRMED','IN_TRANSIT','ARRIVED'].concat(c.case_type!=='MISSING'?['OPEN']:[]).indexOf(c.status)>=0;
    const acts=(canEdit?'<a class="btn" href="#/new?edit='+c.id+'">'+ico('edit')+t('Edit')+'</a>':'')+(can('event.add')?'<button class="btn" data-go="timeline">'+t('Add event')+'</button>':'')+(lostT&&!closed&&can('match.run')?'<button class="btn" id="rm">'+ico('link')+t('Find matches')+'</button>':'')+(delOk?'<button class="btn" id="nd">'+ico('truck')+t('Arrange delivery')+'</button>':'')+(can('msg.send')?'<button class="btn" id="nm">'+ico('mail')+t('Message station')+'</button>':'')+'<a class="btn" target="_blank" rel="noopener" href="/print/case/'+c.id+'">'+ico('print')+t('Print / PDF')+'</a>';
    const head='<div class="tagcard"><div class="stub"><small>'+t('type.'+c.case_type)+'</small><b>'+esc(c.case_ref)+'</b></div><div class="body"><div>'+bd('status',c.status)+' '+bd('prio',c.priority)+(D.overdue?' <span class="b b-late">'+t('Overdue')+'</span>':'')+'</div><div class="meta"><span>'+t('Station')+': <b>'+esc(c.station_code)+'</b></span><span>'+t('Reported')+': '+dt(c.created_at)+'</span><span>'+t('Due')+': '+dd(c.due_date)+'</span>'+(D.passenger?'<span>'+esc(D.passenger.full_name)+'</span>':'')+'</div><div class="acts">'+acts+'</div></div></div>';
    const tabs=[['overview','Overview'],['bags','Bags'],['timeline','Timeline'],['matches','Matches',D.matches.length]].concat(can('msg.view')?[['messages','Messages',D.messages.length]]:[]).concat(!isF&&can('delivery.view')?[['delivery','Delivery',D.deliveries.length]]:[]);
    if(!tabs.some(x=>x[0]===tab))tab='overview';
    const ov=()=>{const p=D.passenger,f=D.flight,fb=D.found;return '<div class="g2">'+(p?'<div class="card"><h3>'+t('Passenger')+'</h3>'+kv([['Full name',esc(p.full_name)],['Phone',p.phone?'<a href="tel:'+esc(p.phone)+'">'+esc(p.phone)+'</a>':''],['E-mail',esc(p.email)],['Booking reference',mono(p.booking_ref)],['Ticket number',mono(p.ticket_number)],['Airline',esc(((p.airline_code||'')+' '+(p.airline_name||'')).trim())]])+'</div>':'')+(f?'<div class="card"><h3>'+t('Flight')+'</h3>'+kv([['Flight number',mono(f.flight_number)],['Flight date',dd(f.flight_date)],['Route','<span dir="ltr">'+esc(f.origin)+' → '+esc(f.destination)+'</span>'],['Transit stations',esc((f.transit||'').split(',').join(', '))]])+'</div>':'')+(fb?'<div class="card"><h3>'+t('Found bag')+'</h3>'+kv([['Status',bd('fst',fb.status)],['Baggage tag',mono(fb.tag_number)],['Colour',esc(fb.color)],['Bag type',esc(t('bag.'+fb.bag_type))],['Brand',esc(fb.brand)],['Found at airport',esc(fb.airport)],['Found on',dd(fb.found_date)],['Name on tag / label',esc(fb.owner_hint)],['Storage location',esc(fb.storage_location)]])+'</div>':'')+'<div class="card"><h3>'+t('Report')+'</h3>'+kv([['Reporting station',esc(c.station_code+' — '+c.station_name)],['Created by',esc(c.created_by_name||'')],['Reported',dt(c.created_at)],['Due',D.overdue?'<span class="red">'+dd(c.due_date)+'</span>':dd(c.due_date)],['Damage description',esc(c.damage_description)],['Notes',esc(c.notes)]])+'</div></div>'};
    const bg=()=>{const rows=isF&&D.found?[D.found]:D.items;if(!rows.length)return empty();return '<div class="tw"><table class="dt"><thead><tr><th>'+t('Baggage tag')+'</th><th>'+t('Colour')+'</th><th>'+t('Bag type')+'</th><th>'+t('Size')+'</th><th>'+t('Brand')+'</th><th>'+t('Weight (kg)')+'</th><th>'+t('Description')+'</th></tr></thead><tbody>'+rows.map(i=>'<tr><td>'+mono(i.tag_number)+'</td><td>'+esc(i.color)+'</td><td>'+esc(t('bag.'+i.bag_type))+'</td><td>'+esc(i.size?t('size.'+i.size):'')+'</td><td>'+esc(i.brand)+'</td><td>'+esc(i.weight_kg||'')+'</td><td>'+esc(i.description)+'</td></tr>').join('')+'</tbody></table></div>'};
    const tl=()=>{const seen={};D.events.forEach(e=>{seen[e.event_type]=e});let last=-1;STAGES.forEach((s,i)=>{if(seen[s])last=i});
      const jr='<ol class="journey">'+STAGES.map((s,i)=>'<li class="'+(seen[s]?(i===last?'done now':'done'):'')+'"><i></i><b>'+t('event.'+s)+'</b><small>'+(seen[s]?dd(seen[s].event_time):'&nbsp;')+'</small></li>').join('')+'</ol>';
      const evo=S.meta.enums.manual_events.filter(x=>{if(c.status==='CLOSED')return x==='REOPENED'||x==='NOTE';if(x==='REOPENED')return c.status==='DELIVERED';if((x==='CLOSED'||x==='REOPENED')&&!can('case.close'))return false;if((x==='TRANSFERRED'||x==='ARRIVED')&&c.status==='DELIVERED')return false;return true});
      const form=can('event.add')&&evo.length?'<form id="ef" class="card"><h3>'+t('Add event')+'</h3><div class="g3">'+fld('event_type',t('Event'),{opts:enumOpts('event',evo),req:1,val:evo[0]})+fld('airport',t('Airport'),{val:S.user.station||c.station_code,up:1,max:3,list:'dl-airports',req:1})+fld('details',t('Details'),{rows:2,cls:'span2',max:500})+'</div><div class="acts" style="margin-top:8px"><button class="btn p">'+t('Add to timeline')+'</button></div></form>':'';
      return '<div class="card">'+jr+'</div>'+form+'<div class="card"><h3>'+t('Event history')+'</h3>'+D.events.slice().reverse().map(e=>'<div class="ev"><span class="muted">'+dt(e.event_time)+'<br><span class="mono">'+esc(e.airport||'')+'</span></span><span>'+bd('event',e.event_type)+' '+bd('status',e.status)+' <span class="muted">'+esc(e.user_name||'')+'</span><br>'+esc(e.details||'')+'</span></div>').join('')+'</div>'};
    const mt=()=>matchTable(D.matches)+(lostT&&!closed&&can('match.run')?'<form id="mf" class="card" style="margin-top:12px"><h3>'+t('Link a found bag manually')+'</h3><div class="g3">'+fld('found_ref',t('Found reference'),{up:1,ph:'CAIFND00012',max:30})+(D.items.length>1?fld('item_id',t('Bag'),{opts:D.items.map((i,n)=>[i.id,t('Bag')+' '+(n+1)+(i.tag_number?' · '+i.tag_number:'')]),req:1}):'')+'<div style="align-self:end"><button class="btn p">'+t('Add match for review')+'</button></div></div></form>':'');
    const ms=()=>(D.messages.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Priority')+'</th><th>'+t('Subject')+'</th><th>'+t('From')+' → '+t('To')+'</th><th>'+t('Date')+'</th><th>'+t('Receipt')+'</th></tr></thead><tbody>'+D.messages.map(m=>'<tr class="click" data-msg="'+m.id+'"><td>'+bd('prio',m.priority)+'</td><td>'+esc(m.subject)+'</td><td class="mono nb">'+esc(m.from_code)+' → '+esc(m.to_code)+'</td><td class="nb">'+dt(m.created_at)+'</td><td>'+(m.ack_at?'✓ '+dt(m.ack_at):'')+'</td></tr>').join('')+'</tbody></table></div>':empty('No messages linked to this case'))+(can('msg.send')?'<div style="margin-top:10px"><button class="btn p" id="nm2">'+ico('mail')+t('New message')+'</button></div>':'');
    const dl=()=>D.deliveries.length?D.deliveries.map(d=>'<div class="card"><div class="ph" style="margin:0"><span><b class="mono">'+esc(d.order_no)+'</b> '+bd('dst',d.status)+'</span><button class="btn s" data-dv="'+d.id+'">'+t('Open')+'</button></div>'+kv([['Recipient',esc(d.recipient_name)],['Delivery address',esc(d.address)],['Courier',esc(d.courier+(d.courier_ref?' · '+d.courier_ref:''))],['Delivered at',dt(d.delivered_at)],['Received by',esc(d.received_by)]])+'</div>').join(''):empty('No delivery orders yet');
    const body={overview:ov,bags:bg,timeline:tl,matches:mt,messages:ms,delivery:dl}[tab]();
    if(!main(head+'<div class="tabs">'+tabs.map(x=>'<button data-tab="'+x[0]+'" class="'+(x[0]===tab?'on':'')+'">'+t(x[1])+(x[2]?'<span class="n">'+x[2]+'</span>':'')+'</button>').join('')+'</div>'+body,tk))return;
    $$('[data-tab]').forEach(b=>b.onclick=()=>{tab=b.dataset.tab;draw()});
    $$('[data-go]').forEach(b=>b.onclick=()=>{tab=b.dataset.go;draw();const f=$('#ef');if(f)f.scrollIntoView()});
    const rm=$('#rm');if(rm)rm.onclick=()=>runMatching(c.id,rm,reload);
    const nd=$('#nd');if(nd)nd.onclick=()=>newDeliveryModal(D,reload);
    ['#nm','#nm2'].forEach(s=>{const b=$(s);if(b)b.onclick=()=>composeModal(c.case_ref,reload)});
    const ef=$('#ef');if(ef)ef.onsubmit=e=>{e.preventDefault();run(async()=>{await api('POST','/api/cases/'+id+'/events',val(ef));toast(t('Event added'));await reload()},$('.p',ef),ef)};
    const mf=$('#mf');if(mf)mf.onsubmit=e=>{e.preventDefault();const v=val(mf);run(async()=>{const r=await api('POST','/api/matches',{case_id:id,found_ref:v.found_ref,item_id:v.item_id});toast(tf('Match added for review (score {n})',{n:r.score}));await reload()},$('.p',mf),mf)};
    bindMatches($('#main'),D.matches,reload);
    $$('tr[data-msg]').forEach(r=>r.onclick=()=>threadModal(+r.dataset.msg,reload));
    $$('[data-dv]').forEach(b=>b.onclick=()=>delivModal(+b.dataset.dv,reload))}
  draw()}
/* ---------- messages ---------- */
function composeModal(caseRef,done){
  const m=modal(t('New message'),'<form class="g2">'+(S.user.station?'':fld('from',t('From station'),{up:1,max:3,list:'dl-airports',req:1}))+fld('to',t('To station'),{up:1,max:3,list:'dl-airports',req:1})+fld('priority',t('Priority'),{opts:enumOpts('prio',S.meta.enums.priorities),val:'NORMAL',req:1})+fld('case_ref',t('Linked case (optional)'),{val:caseRef||'',up:1,max:30})+fld('subject',t('Subject'),{cls:'full',max:150,req:1})+fld('body',t('Message'),{rows:5,cls:'full',max:4000,req:1})+'<div class="mf full"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Send')+'</button></div></form>');
  $('form',m.el).onsubmit=e=>{e.preventDefault();run(async()=>{await api('POST','/api/messages',val(e.target));m.close();toast(t('Message sent'));if(done)done()},$('.p',e.target),e.target)}}
async function threadModal(id,done){
  const d=await api('GET','/api/messages/'+id).catch(e=>{toast(e.message,'err')});if(!d)return;poll();
  const th=d.thread,last=th[th.length-1],mine=m=>!S.user.station||m.to_code===S.user.station;
  const m=modal(esc(th[0].subject),th.map(x=>'<div class="msg'+(x.id===d.current?' cur':'')+'"><div class="muted"><b class="mono">'+esc(x.from_code)+' → '+esc(x.to_code)+'</b> · '+esc(x.from_user||'')+' · '+dt(x.created_at)+' '+bd('prio',x.priority)+(x.case_ref?' · <a class="mono" href="#/cases/'+x.case_id+'" data-close>'+esc(x.case_ref)+'</a>':'')+'</div><pre>'+esc(x.body)+'</pre><div class="muted" style="margin-top:6px">'+(x.ack_at?'✓ '+t('Receipt confirmed')+' '+dt(x.ack_at)+' '+esc(x.ack_user||''):(can('msg.send')&&mine(x)?'<button class="btn s" data-ack="'+x.id+'">'+t('Confirm receipt')+'</button>':t('Not yet confirmed')))+'</div></div>').join('')+(can('msg.send')?'<form id="rf">'+fld('body',t('Reply'),{rows:3,max:4000,req:1})+'<div class="g2" style="margin-top:8px">'+fld('priority',t('Priority'),{opts:enumOpts('prio',S.meta.enums.priorities),val:'NORMAL',req:1})+'<div class="mf" style="margin:0;align-self:end"><button class="btn p">'+t('Send reply')+'</button></div></div></form>':''),{wide:true,nofocus:true,onclose:done});
  $$('[data-ack]',m.el).forEach(b=>b.onclick=()=>run(async()=>{await api('POST','/api/messages/'+b.dataset.ack+'/ack');m.close();toast(t('Receipt confirmed'))},b));
  const rf=$('#rf',m.el);if(rf)rf.onsubmit=e=>{e.preventDefault();const v=val(rf);run(async()=>{await api('POST','/api/messages',{parent_id:last.id,body:v.body,priority:v.priority});m.close();toast(t('Message sent'))},$('.p',rf),rf)}}
V.messages=async function(q){
  const tk=S.tok,box=q.box==='outbox'?'outbox':'inbox',res=await api('GET','/api/messages?'+qstr({box:box,station:q.station,unread:q.unread,priority:q.priority,q:q.q,page:q.page}));
  const E=S.meta.enums,agent=['Baggage Agent','Station Agent'].indexOf(S.user.role)>=0&&S.user.station;
  const rows=res.rows.map(m=>'<tr class="click" data-msg="'+m.id+'" style="'+(box==='inbox'&&!m.read_at?'font-weight:700':'')+'"><td>'+bd('prio',m.priority)+'</td><td>'+esc(m.subject)+'</td><td class="mono nb">'+esc(m.from_code)+' → '+esc(m.to_code)+'</td><td>'+(m.case_ref?'<a class="mono" href="#/cases/'+m.case_id+'">'+esc(m.case_ref)+'</a>':'')+'</td><td class="nb">'+dt(m.created_at)+'</td><td class="nb">'+(m.ack_at?'✓ '+t('Confirmed'):(m.read_at?t('Read'):'<span class="b b-OPEN">'+t('New')+'</span>'))+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Station messages')+(res.station?' · <span class="mono">'+esc(res.station)+'</span>':'')+'</h2><div class="acts">'+(can('msg.send')?'<button class="btn p" id="nm">'+ico('mail')+t('New message')+'</button>':'')+'</div></div><div class="tabs"><button data-b="inbox" class="'+(box==='inbox'?'on':'')+'">'+t('Inbox')+'</button><button data-b="outbox" class="'+(box==='outbox'?'on':'')+'">'+t('Outbox')+'</button></div><form id="sf" class="card"><div class="g4">'+fld('q',t('Search subject / case'),{val:q.q})+fld('priority',t('Priority'),{opts:enumOpts('prio',E.priorities),val:q.priority})+(agent?'':fld('station',t('Station'),{val:q.station||res.station,up:1,max:3,list:'dl-airports'}))+'<label class="ck" style="align-self:end"><input type="checkbox" name="unread"'+(q.unread?' checked':'')+'>'+t('Unread only')+'</label><div style="align-self:end"><button class="btn p">'+t('Search')+'</button></div></div></form>'+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Priority')+'</th><th>'+t('Subject')+'</th><th>'+t('From')+' → '+t('To')+'</th><th>'+t('Case')+'</th><th>'+t('Date')+'</th><th>'+t('Receipt')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty('No messages')),tk))return;
  $$('.tabs [data-b]').forEach(b=>b.onclick=()=>go('/messages',{box:b.dataset.b,station:q.station}));
  $('#sf').onsubmit=e=>{e.preventDefault();const v=val(e.target);v.box=box;go('/messages',v)};
  const nm=$('#nm');if(nm)nm.onclick=()=>composeModal('',route);
  $$('tr[data-msg]').forEach(r=>r.addEventListener('click',e=>{if(!e.target.closest('a'))threadModal(+r.dataset.msg,route)}));
  bindList($('#main'),'/messages',Object.assign({box:box},q),'')};

/* ---------- deliveries ---------- */
function newDeliveryModal(D,done){
  const p=D.passenger||{};
  const m=modal(t('Arrange delivery'),'<form class="g2">'+fld('recipient_name',t('Recipient name'),{val:p.full_name,req:1,max:120})+fld('phone',t('Phone'),{val:p.phone,req:1,type:'tel',max:25})+fld('address',t('Delivery address'),{rows:2,cls:'full',req:1,max:300})+fld('courier',t('Courier company'),{list:'dl-couriers',req:1,max:60})+fld('courier_ref',t('Courier reference'),{max:40})+'<div class="mf full"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Create order')+'</button></div></form>');
  $('form',m.el).onsubmit=e=>{e.preventDefault();const v=val(e.target);v.case_id=D.case.id;run(async()=>{const r=await api('POST','/api/deliveries',v);m.close();toast(tf('Delivery order {n} created',{n:r.order_no}));if(done)done()},$('.p',e.target),e.target)}}
function sigPad(cv){
  const c=cv.getContext('2d');let on=false,dirty=false;c.lineWidth=2.4;c.lineCap='round';c.strokeStyle='#10253a';
  const pos=e=>{const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height]};
  cv.addEventListener('pointerdown',e=>{e.preventDefault();on=true;cv.setPointerCapture(e.pointerId);const p=pos(e);c.beginPath();c.moveTo(p[0],p[1])});
  cv.addEventListener('pointermove',e=>{if(!on)return;const p=pos(e);c.lineTo(p[0],p[1]);c.stroke();dirty=true});
  ['pointerup','pointercancel'].forEach(n=>cv.addEventListener(n,()=>{on=false}));
  return{empty:()=>!dirty,clear:()=>{c.clearRect(0,0,cv.width,cv.height);dirty=false},data:()=>cv.toDataURL('image/png')}}
async function delivModal(id,done){
  const d=await api('GET','/api/deliveries/'+id).catch(e=>{toast(e.message,'err')});if(!d)return;
  const next=can('delivery.manage')?(S.meta.enums.delivery_flow[d.status]||[]):[];
  const m=modal(t('Delivery order')+' · <span class="mono">'+esc(d.order_no)+'</span>','<p>'+bd('dst',d.status)+' <a class="mono" href="#/cases/'+d.case_id+'" data-close>'+esc(d.case_ref)+'</a></p>'+kv([['Recipient',esc(d.recipient_name)],['Phone',esc(d.phone)],['Delivery address',esc(d.address)],['Courier',esc(d.courier)],['Courier reference',mono(d.courier_ref)],['Created',dt(d.created_at)+' · '+esc(d.created_by_name||'')],['Delivered at',dt(d.delivered_at)],['Received by',esc(d.received_by)],['Proof of delivery',d.proof_type?esc(t('proof.'+d.proof_type))+(d.proof_note?' — '+esc(d.proof_note):''):'']])+(d.signature?'<p><img alt="signature" src="'+esc(d.signature)+'" style="max-width:100%;border:1px solid var(--line);border-radius:6px;background:#fff"></p>':'')+'<div class="mf" id="dact">'+next.map(n=>'<button class="btn '+(n==='DELIVERED'?'g':(n==='FAILED'||n==='CANCELLED'?'d':'p'))+'" data-n="'+n+'">'+t('dst.'+n)+'</button>').join('')+'</div><form id="pf" hidden class="g2" style="margin-top:10px"><h3 class="full" style="margin:0">'+t('Proof of delivery')+'</h3>'+fld('received_by',t('Received by'),{req:1,max:120,val:d.recipient_name})+fld('proof_type',t('Proof type'),{opts:enumOpts('proof',S.meta.enums.proofs),val:'SIGNATURE',req:1})+'<div class="full" id="sgw"><canvas class="sig" id="sg" width="600" height="120"></canvas><button type="button" class="btn s" id="sgc">'+t('Clear signature')+'</button></div>'+fld('proof_note',t('ID number / code / note'),{cls:'full',max:300})+'<div class="mf full"><button type="button" class="btn" id="pc">'+t('Cancel')+'</button><button class="btn g">'+t('Confirm delivery')+'</button></div></form>',{wide:true,nofocus:true,onclose:done});
  const pad=sigPad($('#sg',m.el)),pf=$('#pf',m.el);
  $('#sgc',m.el).onclick=pad.clear;
  const sync=()=>{$('#sgw',m.el).hidden=pf.proof_type.value!=='SIGNATURE'};pf.proof_type.onchange=sync;
  $$('[data-n]',m.el).forEach(b=>b.onclick=()=>{if(b.dataset.n==='DELIVERED'){pf.hidden=false;$('#dact',m.el).hidden=true;sync();return}
    if(!confirm(t('Change the delivery status?')))return;run(async()=>{await api('POST','/api/deliveries/'+id+'/status',{status:b.dataset.n});m.close();toast(t('Status updated'))},b)});
  $('#pc',m.el).onclick=()=>{pf.hidden=true;$('#dact',m.el).hidden=false};
  pf.onsubmit=e=>{e.preventDefault();const v=val(pf);if(v.proof_type==='SIGNATURE'&&pad.empty())return toast(t('A signature is required as proof'),'err');
    run(async()=>{await api('POST','/api/deliveries/'+id+'/status',{status:'DELIVERED',received_by:v.received_by,proof_type:v.proof_type,proof_note:v.proof_note,signature:v.proof_type==='SIGNATURE'?pad.data():''});m.close();toast(t('Delivery confirmed'))},$('.g',pf),pf)}}
V.deliveries=async function(q){
  const tk=S.tok,res=await api('GET','/api/deliveries?'+qstr(q)),ex=Object.assign({},q);delete ex.page;
  const rows=res.rows.map(d=>'<tr class="click" data-dv="'+d.id+'"><td class="nb"><b class="mono">'+esc(d.order_no)+'</b></td><td><a class="mono" href="#/cases/'+d.case_id+'">'+esc(d.case_ref)+'</a></td><td>'+esc(d.recipient_name)+'</td><td>'+esc(d.address)+'</td><td>'+esc(d.courier)+'</td><td>'+bd('dst',d.status)+'</td><td class="nb">'+dt(d.created_at)+'</td><td class="nb">'+dt(d.delivered_at)+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Deliveries')+' <span class="muted">('+res.total+')</span></h2><div class="acts">'+(can('export')?'<a class="btn" href="/export/deliveries.csv?'+qstr(ex)+'">'+ico('down')+t('Export CSV')+'</a>':'')+'</div></div><form id="sf" class="card"><div class="g4">'+fld('q',t('Quick search'),{val:q.q,ph:t('Order, case, recipient, courier…')})+fld('status',t('Status'),{opts:enumOpts('dst',S.meta.enums.delivery_statuses),val:q.status})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div></form>'+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Order no.')+'</th><th>'+t('Case')+'</th><th>'+t('Recipient')+'</th><th>'+t('Delivery address')+'</th><th>'+t('Courier')+'</th><th>'+t('Status')+'</th><th>'+t('Created')+'</th><th>'+t('Delivered at')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty('No delivery orders yet')),tk))return;
  $('#sf').onsubmit=e=>{e.preventDefault();const v=val(e.target);v.page=1;go('/deliveries',v)};$('#rs').onclick=()=>go('/deliveries');
  $$('tr[data-dv]').forEach(r=>r.addEventListener('click',e=>{if(!e.target.closest('a'))delivModal(+r.dataset.dv,route)}));bindList($('#main'),'/deliveries',q,'')};
/* ---------- reports ---------- */
V.reports=async function(q){
  const tk=S.tok,r=await api('GET','/api/reports/summary?'+qstr({date_from:q.date_from,date_to:q.date_to})),T=r.totals,range=qstr({date_from:q.date_from,date_to:q.date_to});
  const tbl=(head,rows)=>rows.length?'<div class="tw"><table class="dt"><thead><tr>'+head.map(h=>'<th>'+t(h)+'</th>').join('')+'</tr></thead><tbody>'+rows.map(x=>'<tr>'+x.map(c=>'<td>'+esc(c)+'</td>').join('')+'</tr>').join('')+'</tbody></table></div>':empty();
  const mat={};r.matrix.forEach(m=>{mat[m.case_type+'|'+m.status]=m.n});
  const sts=S.meta.enums.statuses,mx='<div class="tw"><table class="dt"><thead><tr><th></th>'+sts.map(s=>'<th>'+t('status.'+s)+'</th>').join('')+'</tr></thead><tbody>'+['MISSING','DELAYED','DAMAGED','FOUND'].map(ty=>'<tr><td><b>'+t('type.'+ty)+'</b></td>'+sts.map(s=>'<td>'+(mat[ty+'|'+s]||'')+'</td>').join('')+'</tr>').join('')+'</tbody></table></div>';
  if(!main('<div class="ph"><h2>'+t('Reports')+'</h2><div class="acts">'+(can('export')?'<a class="btn" href="/export/cases.csv?'+range+'">'+ico('down')+t('Export CSV')+'</a>':'')+'<a class="btn" target="_blank" rel="noopener" href="/print/report?'+range+'">'+ico('print')+t('Print / PDF')+'</a></div></div><form id="sf" class="card"><div class="g4">'+fld('date_from',t('From date'),{type:'date',val:q.date_from})+fld('date_to',t('To date'),{type:'date',val:q.date_to})+'<div style="align-self:end"><button class="btn p">'+t('Apply')+'</button></div></div></form><div class="kpis"><div class="kpi"><b>'+T.total+'</b><span>'+t('Total reports')+'</span></div><div class="kpi" style="--c:#c62828"><b>'+T.missing+'</b><span>'+t('Missing bags')+'</span></div><div class="kpi" style="--c:#d99a00"><b>'+T.delayed+'</b><span>'+t('Delayed bags')+'</span></div><div class="kpi" style="--c:#d9730d"><b>'+T.damaged+'</b><span>'+t('Damaged bags')+'</span></div><div class="kpi" style="--c:#1b7f4b"><b>'+T.found+'</b><span>'+t('Found-bag reports')+'</span></div><div class="kpi" style="--c:#1b7f4b"><b>'+T.resolved+'</b><span>'+t('Resolved')+'</span></div><div class="kpi" style="--c:#c62828"><b>'+T.overdue+'</b><span>'+t('Overdue cases')+'</span></div><div class="kpi" style="--c:#6a3fb5"><b>'+(r.avg_close_hours==null?'—':r.avg_close_hours)+'</b><span>'+t('Avg. hours to close')+'</span></div></div><div class="card"><h3>'+t('Reports by type and status')+'</h3>'+mx+'</div><div class="g2"><div class="card"><h3>'+t('By airline')+'</h3>'+tbl(['Airline','Name','Total','Missing','Delayed','Damaged','Resolved'],r.by_airline.map(x=>[x.code,x.name,x.total,x.missing,x.delayed,x.damaged,x.resolved]))+'</div><div class="card"><h3>'+t('By station')+'</h3>'+tbl(['Station','Name','Total','Found','Lost','Resolved','Overdue'],r.by_station.map(x=>[x.code,x.name,x.total,x.found,x.lost,x.resolved,x.overdue]))+'</div></div>',tk))return;
  $('#sf').onsubmit=e=>{e.preventDefault();go('/reports',val(e.target))}};
/* ---------- users ---------- */
function showPassword(title,u,pw){modal(title,'<p><b>'+esc(u)+'</b></p><p>'+t('Temporary password (shown once):')+'</p><p class="mono" style="font-size:18px;user-select:all">'+esc(pw)+'</p><div class="mf"><button class="btn p" data-close>OK</button></div>')}
function userModal(u,done){
  const M=S.meta,isNew=!u,def=r=>M.role_perms[r]||[],cur=u&&u.custom_perms?u.custom_perms:null;
  const grid=(sel,dis)=>M.perms.map(p=>'<label class="ck"><input type="checkbox" data-p="'+p+'"'+(sel.indexOf(p)>=0?' checked':'')+(dis?' disabled':'')+'>'+t('perm.'+p)+'</label>').join('');
  const m=modal(t(isNew?'New user':'Edit user'),'<form class="g2">'+(isNew?fld('username',t('Username'),{req:1,max:30}):'<div><b>'+esc(u.username)+'</b></div>')+fld('full_name',t('Full name'),{val:u&&u.full_name,req:1,max:100})+fld('email',t('E-mail'),{val:u&&u.email,type:'email'})+fld('role',t('Role'),{opts:enumOpts('role',M.roles),val:(u&&u.role)||'Baggage Agent',req:1})+fld('station',t('Station'),{val:u&&u.station,up:1,max:3,list:'dl-airports'})+(isNew?fld('password',t('Password (leave empty to generate)'),{type:'password'}):'<label class="ck" style="align-self:end"><input type="checkbox" name="is_active"'+(u.is_active?' checked':'')+'>'+t('Account active')+'</label>')+'<div class="full"><label class="ck"><input type="checkbox" id="rd"'+(cur?'':' checked')+'><b>'+t('Use the role’s default permissions')+'</b></label><div class="perm" id="pg" style="margin-top:8px">'+grid(cur||def((u&&u.role)||'Baggage Agent'),!cur)+'</div></div><div class="mf full"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Save')+'</button></div></form>');
  const f=$('form',m.el),pg=$('#pg',m.el),rd=$('#rd',m.el);
  const paint=()=>{pg.innerHTML=grid(rd.checked?def(f.role.value):$$('[data-p]:checked',pg).map(x=>x.dataset.p),rd.checked)};
  rd.onchange=paint;f.role.onchange=()=>{if(rd.checked)paint()};
  f.onsubmit=e=>{e.preventDefault();const v=val(f);v.perms=rd.checked||v.role==='Administrator'?null:$$('[data-p]:checked',pg).map(x=>x.dataset.p);
    if(!isNew)v.is_active=!!f.is_active.checked;
    run(async()=>{const r=isNew?await api('POST','/api/users',v):await api('PUT','/api/users/'+u.id,v);m.close();toast(t('Saved'));if(r&&r.password)showPassword(t('User created'),v.username,r.password);if(done)done()},$('.p',f),f)}}
V.users=async function(){
  const tk=S.tok,res=await api('GET','/api/users');
  const rows=res.rows.map(u=>'<tr><td><b>'+esc(u.username)+'</b></td><td>'+esc(u.full_name)+'</td><td>'+esc(t('role.'+u.role))+'</td><td class="mono">'+esc(u.station||'')+'</td><td>'+(u.is_active?'<span class="b b-CONFIRMED">'+t('Active')+'</span>':'<span class="b b-CLOSED">'+t('Disabled')+'</span>')+(u.custom_perms?' <span class="b b-MATCHED">'+t('Custom permissions')+'</span>':'')+'</td><td class="nb">'+(dt(u.last_login)||'—')+'</td><td class="nb"><button class="btn s" data-e="'+u.id+'">'+t('Edit')+'</button> <button class="btn s" data-r="'+u.id+'">'+t('Reset password')+'</button></td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Users')+'</h2><div class="acts">'+(can('demo.load')?'<button class="btn" id="demo">'+t('Load demo data')+'</button>':'')+'<button class="btn p" id="nu">'+ico('plus')+t('New user')+'</button></div></div><div class="tw"><table class="dt"><thead><tr><th>'+t('Username')+'</th><th>'+t('Full name')+'</th><th>'+t('Role')+'</th><th>'+t('Station')+'</th><th>'+t('Status')+'</th><th>'+t('Last sign-in')+'</th><th></th></tr></thead><tbody>'+rows+'</tbody></table></div>',tk))return;
  $('#nu').onclick=()=>userModal(null,route);const dm=$('#demo');if(dm)dm.onclick=loadDemo;
  $$('[data-e]').forEach(b=>b.onclick=()=>userModal(res.rows.find(x=>String(x.id)===b.dataset.e),route));
  $$('[data-r]').forEach(b=>b.onclick=()=>{const u=res.rows.find(x=>String(x.id)===b.dataset.r);if(!confirm(tf('Reset the password of {u}?',{u:u.username})))return;run(async()=>{const r=await api('POST','/api/users/'+u.id+'/reset-password');showPassword(t('Password reset'),u.username,r.password)},b)})};
/* ---------- audit ---------- */
V.audit=async function(q){
  const tk=S.tok,res=await api('GET','/api/audit?'+qstr(q)),ex=Object.assign({},q);delete ex.page;
  const rows=res.rows.map(a=>'<tr><td class="nb">'+dt(a.created_at)+'</td><td>'+esc(a.username)+'</td><td><span class="b">'+esc(a.action)+'</span></td><td>'+esc(a.entity)+(a.entity_id?' #'+a.entity_id:'')+'</td><td>'+esc(a.details)+'</td><td class="mono">'+esc(a.ip)+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Audit log')+' <span class="muted">('+res.total+')</span></h2><div class="acts">'+(can('export')?'<a class="btn" href="/export/audit.csv?'+qstr(ex)+'">'+ico('down')+t('Export CSV')+'</a>':'')+'</div></div><form id="sf" class="card"><div class="g4">'+fld('q',t('Search details'),{val:q.q})+fld('action',t('Action'),{opts:res.actions,val:q.action})+fld('user',t('User'),{val:q.user})+fld('date_from',t('From date'),{type:'date',val:q.date_from})+fld('date_to',t('To date'),{type:'date',val:q.date_to})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div></form>'+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Time')+'</th><th>'+t('User')+'</th><th>'+t('Action')+'</th><th>'+t('Entity')+'</th><th>'+t('Details')+'</th><th>IP</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty()),tk))return;
  $('#sf').onsubmit=e=>{e.preventDefault();const v=val(e.target);v.page=1;go('/audit',v)};$('#rs').onclick=()=>go('/audit');bindList($('#main'),'/audit',q,'')};
/* ---------- reference data ---------- */
function refModal(kind,row,done){
  const air=kind==='airlines',m=modal(t(air?'Airline':'Airport'),'<form class="g2">'+fld('iata_code',t('IATA code'),{val:row&&row.iata_code,up:1,max:air?2:3,req:1,attrs:row?'readonly':''})+fld('name',t('Name'),{val:row&&row.name,req:1,max:80})+(air?'':fld('city',t('City'),{val:row&&row.city,max:60}))+fld('country',t('Country'),{val:row&&row.country,max:40})+'<div class="mf full"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Save')+'</button></div></form>');
  $('form',m.el).onsubmit=e=>{e.preventDefault();run(async()=>{await api('POST','/api/refdata/'+kind,val(e.target));S.meta=await api('GET','/api/meta');buildLists();m.close();toast(t('Saved'));if(done)done()},$('.p',e.target),e.target)}}
V.refdata=async function(){
  const tk=S.tok,M=S.meta;
  if(!main('<div class="ph"><h2>'+t('Reference data')+'</h2></div><div class="g2"><div class="card"><div class="ph" style="margin:0 0 8px"><h3 style="margin:0">'+t('Airlines')+' ('+M.airlines.length+')</h3><button class="btn s p" data-n="airlines">'+t('Add')+'</button></div><div class="tw" style="max-height:60vh"><table class="dt"><tbody>'+M.airlines.map(a=>'<tr class="click" data-k="airlines" data-c="'+a.iata_code+'"><td class="mono">'+esc(a.iata_code)+'</td><td>'+esc(a.name)+'</td><td>'+esc(a.country)+'</td></tr>').join('')+'</tbody></table></div></div><div class="card"><div class="ph" style="margin:0 0 8px"><h3 style="margin:0">'+t('Airports')+' ('+M.airports.length+')</h3><button class="btn s p" data-n="airports">'+t('Add')+'</button></div><div class="tw" style="max-height:60vh"><table class="dt"><tbody>'+M.airports.map(a=>'<tr class="click" data-k="airports" data-c="'+a.iata_code+'"><td class="mono">'+esc(a.iata_code)+'</td><td>'+esc(a.name)+'</td><td>'+esc(a.city)+'</td><td>'+esc(a.country)+'</td></tr>').join('')+'</tbody></table></div></div></div>',tk))return;
  $$('[data-n]').forEach(b=>b.onclick=()=>refModal(b.dataset.n,null,route));
  $$('tr[data-k]').forEach(r=>r.onclick=()=>refModal(r.dataset.k,M[r.dataset.k].find(x=>x.iata_code===r.dataset.c),route))};
/* ---------- airlines ---------- */
function airlineModal(row,done){
  const m=modal(t(row?'Edit airline':'Add airline'),'<form class="g2">'+fld('iata_code',t('Airline code'),{val:row&&row.iata_code,up:1,max:2,req:1})+fld('name',t('Official name'),{val:row&&row.name,req:1,max:80})+fld('country',t('Country'),{val:row&&row.country,max:40})+fld('phone',t('Contact phone'),{val:row&&row.phone,type:'tel',max:25})+fld('email',t('Email'),{val:row&&row.email,type:'email',max:80})+'<div class="mf full"><button type="button" class="btn" data-close>'+t('Cancel')+'</button><button class="btn p">'+t('Save')+'</button></div></form>');
  $('form',m.el).onsubmit=e=>{e.preventDefault();run(async()=>{await api(row?'PUT':'POST','/api/airlines'+(row?'/'+row.id:''),val(e.target));S.meta=await api('GET','/api/meta');buildLists();m.close();toast(t('Saved'));if(done)done()},$('.p',e.target),e.target)}}
V.airlines=async function(q){
  const tk=S.tok,res=await api('GET','/api/airlines?'+qstr({q:q.q,status:q.status})),mg=can('airline.manage'),dl=can('airline.delete');
  const rows=res.rows.map(a=>'<tr><td class="mono"><b>'+esc(a.iata_code)+'</b></td><td>'+esc(a.name)+'</td><td>'+esc(a.country)+'</td><td class="nb">'+esc(a.phone)+'</td><td>'+esc(a.email)+'</td><td>'+(a.status==='ACTIVE'?'<span class="b b-CONFIRMED">'+t('Active')+'</span>':'<span class="b b-CLOSED">'+t('Suspended')+'</span>')+'</td><td class="nb">'+esc(a.created_by_name||'')+'<br><span class="muted">'+dd(a.created_at)+'</span></td><td>'+a.used+'</td><td class="nb">'+(mg?'<button class="btn s" data-e="'+a.id+'">'+t('Edit')+'</button> <button class="btn s" data-t="'+a.id+'">'+t(a.status==='ACTIVE'?'Suspend':'Reactivate')+'</button> ':'')+(dl?'<button class="btn s d" data-d="'+a.id+'">'+t('Delete')+'</button>':'')+'</td></tr>').join('');
  if(!main('<div class="ph"><h2>'+t('Airlines')+' <span class="muted">('+res.total+')</span></h2><div class="acts">'+(mg?'<button class="btn p" id="na">'+ico('plus')+t('Add airline')+'</button>':'')+'</div></div><form id="sf" class="card"><div class="g4">'+fld('q',t('Search'),{val:q.q,ph:t('Code, name, country, email')})+fld('status',t('Status'),{opts:[['ACTIVE',t('Active')],['SUSPENDED',t('Suspended')]],val:q.status})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div></form>'+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Code')+'</th><th>'+t('Official name')+'</th><th>'+t('Country')+'</th><th>'+t('Contact phone')+'</th><th>'+t('Email')+'</th><th>'+t('Status')+'</th><th>'+t('Added by')+'</th><th>'+t('Linked records')+'</th><th></th></tr></thead><tbody>'+rows+'</tbody></table></div>':empty()),tk))return;
  $('#sf').onsubmit=e=>{e.preventDefault();go('/airlines',val(e.target))};$('#rs').onclick=()=>go('/airlines');
  const na=$('#na');if(na)na.onclick=()=>airlineModal(null,route);
  const find=b=>res.rows.find(x=>String(x.id)===b.dataset.e||String(x.id)===b.dataset.t||String(x.id)===b.dataset.d);
  const refresh=async()=>{S.meta=await api('GET','/api/meta');buildLists();toast(t('Saved'));route()};
  $$('[data-e]').forEach(b=>b.onclick=()=>airlineModal(find(b),route));
  $$('[data-t]').forEach(b=>b.onclick=()=>{const a=find(b),sus=a.status==='ACTIVE';if(!confirm(tf(sus?'Suspend {a}? Existing records are kept, but it can no longer be used in new reports.':'Reactivate {a}?',{a:a.iata_code+' '+a.name})))return;run(async()=>{await api('POST','/api/airlines/'+a.id+'/'+(sus?'suspend':'activate'));await refresh()},b)});
  $$('[data-d]').forEach(b=>b.onclick=()=>{const a=find(b);if(!confirm(tf('Delete {a}? This cannot be undone.',{a:a.iata_code+' '+a.name})))return;run(async()=>{await api('DELETE','/api/airlines/'+a.id);await refresh()},b)})};
/* ---------- employee activity ---------- */
const mn=s=>Math.round((s||0)/60);
const stB=s=>'<span class="b b-'+(s==='ONLINE'?'CONFIRMED':s==='IDLE'?'DELAYED':'CLOSED')+'">'+t(s==='ONLINE'?'Online':s==='IDLE'?'Idle':'Offline')+'</span>';
const rsB=r=>'<span class="b b-'+(r==='OK'?'CONFIRMED':'FAILED')+'">'+t(r==='OK'?'Success':'Failed')+'</span>';
const stOpts=()=>S.meta.airports.map(a=>a.iata_code),roleOpts=()=>S.meta.roles.map(r=>[r,t('role.'+r)]);
const dlt=(c,p,low)=>{if(c==null||p==null)return '';const d=p?(c-p)/p*100:(c?100:0);if(Math.abs(d)<0.5)return '<span class="muted">0%</span>';return '<span style="color:var('+((d>0)!==!!low?'--green':'--red')+')">'+(d>0?'▲':'▼')+Math.abs(Math.round(d))+'%</span>'};
function diffHtml(a){if(!a.new_value&&!a.old_value)return '';let o={},n={};try{o=JSON.parse(a.old_value||'{}');n=JSON.parse(a.new_value||'{}')}catch(e){return ''}
  const ks=Object.keys(Object.assign({},o,n));return '<div class="muted" style="font-size:12px">'+ks.map(k=>esc(k)+': '+(o[k]!=null&&o[k]!==''?'<s>'+esc(o[k])+'</s>':'')+(k in n?(k in o?' → ':'')+'<b>'+esc(n[k]==null?'—':n[k])+'</b>':'')).join(' · ')+'</div>'}
const kpi=(l,v,extra,c)=>'<div class="kpi" style="--c:var('+(c||'--blue')+')"><b>'+v+'</b><span>'+t(l)+'</span> '+(extra||'')+'</div>';
async function actOverview(q){
  const res=await api('GET','/api/activity/overview?'+qstr({date:q.date,station:q.station,role:q.role,user:q.user})),sm=res.summary,mgr=can('activity.manage');
  const head=['Employee','Role','Station','Status','Last sign-in','Last activity','Last sign-out','Logged in (min)','Active (min)','Idle (min)','Operations','Reports added','Cases handled','Matches reviewed','Deliveries','Failed / review'];
  const rows=res.rows.map(r=>'<tr class="click" data-u="'+r.id+'"><td><b>'+esc(r.full_name)+'</b><br><span class="muted mono">#'+r.id+' · '+esc(r.username)+'</span></td><td>'+esc(t('role.'+r.role))+'</td><td class="mono">'+esc(r.station||'')+'</td><td>'+stB(r.status)+'</td><td class="nb">'+(dt(r.last_login)||'—')+'</td><td class="nb">'+(dt(r.last_activity)||'—')+'</td><td class="nb">'+(dt(r.last_logout)||'—')+'</td><td>'+mn(r.logged)+'</td><td>'+mn(r.active)+'</td><td>'+mn(r.idle)+'</td><td>'+r.ops+'</td><td>'+r.created+'</td><td>'+r.handled+'</td><td>'+r.matches+'</td><td>'+r.delivered+'</td><td>'+(r.failed?'<span class="red">'+r.failed+'</span>':'0')+' / '+(r.review?'<span class="red">'+r.review+'</span>':'0')+'</td></tr>').join('');
  const st=res.settings;
  const settings=mgr?'<form id="stf" class="card"><h3>'+t('Activity settings')+'</h3><div class="g4">'+fld('idle_minutes',t('Idle threshold (minutes)'),{type:'number',val:st.idle_minutes,req:1,attrs:'min="1" max="120"'})+fld('retention_days',t('Keep logs for (days, 0 = forever)'),{type:'number',val:st.retention_days,attrs:'min="0" max="3650"'})+'<div class="acts" style="align-self:end"><button class="btn p">'+t('Save')+'</button><button type="button" class="btn" id="vf">'+ico('shield')+t('Verify log integrity')+'</button>'+(window.__AT_STATIC||S.meta.db==='postgres'||!can('user.manage')?'':'<a class="btn" href="/api/admin/backup" download>'+t('Download database backup')+'</a>')+'<button type="button" class="btn d" id="pg">'+t('Purge old logs')+'</button></div></div></form>':'';
  const html='<div class="kpis">'+kpi('Online',sm.online,'','--green')+kpi('Idle',sm.idle,'','--amber')+kpi('Offline',sm.offline,'','--grey')+'</div><form id="sf" class="card"><div class="g4">'+fld('date',t('Date'),{type:'date',val:res.date})+(res.scope==='all'?fld('station',t('Station'),{opts:stOpts(),val:q.station}):'')+(res.scope==='self'?'':fld('role',t('Role'),{opts:roleOpts(),val:q.role})+fld('user',t('Employee'),{val:q.user}))+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div></form>'+(rows?'<div class="tw"><table class="dt"><thead><tr>'+head.map(h=>'<th>'+t(h)+'</th>').join('')+'</tr></thead><tbody>'+rows+'</tbody></table></div>':empty())+'<p class="muted">'+t('Active time counts only real interaction with the system. A long gap is shown as idle time, not as proof that the employee is not working.')+'</p>'+settings;
  return{html:html,bind:()=>{
    $('#sf').onsubmit=e=>{e.preventDefault();go('/activity',Object.assign(val(e.target),{tab:'overview'}))};$('#rs').onclick=()=>go('/activity');
    $$('tr[data-u]').forEach(r=>r.onclick=()=>go('/activity',{tab:'log',user:r.dataset.u,date_from:res.date,date_to:res.date}));
    const f=$('#stf');if(f){f.onsubmit=e=>{e.preventDefault();run(async()=>{await api('POST','/api/activity/settings',val(f));toast(t('Saved'));route()},$('.p',f),f)};
      $('#vf').onclick=e=>run(async()=>{const r=await api('GET','/api/audit/verify');if(r.ok)toast(tf('Log integrity verified: {n} records, chain intact.',{n:r.checked}));else toast(tf('Integrity check FAILED at record {id}.',{id:r.broken_at}),'err')},e.currentTarget);
      $('#pg').onclick=e=>{if(!confirm(t('Delete log records older than the retention period? This cannot be undone.')))return;run(async()=>{const r=await api('POST','/api/audit/purge');toast(tf('Purged {n} old records.',{n:r.deleted}));route()},e.currentTarget)}}
    S.timers.push(setInterval(()=>{if(!document.querySelector('.mask'))route()},60000))}}}
async function actLog(q){
  const p=Object.assign({},q);delete p.tab;const res=await api('GET','/api/activity/log?'+qstr(p)),ex=Object.assign({},p);delete ex.page;
  const rows=res.rows.map(a=>'<tr><td class="nb">'+dt(a.created_at)+'</td><td><b>'+esc(a.username)+'</b><br><span class="muted mono">#'+(a.user_id||'—')+'</span></td><td>'+esc(a.role?t('role.'+a.role):'')+'</td><td class="mono">'+esc(a.station||'')+'</td><td>'+esc(a.section)+'</td><td><span class="b">'+esc(a.action)+'</span></td><td>'+esc(a.details)+diffHtml(a)+'</td><td>'+rsB(a.result)+'</td></tr>').join('');
  const self=res.scope==='self';
  const html=(can('export')?'<div class="acts" style="margin-bottom:8px"><a class="btn" href="/export/activity.csv?'+qstr(ex)+'">'+ico('down')+t('Export CSV')+'</a></div>':'')+'<form id="sf" class="card"><div class="g4">'+fld('q',t('Search details'),{val:q.q})+(self?'':fld('user',t('Employee'),{opts:res.users.map(u=>[String(u.id),u.full_name+' ('+u.username+')']),val:q.user})+fld('role',t('Role'),{opts:roleOpts(),val:q.role}))+(res.scope==='all'?fld('station',t('Station'),{opts:stOpts(),val:q.station}):'')+fld('action',t('Action'),{opts:res.actions,val:q.action})+fld('result',t('Result'),{opts:[['OK',t('Success')],['FAIL',t('Failed')]],val:q.result})+fld('date_from',t('From date'),{type:'date',val:q.date_from})+fld('date_to',t('To date'),{type:'date',val:q.date_to})+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Search')+'</button><button type="button" class="btn" id="rs">'+t('Reset')+'</button></div></div></form><p class="muted">'+res.total+' '+t('records')+'</p>'+(res.rows.length?'<div class="tw"><table class="dt"><thead><tr><th>'+t('Time')+'</th><th>'+t('Employee')+'</th><th>'+t('Role')+'</th><th>'+t('Station')+'</th><th>'+t('Section')+'</th><th>'+t('Action')+'</th><th>'+t('Description')+'</th><th>'+t('Result')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+pager(res):empty());
  return{html:html,bind:()=>{$('#sf').onsubmit=e=>{e.preventDefault();go('/activity',Object.assign(val(e.target),{tab:'log',page:1}))};$('#rs').onclick=()=>go('/activity',{tab:'log'});bindList($('#main'),'/activity',q,'')}}}
async function actReport(q){
  const per=q.period||'day',res=await api('GET','/api/activity/report?'+qstr({period:per,date:q.date,station:q.station})),c=res.current,p=res.prev;
  const cards=[['Operations','ops'],['Reports added','created'],['Cases handled','handled'],['Matches reviewed','matches'],['Deliveries','delivered'],['Failed operations','failed',1],['Overdue cases touched','review',1]].map(k=>kpi(k[0],c[k[1]],dlt(c[k[1]],p[k[1]],k[2]),k[2]?'--red':'--blue')).join('')+kpi('Avg processing (h)',c.avg_hours==null?'—':c.avg_hours,dlt(c.avg_hours,p.avg_hours,1),'--teal')+kpi('Active (min)',mn(c.active),dlt(c.active,p.active),'--green')+kpi('Idle (min)',mn(c.idle),dlt(c.idle,p.idle,1),'--grey');
  const rows=res.rows.map(r=>'<tr><td><b>'+esc(r.full_name)+'</b><br><span class="muted mono">#'+r.id+'</span></td><td>'+esc(t('role.'+r.role))+'</td><td class="mono">'+esc(r.station||'')+'</td><td>'+r.ops+'</td><td>'+r.handled+'</td><td>'+(r.avg_hours==null?'—':r.avg_hours)+'</td><td>'+(r.failed?'<span class="red">'+r.failed+'</span>':'0')+'</td><td>'+(r.review?'<span class="red">'+r.review+'</span>':'0')+'</td><td>'+mn(r.active)+'</td><td>'+mn(r.idle)+'</td><td>'+r.station_open+'</td></tr>').join('');
  const html='<form id="sf" class="card"><div class="g4">'+fld('period',t('Period'),{opts:[['day',t('Daily')],['week',t('Weekly (7 days)')],['month',t('Monthly (30 days)')]],val:per,req:1})+fld('date',t('Ending on'),{type:'date',val:q.date||todayStr()})+(res.scope==='all'?fld('station',t('Station'),{opts:stOpts(),val:q.station}):'')+'<div class="acts" style="align-self:end"><button class="btn p">'+ico('search')+t('Show')+'</button></div></div></form><p class="muted">'+dd(res.window.from)+' – '+dd(res.window.to)+' · '+t('compared with')+' '+dd(res.previous.from)+' – '+dd(res.previous.to)+'</p><div class="kpis">'+cards+'</div>'+(rows?'<div class="tw"><table class="dt"><thead><tr>'+['Employee','Role','Station','Operations','Cases handled','Avg processing (h)','Failed operations','Overdue cases touched','Active (min)','Idle (min)','Open cases at station'].map(h=>'<th>'+t(h)+'</th>').join('')+'</tr></thead><tbody>'+rows+'</tbody></table></div>':empty())+'<p class="muted">'+t('Read these figures against the station workload and the employee role. They are not a click count, and work done outside the system is not visible here.')+'</p>';
  return{html:html,bind:()=>{$('#sf').onsubmit=e=>{e.preventDefault();go('/activity',Object.assign(val(e.target),{tab:'report'}))}}}}
V.activity=async function(q){
  const tk=S.tok,tab=['log','report'].indexOf(q.tab)>=0?q.tab:'overview';
  const r=await(tab==='log'?actLog(q):tab==='report'?actReport(q):actOverview(q));
  if(!main('<div class="ph"><h2>'+t('Employee activity')+'</h2></div><div class="tabs">'+[['overview','Overview'],['log','Activity log'],['report','Performance report']].map(x=>'<button data-tab="'+x[0]+'" class="'+(tab===x[0]?'on':'')+'">'+t(x[1])+'</button>').join('')+'</div>'+r.html,tk))return;
  $$('[data-tab]').forEach(b=>b.onclick=()=>go('/activity',{tab:b.dataset.tab}));r.bind()};
/* real interaction heartbeat (throttled) - feeds the active / idle timer */
let _ping=0;['pointerdown','keydown','touchstart'].forEach(ev=>document.addEventListener(ev,()=>{const n=Date.now();if(S.user&&n-_ping>30000){_ping=n;api('POST','/api/activity/ping').catch(()=>{})}},{passive:true,capture:true}));
/* ---------- boot ---------- */
(async function(){
  applyDir();
  try{const d=await api('GET','/api/me');if(d.user){S.user=d.user;S.csrf=d.csrf;await start()}else showLogin()}catch(e){showLogin()}})();

"""

_HTML = """<!doctype html>
<html lang="ar" dir="rtl"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light dark">
<script>try{document.documentElement.setAttribute("data-theme",localStorage.getItem("at_theme")==="dark"?"dark":"light")}catch(e){}</script>
<title>IAB aero</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24'%3E%3Crect width='24' height='24' rx='5' fill='%2310253a'/%3E%3Cpath d='M3 16l8-2.7V8a2 2 0 0 1 4 0v5.3l6 2.7v2l-6-1.8v2.8l1.8 1.8v1l-3.8-.9-3.8.9v-1l1.8-1.8v-2.8L3 18z' fill='%23f5b301'/%3E%3C/svg%3E">
<style>@@CSS@@</style></head>
<body><button id="at-theme" title="Dark mode / الوضع الليلي" style="position:fixed;bottom:8px;inset-inline-start:8px;z-index:9999;opacity:.55;border:0;border-radius:50%;width:34px;height:34px;font-size:16px;cursor:pointer">🌙</button>
<script>(function(){var b=document.getElementById("at-theme"),r=document.documentElement;function s(){b.textContent=r.getAttribute("data-theme")==="dark"?"☀":"🌙"}s();b.onclick=function(){var d=r.getAttribute("data-theme")==="dark"?"light":"dark";r.setAttribute("data-theme",d);try{localStorage.setItem("at_theme",d)}catch(e){}s()}})()</script>
<div id="root"></div><div id="lists"></div><div id="modal-root"></div><div id="toasts"></div>
<noscript>IAB aero needs JavaScript.</noscript>
<script>@@JS@@</script></body></html>"""
INDEX_HTML = _HTML.replace("@@CSS@@", APP_CSS).replace("@@JS@@", APP_JS)


# ======================================================================
# 12. START-UP
# ======================================================================
def free_port(host, port):
    for p in range(port, port + 25):
        sk = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            sk.bind((host, p))
            return p
        except OSError:
            continue
        finally:
            sk.close()
    return port


def main():
    global DB_PATH
    ap = argparse.ArgumentParser(description="AeroTrace - airline baggage tracing & case management")
    ap.add_argument("--host", default=os.environ.get("AEROTRACE_HOST", "127.0.0.1"), help="bind address (default: localhost only)")
    ap.add_argument("--port", type=int, default=int(os.environ.get("AEROTRACE_PORT", "5000")))
    ap.add_argument("--db", help="path of the SQLite database file")
    ap.add_argument("--no-browser", action="store_true", help="do not open the browser automatically")
    ap.add_argument("--demo", action="store_true", help="load demo data into an empty database")
    ap.add_argument("--reset-admin", action="store_true", help="set a new password for the 'admin' account and print it")
    args, _unknown = ap.parse_known_args()      # tolerant: some Android launchers pass extra arguments
    if args.db:
        DB_PATH = os.path.abspath(args.db)
    init_db()
    pw = ensure_admin(reset=args.reset_admin)
    print("\n" + "=" * 62)
    print("  %s %s  -  database: %s" % (APP_NAME, VERSION, DB_PATH))
    if pw:
        print("  FIRST LOGIN ->  username: admin    password: %s" % pw)
        print("  (shown only now - change it after signing in; use --reset-admin if lost)")
    if args.demo:
        with app.test_request_context("/"):
            adm = q1("SELECT u.*, NULL AS station_code FROM users u WHERE role='Administrator' ORDER BY id LIMIT 1")
            g._cu = adm
            try:
                with tx():
                    res = load_demo(adm)
                print("  DEMO DATA loaded: %d cases. Demo users: %s" % (res["cases"], ", ".join(res["users"])))
                print("  Demo password for all demo users: %s" % res["password"])
            except ApiError as e:
                print("  Demo data skipped: " + e.en)
    host = args.host
    port = free_port(host, args.port)
    shown = "localhost" if host in ("127.0.0.1", "localhost", "0.0.0.0") else host
    url = "http://%s:%d/" % (shown, port)
    print("  Open in your browser:  " + url)
    if host not in ("127.0.0.1", "localhost"):
        print("  WARNING: the server is reachable from the network - use only on a trusted network.")
    print("  Stop the server with Ctrl+C.")
    print("=" * 62 + "\n")
    if not args.no_browser:
        def _open():
            try:
                webbrowser.open(url)
            except Exception:
                pass
        threading.Timer(1.5, _open).start()
    app.run(host=host, port=port, debug=False, threaded=True, use_reloader=False)


if __name__ == "__main__":
    main()

# ======================================================================
# README
# ======================================================================
# AeroTrace - installation and operation guide
# ---------------------------------------------------------------------
# 1. INSTALL (one library)
#      PC / Linux / macOS / Windows :   pip install flask
#      Android (Pydroid 3)          :   open "Pip", search "flask", install.
#                                       (python 3.8+ is required)
#
# 2. RUN
#      python aerotrace.py
#    On first run the program creates aerotrace.db next to this file (all tables,
#    indexes, reference airlines/airports), creates the "admin" account with a
#    random password printed in the console, starts the server and opens
#    http://localhost:5000/ in the browser. If the browser does not open
#    (common on Android), open that address manually.
#    Options:  --port 8080   --host 127.0.0.1   --db /path/file.db
#              --demo          fill an EMPTY database with sample data
#              --reset-admin   print a new password for "admin" (lost password)
#              --no-browser
#    Environment: AEROTRACE_ADMIN_PASSWORD (first-run password), AEROTRACE_DB,
#                 AEROTRACE_HOST, AEROTRACE_PORT.
#    The server listens on localhost only by default. Do not expose it to the
#    internet; if you bind to a LAN address use a trusted network (no HTTPS here).
#
# 3. ROLES  (Users screen: each user can also get a custom permission list)
#      Administrator  everything, users, reference data, demo data
#      Supervisor     all operations, closing/reopening cases, exports; no user admin or audit log
#      Baggage Agent  create/edit cases and found bags, matching, review, deliveries, messages
#      Station Agent  register cases and found bags, tracking events, messages
#      Auditor        read-only on everything + audit log + CSV export
#    Agents are locked to their own station. Passwords are stored as salted PBKDF2-SHA256
#    hashes; sessions use a signed cookie with CSRF protection; failed logins are rate-limited;
#    every important action is written to the audit log (inside the same DB transaction).
#
# 4. MAIN WORKFLOW
#      New report -> Missing / Delayed / Damaged (case ref such as CAIMS00012) or Found bag
#      (ref such as CAIFND00007). Saving runs the Matching Engine automatically.
#      Matching: each lost bag is compared with every unmatched found bag and scored 0-100:
#        baggage tag 50, colour 10, bag type 8, brand 8, description 10, airline 6,
#        airport 5, flight date 3. Missing data scores 0 ("no data"); two different tag
#        numbers cap the score at 70. Proposals scoring >= 35 are stored as PENDING with
#        the reasons shown. NOTHING is confirmed automatically: a user opens the review
#        screen, compares both bags side by side and confirms or rejects.
#      Timeline: Reported > Found > Matched > Confirmed > Transferred > Arrived > Delivered > Closed.
#      Each event stores date/time, airport, user and status.
#      Messages: Inbox/Outbox between stations, replies, priority, case link, receipt confirmation.
#      Delivery: recipient, address, phone, courier, order number, status flow and proof of
#      delivery (signature drawn on screen, ID check or code).
#      Overdue: an open case is overdue after 5 days (delayed) or 21 days (missing/damaged).
#
# 5. EXPORT / PDF
#      CSV (UTF-8, opens in Excel with Arabic text) from Cases, Found bags, Deliveries, Reports
#      and Audit log. "Print / PDF" opens a clean page: choose "Save as PDF" in the browser's
#      print dialog.
#
# 6. DATA & BACKUP
#      Everything lives in aerotrace.db. Stop the server and copy that file to back up.
#      Delete it to start from scratch. The database also stores the session-signing key.
#
# 7. TROUBLESHOOTING
#      "Address already in use": the program picks the next free port and prints it.
#      Locked out: python aerotrace.py --reset-admin
#      Blank page: use a recent browser (Chrome/Firefox/Safari/Edge) with JavaScript enabled.
