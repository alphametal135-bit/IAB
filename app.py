# Vercel entry point (Vercel looks for a Flask instance named `app` in app.py)
import os
import re

from flask import jsonify, request

from aerotrace import app  # noqa: F401
import aerotrace

_init_error = None


def _setup():
    """Prepare the database. On failure keep a readable reason (never the connection string)."""
    global _init_error
    try:
        if not aerotrace.USE_PG:
            raise RuntimeError("DATABASE_URL / POSTGRES_URL is not set (Vercel > Settings > Environment Variables)")
        aerotrace.init_db()
        if not os.environ.get("AEROTRACE_ADMIN_PASSWORD"):
            c = aerotrace.raw_connect()
            try:
                users = c.execute("SELECT COUNT(*) FROM users").fetchone()[0]
            finally:
                c.close()
            if not users:     # otherwise the admin would get a random password that nobody ever sees
                raise RuntimeError("AEROTRACE_ADMIN_PASSWORD is not set (needed once, to create the admin account)")
        aerotrace.ensure_admin()
        _init_error = None
    except Exception as e:
        msg = "%s: %s" % (type(e).__name__, e)
        # quoted values in driver errors can contain pieces of the password
        _init_error = re.sub(r'"[^"]*"', '"***"', re.sub(r"postgres(ql)?://\S+", "***", msg))[:400]


_setup()


@app.before_request
def _show_setup_error():
    """If setup failed, show the reason in the interface instead of an unexplained failure."""
    if _init_error and request.path.startswith("/api/") and request.path != "/api/health":
        _setup()              # a temporary database problem must not stick to this instance
        if _init_error:
            return jsonify(error={"en": "Server setup error: " + _init_error,
                                  "ar": "خطأ في إعداد السيرفر: " + _init_error}), 503


@app.route("/api/health")
def _health():
    if _init_error:
        _setup()
    return jsonify(ok=_init_error is None, db="postgres" if aerotrace.USE_PG else "sqlite", error=_init_error), \
        (200 if _init_error is None else 500)
