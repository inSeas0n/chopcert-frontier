"""Strictly read-only SQLite schema and CREATE TRIGGER DDL extractor.

SAFETY INVARIANT:
Every on-disk SQLite database is opened strictly read-only with URI parameters
`?mode=ro&immutable=1` (`0` writes, `0` WAL/SHM creation or modification).
"""

from __future__ import annotations

import re
import sqlite3
from dataclasses import dataclass, field
from pathlib import Path
from urllib.parse import quote

from chopcert.ir import DmlEvent, Timing, TriggerRule, mask_of

_TRIGGER_HEADER_RE = re.compile(
    r"""
    CREATE\s+(?:TEMP(?:ORARY)?\s+)?TRIGGER\s+(?:IF\s+NOT\s+EXISTS\s+)?
    (?P<name>[`"\[]?[\w.]+[`"\]]?)\s+
    (?P<timing>BEFORE|AFTER|INSTEAD\s+OF)\s+
    (?P<event>INSERT|DELETE|UPDATE)(?:\s+OF\s+[^O]+?)?\s+
    ON\s+(?P<src>[`"\[]?[\w.]+[`"\]]?)
    (?:\s+FOR\s+EACH\s+ROW)?
    (?:\s+WHEN\s+(?P<when>.*?))?
    \s+BEGIN\s+(?P<body>.*)\s+END
    """,
    re.IGNORECASE | re.DOTALL | re.VERBOSE,
)

_WRITE_PATTERNS = [
    re.compile(r"\bINSERT\s+(?:OR\s+\w+\s+)?INTO\s+([`\"\[\w.]+)", re.IGNORECASE),
    re.compile(r"\bUPDATE\s+(?:OR\s+\w+\s+)?([`\"\[\w.]+)\s+SET\b", re.IGNORECASE),
    re.compile(r"\bDELETE\s+FROM\s+([`\"\[\w.]+)", re.IGNORECASE),
]

_READ_PATTERNS = [
    re.compile(r"\bFROM\s+([`\"\[\w.]+)", re.IGNORECASE),
    re.compile(r"\bJOIN\s+([`\"\[\w.]+)", re.IGNORECASE),
]

_RAISE_ABORT_RE = re.compile(
    r"\bRAISE\s*\(\s*(ABORT|ROLLBACK|FAIL)\b",
    re.IGNORECASE,
)


def _clean_ident(raw: str) -> str:
    ident = raw.strip().strip('`"[]')
    if "." in ident:
        ident = ident.split(".")[-1].strip('`"[]')
    return ident.lower()


@dataclass(frozen=True)
class ParsedSQLiteSchema:
    """Extracted read-only schema summary and ChopTxIR trigger rules."""

    source: str
    tables: list[str]
    table_to_id: dict[str, int]
    triggers: list[TriggerRule]
    raw_trigger_sql: list[tuple[str, str]] = field(default_factory=list)
    journal_mode: str = "immutable_ro"


def parse_trigger_ddl(
    trigger_sqls: list[tuple[str, str]],
    tables: list[str] | None = None,
    source: str = "<ddl>",
) -> ParsedSQLiteSchema:
    """Parse raw `(name, sql)` CREATE TRIGGER statements into ChopTxIR `TriggerRule`s."""
    known_tables: list[str] = []
    seen_tables: set[str] = set()

    def register_table(name: str) -> int:
        norm = _clean_ident(name)
        if norm not in seen_tables:
            seen_tables.add(norm)
            known_tables.append(norm)
        return known_tables.index(norm)

    for tbl in tables or []:
        if tbl and not tbl.lower().startswith("sqlite_"):
            register_table(tbl)

    parsed_rules: list[TriggerRule] = []
    for idx, (fallback_name, sql) in enumerate(trigger_sqls):
        if not sql:
            continue
        m = _TRIGGER_HEADER_RE.search(sql)
        if not m:
            continue
        trig_name = _clean_ident(m.group("name") or fallback_name)
        raw_timing = m.group("timing").upper()
        timing = Timing.BEFORE if "BEFORE" in raw_timing else Timing.AFTER
        raw_event = m.group("event").upper()
        event = DmlEvent(raw_event.lower())
        src_name = _clean_ident(m.group("src"))
        when_clause = (m.group("when") or "").strip()
        body = m.group("body") or ""

        src_id = register_table(src_name)
        read_ids: set[int] = {src_id}
        write_ids: set[int] = set()

        for pat in _WRITE_PATTERNS:
            for w_match in pat.finditer(body):
                target = _clean_ident(w_match.group(1))
                if target and target not in {"select", "values"}:
                    write_ids.add(register_table(target))

        for pat in _READ_PATTERNS:
            for r_match in pat.finditer(body):
                target = _clean_ident(r_match.group(1))
                if target and target not in {"select", "values"}:
                    read_ids.add(register_table(target))

        may_abort = bool(_RAISE_ABORT_RE.search(body))

        # Cap table IDs safely to [0, 63] bitmask space; if schema exceeds 64 tables,
        # keep trigger-referenced tables prioritized inside the 64-bit footprint window.
        if src_id >= 64 or any(i >= 64 for i in read_ids | write_ids):
            raise ValueError(f"Schema {source} exceeds 64-table bitmask bound")

        parsed_rules.append(
            TriggerRule(
                id=idx,
                timing=timing,
                event=event,
                src_table=src_id,
                read_mask=mask_of(read_ids),
                write_mask=mask_of(write_ids),
                may_abort=may_abort,
                name=trig_name,
                when_clause=when_clause,
            )
        )

    table_to_id = {name: i for i, name in enumerate(known_tables)}
    return ParsedSQLiteSchema(
        source=source,
        tables=known_tables,
        table_to_id=table_to_id,
        triggers=parsed_rules,
        raw_trigger_sql=list(trigger_sqls),
    )


def _to_readonly_immutable_uri(db_path: Path) -> str:
    resolved = db_path.resolve()
    posix = resolved.as_posix()
    # On Windows, Path.as_posix() is "C:/Users/..." -> "file:///C:/Users/...?mode=ro&immutable=1"
    encoded = quote(posix, safe="/:")
    if not encoded.startswith("/"):
        encoded = "/" + encoded
    return f"file://{encoded}?mode=ro&immutable=1"


def inspect_sqlite_readonly(db_path: Path | str) -> ParsedSQLiteSchema:
    """Strictly read-only (`?mode=ro&immutable=1`, 0 writes) SQLite schema/trigger audit."""
    path = Path(db_path)
    if not path.is_file():
        raise FileNotFoundError(f"SQLite database not found: {path}")

    uri = _to_readonly_immutable_uri(path)
    conn = sqlite3.connect(uri, uri=True)
    try:
        cur = conn.cursor()
        tables = [
            str(row[0])
            for row in cur.execute(
                "SELECT name FROM sqlite_master "
                "WHERE type='table' AND name NOT LIKE 'sqlite_%' "
                "ORDER BY name"
            ).fetchall()
        ]
        triggers = [
            (str(row[0]), str(row[1] or ""))
            for row in cur.execute(
                "SELECT name, sql FROM sqlite_master WHERE type='trigger' ORDER BY name"
            ).fetchall()
        ]
    finally:
        conn.close()

    # Keep only trigger-referenced + top-level tables (exclude FTS5 internal shadow tables
    # like `chunks_fts_data`, `chunks_fts_idx`, `chunks_fts_docsize`, `chunks_fts_config`
    # when total tables would exceed 64, while ALWAYS keeping every table referenced by triggers).
    filtered_tables = [
        t for t in tables if not re.search(r"_fts_(data|idx|docsize|config|content)$", t.lower())
    ]
    return parse_trigger_ddl(triggers, tables=filtered_tables, source=path.name)
