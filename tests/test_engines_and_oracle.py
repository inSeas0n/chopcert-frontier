"""Unit tests for SQLite parser, Finechop synthesizer, Selfish containment, Movers & Oracle."""

from __future__ import annotations

import sqlite3
import tempfile
from pathlib import Path

from chopcert.finechop import check_workload, synthesize_chop
from chopcert.ir import (
    CQ,
    Atom,
    DmlEvent,
    InclusionDep,
    MoverClass,
    SCGraph,
    Timing,
    TriggerRule,
    TxPiece,
    mask_of,
)
from chopcert.mover_checker import check_movers
from chopcert.selfish_containment import check_containment
from chopcert.shim import audit_sqlite_schema
from chopcert.sqlite_oracle import (
    oracle_verify_containment_sqlite,
    oracle_verify_mover_sqlite,
    oracle_verify_scgraph_sqlite,
)
from chopcert.sqlite_parser import inspect_sqlite_readonly


def test_readonly_sqlite_parser_extracts_hippo_style_triggers() -> None:
    with tempfile.TemporaryDirectory() as td:
        db = Path(td) / "hippo_sim.sqlite"
        conn = sqlite3.connect(db)
        try:
            conn.executescript(
                """
                CREATE TABLE docs (id INTEGER PRIMARY KEY, title TEXT);
                CREATE TABLE chunks (id INTEGER PRIMARY KEY, doc_id INTEGER, body TEXT);
                CREATE TABLE chunks_fts (rowid INTEGER PRIMARY KEY, body TEXT);
                CREATE TABLE evidence_records (id INTEGER PRIMARY KEY, payload TEXT);
                CREATE TRIGGER chunks_ai AFTER INSERT ON chunks BEGIN
                    INSERT INTO chunks_fts(rowid, body) VALUES (new.id, new.body);
                END;
                CREATE TRIGGER chunks_ad AFTER DELETE ON chunks BEGIN
                    DELETE FROM chunks_fts WHERE rowid = old.id;
                END;
                CREATE TRIGGER evidence_records_no_update BEFORE UPDATE ON evidence_records BEGIN
                    SELECT RAISE(ABORT, 'evidence_records is append-only');
                END;
                """
            )
            conn.commit()
        finally:
            conn.close()

        before = (db.stat().st_mtime_ns, db.stat().st_size)
        schema = inspect_sqlite_readonly(db)
        report = audit_sqlite_schema(db)
        after = (db.stat().st_mtime_ns, db.stat().st_size)

        assert before == after  # strictly 0 writes!
        assert len(schema.triggers) == 3
        by_name = {t.name: t for t in schema.triggers}
        assert by_name["chunks_ai"].timing == Timing.AFTER
        assert by_name["chunks_ai"].event == DmlEvent.INSERT
        assert by_name["chunks_ai"].may_abort is False
        assert by_name["evidence_records_no_update"].timing == Timing.BEFORE
        assert by_name["evidence_records_no_update"].may_abort is True
        assert report["certified"] is True
        assert report["abort_triggers"] == ["evidence_records_no_update"]


def test_finechop_hoists_abort_and_coalesces_cycle() -> None:
    g = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
            TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
        ],
        triggers=[
            TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1])),
            TriggerRule(1, Timing.BEFORE, DmlEvent.UPDATE, 2, mask_of([2]), 0, may_abort=True),
        ],
    )
    pre = check_workload(g)
    assert pre.expanded_sc_cycle is True
    assert pre.rollback_safe is False
    safe_g, cert = synthesize_chop(g)
    assert cert.certified is True
    assert cert.coalesced_merges >= 1
    sq = oracle_verify_scgraph_sqlite(safe_g)
    assert sq.passed is True


def test_selfish_containment_and_sqlite_oracle() -> None:
    q1 = CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,))))
    q2 = CQ((0,), (Atom(0, (0, 1)), Atom(2, (1,))))
    dep = [InclusionDep(1, 2, (0,))]

    pos = check_containment(q1, q2, sigma=dep)
    assert pos.contained is True and pos.z3_confirmed is True
    assert oracle_verify_containment_sqlite(q1, q2, sigma=dep).contained is True

    neg = check_containment(q1, q2, sigma=[])
    assert neg.contained is False and neg.countermodel is not None
    assert oracle_verify_containment_sqlite(q1, q2, sigma=[]).contained is False


def test_movers_and_sqlite_oracle() -> None:
    ok_res = check_movers(
        [
            TxPiece(0, 0, 0, mask_of([0]), mask_of([1]), mover=MoverClass.RIGHT),
            TxPiece(1, 0, 1, mask_of([5]), mask_of([5]), mover=MoverClass.NON_MOVER),
            TxPiece(2, 1, 0, mask_of([2]), mask_of([3]), mover=MoverClass.LEFT),
        ]
    )
    assert ok_res.linearizable is True
    assert oracle_verify_mover_sqlite("gv_16_ch5_valid_disjoint_movers", 1).commutes is True

    bad_res = check_movers(
        [
            TxPiece(0, 0, 0, mask_of([0]), mask_of([1]), mover=MoverClass.RIGHT),
            TxPiece(1, 1, 0, 0, mask_of([0]), mover=MoverClass.NON_MOVER),
        ]
    )
    assert bad_res.linearizable is False
    sq_bad = oracle_verify_mover_sqlite("gv_17_bug5_nonmover_promotion", 1)
    assert sq_bad.commutes is False and sq_bad.val_order_ab == 1 and sq_bad.val_order_ba == 100
