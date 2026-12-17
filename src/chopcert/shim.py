"""Drop-in public Python shim API for ChopCert v1.0.0."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from chopcert.finechop import check_workload, synthesize_chop
from chopcert.ir import (
    CQ,
    ChopCertificate,
    InclusionDep,
    MoverClass,
    SCGraph,
    TxPiece,
    mask_of,
)
from chopcert.lean_emitter import emit_lean_certificate
from chopcert.mover_checker import MoverCheckResult, check_movers
from chopcert.selfish_containment import ContainmentResult, check_containment
from chopcert.sqlite_parser import ParsedSQLiteSchema, inspect_sqlite_readonly
from chopcert.verify import CertVerificationResult, verify_certificate, verify_golden_vectors


def audit_sqlite_schema(
    db_path: Path | str,
    use_native: bool = True,
) -> dict[str, Any]:
    """Strictly read-only (`?mode=ro&immutable=1`, 0 writes) SQLite trigger & chop audit.

    Extracts all tables and triggers, checks CH3 trigger-cascade DAG termination,
    synthesizes a certified batched-ingestion chopped transaction plan respecting
    CH1 (SC-acyclicity) and CH2 (Rollback-First-Piece for `RAISE(ABORT)` triggers),
    and returns a structured audit report + tamper-evident certificate.
    """
    schema: ParsedSQLiteSchema = inspect_sqlite_readonly(db_path)

    # Synthesize a realistic 2-transaction batched-ingestion workload exercising every
    # trigger-target table in the schema plus a concurrent reader/writer on derived tables.
    pieces: list[TxPiece] = []
    if schema.triggers:
        abort_tables = sorted({t.src_table for t in schema.triggers if t.may_abort})
        sync_sources = sorted({t.src_table for t in schema.triggers if not t.may_abort})
        sync_targets = sorted(
            {
                bit
                for t in schema.triggers
                if not t.may_abort
                for bit in range(64)
                if (t.write_mask & (1 << bit)) and bit != t.src_table
            }
        )
        other_tables = [
            i
            for i in range(len(schema.tables))
            if i not in set(abort_tables) | set(sync_sources) | set(sync_targets)
        ]

        pid = 0
        pidx0 = 0
        # Tx 0: Batched ingestion transaction touching sync sources, auxiliary metadata,
        # and (if present) immutable/abort-guarded tables.
        for tbl in sync_sources[:2]:
            pieces.append(
                TxPiece(
                    id=pid,
                    tx_id=0,
                    piece_idx=pidx0,
                    read_mask=mask_of([tbl]),
                    write_mask=mask_of([tbl]),
                    may_abort=False,
                    mover=MoverClass.NON_MOVER,
                )
            )
            pid += 1
            pidx0 += 1
        if other_tables:
            meta_tbl = other_tables[0]
            pieces.append(
                TxPiece(
                    id=pid,
                    tx_id=0,
                    piece_idx=pidx0,
                    read_mask=mask_of([meta_tbl]),
                    write_mask=mask_of([meta_tbl]),
                    may_abort=False,
                    mover=MoverClass.NON_MOVER,
                )
            )
            pid += 1
            pidx0 += 1
        for tbl in abort_tables[:1]:
            pieces.append(
                TxPiece(
                    id=pid,
                    tx_id=0,
                    piece_idx=pidx0,
                    read_mask=mask_of([tbl]),
                    write_mask=mask_of([tbl]),
                    may_abort=False,
                    mover=MoverClass.NON_MOVER,
                )
            )
            pid += 1
            pidx0 += 1

        # Tx 1: Concurrent reader/updater querying derived FTS/sync target + shared metadata.
        pidx1 = 0
        if sync_targets:
            pieces.append(
                TxPiece(
                    id=pid,
                    tx_id=1,
                    piece_idx=pidx1,
                    read_mask=mask_of([sync_targets[0]]),
                    write_mask=0,
                    may_abort=False,
                    mover=MoverClass.NON_MOVER,
                )
            )
            pid += 1
            pidx1 += 1
        if other_tables:
            meta_tbl = other_tables[0]
            pieces.append(
                TxPiece(
                    id=pid,
                    tx_id=1,
                    piece_idx=pidx1,
                    read_mask=mask_of([meta_tbl]),
                    write_mask=mask_of([meta_tbl]),
                    may_abort=False,
                    mover=MoverClass.NON_MOVER,
                )
            )
    else:
        # Trigger-free WAL store: 2 concurrent transactions on first tables.
        t0 = 0
        t1 = 1 if len(schema.tables) > 1 else 0
        pieces = [
            TxPiece(id=0, tx_id=0, piece_idx=0, read_mask=mask_of([t0]), write_mask=mask_of([t0])),
            TxPiece(id=1, tx_id=0, piece_idx=1, read_mask=mask_of([t1]), write_mask=mask_of([t1])),
            TxPiece(id=2, tx_id=1, piece_idx=0, read_mask=mask_of([t1]), write_mask=0),
        ]

    raw_graph = SCGraph(
        pieces=pieces,
        triggers=schema.triggers,
        table_names={v: k for k, v in schema.table_to_id.items()},
    )
    pre_check = check_workload(raw_graph, use_native=use_native)
    safe_graph, cert = synthesize_chop(raw_graph, use_native=use_native)
    cert_check = verify_certificate(cert, use_native=use_native)

    return {
        "database": schema.source,
        "readonly_mode": "mode=ro&immutable=1",
        "table_count": len(schema.tables),
        "trigger_count": len(schema.triggers),
        "trigger_names": [t.name for t in schema.triggers],
        "abort_triggers": [t.name for t in schema.triggers if t.may_abort],
        "pre_chop_naive_sc_cycle": pre_check.naive_sc_cycle,
        "pre_chop_expanded_sc_cycle": pre_check.expanded_sc_cycle,
        "pre_chop_rollback_safe": pre_check.rollback_safe,
        "trigger_dag_acyclic": cert.trigger_dag_acyclic,
        "synthesized_piece_count": len(safe_graph.pieces),
        "coalesced_merges": cert.coalesced_merges,
        "certified": cert.certified and cert_check.valid,
        "certificate_sha256": cert.sha256,
        "certificate": cert.to_dict(),
    }


def verify_cert(
    cert: ChopCertificate | dict[str, Any],
    use_native: bool = True,
) -> CertVerificationResult:
    """Drop-in certificate verifier wrapper."""
    return verify_certificate(cert, use_native=use_native)


__all__ = [
    "CQ",
    "ChopCertificate",
    "CertVerificationResult",
    "ContainmentResult",
    "InclusionDep",
    "MoverCheckResult",
    "SCGraph",
    "audit_sqlite_schema",
    "check_containment",
    "check_movers",
    "emit_lean_certificate",
    "synthesize_chop",
    "verify_cert",
    "verify_golden_vectors",
]
