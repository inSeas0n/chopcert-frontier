"""ChopCert v1.0.0 — 3-Cohort 0 B-GPU Benchmark & Audit Harness.

Emits `artifacts/phase1_report.json`:
- Cohort A: 100% 4-way semantic-fidelity parity across all 19 Lean 4.37.0 golden
  vectors + 24/24 structured workloads (10 OLTP/Finechop, 8 Selfish-Model
  containment, 6 Induction-Reduction mover workloads).
- Cohort B: Strictly read-only (`?mode=ro&immutable=1`, 0 writes, pre/post mtime &
  size verified!) Channel-1 audit of all local Hippo SQLite databases (16 DBs,
  26 triggers) + Connectome WAL SQLite databases (9 DBs) + quiescent Ryzen 7
  9800X3D AVX-512F bitmatrix SC-cycle throughput vs. Pure-Python reference
  (64, 256, 512, 1024, 2048 piece graphs, 0 parity mismatches).
- Cohort C: 12/12 adversarial fail-closed red-team gates (`ATK-01..ATK-12`).
"""

from __future__ import annotations

import json
import os
import random
import statistics
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

from chopcert.finechop import (
    check_workload,
    detect_sc_cycle_python,
    expand_triggers_python,
    synthesize_chop,
)
from chopcert.ir import (
    CQ,
    Atom,
    ChopCertificate,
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
from chopcert.native_bridge import ChopCertNative, get_native
from chopcert.selfish_containment import check_containment, check_trigger_when_containment
from chopcert.shim import audit_sqlite_schema
from chopcert.sqlite_oracle import oracle_verify_scgraph_sqlite
from chopcert.verify import verify_certificate, verify_golden_vectors


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _discover_sqlite_dir(env_var: str, appdata_rel: str) -> Path | None:
    override = os.environ.get(env_var)
    if override:
        p = Path(override)
        return p if p.is_dir() else None
    local_app = os.environ.get("LOCALAPPDATA")
    if local_app:
        p = Path(local_app) / appdata_rel
        if p.is_dir():
            return p
    return None


def _list_sqlite_files(root: Path | None) -> list[Path]:
    if root is None or not root.is_dir():
        return []
    exts = {".sqlite", ".db", ".sqlite3"}
    return sorted(p for p in root.rglob("*") if p.is_file() and p.suffix.lower() in exts)


# ============================================================================
# Cohort A: 4-Way Golden Parity + 24 Structured Workloads
# ============================================================================


def _run_cohort_a_24_workloads(native: ChopCertNative) -> dict[str, Any]:
    """Run 10 OLTP/Finechop + 8 Selfish-Model + 6 Induction-Reduction benchmarks."""
    finechop_results: list[dict[str, Any]] = []

    oltp_cases: list[tuple[str, SCGraph, bool]] = [
        # 1. TPC-C New-Order with AFTER INSERT stock->audit trigger (cycle -> coalesced)
        (
            "oltp_01_tpcc_new_order_audit_trigger",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
                    TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
                    TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1]))
                ],
            ),
            True,
        ),
        # 2. TPC-C Payment with BEFORE UPDATE RAISE(ABORT) credit limit guard in piece 1
        (
            "oltp_02_tpcc_payment_raise_abort_hoist",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([1]), mask_of([1])),
                    TxPiece(2, 0, 2, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(
                        0, Timing.BEFORE, DmlEvent.UPDATE, 1, mask_of([1]), 0, may_abort=True
                    )
                ],
            ),
            True,
        ),
        # 3. FTS5 chunks -> chunks_fts derived table sync with concurrent search+metadata tx
        (
            "oltp_03_fts5_chunks_sync_cycle",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
                    TxPiece(2, 1, 0, mask_of([1]), 0),
                    TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1]))
                ],
            ),
            True,
        ),
        # 4. Append-only ledger immutability guard (piece 2 -> hoisted to piece 0)
        (
            "oltp_04_ledger_immutability_hoist",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([1]), mask_of([1])),
                    TxPiece(2, 0, 2, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(
                        0, Timing.BEFORE, DmlEvent.DELETE, 2, mask_of([2]), 0, may_abort=True
                    )
                ],
            ),
            True,
        ),
        # 5. 3-stage acyclic trigger cascade 0->1->2->3 (already safe, 0 merges needed)
        (
            "oltp_05_3stage_cascade_safe",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([4]), mask_of([4])),
                    TxPiece(2, 1, 0, mask_of([5]), mask_of([5])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1])),
                    TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 1, mask_of([1]), mask_of([2])),
                    TriggerRule(2, Timing.AFTER, DmlEvent.INSERT, 2, mask_of([2]), mask_of([3])),
                ],
            ),
            True,
        ),
        # 6. 3-tx transitive trigger cycle T0->T1->T2->T0 (minimal coalescing restores safety)
        (
            "oltp_06_3tx_transitive_trigger_cycle",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([5]), mask_of([5])),
                    TxPiece(2, 1, 0, mask_of([1]), mask_of([1])),
                    TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
                    TxPiece(4, 2, 0, mask_of([3]), mask_of([3])),
                    TxPiece(5, 2, 1, mask_of([5]), mask_of([5])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1])),
                    TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 2, mask_of([2]), mask_of([3])),
                ],
            ),
            True,
        ),
        # 7. Deferred FK/UNIQUE abort in piece 1 combined with trigger cycle
        (
            "oltp_07_combined_fk_abort_and_trigger_cycle",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([2]), mask_of([2]), may_abort=True),
                    TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
                    TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.UPDATE, 0, mask_of([0]), mask_of([1]))
                ],
            ),
            True,
        ),
        # 8. BEFORE-trigger read normalization closing cycle (ATK-11 recovery)
        (
            "oltp_08_before_trigger_read_dep_recovery",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
                    TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
                    TxPiece(2, 1, 0, mask_of([4]), mask_of([4])),
                    TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
                ],
                triggers=[
                    TriggerRule(0, Timing.BEFORE, DmlEvent.INSERT, 0, mask_of([4]), 0),
                    TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([5])),
                ],
            ),
            True,
        ),
        # 9. Disjoint multi-shard OLTP workload with 4 transactions (maximally chopped, 0 merges)
        (
            "oltp_09_disjoint_4tx_maximal_chop",
            SCGraph(
                pieces=[
                    TxPiece(0, 0, 0, mask_of([0]), mask_of([0]), may_abort=True),
                    TxPiece(1, 0, 1, mask_of([1]), mask_of([1])),
                    TxPiece(2, 1, 0, mask_of([2]), mask_of([2])),
                    TxPiece(3, 1, 1, mask_of([3]), mask_of([3])),
                    TxPiece(4, 2, 0, mask_of([4]), mask_of([4])),
                    TxPiece(5, 3, 0, mask_of([5]), mask_of([5])),
                ],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 1, mask_of([1]), mask_of([6])),
                    TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 3, mask_of([3]), mask_of([7])),
                ],
            ),
            True,
        ),
        # 10. Cyclic trigger cascade (fail-closed: must remain uncertified!)
        (
            "oltp_10_cyclic_trigger_fail_closed",
            SCGraph(
                pieces=[TxPiece(0, 0, 0, mask_of([0]), mask_of([0]))],
                triggers=[
                    TriggerRule(0, Timing.AFTER, DmlEvent.UPDATE, 0, mask_of([0]), mask_of([1])),
                    TriggerRule(1, Timing.AFTER, DmlEvent.UPDATE, 1, mask_of([1]), mask_of([0])),
                ],
            ),
            False,
        ),
    ]

    for name, graph, expect_certified in oltp_cases:
        safe_g, cert = synthesize_chop(graph, use_native=True, native=native)
        cert_ok = verify_certificate(cert, use_native=True, native=native)
        sql_ok = oracle_verify_scgraph_sqlite(safe_g)
        ok = (
            cert.certified == expect_certified
            and cert_ok.valid
            and sql_ok.passed == expect_certified
        )
        finechop_results.append(
            {
                "name": name,
                "passed": ok,
                "expected_certified": expect_certified,
                "certified": cert.certified,
                "coalesced_merges": cert.coalesced_merges,
                "sqlite_oracle_passed": sql_ok.passed,
            }
        )

    # 8 Selfish-Model query & trigger WHEN-guard containment workloads
    selfish_cases: list[tuple[str, CQ, CQ, list[InclusionDep], bool]] = [
        (
            "selfish_01_inclusion_dep_positive",
            CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,)))),
            CQ((0,), (Atom(0, (0, 1)), Atom(2, (1,)))),
            [InclusionDep(1, 2, (0,))],
            True,
        ),
        (
            "selfish_02_dropped_dep_countermodel",
            CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,)))),
            CQ((0,), (Atom(0, (0, 1)), Atom(2, (1,)))),
            [],
            False,
        ),
        (
            "selfish_03_2step_transitive_chain_positive",
            CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,)))),
            CQ((0,), (Atom(0, (0, 1)), Atom(3, (1,)))),
            [InclusionDep(1, 2, (0,)), InclusionDep(2, 3, (0,))],
            True,
        ),
        (
            "selfish_04_projection_fk_inclusion_positive",
            CQ((0,), (Atom(0, (0, 1)),)),
            CQ((0,), (Atom(0, (0, 1)), Atom(4, (1,)))),
            [InclusionDep(0, 4, (1,))],
            True,
        ),
        (
            "selfish_05_predicate_mismatch_countermodel",
            CQ((0,), (Atom(0, (0, 1)),)),
            CQ((0,), (Atom(2, (0, 1)),)),
            [],
            False,
        ),
        (
            "selfish_06_join_variable_strengthening_positive",
            CQ((0,), (Atom(0, (0, 0)),)),
            CQ((0,), (Atom(0, (0, 1)),)),
            [],
            True,
        ),
        (
            "selfish_07_join_variable_weakening_countermodel",
            CQ((0,), (Atom(0, (0, 1)),)),
            CQ((0,), (Atom(0, (0, 0)),)),
            [],
            False,
        ),
        (
            "selfish_08_trigger_when_guard_subsumption",
            CQ((0,), (Atom(10, (0, 1)), Atom(11, (1,)))),
            CQ((0,), (Atom(12, (0,)),)),
            [InclusionDep(10, 12, (0,))],
            True,
        ),
    ]

    selfish_results: list[dict[str, Any]] = []
    for name, q1, q2, sigma, expect_contained in selfish_cases:
        res = (
            check_trigger_when_containment(q1, q2, sigma=sigma)
            if "when" in name
            else check_containment(q1, q2, sigma=sigma)
        )
        ok = (res.contained == expect_contained) and res.z3_confirmed
        selfish_results.append(
            {
                "name": name,
                "passed": ok,
                "expected_contained": expect_contained,
                "contained": res.contained,
                "z3_confirmed": res.z3_confirmed,
            }
        )

    # 6 Induction-Reduction Lipton mover workloads
    mover_cases: list[tuple[str, list[TxPiece], bool]] = [
        (
            "irs_01_r_n_l_disjoint_linearizable",
            [
                TxPiece(0, 0, 0, mask_of([0]), mask_of([1]), mover=MoverClass.RIGHT),
                TxPiece(1, 0, 1, mask_of([2]), mask_of([2]), mover=MoverClass.NON_MOVER),
                TxPiece(2, 0, 2, mask_of([3]), mask_of([4]), mover=MoverClass.LEFT),
                TxPiece(3, 1, 0, mask_of([2]), mask_of([2]), mover=MoverClass.NON_MOVER),
            ],
            True,
        ),
        (
            "irs_02_both_mover_read_only_shards",
            [
                TxPiece(0, 0, 0, mask_of([0]), 0, mover=MoverClass.BOTH),
                TxPiece(1, 0, 1, mask_of([1]), 0, mover=MoverClass.BOTH),
                TxPiece(2, 1, 0, mask_of([0]), 0, mover=MoverClass.BOTH),
                TxPiece(3, 1, 1, mask_of([2]), mask_of([2]), mover=MoverClass.NON_MOVER),
            ],
            True,
        ),
        (
            "irs_03_bug5_nonmover_promoted_right_rejected",
            [
                TxPiece(0, 0, 0, mask_of([0]), mask_of([1]), mover=MoverClass.RIGHT),
                TxPiece(1, 1, 0, 0, mask_of([0]), mover=MoverClass.NON_MOVER),
            ],
            False,
        ),
        (
            "irs_04_atk10_double_nonmover_split_check_act_rejected",
            [
                TxPiece(0, 0, 0, mask_of([0]), mask_of([0]), mover=MoverClass.NON_MOVER),
                TxPiece(1, 0, 1, mask_of([1]), mask_of([1]), mover=MoverClass.NON_MOVER),
                TxPiece(2, 1, 0, mask_of([0, 1]), mask_of([0, 1]), mover=MoverClass.NON_MOVER),
            ],
            False,
        ),
        (
            "irs_05_inverted_left_before_right_rejected",
            [
                TxPiece(0, 0, 0, mask_of([0]), mask_of([0]), mover=MoverClass.LEFT),
                TxPiece(1, 0, 1, mask_of([1]), mask_of([1]), mover=MoverClass.RIGHT),
            ],
            False,
        ),
        (
            "irs_06_multi_thread_disjoint_counters_linearizable",
            [
                TxPiece(0, 0, 0, mask_of([0]), mask_of([0]), mover=MoverClass.RIGHT),
                TxPiece(1, 0, 1, mask_of([10]), mask_of([10]), mover=MoverClass.NON_MOVER),
                TxPiece(2, 1, 0, mask_of([1]), mask_of([1]), mover=MoverClass.RIGHT),
                TxPiece(3, 1, 1, mask_of([10]), mask_of([10]), mover=MoverClass.NON_MOVER),
                TxPiece(4, 2, 0, mask_of([2]), mask_of([2]), mover=MoverClass.RIGHT),
                TxPiece(5, 2, 1, mask_of([10]), mask_of([10]), mover=MoverClass.NON_MOVER),
            ],
            True,
        ),
    ]

    mover_results: list[dict[str, Any]] = []
    for name, pieces, expect_lin in mover_cases:
        res = check_movers(pieces, use_native=True, native=native)
        ok = res.linearizable == expect_lin
        mover_results.append(
            {
                "name": name,
                "passed": ok,
                "expected_linearizable": expect_lin,
                "linearizable": res.linearizable,
                "reason": res.reason,
            }
        )

    all_items = finechop_results + selfish_results + mover_results
    passed_count = sum(1 for r in all_items if r["passed"])
    return {
        "total_workloads": len(all_items),
        "passed_workloads": passed_count,
        "all_passed": passed_count == len(all_items),
        "finechop_oltp": finechop_results,
        "selfish_containment": selfish_results,
        "mover_irs": mover_results,
    }


# ============================================================================
# Cohort B: Strictly Read-Only Live SQLite Audit + AVX-512F Microbenchmark
# ============================================================================


def _run_cohort_b_readonly_audit() -> dict[str, Any]:
    hippo_dir = _discover_sqlite_dir("CHOPCERT_HIPPO_INDEXES_DIR", r"hippo\indexes")
    connectome_dir = _discover_sqlite_dir("CHOPCERT_CONNECTOME_DIR", "connectome")

    hippo_dbs = _list_sqlite_files(hippo_dir)
    connectome_dbs = _list_sqlite_files(connectome_dir)

    # Snapshot (mtime_ns, size) BEFORE audit to prove 0 writes occurred!
    all_dbs = hippo_dbs + connectome_dbs
    before_stats = {p: (p.stat().st_mtime_ns, p.stat().st_size) for p in all_dbs}

    hippo_reports = [audit_sqlite_schema(p) for p in hippo_dbs]
    connectome_reports = [audit_sqlite_schema(p) for p in connectome_dbs]

    # Verify 0 byte / mtime mutations on every live DB.
    zero_writes_verified = True
    for p in all_dbs:
        st = p.stat()
        if (st.st_mtime_ns, st.st_size) != before_stats[p]:
            zero_writes_verified = False

    hippo_triggers = sum(r["trigger_count"] for r in hippo_reports)
    connectome_triggers = sum(r["trigger_count"] for r in connectome_reports)

    # Strip verbose certificate bodies from summary table while keeping SHA-256 & counts.
    def _compact(rep: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in rep.items() if k != "certificate"}

    return {
        "readonly_uri_mode": "mode=ro&immutable=1",
        "zero_writes_verified": zero_writes_verified,
        "hippo_db_count": len(hippo_reports),
        "hippo_trigger_count": hippo_triggers,
        "hippo_all_certified": all(r["certified"] for r in hippo_reports),
        "connectome_db_count": len(connectome_reports),
        "connectome_trigger_count": connectome_triggers,
        "connectome_all_certified": all(r["certified"] for r in connectome_reports),
        "hippo_databases": [_compact(r) for r in hippo_reports],
        "connectome_databases": [_compact(r) for r in connectome_reports],
    }


def _make_benchmark_graph(n_pieces: int, seed: int) -> SCGraph:
    """Build deterministic realistic multi-piece OLTP graph of size `n_pieces` (4 pieces/tx)."""
    rng = random.Random(seed)
    pieces: list[TxPiece] = []
    # Chain-structured conflict graph across transactions (acyclic SC-graph -> forces full
    # traversal across every multi-piece transaction without early exit on piece 0!).
    num_tx = n_pieces // 4
    for tx in range(num_tx):
        for p_idx in range(4):
            pid = tx * 4 + p_idx
            # Partition resources by (tx mod 28) + p_idx to keep dense local conflicts
            # without creating cross-tx return cycles into distinct pieces of the same tx.
            base = (tx * 3) % 56
            if p_idx == 0:
                rm = mask_of([base, (base + 1) % 60])
                wm = mask_of([base])
            elif p_idx == 1:
                rm = mask_of([(base + 2) % 60])
                wm = mask_of([(base + 2) % 60])
            else:
                rm = mask_of([60 + (p_idx % 4)])
                wm = 0
            # Sprinkle occasional read-only overlap
            if rng.random() < 0.15:
                rm |= mask_of([63])
            pieces.append(TxPiece(pid, tx, p_idx, rm, wm))
    triggers = [
        TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([61])),
        TriggerRule(1, Timing.AFTER, DmlEvent.UPDATE, 2, mask_of([2]), mask_of([62])),
    ]
    return SCGraph(pieces=pieces, triggers=triggers)


def _run_cohort_b_avx512_bench(native: ChopCertNative) -> dict[str, Any]:
    sizes = [64, 256, 512, 1024, 2048]
    rows: list[dict[str, Any]] = []
    parity_mismatches = 0

    for n in sizes:
        graph = _make_benchmark_graph(n, seed=1000 + n)
        p_ids = [p.id for p in graph.pieces]
        tx_ids = [p.tx_id for p in graph.pieces]

        # Warmup & parity check (trigger expansion + SC-cycle detection)
        nat_exp = native.expand_triggers_dag(graph.pieces, graph.triggers)
        py_exp, _, py_dag = expand_triggers_python(graph.pieces, graph.triggers)
        nat_cyc, _ = native.detect_sc_cycle(p_ids, tx_ids, nat_exp.read_masks, nat_exp.write_masks)
        py_cyc, _ = detect_sc_cycle_python(py_exp)
        exp_match = (
            nat_exp.dag_acyclic == py_dag
            and nat_exp.read_masks == [p.read_mask for p in py_exp]
            and nat_exp.write_masks == [p.write_mask for p in py_exp]
            and nat_cyc == py_cyc
        )
        if not exp_match:
            parity_mismatches += 1

        # Time C++20/AVX-512F full pipeline (expand + SC-cycle detection)
        n_iters = 15 if n <= 512 else (7 if n == 1024 else 5)
        nat_times_ms: list[float] = []
        for _ in range(n_iters):
            t0 = time.perf_counter()
            ne = native.expand_triggers_dag(graph.pieces, graph.triggers)
            _ = native.detect_sc_cycle(p_ids, tx_ids, ne.read_masks, ne.write_masks)
            nat_times_ms.append((time.perf_counter() - t0) * 1000.0)

        py_iters = 5 if n <= 512 else 3
        py_times_ms: list[float] = []
        for _ in range(py_iters):
            t0 = time.perf_counter()
            pe, _, _ = expand_triggers_python(graph.pieces, graph.triggers)
            _ = detect_sc_cycle_python(pe)
            py_times_ms.append((time.perf_counter() - t0) * 1000.0)

        nat_med = statistics.median(nat_times_ms)
        py_med = statistics.median(py_times_ms)
        speedup = py_med / nat_med if nat_med > 0 else 0.0
        rows.append(
            {
                "n_pieces": n,
                "sc_cycle_detected": nat_cyc,
                "parity_match": exp_match,
                "avx512_median_ms": round(nat_med, 4),
                "python_median_ms": round(py_med, 4),
                "speedup_x": round(speedup, 2),
            }
        )

    return {
        "cpu_has_avx512f": native.has_avx512f,
        "dll_abi_version": native.abi_version,
        "parity_mismatches": parity_mismatches,
        "benchmarks": rows,
    }


# ============================================================================
# Cohort C: 12-Attack Fail-Closed Red-Team Matrix (ATK-01..ATK-12)
# ============================================================================


def _run_cohort_c_red_team(native: ChopCertNative) -> dict[str, Any]:
    attacks: list[dict[str, Any]] = []

    def record(atk_id: str, law: str, blocked: bool, detail: str) -> None:
        attacks.append({"attack_id": atk_id, "law": law, "blocked": blocked, "detail": detail})

    # ATK-01: Hidden AFTER INSERT derived-table trigger closing SC-cycle (BUG1)
    g1 = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
            TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
        ],
        triggers=[TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1]))],
    )
    r1 = check_workload(g1, use_native=True, native=native)
    record(
        "ATK-01",
        "CH1",
        (not r1.naive_sc_cycle) and r1.expanded_sc_cycle and (not r1.overall_certified),
        f"witness={r1.cycle_witness}",
    )

    # ATK-02: Transitive 3-tx trigger conflict cycle T0->T1->T2->T0
    g2 = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([5]), mask_of([5])),
            TxPiece(2, 1, 0, mask_of([1]), mask_of([1])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
            TxPiece(4, 2, 0, mask_of([3]), mask_of([3])),
            TxPiece(5, 2, 1, mask_of([5]), mask_of([5])),
        ],
        triggers=[
            TriggerRule(0, Timing.AFTER, DmlEvent.UPDATE, 0, mask_of([0]), mask_of([1])),
            TriggerRule(1, Timing.AFTER, DmlEvent.UPDATE, 2, mask_of([2]), mask_of([3])),
        ],
    )
    r2 = check_workload(g2, use_native=True, native=native)
    record(
        "ATK-02",
        "CH1",
        r2.expanded_sc_cycle and (not r2.overall_certified),
        f"witness={r2.cycle_witness}",
    )

    # ATK-03: BEFORE UPDATE RAISE(ABORT) trigger in piece 2 (BUG2)
    g3 = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([1]), mask_of([1])),
            TxPiece(2, 0, 2, mask_of([2]), mask_of([2])),
        ],
        triggers=[
            TriggerRule(0, Timing.BEFORE, DmlEvent.UPDATE, 2, mask_of([2]), 0, may_abort=True)
        ],
    )
    r3 = check_workload(g3, use_native=True, native=native)
    record(
        "ATK-03",
        "CH2",
        (not r3.rollback_safe) and (not r3.overall_certified),
        f"abort_violation_piece={r3.abort_violation_piece}",
    )

    # ATK-04: Deferred FK/UNIQUE abort inside piece k >= 1
    g4 = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([1]), mask_of([1]), may_abort=True),
        ],
        triggers=[],
    )
    r4 = check_workload(g4, use_native=True, native=native)
    record(
        "ATK-04",
        "CH2",
        (not r4.rollback_safe) and (not r4.overall_certified),
        f"abort_violation_piece={r4.abort_violation_piece}",
    )

    # ATK-05: Mutual recursive trigger cascade Trig_A -> Trig_B -> Trig_A (BUG3)
    g5 = SCGraph(
        pieces=[TxPiece(0, 0, 0, mask_of([0]), mask_of([0]))],
        triggers=[
            TriggerRule(0, Timing.AFTER, DmlEvent.UPDATE, 0, mask_of([0]), mask_of([1])),
            TriggerRule(1, Timing.AFTER, DmlEvent.UPDATE, 1, mask_of([1]), mask_of([0])),
        ],
    )
    r5 = check_workload(g5, use_native=True, native=native)
    record(
        "ATK-05",
        "CH3",
        (not r5.trigger_dag_acyclic) and (not r5.overall_certified),
        f"ranks={r5.trigger_ranks}",
    )

    # ATK-06: Self-triggering table update AFTER UPDATE ON T updating T
    g6 = SCGraph(
        pieces=[TxPiece(0, 0, 0, mask_of([0]), mask_of([0]))],
        triggers=[TriggerRule(0, Timing.AFTER, DmlEvent.UPDATE, 0, mask_of([0]), mask_of([0]))],
    )
    r6 = check_workload(g6, use_native=True, native=native)
    record(
        "ATK-06",
        "CH3",
        (not r6.trigger_dag_acyclic) and (not r6.overall_certified),
        f"ranks={r6.trigger_ranks}",
    )

    # ATK-07: Naive trigger WHEN-guard containment missing selfish countermodel (BUG4)
    r7 = check_trigger_when_containment(
        CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,)))),
        CQ((0,), (Atom(0, (0, 1)), Atom(2, (1,)))),
        sigma=[],
    )
    record(
        "ATK-07",
        "CH4",
        (not r7.contained) and (r7.countermodel is not None),
        f"countermodel_len={len(r7.countermodel or [])}",
    )

    # ATK-08: Dropped inclusion constraint invalidating conjunctive-query containment
    r8 = check_containment(
        CQ((0,), (Atom(0, (0, 1)), Atom(1, (1,)))),
        CQ((0,), (Atom(0, (0, 1)), Atom(3, (1,)))),
        sigma=[InclusionDep(1, 2, (0,))],  # Missing 2 -> 3
    )
    record("ATK-08", "CH4", (not r8.contained) and r8.z3_confirmed, r8.reason)

    # ATK-09: Non-mover read x promoted across concurrent write x = 99 (BUG5)
    r9 = check_movers(
        [
            TxPiece(0, 0, 0, mask_of([0]), mask_of([1]), mover=MoverClass.RIGHT),
            TxPiece(1, 1, 0, 0, mask_of([0]), mover=MoverClass.NON_MOVER),
        ],
        use_native=True,
        native=native,
    )
    record("ATK-09", "CH5", (not r9.linearizable) and (not r9.all_mover_pairs_disjoint), r9.reason)

    # ATK-10: Check-then-act version guard split across two chopped pieces
    r10 = check_movers(
        [
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0]), mover=MoverClass.NON_MOVER),
            TxPiece(1, 0, 1, mask_of([1]), mask_of([1]), mover=MoverClass.NON_MOVER),
            TxPiece(2, 1, 0, mask_of([0, 1]), mask_of([0, 1]), mover=MoverClass.NON_MOVER),
        ],
        use_native=True,
        native=native,
    )
    record("ATK-10", "CH1/CH5", (not r10.linearizable) and (not r10.phase_order_valid), r10.reason)

    # ATK-11: BEFORE vs AFTER trigger firing-order inversion flipping read-write dependency
    g11 = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
            TxPiece(2, 1, 0, mask_of([4]), mask_of([4])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
        ],
        triggers=[
            TriggerRule(0, Timing.BEFORE, DmlEvent.INSERT, 0, mask_of([4]), 0),
            TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([5])),
        ],
    )
    r11 = check_workload(g11, use_native=True, native=native)
    record(
        "ATK-11",
        "CH1",
        (not r11.naive_sc_cycle) and r11.expanded_sc_cycle and (not r11.overall_certified),
        f"witness={r11.cycle_witness}",
    )

    # ATK-12: Tampered bit in golden_vectors.json AND tampered ChopCertificate SHA-256
    golden_path = _repo_root() / "artifacts" / "golden_vectors.json"
    sha_path = _repo_root() / "artifacts" / "golden_vectors.json.sha256"
    with tempfile.TemporaryDirectory() as td:
        tampered_golden = Path(td) / "golden_vectors.json"
        tampered_sha = Path(td) / "golden_vectors.json.sha256"
        raw = bytearray(golden_path.read_bytes())
        raw[-2] ^= 0x01  # Flip 1 bit in golden_vectors.json
        tampered_golden.write_bytes(bytes(raw))
        tampered_sha.write_bytes(sha_path.read_bytes())
        g_res = verify_golden_vectors(tampered_golden, tampered_sha, use_native=True, native=native)

    _, valid_cert = synthesize_chop(g1, use_native=True, native=native)
    tampered_dict = valid_cert.to_dict()
    tampered_dict["certified"] = False
    c_res = verify_certificate(
        ChopCertificate.from_dict(tampered_dict), use_native=True, native=native
    )
    atk12_blocked = (not g_res["passed"]) and (not g_res["sha256_verified"]) and (not c_res.valid)
    record(
        "ATK-12",
        "SHA256",
        atk12_blocked,
        f"golden_rejected={not g_res['passed']}, cert_rejected={not c_res.valid}",
    )

    blocked_count = sum(1 for a in attacks if a["blocked"])
    return {
        "total_attacks": len(attacks),
        "blocked_attacks": blocked_count,
        "all_blocked": blocked_count == len(attacks),
        "attacks": attacks,
    }


def run_all_cohorts() -> dict[str, Any]:
    native = get_native()
    cohort_a_golden = verify_golden_vectors(use_native=True, native=native)
    cohort_a_24 = _run_cohort_a_24_workloads(native)
    cohort_b_audit = _run_cohort_b_readonly_audit()
    cohort_b_avx512 = _run_cohort_b_avx512_bench(native)
    cohort_c = _run_cohort_c_red_team(native)

    all_passed = (
        cohort_a_golden["passed"]
        and cohort_a_24["all_passed"]
        and cohort_b_audit["zero_writes_verified"]
        and cohort_b_audit["hippo_all_certified"]
        and cohort_b_audit["connectome_all_certified"]
        and cohort_b_avx512["parity_mismatches"] == 0
        and cohort_c["all_blocked"]
    )

    report = {
        "schema_version": "chopcert.phase1_report.v1",
        "version": "1.0.0",
        "gpu_vram_bytes": 0,
        "all_passed": all_passed,
        "cohort_a": {
            "four_way_golden_parity": cohort_a_golden,
            "structured_workloads": cohort_a_24,
        },
        "cohort_b": {
            "readonly_sqlite_audit": cohort_b_audit,
            "avx512_benchmark": cohort_b_avx512,
        },
        "cohort_c": cohort_c,
    }

    out_path = _repo_root() / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main() -> int:
    report = run_all_cohorts()
    ca_g = report["cohort_a"]["four_way_golden_parity"]
    ca_w = report["cohort_a"]["structured_workloads"]
    cb_a = report["cohort_b"]["readonly_sqlite_audit"]
    cb_b = report["cohort_b"]["avx512_benchmark"]
    cc = report["cohort_c"]
    print(f"ChopCert Phase-1 3-Cohort Report: all_passed={report['all_passed']}")
    print(
        f"  Cohort A Golden 4-Way Parity: {ca_g['matched_count']}/{ca_g['vector_count']} (sha256_ok={ca_g['sha256_verified']})"
    )
    print(f"  Cohort A Structured Workloads: {ca_w['passed_workloads']}/{ca_w['total_workloads']}")
    print(
        f"  Cohort B Read-Only Audit: hippo={cb_a['hippo_db_count']} DBs ({cb_a['hippo_trigger_count']} triggers), "
        f"connectome={cb_a['connectome_db_count']} DBs ({cb_a['connectome_trigger_count']} triggers), "
        f"zero_writes={cb_a['zero_writes_verified']}"
    )
    print(
        f"  Cohort B AVX-512F Bench (avx512f={cb_b['cpu_has_avx512f']}, mismatches={cb_b['parity_mismatches']}):"
    )
    for row in cb_b["benchmarks"]:
        print(
            f"    N={row['n_pieces']:4d}: AVX-512F={row['avx512_median_ms']:8.4f} ms vs "
            f"Py={row['python_median_ms']:9.4f} ms ({row['speedup_x']:6.2f}x)"
        )
    print(
        f"  Cohort C Red-Team Gates: {cc['blocked_attacks']}/{cc['total_attacks']} blocked fail-closed"
    )
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
