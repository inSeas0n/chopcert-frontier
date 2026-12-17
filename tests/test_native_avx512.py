"""C++20/AVX-512F native DLL unit and differential parity tests."""

from __future__ import annotations

import hashlib
import random
import sys

from chopcert.finechop import check_workload, detect_sc_cycle_python, expand_triggers_python
from chopcert.ir import DmlEvent, SCGraph, Timing, TriggerRule, TxPiece, mask_of
from chopcert.native_bridge import get_native


def test_native_abi_and_sha256_nist_vectors() -> None:
    lib = get_native()
    assert lib.abi_version == 100
    if sys.platform == "win32":
        assert lib.has_avx512f is True
    else:
        assert isinstance(lib.has_avx512f, bool)
    for msg in [b"", b"abc", b"a" * 55, b"a" * 56, b"a" * 64, b"chopcert-v1.0.0" * 17]:
        assert lib.sha256_canonical(msg) == hashlib.sha256(msg).hexdigest()


def test_native_expand_triggers_simd_batch_parity() -> None:
    lib = get_native()
    # 20 pieces exercises >= 2 full 8-wide AVX-512F lanes + 4-lane scalar tail.
    pieces = [
        TxPiece(i, i // 2, i % 2, mask_of([i % 16]), mask_of([i % 16]), may_abort=(i == 0))
        for i in range(20)
    ]
    triggers = [
        TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([20])),
        TriggerRule(1, Timing.AFTER, DmlEvent.INSERT, 20, mask_of([20]), mask_of([21])),
        TriggerRule(2, Timing.BEFORE, DmlEvent.UPDATE, 5, mask_of([5]), 0, may_abort=True),
    ]
    nat = lib.expand_triggers_dag(pieces, triggers)
    py_exp, py_ranks, py_dag = expand_triggers_python(pieces, triggers)
    assert nat.dag_acyclic == py_dag is True
    assert nat.trigger_ranks == py_ranks
    assert nat.read_masks == [p.read_mask for p in py_exp]
    assert nat.write_masks == [p.write_mask for p in py_exp]
    assert nat.may_abort == [p.may_abort for p in py_exp]


def test_native_sc_cycle_multi_word_parity() -> None:
    lib = get_native()
    # 130 pieces spans > 2 x 64-bit bitset words (exercising multi-word ZMM bitmatrix ops).
    pieces = [TxPiece(i, i // 2, i % 2, mask_of([i % 30]), mask_of([i % 30])) for i in range(130)]
    nat_cyc, wit = lib.detect_sc_cycle(
        [p.id for p in pieces],
        [p.tx_id for p in pieces],
        [p.read_mask for p in pieces],
        [p.write_mask for p in pieces],
    )
    py_cyc, _ = detect_sc_cycle_python(pieces)
    assert nat_cyc == py_cyc is True
    assert len(wit) >= 2


def test_native_rollback_and_movers_simd_batch() -> None:
    lib = get_native()
    # 20 pieces (>= 16-lane AVX-512F path) + 12 pairs (>= 8-lane AVX-512F path).
    piece_idx = [0 if i % 3 == 0 else 1 for i in range(20)]
    may_abort = [i == 17 for i in range(20)]  # piece 17 has piece_idx=1 -> violation!
    pairs = [
        (mask_of([0]), mask_of([1]), mask_of([2]), mask_of([3]))
        if k != 9
        else (mask_of([0]), mask_of([1]), mask_of([1]), mask_of([4]))
        for k in range(12)
    ]
    res = lib.verify_rollback_and_movers(piece_idx, may_abort, pairs)
    assert res.rollback_safe is False
    assert res.first_abort_violation == 17
    assert res.all_pairs_disjoint is False
    assert res.pair_disjoint == [k != 9 for k in range(12)]


def test_native_vs_python_randomized_40_trials_parity() -> None:
    lib = get_native()
    rng = random.Random(20261216)
    for trial in range(40):
        n_tx = rng.randint(2, 8)
        pieces: list[TxPiece] = []
        pid = 0
        for tx in range(n_tx):
            for idx in range(rng.randint(1, 3)):
                r_tables = rng.sample(range(12), rng.randint(0, 2))
                w_tables = rng.sample(range(12), rng.randint(0, 2))
                pieces.append(
                    TxPiece(
                        id=pid,
                        tx_id=tx,
                        piece_idx=idx,
                        read_mask=mask_of(r_tables),
                        write_mask=mask_of(w_tables),
                        may_abort=(rng.random() < 0.1),
                    )
                )
                pid += 1
        triggers = [
            TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1])),
            TriggerRule(1, Timing.AFTER, DmlEvent.UPDATE, 1, mask_of([1]), mask_of([2])),
        ]
        g = SCGraph(pieces=pieces, triggers=triggers)
        nat = check_workload(g, use_native=True, native=lib)
        py = check_workload(g, use_native=False)
        assert nat.naive_sc_cycle == py.naive_sc_cycle, f"trial {trial}"
        assert nat.expanded_sc_cycle == py.expanded_sc_cycle, f"trial {trial}"
        assert nat.rollback_safe == py.rollback_safe, f"trial {trial}"
        assert nat.trigger_dag_acyclic == py.trigger_dag_acyclic, f"trial {trial}"
        assert [p.read_mask for p in nat.expanded_pieces] == [
            p.read_mask for p in py.expanded_pieces
        ]
        assert [p.write_mask for p in nat.expanded_pieces] == [
            p.write_mask for p in py.expanded_pieces
        ]
        assert [p.may_abort for p in nat.expanded_pieces] == [
            p.may_abort for p in py.expanded_pieces
        ]
