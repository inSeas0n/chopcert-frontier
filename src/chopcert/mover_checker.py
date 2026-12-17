"""Induction-Reduction Contextual Lipton Mover Verifier (CH5, arXiv:2612.00280).

Checks:
- Pairwise footprint disjointness via compiled C++20/AVX-512F DLL
  (`cc_verify_rollback_and_movers_avx512`) and Pure-Python reference.
- Contextual Lipton mover phase validity (`R*; N; L*` per transaction) lifting
  piece-level reductions to linearizability across unbounded threads `K >= 1`.
- Independent Z3 commutation check refuting non-mover promotions (`BUG5` / `ATK-09`)
  and split check-then-act version guards (`ATK-10`).
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from typing import Any

import z3

from chopcert.ir import MoverClass, TxPiece
from chopcert.native_bridge import ChopCertNative, get_native


@dataclass(frozen=True)
class MoverCheckResult:
    linearizable: bool
    phase_order_valid: bool
    all_mover_pairs_disjoint: bool
    z3_commutation_valid: bool
    violating_pairs: list[tuple[int, int]]
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "linearizable": self.linearizable,
            "phase_order_valid": self.phase_order_valid,
            "all_mover_pairs_disjoint": self.all_mover_pairs_disjoint,
            "z3_commutation_valid": self.z3_commutation_valid,
            "violating_pairs": [list(p) for p in self.violating_pairs],
            "reason": self.reason,
        }


def footprints_disjoint(a: TxPiece, b: TxPiece) -> bool:
    """Exact bitmask mirror of Lean `ChopCert.FootprintsDisjoint`."""
    return (
        (a.write_mask & b.write_mask) == 0
        and (a.write_mask & b.read_mask) == 0
        and (b.write_mask & a.read_mask) == 0
    )


def _check_phase_order(pieces: list[TxPiece]) -> tuple[bool, str]:
    """Verify each transaction's pieces follow the Lipton reduction regex `R*; N?; L*`.

    - `BOTH` movers are valid in any phase.
    - `RIGHT` movers must precede any `NON_MOVER` or `LEFT` mover.
    - At most one `NON_MOVER` (atomic linearization point) per transaction.
    - `LEFT` movers must follow any `RIGHT` or `NON_MOVER` piece.
    """
    by_tx: dict[int, list[TxPiece]] = defaultdict(list)
    for p in pieces:
        by_tx[p.tx_id].append(p)

    for tx_id, grp in by_tx.items():
        grp_sorted = sorted(grp, key=lambda x: (x.piece_idx, x.id))
        # Phase 0 = accepting R/B, Phase 1 = seen N (accepting L/B), Phase 2 = seen L (accepting L/B)
        phase = 0
        for p in grp_sorted:
            if p.mover == MoverClass.BOTH:
                continue
            if p.mover == MoverClass.RIGHT:
                if phase > 0:
                    return False, f"tx {tx_id} piece {p.id}: RIGHT mover after NON_MOVER/LEFT"
            elif p.mover == MoverClass.NON_MOVER:
                if phase >= 1:
                    return (
                        False,
                        f"tx {tx_id} piece {p.id}: multiple NON_MOVERs or NON_MOVER after LEFT "
                        "(split check-then-act / non-atomic reduction)",
                    )
                phase = 1
            elif p.mover == MoverClass.LEFT:
                phase = 2
    return True, "All transactions match R*; N?; L* Lipton reduction phase order."


def _z3_check_footprint_commutation(
    a_read: int,
    a_write: int,
    b_read: int,
    b_write: int,
) -> bool:
    """Z3 bitvector verification that two footprint masks have zero W-W, W-R, or R-W overlap."""
    s = z3.Solver()
    ar = z3.BitVecVal(a_read, 64)
    aw = z3.BitVecVal(a_write, 64)
    br = z3.BitVecVal(b_read, 64)
    bw = z3.BitVecVal(b_write, 64)
    conflict = (aw & (br | bw)) | (bw & ar)
    s.add(conflict != 0)
    res = s.check()
    if res == z3.unknown:
        raise RuntimeError(f"Z3 returned unknown on CH5 mover check: {s.reason_unknown()}")
    # UNSAT means conflict == 0 (provably commutes for all stores).
    return res == z3.unsat


def check_movers(
    pieces: list[TxPiece],
    use_native: bool = True,
    native: ChopCertNative | None = None,
) -> MoverCheckResult:
    """Verify Induction-Reduction Lipton mover linearizability (CH5) across unbounded threads."""
    phase_ok, phase_msg = _check_phase_order(pieces)

    # Every declared RIGHT, LEFT, or BOTH mover must commute past EVERY concurrent
    # piece from any other transaction (contextual disjointness for unbounded threads K >= 1).
    pair_indices: list[tuple[int, int]] = []
    pair_masks: list[tuple[int, int, int, int]] = []
    for i, pi in enumerate(pieces):
        if pi.mover == MoverClass.NON_MOVER:
            continue
        for j, pj in enumerate(pieces):
            if i == j or pi.tx_id == pj.tx_id:
                continue
            pair_indices.append((pi.id, pj.id))
            pair_masks.append((pi.read_mask, pi.write_mask, pj.read_mask, pj.write_mask))

    if use_native:
        lib = native if native is not None else get_native()
        nat = lib.verify_rollback_and_movers(
            [p.piece_idx for p in pieces],
            [p.may_abort for p in pieces],
            pair_masks,
        )
        pair_disjoint = nat.pair_disjoint
        all_disj = nat.all_pairs_disjoint
    else:
        pair_disjoint = [((aw & (br | bw)) | (bw & ar)) == 0 for ar, aw, br, bw in pair_masks]
        all_disj = all(pair_disjoint)

    z3_all = True
    violating: list[tuple[int, int]] = []
    for (pid_a, pid_b), (ar, aw, br, bw), is_disj in zip(
        pair_indices, pair_masks, pair_disjoint, strict=True
    ):
        z3_ok = _z3_check_footprint_commutation(ar, aw, br, bw)
        if z3_ok != is_disj:
            raise RuntimeError(f"CH5 native/Z3 parity mismatch on pair ({pid_a}, {pid_b})")
        if not is_disj:
            z3_all = False
            violating.append((pid_a, pid_b))

    linearizable = phase_ok and all_disj and z3_all
    if linearizable:
        reason = "Certified CH5: R*; N?; L* phase valid and all movers commute across unbounded K."
    elif not phase_ok:
        reason = f"CH5 rejected (phase violation): {phase_msg}"
    else:
        reason = f"CH5 rejected (mover conflict on {len(violating)} pair(s)): {violating[:4]}"

    return MoverCheckResult(
        linearizable=linearizable,
        phase_order_valid=phase_ok,
        all_mover_pairs_disjoint=all_disj,
        z3_commutation_valid=z3_all,
        violating_pairs=violating,
        reason=reason,
    )
