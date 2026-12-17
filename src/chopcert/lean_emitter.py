"""Per-certificate Pure-Init Lean 4.37.0 proof emitter."""

from __future__ import annotations

import re

from chopcert.ir import ChopCertificate, SCGraph, tables_of_mask


def _lean_nat_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _lean_timing(timing: str) -> str:
    return "Timing.before" if timing == "before" else "Timing.after"


def _lean_event(ev: str) -> str:
    if ev == "insert":
        return "DmlEvent.insert"
    if ev == "update":
        return "DmlEvent.update"
    return "DmlEvent.delete"


def _lean_mover(mv: str) -> str:
    mapping = {
        "both": "MoverClass.both",
        "right": "MoverClass.right",
        "left": "MoverClass.left",
        "non_mover": "MoverClass.nonMover",
    }
    return mapping.get(mv, "MoverClass.nonMover")


def _safe_ident(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not cleaned or not (cleaned[0].isalpha() or cleaned[0] == "_"):
        cleaned = "cert_" + cleaned
    return cleaned


def emit_lean_certificate(
    cert: ChopCertificate,
    cert_name: str = "ChopCertWitness",
) -> str:
    """Emit a self-contained Pure-Init Lean 4.37.0 module verifying `cert` via `ChopCert`."""
    ident = _safe_ident(cert_name)
    graph = SCGraph.from_dict(cert.workload)

    piece_lines: list[str] = []
    for p in graph.pieces:
        r_list = _lean_nat_list(tables_of_mask(p.read_mask))
        w_list = _lean_nat_list(tables_of_mask(p.write_mask))
        ma = "true" if p.may_abort else "false"
        piece_lines.append(
            f"      {{ id := {p.id}, txId := {p.tx_id}, pieceIdx := {p.piece_idx}, "
            f"readSet := {r_list}, writeSet := {w_list}, "
            f"mayAbort := {ma}, mover := {_lean_mover(str(p.mover))} }}"
        )

    trig_lines: list[str] = []
    for t in graph.triggers:
        r_list = _lean_nat_list(tables_of_mask(t.read_mask))
        w_list = _lean_nat_list(tables_of_mask(t.write_mask))
        ma = "true" if t.may_abort else "false"
        trig_lines.append(
            f"      {{ id := {t.id}, timing := {_lean_timing(str(t.timing))}, "
            f"event := {_lean_event(str(t.event))}, srcTable := {t.src_table}, "
            f"readSet := {r_list}, writeSet := {w_list}, mayAbort := {ma} }}"
        )

    pieces_block = "\n      , ".join(piece_lines) if piece_lines else ""
    trigs_block = "\n      , ".join(trig_lines) if trig_lines else ""
    exp_cyc_str = "true" if cert.expanded_sc_cycle else "false"
    rb_safe_str = "true" if cert.rollback_safe else "false"

    rank_arms: list[str] = []
    for idx, r in enumerate(cert.trigger_ranks):
        rank_arms.append(f"  | {idx} => {max(r, 0)}")
    rank_arms.append("  | _ => 0")
    rank_fn = "\n".join(rank_arms)

    dag_thm = ""
    if cert.trigger_dag_acyclic:
        dag_thm = (
            f"\ndef {ident}_rank : Nat → Nat\n{rank_fn}\n\n"
            f"theorem {ident}_ch3_dag_rank :\n"
            f"    checkStrictRankBool (triggerCascadeEdges {ident}_graph.triggers) {ident}_rank = true := by\n"
            f"  decide\n"
        )

    return (
        "import ChopCert\n\n"
        f"/-! Auto-emitted Pure-Init Lean 4.37.0 certificate `{ident}` (sha256={cert.sha256}). -/\n\n"
        f"namespace ChopCert.Emitted.{ident}\n\n"
        "open ChopCert\n\n"
        f"def {ident}_graph : SCGraph :=\n"
        "  { pieces :=\n"
        f"      [ {pieces_block}\n"
        "      ]\n"
        "    triggers :=\n"
        f"      [ {trigs_block}\n"
        "      ] }\n\n"
        f"theorem {ident}_ch1_sc_cycle_verdict :\n"
        f"    hasExpandedSCCycleBool {ident}_graph = {exp_cyc_str} := by\n"
        "  decide\n\n"
        f"theorem {ident}_ch2_rollback_verdict :\n"
        f"    isExpandedRollbackSafeBool {ident}_graph = {rb_safe_str} := by\n"
        "  decide\n"
        f"{dag_thm}\n"
        f"end ChopCert.Emitted.{ident}\n"
    )
