"""Trigger-Aware-Finechop maximal safe chopping & minimal coalescing synthesizer.

Implements:
- Pure-Python reference `expand_triggers_python` & `detect_sc_cycle_python`
  (100% bit-exact mirror of Lean 4.37.0 `ChopCert.*` and C++20/AVX-512F DLL).
- `check_workload`: evaluates CH1 (SC-acyclicity), CH2 (Rollback-First-Piece),
  and CH3 (Trigger-Cascade DAG strict rank) via C++20/AVX-512F or Pure-Python.
- `synthesize_chop`: Trigger-Aware-Finechop maximal safe chopping & minimal
  coalescing synthesizer producing a tamper-evident `ChopCertificate`.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass

from chopcert.ir import (
    ChopCertificate,
    MoverClass,
    SCGraph,
    TriggerRule,
    TxPiece,
    canonical_json_bytes,
    canonical_sha256,
)
from chopcert.native_bridge import ChopCertNative, get_native


@dataclass(frozen=True)
class WorkloadCheckResult:
    naive_sc_cycle: bool
    expanded_sc_cycle: bool
    rollback_safe: bool
    trigger_dag_acyclic: bool
    trigger_ranks: list[int]
    cycle_witness: list[int]
    abort_violation_piece: int
    expanded_pieces: list[TxPiece]

    @property
    def overall_certified(self) -> bool:
        return (not self.expanded_sc_cycle) and self.rollback_safe and self.trigger_dag_acyclic


def expand_triggers_python(
    pieces: list[TxPiece],
    triggers: list[TriggerRule],
) -> tuple[list[TxPiece], list[int], bool]:
    """Pure-Python reference trigger expansion + strict topological rank check (CH3)."""
    n_t = len(triggers)
    if n_t == 0:
        return list(pieces), [], True

    # 1. Trigger-cascade DAG strict rank check (reverse Kahn: sinks=0, pred=1+max child).
    in_adj: list[list[int]] = [[] for _ in range(n_t)]
    out_deg = [0] * n_t
    has_self = False
    for u, tu in enumerate(triggers):
        for v, tv in enumerate(triggers):
            if tu.write_mask & (1 << tv.src_table):
                if u == v:
                    has_self = True
                in_adj[v].append(u)
                out_deg[u] += 1

    ranks = [-1] * n_t
    if has_self:
        dag_acyclic = False
    else:
        q: deque[int] = deque()
        for u in range(n_t):
            if out_deg[u] == 0:
                ranks[u] = 0
                q.append(u)
        visited = 0
        while q:
            v = q.popleft()
            visited += 1
            next_rank = ranks[v] + 1
            for u in in_adj[v]:
                if next_rank > ranks[u]:
                    ranks[u] = next_rank
                out_deg[u] -= 1
                if out_deg[u] == 0:
                    q.append(u)
        dag_acyclic = visited == n_t
        if not dag_acyclic:
            for u in range(n_t):
                if out_deg[u] > 0:
                    ranks[u] = -1

    # 2. Bounded trigger closure (`n_t` rounds matching Lean `expandPieceFuel triggers.length`).
    expanded: list[TxPiece] = []
    for p in pieces:
        rm, wm, ma = p.read_mask, p.write_mask, p.may_abort
        for _ in range(n_t):
            for t in triggers:
                if wm & (1 << t.src_table):
                    rm |= t.read_mask
                    wm |= t.write_mask
                    ma = ma or t.may_abort
        expanded.append(
            TxPiece(
                id=p.id,
                tx_id=p.tx_id,
                piece_idx=p.piece_idx,
                read_mask=rm,
                write_mask=wm,
                may_abort=ma,
                mover=p.mover,
                sql=p.sql,
            )
        )
    return expanded, ranks, dag_acyclic


def _pieces_conflict(p: TxPiece, q: TxPiece) -> bool:
    if p.tx_id == q.tx_id:
        return False
    return bool((p.write_mask & (q.read_mask | q.write_mask)) or (q.write_mask & p.read_mask))


def detect_sc_cycle_python(pieces: list[TxPiece]) -> tuple[bool, list[int]]:
    """Pure-Python reference exact SC-cycle detector over G_T = C U (S \\ S(T))."""
    n = len(pieces)
    if n <= 1:
        return False, []

    tx_groups: dict[int, list[int]] = defaultdict(list)
    for idx, p in enumerate(pieces):
        tx_groups[p.tx_id].append(idx)

    if not any(len(g) >= 2 for g in tx_groups.values()):
        return False, []

    # Build cross-tx conflict adjacency list.
    conf_adj: list[list[int]] = [[] for _ in range(n)]
    for i in range(n):
        pi = pieces[i]
        for j in range(i + 1, n):
            if _pieces_conflict(pi, pieces[j]):
                conf_adj[i].append(j)
                conf_adj[j].append(i)

    # For each multi-piece transaction T and start u in T, BFS in G_T = C U (S \ S(T)).
    for tx_id, grp in tx_groups.items():
        if len(grp) < 2:
            continue
        for u in grp:
            if not conf_adj[u]:
                continue
            visited: set[int] = {u}
            parent: dict[int, int] = {}
            q: deque[int] = deque()
            # First step must leave u via a conflict edge (S(T) is excluded).
            for nb in conf_adj[u]:
                if nb not in visited:
                    visited.add(nb)
                    parent[nb] = u
                    q.append(nb)
            while q:
                cur = q.popleft()
                cur_tx = pieces[cur].tx_id
                if cur_tx == tx_id and cur != u:
                    path = [pieces[cur].id]
                    walk = cur
                    while walk in parent:
                        walk = parent[walk]
                        path.append(pieces[walk].id)
                    path.reverse()
                    return True, path
                # Expand conflict neighbors + sibling neighbors (only when cur_tx != tx_id).
                for nb in conf_adj[cur]:
                    if nb not in visited:
                        visited.add(nb)
                        parent[nb] = cur
                        q.append(nb)
                if cur_tx != tx_id:
                    for sib in tx_groups[cur_tx]:
                        if sib not in visited:
                            visited.add(sib)
                            parent[sib] = cur
                            q.append(sib)
    return False, []


def check_workload(
    graph: SCGraph,
    use_native: bool = True,
    native: ChopCertNative | None = None,
) -> WorkloadCheckResult:
    """Evaluate CH1, CH2, and CH3 on `graph` via C++20/AVX-512F DLL (default) or Python."""
    if use_native:
        lib = native if native is not None else get_native()
        naive_cyc, _ = lib.detect_sc_cycle(
            [p.id for p in graph.pieces],
            [p.tx_id for p in graph.pieces],
            [p.read_mask for p in graph.pieces],
            [p.write_mask for p in graph.pieces],
        )
        exp = lib.expand_triggers_dag(graph.pieces, graph.triggers)
        expanded_pieces = [
            TxPiece(
                id=p.id,
                tx_id=p.tx_id,
                piece_idx=p.piece_idx,
                read_mask=exp.read_masks[i],
                write_mask=exp.write_masks[i],
                may_abort=exp.may_abort[i],
                mover=p.mover,
                sql=p.sql,
            )
            for i, p in enumerate(graph.pieces)
        ]
        exp_cyc, witness = lib.detect_sc_cycle(
            [p.id for p in expanded_pieces],
            [p.tx_id for p in expanded_pieces],
            exp.read_masks,
            exp.write_masks,
        )
        rb_res = lib.verify_rollback_and_movers(
            [p.piece_idx for p in expanded_pieces],
            exp.may_abort,
            [],
        )
        return WorkloadCheckResult(
            naive_sc_cycle=naive_cyc,
            expanded_sc_cycle=exp_cyc,
            rollback_safe=rb_res.rollback_safe,
            trigger_dag_acyclic=exp.dag_acyclic,
            trigger_ranks=exp.trigger_ranks,
            cycle_witness=witness,
            abort_violation_piece=rb_res.first_abort_violation,
            expanded_pieces=expanded_pieces,
        )

    naive_cyc, _ = detect_sc_cycle_python(graph.pieces)
    expanded_pieces, ranks, dag_ok = expand_triggers_python(graph.pieces, graph.triggers)
    exp_cyc, witness = detect_sc_cycle_python(expanded_pieces)
    rb_safe = True
    first_viol = -1
    for i, p in enumerate(expanded_pieces):
        if p.may_abort and p.piece_idx != 0:
            rb_safe = False
            first_viol = i
            break
    return WorkloadCheckResult(
        naive_sc_cycle=naive_cyc,
        expanded_sc_cycle=exp_cyc,
        rollback_safe=rb_safe,
        trigger_dag_acyclic=dag_ok,
        trigger_ranks=ranks,
        cycle_witness=witness,
        abort_violation_piece=first_viol,
        expanded_pieces=expanded_pieces,
    )


def _coalesce_pair(a: TxPiece, b: TxPiece) -> TxPiece:
    return TxPiece(
        id=min(a.id, b.id),
        tx_id=a.tx_id,
        piece_idx=min(a.piece_idx, b.piece_idx),
        read_mask=a.read_mask | b.read_mask,
        write_mask=a.write_mask | b.write_mask,
        may_abort=a.may_abort or b.may_abort,
        mover=MoverClass.NON_MOVER,
        sql=(f"{a.sql}; {b.sql}" if a.sql and b.sql else (a.sql or b.sql)),
    )


def _renumber_tx_pieces(pieces: list[TxPiece]) -> list[TxPiece]:
    by_tx: dict[int, list[TxPiece]] = defaultdict(list)
    for p in pieces:
        by_tx[p.tx_id].append(p)
    out: list[TxPiece] = []
    for tx_id in sorted(by_tx.keys()):
        grp = sorted(by_tx[tx_id], key=lambda x: (x.piece_idx, x.id))
        for new_idx, p in enumerate(grp):
            out.append(
                TxPiece(
                    id=p.id,
                    tx_id=p.tx_id,
                    piece_idx=new_idx,
                    read_mask=p.read_mask,
                    write_mask=p.write_mask,
                    may_abort=p.may_abort,
                    mover=p.mover,
                    sql=p.sql,
                )
            )
    return out


def synthesize_chop(
    graph: SCGraph,
    use_native: bool = True,
    native: ChopCertNative | None = None,
) -> tuple[SCGraph, ChopCertificate]:
    """Trigger-Aware-Finechop maximal safe chopping & minimal coalescing synthesizer.

    1. Fails closed immediately if trigger-cascade graph has any cycle (CH3).
    2. Hoists/coalesces abort-capable prefixes into piece 0 (CH2).
    3. Minimally coalesces sibling pieces participating in trigger-expanded
       SC-cycles until SC-acyclic (CH1).
    4. Emits a tamper-evident canonical SHA-256 `ChopCertificate`.
    """
    lib = native if (use_native and native is not None) else (get_native() if use_native else None)
    initial = check_workload(graph, use_native=use_native, native=lib)
    if not initial.trigger_dag_acyclic:
        cert = build_certificate(graph, initial, coalesced_merges=0, native=lib)
        return graph, cert

    current_pieces = list(graph.pieces)
    merges = 0

    # Phase 1 (CH2): Confine every trigger-expanded abortable piece to piece_idx == 0
    # by coalescing prefix [0..max_abort_idx] within each transaction.
    exp_map = {ep.id: ep for ep in initial.expanded_pieces}
    by_tx: dict[int, list[TxPiece]] = defaultdict(list)
    for p in current_pieces:
        by_tx[p.tx_id].append(p)

    rebuilt: list[TxPiece] = []
    for tx_id in sorted(by_tx.keys()):
        grp = sorted(by_tx[tx_id], key=lambda x: (x.piece_idx, x.id))
        last_abort_pos = -1
        for pos, p in enumerate(grp):
            if exp_map[p.id].may_abort:
                last_abort_pos = pos
        if last_abort_pos > 0:
            merged_prefix = grp[0]
            for pos in range(1, last_abort_pos + 1):
                merged_prefix = _coalesce_pair(merged_prefix, grp[pos])
                merges += 1
            rebuilt.append(merged_prefix)
            rebuilt.extend(grp[last_abort_pos + 1 :])
        else:
            rebuilt.extend(grp)
    current_pieces = _renumber_tx_pieces(rebuilt)

    # Phase 2 (CH1): Minimal SC-cycle coalescing loop until trigger-expanded SC-acyclic.
    max_iters = max(len(current_pieces), 1) + 2
    for _ in range(max_iters):
        cur_graph = SCGraph(
            pieces=current_pieces,
            triggers=graph.triggers,
            table_names=graph.table_names,
        )
        res = check_workload(cur_graph, use_native=use_native, native=lib)
        if not res.expanded_sc_cycle:
            cert = build_certificate(cur_graph, res, coalesced_merges=merges, native=lib)
            return cur_graph, cert

        # Coalesce the cycle's witness endpoints (u, v in the same tx) and any intermediate
        # pieces between them in that transaction to preserve intra-tx piece ordering.
        if len(res.cycle_witness) >= 2:
            u_id, v_id = res.cycle_witness[0], res.cycle_witness[-1]
        else:
            by_tx_cur: dict[int, list[TxPiece]] = defaultdict(list)
            for p in current_pieces:
                by_tx_cur[p.tx_id].append(p)
            first_multi = next(g for g in by_tx_cur.values() if len(g) >= 2)
            u_id, v_id = first_multi[0].id, first_multi[1].id

        piece_by_id = {p.id: p for p in current_pieces}
        pu, pv = piece_by_id[u_id], piece_by_id[v_id]
        target_tx = pu.tx_id
        lo_idx = min(pu.piece_idx, pv.piece_idx)
        hi_idx = max(pu.piece_idx, pv.piece_idx)

        next_pieces: list[TxPiece] = []
        to_merge: list[TxPiece] = []
        for p in current_pieces:
            if p.tx_id == target_tx and lo_idx <= p.piece_idx <= hi_idx:
                to_merge.append(p)
            else:
                next_pieces.append(p)
        to_merge.sort(key=lambda x: (x.piece_idx, x.id))
        acc = to_merge[0]
        for nxt in to_merge[1:]:
            acc = _coalesce_pair(acc, nxt)
            merges += 1
        next_pieces.append(acc)
        current_pieces = _renumber_tx_pieces(next_pieces)

    final_graph = SCGraph(
        pieces=current_pieces,
        triggers=graph.triggers,
        table_names=graph.table_names,
    )
    final_res = check_workload(final_graph, use_native=use_native, native=lib)
    return final_graph, build_certificate(
        final_graph, final_res, coalesced_merges=merges, native=lib
    )


def build_certificate(
    graph: SCGraph,
    res: WorkloadCheckResult,
    coalesced_merges: int = 0,
    native: ChopCertNative | None = None,
) -> ChopCertificate:
    """Build a canonical SHA-256 tamper-evident `ChopCertificate`."""
    body = {
        "schema_version": "chopcert.certificate.v1",
        "certified": res.overall_certified,
        "naive_sc_cycle": res.naive_sc_cycle,
        "expanded_sc_cycle": res.expanded_sc_cycle,
        "rollback_safe": res.rollback_safe,
        "trigger_dag_acyclic": res.trigger_dag_acyclic,
        "trigger_ranks": res.trigger_ranks,
        "cycle_witness": res.cycle_witness,
        "abort_violation_piece": res.abort_violation_piece,
        "coalesced_merges": coalesced_merges,
        "workload": graph.to_dict(),
        "expanded_pieces": [
            {
                "id": p.id,
                "read_mask": p.read_mask,
                "write_mask": p.write_mask,
                "may_abort": p.may_abort,
            }
            for p in res.expanded_pieces
        ],
    }
    raw_bytes = canonical_json_bytes(body)
    digest = native.sha256_canonical(raw_bytes) if native is not None else canonical_sha256(body)
    return ChopCertificate(
        schema_version=str(body["schema_version"]),
        certified=res.overall_certified,
        naive_sc_cycle=res.naive_sc_cycle,
        expanded_sc_cycle=res.expanded_sc_cycle,
        rollback_safe=res.rollback_safe,
        trigger_dag_acyclic=res.trigger_dag_acyclic,
        trigger_ranks=res.trigger_ranks,
        cycle_witness=res.cycle_witness,
        abort_violation_piece=res.abort_violation_piece,
        coalesced_merges=coalesced_merges,
        workload=graph.to_dict(),
        expanded_pieces=body["expanded_pieces"],
        sha256=digest,
    )
