"""Core ChopTxIR data structures and canonical bitmask/JSON helpers for ChopCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from enum import StrEnum
from typing import Any


class Timing(StrEnum):
    BEFORE = "before"
    AFTER = "after"


class DmlEvent(StrEnum):
    INSERT = "insert"
    UPDATE = "update"
    DELETE = "delete"


class MoverClass(StrEnum):
    BOTH = "both"
    RIGHT = "right"
    LEFT = "left"
    NON_MOVER = "non_mover"


def mask_of(tables: list[int] | set[int] | tuple[int, ...]) -> int:
    """Convert a collection of table/resource IDs (0..63) to a 64-bit integer bitmask."""
    m = 0
    for t in tables:
        if t < 0 or t >= 64:
            raise ValueError(f"Resource ID {t} out of 64-bit mask bounds [0, 63]")
        m |= 1 << t
    return m


def tables_of_mask(mask: int) -> list[int]:
    """Decode a 64-bit integer bitmask into a sorted list of resource IDs."""
    out: list[int] = []
    m = mask
    bit = 0
    while m:
        if m & 1:
            out.append(bit)
        m >>= 1
        bit += 1
    return out


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize an object to canonical deterministic LF UTF-8 JSON bytes."""
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return (text + "\n").encode("utf-8")


def canonical_sha256(obj: Any) -> str:
    """Compute canonical SHA-256 hex digest of a JSON-serializable object."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


@dataclass(frozen=True)
class TxPiece:
    """A chopped transaction piece with 64-bit resource read/write bitmasks."""

    id: int
    tx_id: int
    piece_idx: int
    read_mask: int
    write_mask: int
    may_abort: bool = False
    mover: MoverClass = MoverClass.NON_MOVER
    sql: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "tx_id": self.tx_id,
            "piece_idx": self.piece_idx,
            "read_mask": self.read_mask,
            "write_mask": self.write_mask,
            "may_abort": self.may_abort,
            "mover": str(self.mover),
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TxPiece:
        return cls(
            id=int(d["id"]),
            tx_id=int(d["tx_id"]),
            piece_idx=int(d["piece_idx"]),
            read_mask=int(d["read_mask"]),
            write_mask=int(d["write_mask"]),
            may_abort=bool(d["may_abort"]),
            mover=MoverClass(str(d.get("mover", "non_mover"))),
            sql=str(d.get("sql", "")),
        )


@dataclass(frozen=True)
class TriggerRule:
    """A database trigger rule firing on `src_table` writes."""

    id: int
    timing: Timing
    event: DmlEvent
    src_table: int
    read_mask: int
    write_mask: int
    may_abort: bool = False
    name: str = ""
    when_clause: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "timing": str(self.timing),
            "event": str(self.event),
            "src_table": self.src_table,
            "read_mask": self.read_mask,
            "write_mask": self.write_mask,
            "may_abort": self.may_abort,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TriggerRule:
        return cls(
            id=int(d["id"]),
            timing=Timing(str(d["timing"])),
            event=DmlEvent(str(d["event"])),
            src_table=int(d["src_table"]),
            read_mask=int(d["read_mask"]),
            write_mask=int(d["write_mask"]),
            may_abort=bool(d["may_abort"]),
            name=str(d.get("name", "")),
            when_clause=str(d.get("when_clause", "")),
        )


@dataclass(frozen=True)
class SCGraph:
    """A chopped OLTP workload consisting of pieces and trigger rules."""

    pieces: list[TxPiece]
    triggers: list[TriggerRule] = field(default_factory=list)
    table_names: dict[int, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "pieces": [p.to_dict() for p in self.pieces],
            "triggers": [t.to_dict() for t in self.triggers],
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> SCGraph:
        return cls(
            pieces=[TxPiece.from_dict(p) for p in d["pieces"]],
            triggers=[TriggerRule.from_dict(t) for t in d.get("triggers", [])],
        )


@dataclass(frozen=True)
class Atom:
    """A relational atom `rel(arg_0, ..., arg_{k-1})`."""

    rel: int
    args: tuple[int, ...]

    def subst(self, mapping: dict[int, int]) -> Atom:
        return Atom(rel=self.rel, args=tuple(mapping.get(a, a) for a in self.args))

    def to_dict(self) -> dict[str, Any]:
        return {"rel": self.rel, "args": list(self.args)}

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> Atom:
        return cls(rel=int(d["rel"]), args=tuple(int(x) for x in d["args"]))


@dataclass(frozen=True)
class CQ:
    """A conjunctive query `Q(head_vars) :- body`."""

    head_vars: tuple[int, ...]
    body: tuple[Atom, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "head_vars": list(self.head_vars),
            "body": [a.to_dict() for a in self.body],
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> CQ:
        return cls(
            head_vars=tuple(int(x) for x in d["head_vars"]),
            body=tuple(Atom.from_dict(a) for a in d["body"]),
        )


@dataclass(frozen=True)
class InclusionDep:
    """Tuple-generating inclusion dependency `lhs_rel(x) -> rhs_rel(project(col_map, x))`."""

    lhs_rel: int
    rhs_rel: int
    col_map: tuple[int, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "lhs_rel": self.lhs_rel,
            "rhs_rel": self.rhs_rel,
            "col_map": list(self.col_map),
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> InclusionDep:
        return cls(
            lhs_rel=int(d["lhs_rel"]),
            rhs_rel=int(d["rhs_rel"]),
            col_map=tuple(int(x) for x in d["col_map"]),
        )


@dataclass(frozen=True)
class ChopCertificate:
    """Proof-carrying certificate for a Trigger-Aware-Finechop workload."""

    schema_version: str
    certified: bool
    naive_sc_cycle: bool
    expanded_sc_cycle: bool
    rollback_safe: bool
    trigger_dag_acyclic: bool
    trigger_ranks: list[int]
    cycle_witness: list[int]
    abort_violation_piece: int
    coalesced_merges: int
    workload: dict[str, Any]
    expanded_pieces: list[dict[str, Any]]
    sha256: str

    def body_without_hash(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "certified": self.certified,
            "naive_sc_cycle": self.naive_sc_cycle,
            "expanded_sc_cycle": self.expanded_sc_cycle,
            "rollback_safe": self.rollback_safe,
            "trigger_dag_acyclic": self.trigger_dag_acyclic,
            "trigger_ranks": self.trigger_ranks,
            "cycle_witness": self.cycle_witness,
            "abort_violation_piece": self.abort_violation_piece,
            "coalesced_merges": self.coalesced_merges,
            "workload": self.workload,
            "expanded_pieces": self.expanded_pieces,
        }

    def to_dict(self) -> dict[str, Any]:
        d = self.body_without_hash()
        d["sha256"] = self.sha256
        return d

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> ChopCertificate:
        return cls(
            schema_version=str(d["schema_version"]),
            certified=bool(d["certified"]),
            naive_sc_cycle=bool(d["naive_sc_cycle"]),
            expanded_sc_cycle=bool(d["expanded_sc_cycle"]),
            rollback_safe=bool(d["rollback_safe"]),
            trigger_dag_acyclic=bool(d["trigger_dag_acyclic"]),
            trigger_ranks=[int(x) for x in d["trigger_ranks"]],
            cycle_witness=[int(x) for x in d["cycle_witness"]],
            abort_violation_piece=int(d["abort_violation_piece"]),
            coalesced_merges=int(d["coalesced_merges"]),
            workload=dict(d["workload"]),
            expanded_pieces=[dict(x) for x in d["expanded_pieces"]],
            sha256=str(d["sha256"]),
        )
