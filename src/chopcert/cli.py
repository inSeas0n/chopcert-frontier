"""Command-line interface (`chopcert`) for ChopCert v1.0.0."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from chopcert.ir import CQ, ChopCertificate, InclusionDep, SCGraph, TxPiece
from chopcert.lean_emitter import emit_lean_certificate
from chopcert.mover_checker import check_movers
from chopcert.selfish_containment import check_containment
from chopcert.shim import audit_sqlite_schema, synthesize_chop
from chopcert.verify import verify_certificate, verify_golden_vectors


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="chopcert",
        description="ChopCert v1.0.0: Proof-Carrying Trigger-Aware Transaction Chopping Certifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_audit = sub.add_parser(
        "audit-sqlite",
        help="Strictly read-only (?mode=ro&immutable=1) SQLite trigger audit & chop synthesis",
    )
    p_audit.add_argument("db_path", type=Path, help="Path to SQLite database file")
    p_audit.add_argument("--emit-lean", type=Path, default=None, help="Optional output .lean cert")

    p_synth = sub.add_parser("synthesize", help="Synthesize certified minimal-coalesced chop plan")
    p_synth.add_argument("workload_json", type=Path, help="Path to SCGraph workload JSON")
    p_synth.add_argument("--emit-lean", type=Path, default=None, help="Optional output .lean cert")

    p_cont = sub.add_parser("containment", help="Check Selfish-Model query containment (CH4)")
    p_cont.add_argument("query_json", type=Path, help="Path to {q1, q2, sigma} JSON")

    p_mov = sub.add_parser("movers", help="Check Induction-Reduction Lipton movers (CH5)")
    p_mov.add_argument("pieces_json", type=Path, help="Path to {pieces: [...]} JSON")

    p_ver = sub.add_parser("verify", help="Verify a ChopCertificate JSON or golden_vectors.json")
    p_ver.add_argument("--cert", type=Path, default=None, help="Path to ChopCertificate JSON")
    p_ver.add_argument("--golden", type=Path, default=None, help="Path to golden_vectors.json")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    if args.command == "audit-sqlite":
        report = audit_sqlite_schema(args.db_path)
        if args.emit_lean is not None:
            cert = ChopCertificate.from_dict(report["certificate"])
            args.emit_lean.write_text(
                emit_lean_certificate(cert, cert_name=args.db_path.stem),
                encoding="utf-8",
            )
        print(json.dumps(report, indent=2))
        return 0 if report["certified"] else 1

    if args.command == "synthesize":
        raw = json.loads(args.workload_json.read_text(encoding="utf-8"))
        graph = SCGraph.from_dict(raw)
        _, cert = synthesize_chop(graph)
        if args.emit_lean is not None:
            args.emit_lean.write_text(
                emit_lean_certificate(cert, cert_name=args.workload_json.stem),
                encoding="utf-8",
            )
        print(json.dumps(cert.to_dict(), indent=2))
        return 0 if cert.certified else 1

    if args.command == "containment":
        raw = json.loads(args.query_json.read_text(encoding="utf-8"))
        q1 = CQ.from_dict(raw["q1"])
        q2 = CQ.from_dict(raw["q2"])
        sigma = [InclusionDep.from_dict(d) for d in raw.get("sigma", [])]
        res = check_containment(q1, q2, sigma=sigma)
        print(json.dumps(res.to_dict(), indent=2))
        return 0 if res.contained else 1

    if args.command == "movers":
        raw = json.loads(args.pieces_json.read_text(encoding="utf-8"))
        pieces = [TxPiece.from_dict(p) for p in raw["pieces"]]
        res = check_movers(pieces)
        print(json.dumps(res.to_dict(), indent=2))
        return 0 if res.linearizable else 1

    if args.command == "verify":
        if args.cert is not None:
            raw = json.loads(args.cert.read_text(encoding="utf-8"))
            res = verify_certificate(raw)
            print(json.dumps(res.to_dict(), indent=2))
            return 0 if res.valid else 1
        res = verify_golden_vectors(args.golden)
        print(json.dumps(res, indent=2))
        return 0 if res["passed"] else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
