"""ChopCert v1.0.0 — Proof-Carrying Trigger-Aware Transaction Chopping Certifier."""

from chopcert.finechop import check_workload, synthesize_chop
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
from chopcert.lean_emitter import emit_lean_certificate
from chopcert.mover_checker import MoverCheckResult, check_movers
from chopcert.selfish_containment import ContainmentResult, check_containment
from chopcert.shim import audit_sqlite_schema, verify_cert
from chopcert.verify import CertVerificationResult, verify_certificate, verify_golden_vectors

__version__ = "1.0.0"

__all__ = [
    "Atom",
    "CQ",
    "CertVerificationResult",
    "ChopCertificate",
    "ContainmentResult",
    "DmlEvent",
    "InclusionDep",
    "MoverCheckResult",
    "MoverClass",
    "SCGraph",
    "Timing",
    "TriggerRule",
    "TxPiece",
    "__version__",
    "audit_sqlite_schema",
    "check_containment",
    "check_movers",
    "check_workload",
    "emit_lean_certificate",
    "mask_of",
    "synthesize_chop",
    "verify_cert",
    "verify_certificate",
    "verify_golden_vectors",
]
