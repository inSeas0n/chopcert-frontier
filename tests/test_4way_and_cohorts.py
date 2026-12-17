"""End-to-end 4-way golden parity, Cohorts A/C, CLI & tamper-gate tests."""

from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
from pathlib import Path

from chopcert import (
    DmlEvent,
    SCGraph,
    Timing,
    TriggerRule,
    TxPiece,
    mask_of,
    synthesize_chop,
    verify_cert,
    verify_golden_vectors,
)
from chopcert.cli import main as cli_main


def _load_cohorts_module():
    mod_path = Path(__file__).resolve().parents[1] / "bench" / "run_all_cohorts.py"
    spec = importlib.util.spec_from_file_location("run_all_cohorts", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_four_way_golden_vectors_parity() -> None:
    res = verify_golden_vectors()
    assert res["passed"] is True
    assert res["sha256_verified"] is True
    assert res["vector_count"] == 19
    assert res["matched_count"] == 19
    assert res["mismatches"] == []


def test_cohort_a_24_and_cohort_c_12_red_team() -> None:
    mod = _load_cohorts_module()
    from chopcert.native_bridge import get_native

    native = get_native()
    ca = mod._run_cohort_a_24_workloads(native)
    assert ca["all_passed"] is True
    assert ca["total_workloads"] == 24
    assert ca["passed_workloads"] == 24

    cc = mod._run_cohort_c_red_team(native)
    assert cc["all_blocked"] is True
    assert cc["total_attacks"] == 12
    assert cc["blocked_attacks"] == 12


def test_cli_synthesize_and_verify_roundtrip(capsys) -> None:
    workload = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
            TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
        ],
        triggers=[TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1]))],
    )
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        w_path = td_path / "workload.json"
        w_path.write_text(json.dumps(workload.to_dict()), encoding="utf-8")
        lean_out = td_path / "cert.lean"

        rc = cli_main(["synthesize", str(w_path), "--emit-lean", str(lean_out)])
        assert rc == 0
        assert lean_out.is_file()
        out_cert = json.loads(capsys.readouterr().out)
        assert out_cert["certified"] is True

        cert_path = td_path / "cert.json"
        cert_path.write_text(json.dumps(out_cert), encoding="utf-8")
        assert cli_main(["verify", "--cert", str(cert_path)]) == 0
        capsys.readouterr()

        # Flip a field -> ATK-12 fail-closed rejection (rc = 1)
        out_cert["certified"] = False
        cert_path.write_text(json.dumps(out_cert), encoding="utf-8")
        assert cli_main(["verify", "--cert", str(cert_path)]) == 1
        assert verify_cert(out_cert).valid is False

        # Confirm synthesize_chop + verify_cert drop-in API works cleanly
        _, cert_obj = synthesize_chop(workload)
        assert verify_cert(cert_obj).valid is True


def test_phase1_report_all_cohorts_passed() -> None:
    report_path = Path(__file__).resolve().parents[1] / "artifacts" / "phase1_report.json"
    assert report_path.is_file()
    rep = json.loads(report_path.read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["gpu_vram_bytes"] == 0
    assert rep["cohort_a"]["four_way_golden_parity"]["matched_count"] == 19
    assert rep["cohort_a"]["structured_workloads"]["passed_workloads"] == 24
    assert rep["cohort_b"]["readonly_sqlite_audit"]["zero_writes_verified"] is True
    assert rep["cohort_b"]["avx512_benchmark"]["parity_mismatches"] == 0
    assert rep["cohort_c"]["blocked_attacks"] == 12


def test_phase1_report_artifact_all_cohorts_pass() -> None:
    report_path = Path(__file__).resolve().parents[1] / "artifacts" / "phase1_report.json"
    assert report_path.is_file(), "Run bench/run_all_cohorts.py to generate phase1_report.json"
    rep = json.loads(report_path.read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["gpu_vram_bytes"] == 0
    assert rep["cohort_a"]["four_way_golden_parity"]["matched_count"] == 19
    assert rep["cohort_a"]["structured_workloads"]["passed_workloads"] == 24
    assert rep["cohort_b"]["readonly_sqlite_audit"]["zero_writes_verified"] is True
    assert rep["cohort_b"]["avx512_benchmark"]["parity_mismatches"] == 0
    assert rep["cohort_c"]["blocked_attacks"] == 12
    assert rep["cohort_c"]["total_attacks"] == 12
