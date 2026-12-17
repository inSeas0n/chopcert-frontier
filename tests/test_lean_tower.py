"""Sequential Pure-Init Lean 4.37.0 proof tower, axiom audit & negative control tests."""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from chopcert.finechop import synthesize_chop
from chopcert.ir import DmlEvent, SCGraph, Timing, TriggerRule, TxPiece, mask_of
from chopcert.lean_emitter import emit_lean_certificate


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[1]


def _find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if elan.is_file():
        return str(elan)
    raise FileNotFoundError("lake executable not found on PATH or ~/.elan/bin")


def _clean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def test_lean_build_axioms_golden_and_negatives() -> None:
    """Run all Lean 4.37.0 checks sequentially to avoid stale .olean races."""
    lean_dir = _repo_root() / "lean"
    lake = _find_lake()
    env = _clean_env()

    # 1. Build ChopCert library with strict flags from lakefile.toml
    r_build = subprocess.run(
        [lake, "build", "ChopCert"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_build.returncode == 0, f"lake build failed:\n{r_build.stdout}\n{r_build.stderr}"

    # 2. Audit axioms via VerifyAxioms.lean (0 sorryAx, 0 Classical.choice, 0 ofReduceBool)
    r_ax = subprocess.run(
        [
            lake,
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_ax.returncode == 0, f"VerifyAxioms failed:\n{r_ax.stdout}\n{r_ax.stderr}"
    ax_lines = [line for line in r_ax.stdout.splitlines() if line.strip()]
    assert len(ax_lines) >= 79, f"Expected >= 79 audited theorems, got {len(ax_lines)}"
    forbidden = re.compile(r"sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler")
    bad_lines = [line for line in ax_lines if forbidden.search(line)]
    assert not bad_lines, "Forbidden axioms found:\n" + "\n".join(bad_lines)

    # 3. Verify golden_vectors.json matches its Lean-emitted .sha256 sidecar
    golden = _repo_root() / "artifacts" / "golden_vectors.json"
    sidecar = _repo_root() / "artifacts" / "golden_vectors.json.sha256"
    assert golden.is_file() and sidecar.is_file()
    expected_sha = sidecar.read_text(encoding="utf-8").strip().split()[0].lower()
    actual_sha = hashlib.sha256(golden.read_bytes()).hexdigest().lower()
    assert actual_sha == expected_sha

    # 4. Verify all 10 negative controls fail genuine Lean kernel elaboration (rc = 1)
    neg_files = sorted((lean_dir / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"
    genuine_pat = re.compile(r"Tactic `decide` proved that the proposition.*is false", re.DOTALL)
    for nf in neg_files:
        r_neg = subprocess.run(
            [lake, "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = r_neg.stdout + "\n" + r_neg.stderr
        assert r_neg.returncode == 1, f"{nf.name} expected rc=1, got {r_neg.returncode}: {combined}"
        assert genuine_pat.search(combined), (
            f"{nf.name} did not fail with genuine kernel falsity: {combined}"
        )

    # 5. Emit a fresh per-certificate Lean 4.37.0 file and verify it elaborates cleanly!
    graph = SCGraph(
        pieces=[
            TxPiece(0, 0, 0, mask_of([0]), mask_of([0])),
            TxPiece(1, 0, 1, mask_of([2]), mask_of([2])),
            TxPiece(2, 1, 0, mask_of([1]), mask_of([3])),
            TxPiece(3, 1, 1, mask_of([2]), mask_of([2])),
        ],
        triggers=[TriggerRule(0, Timing.AFTER, DmlEvent.INSERT, 0, mask_of([0]), mask_of([1]))],
    )
    _, cert = synthesize_chop(graph)
    lean_code = emit_lean_certificate(cert, cert_name="PytestEmittedCert")
    with tempfile.TemporaryDirectory() as td:
        cert_file = Path(td) / "EmittedCert.lean"
        cert_file.write_text(lean_code, encoding="utf-8", newline="\n")
        r_emit = subprocess.run(
            [
                lake,
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(cert_file),
            ],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_emit.returncode == 0, (
            f"Emitted Lean cert failed:\n{r_emit.stdout}\n{r_emit.stderr}"
        )
