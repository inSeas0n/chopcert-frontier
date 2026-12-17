"""Z3 symbolic proof suite tests (CH1-CH5 + BUG1-BUG5)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path


def _load_z3_module():
    mod_path = Path(__file__).resolve().parents[1] / "proofs" / "symbolic" / "verify_chopcert_z3.py"
    spec = importlib.util.spec_from_file_location("verify_chopcert_z3", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_z3_symbolic_proofs_all_pass() -> None:
    mod = _load_z3_module()
    report = mod.run_all_z3_proofs()
    assert report["all_passed"] is True
    assert report["laws_verified"] == 5
    by_law = {r["law"]: r for r in report["results"]}
    for law in ("CH1", "CH2", "CH3", "CH4", "CH5"):
        assert by_law[law]["anti_vacuity"] == "sat"
        assert by_law[law]["negation_check"] == "unsat"
    assert by_law["CH1"]["bug1_witness"] == {"p0": 0, "p2": 1, "p3": 2, "p1": 3}
    assert by_law["CH2"]["bug2_witness"]["leaked_committed_pieces"] == 2
    assert by_law["CH3"]["bug3_mutual_rank"] == "unsat"
    assert by_law["CH4"]["bug4_countermodel"] == {"R(0,1)": True, "S(1)": True, "T(1)": False}
    assert by_law["CH5"]["bug5_witness"] == {"y_orderA": 1, "y_orderB": 100}
