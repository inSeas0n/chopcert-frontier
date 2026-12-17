import ChopCert

-- Negative control 05 (BUG3 / ATK-05):
-- Falsely claiming mutual trigger cycle 0 -> 1 -> 0 admits a strict Nat rank.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_05_mutual_trigger_cycle_rank :
    ChopCert.checkStrictRankBool [(0, 1), (1, 0)] (fun u => u) = true := by
  decide
