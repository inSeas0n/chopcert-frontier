import ChopCert

-- Negative control 06 (ATK-06):
-- Falsely claiming self-loop trigger 0 -> 0 admits strict rank r(0) > r(0).
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_06_self_trigger_rank :
    ChopCert.checkStrictRankBool [(0, 0)] (fun _ => 1) = true := by
  decide
