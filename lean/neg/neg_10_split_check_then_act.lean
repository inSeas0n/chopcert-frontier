import ChopCert

-- Negative control 10 (ATK-10):
-- Falsely claiming split check-then-act version bump commutes (50 = 10).
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_10_split_check_then_act :
    ChopCert.execTrace [ChopCert.actSplitCheckWrite, ChopCert.actVersionBump] ChopCert.zeroStore 1 =
    ChopCert.execTrace [ChopCert.actVersionBump, ChopCert.actSplitCheckWrite] ChopCert.zeroStore 1 := by
  decide
