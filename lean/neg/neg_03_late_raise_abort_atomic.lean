import ChopCert

-- Negative control 03 (BUG2 / ATK-03):
-- Falsely claiming late piece-2 RAISE(ABORT) trigger satisfies RollbackSafe.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_03_late_raise_abort_atomic :
    ChopCert.isExpandedRollbackSafeBool ChopCert.bug2LateRaiseAbortWorkload = true := by
  decide
