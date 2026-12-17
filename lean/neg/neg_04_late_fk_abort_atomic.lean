import ChopCert

-- Negative control 04 (ATK-04):
-- Falsely claiming deferred FK/UNIQUE abort in piece 1 is rollback-safe.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_04_late_fk_abort_atomic :
    ChopCert.isExpandedRollbackSafeBool ChopCert.bug2LateFkAbortWorkload = true := by
  decide
