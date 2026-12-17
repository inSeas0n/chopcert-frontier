import ChopCert

-- Negative control 09 (BUG5 / ATK-09):
-- Falsely claiming conflicting read-x commutes past write-x=99 (1 = 100).
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_09_nonmover_promotion :
    ChopCert.execTrace [ChopCert.bug5ActReadXWriteY, ChopCert.bug5ActWriteX99] ChopCert.zeroStore 1 =
    ChopCert.execTrace [ChopCert.bug5ActWriteX99, ChopCert.bug5ActReadXWriteY] ChopCert.zeroStore 1 := by
  decide
