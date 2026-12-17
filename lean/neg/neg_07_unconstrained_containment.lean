import ChopCert

-- Negative control 07 (BUG4 / ATK-07 / ATK-08):
-- Falsely claiming Q1 <= Q2 without inclusion dependency S(y) -> T(y).
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_07_unconstrained_containment :
    ChopCert.checkSelfishHomBool ChopCert.cqBug4Q1 ChopCert.cqBug4Q2 [] 1 id = true := by
  decide
