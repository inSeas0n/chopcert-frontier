import ChopCert

-- Negative control 08:
-- Falsely claiming predicate-mismatch homomorphism witnesses query containment.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_08_broken_homomorphism :
    ChopCert.checkSelfishHomBool ChopCert.cqMismatchQ1 ChopCert.cqMismatchQ2 [] 1 id = true := by
  decide
