import ChopCert

-- Negative control 02 (ATK-02):
-- Falsely claiming the transitive 3-transaction trigger cycle is SC-acyclic.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_02_3tx_trigger_cycle :
    ChopCert.hasExpandedSCCycleBool ChopCert.bug1ThreeTxWorkload = false := by
  decide
