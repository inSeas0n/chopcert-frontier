import ChopCert

-- Negative control 01 (BUG1 / ATK-01):
-- Falsely claiming the trigger-expanded 4-cycle workload is SC-acyclic.
-- Must fail genuine Lean 4.37.0 kernel elaboration with rc = 1.
theorem neg_01_hidden_trigger_sc_cycle :
    ChopCert.hasExpandedSCCycleBool ChopCert.bug1Workload = false := by
  decide
