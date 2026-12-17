import ChopCert

-- Module 1: ChopCert.ChopTxIR
#print axioms ChopCert.eqBool_true
#print axioms ChopCert.eqBool_false
#print axioms ChopCert.hasRes_nil
#print axioms ChopCert.hasRes_iff_mem
#print axioms ChopCert.hasRes_singleton
#print axioms ChopCert.hasRes_union
#print axioms ChopCert.hasRes_inter
#print axioms ChopCert.resUnion_assoc
#print axioms ChopCert.resDisjoint_iff
#print axioms ChopCert.resDisjoint_false_iff
#print axioms ChopCert.resDisjoint_comm
#print axioms ChopCert.resDisjoint_nil_left
#print axioms ChopCert.resDisjoint_nil_right
#print axioms ChopCert.resDisjoint_implies_not_both
#print axioms ChopCert.resDisjoint_union_right
#print axioms ChopCert.piecesConflict_symm
#print axioms ChopCert.piecesConflict_irrefl
#print axioms ChopCert.exists_valid_finechop
#print axioms ChopCert.exists_valid_trigger_dag
#print axioms ChopCert.exists_valid_mover

-- Module 2: ChopCert.TriggerExpandedSCGraph
#print axioms ChopCert.expandPieceOnce_ids
#print axioms ChopCert.expandPieceFuel_ids
#print axioms ChopCert.expandPiece_ids
#print axioms ChopCert.expandPiece_monotone
#print axioms ChopCert.conflict_monotone_under_triggers
#print axioms ChopCert.ReachInGT.trans
#print axioms ChopCert.txConflictCycle_implies_scCycle
#print axioms ChopCert.ch1_sc_acyclic_implies_serializable
#print axioms ChopCert.ch1_single_piece_per_tx_sc_acyclic
#print axioms ChopCert.ch1_coalesce_preserves_external_conflict
#print axioms ChopCert.hasSCCycleBool_sound
#print axioms ChopCert.hasExpandedSCCycleBool_sound
#print axioms ChopCert.bug1_naive_misses_cycle
#print axioms ChopCert.bug1_expanded_detects_cycle
#print axioms ChopCert.bug1_has_expanded_sc_cycle
#print axioms ChopCert.bug1_nonserializable_schedule_witness
#print axioms ChopCert.bug1_three_tx_expanded_cycle

-- Module 3: ChopCert.RollbackAndTriggerDAG
#print axioms ChopCert.isRollbackSafeBool_iff
#print axioms ChopCert.ch2_rollback_first_piece_atomicity
#print axioms ChopCert.ch2_trigger_abort_forces_piece_zero
#print axioms ChopCert.ch2_hoist_to_piece_zero_restores_atomicity
#print axioms ChopCert.bug2_late_raise_abort_refutation
#print axioms ChopCert.bug2_late_fk_abort_refutation
#print axioms ChopCert.checkStrictRankBool_iff
#print axioms ChopCert.ch3_cascade_path_rank_drop
#print axioms ChopCert.ch3_strict_rank_no_self_loop
#print axioms ChopCert.ch3_strict_rank_implies_acyclic
#print axioms ChopCert.ch3_cascade_depth_bounded
#print axioms ChopCert.ch3_global_cascade_bound
#print axioms ChopCert.bug3_mutual_trigger_cycle_no_rank
#print axioms ChopCert.bug3_self_trigger_no_rank

-- Module 4: ChopCert.SelfishModelContainment
#print axioms ChopCert.atom_subst_comp
#print axioms ChopCert.atom_subst_id
#print axioms ChopCert.chaseStep_subset
#print axioms ChopCert.chaseFuel_subset
#print axioms ChopCert.chaseFuel_sound
#print axioms ChopCert.checkSelfishHomBool_iff
#print axioms ChopCert.ch4_selfish_homomorphism_sound
#print axioms ChopCert.ch4_selfish_model_complete
#print axioms ChopCert.ch4_countermodel_refutes_containment
#print axioms ChopCert.ch4_positive_with_inclusion_dep
#print axioms ChopCert.bug4_unconstrained_selfish_countermodel
#print axioms ChopCert.bug4_predicate_mismatch_refutation

-- Module 5: ChopCert.InductionReductionMovers
#print axioms ChopCert.StoreEq.refl
#print axioms ChopCert.StoreEq.symm
#print axioms ChopCert.StoreEq.trans
#print axioms ChopCert.footprintAction_congr
#print axioms ChopCert.disjoint_footprint_commute
#print axioms ChopCert.execTrace_append
#print axioms ChopCert.execTrace_congr
#print axioms ChopCert.ch5_right_mover_swap
#print axioms ChopCert.ch5_left_mover_swap
#print axioms ChopCert.ch5_right_mover_bubble
#print axioms ChopCert.ch5_left_mover_bubble
#print axioms ChopCert.ch5_induction_reduction_linearizable
#print axioms ChopCert.ch5_unbounded_threads_invariant
#print axioms ChopCert.bug5_nonmover_promotion_refutation
#print axioms ChopCert.bug5_footprints_not_disjoint
#print axioms ChopCert.bug5_split_check_then_act_refutation
