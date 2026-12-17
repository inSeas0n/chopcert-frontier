import ChopCert

/-!
# The Theorems of ChopCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Bool`, `List`, `Option`, `Prop`).
- Each theorem `example` restates all 28 curated headline theorems across all five Pure-`Init`
  proof modules (`ChopTxIR`, `CH1`–`CH5`, `BUG1`–`BUG5`, and `ATK-10`) with their full
  un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`8` zero-axiom, `2` `[propext]`-only,
  `18` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open ChopCert

namespace ChopCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example {α : Type} [DecidableEq α] (a b : α) :
    eqBool a b = (if a = b then true else false) := rfl

example (s : List Nat) (r : Nat) :
    hasRes s r = s.any (fun x => eqBool x r) := rfl

example (r : Nat) : resOf r = [r] := rfl

example (a b : List Nat) : resUnion a b = a ++ b := rfl

example (a b : List Nat) :
    resDisjoint a b = a.all (fun x => !hasRes b x) := rfl

example (p q : TxPiece) :
    piecesConflict p q =
      ((!eqBool p.txId q.txId) &&
        (!resDisjoint p.writeSet (resUnion q.readSet q.writeSet) ||
         !resDisjoint q.writeSet p.readSet)) := rfl

example (wSet : List Nat) (t : TriggerRule) :
    triggerFiresOnSet wSet t = hasRes wSet t.srcTable := rfl

example (p : TxPiece) (triggers : List TriggerRule) :
    expandPieceOnce p triggers =
      triggers.foldl
        (fun acc t =>
          if triggerFiresOnSet acc.writeSet t then
            { acc with
              readSet := resUnion acc.readSet t.readSet
              writeSet := resUnion acc.writeSet t.writeSet
              mayAbort := acc.mayAbort || t.mayAbort }
          else
            acc)
        p := rfl

example (fuel : Nat) (p : TxPiece) (triggers : List TriggerRule) :
    expandPieceFuel 0 p triggers = p ∧
    expandPieceFuel (fuel + 1) p triggers =
      expandPieceFuel fuel (expandPieceOnce p triggers) triggers :=
  ⟨rfl, rfl⟩

example (p : TxPiece) (triggers : List TriggerRule) :
    expandPiece p triggers = expandPieceFuel triggers.length p triggers := rfl

example (g : SCGraph) :
    expandWorkload g = g.pieces.map (fun p => expandPiece p g.triggers) := rfl

example (exclTx : Nat) (p q : TxPiece) :
    edgeInGT exclTx p q =
      (piecesConflict p q = true ∨ (p.txId = q.txId ∧ p.txId ≠ exclTx)) := rfl

example (pieces : List TxPiece) :
    HasSCCycle pieces =
      (∃ u ∈ pieces, ∃ v ∈ pieces,
        u.txId = v.txId ∧ u.id ≠ v.id ∧ ReachInGT pieces u.txId u v) := rfl

example (pieces : List TxPiece) (u : TxPiece) :
    pieceHasSCCycle pieces u =
      (reachSetGTFuel pieces.length pieces u.txId [u]).any
        (fun v => eqBool v.txId u.txId && !eqBool v.id u.id) := rfl

example (pieces : List TxPiece) :
    hasSCCycleBool pieces = pieces.any (fun u => pieceHasSCCycle pieces u) := rfl

example (g : SCGraph) :
    hasExpandedSCCycleBool g = hasSCCycleBool (expandWorkload g) := rfl

example (p : TxPiece) : committedPrefixOnAbort p = p.pieceIdx := rfl

example (pieces : List TxPiece) :
    RollbackSafe pieces = (∀ p ∈ pieces, p.mayAbort = true → p.pieceIdx = 0) := rfl

example (pieces : List TxPiece) :
    isRollbackSafeBool pieces =
      pieces.all (fun p => !p.mayAbort || eqBool p.pieceIdx 0) := rfl

example (pieces : List TxPiece) :
    hoistToPieceZero pieces = pieces.map (fun p => { p with pieceIdx := 0 }) := rfl

example (edges : List (Nat × Nat)) (rank : Nat → Nat) :
    IsStrictRank edges rank = (∀ e ∈ edges, rank e.1 > rank e.2) := rfl

example (h : Nat → Nat) (a : Atom) :
    a.subst h = { rel := a.rel, args := a.args.map h } := rfl

example (colMap args : List Nat) :
    projectArgs colMap args = colMap.map (fun idx => getIdx args idx) := rfl

example (D : DBInstance) (sigma : List InclusionDep) :
    SatisfiesSigma D sigma = (∀ dep ∈ sigma, SatisfiesDep D dep) := rfl

example (q : CQ) (D : DBInstance) (outTuple : List Nat) :
    EvalCQ q D outTuple =
      (∃ val : Nat → Nat,
        q.headVars.map val = outTuple ∧
        ∀ a ∈ q.body, a.subst val ∈ D.facts) := rfl

example (q1 q2 : CQ) (sigma : List InclusionDep) :
    ContainedUnder q1 q2 sigma =
      (∀ D : DBInstance, SatisfiesSigma D sigma →
        ∀ t : List Nat, EvalCQ q1 D t → EvalCQ q2 D t) := rfl

example (q1 : CQ) (sigma : List InclusionDep) (steps : Nat) :
    selfishChase q1 sigma steps = chaseFuel steps (canonicalModel q1) sigma := rfl

example (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat) (h : Nat → Nat) :
    IsSelfishHomomorphism q1 q2 sigma steps h =
      (q2.headVars.map h = q1.headVars ∧
       ∀ a ∈ q2.body, a.subst h ∈ (selfishChase q1 sigma steps).facts) := rfl

example (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat) (h : Nat → Nat) :
    checkSelfishHomBool q1 q2 sigma steps h =
      (eqBool (q2.headVars.map h) q1.headVars &&
       q2.body.all (fun a => atomMemBool (selfishChase q1 sigma steps).facts (a.subst h))) := rfl

example (s1 s2 : Store) :
    StoreEq s1 s2 = (∀ addr : Nat, s1 addr = s2 addr) := rfl

example (a b : FootprintAction) :
    FootprintsDisjoint a b =
      (resDisjoint a.writeSet b.writeSet &&
       resDisjoint a.writeSet b.readSet &&
       resDisjoint b.writeSet a.readSet) := rfl

example (a : FootprintAction) (rest : List FootprintAction) (s : Store) :
    execTrace [] s = s ∧
    execTrace (a :: rest) s = execTrace rest (a.step s) :=
  ⟨rfl, rfl⟩

/-! ## Theorem Family 1: Resource-Set Algebra & Constructive Inhabitation (`ChopTxIR`) -/

example (p q : TxPiece) :
    piecesConflict p q = piecesConflict q p :=
  piecesConflict_symm p q

example :
    ∃ g : SCGraph, g.pieces.length = 3 ∧ g.triggers.length = 1 :=
  exists_valid_finechop

/-! ## Theorem Family 2: Trigger-Expanded SC-Graphs, `CH1` Serializability & `BUG1` (`TriggerExpandedSCGraph`) -/

example (p : TxPiece) (triggers : List TriggerRule) :
    (∀ i, hasRes p.readSet i = true → hasRes (expandPiece p triggers).readSet i = true) ∧
    (∀ i, hasRes p.writeSet i = true → hasRes (expandPiece p triggers).writeSet i = true) ∧
    (p.mayAbort = true → (expandPiece p triggers).mayAbort = true) :=
  expandPiece_monotone p triggers

example (p q : TxPiece) (triggers : List TriggerRule)
    (hc : piecesConflict p q = true) :
    piecesConflict (expandPiece p triggers) (expandPiece q triggers) = true :=
  conflict_monotone_under_triggers p q triggers hc

example {pieces : List TxPiece} {σ : Nat → Nat}
    (cyc : TxConflictCycle pieces σ) :
    HasSCCycle pieces :=
  txConflictCycle_implies_scCycle cyc

example (g : SCGraph)
    (hacyc : ¬ HasSCCycle (expandWorkload g)) :
    ∀ σ : Nat → Nat, ¬ Nonempty (TxConflictCycle (expandWorkload g) σ) :=
  ch1_sc_acyclic_implies_serializable g hacyc

example (pieces : List TxPiece)
    (hsingle : ∀ u ∈ pieces, ∀ v ∈ pieces, u.txId = v.txId → u.id = v.id) :
    ¬ HasSCCycle pieces :=
  ch1_single_piece_per_tx_sc_acyclic pieces hsingle

example (g : SCGraph)
    (h : hasExpandedSCCycleBool g = true) :
    HasSCCycle (expandWorkload g) :=
  hasExpandedSCCycleBool_sound g h

example :
    hasSCCycleBool bug1Workload.pieces = false :=
  bug1_naive_misses_cycle

example :
    Nonempty (TxConflictCycle (expandWorkload bug1Workload) bug1Schedule) :=
  bug1_nonserializable_schedule_witness

/-! ## Theorem Family 3: `CH2` Rollback-First-Piece Atomicity, `CH3` Trigger-DAG Ranks & `BUG2`/`BUG3` (`RollbackAndTriggerDAG`) -/

example (pieces : List TxPiece) :
    isRollbackSafeBool pieces = true ↔ RollbackSafe pieces :=
  isRollbackSafeBool_iff pieces

example (g : SCGraph)
    (hsafe : RollbackSafe (expandWorkload g)) :
    ∀ p ∈ expandWorkload g, p.mayAbort = true → committedPrefixOnAbort p = 0 :=
  ch2_rollback_first_piece_atomicity g hsafe

example (g : SCGraph)
    (hsafe : RollbackSafe (expandWorkload g))
    (p : TxPiece) (hp : p ∈ g.pieces)
    (t : TriggerRule) (ht : t ∈ g.triggers)
    (hfires : triggerFiresOnSet p.writeSet t = true)
    (habort : t.mayAbort = true) :
    p.pieceIdx = 0 :=
  ch2_trigger_abort_forces_piece_zero g hsafe p hp t ht hfires habort

example (pieces : List TxPiece) :
    RollbackSafe (hoistToPieceZero pieces) :=
  ch2_hoist_to_piece_zero_restores_atomicity pieces

example :
    ¬ RollbackSafe (expandWorkload bug2LateRaiseAbortWorkload) :=
  bug2_late_raise_abort_refutation

example (edges : List (Nat × Nat)) (rank : Nat → Nat)
    (hrank : IsStrictRank edges rank) (u : Nat) (n : Nat) (hn : n ≥ 1) :
    ¬ CascadePath edges n u u :=
  ch3_strict_rank_implies_acyclic edges rank hrank u n hn

example (edges : List (Nat × Nat)) (rank : Nat → Nat) (D : Nat)
    (hrank : IsStrictRank edges rank) (hbound : ∀ u, rank u ≤ D)
    {n u v : Nat} (hpath : CascadePath edges n u v) :
    n ≤ D :=
  ch3_global_cascade_bound edges rank D hrank hbound hpath

example :
    ¬ ∃ rank : Nat → Nat, IsStrictRank [(0, 1), (1, 0)] rank :=
  bug3_mutual_trigger_cycle_no_rank

/-! ## Theorem Family 4: `CH4` Selfish-Model Query Containment & `BUG4` (`SelfishModelContainment`) -/

example (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat) (h : Nat → Nat) :
    checkSelfishHomBool q1 q2 sigma steps h = true ↔
    IsSelfishHomomorphism q1 q2 sigma steps h :=
  checkSelfishHomBool_iff q1 q2 sigma steps h

example (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (h : Nat → Nat)
    (hwf : ∀ k < steps, SigmaWellFormed (chaseFuel k (canonicalModel q1) sigma) sigma)
    (hhom : IsSelfishHomomorphism q1 q2 sigma steps h) :
    ContainedUnder q1 q2 sigma :=
  ch4_selfish_homomorphism_sound q1 q2 sigma steps h hwf hhom

example (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (hMsat : SatisfiesSigma (selfishChase q1 sigma steps) sigma)
    (hcont : ContainedUnder q1 q2 sigma) :
    EvalCQ q2 (selfishChase q1 sigma steps) q1.headVars :=
  ch4_selfish_model_complete q1 q2 sigma steps hMsat hcont

example (q1 q2 : CQ) (sigma : List InclusionDep)
    (M : DBInstance) (t : List Nat)
    (hMsat : SatisfiesSigma M sigma)
    (hq1 : EvalCQ q1 M t)
    (hnq2 : ¬ EvalCQ q2 M t) :
    ¬ ContainedUnder q1 q2 sigma :=
  ch4_countermodel_refutes_containment q1 q2 sigma M t hMsat hq1 hnq2

example :
    ¬ ContainedUnder cqBug4Q1 cqBug4Q2 [] :=
  bug4_unconstrained_selfish_countermodel

/-! ## Theorem Family 5: `CH5` Induction-Reduction Lipton Mover Linearizability, `BUG5` & `ATK-10` (`InductionReductionMovers`) -/

example (a b : FootprintAction)
    (hdisj : FootprintsDisjoint a b = true) (s : Store) :
    StoreEq (b.step (a.step s)) (a.step (b.step s)) :=
  disjoint_footprint_commute a b hdisj s

example (r n l : FootprintAction)
    (mid1 mid2 : List FootprintAction)
    (hr : ∀ b ∈ mid1, FootprintsDisjoint r b = true)
    (hl : ∀ b ∈ mid2, FootprintsDisjoint b l = true)
    (s : Store) :
    StoreEq
      (execTrace ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) s)
      (execTrace (mid1 ++ [r, n, l] ++ mid2) s) :=
  ch5_induction_reduction_linearizable r n l mid1 mid2 hr hl s

example (K : Nat) (hK : K ≥ 1)
    (r n l : FootprintAction)
    (htid : r.tid < K ∧ n.tid = r.tid ∧ l.tid = r.tid)
    (mid1 mid2 : List FootprintAction)
    (hr : ∀ b ∈ mid1, FootprintsDisjoint r b = true)
    (hl : ∀ b ∈ mid2, FootprintsDisjoint b l = true)
    (s : Store) :
    StoreEq
      (execTrace ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) s)
      (execTrace (mid1 ++ [r, n, l] ++ mid2) s) :=
  ch5_unbounded_threads_invariant K hK r n l htid mid1 mid2 hr hl s

example :
    ¬ StoreEq
      (execTrace [bug5ActReadXWriteY, bug5ActWriteX99] zeroStore)
      (execTrace [bug5ActWriteX99, bug5ActReadXWriteY] zeroStore) :=
  bug5_nonmover_promotion_refutation

example :
    ¬ StoreEq
      (execTrace [actSplitCheckWrite, actVersionBump] zeroStore)
      (execTrace [actVersionBump, actSplitCheckWrite] zeroStore) :=
  bug5_split_check_then_act_refutation

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'ChopCert.piecesConflict_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.piecesConflict_symm

/-- info: 'ChopCert.exists_valid_finechop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.exists_valid_finechop

/-- info: 'ChopCert.expandPiece_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.expandPiece_monotone

/-- info: 'ChopCert.conflict_monotone_under_triggers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.conflict_monotone_under_triggers

/-- info: 'ChopCert.txConflictCycle_implies_scCycle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.txConflictCycle_implies_scCycle

/-- info: 'ChopCert.ch1_sc_acyclic_implies_serializable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch1_sc_acyclic_implies_serializable

/-- info: 'ChopCert.ch1_single_piece_per_tx_sc_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch1_single_piece_per_tx_sc_acyclic

/-- info: 'ChopCert.hasExpandedSCCycleBool_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.hasExpandedSCCycleBool_sound

/-- info: 'ChopCert.bug1_naive_misses_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug1_naive_misses_cycle

/-- info: 'ChopCert.bug1_nonserializable_schedule_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug1_nonserializable_schedule_witness

/-- info: 'ChopCert.isRollbackSafeBool_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.isRollbackSafeBool_iff

/-- info: 'ChopCert.ch2_rollback_first_piece_atomicity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch2_rollback_first_piece_atomicity

/-- info: 'ChopCert.ch2_trigger_abort_forces_piece_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch2_trigger_abort_forces_piece_zero

/-- info: 'ChopCert.ch2_hoist_to_piece_zero_restores_atomicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch2_hoist_to_piece_zero_restores_atomicity

/-- info: 'ChopCert.bug2_late_raise_abort_refutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug2_late_raise_abort_refutation

/-- info: 'ChopCert.ch3_strict_rank_implies_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch3_strict_rank_implies_acyclic

/-- info: 'ChopCert.ch3_global_cascade_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch3_global_cascade_bound

/-- info: 'ChopCert.bug3_mutual_trigger_cycle_no_rank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug3_mutual_trigger_cycle_no_rank

/-- info: 'ChopCert.checkSelfishHomBool_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.checkSelfishHomBool_iff

/-- info: 'ChopCert.ch4_selfish_homomorphism_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch4_selfish_homomorphism_sound

/-- info: 'ChopCert.ch4_selfish_model_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch4_selfish_model_complete

/-- info: 'ChopCert.ch4_countermodel_refutes_containment' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch4_countermodel_refutes_containment

/-- info: 'ChopCert.bug4_unconstrained_selfish_countermodel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug4_unconstrained_selfish_countermodel

/-- info: 'ChopCert.disjoint_footprint_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.disjoint_footprint_commute

/-- info: 'ChopCert.ch5_induction_reduction_linearizable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch5_induction_reduction_linearizable

/-- info: 'ChopCert.ch5_unbounded_threads_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.ch5_unbounded_threads_invariant

/-- info: 'ChopCert.bug5_nonmover_promotion_refutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug5_nonmover_promotion_refutation

/-- info: 'ChopCert.bug5_split_check_then_act_refutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChopCert.bug5_split_check_then_act_refutation

end ChopCert.Challenge
