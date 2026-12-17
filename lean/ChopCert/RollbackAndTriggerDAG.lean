import ChopCert.ChopTxIR
import ChopCert.TriggerExpandedSCGraph

/-!
# ChopCert.RollbackAndTriggerDAG

Constructive (`0 Classical.choice`) verification of:
- **CH2 (Rollback-First-Piece Atomicity)** & `BUG2` / `ATK-04` refutations
- **CH3 (Trigger-Cascade DAG Strict `Nat` Rank Termination)** & `BUG3` / `ATK-06` refutations
-/

namespace ChopCert

-- ============================================================================
-- 1. CH2: Rollback-First-Piece Atomicity
-- ============================================================================

@[inline] def committedPrefixOnAbort (p : TxPiece) : Nat :=
  p.pieceIdx

def RollbackSafe (pieces : List TxPiece) : Prop :=
  ∀ p ∈ pieces, p.mayAbort = true → p.pieceIdx = 0

def isRollbackSafeBool (pieces : List TxPiece) : Bool :=
  pieces.all (fun p => !p.mayAbort || eqBool p.pieceIdx 0)

def isExpandedRollbackSafeBool (g : SCGraph) : Bool :=
  isRollbackSafeBool (expandWorkload g)

theorem isRollbackSafeBool_iff (pieces : List TxPiece) :
    isRollbackSafeBool pieces = true ↔ RollbackSafe pieces := by
  unfold isRollbackSafeBool RollbackSafe
  rw [List.all_eq_true]
  constructor
  · intro h p hp ha
    have h1 := h p hp
    simp only [ha, Bool.not_true, Bool.false_or, eqBool_true] at h1
    exact h1
  · intro h p hp
    cases ha : p.mayAbort
    · simp
    · simp [h p hp ha, eqBool]

/-- **CH2 (Rollback-First-Piece Atomicity):**
    If a trigger-expanded workload satisfies `RollbackSafe`, then every aborting
    piece leaks `0` committed pieces. -/
theorem ch2_rollback_first_piece_atomicity (g : SCGraph)
    (hsafe : RollbackSafe (expandWorkload g)) :
    ∀ p ∈ expandWorkload g, p.mayAbort = true → committedPrefixOnAbort p = 0 := by
  intro p hp ha
  exact hsafe p hp ha

private theorem foldl_abort_if_trigger_fires (triggers : List TriggerRule) (p : TxPiece)
    (t : TriggerRule) (ht : t ∈ triggers)
    (hfires : triggerFiresOnSet p.writeSet t = true)
    (habort : t.mayAbort = true) :
    (expandPieceOnce p triggers).mayAbort = true := by
  unfold expandPieceOnce
  induction triggers generalizing p with
  | nil => cases ht
  | cons hd tl ih =>
    dsimp only [List.foldl]
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · simp only [hfires, ↓reduceIte]
      have hmon := foldl_expand_monotone_abort tl
        { p with
          readSet := resUnion p.readSet t.readSet
          writeSet := resUnion p.writeSet t.writeSet
          mayAbort := p.mayAbort || t.mayAbort }
      exact hmon (by simp [habort])
    · by_cases hhd : triggerFiresOnSet p.writeSet hd = true
      · simp only [hhd, ↓reduceIte]
        let p' : TxPiece :=
          { p with
            readSet := resUnion p.readSet hd.readSet
            writeSet := resUnion p.writeSet hd.writeSet
            mayAbort := p.mayAbort || hd.mayAbort }
        have hf' : triggerFiresOnSet p'.writeSet t = true := by
          unfold triggerFiresOnSet at hfires ⊢
          show hasRes (resUnion p.writeSet hd.writeSet) t.srcTable = true
          rw [hasRes_union, hfires]; rfl
        exact ih p' hmem hf'
      · simp only [hhd, Bool.false_eq_true, ↓reduceIte]
        exact ih p hmem hfires
where
  foldl_expand_monotone_abort (ts : List TriggerRule) (q : TxPiece) (hq : q.mayAbort = true) :
      (ts.foldl
        (fun acc tr =>
          if triggerFiresOnSet acc.writeSet tr then
            { acc with
              readSet := resUnion acc.readSet tr.readSet
              writeSet := resUnion acc.writeSet tr.writeSet
              mayAbort := acc.mayAbort || tr.mayAbort }
          else acc) q).mayAbort = true := by
    induction ts generalizing q with
    | nil => exact hq
    | cons x xs ihx =>
      dsimp only [List.foldl]
      by_cases hx : triggerFiresOnSet q.writeSet x = true
      · simp only [hx, ↓reduceIte]
        exact ihx _ (by simp [hq])
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact ihx q hq

theorem ch2_trigger_abort_forces_piece_zero (g : SCGraph)
    (hsafe : RollbackSafe (expandWorkload g))
    (p : TxPiece) (hp : p ∈ g.pieces)
    (t : TriggerRule) (ht : t ∈ g.triggers)
    (hfires : triggerFiresOnSet p.writeSet t = true)
    (habort : t.mayAbort = true) :
    p.pieceIdx = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, g.triggers.length = k + 1 := by
    cases htr : g.triggers with
    | nil => rw [htr] at ht; cases ht
    | cons _ tl => exact ⟨tl.length, rfl⟩
  have honce : (expandPieceOnce p g.triggers).mayAbort = true :=
    foldl_abort_if_trigger_fires g.triggers p t ht hfires habort
  have hexp_abort : (expandPiece p g.triggers).mayAbort = true := by
    unfold expandPiece
    rw [hk]
    simp only [expandPieceFuel]
    exact expandPieceFuel_abort_mono k (expandPieceOnce p g.triggers) g.triggers honce
  have hexp_mem : expandPiece p g.triggers ∈ expandWorkload g :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  have hzero := hsafe (expandPiece p g.triggers) hexp_mem hexp_abort
  have hids := expandPiece_ids p g.triggers
  rw [hids.2.2] at hzero
  exact hzero
where
  expandPieceFuel_abort_mono (fuel : Nat) (q : TxPiece) (ts : List TriggerRule)
      (hq : q.mayAbort = true) :
      (expandPieceFuel fuel q ts).mayAbort = true := by
    induction fuel generalizing q with
    | zero => exact hq
    | succ m ihm =>
      simp only [expandPieceFuel]
      apply ihm
      exact foldl_abort_mono ts q hq
  foldl_abort_mono (ts : List TriggerRule) (q : TxPiece) (hq : q.mayAbort = true) :
      (expandPieceOnce q ts).mayAbort = true := by
    unfold expandPieceOnce
    induction ts generalizing q with
    | nil => exact hq
    | cons x xs ihx =>
      dsimp only [List.foldl]
      by_cases hx : triggerFiresOnSet q.writeSet x = true
      · simp only [hx, ↓reduceIte]
        exact ihx _ (by simp [hq])
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact ihx q hq

def hoistToPieceZero (pieces : List TxPiece) : List TxPiece :=
  pieces.map (fun p => { p with pieceIdx := 0 })

theorem ch2_hoist_to_piece_zero_restores_atomicity (pieces : List TxPiece) :
    RollbackSafe (hoistToPieceZero pieces) := by
  intro p hp _
  simp only [hoistToPieceZero, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  rfl

def bug2LateRaiseAbortWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 1, writeSet := resOf 1,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 2, txId := 0, pieceIdx := 2, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers :=
      [ { id := 0, timing := Timing.before, event := DmlEvent.update,
          srcTable := 2, readSet := resOf 2, writeSet := [],
          mayAbort := true } ] }

theorem bug2_late_raise_abort_refutation :
    ¬ RollbackSafe (expandWorkload bug2LateRaiseAbortWorkload) := by
  intro hsafe
  have hbool : isExpandedRollbackSafeBool bug2LateRaiseAbortWorkload = true :=
    (isRollbackSafeBool_iff _).mpr hsafe
  have hfalse : isExpandedRollbackSafeBool bug2LateRaiseAbortWorkload = false := by decide
  rw [hfalse] at hbool
  cases hbool

def bug2LateFkAbortWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 1, writeSet := resOf 1,
          mayAbort := true, mover := MoverClass.nonMover }
      ]
    triggers := [] }

theorem bug2_late_fk_abort_refutation :
    ¬ RollbackSafe (expandWorkload bug2LateFkAbortWorkload) := by
  intro hsafe
  have hbool : isExpandedRollbackSafeBool bug2LateFkAbortWorkload = true :=
    (isRollbackSafeBool_iff _).mpr hsafe
  have hfalse : isExpandedRollbackSafeBool bug2LateFkAbortWorkload = false := by decide
  rw [hfalse] at hbool
  cases hbool

-- ============================================================================
-- 2. CH3: Trigger-Cascade DAG Strict `Nat` Rank Termination
-- ============================================================================

def triggerCascadeEdges (triggers : List TriggerRule) : List (Nat × Nat) :=
  triggers.flatMap (fun u =>
    triggers.filterMap (fun v =>
      if triggerFiresOnSet u.writeSet v then some (u.id, v.id) else none))

def IsStrictRank (edges : List (Nat × Nat)) (rank : Nat → Nat) : Prop :=
  ∀ e ∈ edges, rank e.1 > rank e.2

def checkStrictRankBool (edges : List (Nat × Nat)) (rank : Nat → Nat) : Bool :=
  edges.all (fun e => decide (rank e.1 > rank e.2))

theorem checkStrictRankBool_iff (edges : List (Nat × Nat)) (rank : Nat → Nat) :
    checkStrictRankBool edges rank = true ↔ IsStrictRank edges rank := by
  unfold checkStrictRankBool IsStrictRank
  rw [List.all_eq_true]
  constructor
  · intro h e he
    exact of_decide_eq_true (h e he)
  · intro h e he
    exact decide_eq_true (h e he)

inductive CascadePath (edges : List (Nat × Nat)) : Nat → Nat → Nat → Prop where
  | zero (u : Nat) : CascadePath edges 0 u u
  | step {n u w v : Nat} (he : (u, w) ∈ edges) (hrest : CascadePath edges n w v) :
      CascadePath edges (n + 1) u v

theorem ch3_cascade_path_rank_drop (edges : List (Nat × Nat)) (rank : Nat → Nat)
    (hrank : IsStrictRank edges rank) :
    ∀ {n u v}, CascadePath edges n u v → rank u ≥ rank v + n := by
  intro n u v hpath
  induction hpath with
  | zero u' => exact Nat.le_refl (rank u')
  | @step _ u' w' _ he _ ih =>
    have hstep : rank w' < rank u' := hrank (u', w') he
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hstep)

theorem ch3_strict_rank_no_self_loop (edges : List (Nat × Nat)) (rank : Nat → Nat)
    (hrank : IsStrictRank edges rank) (u : Nat) :
    (u, u) ∉ edges := by
  intro hmem
  exact Nat.lt_irrefl (rank u) (hrank (u, u) hmem)

theorem ch3_strict_rank_implies_acyclic (edges : List (Nat × Nat)) (rank : Nat → Nat)
    (hrank : IsStrictRank edges rank) (u : Nat) (n : Nat) (hn : n ≥ 1) :
    ¬ CascadePath edges n u u := by
  intro hcyc
  have hdrop : rank u + n ≤ rank u := ch3_cascade_path_rank_drop edges rank hrank hcyc
  have hlt : rank u < rank u + n := Nat.lt_add_of_pos_right hn
  exact Nat.lt_irrefl (rank u) (Nat.lt_of_lt_of_le hlt hdrop)

theorem ch3_cascade_depth_bounded (edges : List (Nat × Nat)) (rank : Nat → Nat)
    (hrank : IsStrictRank edges rank) {n u v : Nat}
    (hpath : CascadePath edges n u v) :
    n ≤ rank u := by
  have hdrop : rank v + n ≤ rank u := ch3_cascade_path_rank_drop edges rank hrank hpath
  exact Nat.le_trans (Nat.le_add_left n (rank v)) hdrop

theorem ch3_global_cascade_bound (edges : List (Nat × Nat)) (rank : Nat → Nat) (D : Nat)
    (hrank : IsStrictRank edges rank) (hbound : ∀ u, rank u ≤ D)
    {n u v : Nat} (hpath : CascadePath edges n u v) :
    n ≤ D :=
  Nat.le_trans (ch3_cascade_depth_bounded edges rank hrank hpath) (hbound u)

theorem bug3_mutual_trigger_cycle_no_rank :
    ¬ ∃ rank : Nat → Nat, IsStrictRank [(0, 1), (1, 0)] rank := by
  rintro ⟨rank, hrank⟩
  have h01 : rank 1 < rank 0 := hrank (0, 1) (List.mem_cons_self ..)
  have h10 : rank 0 < rank 1 := hrank (1, 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact Nat.lt_irrefl (rank 0) (Nat.lt_trans h10 h01)

theorem bug3_self_trigger_no_rank :
    ¬ ∃ rank : Nat → Nat, IsStrictRank [(0, 0)] rank := by
  rintro ⟨rank, hrank⟩
  exact ch3_strict_rank_no_self_loop [(0, 0)] rank hrank 0 (List.mem_cons_self ..)

end ChopCert
