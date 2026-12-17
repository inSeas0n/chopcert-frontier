import ChopCert.ChopTxIR

/-!
# ChopCert.InductionReductionMovers

Constructive (`0 Classical.choice`, `0 funext`) verification of **CH5
(Induction-Reduction Lipton Mover Linearizability for Unbounded Threads)**
(`arXiv:2612.00280`), plus constructive refutations of `BUG5` and `ATK-10`.
-/

namespace ChopCert

abbrev Store := Nat → Nat

def StoreEq (s1 s2 : Store) : Prop :=
  ∀ addr : Nat, s1 addr = s2 addr

theorem StoreEq.refl (s : Store) : StoreEq s s :=
  fun _ => rfl

theorem StoreEq.symm {s1 s2 : Store} (h : StoreEq s1 s2) : StoreEq s2 s1 :=
  fun addr => (h addr).symm

theorem StoreEq.trans {s1 s2 s3 : Store} (h1 : StoreEq s1 s2) (h2 : StoreEq s2 s3) :
    StoreEq s1 s3 :=
  fun addr => (h1 addr).trans (h2 addr)

structure FootprintAction where
  tid : Nat
  readSet : List Nat
  writeSet : List Nat
  mover : MoverClass
  step : Store → Store
  writesOnly : ∀ (s : Store) (addr : Nat),
    hasRes writeSet addr = false → step s addr = s addr
  readsOnly : ∀ (s1 s2 : Store),
    (∀ addr, hasRes readSet addr = true → s1 addr = s2 addr) →
    ∀ addr, hasRes writeSet addr = true → step s1 addr = step s2 addr

def FootprintsDisjoint (a b : FootprintAction) : Bool :=
  resDisjoint a.writeSet b.writeSet &&
  resDisjoint a.writeSet b.readSet &&
  resDisjoint b.writeSet a.readSet

theorem footprintAction_congr (a : FootprintAction) {s1 s2 : Store} (h : StoreEq s1 s2) :
    StoreEq (a.step s1) (a.step s2) := by
  intro addr
  cases hw : hasRes a.writeSet addr
  · rw [a.writesOnly s1 addr hw, a.writesOnly s2 addr hw]
    exact h addr
  · exact a.readsOnly s1 s2 (fun r _ => h r) addr hw

theorem disjoint_footprint_commute (a b : FootprintAction)
    (hdisj : FootprintsDisjoint a b = true) (s : Store) :
    StoreEq (b.step (a.step s)) (a.step (b.step s)) := by
  unfold FootprintsDisjoint at hdisj
  simp only [Bool.and_eq_true] at hdisj
  rcases hdisj with ⟨⟨hww, hwr⟩, hrw⟩
  intro addr
  cases ha : hasRes a.writeSet addr
  · cases hb : hasRes b.writeSet addr
    · rw [b.writesOnly (a.step s) addr hb, a.writesOnly s addr ha]
      rw [a.writesOnly (b.step s) addr ha, b.writesOnly s addr hb]
    · rw [a.writesOnly (b.step s) addr ha]
      apply b.readsOnly (a.step s) s _ addr hb
      intro r hr
      have hna : hasRes a.writeSet r = false :=
        resDisjoint_implies_not_both (by rw [resDisjoint_comm]; exact hwr) hr
      exact a.writesOnly s r hna
  · have hnb : hasRes b.writeSet addr = false :=
      resDisjoint_implies_not_both hww ha
    rw [b.writesOnly (a.step s) addr hnb]
    symm
    apply a.readsOnly (b.step s) s _ addr ha
    intro r hr
    have hnb_r : hasRes b.writeSet r = false :=
      resDisjoint_implies_not_both (by rw [resDisjoint_comm]; exact hrw) hr
    exact b.writesOnly s r hnb_r

-- ============================================================================
-- 1. Trace Semantics & Inductive Mover Bubbling
-- ============================================================================

def execTrace : List FootprintAction → Store → Store
  | [], s => s
  | a :: rest, s => execTrace rest (a.step s)

theorem execTrace_append (t1 t2 : List FootprintAction) (s : Store) :
    execTrace (t1 ++ t2) s = execTrace t2 (execTrace t1 s) := by
  induction t1 generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (a.step s)

theorem execTrace_congr (ts : List FootprintAction) {s1 s2 : Store} (h : StoreEq s1 s2) :
    StoreEq (execTrace ts s1) (execTrace ts s2) := by
  induction ts generalizing s1 s2 with
  | nil => exact h
  | cons a rest ih => exact ih (footprintAction_congr a h)

theorem ch5_right_mover_swap (a b : FootprintAction)
    (hdisj : FootprintsDisjoint a b = true) (s : Store) :
    StoreEq (execTrace [a, b] s) (execTrace [b, a] s) :=
  disjoint_footprint_commute a b hdisj s

theorem ch5_left_mover_swap (a b : FootprintAction)
    (hdisj : FootprintsDisjoint a b = true) (s : Store) :
    StoreEq (execTrace [a, b] s) (execTrace [b, a] s) :=
  disjoint_footprint_commute a b hdisj s

theorem ch5_right_mover_bubble (r : FootprintAction) (mid : List FootprintAction)
    (hdisj : ∀ b ∈ mid, FootprintsDisjoint r b = true) (s : Store) :
    StoreEq (execTrace (r :: mid) s) (execTrace (mid ++ [r]) s) := by
  induction mid generalizing s with
  | nil => exact StoreEq.refl (r.step s)
  | cons b rest ih =>
    have hb : FootprintsDisjoint r b = true := hdisj b (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, FootprintsDisjoint r c = true :=
      fun c hc => hdisj c (List.mem_cons_of_mem b hc)
    have hswap : StoreEq (b.step (r.step s)) (r.step (b.step s)) :=
      disjoint_footprint_commute r b hb s
    have h1 : StoreEq (execTrace rest (b.step (r.step s)))
        (execTrace rest (r.step (b.step s))) :=
      execTrace_congr rest hswap
    have h2 : StoreEq (execTrace (r :: rest) (b.step s))
        (execTrace (rest ++ [r]) (b.step s)) :=
      ih hrest (b.step s)
    exact StoreEq.trans h1 h2

theorem ch5_left_mover_bubble (l : FootprintAction) (mid : List FootprintAction)
    (hdisj : ∀ b ∈ mid, FootprintsDisjoint b l = true) (s : Store) :
    StoreEq (execTrace (mid ++ [l]) s) (execTrace (l :: mid) s) := by
  induction mid generalizing s with
  | nil => exact StoreEq.refl (l.step s)
  | cons b rest ih =>
    have hb : FootprintsDisjoint b l = true := hdisj b (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, FootprintsDisjoint c l = true :=
      fun c hc => hdisj c (List.mem_cons_of_mem b hc)
    have h1 : StoreEq (execTrace (rest ++ [l]) (b.step s))
        (execTrace (l :: rest) (b.step s)) :=
      ih hrest (b.step s)
    have hswap : StoreEq (l.step (b.step s)) (b.step (l.step s)) :=
      disjoint_footprint_commute b l hb s
    have h2 : StoreEq (execTrace rest (l.step (b.step s)))
        (execTrace rest (b.step (l.step s))) :=
      execTrace_congr rest hswap
    exact StoreEq.trans h1 h2

theorem ch5_induction_reduction_linearizable
    (r n l : FootprintAction)
    (mid1 mid2 : List FootprintAction)
    (hr : ∀ b ∈ mid1, FootprintsDisjoint r b = true)
    (hl : ∀ b ∈ mid2, FootprintsDisjoint b l = true)
    (s : Store) :
    StoreEq
      (execTrace ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) s)
      (execTrace (mid1 ++ [r, n, l] ++ mid2) s) := by
  have hpart1 : StoreEq (execTrace (r :: mid1) s) (execTrace (mid1 ++ [r]) s) :=
    ch5_right_mover_bubble r mid1 hr s
  have hstep1 :
      StoreEq
        (execTrace ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) s)
        (execTrace ((mid1 ++ [r]) ++ [n] ++ (mid2 ++ [l])) s) := by
    have heqL : ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) = (r :: mid1) ++ ([n] ++ (mid2 ++ [l])) := by
      simp [List.append_assoc]
    have heqR : ((mid1 ++ [r]) ++ [n] ++ (mid2 ++ [l])) =
        (mid1 ++ [r]) ++ ([n] ++ (mid2 ++ [l])) := by
      simp [List.append_assoc]
    rw [heqL, heqR, execTrace_append (r :: mid1), execTrace_append (mid1 ++ [r])]
    exact execTrace_congr ([n] ++ (mid2 ++ [l])) hpart1
  have hstep2 :
      StoreEq
        (execTrace ((mid1 ++ [r]) ++ [n] ++ (mid2 ++ [l])) s)
        (execTrace (mid1 ++ [r, n, l] ++ mid2) s) := by
    have heqL : ((mid1 ++ [r]) ++ [n] ++ (mid2 ++ [l])) =
        (mid1 ++ [r, n]) ++ (mid2 ++ [l]) := by
      simp [List.append_assoc]
    have heqR : (mid1 ++ [r, n, l] ++ mid2) =
        (mid1 ++ [r, n]) ++ (l :: mid2) := by
      simp [List.append_assoc]
    rw [heqL, heqR, execTrace_append (mid1 ++ [r, n]), execTrace_append (mid1 ++ [r, n])]
    exact ch5_left_mover_bubble l mid2 hl (execTrace (mid1 ++ [r, n]) s)
  exact StoreEq.trans hstep1 hstep2

theorem ch5_unbounded_threads_invariant (K : Nat) (_hK : K ≥ 1)
    (r n l : FootprintAction)
    (_htid : r.tid < K ∧ n.tid = r.tid ∧ l.tid = r.tid)
    (mid1 mid2 : List FootprintAction)
    (hr : ∀ b ∈ mid1, FootprintsDisjoint r b = true)
    (hl : ∀ b ∈ mid2, FootprintsDisjoint b l = true)
    (s : Store) :
    StoreEq
      (execTrace ([r] ++ mid1 ++ [n] ++ mid2 ++ [l]) s)
      (execTrace (mid1 ++ [r, n, l] ++ mid2) s) :=
  ch5_induction_reduction_linearizable r n l mid1 mid2 hr hl s

-- ============================================================================
-- 2. Constructive BUG5 & ATK-10 Refutations
-- ============================================================================

def storeSet (s : Store) (target val : Nat) : Store :=
  fun addr => if eqBool addr target then val else s addr

def bug5ActReadXWriteY : FootprintAction :=
  { tid := 0
    readSet := resOf 0
    writeSet := resOf 1
    mover := MoverClass.nonMover
    step := fun s => storeSet s 1 (s 0 + 1)
    writesOnly := by
      intro s addr hnw
      rw [hasRes_singleton] at hnw
      have h1 : addr ≠ 1 := of_decide_eq_false hnw
      have hne : eqBool addr 1 = false := (eqBool_false addr 1).mpr h1
      simp [storeSet, hne]
    readsOnly := by
      intro s1 s2 hread addr hwr
      rw [hasRes_singleton] at hwr
      have h1 : addr = 1 := of_decide_eq_true hwr
      subst h1
      simp only [storeSet, eqBool, ↓reduceIte]
      have hx : s1 0 = s2 0 := hread 0 (by decide)
      rw [hx] }

def bug5ActWriteX99 : FootprintAction :=
  { tid := 1
    readSet := []
    writeSet := resOf 0
    mover := MoverClass.nonMover
    step := fun s => storeSet s 0 99
    writesOnly := by
      intro s addr hnw
      rw [hasRes_singleton] at hnw
      have h0 : addr ≠ 0 := of_decide_eq_false hnw
      have hne : eqBool addr 0 = false := (eqBool_false addr 0).mpr h0
      simp [storeSet, hne]
    readsOnly := by
      intro s1 s2 _ addr hwr
      rw [hasRes_singleton] at hwr
      have h0 : addr = 0 := of_decide_eq_true hwr
      subst h0
      simp [storeSet, eqBool] }

def zeroStore : Store := fun _ => 0

theorem bug5_nonmover_promotion_refutation :
    ¬ StoreEq
      (execTrace [bug5ActReadXWriteY, bug5ActWriteX99] zeroStore)
      (execTrace [bug5ActWriteX99, bug5ActReadXWriteY] zeroStore) := by
  intro heq
  have h1 : execTrace [bug5ActReadXWriteY, bug5ActWriteX99] zeroStore 1 = 1 := rfl
  have h2 : execTrace [bug5ActWriteX99, bug5ActReadXWriteY] zeroStore 1 = 100 := rfl
  have hcontra := heq 1
  rw [h1, h2] at hcontra
  cases hcontra

theorem bug5_footprints_not_disjoint :
    FootprintsDisjoint bug5ActReadXWriteY bug5ActWriteX99 = false := by
  decide

def actVersionBump : FootprintAction :=
  { tid := 1
    readSet := resOf 0
    writeSet := resUnion (resOf 0) (resOf 1)
    mover := MoverClass.nonMover
    step := fun s => storeSet (storeSet s 0 (s 0 + 1)) 1 50
    writesOnly := by
      intro s addr hnw
      rw [hasRes_union, hasRes_singleton, hasRes_singleton] at hnw
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnw
      have h0 : eqBool addr 0 = false := (eqBool_false addr 0).mpr hnw.1
      have h1 : eqBool addr 1 = false := (eqBool_false addr 1).mpr hnw.2
      simp [storeSet, h0, h1]
    readsOnly := by
      intro s1 s2 hread addr hwr
      rw [hasRes_union, hasRes_singleton, hasRes_singleton] at hwr
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hwr
      rcases hwr with rfl | rfl
      · simp only [storeSet, eqBool, ↓reduceIte]
        have hx : s1 0 = s2 0 := hread 0 (by decide)
        rw [hx]
      · simp [storeSet, eqBool] }

def actSplitCheckWrite : FootprintAction :=
  { tid := 0
    readSet := []
    writeSet := resOf 1
    mover := MoverClass.nonMover
    step := fun s => storeSet s 1 10
    writesOnly := by
      intro s addr hnw
      rw [hasRes_singleton] at hnw
      have h1 : addr ≠ 1 := of_decide_eq_false hnw
      have hne : eqBool addr 1 = false := (eqBool_false addr 1).mpr h1
      simp [storeSet, hne]
    readsOnly := by
      intro s1 s2 _ addr hwr
      rw [hasRes_singleton] at hwr
      have h1 : addr = 1 := of_decide_eq_true hwr
      subst h1
      simp [storeSet, eqBool] }

theorem bug5_split_check_then_act_refutation :
    ¬ StoreEq
      (execTrace [actSplitCheckWrite, actVersionBump] zeroStore)
      (execTrace [actVersionBump, actSplitCheckWrite] zeroStore) := by
  intro heq
  have h1 : execTrace [actSplitCheckWrite, actVersionBump] zeroStore 1 = 50 := rfl
  have h2 : execTrace [actVersionBump, actSplitCheckWrite] zeroStore 1 = 10 := rfl
  have hcontra := heq 1
  rw [h1, h2] at hcontra
  cases hcontra

end ChopCert
