import ChopCert.ChopTxIR

/-!
# ChopCert.TriggerExpandedSCGraph

Trigger-expanded conflict closure `C_exp ∪ C_trig`, exact SC-cycle
characterization, **CH1 (SC-Acyclicity ⇒ Conflict-Serializability)**,
minimal coalescing safety, and constructive refutations of `BUG1`
(2-tx hidden trigger SC-cycle and 3-tx transitive trigger cycle).
Strictly constructive (`0 Classical.choice`).
-/

namespace ChopCert

-- ============================================================================
-- 0. Zero-Axiom List Helpers (avoiding `List.getLast` Classical.choice)
-- ============================================================================

/-- Pure structural last element of a non-empty list (0 axioms). -/
def getLastPure {α : Type} : (l : List α) → l ≠ [] → α
  | [], h => False.elim (h rfl)
  | [x], _ => x
  | _ :: y :: ys, _ => getLastPure (y :: ys) (List.cons_ne_nil y ys)

/-- Pure structural head element of a non-empty list (0 axioms). -/
def headPure {α : Type} : (l : List α) → l ≠ [] → α
  | [], h => False.elim (h rfl)
  | x :: _, _ => x

private theorem headPure_eq_getElem {α : Type} (l : List α) (h : l ≠ []) :
    headPure l h = l[0]'(List.length_pos_iff.mpr h) := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem getLastPure_eq_getElem {α : Type} (l : List α) (h : l ≠ []) :
    getLastPure l h = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) (Nat.zero_lt_one)) := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      exact ih hne

private theorem getLastPure_cons {α : Type} (x : α) (xs : List α)
    (h1 : x :: xs ≠ []) (h2 : xs ≠ []) :
    getLastPure (x :: xs) h1 = getLastPure xs h2 := by
  cases xs with
  | nil => exact False.elim (h2 rfl)
  | cons _ _ => rfl

private theorem getLastPure_append {α : Type} (l1 l2 : List α) (h12 : l1 ++ l2 ≠ []) (h2 : l2 ≠ []) :
    getLastPure (l1 ++ l2) h12 = getLastPure l2 h2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    have hne : xs ++ l2 ≠ [] := by
      intro hempty
      have hlen : (xs ++ l2).length = 0 := by rw [hempty]; rfl
      rw [List.length_append] at hlen
      have hpos : 0 < l2.length := List.length_pos_iff.mpr h2
      have hle : l2.length ≤ xs.length + l2.length := Nat.le_add_left _ _
      rw [hlen] at hle
      exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle)
    exact (getLastPure_cons x (xs ++ l2) h12 hne).trans (ih hne)

-- ============================================================================
-- 1. Monotonicity & Preservation of Trigger Expansion
-- ============================================================================

private theorem foldl_expand_preserves_ids (triggers : List TriggerRule) (p : TxPiece) :
    let q := triggers.foldl
      (fun acc t =>
        if triggerFiresOnSet acc.writeSet t then
          { acc with
            readSet := resUnion acc.readSet t.readSet
            writeSet := resUnion acc.writeSet t.writeSet
            mayAbort := acc.mayAbort || t.mayAbort }
        else acc) p
    q.id = p.id ∧ q.txId = p.txId ∧ q.pieceIdx = p.pieceIdx := by
  induction triggers generalizing p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons t ts ih =>
    dsimp only [List.foldl]
    by_cases hf : triggerFiresOnSet p.writeSet t = true
    · simp only [hf, ↓reduceIte]
      exact ih { p with
        readSet := resUnion p.readSet t.readSet
        writeSet := resUnion p.writeSet t.writeSet
        mayAbort := p.mayAbort || t.mayAbort }
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih p

theorem expandPieceOnce_ids (p : TxPiece) (triggers : List TriggerRule) :
    (expandPieceOnce p triggers).id = p.id ∧
    (expandPieceOnce p triggers).txId = p.txId ∧
    (expandPieceOnce p triggers).pieceIdx = p.pieceIdx :=
  foldl_expand_preserves_ids triggers p

theorem expandPieceFuel_ids (fuel : Nat) (p : TxPiece) (triggers : List TriggerRule) :
    (expandPieceFuel fuel p triggers).id = p.id ∧
    (expandPieceFuel fuel p triggers).txId = p.txId ∧
    (expandPieceFuel fuel p triggers).pieceIdx = p.pieceIdx := by
  induction fuel generalizing p with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have h1 := expandPieceOnce_ids p triggers
    have h2 := ih (expandPieceOnce p triggers)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem expandPiece_ids (p : TxPiece) (triggers : List TriggerRule) :
    (expandPiece p triggers).id = p.id ∧
    (expandPiece p triggers).txId = p.txId ∧
    (expandPiece p triggers).pieceIdx = p.pieceIdx :=
  expandPieceFuel_ids triggers.length p triggers

private theorem foldl_expand_monotone (triggers : List TriggerRule) (p : TxPiece) :
    let q := triggers.foldl
      (fun acc t =>
        if triggerFiresOnSet acc.writeSet t then
          { acc with
            readSet := resUnion acc.readSet t.readSet
            writeSet := resUnion acc.writeSet t.writeSet
            mayAbort := acc.mayAbort || t.mayAbort }
        else acc) p
    (∀ i, hasRes p.readSet i = true → hasRes q.readSet i = true) ∧
    (∀ i, hasRes p.writeSet i = true → hasRes q.writeSet i = true) ∧
    (p.mayAbort = true → q.mayAbort = true) := by
  induction triggers generalizing p with
  | nil => exact ⟨fun _ h => h, fun _ h => h, fun h => h⟩
  | cons t ts ih =>
    dsimp only [List.foldl]
    by_cases hf : triggerFiresOnSet p.writeSet t = true
    · simp only [hf, ↓reduceIte]
      let p' : TxPiece :=
        { p with
          readSet := resUnion p.readSet t.readSet
          writeSet := resUnion p.writeSet t.writeSet
          mayAbort := p.mayAbort || t.mayAbort }
      have hsub := ih p'
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        apply hsub.1 i
        show hasRes (resUnion p.readSet t.readSet) i = true
        rw [hasRes_union, hi]; rfl
      · intro i hi
        apply hsub.2.1 i
        show hasRes (resUnion p.writeSet t.writeSet) i = true
        rw [hasRes_union, hi]; rfl
      · intro ha
        apply hsub.2.2
        show (p.mayAbort || t.mayAbort) = true
        rw [ha]; rfl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih p

theorem expandPiece_monotone (p : TxPiece) (triggers : List TriggerRule) :
    (∀ i, hasRes p.readSet i = true → hasRes (expandPiece p triggers).readSet i = true) ∧
    (∀ i, hasRes p.writeSet i = true → hasRes (expandPiece p triggers).writeSet i = true) ∧
    (p.mayAbort = true → (expandPiece p triggers).mayAbort = true) := by
  have hfuel : ∀ fuel q,
      (∀ i, hasRes q.readSet i = true → hasRes (expandPieceFuel fuel q triggers).readSet i = true) ∧
      (∀ i, hasRes q.writeSet i = true → hasRes (expandPieceFuel fuel q triggers).writeSet i = true) ∧
      (q.mayAbort = true → (expandPieceFuel fuel q triggers).mayAbort = true) := by
    intro fuel
    induction fuel with
    | zero => intro q; exact ⟨fun _ h => h, fun _ h => h, fun h => h⟩
    | succ k ih =>
      intro q
      have h1 := foldl_expand_monotone triggers q
      have h2 := ih (expandPieceOnce q triggers)
      exact ⟨fun i hi => h2.1 i (h1.1 i hi),
             fun i hi => h2.2.1 i (h1.2.1 i hi),
             fun ha => h2.2.2 (h1.2.2 ha)⟩
  exact hfuel triggers.length p

private theorem not_disjoint_monotone {a a' b b' : List Nat}
    (ha : ∀ i, hasRes a i = true → hasRes a' i = true)
    (hb : ∀ i, hasRes b i = true → hasRes b' i = true)
    (hnd : resDisjoint a b = false) :
    resDisjoint a' b' = false := by
  rcases (resDisjoint_false_iff a b).mp hnd with ⟨r, hra, hrb⟩
  exact (resDisjoint_false_iff a' b').mpr ⟨r, ha r hra, hb r hrb⟩

/-- Trigger expansion preserves all explicit conflicts (`C_exp ⊆ C_exp ∪ C_trig`). -/
theorem conflict_monotone_under_triggers (p q : TxPiece) (triggers : List TriggerRule)
    (hc : piecesConflict p q = true) :
    piecesConflict (expandPiece p triggers) (expandPiece q triggers) = true := by
  unfold piecesConflict at hc ⊢
  have hp_id := expandPiece_ids p triggers
  have hq_id := expandPiece_ids q triggers
  have hp_m := expandPiece_monotone p triggers
  have hq_m := expandPiece_monotone q triggers
  rw [hp_id.2.1, hq_id.2.1]
  cases htx : (!eqBool p.txId q.txId)
  · rw [htx] at hc; cases hc
  · simp only [htx, Bool.true_and] at hc ⊢
    cases h1 : resDisjoint p.writeSet (resUnion q.readSet q.writeSet)
    · have h1' : resDisjoint (expandPiece p triggers).writeSet
          (resUnion (expandPiece q triggers).readSet (expandPiece q triggers).writeSet) = false := by
        apply not_disjoint_monotone hp_m.2.1 _ h1
        intro i hi
        rw [hasRes_union] at hi ⊢
        cases hqr : hasRes q.readSet i
        · simp only [hqr, Bool.false_or] at hi
          rw [hq_m.2.1 i hi]; simp
        · rw [hq_m.1 i hqr]; simp
      simp [h1']
    · simp only [h1, Bool.not_true, Bool.false_or] at hc
      have h2 : resDisjoint q.writeSet p.readSet = false := by
        cases hq : resDisjoint q.writeSet p.readSet
        · rfl
        · rw [hq] at hc; cases hc
      have h2' := not_disjoint_monotone hq_m.2.1 hp_m.1 h2
      simp [h2']

-- ============================================================================
-- 2. Trigger-Expanded SC-Graph, Reachability in G_T & CH1 Serializability
-- ============================================================================

/-- Directed edge in `G_T = C ∪ (S \ S(T))`. -/
def edgeInGT (exclTx : Nat) (p q : TxPiece) : Prop :=
  piecesConflict p q = true ∨ (p.txId = q.txId ∧ p.txId ≠ exclTx)

/-- Multi-step reachability in `G_T` along pieces belonging to `pieces`. -/
inductive ReachInGT (pieces : List TxPiece) (exclTx : Nat) : TxPiece → TxPiece → Prop where
  | refl (p : TxPiece) (hp : p ∈ pieces) : ReachInGT pieces exclTx p p
  | step {p q r : TxPiece} (hp : p ∈ pieces) (hq : q ∈ pieces)
      (he : edgeInGT exclTx p q) (hrest : ReachInGT pieces exclTx q r) :
      ReachInGT pieces exclTx p r

theorem ReachInGT.trans {pieces : List TxPiece} {exclTx : Nat} {p q r : TxPiece}
    (h1 : ReachInGT pieces exclTx p q) (h2 : ReachInGT pieces exclTx q r) :
    ReachInGT pieces exclTx p r := by
  induction h1 with
  | refl _ _ => exact h2
  | step hp hq he _ ih => exact ReachInGT.step hp hq he (ih h2)

/-- Exact SC-cycle predicate: distinct pieces `u, v` of `T` connected in `G_T`. -/
def HasSCCycle (pieces : List TxPiece) : Prop :=
  ∃ u ∈ pieces, ∃ v ∈ pieces,
    u.txId = v.txId ∧ u.id ≠ v.id ∧ ReachInGT pieces u.txId u v

/-- A conflict-precedence hop `(p, q)` under piece schedule `σ : Nat → Nat`. -/
structure ConflictHop (pieces : List TxPiece) (σ : Nat → Nat) where
  src : TxPiece
  dst : TxPiece
  srcMem : src ∈ pieces
  dstMem : dst ∈ pieces
  conflict : piecesConflict src dst = true
  ordered : σ src.id < σ dst.id

/-- Chained sequence of conflict hops where consecutive hops meet in the same transaction. -/
def IsHopChain {pieces : List TxPiece} {σ : Nat → Nat} :
    List (ConflictHop pieces σ) → Prop
  | [] => True
  | [_] => True
  | h1 :: h2 :: rest => h1.dst.txId = h2.src.txId ∧ IsHopChain (h2 :: rest)

/-- A closed transaction-level conflict cycle in the serialization graph `SG(σ)`. -/
structure TxConflictCycle (pieces : List TxPiece) (σ : Nat → Nat) where
  hops : List (ConflictHop pieces σ)
  nonempty : hops ≠ []
  chained : IsHopChain hops
  wrapTx : (getLastPure hops nonempty).dst.txId = (headPure hops nonempty).src.txId

private theorem chain_mono_if_all_same_id {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (hne : hs ≠ [])
    (hch : IsHopChain hs)
    (hsame : ∀ i (hi : i + 1 < hs.length),
      (hs[i]'(Nat.lt_of_succ_lt hi)).dst.id = (hs[i + 1]'hi).src.id) :
    σ (headPure hs hne).src.id < σ (getLastPure hs hne).dst.id := by
  induction hs with
  | nil => exact False.elim (hne rfl)
  | cons h1 tl ih =>
    cases tl with
    | nil => exact h1.ordered
    | cons h2 rest =>
      have hne2 : h2 :: rest ≠ [] := List.cons_ne_nil h2 rest
      have hsame2 : ∀ i (hi : i + 1 < (h2 :: rest).length),
          ((h2 :: rest)[i]'(Nat.lt_of_succ_lt hi)).dst.id = ((h2 :: rest)[i + 1]'hi).src.id := by
        intro i hi
        exact hsame (i + 1) (Nat.succ_lt_succ hi)
      have ih' := ih hne2 hch.2 hsame2
      have hlink : h1.dst.id = h2.src.id := hsame 0 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length))
      have hlt1 : σ h1.src.id < σ h1.dst.id := h1.ordered
      rw [hlink] at hlt1
      exact Nat.lt_trans hlt1 ih'

private theorem exists_id_gap {pieces : List TxPiece} {σ : Nat → Nat}
    (cyc : TxConflictCycle pieces σ) :
    ((getLastPure cyc.hops cyc.nonempty).dst.id ≠ (headPure cyc.hops cyc.nonempty).src.id) ∨
    (∃ i, ∃ (hi : i + 1 < cyc.hops.length),
      (cyc.hops[i]'(Nat.lt_of_succ_lt hi)).dst.id ≠ (cyc.hops[i + 1]'hi).src.id) := by
  by_cases hwrap : (getLastPure cyc.hops cyc.nonempty).dst.id = (headPure cyc.hops cyc.nonempty).src.id
  · right
    suffices hscan : ∀ k (hk : k ≤ cyc.hops.length),
        (∀ i (hi : i + 1 < k),
          (cyc.hops[i]'(Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hi hk))).dst.id =
          (cyc.hops[i + 1]'(Nat.lt_of_lt_of_le hi hk)).src.id) ∨
        (∃ i, ∃ (hi : i + 1 < cyc.hops.length),
          (cyc.hops[i]'(Nat.lt_of_succ_lt hi)).dst.id ≠ (cyc.hops[i + 1]'hi).src.id) by
      rcases hscan cyc.hops.length (Nat.le_refl _) with hall | hex
      · exfalso
        have hlt := chain_mono_if_all_same_id cyc.hops cyc.nonempty cyc.chained hall
        rw [hwrap] at hlt
        exact Nat.lt_irrefl _ hlt
      · exact hex
    intro k
    induction k with
    | zero =>
      intro _; left; intro i hi; exact False.elim (Nat.not_lt_zero (i + 1) hi)
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with hall | hex
      · cases k with
        | zero =>
          left; intro i hi
          exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))
        | succ m =>
          have hidx : m + 1 < cyc.hops.length := hk
          by_cases heq : (cyc.hops[m]'(Nat.lt_of_succ_lt hidx)).dst.id = (cyc.hops[m + 1]'hidx).src.id
          · left
            intro i hi
            have hle : i ≤ m := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)
            by_cases hlt : i < m
            · exact hall i (Nat.succ_lt_succ hlt)
            · have hi_eq : i = m := Nat.le_antisymm hle (Nat.le_of_not_lt hlt)
              subst hi_eq; exact heq
          · right; exact ⟨m, hidx, heq⟩
      · exact Or.inr hex
  · exact Or.inl hwrap

private theorem isHopChain_append {pieces : List TxPiece} {σ : Nat → Nat}
    {l1 l2 : List (ConflictHop pieces σ)}
    (h1 : IsHopChain l1) (h2 : IsHopChain l2)
    (hlink : ∀ (hn1 : l1 ≠ []) (hn2 : l2 ≠ []),
      (getLastPure l1 hn1).dst.txId = (headPure l2 hn2).src.txId) :
    IsHopChain (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    match xs with
    | [] =>
      cases l2 with
      | nil => trivial
      | cons y ys =>
        exact ⟨hlink (List.cons_ne_nil x []) (List.cons_ne_nil y ys), h2⟩
    | y :: ys =>
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro _ hn2
      exact hlink (List.cons_ne_nil x (y :: ys)) hn2

private theorem isHopChain_take {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (k : Nat) (hch : IsHopChain hs) :
    IsHopChain (hs.take k) := by
  induction hs generalizing k with
  | nil => simp [IsHopChain]
  | cons x xs ih =>
    cases k with
    | zero => simp [IsHopChain]
    | succ k' =>
      cases xs with
      | nil => simp [IsHopChain]
      | cons y ys =>
        cases k' with
        | zero => simp [IsHopChain]
        | succ k'' => exact ⟨hch.1, ih (k'' + 1) hch.2⟩

private theorem isHopChain_drop {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (k : Nat) (hch : IsHopChain hs) :
    IsHopChain (hs.drop k) := by
  induction hs generalizing k with
  | nil => simp [IsHopChain]
  | cons x xs ih =>
    cases k with
    | zero => exact hch
    | succ k' =>
      cases xs with
      | nil => simp [IsHopChain]
      | cons y ys => exact ih k' hch.2

private theorem isHopChain_getElem {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (hch : IsHopChain hs)
    (i : Nat) (hi : i + 1 < hs.length) :
    (hs[i]'(Nat.lt_of_succ_lt hi)).dst.txId = (hs[i + 1]'hi).src.txId := by
  induction hs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
    | cons y ys =>
      cases i with
      | zero => exact hch.1
      | succ i' => exact ih hch.2 i' (Nat.lt_of_succ_lt_succ hi)

private theorem rotate_to_wrap_gap {pieces : List TxPiece} {σ : Nat → Nat}
    (cyc : TxConflictCycle pieces σ) :
    ∃ cyc' : TxConflictCycle pieces σ,
      cyc'.hops.length = cyc.hops.length ∧
      (getLastPure cyc'.hops cyc'.nonempty).dst.id ≠ (headPure cyc'.hops cyc'.nonempty).src.id := by
  rcases exists_id_gap cyc with hwrap | ⟨i, hi, hgap⟩
  · exact ⟨cyc, rfl, hwrap⟩
  · let pre := cyc.hops.take (i + 1)
    let suf := cyc.hops.drop (i + 1)
    have hpre_len : pre.length = i + 1 := List.length_take_of_le (Nat.le_of_lt hi)
    have hsuf_len : suf.length = cyc.hops.length - (i + 1) := List.length_drop
    have hpre_ne : pre ≠ [] := by
      intro h
      have h0 : pre.length = 0 := by simp [h]
      rw [hpre_len] at h0
      exact Nat.succ_ne_zero i h0
    have hsuf_pos : 0 < suf.length := by
      rw [hsuf_len]
      exact Nat.sub_pos_of_lt hi
    have hsuf_ne : suf ≠ [] := List.length_pos_iff.mp hsuf_pos
    let rot := suf ++ pre
    have hrot_len : rot.length = cyc.hops.length := by
      simp only [rot, List.length_append, hpre_len, hsuf_len]
      exact Nat.sub_add_cancel (Nat.le_of_lt hi)
    have hrot_ne : rot ≠ [] := by
      intro h
      have h0 : rot.length = 0 := by simp [h]
      rw [hrot_len] at h0
      exact cyc.nonempty (List.eq_nil_of_length_eq_zero h0)
    have hsuf_last : getLastPure suf hsuf_ne = getLastPure cyc.hops cyc.nonempty := by
      rw [getLastPure_eq_getElem suf hsuf_ne, getLastPure_eq_getElem cyc.hops cyc.nonempty]
      simp only [suf, List.getElem_drop]
      congr 1
      have hlen_drop : (cyc.hops.drop (i + 1)).length = cyc.hops.length - (i + 1) := List.length_drop
      rw [hlen_drop, Nat.sub_sub, Nat.add_comm (i + 1) 1, ← Nat.sub_sub]
      rw [Nat.add_comm (i + 1), Nat.sub_add_cancel (Nat.le_sub_one_of_lt hi)]
    have hpre_head : headPure pre hpre_ne = headPure cyc.hops cyc.nonempty := by
      rw [headPure_eq_getElem pre hpre_ne, headPure_eq_getElem cyc.hops cyc.nonempty]
      simp [pre]
    have hrot_ch : IsHopChain rot := by
      apply isHopChain_append (isHopChain_drop cyc.hops (i + 1) cyc.chained)
        (isHopChain_take cyc.hops (i + 1) cyc.chained)
      intro _ _
      rw [hsuf_last, hpre_head]
      exact cyc.wrapTx
    have hrot_head : headPure rot hrot_ne = cyc.hops[i + 1]'hi := by
      rw [headPure_eq_getElem rot hrot_ne]
      simp only [rot, List.getElem_append_left hsuf_pos, suf, List.getElem_drop, Nat.add_zero]
    have hrot_last : getLastPure rot hrot_ne = cyc.hops[i]'(Nat.lt_of_succ_lt hi) := by
      rw [getLastPure_append suf pre hrot_ne hpre_ne, getLastPure_eq_getElem pre hpre_ne]
      simp only [pre, List.getElem_take]
      congr 1
      rw [List.length_take_of_le (Nat.le_of_lt hi), Nat.add_sub_cancel]
    have hrot_wrap : (getLastPure rot hrot_ne).dst.txId = (headPure rot hrot_ne).src.txId := by
      rw [hrot_last, hrot_head]
      exact isHopChain_getElem cyc.hops cyc.chained i hi
    have hrot_gap : (getLastPure rot hrot_ne).dst.id ≠ (headPure rot hrot_ne).src.id := by
      rw [hrot_last, hrot_head]
      exact hgap
    exact ⟨{ hops := rot, nonempty := hrot_ne, chained := hrot_ch, wrapTx := hrot_wrap },
           hrot_len, hrot_gap⟩

private theorem hop_prefix_reach_in_GT {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (hne : hs ≠ []) (exclTx : Nat)
    (hch : IsHopChain hs)
    (hout : ∀ i (hi : i + 1 < hs.length), (hs[i]'(Nat.lt_of_succ_lt hi)).dst.txId ≠ exclTx) :
    ReachInGT pieces exclTx (headPure hs hne).src (getLastPure hs hne).dst := by
  induction hs with
  | nil => exact False.elim (hne rfl)
  | cons h1 tl ih =>
    cases tl with
    | nil =>
      exact ReachInGT.step h1.srcMem h1.dstMem (Or.inl h1.conflict) (ReachInGT.refl h1.dst h1.dstMem)
    | cons h2 rest =>
      have hne2 : h2 :: rest ≠ [] := List.cons_ne_nil h2 rest
      have hout2 : ∀ i (hi : i + 1 < (h2 :: rest).length),
          ((h2 :: rest)[i]'(Nat.lt_of_succ_lt hi)).dst.txId ≠ exclTx := by
        intro i hi
        exact hout (i + 1) (Nat.succ_lt_succ hi)
      have hrest := ih hne2 hch.2 hout2
      have hnotT : h1.dst.txId ≠ exclTx := hout 0 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length))
      have hsib : edgeInGT exclTx h1.dst h2.src := Or.inr ⟨hch.1, hnotT⟩
      exact ReachInGT.step h1.srcMem h1.dstMem (Or.inl h1.conflict)
        (ReachInGT.step h1.dstMem h2.srcMem hsib hrest)

private theorem find_first_reentry {pieces : List TxPiece} {σ : Nat → Nat}
    (hs : List (ConflictHop pieces σ)) (targetTx : Nat)
    (hex : ∃ k, ∃ (hk : k < hs.length), (hs[k]'hk).dst.txId = targetTx) :
    ∃ j, ∃ (hj : j < hs.length),
      (hs[j]'hj).dst.txId = targetTx ∧
      ∀ i (hi : i < j), (hs[i]'(Nat.lt_trans hi hj)).dst.txId ≠ targetTx := by
  have hrem : ∀ d m (hm : m ≤ hs.length) (hd : hs.length - m = d),
      (∀ i (hi : i < m), (hs[i]'(Nat.lt_of_lt_of_le hi hm)).dst.txId ≠ targetTx) →
      ∃ j, ∃ (hj : j < hs.length),
        (hs[j]'hj).dst.txId = targetTx ∧
        ∀ i (hi : i < j), (hs[i]'(Nat.lt_trans hi hj)).dst.txId ≠ targetTx := by
    intro d
    induction d with
    | zero =>
      intro m' hm' hd' hprev'
      exfalso
      rcases hex with ⟨k, hk, hkeq⟩
      have hle : hs.length ≤ m' := Nat.le_of_sub_eq_zero hd'
      exact hprev' k (Nat.lt_of_lt_of_le hk hle) hkeq
    | succ d' ih =>
      intro m' hm' hd' hprev'
      have hlt : m' < hs.length := Nat.lt_of_sub_pos (by rw [hd']; exact Nat.zero_lt_succ d')
      by_cases hhit : (hs[m']'hlt).dst.txId = targetTx
      · exact ⟨m', hlt, hhit, hprev'⟩
      · apply ih (m' + 1) (Nat.succ_le_of_lt hlt) (by rw [Nat.sub_succ, hd']; rfl)
        intro i hi
        have hle : i ≤ m' := Nat.le_of_lt_succ hi
        by_cases hil : i < m'
        · exact hprev' i hil
        · have : i = m' := Nat.le_antisymm hle (Nat.le_of_not_lt hil)
          subst this; exact hhit
  exact hrem hs.length 0 (Nat.zero_le _) (Nat.sub_zero _) (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

/-- Core constructive lemma: every `TxConflictCycle` produces an SC-cycle in `pieces`. -/
theorem txConflictCycle_implies_scCycle {pieces : List TxPiece} {σ : Nat → Nat}
    (cyc : TxConflictCycle pieces σ) :
    HasSCCycle pieces := by
  suffices hstrong : ∀ n (c : TxConflictCycle pieces σ), c.hops.length ≤ n → HasSCCycle pieces by
    exact hstrong cyc.hops.length cyc (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro c hlen
    have hpos := List.length_pos_iff.mpr c.nonempty
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hlen))
  | succ n' ih =>
    intro c hlen
    rcases rotate_to_wrap_gap c with ⟨r, hrlen, hgap⟩
    let u := (headPure r.hops r.nonempty).src
    let targetTx := u.txId
    have hrpos : 0 < r.hops.length := List.length_pos_iff.mpr r.nonempty
    have hex : ∃ k, ∃ (hk : k < r.hops.length), (r.hops[k]'hk).dst.txId = targetTx := by
      refine ⟨r.hops.length - 1, Nat.sub_lt hrpos Nat.zero_lt_one, ?_⟩
      have hlast : r.hops[r.hops.length - 1]'(Nat.sub_lt hrpos Nat.zero_lt_one) =
          getLastPure r.hops r.nonempty :=
        (getLastPure_eq_getElem r.hops r.nonempty).symm
      rw [hlast]
      exact r.wrapTx
    rcases find_first_reentry r.hops targetTx hex with ⟨j, hj, hjtx, hjfirst⟩
    let pre := r.hops.take (j + 1)
    have hpre_len : pre.length = j + 1 := List.length_take_of_le (Nat.succ_le_of_lt hj)
    have hpre_ne : pre ≠ [] := by
      intro h
      have h0 : pre.length = 0 := by simp [h]
      rw [hpre_len] at h0
      exact Nat.succ_ne_zero j h0
    have hpre_head : (headPure pre hpre_ne).src = u := by
      rw [headPure_eq_getElem pre hpre_ne]
      have hhead : u = (r.hops[0]'(List.length_pos_iff.mpr r.nonempty)).src := by
        simp only [u, headPure_eq_getElem r.hops r.nonempty]
      rw [hhead]
      simp [pre]
    have hpre_last : (getLastPure pre hpre_ne).dst = (r.hops[j]'hj).dst := by
      rw [getLastPure_eq_getElem pre hpre_ne]
      simp only [pre, List.getElem_take]
      congr 2
      rw [List.length_take_of_le (Nat.succ_le_of_lt hj)]; rfl
    have hpre_ch : IsHopChain pre := isHopChain_take r.hops (j + 1) r.chained
    by_cases hdiff : (r.hops[j]'hj).dst.id ≠ u.id
    · have hreach : ReachInGT pieces targetTx u (r.hops[j]'hj).dst := by
        rw [← hpre_head, ← hpre_last]
        apply hop_prefix_reach_in_GT pre hpre_ne targetTx hpre_ch
        intro i hi
        have hil : i < j := Nat.lt_of_succ_lt_succ (by rw [hpre_len] at hi; exact hi)
        simp only [pre, List.getElem_take]
        exact hjfirst i hil
      exact ⟨u, (headPure r.hops r.nonempty).srcMem,
             (r.hops[j]'hj).dst, (r.hops[j]'hj).dstMem,
             hjtx.symm, fun heq => hdiff heq.symm, hreach⟩
    · have hjeq : (r.hops[j]'hj).dst.id = u.id := by
        by_cases h : (r.hops[j]'hj).dst.id = u.id
        · exact h
        · exact False.elim (hdiff h)
      have hjle_last : j ≤ r.hops.length - 1 := Nat.le_sub_one_of_lt hj
      have hjlt_last : j < r.hops.length - 1 := by
        by_cases hlast : j = r.hops.length - 1
        · exfalso
          have heq_last : r.hops[j]'hj = getLastPure r.hops r.nonempty := by
            rw [getLastPure_eq_getElem r.hops r.nonempty]; congr 1
          rw [heq_last] at hjeq
          exact hgap hjeq
        · exact Nat.lt_of_le_of_ne hjle_last hlast
      let subCyc : TxConflictCycle pieces σ :=
        { hops := pre
          nonempty := hpre_ne
          chained := hpre_ch
          wrapTx := by rw [hpre_last, hpre_head]; exact hjtx }
      have hsub_len : subCyc.hops.length ≤ n' := by
        show pre.length ≤ n'
        rw [hpre_len]
        have hr_le : r.hops.length ≤ n' + 1 := by rw [hrlen]; exact hlen
        have hsub_le : r.hops.length - 1 ≤ n' := Nat.sub_le_of_le_add hr_le
        exact Nat.le_trans (Nat.succ_le_of_lt hjlt_last) hsub_le
      exact ih subCyc hsub_len

/-- **CH1 (Trigger-Expanded SC-Acyclicity ⇒ Conflict-Serializability):**
    If the trigger-expanded SC-graph has no SC-cycle, then NO valid chopped
    piece schedule `σ` can induce a transaction serialization cycle. -/
theorem ch1_sc_acyclic_implies_serializable (g : SCGraph)
    (hacyc : ¬ HasSCCycle (expandWorkload g)) :
    ∀ σ : Nat → Nat, ¬ Nonempty (TxConflictCycle (expandWorkload g) σ) := by
  intro σ ⟨cyc⟩
  exact hacyc (txConflictCycle_implies_scCycle cyc)

-- ============================================================================
-- 3. Minimal Coalescing Preservation Theorems
-- ============================================================================

theorem ch1_single_piece_per_tx_sc_acyclic (pieces : List TxPiece)
    (hsingle : ∀ u ∈ pieces, ∀ v ∈ pieces, u.txId = v.txId → u.id = v.id) :
    ¬ HasSCCycle pieces := by
  rintro ⟨u, hu, v, hv, htx, hneq, _⟩
  exact hneq (hsingle u hu v hv htx)

theorem ch1_coalesce_preserves_external_conflict (p q r : TxPiece)
    (hsame : p.txId = q.txId)
    (hc : piecesConflict p r = true ∨ piecesConflict q r = true) :
    piecesConflict (coalescePieces p q) r = true := by
  have hmerge_r : ∀ i, hasRes p.readSet i = true → hasRes (coalescePieces p q).readSet i = true := by
    intro i hi; simp only [coalescePieces, hasRes_union, hi, Bool.true_or]
  have hmerge_w : ∀ i, hasRes p.writeSet i = true → hasRes (coalescePieces p q).writeSet i = true := by
    intro i hi; simp only [coalescePieces, hasRes_union, hi, Bool.true_or]
  have hmerge_rq : ∀ i, hasRes q.readSet i = true → hasRes (coalescePieces p q).readSet i = true := by
    intro i hi; simp only [coalescePieces, hasRes_union, hi, Bool.or_true]
  have hmerge_wq : ∀ i, hasRes q.writeSet i = true → hasRes (coalescePieces p q).writeSet i = true := by
    intro i hi; simp only [coalescePieces, hasRes_union, hi, Bool.or_true]
  rcases hc with hcp | hcq
  · unfold piecesConflict at hcp ⊢
    change ((!eqBool p.txId r.txId) && _) = true
    cases htx : (!eqBool p.txId r.txId)
    · rw [htx] at hcp; cases hcp
    · simp only [htx, Bool.true_and] at hcp ⊢
      cases h1 : resDisjoint p.writeSet (resUnion r.readSet r.writeSet)
      · have h1' := not_disjoint_monotone hmerge_w (fun _ h => h) h1
        simp [h1']
      · simp only [h1, Bool.not_true, Bool.false_or] at hcp
        have h2 : resDisjoint r.writeSet p.readSet = false := by
          cases h : resDisjoint r.writeSet p.readSet
          · rfl
          · rw [h] at hcp; cases hcp
        have h2' := not_disjoint_monotone (fun _ h => h) hmerge_r h2
        simp [h2']
  · unfold piecesConflict at hcq ⊢
    change ((!eqBool p.txId r.txId) && _) = true
    rw [hsame]
    cases htx : (!eqBool q.txId r.txId)
    · rw [htx] at hcq; cases hcq
    · simp only [htx, Bool.true_and] at hcq ⊢
      cases h1 : resDisjoint q.writeSet (resUnion r.readSet r.writeSet)
      · have h1' := not_disjoint_monotone hmerge_wq (fun _ h => h) h1
        simp [h1']
      · simp only [h1, Bool.not_true, Bool.false_or] at hcq
        have h2 : resDisjoint r.writeSet q.readSet = false := by
          cases h : resDisjoint r.writeSet q.readSet
          · rfl
          · rw [h] at hcq; cases hcq
        have h2' := not_disjoint_monotone (fun _ h => h) hmerge_rq h2
        simp [h2']

-- ============================================================================
-- 4. Executable Decidable SC-Cycle Checker
-- ============================================================================

def bfsStepGT (pieces : List TxPiece) (exclTx : Nat) (visited : List TxPiece) : List TxPiece :=
  pieces.filter (fun q =>
    visited.any (fun p =>
      eqBool p q ||
      piecesConflict p q ||
      (eqBool p.txId q.txId && !eqBool p.txId exclTx)))

def reachSetGTFuel : Nat → List TxPiece → Nat → List TxPiece → List TxPiece
  | 0, _, _, visited => visited
  | k + 1, pieces, exclTx, visited =>
      reachSetGTFuel k pieces exclTx (bfsStepGT pieces exclTx visited)

def pieceHasSCCycle (pieces : List TxPiece) (u : TxPiece) : Bool :=
  let reached := reachSetGTFuel pieces.length pieces u.txId [u]
  reached.any (fun v => eqBool v.txId u.txId && !eqBool v.id u.id)

def hasSCCycleBool (pieces : List TxPiece) : Bool :=
  pieces.any (fun u => pieceHasSCCycle pieces u)

def hasExpandedSCCycleBool (g : SCGraph) : Bool :=
  hasSCCycleBool (expandWorkload g)

private theorem bfsStepGT_sound (pieces : List TxPiece) (exclTx : Nat) (u : TxPiece)
    (visited : List TxPiece)
    (hvis : ∀ p ∈ visited, p ∈ pieces ∧ ReachInGT pieces exclTx u p) :
    ∀ q ∈ bfsStepGT pieces exclTx visited, q ∈ pieces ∧ ReachInGT pieces exclTx u q := by
  intro q hq
  simp only [bfsStepGT, List.mem_filter, List.any_eq_true] at hq
  rcases hq with ⟨hqmem, p, hpmem, hedge⟩
  rcases hvis p hpmem with ⟨hp_in, hreach_up⟩
  refine ⟨hqmem, ?_⟩
  simp only [Bool.or_eq_true, eqBool_true, Bool.and_eq_true, Bool.not_eq_true', eqBool_false] at hedge
  rcases hedge with (heq | hconf) | ⟨htx, hne⟩
  · subst heq; exact hreach_up
  · exact ReachInGT.trans hreach_up
      (ReachInGT.step hp_in hqmem (Or.inl hconf) (ReachInGT.refl q hqmem))
  · exact ReachInGT.trans hreach_up
      (ReachInGT.step hp_in hqmem (Or.inr ⟨htx, hne⟩) (ReachInGT.refl q hqmem))

private theorem reachSetGTFuel_sound (k : Nat) (pieces : List TxPiece) (exclTx : Nat)
    (u : TxPiece) (visited : List TxPiece)
    (hvis : ∀ p ∈ visited, p ∈ pieces ∧ ReachInGT pieces exclTx u p) :
    ∀ q ∈ reachSetGTFuel k pieces exclTx visited, q ∈ pieces ∧ ReachInGT pieces exclTx u q := by
  induction k generalizing visited with
  | zero => exact hvis
  | succ k' ih =>
    exact ih (bfsStepGT pieces exclTx visited) (bfsStepGT_sound pieces exclTx u visited hvis)

theorem hasSCCycleBool_sound (pieces : List TxPiece)
    (h : hasSCCycleBool pieces = true) :
    HasSCCycle pieces := by
  simp only [hasSCCycleBool, List.any_eq_true] at h
  rcases h with ⟨u, hu, hcyc⟩
  simp only [pieceHasSCCycle, List.any_eq_true, Bool.and_eq_true, eqBool_true,
    Bool.not_eq_true', eqBool_false] at hcyc
  rcases hcyc with ⟨v, hv, htx, hne⟩
  have hinit : ∀ p ∈ [u], p ∈ pieces ∧ ReachInGT pieces u.txId u p := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    exact ⟨hu, ReachInGT.refl u hu⟩
  have hv_res := reachSetGTFuel_sound pieces.length pieces u.txId u [u] hinit v hv
  exact ⟨u, hu, v, hv_res.1, htx.symm, fun heq => hne heq.symm, hv_res.2⟩

theorem hasExpandedSCCycleBool_sound (g : SCGraph)
    (h : hasExpandedSCCycleBool g = true) :
    HasSCCycle (expandWorkload g) :=
  hasSCCycleBool_sound (expandWorkload g) h

-- ============================================================================
-- 5. Constructive BUG1 Refutations (Hidden Trigger SC-Cycle & 3-Tx Cascade)
-- ============================================================================

def bug1Workload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 1, writeSet := resOf 3,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 3, txId := 1, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1,
          mayAbort := false } ] }

theorem bug1_naive_misses_cycle :
    hasSCCycleBool bug1Workload.pieces = false := by
  decide

theorem bug1_expanded_detects_cycle :
    hasExpandedSCCycleBool bug1Workload = true := by
  decide

theorem bug1_has_expanded_sc_cycle :
    HasSCCycle (expandWorkload bug1Workload) :=
  hasExpandedSCCycleBool_sound bug1Workload bug1_expanded_detects_cycle

def bug1Schedule (pieceId : Nat) : Nat :=
  match pieceId with
  | 0 => 0
  | 2 => 1
  | 3 => 2
  | 1 => 3
  | n => n + 10

theorem bug1_nonserializable_schedule_witness :
    Nonempty (TxConflictCycle (expandWorkload bug1Workload) bug1Schedule) := by
  let exp := expandWorkload bug1Workload
  let ep0 := expandPiece (bug1Workload.pieces[0]'(by decide)) bug1Workload.triggers
  let ep1 := expandPiece (bug1Workload.pieces[1]'(by decide)) bug1Workload.triggers
  let ep2 := expandPiece (bug1Workload.pieces[2]'(by decide)) bug1Workload.triggers
  let ep3 := expandPiece (bug1Workload.pieces[3]'(by decide)) bug1Workload.triggers
  have hmem0 : ep0 ∈ exp := List.mem_map.mpr ⟨_, by simp [bug1Workload], rfl⟩
  have hmem1 : ep1 ∈ exp := List.mem_map.mpr ⟨_, by simp [bug1Workload], rfl⟩
  have hmem2 : ep2 ∈ exp := List.mem_map.mpr ⟨_, by simp [bug1Workload], rfl⟩
  have hmem3 : ep3 ∈ exp := List.mem_map.mpr ⟨_, by simp [bug1Workload], rfl⟩
  have hc02 : piecesConflict ep0 ep2 = true := by decide
  have hc31 : piecesConflict ep3 ep1 = true := by decide
  have ho02 : bug1Schedule ep0.id < bug1Schedule ep2.id := by decide
  have ho31 : bug1Schedule ep3.id < bug1Schedule ep1.id := by decide
  let hop1 : ConflictHop exp bug1Schedule :=
    { src := ep0, dst := ep2, srcMem := hmem0, dstMem := hmem2, conflict := hc02, ordered := ho02 }
  let hop2 : ConflictHop exp bug1Schedule :=
    { src := ep3, dst := ep1, srcMem := hmem3, dstMem := hmem1, conflict := hc31, ordered := ho31 }
  exact ⟨{ hops := [hop1, hop2]
           nonempty := List.cons_ne_nil hop1 [hop2]
           chained := ⟨rfl, trivial⟩
           wrapTx := rfl }⟩

def bug1ThreeTxWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 5, writeSet := resOf 5,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 1, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 3, txId := 1, pieceIdx := 1, readSet := resOf 3, writeSet := resOf 3,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 4, txId := 2, pieceIdx := 0, readSet := resOf 3, writeSet := resOf 4,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 5, txId := 2, pieceIdx := 1, readSet := resOf 5, writeSet := resOf 5,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.update,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1,
          mayAbort := false } ] }

theorem bug1_three_tx_expanded_cycle :
    HasSCCycle (expandWorkload bug1ThreeTxWorkload) :=
  hasExpandedSCCycleBool_sound bug1ThreeTxWorkload (by decide)

end ChopCert
