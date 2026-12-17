import ChopCert.ChopTxIR

/-!
# ChopCert.SelfishModelContainment

Constructive (`0 Classical.choice`) verification of **CH4 (Selfish-Model Query
Containment Soundness & Completeness)** (`arXiv:2612.02237`) and refutations
of `BUG4` (dropped inclusion dependency yielding minimal finite selfish
countermodel) and predicate-mismatch homomorphisms.
-/

namespace ChopCert

/-- Zero-axiom structural list indexing with default `0`. -/
def getIdx : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getIdx xs n

/-- A relational atom `R(v_1, ..., v_k)` over relation ID `rel` and variable/constant IDs `args`. -/
structure Atom where
  rel : Nat
  args : List Nat
  deriving DecidableEq, Repr

/-- Apply a valuation / homomorphism `h : Nat → Nat` to an atom. -/
def Atom.subst (h : Nat → Nat) (a : Atom) : Atom :=
  { rel := a.rel, args := a.args.map h }

/-- A conjunctive query `Q(headVars) :- body`. -/
structure CQ where
  headVars : List Nat
  body : List Atom
  deriving DecidableEq, Repr

/-- A tuple-generating inclusion dependency `lhsRel(x) → rhsRel(project colMap x)`. -/
structure InclusionDep where
  lhsRel : Nat
  rhsRel : Nat
  colMap : List Nat
  deriving DecidableEq, Repr

/-- Project argument list `args` according to column indices `colMap`. -/
def projectArgs (colMap : List Nat) (args : List Nat) : List Nat :=
  colMap.map (fun idx => getIdx args idx)

/-- A finite relational database instance represented by its list of ground facts. -/
structure DBInstance where
  facts : List Atom
  deriving DecidableEq, Repr

def SatisfiesDep (D : DBInstance) (dep : InclusionDep) : Prop :=
  ∀ a ∈ D.facts, a.rel = dep.lhsRel →
    Atom.mk dep.rhsRel (projectArgs dep.colMap a.args) ∈ D.facts

def SatisfiesSigma (D : DBInstance) (sigma : List InclusionDep) : Prop :=
  ∀ dep ∈ sigma, SatisfiesDep D dep

def EvalCQ (q : CQ) (D : DBInstance) (outTuple : List Nat) : Prop :=
  ∃ val : Nat → Nat,
    q.headVars.map val = outTuple ∧
    ∀ a ∈ q.body, a.subst val ∈ D.facts

def ContainedUnder (q1 q2 : CQ) (sigma : List InclusionDep) : Prop :=
  ∀ D : DBInstance, SatisfiesSigma D sigma →
    ∀ t : List Nat, EvalCQ q1 D t → EvalCQ q2 D t

def canonicalModel (q1 : CQ) : DBInstance :=
  { facts := q1.body }

def chaseStep (D : DBInstance) (sigma : List InclusionDep) : DBInstance :=
  let derived := sigma.flatMap (fun dep =>
    D.facts.filterMap (fun a =>
      if eqBool a.rel dep.lhsRel then
        some (Atom.mk dep.rhsRel (projectArgs dep.colMap a.args))
      else none))
  { facts := D.facts ++ derived }

def chaseFuel : Nat → DBInstance → List InclusionDep → DBInstance
  | 0, D, _ => D
  | k + 1, D, sigma => chaseFuel k (chaseStep D sigma) sigma

def selfishChase (q1 : CQ) (sigma : List InclusionDep) (steps : Nat) : DBInstance :=
  chaseFuel steps (canonicalModel q1) sigma

-- ============================================================================
-- 1. Helper Lemmas on Substitutions, Projections & Chase Soundness
-- ============================================================================

theorem atom_subst_comp (f g : Nat → Nat) (a : Atom) :
    (a.subst g).subst f = a.subst (fun x => f (g x)) := by
  unfold Atom.subst
  simp [List.map_map, Function.comp_def]

theorem atom_subst_id (a : Atom) : a.subst id = a := by
  unfold Atom.subst
  simp

private theorem getIdx_map_eq (val : Nat → Nat) (args : List Nat) (idx : Nat)
    (hbound : idx < args.length) :
    getIdx (args.map val) idx = val (getIdx args idx) := by
  induction args generalizing idx with
  | nil => simp at hbound
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons, getIdx]
      exact ih k (Nat.lt_of_succ_lt_succ hbound)

def ColMapInBounds (colMap : List Nat) (args : List Nat) : Prop :=
  ∀ idx ∈ colMap, idx < args.length

private theorem projectArgs_map (val : Nat → Nat) (colMap args : List Nat)
    (hb : ColMapInBounds colMap args) :
    projectArgs colMap (args.map val) = (projectArgs colMap args).map val := by
  unfold projectArgs
  rw [List.map_map]
  apply List.map_congr_left
  intro idx hidx
  exact getIdx_map_eq val args idx (hb idx hidx)

def SigmaWellFormed (D : DBInstance) (sigma : List InclusionDep) : Prop :=
  ∀ dep ∈ sigma, ∀ a ∈ D.facts, a.rel = dep.lhsRel → ColMapInBounds dep.colMap a.args

theorem chaseStep_subset (D : DBInstance) (sigma : List InclusionDep) :
    ∀ a ∈ D.facts, a ∈ (chaseStep D sigma).facts := by
  intro a ha
  exact List.mem_append_left _ ha

theorem chaseFuel_subset (steps : Nat) (D : DBInstance) (sigma : List InclusionDep) :
    ∀ a ∈ D.facts, a ∈ (chaseFuel steps D sigma).facts := by
  induction steps generalizing D with
  | zero => intro a ha; exact ha
  | succ k ih =>
    intro a ha
    exact ih (chaseStep D sigma) a (chaseStep_subset D sigma a ha)

private theorem chaseStep_sound (M D : DBInstance) (sigma : List InclusionDep) (val : Nat → Nat)
    (hD : SatisfiesSigma D sigma)
    (hwf : SigmaWellFormed M sigma)
    (hval : ∀ a ∈ M.facts, a.subst val ∈ D.facts) :
    ∀ a ∈ (chaseStep M sigma).facts, a.subst val ∈ D.facts := by
  intro a ha
  unfold chaseStep at ha
  simp only [List.mem_append] at ha
  rcases ha with hold | hnew
  · exact hval a hold
  · simp only [List.mem_flatMap, List.mem_filterMap] at hnew
    rcases hnew with ⟨dep, hdep, src, hsrc, hgen⟩
    by_cases hrel : eqBool src.rel dep.lhsRel = true
    · simp only [hrel, ↓reduceIte, Option.some.injEq] at hgen
      subst hgen
      have hsrcrel : src.rel = dep.lhsRel := (eqBool_true src.rel dep.lhsRel).mp hrel
      have hsrcD : src.subst val ∈ D.facts := hval src hsrc
      have hdepD : Atom.mk dep.rhsRel (projectArgs dep.colMap (src.subst val).args) ∈ D.facts :=
        hD dep hdep (src.subst val) hsrcD hsrcrel
      have hproj : projectArgs dep.colMap (src.args.map val) =
          (projectArgs dep.colMap src.args).map val :=
        projectArgs_map val dep.colMap src.args (hwf dep hdep src hsrc hsrcrel)
      simpa [Atom.subst, hproj] using hdepD
    · simp only [hrel, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hgen

theorem chaseFuel_sound (steps : Nat) (M D : DBInstance) (sigma : List InclusionDep)
    (val : Nat → Nat)
    (hD : SatisfiesSigma D sigma)
    (hwf : ∀ k < steps, SigmaWellFormed (chaseFuel k M sigma) sigma)
    (hval : ∀ a ∈ M.facts, a.subst val ∈ D.facts) :
    ∀ a ∈ (chaseFuel steps M sigma).facts, a.subst val ∈ D.facts := by
  induction steps generalizing M with
  | zero => exact hval
  | succ k ih =>
    have hwf0 : SigmaWellFormed M sigma := hwf 0 (Nat.zero_lt_succ k)
    have hstep := chaseStep_sound M D sigma val hD hwf0 hval
    apply ih (chaseStep M sigma) _ hstep
    intro j hj
    exact hwf (j + 1) (Nat.succ_lt_succ hj)

-- ============================================================================
-- 2. CH4: Selfish-Model Containment Soundness & Completeness Theorems
-- ============================================================================

def IsSelfishHomomorphism (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (h : Nat → Nat) : Prop :=
  q2.headVars.map h = q1.headVars ∧
  ∀ a ∈ q2.body, a.subst h ∈ (selfishChase q1 sigma steps).facts

def atomMemBool (l : List Atom) (x : Atom) : Bool :=
  l.any (fun y => eqBool y x)

def checkSelfishHomBool (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (h : Nat → Nat) : Bool :=
  eqBool (q2.headVars.map h) q1.headVars &&
  q2.body.all (fun a => atomMemBool (selfishChase q1 sigma steps).facts (a.subst h))

private theorem atomMemBool_iff_mem (l : List Atom) (x : Atom) :
    atomMemBool l x = true ↔ x ∈ l := by
  unfold atomMemBool
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.any_cons, Bool.or_eq_true, eqBool_true, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

theorem checkSelfishHomBool_iff (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (h : Nat → Nat) :
    checkSelfishHomBool q1 q2 sigma steps h = true ↔
    IsSelfishHomomorphism q1 q2 sigma steps h := by
  unfold checkSelfishHomBool IsSelfishHomomorphism
  simp only [Bool.and_eq_true, eqBool_true, List.all_eq_true]
  constructor
  · rintro ⟨hhead, hbody⟩
    exact ⟨hhead, fun a ha => (atomMemBool_iff_mem _ _).mp (hbody a ha)⟩
  · rintro ⟨hhead, hbody⟩
    exact ⟨hhead, fun a ha => (atomMemBool_iff_mem _ _).mpr (hbody a ha)⟩

/-- **CH4a (Selfish-Model Homomorphism Soundness):**
    A homomorphism `h : Q2 → selfishChase Q1 Σ steps` proves `Q1 ⊑_Σ Q2` over
    ALL database instances `D ⊨ Σ`. -/
theorem ch4_selfish_homomorphism_sound (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (h : Nat → Nat)
    (hwf : ∀ k < steps, SigmaWellFormed (chaseFuel k (canonicalModel q1) sigma) sigma)
    (hhom : IsSelfishHomomorphism q1 q2 sigma steps h) :
    ContainedUnder q1 q2 sigma := by
  intro D hD t ⟨val, hhead1, hbody1⟩
  have hchase := chaseFuel_sound steps (canonicalModel q1) D sigma val hD hwf hbody1
  refine ⟨fun x => val (h x), ?_, ?_⟩
  · calc q2.headVars.map (fun x => val (h x))
        = (q2.headVars.map h).map val := by rw [List.map_map]; rfl
      _ = q1.headVars.map val := by rw [hhom.1]
      _ = t := hhead1
  · intro a ha
    have hmem : a.subst h ∈ (selfishChase q1 sigma steps).facts := hhom.2 a ha
    have hDmem : (a.subst h).subst val ∈ D.facts := hchase (a.subst h) hmem
    rw [atom_subst_comp] at hDmem
    exact hDmem

/-- **CH4b (Selfish-Model Completeness):** -/
theorem ch4_selfish_model_complete (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat)
    (hMsat : SatisfiesSigma (selfishChase q1 sigma steps) sigma)
    (hcont : ContainedUnder q1 q2 sigma) :
    EvalCQ q2 (selfishChase q1 sigma steps) q1.headVars := by
  apply hcont (selfishChase q1 sigma steps) hMsat q1.headVars
  refine ⟨id, by simp, ?_⟩
  intro a ha
  rw [atom_subst_id]
  exact chaseFuel_subset steps (canonicalModel q1) sigma a ha

/-- **CH4c (Countermodel Refutation Soundness):** -/
theorem ch4_countermodel_refutes_containment (q1 q2 : CQ) (sigma : List InclusionDep)
    (M : DBInstance) (t : List Nat)
    (hMsat : SatisfiesSigma M sigma)
    (hq1 : EvalCQ q1 M t)
    (hnq2 : ¬ EvalCQ q2 M t) :
    ¬ ContainedUnder q1 q2 sigma := by
  intro hcont
  exact hnq2 (hcont M hMsat t hq1)

-- ============================================================================
-- 3. Positive Inclusion Example & Constructive BUG4 Refutations
-- ============================================================================

def cqBug4Q1 : CQ :=
  { headVars := [0], body := [Atom.mk 0 [0, 1], Atom.mk 1 [1]] }

def cqBug4Q2 : CQ :=
  { headVars := [0], body := [Atom.mk 0 [0, 1], Atom.mk 2 [1]] }

def depSImpliesT : InclusionDep :=
  { lhsRel := 1, rhsRel := 2, colMap := [0] }

theorem ch4_positive_with_inclusion_dep :
    ContainedUnder cqBug4Q1 cqBug4Q2 [depSImpliesT] := by
  apply ch4_selfish_homomorphism_sound cqBug4Q1 cqBug4Q2 [depSImpliesT] 1 id
  · intro k hk dep hdep a ha hrel
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst hk0
    simp only [depSImpliesT, List.mem_singleton] at hdep
    subst hdep
    simp only [chaseFuel, canonicalModel, cqBug4Q1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp at hrel
    · intro idx hidx
      simp only [List.mem_singleton] at hidx
      subst hidx
      decide
  · exact (checkSelfishHomBool_iff cqBug4Q1 cqBug4Q2 [depSImpliesT] 1 id).mp (by decide)

theorem bug4_unconstrained_selfish_countermodel :
    ¬ ContainedUnder cqBug4Q1 cqBug4Q2 [] := by
  apply ch4_countermodel_refutes_containment cqBug4Q1 cqBug4Q2 [] (canonicalModel cqBug4Q1) [0]
  · intro dep hdep; cases hdep
  · refine ⟨id, by simp [cqBug4Q1], ?_⟩
    intro a ha
    rw [atom_subst_id]
    exact ha
  · rintro ⟨val, _, hbody⟩
    have hT : (Atom.mk 2 [1]).subst val ∈ (canonicalModel cqBug4Q1).facts :=
      hbody (Atom.mk 2 [1]) (by simp [cqBug4Q2])
    simp [Atom.subst, canonicalModel, cqBug4Q1] at hT

def cqMismatchQ1 : CQ :=
  { headVars := [0], body := [Atom.mk 0 [0, 1]] }

def cqMismatchQ2 : CQ :=
  { headVars := [0], body := [Atom.mk 2 [0, 1]] }

theorem bug4_predicate_mismatch_refutation :
    ¬ ContainedUnder cqMismatchQ1 cqMismatchQ2 [] := by
  apply ch4_countermodel_refutes_containment cqMismatchQ1 cqMismatchQ2 []
    (canonicalModel cqMismatchQ1) [0]
  · intro dep hdep; cases hdep
  · refine ⟨id, by simp [cqMismatchQ1], ?_⟩
    intro a ha
    rw [atom_subst_id]
    exact ha
  · rintro ⟨val, _, hbody⟩
    have hT : (Atom.mk 2 [0, 1]).subst val ∈ (canonicalModel cqMismatchQ1).facts :=
      hbody (Atom.mk 2 [0, 1]) (by simp [cqMismatchQ2])
    simp [Atom.subst, canonicalModel, cqMismatchQ1] at hT

end ChopCert
