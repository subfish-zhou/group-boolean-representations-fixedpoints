import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover
import PermGroupBoolean.Q2fpf.PointedWRelation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

section AbstractInvariantSelectors

variable {M X : Type*} [Group M] [MulAction M X]

/-- Orbit setoid for the restricted action of a subgroup `G` on `X`. -/
def invariantOrbitSetoid (G : Subgroup M) : Setoid X where
  r x y := ∃ g : G, (g : M) • x = y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨1, by simp⟩
    · intro x y hxy
      rcases hxy with ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      simp
    · intro x y z hxy hyz
      rcases hxy with ⟨g, rfl⟩
      rcases hyz with ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      simp [mul_smul]

/-- Quotient of `X` by the concrete `G`-orbit relation. -/
abbrev InvariantOrbitQuotient (G : Subgroup M) :=
  Quotient (invariantOrbitSetoid (X := X) G)

/-- A Bool-valued selector constant on every `G`-orbit. -/
def IsInvariantBoolSelector (G : Subgroup M) (s : X → Bool) : Prop :=
  ∀ g ∈ G, ∀ x : X, s x = s (g • x)

/-- The ambient space of `G`-invariant Bool selectors. -/
abbrev InvariantBoolSelectorSpace (G : Subgroup M) :=
  {s : X → Bool // IsInvariantBoolSelector (X := X) G s}

/-- Set-valued form of the same orbitwise invariance condition. -/
def IsInvariantSet (G : Subgroup M) (R : Set X) : Prop :=
  ∀ g ∈ G, ∀ x : X, x ∈ R ↔ g • x ∈ R

/-- The ambient space of `G`-invariant subsets. -/
abbrev InvariantSetSpace (G : Subgroup M) :=
  {R : Set X // IsInvariantSet (X := X) G R}

/-- Convert a subset to its Bool-valued characteristic selector. -/
noncomputable def setEquivBoolSelector (X : Type*) : Set X ≃ (X → Bool) where
  toFun R x := by
    classical
    exact decide (x ∈ R)
  invFun s := {x | s x = true}
  left_inv := by
    classical
    intro R
    ext x
    simp
  right_inv := by
    classical
    intro s
    funext x
    cases hs : s x <;> simp [hs]

@[simp] theorem setEquivBoolSelector_apply_eq_true_iff
    (R : Set X) (x : X) :
    setEquivBoolSelector X R x = true ↔ x ∈ R := by
  classical
  simp [setEquivBoolSelector]

@[simp] theorem setEquivBoolSelector_symm_apply
    (s : X → Bool) :
    (setEquivBoolSelector X).symm s = {x | s x = true} :=
  rfl

theorem isInvariantSet_iff_isInvariantBoolSelector
    (G : Subgroup M) (R : Set X) :
    IsInvariantSet (X := X) G R ↔
      IsInvariantBoolSelector (X := X) G (setEquivBoolSelector X R) := by
  constructor
  · intro h g hg x
    classical
    by_cases hx : x ∈ R
    · have hgx : g • x ∈ R := (h g hg x).1 hx
      simp [setEquivBoolSelector, hx, hgx]
    · have hgx : g • x ∉ R := by
        intro hgx
        exact hx ((h g hg x).2 hgx)
      simp [setEquivBoolSelector, hx, hgx]
  · intro h g hg x
    constructor
    · intro hx
      have hEq := h g hg x
      have hxBool : setEquivBoolSelector X R x = true := by
        simpa using hx
      have hgxBool : setEquivBoolSelector X R (g • x) = true := by
        rwa [← hEq]
      simpa using hgxBool
    · intro hgx
      have hEq := h g hg x
      have hgxBool : setEquivBoolSelector X R (g • x) = true := by
        simpa using hgx
      have hxBool : setEquivBoolSelector X R x = true := by
        rwa [hEq]
      simpa using hxBool

/-- Orbit-invariant subsets and orbit-invariant Bool selectors are equivalent. -/
noncomputable def invariantSetEquivInvariantBoolSelector
    (G : Subgroup M) :
    InvariantSetSpace (X := X) G ≃
      InvariantBoolSelectorSpace (X := X) G where
  toFun R :=
    ⟨setEquivBoolSelector X R.1,
      (isInvariantSet_iff_isInvariantBoolSelector (X := X) G R.1).1 R.2⟩
  invFun s := by
    refine ⟨(setEquivBoolSelector X).symm s.1, ?_⟩
    intro g hg x
    constructor
    · intro hx
      change s.1 x = true at hx
      change s.1 (g • x) = true
      simpa [s.2 g hg x] using hx
    · intro hgx
      change s.1 (g • x) = true at hgx
      change s.1 x = true
      exact (s.2 g hg x).trans hgx
  left_inv := by
    intro R
    apply Subtype.ext
    exact (setEquivBoolSelector X).left_inv R.1
  right_inv := by
    intro s
    apply Subtype.ext
    exact (setEquivBoolSelector X).right_inv s.1

instance invariantOrbitQuotient_finite [Finite X]
    (G : Subgroup M) :
    Finite (InvariantOrbitQuotient (M := M) (X := X) G) := by
  infer_instance

noncomputable instance invariantOrbitQuotient_fintype [Finite X]
    (G : Subgroup M) :
    Fintype (InvariantOrbitQuotient (M := M) (X := X) G) := by
  classical
  exact Fintype.ofFinite _

noncomputable instance invariantBoolSelectorSpace_fintype [Finite X]
    (G : Subgroup M) :
    Fintype (InvariantBoolSelectorSpace (M := M) (X := X) G) := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  exact Fintype.ofFinite _

instance invariantSetSpace_finite [Finite X]
    (G : Subgroup M) :
    Finite (InvariantSetSpace (M := M) (X := X) G) := by
  classical
  letI : Fintype (InvariantBoolSelectorSpace (M := M) (X := X) G) :=
    invariantBoolSelectorSpace_fintype (M := M) (X := X) G
  refine Finite.of_injective
    (invariantSetEquivInvariantBoolSelector (M := M) (X := X) G) ?_
  intro R S h
  exact (invariantSetEquivInvariantBoolSelector (M := M) (X := X) G).injective h

noncomputable instance invariantSetSpace_fintype [Finite X]
    (G : Subgroup M) :
    Fintype (InvariantSetSpace (M := M) (X := X) G) := by
  classical
  exact Fintype.ofFinite _

/-- Send an invariant selector to the induced quotient function on `G`-orbits. -/
noncomputable def invariantBoolSelectorToOrbitFunction
    (G : Subgroup M) :
    InvariantBoolSelectorSpace (M := M) (X := X) G →
      InvariantOrbitQuotient (M := M) (X := X) G → Bool :=
  fun s =>
    Quotient.lift
      s.1
      (by
        intro x y hxy
        rcases hxy with ⟨g, hxy⟩
        simpa [hxy] using s.2 g g.property x)

/-- Pull a quotient function back to an invariant selector on `X`. -/
noncomputable def orbitFunctionToInvariantBoolSelector
    (G : Subgroup M) :
    (InvariantOrbitQuotient (M := M) (X := X) G → Bool) →
      InvariantBoolSelectorSpace (M := M) (X := X) G :=
  fun f =>
    ⟨fun x => f ⟦x⟧,
      by
        intro g hg x
        exact congrArg f (Quotient.sound ⟨⟨g, hg⟩, rfl⟩)⟩

/-- Genuine orbitwise parametrization of invariant Bool selectors. -/
noncomputable def invariantBoolSelectorEquivOrbitFunctions
    (G : Subgroup M) :
    InvariantBoolSelectorSpace (M := M) (X := X) G ≃
      (InvariantOrbitQuotient (M := M) (X := X) G → Bool) where
  toFun := invariantBoolSelectorToOrbitFunction (M := M) (X := X) G
  invFun := orbitFunctionToInvariantBoolSelector (M := M) (X := X) G
  left_inv := by
    intro s
    apply Subtype.ext
    funext x
    rfl
  right_inv := by
    intro f
    funext q
    refine Quotient.inductionOn q ?_
    intro x
    rfl

/-- Cardinality of the invariant selector space: one independent bit per orbit. -/
theorem card_invariantBoolSelectorSpace [Finite X]
    (G : Subgroup M) :
    Fintype.card (InvariantBoolSelectorSpace (M := M) (X := X) G) =
      2 ^ Fintype.card (InvariantOrbitQuotient (M := M) (X := X) G) := by
  classical
  calc
    Fintype.card (InvariantBoolSelectorSpace (M := M) (X := X) G) =
        Fintype.card (InvariantOrbitQuotient (M := M) (X := X) G → Bool) := by
          exact Fintype.card_congr
            (invariantBoolSelectorEquivOrbitFunctions (M := M) (X := X) G)
    _ = Fintype.card Bool ^
          Fintype.card (InvariantOrbitQuotient (M := M) (X := X) G) := by
            exact Fintype.card_fun
    _ = 2 ^ Fintype.card (InvariantOrbitQuotient (M := M) (X := X) G) := by
          rw [Fintype.card_bool]

end AbstractInvariantSelectors

section StrictPointedExactSelectorCounting

variable {n : ℕ}

/-- Literal strict pointed relations that are invariant under `G`. -/
abbrev StrictPointedInvariantSelectorSpace
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  {R : StrictPointedRelation n // IsInvariantStrictPointedRelation G R}

theorem strictPointedInvariantSelector_mono
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) {R : StrictPointedRelation n}
    (hH : IsInvariantStrictPointedRelation H R) :
    IsInvariantStrictPointedRelation G R := by
  intro σ hσ e
  exact hH σ (hGH hσ) e

theorem isInvariantStrictPointedRelation_iff_le_stabilizer
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedRelation n} :
    IsInvariantStrictPointedRelation G R ↔
      G ≤ strictPointedRelationStabilizer R := by
  constructor
  · intro hInv σ hσ
    exact (mem_strictPointedRelationStabilizer_iff R σ).2 (hInv σ hσ)
  · exact invariant_of_le_strictPointedRelationStabilizer

/-- Strict pointed relations carry the same information as Bool selectors on
strict pointed edges. -/
noncomputable def strictPointedInvariantSelectorEquivInvariantBoolSelector
    (G : Subgroup (Equiv.Perm (Fin n))) :
    StrictPointedInvariantSelectorSpace (n := n) G ≃
      InvariantBoolSelectorSpace
        (M := Equiv.Perm (Fin n)) (X := StrictPointedEdge n) G :=
  invariantSetEquivInvariantBoolSelector
    (M := Equiv.Perm (Fin n)) (X := StrictPointedEdge n) G

instance strictPointedInvariantSelectorSpace_finite
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finite (StrictPointedInvariantSelectorSpace (n := n) G) := by
  classical
  letI : Fintype
      (InvariantBoolSelectorSpace
        (M := Equiv.Perm (Fin n)) (X := StrictPointedEdge n) G) :=
    invariantBoolSelectorSpace_fintype
      (M := Equiv.Perm (Fin n)) (X := StrictPointedEdge n) G
  refine Finite.of_injective
    (strictPointedInvariantSelectorEquivInvariantBoolSelector (n := n) G) ?_
  intro R S h
  exact (strictPointedInvariantSelectorEquivInvariantBoolSelector
    (n := n) G).injective h

noncomputable instance strictPointedInvariantSelectorSpace_fintype
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (StrictPointedInvariantSelectorSpace (n := n) G) := by
  classical
  exact Fintype.ofFinite _

/-- Orbitwise parametrization of `G`-invariant strict pointed relations. -/
noncomputable def strictPointedInvariantSelectorEquivOrbitFunctions
    (G : Subgroup (Equiv.Perm (Fin n))) :
    StrictPointedInvariantSelectorSpace (n := n) G ≃
      (StrictPointedEdgeOrbitQuotient (n := n) G → Bool) :=
  (strictPointedInvariantSelectorEquivInvariantBoolSelector (n := n) G).trans
    (invariantBoolSelectorEquivOrbitFunctions
      (M := Equiv.Perm (Fin n)) (X := StrictPointedEdge n) G)

/-- `G`-invariant strict pointed relations are counted by orbitwise bit choices. -/
theorem card_strictPointedInvariantSelectorSpace
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (StrictPointedInvariantSelectorSpace (n := n) G) =
      2 ^ strictPointedEdgeOrbitCount (n := n) G := by
  classical
  calc
    Fintype.card (StrictPointedInvariantSelectorSpace (n := n) G) =
        Fintype.card (StrictPointedEdgeOrbitQuotient (n := n) G → Bool) := by
          exact Fintype.card_congr
            (strictPointedInvariantSelectorEquivOrbitFunctions (n := n) G)
    _ = Fintype.card Bool ^
          Fintype.card (StrictPointedEdgeOrbitQuotient (n := n) G) := by
            exact Fintype.card_fun
    _ = 2 ^ strictPointedEdgeOrbitCount (n := n) G := by
          rw [Fintype.card_bool, strictPointedEdgeOrbitCount]

/-- The `H`-bad event inside the ambient `G`-selector space: the selector is in
fact `H`-invariant as well. -/
def strictPointedOvergroupBadEvent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Set (StrictPointedInvariantSelectorSpace (n := n) G) :=
  {R | IsInvariantStrictPointedRelation H R.1}

@[simp] theorem mem_strictPointedOvergroupBadEvent_iff
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedInvariantSelectorSpace (n := n) G} :
    R ∈ strictPointedOvergroupBadEvent (n := n) (G := G) H ↔
      IsInvariantStrictPointedRelation H R.1 :=
  Iff.rfl

/-- The typed `H`-bad event inside the ambient `G`-selector space. -/
abbrev StrictPointedOvergroupBadEventType
    (G H : Subgroup (Equiv.Perm (Fin n))) :=
  {R : StrictPointedInvariantSelectorSpace (n := n) G //
    R ∈ strictPointedOvergroupBadEvent (n := n) (G := G) H}

noncomputable instance strictPointedOvergroupBadEventType_fintype
    (G H : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (StrictPointedOvergroupBadEventType (n := n) G H) := by
  classical
  exact Fintype.ofFinite _

/-- Forgetting the ambient `G`-proof identifies the typed `H`-bad event with
the full space of `H`-invariant strict pointed relations. -/
noncomputable def strictPointedOvergroupBadEventEquiv
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    StrictPointedOvergroupBadEventType (n := n) G H ≃
      StrictPointedInvariantSelectorSpace (n := n) H where
  toFun R := ⟨R.1.1, R.2⟩
  invFun R :=
    ⟨⟨R.1, strictPointedInvariantSelector_mono (n := n) hGH R.2⟩, R.2⟩
  left_inv := by
    intro R
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro R
    apply Subtype.ext
    rfl

/-- Orbitwise parametrization of the typed `H`-bad event. -/
noncomputable def strictPointedOvergroupBadEventEquivOrbitFunctions
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    StrictPointedOvergroupBadEventType (n := n) G H ≃
      (StrictPointedEdgeOrbitQuotient (n := n) H → Bool) :=
  (strictPointedOvergroupBadEventEquiv (n := n) hGH).trans
    (strictPointedInvariantSelectorEquivOrbitFunctions (n := n) H)

/-- Cardinality of the `H`-bad event: one independent bit per `H`-orbit. -/
theorem card_strictPointedOvergroupBadEvent
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hGH : G ≤ H) :
    Fintype.card (StrictPointedOvergroupBadEventType (n := n) G H) =
      2 ^ strictPointedEdgeOrbitCount (n := n) H := by
  classical
  calc
    Fintype.card (StrictPointedOvergroupBadEventType (n := n) G H) =
        Fintype.card (StrictPointedEdgeOrbitQuotient (n := n) H → Bool) := by
          exact Fintype.card_congr
            (strictPointedOvergroupBadEventEquivOrbitFunctions (n := n) hGH)
    _ = Fintype.card Bool ^
          Fintype.card (StrictPointedEdgeOrbitQuotient (n := n) H) := by
            exact Fintype.card_fun
    _ = 2 ^ strictPointedEdgeOrbitCount (n := n) H := by
          rw [Fintype.card_bool, strictPointedEdgeOrbitCount]

/-- Event intersection closes exactly under subgroup join. -/
theorem strictPointedOvergroupBadEvent_inter_eq_overgroupBadEvent_sup
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (_hGH : G ≤ H) (_hGJ : G ≤ J) :
    strictPointedOvergroupBadEvent (n := n) (G := G) H ∩
        strictPointedOvergroupBadEvent (n := n) (G := G) J =
      strictPointedOvergroupBadEvent (n := n) (G := G) (H ⊔ J) := by
  ext R
  constructor
  · rintro ⟨hH, hJ⟩
    rw [mem_strictPointedOvergroupBadEvent_iff,
      isInvariantStrictPointedRelation_iff_le_stabilizer]
    exact sup_le
      ((isInvariantStrictPointedRelation_iff_le_stabilizer (R := R.1)).1 hH)
      ((isInvariantStrictPointedRelation_iff_le_stabilizer (R := R.1)).1 hJ)
  · intro hSup
    rw [mem_strictPointedOvergroupBadEvent_iff] at hSup
    exact ⟨strictPointedInvariantSelector_mono (n := n) le_sup_left hSup,
      strictPointedInvariantSelector_mono (n := n) le_sup_right hSup⟩

/-- Union of typed bad events over the finite family of minimal proper
overgroups of `G`. -/
def strictPointedMinimalProperOvergroupBadEventUnion
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (StrictPointedInvariantSelectorSpace (n := n) G) :=
  {R | ∃ H ∈ minimalProperOvergroupsFinset (n := n) G,
      R ∈ strictPointedOvergroupBadEvent (n := n) (G := G) H}

@[simp] theorem mem_strictPointedMinimalProperOvergroupBadEventUnion_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : StrictPointedInvariantSelectorSpace (n := n) G} :
    R ∈ strictPointedMinimalProperOvergroupBadEventUnion (n := n) G ↔
      ∃ H ∈ minimalProperOvergroupsFinset (n := n) G,
        R ∈ strictPointedOvergroupBadEvent (n := n) (G := G) H :=
  Iff.rfl

/-- Any selector outside every minimal proper overgroup bad event already has
exact stabilizer `G`. -/
theorem strictPointedRelationStabilizer_eq_of_avoids_minimalProperOvergroupBadEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (R : StrictPointedInvariantSelectorSpace (n := n) G)
    (hAvoid :
      R ∉ strictPointedMinimalProperOvergroupBadEventUnion (n := n) G) :
    strictPointedRelationStabilizer R.1 = G := by
  have hGle :
      G ≤ strictPointedRelationStabilizer R.1 :=
    (isInvariantStrictPointedRelation_iff_le_stabilizer
      (G := G) (R := R.1)).1 R.2
  have hStabLe :
      strictPointedRelationStabilizer R.1 ≤ G := by
    by_contra hNotLe
    have hne : G ≠ strictPointedRelationStabilizer R.1 := by
      intro hEq
      exact hNotLe (by simp [hEq])
    have hLt : G < strictPointedRelationStabilizer R.1 :=
      lt_of_le_of_ne hGle hne
    obtain ⟨H, hHmin, hHle⟩ :=
      exists_minimalProperOvergroup_le_of_lt (n := n) hLt
    have hMemMin :
        H ∈ minimalProperOvergroupsFinset (n := n) G := by
      exact (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).2 hHmin
    have hEvent :
        R ∈ strictPointedOvergroupBadEvent (n := n) (G := G) H := by
      exact (isInvariantStrictPointedRelation_iff_le_stabilizer
        (G := H) (R := R.1)).2 hHle
    exact hAvoid ⟨H, hMemMin, hEvent⟩
  exact le_antisymm hStabLe hGle

/-- Noncover endpoint: escaping the minimal-proper-overgroup bad-event union
produces a literal strict pointed relation with exact stabilizer `G`. -/
theorem exists_exactStrictPointedRelation_of_exists_selector_outside_minimalProperOvergroupBadEventUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOutside :
      ∃ R : StrictPointedInvariantSelectorSpace (n := n) G,
        R ∉ strictPointedMinimalProperOvergroupBadEventUnion (n := n) G) :
    ∃ R : StrictPointedRelation n,
      IsInvariantStrictPointedRelation G R ∧
        strictPointedRelationStabilizer R = G := by
  rcases hOutside with ⟨R, hAvoid⟩
  exact ⟨R.1, R.2,
    strictPointedRelationStabilizer_eq_of_avoids_minimalProperOvergroupBadEventUnion
      (n := n) R hAvoid⟩

/-- Final production endpoint: exactness from minimal-overgroup noncover feeds
into the existing strict pointed compiler endpoint. -/
theorem fpfRepresentable_of_exists_selector_outside_minimalProperOvergroupBadEventUnion
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOutside :
      ∃ R : StrictPointedInvariantSelectorSpace (n := n) G,
        R ∉ strictPointedMinimalProperOvergroupBadEventUnion (n := n) G) :
    FPFRepresentable G := by
  rcases
    exists_exactStrictPointedRelation_of_exists_selector_outside_minimalProperOvergroupBadEventUnion
      (n := n) hOutside with
    ⟨R, _hInv, hStab⟩
  exact fpfRepresentable_of_exactStrictPointedRelation (n := n) (G := G) hStab

end StrictPointedExactSelectorCounting

end PermGroupBoolean.Q2fpf
