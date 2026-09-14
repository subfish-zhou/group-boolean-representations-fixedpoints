/-
# RepresentationCoherentNormalization

Orbitwise normalization of an exact Boolean representative, and the precise
component-swap obstruction.  The local replacement is lossless only while a
component is required to be preserved individually.  A selected graph is an
uncoloured union, so equal normalized components may be exchanged.
-/
import PermGroupBoolean.FixedPointFree.OrbitCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq

variable {n : ℕ}

/-- The three actual forms of the restriction of a representative to an
outside source orbit. -/
inductive RepresentationOrbitClass (n : ℕ) where
  | fixedColor (y : BoolSeq n)
  | diagonal
  | outsideNonDiagonal

/-- The original label represented by a class.  In the third case it is the
unchanged restriction of `f`. -/
def representationOrbitLabel (f : BoolSeq n → BoolSeq n) :
    RepresentationOrbitClass n → BoolSeq n → BoolSeq n
  | .fixedColor y => fun _ => y
  | .diagonal => id
  | .outsideNonDiagonal => f

/-- Canonical active/FPF normalization: fixed-colour and diagonal components
are both transported to bitwise complement; an already active non-diagonal
component is retained. -/
def normalizedOrbitLabel (f : BoolSeq n → BoolSeq n) :
    RepresentationOrbitClass n → BoolSeq n → BoolSeq n
  | .fixedColor _ => BoolSeq.complement
  | .diagonal => BoolSeq.complement
  | .outsideNonDiagonal => f

/-- Complement preserves membership in the fully-fixed reservoir. -/
theorem complement_mem_fullyFixed_iff_local
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x.complement ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hc σ hσ
    funext i
    have h := congrFun (hc σ hσ) i
    cases hxσ : x (σ i) <;> cases hxi : x i <;>
      simp [BoolSeq.complement, BoolSeq.rightAct, hxσ, hxi] at h ⊢
  · intro hx σ hσ
    funext i
    have h := congrFun (hx σ hσ) i
    cases hxσ : x (σ i) <;> cases hxi : x i <;>
      simp [BoolSeq.complement, BoolSeq.rightAct, hxσ, hxi] at h ⊢

/-- The actual active FPF complement label on any nonempty transitive outside
source orbit.  This is the constructor used for both fixed-colour and diagonal
classes; it depends on no cover or exactness hypothesis. -/
def complementOrbitActiveLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (hout : O ⊆ (fullyFixed G)ᶜ)
    (hinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (htrans : ∀ x ∈ O, ∀ y ∈ O,
      ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    (hne : O.Nonempty) : ActiveFixedPointFreeLabel G where
  source := O
  label := BoolSeq.complement
  source_outside := hout
  source_invariant := hinv
  source_transitive := htrans
  equivariant := by intro σ hσ x hx; rfl
  fixedPointFree := by
    intro x hx heq
    classical
    cases isEmpty_or_nonempty (Fin n) with
    | inl hempty =>
        exact (hout hx) (fun σ hσ => Subsingleton.elim _ _)
    | inr hnonempty =>
        let i : Fin n := Classical.choice hnonempty
        have hi := congrFun heq i
        cases x i <;> simp [BoolSeq.complement] at hi
  active := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    intro hc
    exact (hout hx) ((complement_mem_fullyFixed_iff_local G x).mp hc)

/-- Exact semantic classification on one source orbit. -/
def MatchesRepresentationOrbitClass
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (f : BoolSeq n → BoolSeq n) : RepresentationOrbitClass n → Prop
  | .fixedColor y => y ∈ fullyFixed G ∧ ∀ x ∈ O, f x = y
  | .diagonal => ∀ x ∈ O, f x = x
  | .outsideNonDiagonal =>
      ∀ x ∈ O, f x ∉ fullyFixed G ∧ f x ≠ x

/-- Forward setwise preservation of a source component.  Applying this also to
`σ⁻¹` is the setwise condition used by `graphStabIn`. -/
def PreservesSource (O : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x ∈ O, x.rightAct σ ∈ O

/-- Preservation of a labelled component before it is inserted into an
uncoloured union. -/
def PreservesOrbitLabel (O : Set (BoolSeq n))
    (a : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n)) : Prop :=
  PreservesSource O σ ∧
    ∀ x ∈ O, a (x.rightAct σ) = (a x).rightAct σ

/-- A constant fully-fixed colour contributes exactly source-set
preservation, for every permutation in `outsideStab G`. -/
theorem preservesOrbitLabel_fixedColor_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (y : BoolSeq n) (hy : y ∈ fullyFixed G)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ outsideStab G) :
    PreservesOrbitLabel O (fun _ => y) σ ↔ PreservesSource O σ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro x hx
    exact (hσ y hy).symm

/-- The diagonal component also contributes exactly source-set preservation. -/
theorem preservesOrbitLabel_diagonal_iff
    (O : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n)) :
    PreservesOrbitLabel O id σ ↔ PreservesSource O σ := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun _ _ => rfl⟩

/-- The canonical complement component contributes exactly source-set
preservation. -/
theorem preservesOrbitLabel_complement_iff
    (O : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n)) :
    PreservesOrbitLabel O BoolSeq.complement σ ↔ PreservesSource O σ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro x hx
    rfl

/-- Thus each of the two replaced local classes has exactly the same
individual-component preservation predicate as its normalized complement. -/
theorem replaced_class_preservation_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (O : Set (BoolSeq n))
    (f : BoolSeq n → BoolSeq n) (c : RepresentationOrbitClass n)
    (hc : MatchesRepresentationOrbitClass G O f c)
    (hreplace : (∃ y, c = .fixedColor y) ∨ c = .diagonal)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ outsideStab G) :
    PreservesOrbitLabel O (representationOrbitLabel f c) σ ↔
      PreservesOrbitLabel O (normalizedOrbitLabel f c) σ := by
  rcases hreplace with ⟨y, rfl⟩ | rfl
  · exact (preservesOrbitLabel_fixedColor_iff G O y hc.1 σ hσ).trans
      (preservesOrbitLabel_complement_iff O σ).symm
  · exact (preservesOrbitLabel_diagonal_iff O σ).trans
      (preservesOrbitLabel_complement_iff O σ).symm

/-- Graph of one orbit label. -/
def orbitComponentGraph (O : Set (BoolSeq n))
    (a : BoolSeq n → BoolSeq n) : Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ O ∧ p.2 = a p.1}

/-- Two components after canonical normalization. -/
def twoComplementComponents (O₁ O₂ : Set (BoolSeq n)) :
    Set (BoolSeq n × BoolSeq n) :=
  orbitComponentGraph O₁ BoolSeq.complement ∪
    orbitComponentGraph O₂ BoolSeq.complement

/-- Component-swap mechanism: complement commutes with every coordinate
permutation, so a permutation exchanging two source components preserves their
uncoloured normalized union. -/
theorem preservesPairwise_twoComplementComponents_of_swap
    (O₁ O₂ : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n))
    (h₁₂ : ∀ x ∈ O₁, x.rightAct σ ∈ O₂)
    (h₂₁ : ∀ x ∈ O₂, x.rightAct σ ∈ O₁) :
    preservesPairwise (twoComplementComponents O₁ O₂) σ := by
  intro p hp
  rcases hp with hp | hp
  · right
    refine ⟨h₁₂ p.1 hp.1, ?_⟩
    rw [hp.2]
    rfl
  · left
    refine ⟨h₂₁ p.1 hp.1, ?_⟩
    rw [hp.2]
    rfl

/-- The same swap, in both directions, is an actual `graphStabIn` member. -/
theorem mem_graphStabIn_twoComplementComponents_of_swap
    (G : Subgroup (Equiv.Perm (Fin n))) (O₁ O₂ : Set (BoolSeq n))
    (σ : Equiv.Perm (Fin n)) (hσU : σ ∈ outsideStab G)
    (h₁₂ : ∀ x ∈ O₁, x.rightAct σ ∈ O₂)
    (h₂₁ : ∀ x ∈ O₂, x.rightAct σ ∈ O₁)
    (hi₁₂ : ∀ x ∈ O₁, x.rightAct σ⁻¹ ∈ O₂)
    (hi₂₁ : ∀ x ∈ O₂, x.rightAct σ⁻¹ ∈ O₁) :
    σ ∈ graphStabIn (outsideStab G) (twoComplementComponents O₁ O₂) := by
  exact ⟨hσU,
    preservesPairwise_twoComplementComponents_of_swap O₁ O₂ σ h₁₂ h₂₁,
    preservesPairwise_twoComplementComponents_of_swap O₁ O₂ σ⁻¹ hi₁₂ hi₂₁⟩

/-- Before normalization, two different fixed colours block the same component
swap.  This is precisely the information erased by replacing both colours by
complement. -/
theorem fixedColors_block_component_swap
    (O₁ O₂ : Set (BoolSeq n)) (y₁ y₂ : BoolSeq n)
    (σ : Equiv.Perm (Fin n))
    (hy₁ : y₁.rightAct σ = y₁) (hne : y₁ ≠ y₂)
    (x : BoolSeq n) (hx₁ : x ∈ O₁)
    (hxnot₁ : x.rightAct σ ∉ O₁) :
    ¬ preservesPairwise
      (orbitComponentGraph O₁ (fun _ => y₁) ∪
       orbitComponentGraph O₂ (fun _ => y₂)) σ := by
  intro h
  have hedge : (x, y₁) ∈
      orbitComponentGraph O₁ (fun _ => y₁) ∪
      orbitComponentGraph O₂ (fun _ => y₂) :=
    Or.inl ⟨hx₁, rfl⟩
  have himage := h (x, y₁) hedge
  change (x.rightAct σ, y₁.rightAct σ) ∈
      orbitComponentGraph O₁ (fun _ => y₁) ∪
      orbitComponentGraph O₂ (fun _ => y₂) at himage
  rw [hy₁] at himage
  rcases himage with hfirst | hsecond
  · exact hxnot₁ hfirst.1
  · exact hne hsecond.2

/-- A fixed-colour/diagonal pair has the same failure mode: before
normalization the diagonal target remembers the moved source point, while after
normalization both components are complement and may be exchanged. -/
theorem fixedColor_blocks_swap_to_diagonal
    (O₁ O₂ : Set (BoolSeq n)) (y : BoolSeq n)
    (σ : Equiv.Perm (Fin n))
    (hy : y.rightAct σ = y)
    (x : BoolSeq n) (hx₁ : x ∈ O₁)
    (hxnot₁ : x.rightAct σ ∉ O₁) (hne : y ≠ x.rightAct σ) :
    ¬ preservesPairwise
      (orbitComponentGraph O₁ (fun _ => y) ∪
       orbitComponentGraph O₂ id) σ := by
  intro h
  have hedge : (x, y) ∈
      orbitComponentGraph O₁ (fun _ => y) ∪
      orbitComponentGraph O₂ id :=
    Or.inl ⟨hx₁, rfl⟩
  have himage := h (x, y) hedge
  change (x.rightAct σ, y.rightAct σ) ∈
      orbitComponentGraph O₁ (fun _ => y) ∪
      orbitComponentGraph O₂ id at himage
  rw [hy] at himage
  rcases himage with hfirst | hsecond
  · exact hxnot₁ hfirst.1
  · exact hne hsecond.2

end PermGroupBoolean.FixedPointFree
