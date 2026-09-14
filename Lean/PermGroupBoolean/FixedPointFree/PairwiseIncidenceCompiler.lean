/-
# PairwiseIncidenceCompiler — cross-component relational refinement

Unlike a unary Venn profile, this color records which sixteen-cell profiles an
edge realizes with *all* edges of the selected union.  The definition is
incidence data, not a component-preservation or exactness hypothesis.
-/

import PermGroupBoolean.FixedPointFree.VennProfileCompiler

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

abbrev DirectedBoolEdge (n : ℕ) := BoolSeq n × BoolSeq n
abbrev FourBitCell := Bool × Bool × Bool × Bool
abbrev CrossIncidenceProfile := FourBitCell → ℕ

/-- Simultaneous coordinate action on a directed Boolean edge. -/
def edgeRightAct (e : DirectedBoolEdge n) (σ : Equiv.Perm (Fin n)) :
    DirectedBoolEdge n :=
  (e.1.rightAct σ, e.2.rightAct σ)

@[simp] theorem edgeRightAct_one (e : DirectedBoolEdge n) : edgeRightAct e 1 = e := by
  simp [edgeRightAct, BoolSeq.rightAct_one_perm]

@[simp] theorem edgeRightAct_mul (e : DirectedBoolEdge n)
    (σ τ : Equiv.Perm (Fin n)) :
    edgeRightAct (edgeRightAct e σ) τ = edgeRightAct e (σ * τ) := by
  simp [edgeRightAct, BoolSeq.rightAct_mul]

@[simp] theorem edgeRightAct_inv (e : DirectedBoolEdge n)
    (σ : Equiv.Perm (Fin n)) :
    edgeRightAct (edgeRightAct e σ) σ⁻¹ = e := by
  rw [edgeRightAct_mul]
  simp

/-- Cardinality of one of the sixteen coordinate cells of two directed edges. -/
def fourEdgeCellCount (cell : FourBitCell)
    (e f : DirectedBoolEdge n) : ℕ :=
  ∑ i : Fin n,
    if (e.1 i, e.2 i, f.1 i, f.2 i) = cell then 1 else 0

/-- The full 16-cell cross-incidence profile of an ordered pair of edges. -/
def crossIncidenceProfile (e f : DirectedBoolEdge n) : CrossIncidenceProfile :=
  fun cell => fourEdgeCellCount cell e f

/-- The 16-cell profile is invariant under simultaneous coordinate
permutation.  This is a reindexing proof, not finite enumeration. -/
@[simp] theorem crossIncidenceProfile_rightAct
    (e f : DirectedBoolEdge n) (σ : Equiv.Perm (Fin n)) :
    crossIncidenceProfile (edgeRightAct e σ) (edgeRightAct f σ) =
      crossIncidenceProfile e f := by
  funext cell
  unfold crossIncidenceProfile fourEdgeCellCount edgeRightAct BoolSeq.rightAct
  exact Equiv.sum_comp σ
    (fun i => if (e.1 i, e.2 i, f.1 i, f.2 i) = cell then 1 else 0)

/-- One relational color-refinement round: the support of cross profiles from
`e` to all edges of `Γ`.  A finite implementation may equivalently retain
multiplicities; support is enough for the general compiler below. -/
def pairwiseIncidenceColor (Γ : Set (DirectedBoolEdge n))
    (e : DirectedBoolEdge n) : Set CrossIncidenceProfile :=
  { profile | ∃ f ∈ Γ, crossIncidenceProfile e f = profile }

/-- A genuine graph automorphism preserves the relational color. -/
theorem pairwiseIncidenceColor_rightAct
    {Γ : Set (DirectedBoolEdge n)} {σ : Equiv.Perm (Fin n)}
    (hσ : preservesPairwise Γ σ) (hσinv : preservesPairwise Γ σ⁻¹)
    (e : DirectedBoolEdge n) :
    pairwiseIncidenceColor Γ (edgeRightAct e σ) =
      pairwiseIncidenceColor Γ e := by
  ext profile
  constructor
  · rintro ⟨f, hf, hprofile⟩
    refine ⟨edgeRightAct f σ⁻¹, hσinv f hf, ?_⟩
    have hinv := crossIncidenceProfile_rightAct
      (edgeRightAct e σ) f σ⁻¹
    rw [edgeRightAct_inv] at hinv
    exact hinv.trans hprofile
  · rintro ⟨f, hf, hprofile⟩
    refine ⟨edgeRightAct f σ, hσ f hf, ?_⟩
    rw [crossIncidenceProfile_rightAct]
    exact hprofile

/-- Distinct selected components have distinct one-round cross-incidence
colors.  This is a cardinality/incidence condition on the actual finite union;
it does not mention a union preserver or componentwise preservation. -/
def PairwiseIncidenceSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, ∀ x ∈ α.source, ∀ y ∈ β.source,
    pairwiseIncidenceColor (selectedGraph labels) (x, α.label x) =
      pairwiseIncidenceColor (selectedGraph labels) (y, β.label y) → α = β

/-- The union-to-component compiler.  Both directions of union preservation
come from genuine graph-stabilizer membership; cross-incidence color then
identifies the image component. -/
theorem preservesLabel_of_graphStab_of_pairwiseIncidence
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hSeparated : PairwiseIncidenceSeparated labels)
    {σ : Equiv.Perm (Fin n)}
    (hStab : σ ∈ graphStabIn (outsideStab G) (selectedGraph labels)) :
    ∀ α ∈ labels, preservesLabel α σ := by
  intro α hα
  have image_component : ∀ x ∈ α.source,
      ∃ β ∈ labels, x.rightAct σ ∈ β.source ∧
        (α.label x).rightAct σ = β.label (x.rightAct σ) := by
    intro x hx
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hStab.2.1 (x, α.label x) ⟨α, hα, hx, rfl⟩
    exact ⟨β, hβ, hxβ, hyβ⟩
  constructor
  · intro x hx
    obtain ⟨β, hβ, hxβ, hyβ⟩ := image_component x hx
    have hcolor :
        pairwiseIncidenceColor (selectedGraph labels)
            (x.rightAct σ, β.label (x.rightAct σ)) =
          pairwiseIncidenceColor (selectedGraph labels) (x, α.label x) := by
      rw [← hyβ]
      exact pairwiseIncidenceColor_rightAct hStab.2.1 hStab.2.2 (x, α.label x)
    have hβα : β = α :=
      (hSeparated α hα β hβ x hx (x.rightAct σ) hxβ hcolor.symm).symm
    simpa [hβα] using hxβ
  · intro x hx
    obtain ⟨β, hβ, hxβ, hyβ⟩ := image_component x hx
    have hcolor :
        pairwiseIncidenceColor (selectedGraph labels)
            (x.rightAct σ, β.label (x.rightAct σ)) =
          pairwiseIncidenceColor (selectedGraph labels) (x, α.label x) := by
      rw [← hyβ]
      exact pairwiseIncidenceColor_rightAct hStab.2.1 hStab.2.2 (x, α.label x)
    have hβα : β = α :=
      (hSeparated α hα β hβ x hx (x.rightAct σ) hxβ hcolor.symm).symm
    simpa [hβα] using hyβ.symm

/-- Incidence separation plus raw coverage yields exactness of the actual
selected union. -/
theorem orbitSeparatedSelectedExact_of_pairwiseIncidence
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hIncidence : PairwiseIncidenceSeparated labels) :
    OrbitSeparatedSelectedExact G := by
  refine ⟨labels, hNonempty, hOrbitSeparated, ?_⟩
  intro σ hσ
  exact hFiniteSeparated σ hσ.1
    (preservesLabel_of_graphStab_of_pairwiseIncidence hIncidence hσ)

/-- End-to-end recoverability consumer. -/
theorem recoverableActiveBaseSelection_of_pairwiseIncidence
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hIncidence : PairwiseIncidenceSeparated labels) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_pairwiseIncidence G labels hNonempty
      hOrbitSeparated hFiniteSeparated hIncidence)

end PermGroupBoolean.FixedPointFree
