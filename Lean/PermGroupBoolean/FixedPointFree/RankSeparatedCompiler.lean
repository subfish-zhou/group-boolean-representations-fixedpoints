/-
# RankSeparatedCompiler — an actual union-graph compiler

A selected union may normally hide which component an edge came from.  Here a
permutation-invariant edge signature separates the selected source orbits, so
preservation of the union forces preservation of every component.  Hamming
source rank and source-target Hamming rank are concrete instances.
-/

import PermGroupBoolean.FixedPointFree.KActFiniteCompactness
import PermGroupBoolean.FixedPointFree.OrbitCompiler

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-- Hamming weight of a Boolean sequence. -/
def hammingWeight (x : BoolSeq n) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

/-- Coordinate permutations preserve Hamming weight. -/
@[simp] theorem hammingWeight_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (x.rightAct σ) = hammingWeight x := by
  unfold hammingWeight BoolSeq.rightAct
  exact Equiv.sum_comp σ (fun i => if x i then 1 else 0)

/-- A signature of directed Boolean edges is invariant under simultaneous
coordinate permutation. -/
def PermutationInvariantPairSignature (κ : Type*)
    (signature : BoolSeq n × BoolSeq n → κ) : Prop :=
  ∀ x y (σ : Equiv.Perm (Fin n)),
    signature (x.rightAct σ, y.rightAct σ) = signature (x, y)

/-- Distinct selected labels have distinct signatures on every pair of their
source points.  Since each source is a transitive orbit, this says that the
signature identifies the selected source component. -/
def PairSignatureSeparated
    {G : Subgroup (Equiv.Perm (Fin n))} {κ : Type*}
    (signature : BoolSeq n × BoolSeq n → κ)
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, ∀ x ∈ α.source, ∀ y ∈ β.source,
    signature (x, α.label x) = signature (y, β.label y) → α = β

/-- The concrete source-Hamming-rank separation condition. -/
def HammingSourceRankSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, ∀ x ∈ α.source, ∀ y ∈ β.source,
    hammingWeight x = hammingWeight y → α = β

/-- The stronger source-target Hamming signature condition.  It can separate
source orbits of equal source rank when their label targets have different
rank. -/
def HammingSourceTargetSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, ∀ x ∈ α.source, ∀ y ∈ β.source,
    (hammingWeight x, hammingWeight (α.label x)) =
      (hammingWeight y, hammingWeight (β.label y)) → α = β

/-- Source Hamming rank is a permutation-invariant edge signature. -/
theorem sourceRank_signature_invariant :
    PermutationInvariantPairSignature (n := n) ℕ
      (fun p : BoolSeq n × BoolSeq n => hammingWeight p.1) := by
  intro x y σ
  exact hammingWeight_rightAct x σ

/-- Source-target Hamming rank is a permutation-invariant edge signature. -/
theorem sourceTargetRank_signature_invariant :
    PermutationInvariantPairSignature (n := n) (ℕ × ℕ)
      (fun p : BoolSeq n × BoolSeq n =>
        (hammingWeight p.1, hammingWeight p.2)) := by
  intro x y σ
  simp

/-- This is the key genuine union-to-components step.  No selected exactness is
assumed: an edge of one component is mapped using only preservation of the
actual `selectedGraph` union.  Signature separation identifies the component
containing its image, yielding both source preservation and the label equation. -/
theorem preservesLabel_of_preservesPairwise_selectedGraph
    {G : Subgroup (Equiv.Perm (Fin n))} {κ : Type*}
    (signature : BoolSeq n × BoolSeq n → κ)
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hInvariant : PermutationInvariantPairSignature κ signature)
    (hSeparated : PairSignatureSeparated signature labels)
    {σ : Equiv.Perm (Fin n)}
    (hUnion : preservesPairwise (selectedGraph labels) σ) :
    ∀ α ∈ labels, preservesLabel α σ := by
  intro α hα
  have image_component : ∀ x ∈ α.source,
      ∃ β ∈ labels,
        x.rightAct σ ∈ β.source ∧
        (α.label x).rightAct σ = β.label (x.rightAct σ) := by
    intro x hx
    have hedge : (x, α.label x) ∈ selectedGraph labels :=
      ⟨α, hα, hx, rfl⟩
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hUnion (x, α.label x) hedge
    exact ⟨β, hβ, hxβ, hyβ⟩
  constructor
  · intro x hx
    obtain ⟨β, hβ, hxβ, hyβ⟩ := image_component x hx
    have hSignature :
        signature (x, α.label x) =
          signature (x.rightAct σ, β.label (x.rightAct σ)) := by
      rw [← hyβ, hInvariant x (α.label x) σ]
    have hβα : β = α :=
      (hSeparated α hα β hβ x hx (x.rightAct σ) hxβ hSignature).symm
    simpa [hβα] using hxβ
  · intro x hx
    obtain ⟨β, hβ, hxβ, hyβ⟩ := image_component x hx
    have hSignature :
        signature (x, α.label x) =
          signature (x.rightAct σ, β.label (x.rightAct σ)) := by
      rw [← hyβ, hInvariant x (α.label x) σ]
    have hβα : β = α :=
      (hSeparated α hα β hβ x hx (x.rightAct σ) hxβ hSignature).symm
    simpa [hβα] using hyβ.symm

/-- A finite separating family whose actual union components are identified by
an invariant signature has selected-union stabilizer at most `G`. -/
theorem orbitSeparatedSelectedExact_of_pairSignature
    (G : Subgroup (Equiv.Perm (Fin n))) {κ : Type*}
    (signature : BoolSeq n × BoolSeq n → κ)
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hInvariant : PermutationInvariantPairSignature κ signature)
    (hSignatureSeparated : PairSignatureSeparated signature labels) :
    OrbitSeparatedSelectedExact G := by
  refine ⟨labels, hNonempty, hOrbitSeparated, ?_⟩
  intro σ hσ
  exact hFiniteSeparated σ hσ.1
    (preservesLabel_of_preservesPairwise_selectedGraph signature hInvariant
      hSignatureSeparated hσ.2.1)

/-- Concrete compiler under distinct source Hamming ranks. -/
theorem orbitSeparatedSelectedExact_of_hammingSourceRank
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hRankSeparated : HammingSourceRankSeparated labels) :
    OrbitSeparatedSelectedExact G := by
  apply orbitSeparatedSelectedExact_of_pairSignature G
    (fun p : BoolSeq n × BoolSeq n => hammingWeight p.1)
    labels hNonempty hOrbitSeparated hFiniteSeparated
    sourceRank_signature_invariant
  exact hRankSeparated

/-- Stronger concrete compiler under distinct source-target Hamming signatures. -/
theorem orbitSeparatedSelectedExact_of_hammingSourceTarget
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hRankSeparated : HammingSourceTargetSeparated labels) :
    OrbitSeparatedSelectedExact G := by
  apply orbitSeparatedSelectedExact_of_pairSignature G
    (fun p : BoolSeq n × BoolSeq n =>
      (hammingWeight p.1, hammingWeight p.2))
    labels hNonempty hOrbitSeparated hFiniteSeparated
    sourceTargetRank_signature_invariant
  exact hRankSeparated

/-- End-to-end source-rank compiler to the real residual union graph. -/
theorem recoverableActiveBaseSelection_of_hammingSourceRank
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hRankSeparated : HammingSourceRankSeparated labels) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_hammingSourceRank G labels hNonempty
      hOrbitSeparated hFiniteSeparated hRankSeparated)

/-- End-to-end source-target-rank compiler to the real residual union graph. -/
theorem recoverableActiveBaseSelection_of_hammingSourceTarget
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hRankSeparated : HammingSourceTargetSeparated labels) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_hammingSourceTarget G labels hNonempty
      hOrbitSeparated hFiniteSeparated hRankSeparated)

/-- The exact remaining selection problem after finite compactness: replace any
nonempty finite separating family by an orbit-separated separating family whose
components are distinguished either by source rank or by source-target rank.
No union exactness appears as an input field. -/
def HammingRankSeparatingFamilyCompiler
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] → FiniteSeparatingActiveLabelFamily G labels →
    ∃ compiled : List (ActiveFixedPointFreeLabel G),
      compiled ≠ [] ∧
      sourceOrbitSeparated compiled ∧
      FiniteSeparatingActiveLabelFamily G compiled ∧
      (HammingSourceRankSeparated compiled ∨
        HammingSourceTargetSeparated compiled)

/-- Finite compactness followed by the rank compiler closes recoverability.
This theorem makes the remaining general bridge precise; it does not assert
that every `KActExact` family admits such a rank-separated replacement. -/
theorem KActExact.recoverableActiveBaseSelection_of_hammingRankCompiler
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hK : KActExact G)
    (hCompiler : HammingRankSeparatingFamilyCompiler G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hNonempty, hFinite⟩ :=
    hK.exists_nonempty_finiteSeparatingActiveLabelFamily G hG
  obtain ⟨compiled, hCompiledNonempty, hOrbit, hCompiledFinite, hRank⟩ :=
    hCompiler labels hNonempty hFinite
  cases hRank with
  | inl hSource =>
      exact recoverableActiveBaseSelection_of_hammingSourceRank G compiled
        hCompiledNonempty hOrbit hCompiledFinite hSource
  | inr hSourceTarget =>
      exact recoverableActiveBaseSelection_of_hammingSourceTarget G compiled
        hCompiledNonempty hOrbit hCompiledFinite hSourceTarget

end PermGroupBoolean.FixedPointFree
