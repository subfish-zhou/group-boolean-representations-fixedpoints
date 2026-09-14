/-
# Q2fpf/KActExactDischarge.lean — structural facts around the KActExact gap

Round 41b tried to close the remaining direct QCert recoverability obligation
(formerly hidden behind the branch-valued `qcertRouting` axiom):

```
G ≠ ⊥ → KActExact G → RecoverableActiveBaseSelection G
```

The direct compactness route gives finite active labels, but it does not give
the `sourcePairwiseDisjoint` field required by `RecoverableActiveBaseSelection`.
This file records the Lean-side structural reason: active-label sources are
transitive `G`-orbits, hence two sources either are disjoint or are equal.  So
`sourcePairwiseDisjoint` is exactly the condition that a selected finite family
uses at most one distinct label on each source orbit.

No axioms, no `sorry`.
-/

import PermGroupBoolean.Q2fpf.RoutingDischarge

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- An active FPF label has a nonempty source. -/
theorem activeFPFLabel_source_nonempty
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    α.source.Nonempty := by
  obtain ⟨x, hx, _⟩ := α.active
  exact ⟨x, hx⟩

/-- If two active-label sources meet, then they are the same transitive
`G`-orbit. -/
theorem activeFPFLabel_source_eq_of_mem_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    {x : BoolSeq n} (hxα : x ∈ α.source) (hxβ : x ∈ β.source) :
    α.source = β.source := by
  ext y
  constructor
  · intro hyα
    obtain ⟨σ, hσ⟩ := α.source_transitive x hxα y hyα
    rw [hσ]
    exact β.source_invariant x hxβ (σ : Equiv.Perm (Fin n)) σ.property
  · intro hyβ
    obtain ⟨σ, hσ⟩ := β.source_transitive x hxβ y hyβ
    rw [hσ]
    exact α.source_invariant x hxα (σ : Equiv.Perm (Fin n)) σ.property

/-- Active-label sources are either disjoint or equal.  This is the precise
orbit-level shape behind `sourcePairwiseDisjoint`. -/
theorem activeFPFLabel_source_disjoint_or_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) :
    Disjoint α.source β.source ∨ α.source = β.source := by
  by_cases hMeet : ∃ x, x ∈ α.source ∧ x ∈ β.source
  · right
    obtain ⟨x, hxα, hxβ⟩ := hMeet
    exact activeFPFLabel_source_eq_of_mem_mem α β hxα hxβ
  · left
    rw [Set.disjoint_left]
    intro x hxα hxβ
    exact hMeet ⟨x, hxα, hxβ⟩

/-- A list of labels is orbit-separated if it contains no two distinct labels
with the same source orbit. -/
def sourceOrbitSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → α.source ≠ β.source

/-- Orbit-separated label families are `sourcePairwiseDisjoint`, because
overlapping active-label sources must be equal. -/
theorem sourcePairwiseDisjoint_of_sourceOrbitSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFPFLabel G)}
    (hSep : sourceOrbitSeparated labels) :
    sourcePairwiseDisjoint labels := by
  intro α hα β hβ hαβ
  cases activeFPFLabel_source_disjoint_or_eq α β with
  | inl hDisj => exact hDisj
  | inr hEq =>
      exact False.elim ((hSep α hα β hβ hαβ) hEq)

/-- Conversely, `sourcePairwiseDisjoint` forbids two distinct selected labels
from having the same source orbit. -/
theorem sourceOrbitSeparated_of_sourcePairwiseDisjoint
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFPFLabel G)}
    (hDisj : sourcePairwiseDisjoint labels) :
    sourceOrbitSeparated labels := by
  intro α hα β hβ hαβ hSource
  have hαnonempty : α.source.Nonempty := activeFPFLabel_source_nonempty α
  obtain ⟨x, hxα⟩ := hαnonempty
  have hxβ : x ∈ β.source := by
    rw [← hSource]
    exact hxα
  have hDisjoint : Disjoint α.source β.source := hDisj α hα β hβ hαβ
  exact (Set.disjoint_iff.mp hDisjoint) ⟨hxα, hxβ⟩

/-- For active-label lists, `sourcePairwiseDisjoint` is exactly
orbit-separation: at most one distinct label per source orbit. -/
theorem sourcePairwiseDisjoint_iff_sourceOrbitSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    sourcePairwiseDisjoint labels ↔ sourceOrbitSeparated labels := by
  constructor
  · exact sourceOrbitSeparated_of_sourcePairwiseDisjoint
  · exact sourcePairwiseDisjoint_of_sourceOrbitSeparated

/-- Equivalent form of `RecoverableActiveBaseSelection` exposing the real
selection constraint as orbit-separation. -/
theorem recoverableActiveBaseSelection_iff_orbitSeparated
    (G : Subgroup (Equiv.Perm (Fin n))) :
    RecoverableActiveBaseSelection G ↔
      ∃ labels : List (ActiveFPFLabel G),
        labels ≠ [] ∧
        sourceOrbitSeparated labels ∧
        graphStabIn (outsideStab G) (residualGraphOf labels) = G := by
  constructor
  · rintro ⟨labels, hNonempty, hDisj, hExact⟩
    exact ⟨labels, hNonempty,
      (sourcePairwiseDisjoint_iff_sourceOrbitSeparated labels).mp hDisj,
      hExact⟩
  · rintro ⟨labels, hNonempty, hSep, hExact⟩
    exact ⟨labels, hNonempty,
      (sourcePairwiseDisjoint_iff_sourceOrbitSeparated labels).mpr hSep,
      hExact⟩

end PermGroupBoolean.Q2fpf
