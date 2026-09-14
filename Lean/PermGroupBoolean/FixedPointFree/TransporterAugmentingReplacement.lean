/-
# TransporterAugmentingReplacement — actual coverage exchange and a finite potential

This file attacks the existence step rather than the already-complete union
endpoint.  It records the exact check needed for replacing one selected actual
label without losing any bad-permutation coverage, and the strict potential
available when a genuinely uncovered bad permutation is augmented.
-/

import PermGroupBoolean.FixedPointFree.VennActualMatching

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- The *actual* finite set of bad coordinate permutations rejected by a label. -/
noncomputable def actualBadCoverage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Finset (BadPermutation G) := by
  classical
  exact Finset.univ.filter (ActualLabelCovers α)

@[simp] theorem mem_actualBadCoverage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (b : BadPermutation G) :
    b ∈ actualBadCoverage α ↔ ActualLabelCovers α b := by
  classical
  simp [actualBadCoverage]

/-- Coverage of a finite selected list, retained as a computable finite set. -/
noncomputable def actualBadCoverageUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Finset (BadPermutation G) :=
  labels.foldr (fun α covered => actualBadCoverage α ∪ covered) ∅

@[simp] theorem mem_actualBadCoverageUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) (b : BadPermutation G) :
    b ∈ actualBadCoverageUnion labels ↔
      ∃ α ∈ labels, ActualLabelCovers α b := by
  classical
  induction labels with
  | nil => simp [actualBadCoverageUnion]
  | cons α labels ih =>
      change (b ∈ actualBadCoverage α ∪ actualBadCoverageUnion labels) ↔ _
      simp [ih]

/-- Remove every occurrence equal to `old`, using classical propositional
decidability rather than a `BEq` instance for the function-bearing label. -/
noncomputable def actualLabelSurvivors
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old : ActiveFixedPointFreeLabel G) : List (ActiveFixedPointFreeLabel G) := by
  classical
  exact labels.filter (fun α => α ≠ old)

@[simp] theorem mem_actualLabelSurvivors
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old α : ActiveFixedPointFreeLabel G) :
    α ∈ actualLabelSurvivors labels old ↔ α ∈ labels ∧ α ≠ old := by
  classical
  simp [actualLabelSurvivors]

/-- The finite uncovered-bad component of the augmenting potential. -/
noncomputable def uncoveredBadPotential
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (BadPermutation G)) \
    actualBadCoverageUnion labels).card

/-- A raw cover is exactly the zero locus of the actual uncovered potential. -/
theorem uncoveredBadPotential_eq_zero_iff
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) :
    uncoveredBadPotential G labels = 0 ↔
      ∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b := by
  classical
  rw [uncoveredBadPotential, Finset.card_eq_zero]
  simp only [Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro h b
    exact (mem_actualBadCoverageUnion labels b).mp (h (Finset.mem_univ b))
  · intro h b _
    exact (mem_actualBadCoverageUnion labels b).mpr (h b)

/-- **Actual exchange lemma.**  The displayed finite-set inclusion is the
checkable condition for replacing `old` by `fresh`: every bad permutation
formerly covered by `old` is either covered by `fresh`, or was redundantly
covered by a surviving label.  Under precisely this condition no coverage is
lost. -/
theorem actualBadCoverageUnion_subset_replace
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old fresh : ActiveFixedPointFreeLabel G)
    (hExchange : actualBadCoverage old ⊆
      actualBadCoverage fresh ∪ actualBadCoverageUnion (actualLabelSurvivors labels old)) :
    actualBadCoverageUnion labels ⊆
      actualBadCoverageUnion (fresh :: actualLabelSurvivors labels old) := by
  classical
  intro b hb
  rw [mem_actualBadCoverageUnion] at hb ⊢
  obtain ⟨α, hα, hCover⟩ := hb
  by_cases hαold : α = old
  · subst α
    have hbOld : b ∈ actualBadCoverage old :=
      (mem_actualBadCoverage old b).mpr hCover
    have hbNew := hExchange hbOld
    rcases Finset.mem_union.mp hbNew with hbFresh | hbRest
    · exact ⟨fresh, by simp, (mem_actualBadCoverage fresh b).mp hbFresh⟩
    · obtain ⟨β, hβ, hβCover⟩ :=
        (mem_actualBadCoverageUnion (actualLabelSurvivors labels old) b).mp hbRest
      exact ⟨β, by simp [hβ], hβCover⟩
  · exact ⟨α, by simp [hα, hαold], hCover⟩

/-- Replacement under the checkable inclusion preserves finite separation. -/
theorem finiteSeparating_replace_of_coverage_inclusion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (old fresh : ActiveFixedPointFreeLabel G)
    (hFinite : FiniteSeparatingActiveLabelFamily G labels)
    (hExchange : actualBadCoverage old ⊆
      actualBadCoverage fresh ∪ actualBadCoverageUnion (actualLabelSurvivors labels old)) :
    FiniteSeparatingActiveLabelFamily G (fresh :: actualLabelSurvivors labels old) := by
  have hCover : ∀ b : BadPermutation G, b ∈ actualBadCoverageUnion labels := by
    intro b
    by_contra hb
    have hPres : ∀ α ∈ labels, preservesLabel α b.1 := by
      intro α hα
      by_contra hReject
      exact hb ((mem_actualBadCoverageUnion labels b).mpr ⟨α, hα, hReject⟩)
    exact b.2.2 (hFinite b.1 b.2.1 hPres)
  intro σ hσOutside hPres
  by_contra hσG
  let b : BadPermutation G := ⟨σ, hσOutside, hσG⟩
  have hbNew := actualBadCoverageUnion_subset_replace labels old fresh hExchange (hCover b)
  obtain ⟨α, hα, hReject⟩ :=
    (mem_actualBadCoverageUnion (fresh :: actualLabelSurvivors labels old) b).mp hbNew
  exact hReject (hPres α hα)

/-- Adding a label never increases the actual uncovered-bad potential. -/
theorem uncoveredBadPotential_cons_le
    (G : Subgroup (Equiv.Perm (Fin n)))
    (fresh : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G)) :
    uncoveredBadPotential G (fresh :: labels) ≤
      uncoveredBadPotential G labels := by
  classical
  apply Finset.card_le_card
  intro b
  simp [actualBadCoverageUnion]

/-- Boolean-realized strict augmentation: if `fresh` rejects one currently
uncovered *actual coordinate permutation*, then the first component of the
potential strictly decreases.  Thus an augment-only phase cannot cycle. -/
theorem uncoveredBadPotential_cons_lt_of_covers
    (G : Subgroup (Equiv.Perm (Fin n)))
    (fresh : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (b : BadPermutation G)
    (hbUncovered : b ∉ actualBadCoverageUnion labels)
    (hbFresh : ActualLabelCovers fresh b) :
    uncoveredBadPotential G (fresh :: labels) <
      uncoveredBadPotential G labels := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro c
    simp [actualBadCoverageUnion]
  · intro hEq
    have hbOld : b ∈ (Finset.univ : Finset (BadPermutation G)) \
        actualBadCoverageUnion labels := by simp [hbUncovered]
    have hbNew : b ∉ (Finset.univ : Finset (BadPermutation G)) \
        actualBadCoverageUnion (fresh :: labels) := by
      simp [actualBadCoverageUnion, hbFresh]
    exact hbNew (hEq ▸ hbOld)

/-- `KActExact` supplies the strict augmenting label whenever the potential is
nonzero; importantly this says nothing about conflicts newly introduced by that
label. -/
theorem KActExact.exists_strict_uncovered_augment
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hK : KActExact G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (hpos : 0 < uncoveredBadPotential G labels) :
    ∃ fresh : ActiveFixedPointFreeLabel G,
      uncoveredBadPotential G (fresh :: labels) <
        uncoveredBadPotential G labels := by
  classical
  have hne : ((Finset.univ : Finset (BadPermutation G)) \
      actualBadCoverageUnion labels).Nonempty := by
    exact Finset.card_pos.mp (show ((Finset.univ : Finset (BadPermutation G)) \
      actualBadCoverageUnion labels).card > 0 from hpos)
  obtain ⟨b, hb⟩ := hne
  have hbUncovered : b ∉ actualBadCoverageUnion labels := by
    simpa using hb
  obtain ⟨fresh, hfresh⟩ := hK.exists_actualLabelCandidate G b
  exact ⟨fresh, uncoveredBadPotential_cons_lt_of_covers G fresh labels b
    hbUncovered hfresh⟩

end PermGroupBoolean.FixedPointFree
