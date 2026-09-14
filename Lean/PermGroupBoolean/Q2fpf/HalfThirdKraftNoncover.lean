import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.MapClosureOvergroupPunctureLoss

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

variable {n : ℕ}

/-- Finset realization of a family union as `biUnion` of event finsets. -/
theorem overgroupFamilyEventUnionFinset_eq_biUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    overgroupFamilyEventUnionFinset (n := n) (G := G) S =
      S.biUnion (fun H => overgroupEventFinset (n := n) (G := G) H) := by
  classical
  ext t
  simp [overgroupFamilyEventUnionFinset, Finset.mem_biUnion]

/-- Union-cardinality subadditivity for finite overgroup families:
`|⋃_{H∈S} E_H| ≤ ∑_{H∈S} |E_H|`. -/
theorem card_overgroupFamilyEventUnionFinset_le_sum_card_overgroupEventFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    (overgroupFamilyEventUnionFinset (n := n) (G := G) S).card ≤
      ∑ H ∈ S, (overgroupEventFinset (n := n) (G := G) H).card := by
  classical
  calc
    (overgroupFamilyEventUnionFinset (n := n) (G := G) S).card
        = (S.biUnion (fun H => overgroupEventFinset (n := n) (G := G) H)).card := by
          rw [overgroupFamilyEventUnionFinset_eq_biUnion (n := n) (G := G) S]
    _ ≤ ∑ H ∈ S, (overgroupEventFinset (n := n) (G := G) H).card :=
      Finset.card_biUnion_le

/-- If every `H ∈ S` contains `G`, the family union card is bounded by the sum
of `Fintype.card (NowhereZeroGMap H)` terms. -/
theorem card_overgroupFamilyEventUnionFinset_le_sum_card_nowhereZeroGMap_of_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hLe : ∀ H ∈ S, G ≤ H) :
    (overgroupFamilyEventUnionFinset (n := n) (G := G) S).card ≤
      ∑ H ∈ S, Fintype.card (NowhereZeroGMap H) := by
  classical
  calc
    (overgroupFamilyEventUnionFinset (n := n) (G := G) S).card
        ≤ ∑ H ∈ S, (overgroupEventFinset (n := n) (G := G) H).card :=
          card_overgroupFamilyEventUnionFinset_le_sum_card_overgroupEventFinset
            (n := n) (G := G) S
    _ = ∑ H ∈ S, Fintype.card (NowhereZeroGMap H) := by
          refine Finset.sum_congr rfl ?_
          intro H hH
          simpa using
            card_overgroupEventFinset (n := n) (G := G) (H := H) (hLe H hH)

/-- Proper-family specialization of the previous bound. -/
theorem card_overgroupFamilyEventUnionFinset_le_sum_card_nowhereZeroGMap_of_proper
    {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hProper : ∀ H ∈ S, G < H) :
    (overgroupFamilyEventUnionFinset (n := n) (G := G) S).card ≤
      ∑ H ∈ S, Fintype.card (NowhereZeroGMap H) :=
  card_overgroupFamilyEventUnionFinset_le_sum_card_nowhereZeroGMap_of_le
    (n := n) (G := G) S (fun H hH => (hProper H hH).le)

/-- Minimal proper-overgroup union card is bounded by the corresponding card-sum. -/
theorem card_minimalProperOvergroupEventUnionFinset_le_sum_card_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))} :
    (minimalProperOvergroupEventUnionFinset (n := n) G).card ≤
      ∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H) := by
  classical
  simpa [minimalProperOvergroupEventUnionFinset] using
    card_overgroupFamilyEventUnionFinset_le_sum_card_nowhereZeroGMap_of_proper
      (n := n) (G := G) (minimalProperOvergroupsFinset (n := n) G)
      (fun H hH =>
        (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hH |>.1)

/-- Conditional family/Kraft theorem: if the minimal-proper-overgroup card-sum
is strictly below ambient cardinality, then an exact witness exists. -/
theorem exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSum :
      (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H)) <
        Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hUnionLt :
      (minimalProperOvergroupEventUnionFinset (n := n) G).card <
        Fintype.card (NowhereZeroGMap G) :=
    lt_of_le_of_lt
      (card_minimalProperOvergroupEventUnionFinset_le_sum_card_minimalProperOvergroups
        (n := n) (G := G))
      hSum
  exact exists_exactNowhereZeroGMap_of_minimalProperOvergroupEventUnion_card_lt
    (n := n) (G := G) hUnionLt

/-- FPF endpoint of the conditional family/Kraft theorem. -/
theorem fpfRepresentable_of_sum_card_minimalProperOvergroups_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSum :
      (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H)) <
        Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    (n := n) (G := G) hSum

/-- Minimal proper overgroups where source-orbit merge is absent. -/
noncomputable def minimalProperOvergroupsNoMergeFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact (minimalProperOvergroupsFinset (n := n) G).filter fun H => ¬ SourceOrbitMerge G H

/-- Minimal proper overgroups where source-orbit merge is present. -/
noncomputable def minimalProperOvergroupsMergeFinset
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact (minimalProperOvergroupsFinset (n := n) G).filter fun H => SourceOrbitMerge G H

@[simp] theorem mem_minimalProperOvergroupsNoMergeFinset_iff
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G ↔
      H ∈ minimalProperOvergroupsFinset (n := n) G ∧ ¬ SourceOrbitMerge G H := by
  classical
  simp [minimalProperOvergroupsNoMergeFinset]

@[simp] theorem mem_minimalProperOvergroupsMergeFinset_iff
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    H ∈ minimalProperOvergroupsMergeFinset (n := n) G ↔
      H ∈ minimalProperOvergroupsFinset (n := n) G ∧ SourceOrbitMerge G H := by
  classical
  simp [minimalProperOvergroupsMergeFinset]

/-- Mixed half/third finite-family counting under `mapClosure G = G`:
with `a = |no-merge minimal proper overgroups|` and
`b = |merge minimal proper overgroups|`,
```
6 * (sum of event cards) ≤ (3*a + 2*b) * Q
```
where `Q = card (NowhereZeroGMap G)`. -/
theorem six_mul_sum_card_minimalProperOvergroups_le_weighted_ambient_of_mapClosure_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G) :
    6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
      Fintype.card (NowhereZeroGMap H)) ≤
      (3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card) *
        Fintype.card (NowhereZeroGMap G) := by
  classical
  let Q : ℕ := Fintype.card (NowhereZeroGMap G)
  have hNoMergeScaled :
      6 * (∑ H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H)) ≤
        3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card * Q := by
    calc
      6 * (∑ H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H))
          = ∑ H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G,
              6 * Fintype.card (NowhereZeroGMap H) := by
                rw [Finset.mul_sum]
      _ ≤ ∑ _H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G, 3 * Q := by
            refine Finset.sum_le_sum ?_
            intro H hH
            have hHmem :
                H ∈ minimalProperOvergroupsFinset (n := n) G :=
              (mem_minimalProperOvergroupsNoMergeFinset_iff
                (n := n) (G := G) (H := H)).1 hH |>.1
            have hProper : G < H :=
              (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
            have hNoMerge : ¬ SourceOrbitMerge G H :=
              (mem_minimalProperOvergroupsNoMergeFinset_iff
                (n := n) (G := G) (H := H)).1 hH |>.2
            have hHalf :
                EventHalfBound G H :=
              eventHalfBound_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
                (n := n) (G := G) (H := H) hClosure hProper hNoMerge
            have hScaled : 6 * Fintype.card (NowhereZeroGMap H) ≤ 3 * Q := by
              have hMul : 3 * (2 * Fintype.card (NowhereZeroGMap H)) ≤ 3 * Q :=
                Nat.mul_le_mul_left 3 (by simpa [Q] using hHalf.bound)
              omega
            exact hScaled
      _ = (minimalProperOvergroupsNoMergeFinset (n := n) G).card * (3 * Q) := by
            simp
      _ = 3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card * Q := by
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hMergeScaled :
      6 * (∑ H ∈ minimalProperOvergroupsMergeFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H)) ≤
        2 * (minimalProperOvergroupsMergeFinset (n := n) G).card * Q := by
    calc
      6 * (∑ H ∈ minimalProperOvergroupsMergeFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H))
          = ∑ H ∈ minimalProperOvergroupsMergeFinset (n := n) G,
              6 * Fintype.card (NowhereZeroGMap H) := by
                rw [Finset.mul_sum]
      _ ≤ ∑ _H ∈ minimalProperOvergroupsMergeFinset (n := n) G, 2 * Q := by
            refine Finset.sum_le_sum ?_
            intro H hH
            have hHmem :
                H ∈ minimalProperOvergroupsFinset (n := n) G :=
              (mem_minimalProperOvergroupsMergeFinset_iff
                (n := n) (G := G) (H := H)).1 hH |>.1
            have hProper : G < H :=
              (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
            have hMerge : SourceOrbitMerge G H :=
              (mem_minimalProperOvergroupsMergeFinset_iff
                (n := n) (G := G) (H := H)).1 hH |>.2
            have hThird : EventThirdBound G H :=
              eventThirdBound_of_sourceOrbitMerge_of_proper
                (n := n) (G := G) (H := H) hProper hMerge
            have hScaled : 6 * Fintype.card (NowhereZeroGMap H) ≤ 2 * Q := by
              have hMul : 2 * (3 * Fintype.card (NowhereZeroGMap H)) ≤ 2 * Q :=
                Nat.mul_le_mul_left 2 (by simpa [Q] using hThird.bound)
              omega
            exact hScaled
      _ = (minimalProperOvergroupsMergeFinset (n := n) G).card * (2 * Q) := by
            simp
      _ = 2 * (minimalProperOvergroupsMergeFinset (n := n) G).card * Q := by
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hSplit :
      (∑ H ∈ minimalProperOvergroupsMergeFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H)) +
        (∑ H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H)) =
      ∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap H) := by
    simpa [minimalProperOvergroupsMergeFinset, minimalProperOvergroupsNoMergeFinset] using
      (Finset.sum_filter_add_sum_filter_not
        (s := minimalProperOvergroupsFinset (n := n) G)
        (p := fun H => SourceOrbitMerge G H)
        (f := fun H => Fintype.card (NowhereZeroGMap H)))
  have hAssemble :
      6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H)) ≤
        2 * (minimalProperOvergroupsMergeFinset (n := n) G).card * Q +
          3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card * Q := by
    calc
      6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H))
          =
            6 * (∑ H ∈ minimalProperOvergroupsMergeFinset (n := n) G,
                  Fintype.card (NowhereZeroGMap H)) +
              6 * (∑ H ∈ minimalProperOvergroupsNoMergeFinset (n := n) G,
                  Fintype.card (NowhereZeroGMap H)) := by
                    rw [← hSplit, Nat.mul_add]
      _ ≤ 2 * (minimalProperOvergroupsMergeFinset (n := n) G).card * Q +
            3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card * Q := by
              exact Nat.add_le_add hMergeScaled hNoMergeScaled
  calc
    6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H))
        ≤
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card * Q +
            3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card * Q :=
      hAssemble
    _ = (3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card) * Q := by
            rw [← Nat.add_mul, Nat.add_comm]
    _ =
      (3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card) *
        Fintype.card (NowhereZeroGMap G) := by
          simp [Q]

/-- Strict mixed-family Kraft sum under the explicit weighted condition
`3*a + 2*b < 6` (with `a` no-merge count, `b` merge count). -/
theorem sum_card_minimalProperOvergroups_lt_ambient_of_mapClosure_eq_of_weighted_lt_six
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hWeight :
      3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card < 6)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
      Fintype.card (NowhereZeroGMap H)) <
      Fintype.card (NowhereZeroGMap G) := by
  let Q : ℕ := Fintype.card (NowhereZeroGMap G)
  have hQpos : 0 < Q := Fintype.card_pos_iff.mpr hAmbient
  have hScaled :
      6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
            Fintype.card (NowhereZeroGMap H)) ≤
        (3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
            2 * (minimalProperOvergroupsMergeFinset (n := n) G).card) * Q := by
    simpa [Q] using
      six_mul_sum_card_minimalProperOvergroups_le_weighted_ambient_of_mapClosure_eq
        (n := n) (G := G) hClosure
  have hWeightedLt : (3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
      2 * (minimalProperOvergroupsMergeFinset (n := n) G).card) * Q < 6 * Q :=
    Nat.mul_lt_mul_of_pos_right hWeight hQpos
  have hSixLt :
      6 * (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
            Fintype.card (NowhereZeroGMap H)) < 6 * Q :=
    lt_of_le_of_lt hScaled hWeightedLt
  have hSumLtQ :
      (∑ H ∈ minimalProperOvergroupsFinset (n := n) G,
          Fintype.card (NowhereZeroGMap H)) < Q := by
    omega
  simpa [Q] using hSumLtQ

/-- Exact-witness endpoint from the weighted mixed half/third condition. -/
theorem exists_exactNowhereZeroGMap_of_mapClosure_eq_of_weighted_lt_six
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hWeight :
      3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card < 6)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  exact exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    (n := n) (G := G)
    (sum_card_minimalProperOvergroups_lt_ambient_of_mapClosure_eq_of_weighted_lt_six
      (n := n) (G := G) hClosure hWeight hAmbient)

/-- FPF endpoint from the weighted mixed half/third condition. -/
theorem fpfRepresentable_of_mapClosure_eq_of_weighted_lt_six
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hWeight :
      3 * (minimalProperOvergroupsNoMergeFinset (n := n) G).card +
          2 * (minimalProperOvergroupsMergeFinset (n := n) G).card < 6)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_mapClosure_eq_of_weighted_lt_six
    (n := n) (G := G) hClosure hWeight hAmbient

/-- **0-family corollary**: when there are no minimal proper overgroups, a
nonempty ambient type already yields an exact witness. -/
theorem exists_exactNowhereZeroGMap_of_zero_minimalProperOvergroups_of_nonempty_ambient
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hEmpty : minimalProperOvergroupsFinset (n := n) G = ∅)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) :=
  exists_exactNowhereZeroGMap_of_no_minimalProperOvergroups
    (n := n) (G := G) hEmpty hAmbient

/-- **0-family corollary (FPF form)**. -/
theorem fpfRepresentable_of_zero_minimalProperOvergroups_of_nonempty_ambient
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hEmpty : minimalProperOvergroupsFinset (n := n) G = ∅)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_zero_minimalProperOvergroups_of_nonempty_ambient
    (n := n) (G := G) hEmpty hAmbient

/-- **1-family corollary** under `mapClosure G = G`: one minimal proper
overgroup always has a half-bound, hence strict card inequality when `Q > 0`. -/
theorem exists_exactNowhereZeroGMap_of_singleton_minimalProperOvergroups_mapClosure_eq
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    simp [hEnum]
  have hProper : G < H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
  have hHalf : EventHalfBound G H :=
    eventHalfBound_of_mapClosure_eq_of_proper (n := n) (G := G) (H := H) hClosure hProper
  have hQpos : 0 < Fintype.card (NowhereZeroGMap G) := Fintype.card_pos_iff.mpr hAmbient
  have hCardLt :
      Fintype.card (NowhereZeroGMap H) <
        Fintype.card (NowhereZeroGMap G) := by
    have hLe :
        Fintype.card (NowhereZeroGMap H) ≤
          Fintype.card (NowhereZeroGMap G) := by
      calc
        Fintype.card (NowhereZeroGMap H) ≤ 2 * Fintype.card (NowhereZeroGMap H) := by omega
        _ ≤ Fintype.card (NowhereZeroGMap G) := hHalf.bound
    have hNe :
        Fintype.card (NowhereZeroGMap H) ≠
          Fintype.card (NowhereZeroGMap G) := by
      intro hEq
      have : 2 * Fintype.card (NowhereZeroGMap G) ≤ Fintype.card (NowhereZeroGMap G) := by
        simpa [hEq] using hHalf.bound
      omega
    exact lt_of_le_of_ne hLe hNe
  exact exists_exactNowhereZeroGMap_of_singleton_minimalProperOvergroups_card_lt
    (n := n) (G := G) (H := H) hEnum hCardLt

/-- **1-family corollary (FPF form)** under `mapClosure G = G`. -/
theorem fpfRepresentable_of_singleton_minimalProperOvergroups_mapClosure_eq
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_singleton_minimalProperOvergroups_mapClosure_eq
    (n := n) (G := G) (H := H) hClosure hEnum hAmbient

/-- **2-family mixed corollary (cost `5/6`)**:
for one no-merge half-bound event and one merge third-bound event, strict Kraft
sum follows without any intersection hypothesis. -/
theorem exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_mixedHalfThird_costFiveSixths
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hNoMergeH : ¬ SourceOrbitMerge G H)
    (hMergeJ : SourceOrbitMerge G J)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hNe : H ≠ J := by
    intro hEq
    subst hEq
    exact hNoMergeH hMergeJ
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp [hNe]
  have hJmem : J ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hHproper : G < H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
  have hJproper : G < J :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := J)).1 hJmem |>.1
  have hHalfH : EventHalfBound G H :=
    eventHalfBound_of_mapClosure_eq_of_proper_of_no_sourceOrbitMerge
      (n := n) (G := G) (H := H) hClosure hHproper hNoMergeH
  have hThirdJ : EventThirdBound G J :=
    eventThirdBound_of_sourceOrbitMerge_of_proper
      (n := n) (G := G) (H := J) hJproper hMergeJ
  have hQpos : 0 < Fintype.card (NowhereZeroGMap G) := Fintype.card_pos_iff.mpr hAmbient
  have hPairSumLt :
      Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J) <
        Fintype.card (NowhereZeroGMap G) := by
    have hScaled :
        6 * (Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J)) ≤
          5 * Fintype.card (NowhereZeroGMap G) := by
      have hH6 : 6 * Fintype.card (NowhereZeroGMap H) ≤ 3 * Fintype.card (NowhereZeroGMap G) := by
        have hMul : 3 * (2 * Fintype.card (NowhereZeroGMap H)) ≤
            3 * Fintype.card (NowhereZeroGMap G) :=
          Nat.mul_le_mul_left 3 hHalfH.bound
        omega
      have hJ6 : 6 * Fintype.card (NowhereZeroGMap J) ≤ 2 * Fintype.card (NowhereZeroGMap G) := by
        have hMul : 2 * (3 * Fintype.card (NowhereZeroGMap J)) ≤
            2 * Fintype.card (NowhereZeroGMap G) :=
          Nat.mul_le_mul_left 2 hThirdJ.bound
        omega
      omega
    have hScaledLt :
        6 * (Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J)) <
          6 * Fintype.card (NowhereZeroGMap G) := by
      have hFiveLtSix :
          5 * Fintype.card (NowhereZeroGMap G) <
            6 * Fintype.card (NowhereZeroGMap G) :=
        Nat.mul_lt_mul_of_pos_right (by decide : 5 < 6) hQpos
      exact lt_of_le_of_lt hScaled hFiveLtSix
    omega
  have hFamilySumLt :
      (∑ K ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap K)) <
        Fintype.card (NowhereZeroGMap G) := by
    rw [hEnum]
    simpa [hNe, Nat.add_comm] using hPairSumLt
  exact exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    (n := n) (G := G) hFamilySumLt

/-- **2-family mixed corollary (FPF form)**. -/
theorem fpfRepresentable_of_pair_minimalProperOvergroups_mixedHalfThird_costFiveSixths
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hClosure : mapClosure G = G)
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hNoMergeH : ¬ SourceOrbitMerge G H)
    (hMergeJ : SourceOrbitMerge G J)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_mixedHalfThird_costFiveSixths
    (n := n) (G := G) (H := H) (J := J) hClosure hEnum hNoMergeH hMergeJ hAmbient

/-- **2-family corollary (two-third, cost `4/6`)**:
two merge-third bounds already force strict Kraft sum without intersection data. -/
theorem exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_twoThird_costFourSixths
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hHJ : H ≠ J)
    (hMergeH : SourceOrbitMerge G H)
    (hMergeJ : SourceOrbitMerge G J)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp [hHJ]
  have hJmem : J ∈ minimalProperOvergroupsFinset (n := n) G := by
    rw [hEnum]
    simp
  have hHproper : G < H :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).1 hHmem |>.1
  have hJproper : G < J :=
    (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := J)).1 hJmem |>.1
  have hThirdH : EventThirdBound G H :=
    eventThirdBound_of_sourceOrbitMerge_of_proper
      (n := n) (G := G) (H := H) hHproper hMergeH
  have hThirdJ : EventThirdBound G J :=
    eventThirdBound_of_sourceOrbitMerge_of_proper
      (n := n) (G := G) (H := J) hJproper hMergeJ
  have hQpos : 0 < Fintype.card (NowhereZeroGMap G) := Fintype.card_pos_iff.mpr hAmbient
  have hPairSumLt :
      Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J) <
        Fintype.card (NowhereZeroGMap G) := by
    have hScaled :
        6 * (Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J)) ≤
          4 * Fintype.card (NowhereZeroGMap G) := by
      have hH6 : 6 * Fintype.card (NowhereZeroGMap H) ≤ 2 * Fintype.card (NowhereZeroGMap G) := by
        have hMul : 2 * (3 * Fintype.card (NowhereZeroGMap H)) ≤
            2 * Fintype.card (NowhereZeroGMap G) :=
          Nat.mul_le_mul_left 2 hThirdH.bound
        omega
      have hJ6 : 6 * Fintype.card (NowhereZeroGMap J) ≤ 2 * Fintype.card (NowhereZeroGMap G) := by
        have hMul : 2 * (3 * Fintype.card (NowhereZeroGMap J)) ≤
            2 * Fintype.card (NowhereZeroGMap G) :=
          Nat.mul_le_mul_left 2 hThirdJ.bound
        omega
      omega
    have hScaledLt :
        6 * (Fintype.card (NowhereZeroGMap H) + Fintype.card (NowhereZeroGMap J)) <
          6 * Fintype.card (NowhereZeroGMap G) := by
      have hFourLtSix :
          4 * Fintype.card (NowhereZeroGMap G) <
            6 * Fintype.card (NowhereZeroGMap G) :=
        Nat.mul_lt_mul_of_pos_right (by decide : 4 < 6) hQpos
      exact lt_of_le_of_lt hScaled hFourLtSix
    omega
  have hFamilySumLt :
      (∑ K ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap K)) <
        Fintype.card (NowhereZeroGMap G) := by
    rw [hEnum]
    simpa [hHJ, Nat.add_comm] using hPairSumLt
  exact exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    (n := n) (G := G) hFamilySumLt

/-- **2-family two-third corollary (FPF form)**. -/
theorem fpfRepresentable_of_pair_minimalProperOvergroups_twoThird_costFourSixths
    {G H J : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hHJ : H ≠ J)
    (hMergeH : SourceOrbitMerge G H)
    (hMergeJ : SourceOrbitMerge G J)
    (hAmbient : Nonempty (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_pair_minimalProperOvergroups_twoThird_costFourSixths
    (n := n) (G := G) (H := H) (J := J) hEnum hHJ hMergeH hMergeJ hAmbient

/-- **3-family boundary corollary (honest conditional form)**:
there is no automatic strictness from raw coefficient `3 × (1/3) = 1`;
therefore this theorem keeps the load-bearing hypothesis as an explicit
actual-card-sum inequality. -/
theorem exists_exactNowhereZeroGMap_of_triple_minimalProperOvergroups_actual_card_sum_lt
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J, K} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hHJ : H ≠ J) (hHK : H ≠ K) (hJK : J ≠ K)
    (hCard :
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) +
        Fintype.card (NowhereZeroGMap K) <
      Fintype.card (NowhereZeroGMap G)) :
    Nonempty (ExactNowhereZeroGMap G) := by
  have hFamilySumLt :
      (∑ L ∈ minimalProperOvergroupsFinset (n := n) G,
        Fintype.card (NowhereZeroGMap L)) <
        Fintype.card (NowhereZeroGMap G) := by
    rw [hEnum]
    simpa [hHJ, hHK, hJK, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCard
  exact exists_exactNowhereZeroGMap_of_sum_card_minimalProperOvergroups_lt
    (n := n) (G := G) hFamilySumLt

/-- **3-family boundary corollary (FPF form)** with explicit actual-card-sum
hypothesis. -/
theorem fpfRepresentable_of_triple_minimalProperOvergroups_actual_card_sum_lt
    {G H J K : Subgroup (Equiv.Perm (Fin n))}
    (hEnum : minimalProperOvergroupsFinset (n := n) G =
      ({H, J, K} : Finset (Subgroup (Equiv.Perm (Fin n)))))
    (hHJ : H ≠ J) (hHK : H ≠ K) (hJK : J ≠ K)
    (hCard :
      Fintype.card (NowhereZeroGMap H) +
        Fintype.card (NowhereZeroGMap J) +
        Fintype.card (NowhereZeroGMap K) <
      Fintype.card (NowhereZeroGMap G)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact exists_exactNowhereZeroGMap_of_triple_minimalProperOvergroups_actual_card_sum_lt
    (n := n) (G := G) (H := H) (J := J) (K := K) hEnum hHJ hHK hJK hCard

end PermGroupBoolean.Q2fpf
