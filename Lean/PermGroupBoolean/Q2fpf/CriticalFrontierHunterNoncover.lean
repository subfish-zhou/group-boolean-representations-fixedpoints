import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.HunterOvergroupCriterion
import PermGroupBoolean.Q2fpf.WeightedThreeMixedKraft

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

variable {n : ℕ}

private theorem exists_distinct_mem_of_one_lt_card
    {α : Type*} [DecidableEq α]
    {S : Finset α}
    (hS : 1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hS)
  by_contra hNo
  push_neg at hNo
  have hSubset : S ⊆ ({a} : Finset α) := by
    intro b hb
    simp [hNo a ha b hb]
  have hLe : S.card ≤ 1 := by
    calc
      S.card ≤ ({a} : Finset α).card := Finset.card_le_card hSubset
      _ = 1 := by simp
  omega

/-- The positive-weight owners in a routed finite owner family. Trace-empty
owners are filtered out transparently by the weight test. -/
noncomputable def weightedThreeMixedActiveOwners
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    Finset {H // H ∈ S} :=
  Finset.univ.filter fun H =>
    0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H)

@[simp] theorem mem_weightedThreeMixedActiveOwners_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    {H : {H // H ∈ S}} :
    H ∈ weightedThreeMixedActiveOwners (n := n) S route ↔
      0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) := by
  classical
  unfold weightedThreeMixedActiveOwners
  simp

theorem card_weightedThreeMixedActiveOwners_eq_mixedOnlyOwnerCount_add_zzBearingOwnerCount
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    (weightedThreeMixedActiveOwners (n := n) S route).card =
      weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
        weightedThreeMixedZZBearingOwnerCount (n := n) S route := by
  classical
  unfold weightedThreeMixedActiveOwners
    weightedThreeMixedMixedOnlyOwnerCount
    weightedThreeMixedZZBearingOwnerCount
  calc
    (Finset.univ.filter fun H =>
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H)).card =
      ∑ H, if 0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) then 1 else 0 := by
        simpa using
          (Finset.card_filter
            (s := (Finset.univ : Finset {H // H ∈ S}))
            (p := fun H => 0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H)))
    _ = ∑ H,
          ((match route H with
            | .mixedOnly _ => 1
            | _ => 0) +
              (match route H with
              | .zzBearing _ => 1
              | _ => 0)) := by
              refine Finset.sum_congr rfl ?_
              intro H hH
              cases route H <;> simp [WeightedThreeMixedOwnerRoute.weightNumerator]
    _ =
        (∑ H,
          match route H with
          | .mixedOnly _ => 1
          | _ => 0) +
        ∑ H,
          match route H with
          | .zzBearing _ => 1
          | _ => 0 := by
            rw [Finset.sum_add_distrib]

theorem sum_weightNumerator_weightedThreeMixedActiveOwners_eq_ownerWeightSum
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    ∑ H ∈ weightedThreeMixedActiveOwners (n := n) S route,
      WeightedThreeMixedOwnerRoute.weightNumerator (route H) =
    weightedThreeMixedOwnerWeightSum (n := n) S route := by
  classical
  unfold weightedThreeMixedActiveOwners weightedThreeMixedOwnerWeightSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro H hH
  cases route H <;> simp [WeightedThreeMixedOwnerRoute.weightNumerator]

theorem two_le_card_weightedThreeMixedActiveOwners_of_frontierEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route = 9) :
    2 ≤ (weightedThreeMixedActiveOwners (n := n) S route).card := by
  rw [card_weightedThreeMixedActiveOwners_eq_mixedOnlyOwnerCount_add_zzBearingOwnerCount
    (n := n) S route]
  omega

theorem sum_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData_of_frontierEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route = 9) :
    ∑ H ∈ weightedThreeMixedActiveOwners (n := n) S route,
        (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  let A := weightedThreeMixedActiveOwners (n := n) S route
  let ambient := Fintype.card (VariableZeroPatchData (n := n) G t)
  have hScaled :
      9 *
          (∑ H ∈ A,
            (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) ≤
        ∑ H ∈ A,
          WeightedThreeMixedOwnerRoute.weightNumerator (route H) * ambient := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun H hH =>
      WeightedThreeMixedOwnerRoute.nine_mul_card_variableZeroPatchEventTraceFinset_le_weightNumerator_mul_card_variableZeroPatchData
        (n := n) (G := G) (H := H.1) (t := t) ht (route H)
  have hScaledAmbient :
      9 *
          (∑ H ∈ A,
            (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) ≤
        9 * ambient := by
    calc
      9 *
          (∑ H ∈ A,
            (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card)
          ≤
        ∑ H ∈ A,
          WeightedThreeMixedOwnerRoute.weightNumerator (route H) * ambient := hScaled
      _ =
          (∑ H ∈ A,
            WeightedThreeMixedOwnerRoute.weightNumerator (route H)) * ambient := by
              rw [Finset.sum_mul]
      _ = weightedThreeMixedOwnerWeightSum (n := n) S route * ambient := by
            rw [sum_weightNumerator_weightedThreeMixedActiveOwners_eq_ownerWeightSum
              (n := n) S route]
      _ =
          (3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
              weightedThreeMixedZZBearingOwnerCount (n := n) S route) * ambient := by
                rw [weightedThreeMixedOwnerWeightSum_eq_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount
                  (n := n) S route]
      _ = 9 * ambient := by rw [hFrontier]
  have hGoal : ∑ H ∈ A,
      (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card ≤ ambient := by
    omega
  simpa [A, ambient] using hGoal

/-- Equality-frontier escape for an arbitrary finite owner family. The common
point hypothesis is required only on the positive-weight actual owner traces,
and trace-empty routes are discharged transparently by case analysis. -/
theorem exists_variableZeroPatchData_avoiding_weightedThreeMixed_ownerTraces_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route = 9)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ S},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H ∈ S, D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H := by
  classical
  let A := weightedThreeMixedActiveOwners (n := n) S route
  have hOneLt : 1 < A.card := by
    have hTwoLe : 2 ≤ A.card := by
      simpa [A] using
        (two_le_card_weightedThreeMixedActiveOwners_of_frontierEq
          (n := n) S route hFrontier)
    omega
  obtain ⟨H₁, hH₁, H₂, hH₂, hNe⟩ := exists_distinct_mem_of_one_lt_card hOneLt
  obtain ⟨D, hAvoidFinset⟩ :=
    exists_escape_point_of_sum_card_le_of_commonPoint
      (X := VariableZeroPatchData (n := n) G t)
      (ι := {H // H ∈ S})
      (S := A)
      (E := fun H => variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1)
      (hTwo := ⟨H₁, hH₁, H₂, hH₂, hNe⟩)
      (x := D₀)
      (hx := by
        intro H hH
        have hPos :
            0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) :=
          (mem_weightedThreeMixedActiveOwners_iff (n := n) S route).1 hH
        simpa [variableZeroPatchEventTraceFinset] using hCommon H hPos)
      (hSum :=
        sum_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData_of_frontierEq
          (n := n) (G := G) (t := t) ht S route hFrontier)
  have hAvoidActive :
      ∀ H ∈ A, D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H.1 := by
    intro H hH hTrace
    exact hAvoidFinset H hH (by simpa [variableZeroPatchEventTraceFinset] using hTrace)
  refine ⟨D, ?_⟩
  intro H hH
  let HS : {H // H ∈ S} := ⟨H, hH⟩
  by_cases hPos : 0 < WeightedThreeMixedOwnerRoute.weightNumerator (route HS)
  · exact hAvoidActive HS ((mem_weightedThreeMixedActiveOwners_iff (n := n) S route).2 hPos)
  · cases hRoute : route HS with
    | traceEmpty hEmpty =>
        simpa [HS, hEmpty]
    | mixedOnly d =>
        exfalso
        exact hPos (by simp [hRoute, WeightedThreeMixedOwnerRoute.weightNumerator])
    | zzBearing d =>
        exfalso
        exact hPos (by simp [hRoute, WeightedThreeMixedOwnerRoute.weightNumerator])

theorem exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hCover : minimalProperOvergroupsFinset (n := n) G ⊆ S)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route = 9)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ S},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  obtain ⟨D, hAvoid⟩ :=
    exists_variableZeroPatchData_avoiding_weightedThreeMixed_ownerTraces_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint
      (n := n) (G := G) (t := t) ht S route hFrontier D₀ hCommon
  exact ⟨D,
    symm_eq_variableZeroPatchNowhereZeroGMap_of_avoids_ownerTraces_of_minimalProperOvergroups_subset
      (n := n) (G := G) (t := t) S hCover hAvoid⟩

theorem exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route +
          weightedThreeMixedZZBearingOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 9)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  exact
    exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint
      (n := n) (G := G) (t := t) ht
      (minimalProperOvergroupsFinset (n := n) G) route
      (by intro H hH; exact hH) hFrontier D₀ hCommon

theorem fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hFrontier :
      3 * weightedThreeMixedMixedOnlyOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route +
          weightedThreeMixedZZBearingOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 9)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  obtain ⟨D, hSym⟩ :=
    exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
      (n := n) (G := G) (t := t) ht route hFrontier D₀ hCommon
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D, hSym⟩⟩

theorem three_mul_add_eq_nine_classification
    {m z : ℕ}
    (h : 3 * m + z = 9) :
    (m = 0 ∧ z = 9) ∨
      (m = 1 ∧ z = 6) ∨
      (m = 2 ∧ z = 3) ∨
      (m = 3 ∧ z = 0) := by
  have hm : m ≤ 3 := by
    omega
  interval_cases m <;> omega

theorem fpfRepresentable_of_weightedThreeMixed_frontier_0_9_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hMixed :
      weightedThreeMixedMixedOnlyOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 0)
    (hZZ :
      weightedThreeMixedZZBearingOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 9)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
      (n := n) (G := G) (t := t) ht route (by omega) D₀ hCommon

theorem fpfRepresentable_of_weightedThreeMixed_frontier_1_6_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hMixed :
      weightedThreeMixedMixedOnlyOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 1)
    (hZZ :
      weightedThreeMixedZZBearingOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 6)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
      (n := n) (G := G) (t := t) ht route (by omega) D₀ hCommon

theorem fpfRepresentable_of_weightedThreeMixed_frontier_2_3_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hMixed :
      weightedThreeMixedMixedOnlyOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 2)
    (hZZ :
      weightedThreeMixedZZBearingOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 3)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
      (n := n) (G := G) (t := t) ht route (by omega) D₀ hCommon

theorem fpfRepresentable_of_weightedThreeMixed_frontier_3_0_of_commonPoint_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hMixed :
      weightedThreeMixedMixedOnlyOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 3)
    (hZZ :
      weightedThreeMixedZZBearingOwnerCount
        (n := n) (minimalProperOvergroupsFinset (n := n) G) route = 0)
    (D₀ : VariableZeroPatchData (n := n) G t)
    (hCommon :
      ∀ H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G},
        0 < WeightedThreeMixedOwnerRoute.weightNumerator (route H) →
          D₀ ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_eq_nine_of_commonPoint_minimalProperOvergroups
      (n := n) (G := G) (t := t) ht route (by omega) D₀ hCommon

end PermGroupBoolean.Q2fpf
