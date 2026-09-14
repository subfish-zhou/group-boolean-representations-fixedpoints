import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.BoundaryFullSlabRigidity
import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover
import PermGroupBoolean.Q2fpf.ZZMixedCompanion

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

variable {n : ℕ}

/-- Explicit route data for a minimal-proper-overgroup owner in the weighted
`3*m + z` Kraft analysis.  The owner trace is either genuinely empty, controlled
by a mixed companion with third-weight, or controlled by a ZZ companion with
ninth-weight. -/
inductive WeightedThreeMixedOwnerRoute
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) :
    (H : Subgroup (Equiv.Perm (Fin n))) → Type
  | traceEmpty {H}
      (trace_eq_empty :
        variableZeroPatchEventTrace (n := n) (G := G) t H = ∅) :
      WeightedThreeMixedOwnerRoute G t H
  | mixedOnly {H}
      (data : MixedCompanionData (n := n) G t H) :
      WeightedThreeMixedOwnerRoute G t H
  | zzBearing {H}
      (data : ZZMixedCompanionData (n := n) G t H) :
      WeightedThreeMixedOwnerRoute G t H

namespace WeightedThreeMixedOwnerRoute

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

/-- The mixed-owner indicator. -/
def IsMixedOnly
    (r : WeightedThreeMixedOwnerRoute (n := n) G t H) : Prop :=
  match r with
  | .mixedOnly _ => True
  | _ => False

/-- The ZZ-owner indicator. -/
def IsZZBearing
    (r : WeightedThreeMixedOwnerRoute (n := n) G t H) : Prop :=
  match r with
  | .zzBearing _ => True
  | _ => False

/-- The numerator of the `1/9`-scaled owner weight:
trace-empty contributes `0`, mixed-only contributes `3`, and ZZ-bearing
contributes `1`. -/
def weightNumerator
    (r : WeightedThreeMixedOwnerRoute (n := n) G t H) : ℕ :=
  match r with
  | .traceEmpty _ => 0
  | .mixedOnly _ => 3
  | .zzBearing _ => 1

end WeightedThreeMixedOwnerRoute

private noncomputable def variableZeroPatchSlabAtFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1) :
    Finset (VariableZeroPatchData (n := n) G t) := by
  classical
  exact Finset.univ.filter fun D => D ∈ variableZeroPatchSlabAt ht q a

private noncomputable def variableZeroPatchSlabAtEquivDroppedFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1) :
    {D : VariableZeroPatchData (n := n) G t // D ∈ variableZeroPatchSlabAt ht q a} ≃
      ((q' : {q' : VariableZeroPatchZeroOrbit (n := n) (G := G) t // q' ≠ q}) →
        LocalFactor (n := n) G q'.1.1) := by
  classical
  let e :=
    variableZeroPatchDataEquivZeroOrbitFamily
      (n := n) (G := G) (t := t) ht
  refine
    { toFun := fun D q' => e D.1 q'.1
      invFun := fun f =>
        let family :
            (q' : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
              LocalFactor (n := n) G q'.1 :=
          fun q' =>
            by
              by_cases hq : q' = q
              · cases hq
                exact a
              · exact f ⟨q', hq⟩
        ⟨e.symm family, by
          change e (e.symm family) q = a
          rw [e.apply_symm_apply]
          simp [family]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro D
    apply Subtype.ext
    apply e.injective
    funext q'
    by_cases hq : q' = q
    · subst q'
      simpa [variableZeroPatchSlabAt] using D.2.symm
    · simp [hq]
  · intro f
    funext q'
    simp [q'.2]

private theorem variableZeroPatchSlabAtFinset_card_mul_localFactor
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1) :
    Fintype.card (LocalFactor (n := n) G q.1) *
        (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht q a).card =
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  let dropFam :=
    (q' : {q' : VariableZeroPatchZeroOrbit (n := n) (G := G) t // q' ≠ q}) →
      LocalFactor (n := n) G q'.1.1
  have hSlabCard :
      (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht q a).card =
        Fintype.card dropFam := by
    calc
      (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht q a).card =
          Fintype.card
            {D : VariableZeroPatchData (n := n) G t // D ∈ variableZeroPatchSlabAt ht q a} := by
              symm
              exact Fintype.card_of_subtype
                (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht q a)
                (fun D => by simp [variableZeroPatchSlabAtFinset])
      _ = Fintype.card dropFam := by
            exact Fintype.card_congr
              (variableZeroPatchSlabAtEquivDroppedFamily
                (n := n) (G := G) (t := t) ht q a)
  have hTotal :
      Fintype.card (VariableZeroPatchData (n := n) G t) =
        Fintype.card (LocalFactor (n := n) G q.1) *
          Fintype.card dropFam := by
    calc
      Fintype.card (VariableZeroPatchData (n := n) G t) =
          Fintype.card
            ((q' : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
              LocalFactor (n := n) G q'.1) := by
                exact Fintype.card_congr
                  (variableZeroPatchDataEquivZeroOrbitFamily
                    (n := n) (G := G) (t := t) ht)
      _ = Fintype.card (LocalFactor (n := n) G q.1 × dropFam) := by
            exact Fintype.card_congr (Equiv.piSplitAt q _)
      _ = Fintype.card (LocalFactor (n := n) G q.1) *
            Fintype.card dropFam := by
              exact Fintype.card_prod _ _
  calc
    Fintype.card (LocalFactor (n := n) G q.1) *
        (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht q a).card =
      Fintype.card (LocalFactor (n := n) G q.1) * Fintype.card dropFam := by
        rw [hSlabCard]
    _ = Fintype.card (VariableZeroPatchData (n := n) G t) := hTotal.symm

private theorem three_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData_of_mixed
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d : MixedCompanionData (n := n) G t H) :
    3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  have hSubset :
      variableZeroPatchEventTraceFinset (n := n) (G := G) t H ⊆
        variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht d.zeroOrbit d.pinned := by
    intro D hD
    simp [variableZeroPatchEventTraceFinset,
      variableZeroPatchSlabAtFinset,
      variableZeroPatchSlabAt,
      MixedCompanionData.zeroOrbit] at hD ⊢
    exact d.eventTrace_subset_rootPinnedPatchEvent hD
  have hThree :
      3 ≤ Fintype.card (LocalFactor (n := n) G d.root) :=
    d.rootLocalFactorCard_ge_three
  calc
    3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
        3 * (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht d.zeroOrbit d.pinned).card := by
          exact Nat.mul_le_mul_left 3 (Finset.card_le_card hSubset)
    _ ≤ Fintype.card (LocalFactor (n := n) G d.root) *
          (variableZeroPatchSlabAtFinset (n := n) (G := G) (t := t) ht d.zeroOrbit d.pinned).card := by
            exact Nat.mul_le_mul_right _ hThree
    _ = Fintype.card (VariableZeroPatchData (n := n) G t) := by
          simpa [MixedCompanionData.zeroOrbit] using
            variableZeroPatchSlabAtFinset_card_mul_localFactor
              (n := n) (G := G) (t := t) ht d.zeroOrbit d.pinned

namespace WeightedThreeMixedOwnerRoute

theorem nine_mul_card_variableZeroPatchEventTraceFinset_le_weightNumerator_mul_card_variableZeroPatchData
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (r : WeightedThreeMixedOwnerRoute (n := n) G t H) :
    9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      weightNumerator r * Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  cases r with
  | traceEmpty hEmpty =>
      have hFinsetEmpty :
          variableZeroPatchEventTraceFinset (n := n) (G := G) t H = ∅ := by
        ext D
        simp [variableZeroPatchEventTraceFinset, hEmpty]
      simp [weightNumerator, hFinsetEmpty]
  | mixedOnly d =>
      have hThird :
          3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
            Fintype.card (VariableZeroPatchData (n := n) G t) :=
        three_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData_of_mixed
          (n := n) (G := G) (H := H) (t := t) ht d
      have hScaled :
          9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
            3 * Fintype.card (VariableZeroPatchData (n := n) G t) := by
        have hMul :
            3 * (3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card) ≤
              3 * Fintype.card (VariableZeroPatchData (n := n) G t) :=
          Nat.mul_le_mul_left 3 hThird
        omega
      simpa [weightNumerator] using hScaled
  | zzBearing d =>
      simpa [weightNumerator] using
        nine_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData
          (n := n) (G := G) (H := H) (t := t) ht d

end WeightedThreeMixedOwnerRoute

/-- The total number of mixed-only owners in a routed finite owner inventory. -/
def weightedThreeMixedMixedOnlyOwnerCount
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    ℕ :=
  Finset.sum S.attach fun H =>
    match route H with
    | .mixedOnly _ => 1
    | _ => 0

/-- The total number of ZZ-bearing owners in a routed finite owner inventory. -/
def weightedThreeMixedZZBearingOwnerCount
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    ℕ :=
  Finset.sum S.attach fun H =>
    match route H with
    | .zzBearing _ => 1
    | _ => 0

/-- The total `1/9`-scaled owner weight of the routed inventory. -/
def weightedThreeMixedOwnerWeightSum
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    ℕ :=
  Finset.sum S.attach fun H =>
    WeightedThreeMixedOwnerRoute.weightNumerator (route H)

theorem weightedThreeMixedOwnerWeightSum_eq_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    weightedThreeMixedOwnerWeightSum (n := n) S route =
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
        weightedThreeMixedZZBearingOwnerCount (n := n) S route := by
  classical
  unfold weightedThreeMixedOwnerWeightSum
    weightedThreeMixedMixedOnlyOwnerCount
    weightedThreeMixedZZBearingOwnerCount
  calc
    Finset.sum S.attach (fun H =>
        WeightedThreeMixedOwnerRoute.weightNumerator (route H)) =
      Finset.sum S.attach (fun H =>
        3 *
            (match route H with
            | .mixedOnly _ => 1
            | _ => 0) +
          (match route H with
          | .zzBearing _ => 1
          | _ => 0)) := by
        refine Finset.sum_congr rfl ?_
        intro H hH
        cases route H <;> simp [WeightedThreeMixedOwnerRoute.weightNumerator]
    _ =
        Finset.sum S.attach (fun H =>
          3 *
            (match route H with
            | .mixedOnly _ => 1
            | _ => 0)) +
          Finset.sum S.attach (fun H =>
            match route H with
            | .zzBearing _ => 1
            | _ => 0) := by
              rw [Finset.sum_add_distrib]
    _ =
        3 *
          Finset.sum S.attach
            (fun H =>
              match route H with
              | .mixedOnly _ => 1
              | _ => 0) +
          Finset.sum S.attach
            (fun H =>
              match route H with
              | .zzBearing _ => 1
              | _ => 0) := by
              rw [← Finset.mul_sum]

private theorem variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S =
      S.attach.biUnion (fun H =>
        variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1) := by
  classical
  ext D
  constructor
  · intro h
    simp [variableZeroPatchEventTraceFamilyUnionFinset] at h
    rcases h with ⟨H, hH, hTrace⟩
    refine Finset.mem_biUnion.mpr ?_
    exact ⟨⟨H, hH⟩, by simp, by simpa [variableZeroPatchEventTraceFinset] using hTrace⟩
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨H, -, hTrace⟩
    simp [variableZeroPatchEventTraceFamilyUnionFinset,
      variableZeroPatchEventTraceFinset] at hTrace ⊢
    exact ⟨H.1, H.2, hTrace⟩

/-- The weighted `3*m + z` union bound on owner traces. -/
theorem nine_mul_card_variableZeroPatchEventTraceFamilyUnionFinset_le_weightedAmbient
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1) :
    9 * (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card ≤
      weightedThreeMixedOwnerWeightSum (n := n) S route *
        Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  have hUnionLe :
      (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card ≤
        Finset.sum S.attach
          (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) := by
    calc
      (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card =
          (S.attach.biUnion
            (fun H => variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1)).card := by
              rw [variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
                (n := n) (G := G) (t := t) S]
      _ ≤ Finset.sum S.attach
            (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) := by
              exact Finset.card_biUnion_le
  have hScaledSum :
      9 * (Finset.sum S.attach
            (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card)) ≤
        Finset.sum S.attach
          (fun H =>
            WeightedThreeMixedOwnerRoute.weightNumerator (route H) *
              Fintype.card (VariableZeroPatchData (n := n) G t)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun H hH =>
      WeightedThreeMixedOwnerRoute.nine_mul_card_variableZeroPatchEventTraceFinset_le_weightNumerator_mul_card_variableZeroPatchData
          (n := n) (G := G) (H := H.1) (t := t) ht (route H)
  calc
    9 * (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card ≤
        9 * (Finset.sum S.attach
              (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card)) :=
      Nat.mul_le_mul_left 9 hUnionLe
    _ ≤ Finset.sum S.attach
          (fun H =>
            WeightedThreeMixedOwnerRoute.weightNumerator (route H) *
              Fintype.card (VariableZeroPatchData (n := n) G t)) :=
      hScaledSum
    _ = (Finset.sum S.attach
          (fun H => WeightedThreeMixedOwnerRoute.weightNumerator (route H))) *
          Fintype.card (VariableZeroPatchData (n := n) G t) := by
            rw [Finset.sum_mul]
    _ = weightedThreeMixedOwnerWeightSum (n := n) S route *
          Fintype.card (VariableZeroPatchData (n := n) G t) := by
            rfl

/-- If the owner budget satisfies `3*m + z < 9`, then the routed owner traces
occupy a strict subset of the ambient variable-zero-patch space. -/
theorem card_variableZeroPatchEventTraceFamilyUnionFinset_lt_card_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hPos :
      0 < Fintype.card (VariableZeroPatchData (n := n) G t))
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route < 9) :
    (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card <
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  have hBudget :
      weightedThreeMixedOwnerWeightSum (n := n) S route < 9 := by
    rw [weightedThreeMixedOwnerWeightSum_eq_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount]
    exact hWeight
  have hUnionScaled :=
    nine_mul_card_variableZeroPatchEventTraceFamilyUnionFinset_le_weightedAmbient
      (n := n) (G := G) (t := t) ht S route
  have hAmbientScaled :
      weightedThreeMixedOwnerWeightSum (n := n) S route *
          Fintype.card (VariableZeroPatchData (n := n) G t) <
        9 * Fintype.card (VariableZeroPatchData (n := n) G t) := by
    exact Nat.mul_lt_mul_of_pos_right hBudget hPos
  have hUnionLt :
      9 * (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card <
        9 * Fintype.card (VariableZeroPatchData (n := n) G t) :=
    lt_of_le_of_lt hUnionScaled hAmbientScaled
  omega

/-- The strict weighted owner-budget yields a literal variable-zero-patch
escape from the routed owner traces. -/
theorem exists_variableZeroPatchData_avoiding_weightedThreeMixed_ownerTraces_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hPos :
      0 < Fintype.card (VariableZeroPatchData (n := n) G t))
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route < 9) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H ∈ S, D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H := by
  classical
  have hUnionLt :=
    card_variableZeroPatchEventTraceFamilyUnionFinset_lt_card_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
      (n := n) (G := G) (t := t) ht S route hPos hWeight
  obtain ⟨D, -, hDnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S)
      (t := (Finset.univ : Finset (VariableZeroPatchData (n := n) G t))) (by
        simpa using hUnionLt)
  refine ⟨D, ?_⟩
  intro H hH hTrace
  exact hDnot (by
    simp [variableZeroPatchEventTraceFamilyUnionFinset, variableZeroPatchEventTrace]
    exact ⟨H, hH, hTrace⟩)

/-- If the routed owner inventory covers every minimal proper overgroup, then
escaping all owner traces forces literal exact symmetry of the patched map. -/
theorem symm_eq_variableZeroPatchNowhereZeroGMap_of_avoids_ownerTraces_of_minimalProperOvergroups_subset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hCover : minimalProperOvergroupsFinset (n := n) G ⊆ S)
    {D : VariableZeroPatchData (n := n) G t}
    (hAvoid :
      ∀ H ∈ S, D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  refine
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n) (G := G) (t := variableZeroPatchNowhereZeroGMap D)).1 ?_
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨H, hHmin, hEvent⟩
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    exact (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).2 hHmin
  exact hAvoid H (hCover hHmem) hEvent

/-- Weighted-owner escape plus explicit minimal-proper-overgroup coverage yields
literal exact symmetry for a concrete variable-zero patch. -/
theorem exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hCover : minimalProperOvergroupsFinset (n := n) G ⊆ S)
    (hPos :
      0 < Fintype.card (VariableZeroPatchData (n := n) G t))
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route < 9) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  obtain ⟨D, hAvoid⟩ :=
    exists_variableZeroPatchData_avoiding_weightedThreeMixed_ownerTraces_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
      (n := n) (G := G) (t := t) ht S route hPos hWeight
  exact ⟨D,
    symm_eq_variableZeroPatchNowhereZeroGMap_of_avoids_ownerTraces_of_minimalProperOvergroups_subset
      (n := n) (G := G) (t := t) S hCover hAvoid⟩

private theorem card_variableZeroPatchData_pos_of_neZero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t) :
    0 < Fintype.card (VariableZeroPatchData (n := n) G t) := by
  exact Fintype.card_pos_iff.mpr
    ⟨constantOneVariableZeroPatchData (n := n) (G := G) (t := t) ht⟩

/-- Minimal-proper-overgroup specialization of the weighted exact-symmetry
escape theorem. -/
theorem exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hPos :
      0 < Fintype.card (VariableZeroPatchData (n := n) G t))
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route +
          weightedThreeMixedZZBearingOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route < 9) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  exact
    exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
      (n := n) (G := G) (t := t) ht
      (minimalProperOvergroupsFinset (n := n) G) route
      (by intro H hH; exact hH) hPos hWeight

/-- `[NeZero n]` specialization: the weighted `3*m + z < 9` owner budget
implies `BooleanQ2.FPFRepresentable G`. -/
theorem fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (route :
      (H : {H // H ∈ S}) → WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hCover : minimalProperOvergroupsFinset (n := n) G ⊆ S)
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount (n := n) S route +
          weightedThreeMixedZZBearingOwnerCount (n := n) S route < 9) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  obtain ⟨D, hSym⟩ :=
    exists_exactSymmetry_variableZeroPatchData_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
      (n := n) (G := G) (t := t) ht S route hCover
      (card_variableZeroPatchData_pos_of_neZero (n := n) (G := G) (t := t) ht)
      hWeight
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D, hSym⟩⟩

/-- Minimal-proper-overgroup specialization of the FPF endpoint. -/
theorem fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine_minimalProperOvergroups
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (route :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        WeightedThreeMixedOwnerRoute (n := n) G t H.1)
    (hWeight :
      3 * weightedThreeMixedMixedOnlyOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route +
          weightedThreeMixedZZBearingOwnerCount
            (n := n) (minimalProperOvergroupsFinset (n := n) G) route < 9) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_three_mul_mixedOnlyOwnerCount_add_zzBearingOwnerCount_lt_nine
      (n := n) (G := G) (t := t) ht
      (minimalProperOvergroupsFinset (n := n) G) route
      (by intro H hH; exact hH) hWeight

end PermGroupBoolean.Q2fpf
