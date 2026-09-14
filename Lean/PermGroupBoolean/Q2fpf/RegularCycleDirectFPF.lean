import PermGroupBoolean.Q2fpf.GroundOrbitPreservation
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The singleton-row branch index chosen from a rank-one Boolean row. -/
noncomputable def regularCycleSingletonIndex
    (x : BoolSeq n) (hx : x.lambda.card = 1) : Fin n :=
  (Finset.card_eq_one.mp hx).choose

@[simp] theorem regularCycle_groundSingletonRow_lambda (i : Fin n) :
    (groundSingletonRow i).lambda = {i} := by
  ext j
  simp [groundSingletonRow, BoolSeq.lambda]

private theorem regularCycle_lambda_card_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

theorem regularCycle_lambda_eq_singletonIndex
    (x : BoolSeq n) (hx : x.lambda.card = 1) :
    x.lambda = {regularCycleSingletonIndex x hx} :=
  (Finset.card_eq_one.mp hx).choose_spec

theorem regularCycle_eq_singleton_of_lambda_card_one
    {x : BoolSeq n} (hx : x.lambda.card = 1) :
    x = groundSingletonRow (regularCycleSingletonIndex x hx) := by
  apply BoolSeq.ext_lambda
  simpa [regularCycle_groundSingletonRow_lambda] using
    regularCycle_lambda_eq_singletonIndex x hx

/-- Honest total Boolean map for a full regular cycle: rank-one rows advance
along the cycle, and every other row is complemented. -/
noncomputable def regularCycleDirectMap
    (c : Equiv.Perm (Fin n)) : BoolSeq n → BoolSeq n := fun x =>
  by
    classical
    exact
      if hx : x.lambda.card = 1 then
        groundSingletonRow (c (regularCycleSingletonIndex x hx))
      else
        x.complement

@[simp] theorem regularCycleDirectMap_of_not_rankOne
    (c : Equiv.Perm (Fin n)) {x : BoolSeq n} (hx : x.lambda.card ≠ 1) :
    regularCycleDirectMap c x = x.complement := by
  classical
  unfold regularCycleDirectMap
  simp [hx]

@[simp] theorem regularCycleDirectMap_apply_singleton
    (c : Equiv.Perm (Fin n)) (i : Fin n) :
    regularCycleDirectMap c (groundSingletonRow i) = groundSingletonRow (c i) := by
  classical
  have hcard : (groundSingletonRow i).lambda.card = 1 := by
    simp [regularCycle_groundSingletonRow_lambda]
  have hrow :
      groundSingletonRow i =
        groundSingletonRow
          (regularCycleSingletonIndex (groundSingletonRow i) hcard) :=
    regularCycle_eq_singleton_of_lambda_card_one hcard
  have hidx :
      regularCycleSingletonIndex (groundSingletonRow i) hcard = i := by
    exact groundSingletonRow_injective hrow.symm
  rw [regularCycleDirectMap]
  simp [hidx]

theorem regularCycle_apply_ne_self
    (c : Equiv.Perm (Fin n)) (hfull : c.support = Finset.univ) (i : Fin n) :
    c i ≠ i := by
  have hi : i ∈ c.support := by
    simp [hfull]
  simp [Equiv.Perm.mem_support] at hi
  exact hi

theorem regularCycle_inv_apply_cycle
    (c : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Subgroup.zpowers c) (i : Fin n) :
    σ⁻¹ (c i) = c (σ⁻¹ i) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hcomm : c * ((c ^ k)⁻¹) = ((c ^ k)⁻¹) * c :=
    (Commute.self_zpow c k).inv_right.eq
  exact congrArg (fun p : Equiv.Perm (Fin n) => p i) hcomm.symm

theorem regularCycleDirectMap_equivariant
    (c : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Subgroup.zpowers c) (x : BoolSeq n) :
    regularCycleDirectMap c (x.rightAct σ) =
      (regularCycleDirectMap c x).rightAct σ := by
  classical
  by_cases hx : x.lambda.card = 1
  · let i : Fin n := regularCycleSingletonIndex x hx
    have hxeq : x = groundSingletonRow i :=
      regularCycle_eq_singleton_of_lambda_card_one hx
    have hxσeq : x.rightAct σ = groundSingletonRow (σ⁻¹ i) := by
      simpa [hxeq] using groundSingletonRow_rightAct i σ
    calc
      regularCycleDirectMap c (x.rightAct σ)
          = regularCycleDirectMap c (groundSingletonRow (σ⁻¹ i)) := by
              rw [hxσeq]
      _ = groundSingletonRow (c (σ⁻¹ i)) :=
            regularCycleDirectMap_apply_singleton c (σ⁻¹ i)
      _ = groundSingletonRow (σ⁻¹ (c i)) := by
            rw [← regularCycle_inv_apply_cycle c hσ i]
      _ = (groundSingletonRow (c i)).rightAct σ := by
            symm
            exact groundSingletonRow_rightAct (c i) σ
      _ = (regularCycleDirectMap c x).rightAct σ := by
            rw [hxeq, regularCycleDirectMap_apply_singleton]
  · have hxσ : (x.rightAct σ).lambda.card ≠ 1 := by
      rw [regularCycle_lambda_card_rightAct]
      exact hx
    rw [regularCycleDirectMap_of_not_rankOne c hxσ,
      regularCycleDirectMap_of_not_rankOne c hx,
      complement_rightAct]

theorem regularCycle_zpowers_le_Sym
    (c : Equiv.Perm (Fin n)) :
    Subgroup.zpowers c ≤ Sym (regularCycleDirectMap c) := by
  intro σ hσ x
  exact regularCycleDirectMap_equivariant c hσ x

theorem regularCycle_commute_of_mem_Sym
    (c : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (regularCycleDirectMap c)) :
    Commute σ c := by
  have hEq : σ * c = c * σ := by
    ext i
    have hAt := hσ (groundSingletonRow (σ i))
    rw [groundSingletonRow_rightAct_image,
      regularCycleDirectMap_apply_singleton,
      regularCycleDirectMap_apply_singleton,
      groundSingletonRow_rightAct] at hAt
    have hIndex : c i = σ⁻¹ (c (σ i)) :=
      groundSingletonRow_injective hAt
    simpa [Equiv.Perm.mul_apply] using congrArg Fin.val (congrArg σ hIndex)
  exact (commute_iff_eq σ c).2 hEq

theorem regularCycle_commute_iff_mem_zpowers
    (c : Equiv.Perm (Fin n)) (hcycle : c.IsCycle)
    (hfull : c.support = Finset.univ) (σ : Equiv.Perm (Fin n)) :
    Commute σ c ↔ σ ∈ Subgroup.zpowers c := by
  constructor
  · intro hComm
    obtain ⟨hsupport, hzpow⟩ := (hcycle.commute_iff (g := σ)).mp hComm
    have hEq : Equiv.Perm.ofSubtype (σ.subtypePerm hsupport) = σ := by
      rw [Equiv.Perm.ext_iff]
      intro i
      have hi : i ∈ c.support := by
        simp [hfull]
      exact Fin.ext (congrArg Fin.val
        (Equiv.Perm.ofSubtype_subtypePerm_of_mem hsupport hi))
    rwa [hEq] at hzpow
  · intro hσ
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hσ
    rw [← hk]
    exact (Commute.self_zpow c k).symm

theorem regularCycle_centralizer_eq_zpowers
    (c : Equiv.Perm (Fin n)) (hcycle : c.IsCycle)
    (hfull : c.support = Finset.univ) :
    Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin n))) = Subgroup.zpowers c := by
  ext σ
  rw [Subgroup.mem_centralizer_singleton_iff]
  simpa [Commute] using
    (regularCycle_commute_iff_mem_zpowers c hcycle hfull σ)

theorem regularCycleDirectMap_fixedPointFree
    (c : Equiv.Perm (Fin n)) (h2 : 2 ≤ n)
    (hfull : c.support = Finset.univ) :
    FixedPointFree (regularCycleDirectMap c) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) h2)⟩
  intro x
  classical
  by_cases hx : x.lambda.card = 1
  · let i : Fin n := regularCycleSingletonIndex x hx
    have hxeq : x = groundSingletonRow i :=
      regularCycle_eq_singleton_of_lambda_card_one hx
    rw [hxeq, regularCycleDirectMap_apply_singleton]
    intro hEq
    exact regularCycle_apply_ne_self c hfull i (groundSingletonRow_injective hEq)
  · rw [regularCycleDirectMap_of_not_rankOne c hx]
    exact complement_ne_self x

theorem regularCycleDirectMap_symmetry_exact
    (c : Equiv.Perm (Fin n)) (hcycle : c.IsCycle)
    (hfull : c.support = Finset.univ) :
    Sym (regularCycleDirectMap c) = Subgroup.zpowers c := by
  apply le_antisymm
  · intro σ hσ
    exact (regularCycle_commute_iff_mem_zpowers c hcycle hfull σ).mp
      (regularCycle_commute_of_mem_Sym c hσ)
  · exact regularCycle_zpowers_le_Sym c

theorem regularCycle_fpfRepresentable
    (c : Equiv.Perm (Fin n)) (h2 : 2 ≤ n) (hcycle : c.IsCycle)
    (hfull : c.support = Finset.univ) :
    FPFRepresentable (Subgroup.zpowers c) := by
  exact ⟨regularCycleDirectMap c,
    regularCycleDirectMap_symmetry_exact c hcycle hfull,
    regularCycleDirectMap_fixedPointFree c h2 hfull⟩

end PermGroupBoolean.Q2fpf
