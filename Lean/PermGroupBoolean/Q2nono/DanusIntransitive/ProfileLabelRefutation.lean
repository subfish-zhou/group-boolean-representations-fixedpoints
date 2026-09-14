/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import PermGroupBoolean.Q2nono.DanusIntransitive.ProfileRecoveryConstruction

/-!
# A concrete obstruction to the current `PointOrbitProfile` counting step

`PointOrbitProfile n := Fin n → Fin (n+1)` contains many labels which are not
profiles of any Boolean row.  In particular, a realizable label is constant on
each point orbit.  The concrete degree-three label below violates that condition
on the nontrivial orbit of an intransitive nontrivial group.

Consequently, counting all values of `PointOrbitProfile n` and choosing an
omitted value does not choose an omitted *moved actual profile*.  This is the
precise failed step in the current direct-closure route.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntransitive

open BoolSeq

variable {n : Nat}

/-- Actual intersection profiles are constant on every `G`-point orbit. -/
theorem pointOrbitIntersectionProfile_eq_of_samePointOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) {i j : Fin n}
    (hij : SamePointOrbit G i j) :
    pointOrbitIntersectionProfile G x i =
      pointOrbitIntersectionProfile G x j := by
  classical
  apply Fin.ext
  simp only [pointOrbitIntersectionProfile]
  congr 1
  apply Finset.filter_congr
  intro k _hk
  constructor
  · rintro ⟨hik, hx⟩
    exact ⟨SamePointOrbit.trans G (SamePointOrbit.symm G hij) hik, hx⟩
  · rintro ⟨hjk, hx⟩
    exact ⟨SamePointOrbit.trans G hij hjk, hx⟩

/-- The intransitive nontrivial subgroup of `S₃` preserving coordinate `2`. -/
def fin3TwoOrbitGroup : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {σ | σ (2 : Fin 3) = 2}
  one_mem' := rfl
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_setOf_eq] at hσ hτ ⊢
    simp [hσ, hτ]
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    apply σ.injective
    simp [hσ]

/-- The concrete group is nontrivial. -/
theorem fin3TwoOrbitGroup_ne_bot : fin3TwoOrbitGroup ≠ ⊥ := by
  intro hbot
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) (1 : Fin 3)
  have hσ2 : σ (2 : Fin 3) = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hmem : σ ∈ fin3TwoOrbitGroup := hσ2
  rw [hbot] at hmem
  have hσone : σ = 1 := hmem
  have := DFunLike.congr_fun hσone (0 : Fin 3)
  simp [σ] at this

/-- The concrete group's natural action is intransitive: no member sends `0`
to the fixed coordinate `2`. -/
theorem fin3TwoOrbitGroup_intransitive :
    ActionIntransitive fin3TwoOrbitGroup := by
  intro hpre
  obtain ⟨σ, hσ⟩ := hpre.exists_smul_eq (0 : Fin 3) (2 : Fin 3)
  have hfix : (σ : Equiv.Perm (Fin 3)) (2 : Fin 3) = 2 := σ.property
  have h02 : (0 : Fin 3) = 2 := (σ : Equiv.Perm (Fin 3)).injective (by
    simpa [hfix] using hσ)
  exact (show (0 : Fin 3) ≠ 2 by decide) h02

/-- A formal label which assigns different counts to the same nontrivial point
orbit.  It belongs to `PointOrbitProfile 3`, but is not an actual profile. -/
def unrealizableFin3Label : PointOrbitProfile 3 :=
  fun i => if i = (0 : Fin 3) then (0 : Fin 4) else (1 : Fin 4)

@[simp] theorem unrealizableFin3Label_zero :
    unrealizableFin3Label (0 : Fin 3) = 0 := by
  simp [unrealizableFin3Label]

@[simp] theorem unrealizableFin3Label_one :
    unrealizableFin3Label (1 : Fin 3) = 1 := by
  simp [unrealizableFin3Label]

/-- Coordinates `0` and `1` are in the same orbit of the concrete group. -/
theorem fin3_zero_samePointOrbit_one :
    SamePointOrbit fin3TwoOrbitGroup (0 : Fin 3) (1 : Fin 3) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) (1 : Fin 3)
  have hσ2 : σ (2 : Fin 3) = 2 := by
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  refine ⟨⟨σ, hσ2⟩, ?_⟩
  simp [σ]

/-- Concrete refutation: this formal label has an empty row fibre. -/
theorem unrealizableFin3Label_not_actual :
    ¬ ∃ x : BoolSeq 3,
      pointOrbitIntersectionProfile fin3TwoOrbitGroup x =
        unrealizableFin3Label := by
  rintro ⟨x, hx⟩
  have horbit := pointOrbitIntersectionProfile_eq_of_samePointOrbit
    fin3TwoOrbitGroup x fin3_zero_samePointOrbit_one
  have hzero := congrFun hx (0 : Fin 3)
  have hone := congrFun hx (1 : Fin 3)
  simp only [unrealizableFin3Label_zero] at hzero
  simp only [unrealizableFin3Label_one] at hone
  rw [hzero, hone] at horbit
  exact Fin.zero_ne_one horbit

/-- Hence the label cannot be a moved profile either: there is not even a row
with this label. -/
theorem unrealizableFin3Label_has_no_moved_row :
    ¬ ∃ (x : BoolSeq 3) (κ : fin3TwoOrbitGroup),
      pointOrbitIntersectionProfile fin3TwoOrbitGroup x =
          unrealizableFin3Label ∧
        x.rightAct (κ : Equiv.Perm (Fin 3)) ≠ x := by
  rintro ⟨x, _κ, hx, _⟩
  exact unrealizableFin3Label_not_actual ⟨x, hx⟩

end DanusIntransitive
end BooleanQ2
