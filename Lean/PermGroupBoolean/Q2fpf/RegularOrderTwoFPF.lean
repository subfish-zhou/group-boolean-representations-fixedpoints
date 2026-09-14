import PermGroupBoolean.Q2fpf.UniversalRegularGeneratorLaneFPF
import PermGroupBoolean.Q2.Q2
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]
variable {n : ℕ}

private def leftRegularHom (coord : H ≃ Fin n) : H →* Equiv.Perm (Fin n) where
  toFun := leftRegularPerm coord
  map_one' := leftRegularPerm_one coord
  map_mul' := leftRegularPerm_mul coord

private theorem leftRegularHom_injective (coord : H ≃ Fin n) :
    Function.Injective (leftRegularHom coord) := by
  intro g h hgh
  have hEval :
      ((leftRegularHom coord) g) (coord 1) =
        ((leftRegularHom coord) h) (coord 1) :=
    congrArg (fun σ : Equiv.Perm (Fin n) => σ (coord 1)) hgh
  exact coord.injective (by simpa [leftRegularHom] using hEval)

private theorem Sym_boolSeq_complement_eq_top :
    Sym (BoolSeq.complement : BoolSeq n → BoolSeq n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  change
    (∀ x : BoolSeq n,
      BoolSeq.complement (x.rightAct σ) =
        (BoolSeq.complement x).rightAct σ) ↔ True
  constructor
  · intro _h
    trivial
  · intro _h x
    rfl

private theorem boolSeq_complement_fixedPointFree [NeZero n] :
    FixedPointFree (BoolSeq.complement : BoolSeq n → BoolSeq n) := by
  intro x hx
  have h0 := congrFun hx (0 : Fin n)
  simp [BoolSeq.complement] at h0

/-- For a finite group of cardinality two, the actual left regular subgroup on
the coordinate carrier is the full symmetric group on that two-point carrier. -/
theorem actualRegularSubgroup_eq_top_of_card_two
    (coord : H ≃ Fin n) (hcard : Fintype.card H = 2) :
    actualRegularSubgroup coord = ⊤ := by
  have hn : n = 2 := by
    have hcoord : 2 = n := by
      simpa [hcard] using (Fintype.card_congr coord)
    exact hcoord.symm
  subst n
  let φ : H →* Equiv.Perm (Fin 2) := leftRegularHom coord
  have hφ_bijective : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ?_
    refine ⟨leftRegularHom_injective coord, ?_⟩
    rw [hcard]
    simp [Fintype.card_perm]
  simpa [actualRegularSubgroup, leftRegularHom, φ] using
    (MonoidHom.range_eq_top.2 hφ_bijective.surjective)

/-- The order-two actual regular subgroup is fixed-point-free representable,
via the full-symmetry Boolean complement witness. -/
theorem actualRegularSubgroup_card_two_fpfRepresentable
    (coord : H ≃ Fin n) (hcard : Fintype.card H = 2) :
    FPFRepresentable (actualRegularSubgroup coord) := by
  have hn : n = 2 := by
    have hcoord : 2 = n := by
      simpa [hcard] using (Fintype.card_congr coord)
    exact hcoord.symm
  haveI : NeZero n := ⟨by
    rw [hn]
    exact two_ne_zero⟩
  rw [actualRegularSubgroup_eq_top_of_card_two coord hcard]
  exact ⟨BoolSeq.complement, Sym_boolSeq_complement_eq_top,
    boolSeq_complement_fixedPointFree⟩

/-- Q2-style wrapper for the order-two regular case. The standard premise is
accepted for API compatibility, but the conclusion is unconditional. -/
theorem actualRegularSubgroup_card_two_q2_wrapper
    (coord : H ≃ Fin n) (hcard : Fintype.card H = 2)
    (_hpremise :
      actualRegularSubgroup coord ≠ ⊥ ∧
        Representable (actualRegularSubgroup coord)) :
    FPFRepresentable (actualRegularSubgroup coord) :=
  actualRegularSubgroup_card_two_fpfRepresentable coord hcard

end

end PermGroupBoolean.Q2fpf
