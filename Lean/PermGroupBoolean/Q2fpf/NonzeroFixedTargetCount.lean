import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import Mathlib.Data.Set.Finite.Basic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-! ## Nonzero source-stabilizer-fixed targets -/

/-- The nonzero members of the finite target fiber fixed by the source
stabilizer. -/
def NonzeroFixedTargets
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :=
  {t : FixedTargets G x // t.1 ≠ BoolSeq.zero}

noncomputable instance nonzeroFixedTargetsFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Fintype (NonzeroFixedTargets G x) := by
  classical
  letI : Finite (NonzeroFixedTargets G x) :=
    Finite.of_injective (Subtype.val : NonzeroFixedTargets G x → FixedTargets G x)
      Subtype.val_injective
  exact Fintype.ofFinite _

/-- The zero Boolean target is fixed by every source stabilizer. -/
theorem exists_zero_fixedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    ∃ t : FixedTargets G x, t.1 = BoolSeq.zero :=
  ⟨zeroFixedTarget G x, rfl⟩

private def nonzeroFixedTargetsEquivNeZero
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    NonzeroFixedTargets G x ≃ {t : FixedTargets G x // t ≠ zeroFixedTarget G x} where
  toFun := fun t => ⟨t.1, fun h => t.2 (congrArg Subtype.val h)⟩
  invFun := fun t => ⟨t.1, fun h => t.2 (Subtype.ext h)⟩
  left_inv := by
    intro t
    rfl
  right_inv := by
    intro t
    rfl

/-- Removing the zero target leaves exactly one fewer source-stabilizer-fixed
target than the full orbit-function fiber. -/
theorem card_nonzeroFixedTargets
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    Fintype.card (NonzeroFixedTargets G x) =
      2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) - 1 := by
  classical
  calc
    Fintype.card (NonzeroFixedTargets G x) =
        Fintype.card {t : FixedTargets G x // t ≠ zeroFixedTarget G x} :=
      Fintype.card_congr (nonzeroFixedTargetsEquivNeZero G x)
    _ = Fintype.card (FixedTargets G x) - 1 := by
      simp
    _ = 2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) - 1 := by
      rw [card_fixedTargets]

/-- The canonical complement target is a nonzero fixed target at a source
away from both Boolean endpoints. -/
def complementNonzeroFixedTarget
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (_hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    NonzeroFixedTargets G x :=
  ⟨complementFixedTarget G x, complement_ne_zero hx1⟩

@[simp] theorem complementNonzeroFixedTarget_value
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    (complementNonzeroFixedTarget G x hx0 hx1).1.1 = x.complement :=
  rfl

/-- A source-stabilizer fiber with two coordinate orbits has exactly three
nonzero fixed targets. -/
theorem card_nonzeroFixedTargets_eq_three_of_orbit_card_eq_two
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hOrbit : Fintype.card (SourceStabilizerGroundOrbitQuotient G x) = 2) :
    Fintype.card (NonzeroFixedTargets G x) = 3 := by
  rw [card_nonzeroFixedTargets, hOrbit]
  norm_num [pow_succ]

/-- A source-stabilizer fiber with at least three coordinate orbits has at
least seven nonzero fixed targets. -/
theorem seven_le_card_nonzeroFixedTargets_of_three_le_orbit_card
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hOrbit : 3 ≤ Fintype.card (SourceStabilizerGroundOrbitQuotient G x)) :
    7 ≤ Fintype.card (NonzeroFixedTargets G x) := by
  rw [card_nonzeroFixedTargets]
  have hPow : 2 ^ 3 ≤ 2 ^ Fintype.card (SourceStabilizerGroundOrbitQuotient G x) :=
    pow_right_monotone (by omega) hOrbit
  omega

namespace NonzeroFixedTargets

/-- A local assignment of one legal nonzero fixed target to each supplied
source representative. This is only a dependent family over an externally
provided index and source map; it makes no representative choice and carries
no global product or cardinality claim. -/
structure NowhereZeroGMap
    (G : Subgroup (Equiv.Perm (Fin n))) {R : Type*}
    (source : R → BoolSeq n) where
  target : (r : R) → NonzeroFixedTargets G (source r)

end NonzeroFixedTargets

end PermGroupBoolean.Q2fpf
