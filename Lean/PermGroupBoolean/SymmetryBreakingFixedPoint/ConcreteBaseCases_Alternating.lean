import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_NonCyclic

/-!
# Additional concrete symmetry-breaking fixed-point base cases

This file adds full symmetric-group atoms in degrees 4 and 5.  The transition
function swaps the two constant Boolean strings and fixes every nonconstant
string.  Its symmetry group is therefore the full symmetric group, and every
fixed point is nonconstant, hence moved by some transposition.

The requested natural-degree alternating atoms `A_4` and `A_5` are not asserted
here: an exhaustive orbit-choice search over `A_n`-equivariant Boolean maps on
`Fin 4` and `Fin 5` found no map with exact symmetry `A_n`.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

/-! ## `S_4 = Sym(Fin 4)` -/

def fS4_symmetryBreakingFixedPoint : BoolSeq 4 → BoolSeq 4 := fun x =>
  match x 0, x 1, x 2, x 3 with
  | false, false, false, false => concreteMaskSeq (n := 4) 15
  | true, true, true, true => concreteMaskSeq (n := 4) 0
  | _, _, _, _ => x

theorem Sym_fS4_symmetryBreakingFixedPoint_eq_top :
    Sym fS4_symmetryBreakingFixedPoint = (⊤ : Subgroup (ConcretePerm 4)) := by
  ext σ
  change
    (∀ x : BoolSeq 4, fS4_symmetryBreakingFixedPoint (x.rightAct σ) = (fS4_symmetryBreakingFixedPoint x).rightAct σ) ↔ True
  native_decide +revert

theorem fS4_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fS4_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 1, by native_decide⟩
  · intro x hx
    rw [Sym_fS4_symmetryBreakingFixedPoint_eq_top]
    change ∃ σ : ConcretePerm 4, True ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_S_4 :
    SymmetryBreakingFixedPointRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 4))) :=
  ⟨fS4_symmetryBreakingFixedPoint, Sym_fS4_symmetryBreakingFixedPoint_eq_top, fS4_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## `S_5 = Sym(Fin 5)` -/

def fS5_symmetryBreakingFixedPoint : BoolSeq 5 → BoolSeq 5 := fun x =>
  match x 0, x 1, x 2, x 3, x 4 with
  | false, false, false, false, false => concreteMaskSeq (n := 5) 31
  | true, true, true, true, true => concreteMaskSeq (n := 5) 0
  | _, _, _, _, _ => x

theorem Sym_fS5_symmetryBreakingFixedPoint_eq_top :
    Sym fS5_symmetryBreakingFixedPoint = (⊤ : Subgroup (ConcretePerm 5)) := by
  ext σ
  change
    (∀ x : BoolSeq 5, fS5_symmetryBreakingFixedPoint (x.rightAct σ) = (fS5_symmetryBreakingFixedPoint x).rightAct σ) ↔ True
  native_decide +revert

theorem fS5_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fS5_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 5) 1, by native_decide⟩
  · intro x hx
    rw [Sym_fS5_symmetryBreakingFixedPoint_eq_top]
    change ∃ σ : ConcretePerm 5, True ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_S_5 :
    SymmetryBreakingFixedPointRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 5))) :=
  ⟨fS5_symmetryBreakingFixedPoint, Sym_fS5_symmetryBreakingFixedPoint_eq_top, fS5_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

end BooleanFixedPointSymmetry
