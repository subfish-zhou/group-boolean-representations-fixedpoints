import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_Cyclic
import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_NonCyclic

/-!
# Concrete dihedral symmetry-breaking fixed-point base cases

This file adds fallback symmetry-breaking fixed-point witnesses for the natural dihedral actions
`D_5 ≤ S_5`, `D_6 ≤ S_6`, and `D_8 ≤ S_8`.

The transition functions swap the two constant Boolean strings, fix exactly
the cycle-edge masks, and send every remaining string to `0`.  Thus the fixed
points are precisely the edges of the underlying cycle, whose setwise
stabilizer is the corresponding dihedral group.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

def concreteMaskOf5 (x : BoolSeq 5) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
    (if x 4 then 16 else 0)

def concreteMaskOf6 (x : BoolSeq 6) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
    (if x 4 then 16 else 0) + (if x 5 then 32 else 0)

def concreteMaskOf8 (x : BoolSeq 8) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
    (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
    (if x 6 then 64 else 0) + (if x 7 then 128 else 0)

/-! ## `D_5 ≤ Sym(Fin 5)` -/

def D_5_rotation : ConcretePerm 5 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def D_5_reflection : ConcretePerm 5 :=
  Equiv.swap 1 4 * Equiv.swap 2 3

def D_5_list : List (ConcretePerm 5) :=
  concreteDihedralList D_5_rotation D_5_reflection 5

def D_5_set : Finset (ConcretePerm 5) :=
  D_5_list.toFinset

theorem D_5_set_card : D_5_set.card = 10 := by
  native_decide

def D_5_subgroup : Subgroup (ConcretePerm 5) :=
  concreteSubgroupOfFinset D_5_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit D_5_list (by native_decide))
    (concrete_inv_mem_of_list_audit D_5_list (by native_decide))

def dihedralSymmetryBreakingFixedPointD5Mask : Nat → Nat
  | 0 => 31
  | 31 => 0
  | 3 => 3
  | 6 => 6
  | 12 => 12
  | 17 => 17
  | 24 => 24
  | _ => 0

def fD5_symmetryBreakingFixedPoint : BoolSeq 5 → BoolSeq 5 :=
  fun x => concreteMaskSeq (n := 5) (dihedralSymmetryBreakingFixedPointD5Mask (concreteMaskOf5 x))

theorem Sym_fD5_symmetryBreakingFixedPoint_eq_D_5 :
    Sym fD5_symmetryBreakingFixedPoint = D_5_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 5, fD5_symmetryBreakingFixedPoint (x.rightAct σ) = (fD5_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ D_5_set
  native_decide +revert

theorem fD5_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fD5_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 5) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fD5_symmetryBreakingFixedPoint_eq_D_5]
    change ∃ σ : ConcretePerm 5, σ ∈ D_5_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_D_5 : SymmetryBreakingFixedPointRepresentable D_5_subgroup :=
  ⟨fD5_symmetryBreakingFixedPoint, Sym_fD5_symmetryBreakingFixedPoint_eq_D_5, fD5_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## `D_6 ≤ Sym(Fin 6)` -/

def D_6_rotation : ConcretePerm 6 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 *
    Equiv.swap 3 4 * Equiv.swap 4 5

def D_6_reflection : ConcretePerm 6 :=
  Equiv.swap 1 5 * Equiv.swap 2 4

def D_6_list : List (ConcretePerm 6) :=
  concreteDihedralList D_6_rotation D_6_reflection 6

def D_6_set : Finset (ConcretePerm 6) :=
  D_6_list.toFinset

theorem D_6_set_card : D_6_set.card = 12 := by
  native_decide

def D_6_subgroup : Subgroup (ConcretePerm 6) :=
  concreteSubgroupOfFinset D_6_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit D_6_list (by native_decide))
    (concrete_inv_mem_of_list_audit D_6_list (by native_decide))

def dihedralSymmetryBreakingFixedPointD6Mask : Nat → Nat
  | 0 => 63
  | 63 => 0
  | 3 => 3
  | 6 => 6
  | 12 => 12
  | 24 => 24
  | 33 => 33
  | 48 => 48
  | _ => 0

def fD6_symmetryBreakingFixedPoint : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6) (dihedralSymmetryBreakingFixedPointD6Mask (concreteMaskOf6 x))

theorem Sym_fD6_symmetryBreakingFixedPoint_eq_D_6 :
    Sym fD6_symmetryBreakingFixedPoint = D_6_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6, fD6_symmetryBreakingFixedPoint (x.rightAct σ) = (fD6_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ D_6_set
  native_decide +revert

theorem fD6_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fD6_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fD6_symmetryBreakingFixedPoint_eq_D_6]
    change ∃ σ : ConcretePerm 6, σ ∈ D_6_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_D_6 : SymmetryBreakingFixedPointRepresentable D_6_subgroup :=
  ⟨fD6_symmetryBreakingFixedPoint, Sym_fD6_symmetryBreakingFixedPoint_eq_D_6, fD6_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## `D_8 ≤ Sym(Fin 8)` -/

def D_8_rotation : ConcretePerm 8 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 *
    Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 7

def D_8_reflection : ConcretePerm 8 :=
  Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 5

def D_8_list : List (ConcretePerm 8) :=
  concreteDihedralList D_8_rotation D_8_reflection 8

def D_8_set : Finset (ConcretePerm 8) :=
  D_8_list.toFinset

theorem D_8_set_card : D_8_set.card = 16 := by
  native_decide

def D_8_subgroup : Subgroup (ConcretePerm 8) :=
  concreteSubgroupOfFinset D_8_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit D_8_list (by native_decide))
    (concrete_inv_mem_of_list_audit D_8_list (by native_decide))

def dihedralSymmetryBreakingFixedPointD8Mask : Nat → Nat
  | 0 => 255
  | 255 => 0
  | 3 => 3
  | 6 => 6
  | 12 => 12
  | 24 => 24
  | 48 => 48
  | 96 => 96
  | 129 => 129
  | 192 => 192
  | _ => 0

def D_8_edgeMaskList : List Nat :=
  [3, 6, 12, 24, 48, 96, 129, 192]

def fD8_symmetryBreakingFixedPoint : BoolSeq 8 → BoolSeq 8 :=
  fun x => concreteMaskSeq (n := 8) (dihedralSymmetryBreakingFixedPointD8Mask (concreteMaskOf8 x))

def D_8_preservesEdges (σ : ConcretePerm 8) : Bool :=
  D_8_edgeMaskList.all
    (fun m => decide
      (concreteMaskOf8 ((concreteMaskSeq (n := 8) m).rightAct σ) ∈ D_8_edgeMaskList))

theorem fD8_symmetryBreakingFixedPoint_fixed_mask_mem (x : BoolSeq 8) :
    fD8_symmetryBreakingFixedPoint x = x → concreteMaskOf8 x ∈ D_8_edgeMaskList := by
  native_decide +revert

theorem D_8_preservesEdges_iff_mem (σ : ConcretePerm 8) :
    D_8_preservesEdges σ = true ↔ σ ∈ D_8_set := by
  native_decide +revert

theorem Sym_fD8_symmetryBreakingFixedPoint_eq_D_8 :
    Sym fD8_symmetryBreakingFixedPoint = D_8_subgroup := by
  apply le_antisymm
  · intro σ hσ
    change σ ∈ D_8_set
    rw [← D_8_preservesEdges_iff_mem σ]
    unfold D_8_preservesEdges
    apply List.all_eq_true.mpr
    intro m hm
    apply decide_eq_true
    let x : BoolSeq 8 := concreteMaskSeq (n := 8) m
    have hfixedAll :
        D_8_edgeMaskList.all
          (fun m => decide (fD8_symmetryBreakingFixedPoint (concreteMaskSeq (n := 8) m) =
            concreteMaskSeq (n := 8) m)) = true := by
      native_decide
    have hx : fD8_symmetryBreakingFixedPoint x = x :=
      of_decide_eq_true ((List.all_eq_true.mp hfixedAll) m hm)
    have hcomm := hσ x
    have hy : fD8_symmetryBreakingFixedPoint (x.rightAct σ) = x.rightAct σ := by
      simpa [x, hx] using hcomm
    exact fD8_symmetryBreakingFixedPoint_fixed_mask_mem (x.rightAct σ) hy
  · intro σ hσ x
    change σ ∈ D_8_set at hσ
    have hmapAll :
        D_8_list.all
          (fun τ => decide
            (∀ x : BoolSeq 8, fD8_symmetryBreakingFixedPoint (x.rightAct τ) = (fD8_symmetryBreakingFixedPoint x).rightAct τ)) =
          true := by
      native_decide
    have hσList : σ ∈ D_8_list := List.mem_toFinset.mp hσ
    exact of_decide_eq_true ((List.all_eq_true.mp hmapAll) σ hσList) x

theorem fD8_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fD8_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 8) 3, by native_decide⟩
  · intro x hx
    rw [Sym_fD8_symmetryBreakingFixedPoint_eq_D_8]
    change ∃ σ : ConcretePerm 8, σ ∈ D_8_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_D_8 : SymmetryBreakingFixedPointRepresentable D_8_subgroup :=
  ⟨fD8_symmetryBreakingFixedPoint, Sym_fD8_symmetryBreakingFixedPoint_eq_D_8, fD8_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

end BooleanFixedPointSymmetry
