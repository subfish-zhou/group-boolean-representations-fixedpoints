import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_Dihedral

/-!
# Concrete wreath-product symmetry-breaking fixed-point base cases

This file adds imprimitive block-action examples:

* `C_2 wr S_2` on two adjacent 2-blocks of `Fin 4`;
* `C_3 wr C_2` on two adjacent 3-blocks of `Fin 6`;
* `S_2 wr S_3` on three adjacent 2-blocks of `Fin 6`.

Each carrier is an explicitly audited finite set.  The witnesses are
componentwise symmetry-breaking fixed-point maps on the blocks.  Because identical block maps are used
on every block, the relevant block permutations commute with the witness; the
finite `native_decide` checks below rule out all other coordinate
permutations.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

/-! ## Shared block-mask helpers -/

def concreteMaskOf4 (x : BoolSeq 4) : Nat :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0)

def c2BlockSymmetryBreakingFixedPointMask : Nat → Nat
  | 0 => 3
  | 3 => 0
  | m => m

/-! ## `C_2 wr S_2 <= Sym(Fin 4)` -/

def C2_wr_S2_gen_left : ConcretePerm 4 :=
  Equiv.swap 0 1

def C2_wr_S2_gen_right : ConcretePerm 4 :=
  Equiv.swap 2 3

def C2_wr_S2_gen_swapBlocks : ConcretePerm 4 :=
  Equiv.swap 0 2 * Equiv.swap 1 3

def C2_wr_S2_baseList : List (ConcretePerm 4) :=
  (List.range 2).flatMap (fun i =>
    (List.range 2).map (fun j =>
      C2_wr_S2_gen_left ^ i * C2_wr_S2_gen_right ^ j))

def C2_wr_S2_list : List (ConcretePerm 4) :=
  C2_wr_S2_baseList ++
    C2_wr_S2_baseList.map (fun σ => σ * C2_wr_S2_gen_swapBlocks)

def C2_wr_S2_set : Finset (ConcretePerm 4) :=
  C2_wr_S2_list.toFinset

theorem C2_wr_S2_set_card : C2_wr_S2_set.card = 8 := by
  native_decide

def C2_wr_S2_subgroup : Subgroup (ConcretePerm 4) :=
  concreteSubgroupOfFinset C2_wr_S2_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit C2_wr_S2_list (by native_decide))
    (concrete_inv_mem_of_list_audit C2_wr_S2_list (by native_decide))

def C2WrS2SymmetryBreakingFixedPointMask (m : Nat) : Nat :=
  c2BlockSymmetryBreakingFixedPointMask (m % 4) + 4 * c2BlockSymmetryBreakingFixedPointMask ((m / 4) % 4)

def fC2_wr_S2_symmetryBreakingFixedPoint : BoolSeq 4 → BoolSeq 4 :=
  fun x => concreteMaskSeq (n := 4) (C2WrS2SymmetryBreakingFixedPointMask (concreteMaskOf4 x))

theorem Sym_fC2_wr_S2_symmetryBreakingFixedPoint_eq_C2_wr_S2 :
    Sym fC2_wr_S2_symmetryBreakingFixedPoint = C2_wr_S2_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 4,
        fC2_wr_S2_symmetryBreakingFixedPoint (x.rightAct σ) = (fC2_wr_S2_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ C2_wr_S2_set
  native_decide +revert

theorem fC2_wr_S2_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fC2_wr_S2_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 4) 5, by native_decide⟩
  · intro x hx
    rw [Sym_fC2_wr_S2_symmetryBreakingFixedPoint_eq_C2_wr_S2]
    change ∃ σ : ConcretePerm 4, σ ∈ C2_wr_S2_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

/-- The adjacent two-block wreath product `C_2 wr S_2 <= Sym(Fin 4)` is
symmetry-breaking fixed-point representable. -/
theorem SymmetryBreakingFixedPointRepresentable_C2_wr_S2 : SymmetryBreakingFixedPointRepresentable C2_wr_S2_subgroup :=
  ⟨fC2_wr_S2_symmetryBreakingFixedPoint, Sym_fC2_wr_S2_symmetryBreakingFixedPoint_eq_C2_wr_S2,
    fC2_wr_S2_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## `C_3 wr C_2 <= Sym(Fin 6)` -/

def C3_wr_C2_gen_left : ConcretePerm 6 :=
  Equiv.swap 0 1 * Equiv.swap 1 2

def C3_wr_C2_gen_right : ConcretePerm 6 :=
  Equiv.swap 3 4 * Equiv.swap 4 5

def C3_wr_C2_gen_swapBlocks : ConcretePerm 6 :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

def C3_wr_C2_baseList : List (ConcretePerm 6) :=
  (List.range 3).flatMap (fun i =>
    (List.range 3).map (fun j =>
      C3_wr_C2_gen_left ^ i * C3_wr_C2_gen_right ^ j))

def C3_wr_C2_list : List (ConcretePerm 6) :=
  C3_wr_C2_baseList ++
    C3_wr_C2_baseList.map (fun σ => σ * C3_wr_C2_gen_swapBlocks)

def C3_wr_C2_set : Finset (ConcretePerm 6) :=
  C3_wr_C2_list.toFinset

theorem C3_wr_C2_set_card : C3_wr_C2_set.card = 18 := by
  native_decide

def C3_wr_C2_subgroup : Subgroup (ConcretePerm 6) :=
  concreteSubgroupOfFinset C3_wr_C2_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit C3_wr_C2_list (by native_decide))
    (concrete_inv_mem_of_list_audit C3_wr_C2_list (by native_decide))

def C3WrC2SymmetryBreakingFixedPointMask (m : Nat) : Nat :=
  cyclicSymmetryBreakingFixedPointC3Mask (m % 8) + 8 * cyclicSymmetryBreakingFixedPointC3Mask ((m / 8) % 8)

def fC3_wr_C2_symmetryBreakingFixedPoint : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6) (C3WrC2SymmetryBreakingFixedPointMask (concreteMaskOf6 x))

theorem Sym_fC3_wr_C2_symmetryBreakingFixedPoint_eq_C3_wr_C2 :
    Sym fC3_wr_C2_symmetryBreakingFixedPoint = C3_wr_C2_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fC3_wr_C2_symmetryBreakingFixedPoint (x.rightAct σ) = (fC3_wr_C2_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ C3_wr_C2_set
  native_decide +revert

theorem fC3_wr_C2_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fC3_wr_C2_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 9, by native_decide⟩
  · intro x hx
    rw [Sym_fC3_wr_C2_symmetryBreakingFixedPoint_eq_C3_wr_C2]
    change ∃ σ : ConcretePerm 6, σ ∈ C3_wr_C2_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

/-- The two 3-block wreath product `C_3 wr C_2 <= Sym(Fin 6)` is
symmetry-breaking fixed-point representable. -/
theorem SymmetryBreakingFixedPointRepresentable_C3_wr_C2 : SymmetryBreakingFixedPointRepresentable C3_wr_C2_subgroup :=
  ⟨fC3_wr_C2_symmetryBreakingFixedPoint, Sym_fC3_wr_C2_symmetryBreakingFixedPoint_eq_C3_wr_C2,
    fC3_wr_C2_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## `S_2 wr S_3 <= Sym(Fin 6)` -/

def S2_wr_S3_gen_b0 : ConcretePerm 6 :=
  Equiv.swap 0 1

def S2_wr_S3_gen_b1 : ConcretePerm 6 :=
  Equiv.swap 2 3

def S2_wr_S3_gen_b2 : ConcretePerm 6 :=
  Equiv.swap 4 5

def S2_wr_S3_blockCycle : ConcretePerm 6 :=
  (Equiv.swap 0 2 * Equiv.swap 2 4) *
    (Equiv.swap 1 3 * Equiv.swap 3 5)

def S2_wr_S3_blockSwap : ConcretePerm 6 :=
  Equiv.swap 0 2 * Equiv.swap 1 3

def S2_wr_S3_baseList : List (ConcretePerm 6) :=
  (List.range 2).flatMap (fun i =>
    (List.range 2).flatMap (fun j =>
      (List.range 2).map (fun k =>
        S2_wr_S3_gen_b0 ^ i * S2_wr_S3_gen_b1 ^ j *
          S2_wr_S3_gen_b2 ^ k)))

def S2_wr_S3_blockList : List (ConcretePerm 6) :=
  concreteDihedralList S2_wr_S3_blockCycle S2_wr_S3_blockSwap 3

def S2_wr_S3_list : List (ConcretePerm 6) :=
  S2_wr_S3_baseList.flatMap (fun b =>
    S2_wr_S3_blockList.map (fun τ => b * τ))

def S2_wr_S3_set : Finset (ConcretePerm 6) :=
  S2_wr_S3_list.toFinset

theorem S2_wr_S3_set_card : S2_wr_S3_set.card = 48 := by
  native_decide

def S2_wr_S3_subgroup : Subgroup (ConcretePerm 6) :=
  concreteSubgroupOfFinset S2_wr_S3_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S2_wr_S3_list (by native_decide))
    (concrete_inv_mem_of_list_audit S2_wr_S3_list (by native_decide))

def S2WrS3SymmetryBreakingFixedPointMask (m : Nat) : Nat :=
  c2BlockSymmetryBreakingFixedPointMask (m % 4) +
    4 * c2BlockSymmetryBreakingFixedPointMask ((m / 4) % 4) +
    16 * c2BlockSymmetryBreakingFixedPointMask ((m / 16) % 4)

def fS2_wr_S3_symmetryBreakingFixedPoint : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6) (S2WrS3SymmetryBreakingFixedPointMask (concreteMaskOf6 x))

theorem Sym_fS2_wr_S3_symmetryBreakingFixedPoint_eq_S2_wr_S3 :
    Sym fS2_wr_S3_symmetryBreakingFixedPoint = S2_wr_S3_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 6,
        fS2_wr_S3_symmetryBreakingFixedPoint (x.rightAct σ) = (fS2_wr_S3_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ S2_wr_S3_set
  native_decide +revert

theorem fS2_wr_S3_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fS2_wr_S3_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 21, by native_decide⟩
  · intro x hx
    rw [Sym_fS2_wr_S3_symmetryBreakingFixedPoint_eq_S2_wr_S3]
    change ∃ σ : ConcretePerm 6, σ ∈ S2_wr_S3_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

/-- The three 2-block wreath product `S_2 wr S_3 <= Sym(Fin 6)` is
symmetry-breaking fixed-point representable. -/
theorem SymmetryBreakingFixedPointRepresentable_S2_wr_S3 : SymmetryBreakingFixedPointRepresentable S2_wr_S3_subgroup :=
  ⟨fS2_wr_S3_symmetryBreakingFixedPoint, Sym_fS2_wr_S3_symmetryBreakingFixedPoint_eq_S2_wr_S3,
    fS2_wr_S3_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

end BooleanFixedPointSymmetry
