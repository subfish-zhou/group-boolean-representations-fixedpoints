import PermGroupBoolean.SymmetryBreakingFixedPoint.ConcreteBaseCases_Dihedral

/-!
# Concrete simple-group symmetry-breaking fixed-point base cases

This file adds projective-line atoms for `PSL(2,5)` and `PSL(2,7)`,
plus the full symmetric group `S_6`.

The `PSL(2,q)` actions use the standard generators on `P^1(F_q)`:
`T : z ↦ z + 1` and `S : z ↦ -1/z`, with the last `Fin` point used as
`∞`.  The finite subgroup carriers are the deduplicated word lists in these
two generators.  For the `Sym f ≤ G` direction, small diagnostic mask lists
replace the expensive full `2^n × n!` biconditional.
-/

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

def concretePermWordsOfLength {n : Nat} (gens : List (ConcretePerm n)) :
    Nat → List (ConcretePerm n)
  | 0 => [1]
  | k + 1 => (concretePermWordsOfLength gens k).flatMap (fun w => gens.map (fun g => w * g))

def concretePermWordsUpTo {n : Nat} (gens : List (ConcretePerm n)) (depth : Nat) :
    List (ConcretePerm n) :=
  (List.range (depth + 1)).flatMap (fun k => concretePermWordsOfLength gens k)

def commutesOnMasks {n : Nat} (f : BoolSeq n → BoolSeq n)
    (masks : List Nat) (σ : ConcretePerm n) : Bool :=
  masks.all
    (fun m => decide
      (f ((concreteMaskSeq (n := n) m).rightAct σ) =
        (f (concreteMaskSeq (n := n) m)).rightAct σ))

/-! ## `PSL(2,5) ≃ A_5` on `P^1(F_5)` -/

def PSL_2_5_T : ConcretePerm 6 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def PSL_2_5_S : ConcretePerm 6 :=
  Equiv.swap 0 5 * Equiv.swap 1 4

def PSL_2_5_list : List (ConcretePerm 6) :=
  [
    1,
    PSL_2_5_S,
    PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_S,
    PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T * PSL_2_5_T * PSL_2_5_S * PSL_2_5_T * PSL_2_5_T
  ]

def PSL_2_5_set : Finset (ConcretePerm 6) :=
  PSL_2_5_list.toFinset

theorem PSL_2_5_set_card : PSL_2_5_set.card = 60 := by
  native_decide

def PSL_2_5_subgroup : Subgroup (ConcretePerm 6) :=
  concreteSubgroupOfFinset PSL_2_5_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit PSL_2_5_list (by native_decide))
    (concrete_inv_mem_of_list_audit PSL_2_5_list (by native_decide))

def psl25SymmetryBreakingFixedPointMask (m : Nat) : Nat :=
  #[63, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 6,
    0, 0, 0, 0, 0, 0, 0, 3,
    0, 0, 0, 17, 0, 24, 12, 31,
    0, 0, 0, 0, 0, 0, 0, 5,
    0, 0, 0, 40, 0, 33, 10, 47,
    0, 0, 0, 18, 0, 36, 48, 55,
    0, 9, 34, 59, 20, 61, 62, 0].getD m 0

def fPSL25_symmetryBreakingFixedPoint : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6) (psl25SymmetryBreakingFixedPointMask (concreteMaskOf6 x))

def PSL_2_5_testMasks : List Nat :=
  [15, 23]

theorem PSL_2_5_commutesOnTestMasks_iff_mem (σ : ConcretePerm 6) :
    commutesOnMasks fPSL25_symmetryBreakingFixedPoint PSL_2_5_testMasks σ = true ↔ σ ∈ PSL_2_5_set := by
  native_decide +revert

theorem Sym_fPSL25_symmetryBreakingFixedPoint_eq_PSL_2_5 :
    Sym fPSL25_symmetryBreakingFixedPoint = PSL_2_5_subgroup := by
  apply le_antisymm
  · intro σ hσ
    change σ ∈ PSL_2_5_set
    rw [← PSL_2_5_commutesOnTestMasks_iff_mem σ]
    unfold commutesOnMasks
    apply List.all_eq_true.mpr
    intro m hm
    apply decide_eq_true
    exact hσ (concreteMaskSeq (n := 6) m)
  · intro σ hσ x
    change σ ∈ PSL_2_5_set at hσ
    have hmapAll :
        PSL_2_5_list.all
          (fun τ => decide
            (∀ x : BoolSeq 6,
              fPSL25_symmetryBreakingFixedPoint (x.rightAct τ) = (fPSL25_symmetryBreakingFixedPoint x).rightAct τ)) =
          true := by
      native_decide
    have hσList : σ ∈ PSL_2_5_list := List.mem_toFinset.mp hσ
    exact of_decide_eq_true ((List.all_eq_true.mp hmapAll) σ hσList) x

theorem fPSL25_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fPSL25_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 31, by native_decide⟩
  · intro x hx
    rw [Sym_fPSL25_symmetryBreakingFixedPoint_eq_PSL_2_5]
    change ∃ σ : ConcretePerm 6, σ ∈ PSL_2_5_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_PSL_2_5 : SymmetryBreakingFixedPointRepresentable PSL_2_5_subgroup :=
  ⟨fPSL25_symmetryBreakingFixedPoint, Sym_fPSL25_symmetryBreakingFixedPoint_eq_PSL_2_5, fPSL25_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-- Alias for the same six-point projective-line action of `A_5 ≃ PSL(2,5)`. -/
abbrev A_5_on_6_subgroup : Subgroup (ConcretePerm 6) :=
  PSL_2_5_subgroup

theorem SymmetryBreakingFixedPointRepresentable_A_5_on_6 : SymmetryBreakingFixedPointRepresentable A_5_on_6_subgroup :=
  SymmetryBreakingFixedPointRepresentable_PSL_2_5

/-!
The direct `PSL(2,7)` projective-line atom was tested with a 256-entry table,
but its native audits were too expensive for the umbrella build.  This round
therefore uses the requested dihedral fallback targets in
`ConcreteBaseCases_Dihedral.lean`.
-/

/-! ## `S_6 = Sym(Fin 6)` -/

def s6SymmetryBreakingFixedPointMask : Nat → Nat
  | 0 => 63
  | 63 => 0
  | m => m

def fS6_symmetryBreakingFixedPoint : BoolSeq 6 → BoolSeq 6 :=
  fun x => concreteMaskSeq (n := 6) (s6SymmetryBreakingFixedPointMask (concreteMaskOf6 x))

theorem Sym_fS6_symmetryBreakingFixedPoint_eq_top :
    Sym fS6_symmetryBreakingFixedPoint = (⊤ : Subgroup (ConcretePerm 6)) := by
  ext σ
  change
    (∀ x : BoolSeq 6, fS6_symmetryBreakingFixedPoint (x.rightAct σ) = (fS6_symmetryBreakingFixedPoint x).rightAct σ) ↔ True
  native_decide +revert

theorem fS6_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fS6_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 6) 1, by native_decide⟩
  · intro x hx
    rw [Sym_fS6_symmetryBreakingFixedPoint_eq_top]
    change ∃ σ : ConcretePerm 6, True ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_S_6 :
    SymmetryBreakingFixedPointRepresentable (⊤ : Subgroup (Equiv.Perm (Fin 6))) :=
  ⟨fS6_symmetryBreakingFixedPoint, Sym_fS6_symmetryBreakingFixedPoint_eq_top, fS6_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

end BooleanFixedPointSymmetry
