import PermGroupBoolean.SymmetryBreakingFixedPoint.SymmetryBreakingFixedPointDirect_n5
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

namespace DirectN5Uncovered

/-!
# Direct n = 5 uncovered conjugacy-class representatives

This file fills the finite `S₅` representatives left out of
`SymmetryBreakingFixedPointDirect_n5.lean`:

* the natural point-stabilizer `A₄` class, shown non-representable;
* the natural `A₅` class, shown non-representable;
* the Frobenius group `F₂₀ = AGL(1,5)`, by a direct mask witness;
* the diagonal/sign `S₃`, by a direct mask witness.

The two alternating obstructions follow the same pattern as the n = 4
natural `A₄` obstruction: every equivariant Boolean transition map also
commutes with an odd transposition, so exact representability is impossible.
-/

/-! ## Shared permutations -/

def S5_swap01 : S5Perm :=
  Equiv.swap (0 : Fin 5) 1

def S5_cycle012 : S5Perm :=
  finThreeCycle (0 : Fin 5) 1 2

def S5_cycle01234 : S5Perm :=
  Equiv.swap (0 : Fin 5) 1 *
    Equiv.swap (1 : Fin 5) 2 *
    Equiv.swap (2 : Fin 5) 3 *
    Equiv.swap (3 : Fin 5) 4

def S5_mul2_mod5 : S5Perm :=
  Equiv.swap (1 : Fin 5) 2 *
    Equiv.swap (2 : Fin 5) 4 *
    Equiv.swap (4 : Fin 5) 3

/-! ## Natural point-stabilizer `A₄ ≤ S₅` obstruction -/

def S5_A4_pointStabilizer_set : Finset S5Perm :=
  Finset.univ.filter (fun σ : S5Perm =>
    σ (4 : Fin 5) = (4 : Fin 5) ∧ Equiv.Perm.sign σ = 1)

def S5_A4_pointStabilizer_subgroup : Subgroup S5Perm :=
  concreteSubgroupOfFinset S5_A4_pointStabilizer_set
    (by native_decide)
    (by
      intro a b ha hb
      change a ∈ S5_A4_pointStabilizer_set at ha
      change b ∈ S5_A4_pointStabilizer_set at hb
      change a * b ∈ S5_A4_pointStabilizer_set
      native_decide +revert)
    (by
      intro a ha
      change a ∈ S5_A4_pointStabilizer_set at ha
      change a⁻¹ ∈ S5_A4_pointStabilizer_set
      native_decide +revert)

theorem S5_A4_pointStabilizer_card :
    S5_A4_pointStabilizer_set.card = 12 := by
  native_decide

theorem S5_A4_swap01_aux (x : BoolSeq 5) :
    ∃ a : {a : S5Perm // a ∈ S5_A4_pointStabilizer_set},
      x.rightAct S5_swap01 = x.rightAct (a : S5Perm) ∧
      ∀ y : BoolSeq 5,
        (∀ γ : {γ : S5Perm // γ ∈ S5_A4_pointStabilizer_set},
          x.rightAct (γ : S5Perm) = x → y.rightAct (γ : S5Perm) = y) →
        y.rightAct (a : S5Perm) = y.rightAct S5_swap01 := by
  native_decide +revert

theorem isGMap_S5_A4_pointStabilizer_implies_swap01_mem_Sym
    {f : BoolSeq 5 → BoolSeq 5}
    (hf : IsGMap S5_A4_pointStabilizer_subgroup f) :
    S5_swap01 ∈ Sym f :=
  rowCommand_mem_sym
    (G := S5_A4_pointStabilizer_subgroup)
    (S := S5_A4_pointStabilizer_set) (τ := S5_swap01)
    (by intro σ; rfl) S5_A4_swap01_aux hf

theorem S5_swap01_not_mem_A4_pointStabilizer :
    S5_swap01 ∉ S5_A4_pointStabilizer_subgroup := by
  change S5_swap01 ∉ S5_A4_pointStabilizer_set
  native_decide

theorem not_representable_S5_A4_pointStabilizer :
    ¬ Representable S5_A4_pointStabilizer_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S5_A4_pointStabilizer_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S5_swap01 ∈ S5_A4_pointStabilizer_subgroup := by
    rw [← hSym]
    exact isGMap_S5_A4_pointStabilizer_implies_swap01_mem_Sym hf
  exact S5_swap01_not_mem_A4_pointStabilizer hswap

/-! ## Natural `A₅ ≤ S₅` obstruction -/

def S5_A5_set : Finset S5Perm :=
  Finset.univ.filter (fun σ : S5Perm => Equiv.Perm.sign σ = 1)

def S5_A5_subgroup : Subgroup S5Perm :=
  concreteSubgroupOfFinset S5_A5_set
    (by native_decide)
    (by
      intro a b ha hb
      change a ∈ S5_A5_set at ha
      change b ∈ S5_A5_set at hb
      change a * b ∈ S5_A5_set
      native_decide +revert)
    (by
      intro a ha
      change a ∈ S5_A5_set at ha
      change a⁻¹ ∈ S5_A5_set
      native_decide +revert)

theorem S5_A5_card : S5_A5_set.card = 60 := by
  native_decide

theorem S5_A5_swap01_aux (x : BoolSeq 5) :
    ∃ a : {a : S5Perm // a ∈ S5_A5_set},
      x.rightAct S5_swap01 = x.rightAct (a : S5Perm) ∧
      ∀ y : BoolSeq 5,
        (∀ γ : {γ : S5Perm // γ ∈ S5_A5_set},
          x.rightAct (γ : S5Perm) = x → y.rightAct (γ : S5Perm) = y) →
        y.rightAct (a : S5Perm) = y.rightAct S5_swap01 := by
  native_decide +revert

theorem isGMap_S5_A5_implies_swap01_mem_Sym
    {f : BoolSeq 5 → BoolSeq 5}
    (hf : IsGMap S5_A5_subgroup f) :
    S5_swap01 ∈ Sym f :=
  rowCommand_mem_sym
    (G := S5_A5_subgroup) (S := S5_A5_set) (τ := S5_swap01)
    (by intro σ; rfl) S5_A5_swap01_aux hf

theorem S5_swap01_not_mem_A5 : S5_swap01 ∉ S5_A5_subgroup := by
  change S5_swap01 ∉ S5_A5_set
  native_decide

theorem not_representable_S5_A5 : ¬ Representable S5_A5_subgroup := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap S5_A5_subgroup f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hswap : S5_swap01 ∈ S5_A5_subgroup := by
    rw [← hSym]
    exact isGMap_S5_A5_implies_swap01_mem_Sym hf
  exact S5_swap01_not_mem_A5 hswap

/-! ## `F₂₀ = AGL(1,5)` / affine Frobenius group -/

def S5_F20_list : List S5Perm :=
  (List.range 5).flatMap (fun b =>
    (List.range 4).map (fun a => S5_cycle01234 ^ b * S5_mul2_mod5 ^ a))

def S5_F20_set : Finset S5Perm :=
  S5_F20_list.toFinset

def S5_F20_subgroup : Subgroup S5Perm :=
  concreteSubgroupOfFinset S5_F20_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S5_F20_list (by native_decide))
    (concrete_inv_mem_of_list_audit S5_F20_list (by native_decide))

theorem S5_F20_card : S5_F20_set.card = 20 := by
  native_decide

def S5_F20_mask (m : Nat) : Nat :=
  #[31, 31, 31, 28, 31, 26, 25, 5,
    31, 22, 21, 3, 19, 12, 10, 15,
    31, 14, 13, 18, 11, 17, 6, 23,
    7, 9, 24, 27, 20, 29, 30, 0].getD m 0

def fS5_F20_symmetryBreakingFixedPoint : BoolSeq 5 → BoolSeq 5 :=
  fun x => concreteMaskSeq (n := 5) (S5_F20_mask (concreteMaskOf5 x))

theorem Sym_fS5_F20_symmetryBreakingFixedPoint_eq :
    Sym fS5_F20_symmetryBreakingFixedPoint = S5_F20_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 5,
        fS5_F20_symmetryBreakingFixedPoint (x.rightAct σ) =
          (fS5_F20_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ S5_F20_set
  native_decide +revert

theorem fS5_F20_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType : SymmetryBreakingFixedPointType fS5_F20_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 5) 15, by native_decide⟩
  · intro x hx
    rw [Sym_fS5_F20_symmetryBreakingFixedPoint_eq]
    change ∃ σ : S5Perm, σ ∈ S5_F20_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_S5_F20 :
    SymmetryBreakingFixedPointRepresentable S5_F20_subgroup :=
  ⟨fS5_F20_symmetryBreakingFixedPoint, Sym_fS5_F20_symmetryBreakingFixedPoint_eq, fS5_F20_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## Diagonal/sign `S₃ ≤ S₅` -/

def S5_diagonalS3_reflection : S5Perm :=
  Equiv.swap (0 : Fin 5) 1 * Equiv.swap (3 : Fin 5) 4

def S5_diagonalS3_list : List S5Perm :=
  ((List.range 3).map (fun i => S5_cycle012 ^ i)) ++
    ((List.range 3).map (fun i => S5_cycle012 ^ i * S5_diagonalS3_reflection))

def S5_diagonalS3_set : Finset S5Perm :=
  S5_diagonalS3_list.toFinset

def S5_diagonalS3_subgroup : Subgroup S5Perm :=
  concreteSubgroupOfFinset S5_diagonalS3_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S5_diagonalS3_list (by native_decide))
    (concrete_inv_mem_of_list_audit S5_diagonalS3_list (by native_decide))

theorem S5_diagonalS3_card : S5_diagonalS3_set.card = 6 := by
  native_decide

def S5_diagonalS3_mask (m : Nat) : Nat :=
  #[31, 7, 7, 31, 7, 31, 31, 0,
    24, 9, 10, 18, 12, 17, 20, 31,
    24, 17, 18, 9, 20, 12, 10, 31,
    0, 25, 26, 28, 28, 26, 25, 24].getD m 0

def fS5_diagonalS3_symmetryBreakingFixedPoint : BoolSeq 5 → BoolSeq 5 :=
  fun x => concreteMaskSeq (n := 5) (S5_diagonalS3_mask (concreteMaskOf5 x))

theorem Sym_fS5_diagonalS3_symmetryBreakingFixedPoint_eq :
    Sym fS5_diagonalS3_symmetryBreakingFixedPoint = S5_diagonalS3_subgroup := by
  ext σ
  change
      (∀ x : BoolSeq 5,
        fS5_diagonalS3_symmetryBreakingFixedPoint (x.rightAct σ) =
          (fS5_diagonalS3_symmetryBreakingFixedPoint x).rightAct σ) ↔
        σ ∈ S5_diagonalS3_set
  native_decide +revert

theorem fS5_diagonalS3_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType :
    SymmetryBreakingFixedPointType fS5_diagonalS3_symmetryBreakingFixedPoint := by
  unfold SymmetryBreakingFixedPointType
  constructor
  · exact ⟨concreteMaskSeq (n := 5) 9, by native_decide⟩
  · intro x hx
    rw [Sym_fS5_diagonalS3_symmetryBreakingFixedPoint_eq]
    change ∃ σ : S5Perm, σ ∈ S5_diagonalS3_set ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

theorem SymmetryBreakingFixedPointRepresentable_S5_diagonalS3 :
    SymmetryBreakingFixedPointRepresentable S5_diagonalS3_subgroup :=
  ⟨fS5_diagonalS3_symmetryBreakingFixedPoint, Sym_fS5_diagonalS3_symmetryBreakingFixedPoint_eq,
    fS5_diagonalS3_symmetryBreakingFixedPoint_symmetryBreakingFixedPointType⟩

/-! ## Full n = 5 conjugacy-class representative surface -/

def S5FullConjugacyRepresentativeCovered (G : Subgroup S5Perm) : Prop :=
  DirectN5.S5LibraryConjugacyRepresentativeCovered G ∨
  G = S5_A4_pointStabilizer_subgroup ∨
  G = S5_A5_subgroup ∨
  G = S5_F20_subgroup ∨
  G = S5_diagonalS3_subgroup

theorem UniversalSymmetryBreakingFixedPointRepresentability_at_n_eq_5_full :
    ∀ (G : Subgroup S5Perm),
      S5FullConjugacyRepresentativeCovered G →
      G ≠ ⊥ → Representable G → SymmetryBreakingFixedPointRepresentable G := by
  intro G hcov hGne hRep
  rcases hcov with hlib | hA4 | hA5 | hF20 | hDiag
  · exact DirectN5.UniversalSymmetryBreakingFixedPointRepresentability_at_n_eq_5_for_library_conjugacy_representatives
      G hlib hGne hRep
  · rw [hA4] at hRep
    exact False.elim (not_representable_S5_A4_pointStabilizer hRep)
  · rw [hA5] at hRep
    exact False.elim (not_representable_S5_A5 hRep)
  · rw [hF20]
    exact SymmetryBreakingFixedPointRepresentable_S5_F20
  · rw [hDiag]
    exact SymmetryBreakingFixedPointRepresentable_S5_diagonalS3

end DirectN5Uncovered

end PermGroupBoolean.SymmetryBreakingFixedPoint
