import PermGroupBoolean.Q2nono.FPFBridge_Attack
import PermGroupBoolean.Q2nono.NotFPFRepresentable_Concrete
import PermGroupBoolean.Q2nono.Q2NonoDirect_SmallN
import PermGroupBoolean.Q2nono.Q2NonoDirect_n4_full

/-!
# Round 29a: low-degree FPF branch classification

This file proves the Round-28 structural-closure dispatch for
FPF-representable subgroups in degrees `2`, `3`, and `4`.

The degree-four proof uses the full thirty-subgroup `S₄` classifier from
`Q2NonoDirect_n4_full.lean`.  The natural `A₄` leaf is impossible under the
`FPFRepresentable` hypothesis, via the existing non-representability/`¬ FPF`
obstruction; the other nontrivial leaves are routed into
`Round28StructuralNoNoClosure` through existing structural/library atoms and
the audited conjugacy equalities.
-/

set_option linter.unusedTactic false
set_option linter.unusedVariables false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open BooleanQ2.StructuralProduct

namespace FPFBridge

private theorem closure_of_conjugate_eq {n : Nat}
    {G H : Subgroup (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)}
    (h : G = H.map ((MulAut.conj π⁻¹ : MulAut (Equiv.Perm (Fin n))) :
      Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)))
    (hH : Round28StructuralNoNoClosure H) :
    Round28StructuralNoNoClosure G := by
  rw [h]
  exact Round28StructuralNoNoClosure.conjugate π hH

/-! ## Degree three support lemmas -/

private theorem C2_01_subgroup_eq_C2_pad :
    C2_01_subgroup =
      (_root_.BooleanQ2.C_2_subgroup : Subgroup (Equiv.Perm (Fin 2))).blockDiag
        (⊥ : Subgroup (Equiv.Perm (Fin 1))) := by
  ext ρ
  change (ρ = 1 ∨ ρ = transposition01) ↔
    ρ ∈ (_root_.BooleanQ2.C_2_subgroup : Subgroup (Equiv.Perm (Fin 2))).blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  simp only [Subgroup.mem_bot]
  constructor
  · intro hρ
    rcases hρ with rfl | rfl
    · refine ⟨1, Subgroup.one_mem _root_.BooleanQ2.C_2_subgroup, 1, rfl, ?_⟩
      native_decide
    · refine ⟨_root_.BooleanQ2.C_2_perm,
        _root_.BooleanQ2.C_2_perm_mem_C_2_subgroup, 1, rfl, ?_⟩
      native_decide
  · rintro ⟨σ, _hσ, τ, hτ, rfl⟩
    subst τ
    rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
    · left
      native_decide
    · right
      native_decide

private theorem C2_02_subgroup_eq_conjugate_C2_01 :
    C2_02_subgroup =
      C2_01_subgroup.map
        ((MulAut.conj ((Equiv.swap (1 : Fin 3) 2)⁻¹) :
          MulAut (Equiv.Perm (Fin 3))) :
          Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
  ext ρ
  rw [Subgroup.mem_map]
  change (ρ = 1 ∨ ρ = transposition02) ↔
    ∃ x : Equiv.Perm (Fin 3), (x = 1 ∨ x = transposition01) ∧
      (Equiv.swap (1 : Fin 3) 2)⁻¹ * x * (Equiv.swap (1 : Fin 3) 2) = ρ
  native_decide +revert

private theorem C2_12_subgroup_eq_conjugate_C2_01 :
    C2_12_subgroup =
      C2_01_subgroup.map
        ((MulAut.conj ((Equiv.swap (0 : Fin 3) 2)⁻¹) :
          MulAut (Equiv.Perm (Fin 3))) :
          Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
  ext ρ
  rw [Subgroup.mem_map]
  change (ρ = 1 ∨ ρ = transposition12) ↔
    ∃ x : Equiv.Perm (Fin 3), (x = 1 ∨ x = transposition01) ∧
      (Equiv.swap (0 : Fin 3) 2)⁻¹ * x * (Equiv.swap (0 : Fin 3) 2) = ρ
  native_decide +revert

private theorem round28Closure_C2_01 :
    Round28StructuralNoNoClosure C2_01_subgroup := by
  rw [C2_01_subgroup_eq_C2_pad]
  exact Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad InLibraryClosure.base_C_2)

private theorem round28Closure_C2_02 :
    Round28StructuralNoNoClosure C2_02_subgroup :=
  closure_of_conjugate_eq C2_02_subgroup_eq_conjugate_C2_01
    round28Closure_C2_01

private theorem round28Closure_C2_12 :
    Round28StructuralNoNoClosure C2_12_subgroup :=
  closure_of_conjugate_eq C2_12_subgroup_eq_conjugate_C2_01
    round28Closure_C2_01

/-! ## Degree four support lemmas -/

private theorem round28Closure_S4_C2_transposition :
    Round28StructuralNoNoClosure DirectN4.S4_C2_transposition_subgroup :=
  Round28StructuralNoNoClosure.library
    InLibraryClosure.base_S4_C2_transposition

private theorem round28Closure_S4_C2_doubleTransposition :
    Round28StructuralNoNoClosure DirectN4.S4_C2_doubleTransposition_subgroup :=
  Round28StructuralNoNoClosure.library
    InLibraryClosure.base_S4_C2_doubleTransposition

private theorem round28Closure_S4_V4_product :
    Round28StructuralNoNoClosure DirectN4.S4_V4_product_subgroup :=
  Round28StructuralNoNoClosure.library
    InLibraryClosure.base_S4_V4_product

private theorem round28Closure_S4_V4_normal :
    Round28StructuralNoNoClosure DirectN4.S4_V4_normal_subgroup :=
  Round28StructuralNoNoClosure.library
    InLibraryClosure.base_S4_V4_normal

private theorem round28Closure_S4_C3_padded :
    Round28StructuralNoNoClosure FullN4.S4_C3_padded_subgroup := by
  rw [FullN4.S4_C3_padded_subgroup_eq_blockDiag]
  exact Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad InLibraryClosure.base_C_3)

private theorem round28Closure_S4_C4_cyclic :
    Round28StructuralNoNoClosure FullN4.S4_C4_cyclic_subgroup := by
  rw [FullN4.S4_C4_cyclic_subgroup_eq_C4]
  exact Round28StructuralNoNoClosure.library InLibraryClosure.base_C_4

private theorem round28Closure_S4_S3_padded :
    Round28StructuralNoNoClosure FullN4.S4_S3_padded_subgroup := by
  rw [FullN4.S4_S3_padded_subgroup_eq_blockDiag]
  exact Round28StructuralNoNoClosure.library
    (InLibraryClosure.pad InLibraryClosure.base_S_3)

private theorem round28Closure_D4 :
    Round28StructuralNoNoClosure _root_.BooleanQ2.D_4_subgroup :=
  Round28StructuralNoNoClosure.library InLibraryClosure.base_D_4

private theorem round28Closure_S4_subgroup_01 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_01 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_01_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_02 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_02 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_02_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_03 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_03 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_03_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_04 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_04 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_04_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_05 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_05 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_05_eq_conjugate_C2d
    round28Closure_S4_C2_doubleTransposition

private theorem round28Closure_S4_subgroup_06 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_06 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_06_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_07 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_07 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_07_eq_conjugate_C2d
    round28Closure_S4_C2_doubleTransposition

private theorem round28Closure_S4_subgroup_08 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_08 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_08_eq_conjugate_C2t
    round28Closure_S4_C2_transposition

private theorem round28Closure_S4_subgroup_09 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_09 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_09_eq_conjugate_C2d
    round28Closure_S4_C2_doubleTransposition

private theorem round28Closure_S4_subgroup_10 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_10 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_10_eq_conjugate_C3
    round28Closure_S4_C3_padded

private theorem round28Closure_S4_subgroup_11 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_11 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_11_eq_conjugate_C3
    round28Closure_S4_C3_padded

private theorem round28Closure_S4_subgroup_12 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_12 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_12_eq_conjugate_C3
    round28Closure_S4_C3_padded

private theorem round28Closure_S4_subgroup_13 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_13 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_13_eq_conjugate_C3
    round28Closure_S4_C3_padded

private theorem round28Closure_S4_subgroup_14 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_14 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_14_eq_conjugate_V4p
    round28Closure_S4_V4_product

private theorem round28Closure_S4_subgroup_15 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_15 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_15_eq_conjugate_V4p
    round28Closure_S4_V4_product

private theorem round28Closure_S4_subgroup_16 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_16 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_16_eq_conjugate_V4p
    round28Closure_S4_V4_product

private theorem round28Closure_S4_subgroup_17 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_17 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_17_eq_conjugate_V4n
    round28Closure_S4_V4_normal

private theorem round28Closure_S4_subgroup_18 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_18 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_18_eq_conjugate_C4
    round28Closure_S4_C4_cyclic

private theorem round28Closure_S4_subgroup_19 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_19 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_19_eq_conjugate_C4
    round28Closure_S4_C4_cyclic

private theorem round28Closure_S4_subgroup_20 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_20 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_20_eq_conjugate_C4
    round28Closure_S4_C4_cyclic

private theorem round28Closure_S4_subgroup_21 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_21 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_21_eq_conjugate_S3
    round28Closure_S4_S3_padded

private theorem round28Closure_S4_subgroup_22 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_22 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_22_eq_conjugate_S3
    round28Closure_S4_S3_padded

private theorem round28Closure_S4_subgroup_23 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_23 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_23_eq_conjugate_S3
    round28Closure_S4_S3_padded

private theorem round28Closure_S4_subgroup_24 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_24 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_24_eq_conjugate_S3
    round28Closure_S4_S3_padded

private theorem round28Closure_S4_subgroup_25 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_25 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_25_eq_conjugate_D4
    round28Closure_D4

private theorem round28Closure_S4_subgroup_26 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_26 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_26_eq_conjugate_D4
    round28Closure_D4

private theorem round28Closure_S4_subgroup_27 :
    Round28StructuralNoNoClosure FullN4.S4_subgroup_27 :=
  closure_of_conjugate_eq FullN4.S4_subgroup_27_eq_conjugate_D4
    round28Closure_D4

/-! ## FPF-representable subgroup dispatch for `n = 2, 3, 4` -/

theorem FPFRep_subgroup_in_closure_n2
    (G : Subgroup (Equiv.Perm (Fin 2))) (hne : G ≠ ⊥)
    (_hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    Round28StructuralNoNoClosure G := by
  rcases subgroup_fin2_eq_bot_or_top G with hbot | htop
  · exact False.elim (hne hbot)
  · rw [htop]
    exact Round28StructuralNoNoClosure.top (n := 2) (by omega)

theorem FPFRep_subgroup_in_closure_n3
    (G : Subgroup (Equiv.Perm (Fin 3))) (hne : G ≠ ⊥)
    (_hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    Round28StructuralNoNoClosure G := by
  rcases subgroup_fin3_classification G with hbot | h01 | h02 | h12 | hC3 | htop
  · exact False.elim (hne hbot)
  · rw [h01]
    exact round28Closure_C2_01
  · rw [h02]
    exact round28Closure_C2_02
  · rw [h12]
    exact round28Closure_C2_12
  · rw [hC3]
    exact Round28StructuralNoNoClosure.library InLibraryClosure.base_C_3
  · rw [htop]
    exact Round28StructuralNoNoClosure.top (n := 3) (by omega)

theorem FPFRep_subgroup_in_closure_n4
    (G : Subgroup (Equiv.Perm (Fin 4))) (hne : G ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    Round28StructuralNoNoClosure G := by
  rcases FullN4.s4_subgroup_classification G with
    hG | hG | hG | hG | hG | hG | hG | hG | hG | hG |
    hG | hG | hG | hG | hG | hG | hG | hG | hG | hG |
    hG | hG | hG | hG | hG | hG | hG | hG | hG | hG
  · exact False.elim (hne (by rw [hG, FullN4.S4_subgroup_00_eq_bot]))
  · rw [hG]; exact round28Closure_S4_subgroup_01
  · rw [hG]; exact round28Closure_S4_subgroup_02
  · rw [hG]; exact round28Closure_S4_subgroup_03
  · rw [hG]; exact round28Closure_S4_subgroup_04
  · rw [hG]; exact round28Closure_S4_subgroup_05
  · rw [hG]; exact round28Closure_S4_subgroup_06
  · rw [hG]; exact round28Closure_S4_subgroup_07
  · rw [hG]; exact round28Closure_S4_subgroup_08
  · rw [hG]; exact round28Closure_S4_subgroup_09
  · rw [hG]; exact round28Closure_S4_subgroup_10
  · rw [hG]; exact round28Closure_S4_subgroup_11
  · rw [hG]; exact round28Closure_S4_subgroup_12
  · rw [hG]; exact round28Closure_S4_subgroup_13
  · rw [hG]; exact round28Closure_S4_subgroup_14
  · rw [hG]; exact round28Closure_S4_subgroup_15
  · rw [hG]; exact round28Closure_S4_subgroup_16
  · rw [hG]; exact round28Closure_S4_subgroup_17
  · rw [hG]; exact round28Closure_S4_subgroup_18
  · rw [hG]; exact round28Closure_S4_subgroup_19
  · rw [hG]; exact round28Closure_S4_subgroup_20
  · rw [hG]; exact round28Closure_S4_subgroup_21
  · rw [hG]; exact round28Closure_S4_subgroup_22
  · rw [hG]; exact round28Closure_S4_subgroup_23
  · rw [hG]; exact round28Closure_S4_subgroup_24
  · rw [hG]; exact round28Closure_S4_subgroup_25
  · rw [hG]; exact round28Closure_S4_subgroup_26
  · rw [hG]; exact round28Closure_S4_subgroup_27
  · rw [hG, FullN4.S4_subgroup_28_eq_A4] at hFPF
    exact False.elim (not_FPFRepresentable_S4_A4 hFPF)
  · rw [hG, FullN4.S4_subgroup_29_eq_top]
    exact Round28StructuralNoNoClosure.top (n := 4) (by omega)

theorem FPFRep_subgroup_in_closure_n_le_4
    (n : ℕ) (hn : 2 ≤ n ∧ n ≤ 4)
    (G : Subgroup (Equiv.Perm (Fin n))) (hne : G ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    Round28StructuralNoNoClosure G := by
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · exact FPFRep_subgroup_in_closure_n2 G hne hFPF
  · exact FPFRep_subgroup_in_closure_n3 G hne hFPF
  · exact FPFRep_subgroup_in_closure_n4 G hne hFPF

theorem FPFRep_implies_NoNoRep_n_le_4
    (n : ℕ) (hn : 2 ≤ n ∧ n ≤ 4)
    (G : Subgroup (Equiv.Perm (Fin n))) (hne : G ≠ ⊥)
    (hFPF : _root_.BooleanQ2.FPFRepresentable G) :
    _root_.BooleanQ2.NoNoRepresentable G :=
  fpfRepresentable_implies_noNoRepresentable_of_round28StructuralNoNoClosure
    (FPFRep_subgroup_in_closure_n_le_4 n hn G hne hFPF) hFPF

end FPFBridge

/-! ## Unconditional low-degree Q2nono consequence -/

theorem Q2NonoConjecture_at_n_le_4_unconditional :
    ∀ (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 4)
      (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → PermGroupBoolean.Representable G →
        _root_.BooleanQ2.NoNoRepresentable G := by
  intro n hn G hne hRep
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · exact Q2NonoConjecture_at_n_eq_1 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_2 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_3 G hne hRep
  · exact Q2NonoConjecture_at_n_eq_4_full G hne hRep

end PermGroupBoolean.Q2nono
