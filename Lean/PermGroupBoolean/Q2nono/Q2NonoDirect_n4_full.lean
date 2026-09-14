import PermGroupBoolean.Q2nono.Q2NonoDirect_n4
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import Mathlib.Tactic

set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open BooleanQ2.StructuralProduct

namespace FullN4

open DirectN4

/-!
# Full direct `n = 4` Q2nono classification

This file enumerates all thirty subgroups of `S₄` as concrete finite
carriers.  The generated classifier below only uses subgroup closure in
`S₄`; each non-representative subgroup is dispatched by conjugating one of
the round-19b representative witnesses.
-/

/-! ## The 24 concrete permutations of `S₄` -/

def s4p0123 : S4Perm :=
  1

def s4p0132 : S4Perm :=
  Equiv.swap (2 : Fin 4) 3

def s4p0213 : S4Perm :=
  Equiv.swap (1 : Fin 4) 2

def s4p0231 : S4Perm :=
  (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)

def s4p0312 : S4Perm :=
  (Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)

def s4p0321 : S4Perm :=
  Equiv.swap (1 : Fin 4) 3

def s4p1023 : S4Perm :=
  Equiv.swap (0 : Fin 4) 1

def s4p1032 : S4Perm :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

def s4p1203 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2)

def s4p1230 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)

def s4p1302 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)

def s4p1320 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3)

def s4p2013 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)

def s4p2031 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1)

def s4p2103 : S4Perm :=
  Equiv.swap (0 : Fin 4) 2

def s4p2130 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)

def s4p2301 : S4Perm :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

def s4p2310 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3)

def s4p3012 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)

def s4p3021 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1)

def s4p3102 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)

def s4p3120 : S4Perm :=
  Equiv.swap (0 : Fin 4) 3

def s4p3201 : S4Perm :=
  (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2)

def s4p3210 : S4Perm :=
  Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2

theorem s4_perm_exhaustive (σ : S4Perm) :
    σ = s4p0123 ∨
    σ = s4p0132 ∨
    σ = s4p0213 ∨
    σ = s4p0231 ∨
    σ = s4p0312 ∨
    σ = s4p0321 ∨
    σ = s4p1023 ∨
    σ = s4p1032 ∨
    σ = s4p1203 ∨
    σ = s4p1230 ∨
    σ = s4p1302 ∨
    σ = s4p1320 ∨
    σ = s4p2013 ∨
    σ = s4p2031 ∨
    σ = s4p2103 ∨
    σ = s4p2130 ∨
    σ = s4p2301 ∨
    σ = s4p2310 ∨
    σ = s4p3012 ∨
    σ = s4p3021 ∨
    σ = s4p3102 ∨
    σ = s4p3120 ∨
    σ = s4p3201 ∨
    σ = s4p3210 := by
  native_decide +revert

private theorem mem_of_mul_eq {G : Subgroup S4Perm} {a b c : S4Perm}
    (ha : a ∈ G) (hb : b ∈ G) (hab : a * b = c) : c ∈ G := by
  rw [← hab]
  exact G.mul_mem ha hb

private theorem mem_of_inv_eq {G : Subgroup S4Perm} {a b : S4Perm}
    (ha : a ∈ G) (hab : a⁻¹ = b) : b ∈ G := by
  rw [← hab]
  exact G.inv_mem ha

private theorem subgroup_eq_of_mem_iff_finset {G H : Subgroup S4Perm} {S : Finset S4Perm}
    (hH : ∀ σ : S4Perm, σ ∈ H ↔ σ ∈ S)
    (hG : ∀ σ : S4Perm, σ ∈ G ↔ σ ∈ S) : G = H := by
  ext σ
  rw [hG σ, hH σ]

/-! ## Concrete representatives needed for uniform conjugacy transport -/

def S4_C3_padded_list : List S4Perm :=
  [s4p0123, s4p1203, s4p2013]

def S4_C3_padded_set : Finset S4Perm :=
  S4_C3_padded_list.toFinset

def S4_C3_padded_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_C3_padded_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_C3_padded_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_C3_padded_list (by native_decide))

def S4_C4_cyclic_list : List S4Perm :=
  [s4p0123, s4p1230, s4p2301, s4p3012]

def S4_C4_cyclic_set : Finset S4Perm :=
  S4_C4_cyclic_list.toFinset

def S4_C4_cyclic_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_C4_cyclic_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_C4_cyclic_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_C4_cyclic_list (by native_decide))

def S4_S3_padded_list : List S4Perm :=
  [s4p0123, s4p0213, s4p1023, s4p1203, s4p2013, s4p2103]

def S4_S3_padded_set : Finset S4Perm :=
  S4_S3_padded_list.toFinset

def S4_S3_padded_subgroup : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_S3_padded_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_S3_padded_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_S3_padded_list (by native_decide))

theorem S4_C3_padded_subgroup_eq_blockDiag :
    S4_C3_padded_subgroup =
      C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1))) := by
  ext ρ
  change ρ ∈ S4_C3_padded_set ↔
    ρ ∈ C_3_subgroup.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S4_C3_padded_set ↔
    ∃ σ : Equiv.Perm (Fin 3),
      (σ = 1 ∨ σ = C_3_rotation ∨ σ = C_3_rotation ^ 2) ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S4_C3_padded :
    NoNoRepresentable S4_C3_padded_subgroup := by
  rw [S4_C3_padded_subgroup_eq_blockDiag]
  exact NoNoRepresentable_pad C_3_subgroup NoNoRepresentable_C_3

theorem S4_C4_cyclic_subgroup_eq_C4 :
    S4_C4_cyclic_subgroup = C_4_subgroup := by
  ext ρ
  change ρ ∈ S4_C4_cyclic_set ↔
    (ρ = 1 ∨ ρ = C_4_rotation ∨ ρ = C_4_rotation ^ 2 ∨ ρ = C_4_rotation ^ 3)
  native_decide +revert

theorem NoNoRepresentable_S4_C4_cyclic :
    NoNoRepresentable S4_C4_cyclic_subgroup := by
  rw [S4_C4_cyclic_subgroup_eq_C4]
  exact NoNoRepresentable_C_4

theorem S4_S3_padded_subgroup_eq_blockDiag :
    S4_S3_padded_subgroup =
      (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
        (⊥ : Subgroup (Equiv.Perm (Fin 1))) := by
  ext ρ
  change ρ ∈ S4_S3_padded_set ↔
    ρ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).blockDiag
      (⊥ : Subgroup (Equiv.Perm (Fin 1)))
  rw [mem_blockDiag_iff]
  change ρ ∈ S4_S3_padded_set ↔
    ∃ σ : Equiv.Perm (Fin 3), True ∧
      ∃ τ : Equiv.Perm (Fin 1), τ = 1 ∧ ρ = blockDiagPerm σ τ
  native_decide +revert

theorem NoNoRepresentable_S4_S3_padded :
    NoNoRepresentable S4_S3_padded_subgroup := by
  rw [S4_S3_padded_subgroup_eq_blockDiag]
  exact NoNoRepresentable_pad (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    NoNoRepresentable_S_3

/-! ## All thirty subgroup carriers -/

def S4_subgroup_00_list : List S4Perm :=
  [s4p0123]

def S4_subgroup_00_set : Finset S4Perm :=
  S4_subgroup_00_list.toFinset

def S4_subgroup_00 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_00_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_00_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_00_list (by native_decide))

def S4_subgroup_01_list : List S4Perm :=
  [s4p0123, s4p0132]

def S4_subgroup_01_set : Finset S4Perm :=
  S4_subgroup_01_list.toFinset

def S4_subgroup_01 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_01_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_01_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_01_list (by native_decide))

def S4_subgroup_02_list : List S4Perm :=
  [s4p0123, s4p0213]

def S4_subgroup_02_set : Finset S4Perm :=
  S4_subgroup_02_list.toFinset

def S4_subgroup_02 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_02_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_02_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_02_list (by native_decide))

def S4_subgroup_03_list : List S4Perm :=
  [s4p0123, s4p0321]

def S4_subgroup_03_set : Finset S4Perm :=
  S4_subgroup_03_list.toFinset

def S4_subgroup_03 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_03_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_03_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_03_list (by native_decide))

def S4_subgroup_04_list : List S4Perm :=
  [s4p0123, s4p1023]

def S4_subgroup_04_set : Finset S4Perm :=
  S4_subgroup_04_list.toFinset

def S4_subgroup_04 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_04_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_04_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_04_list (by native_decide))

def S4_subgroup_05_list : List S4Perm :=
  [s4p0123, s4p1032]

def S4_subgroup_05_set : Finset S4Perm :=
  S4_subgroup_05_list.toFinset

def S4_subgroup_05 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_05_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_05_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_05_list (by native_decide))

def S4_subgroup_06_list : List S4Perm :=
  [s4p0123, s4p2103]

def S4_subgroup_06_set : Finset S4Perm :=
  S4_subgroup_06_list.toFinset

def S4_subgroup_06 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_06_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_06_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_06_list (by native_decide))

def S4_subgroup_07_list : List S4Perm :=
  [s4p0123, s4p2301]

def S4_subgroup_07_set : Finset S4Perm :=
  S4_subgroup_07_list.toFinset

def S4_subgroup_07 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_07_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_07_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_07_list (by native_decide))

def S4_subgroup_08_list : List S4Perm :=
  [s4p0123, s4p3120]

def S4_subgroup_08_set : Finset S4Perm :=
  S4_subgroup_08_list.toFinset

def S4_subgroup_08 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_08_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_08_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_08_list (by native_decide))

def S4_subgroup_09_list : List S4Perm :=
  [s4p0123, s4p3210]

def S4_subgroup_09_set : Finset S4Perm :=
  S4_subgroup_09_list.toFinset

def S4_subgroup_09 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_09_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_09_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_09_list (by native_decide))

def S4_subgroup_10_list : List S4Perm :=
  [s4p0123, s4p0231, s4p0312]

def S4_subgroup_10_set : Finset S4Perm :=
  S4_subgroup_10_list.toFinset

def S4_subgroup_10 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_10_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_10_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_10_list (by native_decide))

def S4_subgroup_11_list : List S4Perm :=
  [s4p0123, s4p1203, s4p2013]

def S4_subgroup_11_set : Finset S4Perm :=
  S4_subgroup_11_list.toFinset

def S4_subgroup_11 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_11_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_11_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_11_list (by native_decide))

def S4_subgroup_12_list : List S4Perm :=
  [s4p0123, s4p1320, s4p3021]

def S4_subgroup_12_set : Finset S4Perm :=
  S4_subgroup_12_list.toFinset

def S4_subgroup_12 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_12_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_12_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_12_list (by native_decide))

def S4_subgroup_13_list : List S4Perm :=
  [s4p0123, s4p2130, s4p3102]

def S4_subgroup_13_set : Finset S4Perm :=
  S4_subgroup_13_list.toFinset

def S4_subgroup_13 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_13_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_13_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_13_list (by native_decide))

def S4_subgroup_14_list : List S4Perm :=
  [s4p0123, s4p0132, s4p1023, s4p1032]

def S4_subgroup_14_set : Finset S4Perm :=
  S4_subgroup_14_list.toFinset

def S4_subgroup_14 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_14_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_14_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_14_list (by native_decide))

def S4_subgroup_15_list : List S4Perm :=
  [s4p0123, s4p0213, s4p3120, s4p3210]

def S4_subgroup_15_set : Finset S4Perm :=
  S4_subgroup_15_list.toFinset

def S4_subgroup_15 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_15_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_15_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_15_list (by native_decide))

def S4_subgroup_16_list : List S4Perm :=
  [s4p0123, s4p0321, s4p2103, s4p2301]

def S4_subgroup_16_set : Finset S4Perm :=
  S4_subgroup_16_list.toFinset

def S4_subgroup_16 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_16_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_16_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_16_list (by native_decide))

def S4_subgroup_17_list : List S4Perm :=
  [s4p0123, s4p1032, s4p2301, s4p3210]

def S4_subgroup_17_set : Finset S4Perm :=
  S4_subgroup_17_list.toFinset

def S4_subgroup_17 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_17_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_17_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_17_list (by native_decide))

def S4_subgroup_18_list : List S4Perm :=
  [s4p0123, s4p1032, s4p2310, s4p3201]

def S4_subgroup_18_set : Finset S4Perm :=
  S4_subgroup_18_list.toFinset

def S4_subgroup_18 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_18_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_18_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_18_list (by native_decide))

def S4_subgroup_19_list : List S4Perm :=
  [s4p0123, s4p1230, s4p2301, s4p3012]

def S4_subgroup_19_set : Finset S4Perm :=
  S4_subgroup_19_list.toFinset

def S4_subgroup_19 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_19_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_19_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_19_list (by native_decide))

def S4_subgroup_20_list : List S4Perm :=
  [s4p0123, s4p1302, s4p2031, s4p3210]

def S4_subgroup_20_set : Finset S4Perm :=
  S4_subgroup_20_list.toFinset

def S4_subgroup_20 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_20_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_20_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_20_list (by native_decide))

def S4_subgroup_21_list : List S4Perm :=
  [s4p0123, s4p0132, s4p0213, s4p0231, s4p0312, s4p0321]

def S4_subgroup_21_set : Finset S4Perm :=
  S4_subgroup_21_list.toFinset

def S4_subgroup_21 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_21_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_21_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_21_list (by native_decide))

def S4_subgroup_22_list : List S4Perm :=
  [s4p0123, s4p0132, s4p2103, s4p2130, s4p3102, s4p3120]

def S4_subgroup_22_set : Finset S4Perm :=
  S4_subgroup_22_list.toFinset

def S4_subgroup_22 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_22_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_22_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_22_list (by native_decide))

def S4_subgroup_23_list : List S4Perm :=
  [s4p0123, s4p0213, s4p1023, s4p1203, s4p2013, s4p2103]

def S4_subgroup_23_set : Finset S4Perm :=
  S4_subgroup_23_list.toFinset

def S4_subgroup_23 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_23_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_23_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_23_list (by native_decide))

def S4_subgroup_24_list : List S4Perm :=
  [s4p0123, s4p0321, s4p1023, s4p1320, s4p3021, s4p3120]

def S4_subgroup_24_set : Finset S4Perm :=
  S4_subgroup_24_list.toFinset

def S4_subgroup_24 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_24_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_24_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_24_list (by native_decide))

def S4_subgroup_25_list : List S4Perm :=
  [s4p0123, s4p0132, s4p1023, s4p1032, s4p2301, s4p2310, s4p3201, s4p3210]

def S4_subgroup_25_set : Finset S4Perm :=
  S4_subgroup_25_list.toFinset

def S4_subgroup_25 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_25_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_25_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_25_list (by native_decide))

def S4_subgroup_26_list : List S4Perm :=
  [s4p0123, s4p0213, s4p1032, s4p1302, s4p2031, s4p2301, s4p3120, s4p3210]

def S4_subgroup_26_set : Finset S4Perm :=
  S4_subgroup_26_list.toFinset

def S4_subgroup_26 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_26_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_26_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_26_list (by native_decide))

def S4_subgroup_27_list : List S4Perm :=
  [s4p0123, s4p0321, s4p1032, s4p1230, s4p2103, s4p2301, s4p3012, s4p3210]

def S4_subgroup_27_set : Finset S4Perm :=
  S4_subgroup_27_list.toFinset

def S4_subgroup_27 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_27_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_27_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_27_list (by native_decide))

def S4_subgroup_28_list : List S4Perm :=
  [s4p0123, s4p0231, s4p0312, s4p1032, s4p1203, s4p1320, s4p2013, s4p2130, s4p2301, s4p3021, s4p3102, s4p3210]

def S4_subgroup_28_set : Finset S4Perm :=
  S4_subgroup_28_list.toFinset

def S4_subgroup_28 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_28_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_28_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_28_list (by native_decide))

def S4_subgroup_29_list : List S4Perm :=
  [s4p0123, s4p0132, s4p0213, s4p0231, s4p0312, s4p0321, s4p1023, s4p1032, s4p1203, s4p1230, s4p1302, s4p1320, s4p2013, s4p2031, s4p2103, s4p2130, s4p2301, s4p2310, s4p3012, s4p3021, s4p3102, s4p3120, s4p3201, s4p3210]

def S4_subgroup_29_set : Finset S4Perm :=
  S4_subgroup_29_list.toFinset

def S4_subgroup_29 : Subgroup S4Perm :=
  concreteSubgroupOfFinset S4_subgroup_29_set
    (by native_decide)
    (concrete_mul_mem_of_list_audit S4_subgroup_29_list (by native_decide))
    (concrete_inv_mem_of_list_audit S4_subgroup_29_list (by native_decide))

theorem S4_subgroup_00_eq_bot : S4_subgroup_00 = (⊥ : Subgroup S4Perm) := by
  ext ρ
  change ρ ∈ S4_subgroup_00_set ↔ ρ = 1
  native_decide +revert

theorem S4_subgroup_28_eq_A4 : S4_subgroup_28 = S4_A4_subgroup := by
  ext ρ
  change ρ ∈ S4_subgroup_28_set ↔ ρ ∈ S4_A4_set
  native_decide +revert

theorem S4_subgroup_29_eq_top : S4_subgroup_29 = (⊤ : Subgroup S4Perm) := by
  ext ρ
  change ρ ∈ S4_subgroup_29_set ↔ True
  native_decide +revert

/-! ## Dispatch each subgroup to its conjugacy representative -/

theorem S4_subgroup_01_eq_conjugate_C2t :
    S4_subgroup_01 = S4_C2_transposition_subgroup.map
      ((MulAut.conj ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_01_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)⁻¹ * x * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_01 :
    NoNoRepresentable S4_subgroup_01 :=
  (S4_subgroup_01_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_02_eq_conjugate_C2t :
    S4_subgroup_02 = S4_C2_transposition_subgroup.map
      ((MulAut.conj (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_02_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹ * x * ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_02 :
    NoNoRepresentable S4_subgroup_02 :=
  (S4_subgroup_02_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_03_eq_conjugate_C2t :
    S4_subgroup_03 = S4_C2_transposition_subgroup.map
      ((MulAut.conj (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_03_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1))⁻¹ * x * ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_03 :
    NoNoRepresentable S4_subgroup_03 :=
  (S4_subgroup_03_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 1)) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_04_eq_conjugate_C2t :
    S4_subgroup_04 = S4_C2_transposition_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_04_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_04 :
    NoNoRepresentable S4_subgroup_04 :=
  (S4_subgroup_04_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup (1) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_05_eq_conjugate_C2d :
    S4_subgroup_05 = S4_C2_doubleTransposition_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_05_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_doubleTransposition_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_05 :
    NoNoRepresentable S4_subgroup_05 :=
  (S4_subgroup_05_eq_conjugate_C2d).symm ▸ NoNoRepresentable_conjugate S4_C2_doubleTransposition_subgroup (1) NoNoRepresentable_S4_C2_doubleTransposition

theorem S4_subgroup_06_eq_conjugate_C2t :
    S4_subgroup_06 = S4_C2_transposition_subgroup.map
      ((MulAut.conj ((Equiv.swap (1 : Fin 4) 2)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_06_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ (Equiv.swap (1 : Fin 4) 2)⁻¹ * x * (Equiv.swap (1 : Fin 4) 2) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_06 :
    NoNoRepresentable S4_subgroup_06 :=
  (S4_subgroup_06_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup (Equiv.swap (1 : Fin 4) 2) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_07_eq_conjugate_C2d :
    S4_subgroup_07 = S4_C2_doubleTransposition_subgroup.map
      ((MulAut.conj ((Equiv.swap (1 : Fin 4) 2)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_07_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_doubleTransposition_set ∧ (Equiv.swap (1 : Fin 4) 2)⁻¹ * x * (Equiv.swap (1 : Fin 4) 2) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_07 :
    NoNoRepresentable S4_subgroup_07 :=
  (S4_subgroup_07_eq_conjugate_C2d).symm ▸ NoNoRepresentable_conjugate S4_C2_doubleTransposition_subgroup (Equiv.swap (1 : Fin 4) 2) NoNoRepresentable_S4_C2_doubleTransposition

theorem S4_subgroup_08_eq_conjugate_C2t :
    S4_subgroup_08 = S4_C2_transposition_subgroup.map
      ((MulAut.conj (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_08_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_transposition_set ∧ ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹ * x * ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_08 :
    NoNoRepresentable S4_subgroup_08 :=
  (S4_subgroup_08_eq_conjugate_C2t).symm ▸ NoNoRepresentable_conjugate S4_C2_transposition_subgroup ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) NoNoRepresentable_S4_C2_transposition

theorem S4_subgroup_09_eq_conjugate_C2d :
    S4_subgroup_09 = S4_C2_doubleTransposition_subgroup.map
      ((MulAut.conj (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_09_set ↔
    ∃ x : S4Perm, x ∈ S4_C2_doubleTransposition_set ∧ ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹ * x * ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_09 :
    NoNoRepresentable S4_subgroup_09 :=
  (S4_subgroup_09_eq_conjugate_C2d).symm ▸ NoNoRepresentable_conjugate S4_C2_doubleTransposition_subgroup ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) NoNoRepresentable_S4_C2_doubleTransposition

theorem S4_subgroup_10_eq_conjugate_C3 :
    S4_subgroup_10 = S4_C3_padded_subgroup.map
      ((MulAut.conj (((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_10_set ↔
    ∃ x : S4Perm, x ∈ S4_C3_padded_set ∧ ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹ * x * ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_10 :
    NoNoRepresentable S4_subgroup_10 :=
  (S4_subgroup_10_eq_conjugate_C3).symm ▸ NoNoRepresentable_conjugate S4_C3_padded_subgroup ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) NoNoRepresentable_S4_C3_padded

theorem S4_subgroup_11_eq_conjugate_C3 :
    S4_subgroup_11 = S4_C3_padded_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_11_set ↔
    ∃ x : S4Perm, x ∈ S4_C3_padded_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_11 :
    NoNoRepresentable S4_subgroup_11 :=
  (S4_subgroup_11_eq_conjugate_C3).symm ▸ NoNoRepresentable_conjugate S4_C3_padded_subgroup (1) NoNoRepresentable_S4_C3_padded

theorem S4_subgroup_12_eq_conjugate_C3 :
    S4_subgroup_12 = S4_C3_padded_subgroup.map
      ((MulAut.conj ((Equiv.swap (2 : Fin 4) 3)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_12_set ↔
    ∃ x : S4Perm, x ∈ S4_C3_padded_set ∧ (Equiv.swap (2 : Fin 4) 3)⁻¹ * x * (Equiv.swap (2 : Fin 4) 3) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_12 :
    NoNoRepresentable S4_subgroup_12 :=
  (S4_subgroup_12_eq_conjugate_C3).symm ▸ NoNoRepresentable_conjugate S4_C3_padded_subgroup (Equiv.swap (2 : Fin 4) 3) NoNoRepresentable_S4_C3_padded

theorem S4_subgroup_13_eq_conjugate_C3 :
    S4_subgroup_13 = S4_C3_padded_subgroup.map
      ((MulAut.conj (((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_13_set ↔
    ∃ x : S4Perm, x ∈ S4_C3_padded_set ∧ ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2))⁻¹ * x * ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_13 :
    NoNoRepresentable S4_subgroup_13 :=
  (S4_subgroup_13_eq_conjugate_C3).symm ▸ NoNoRepresentable_conjugate S4_C3_padded_subgroup ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)) NoNoRepresentable_S4_C3_padded

theorem S4_subgroup_14_eq_conjugate_V4p :
    S4_subgroup_14 = S4_V4_product_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_14_set ↔
    ∃ x : S4Perm, x ∈ S4_V4_product_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_14 :
    NoNoRepresentable S4_subgroup_14 :=
  (S4_subgroup_14_eq_conjugate_V4p).symm ▸ NoNoRepresentable_conjugate S4_V4_product_subgroup (1) NoNoRepresentable_S4_V4_product

theorem S4_subgroup_15_eq_conjugate_V4p :
    S4_subgroup_15 = S4_V4_product_subgroup.map
      ((MulAut.conj (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_15_set ↔
    ∃ x : S4Perm, x ∈ S4_V4_product_set ∧ ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3))⁻¹ * x * ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_15 :
    NoNoRepresentable S4_subgroup_15 :=
  (S4_subgroup_15_eq_conjugate_V4p).symm ▸ NoNoRepresentable_conjugate S4_V4_product_subgroup ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)) NoNoRepresentable_S4_V4_product

theorem S4_subgroup_16_eq_conjugate_V4p :
    S4_subgroup_16 = S4_V4_product_subgroup.map
      ((MulAut.conj ((Equiv.swap (1 : Fin 4) 2)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_16_set ↔
    ∃ x : S4Perm, x ∈ S4_V4_product_set ∧ (Equiv.swap (1 : Fin 4) 2)⁻¹ * x * (Equiv.swap (1 : Fin 4) 2) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_16 :
    NoNoRepresentable S4_subgroup_16 :=
  (S4_subgroup_16_eq_conjugate_V4p).symm ▸ NoNoRepresentable_conjugate S4_V4_product_subgroup (Equiv.swap (1 : Fin 4) 2) NoNoRepresentable_S4_V4_product

theorem S4_subgroup_17_eq_conjugate_V4n :
    S4_subgroup_17 = S4_V4_normal_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_17_set ↔
    ∃ x : S4Perm, x ∈ S4_V4_normal_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_17 :
    NoNoRepresentable S4_subgroup_17 :=
  (S4_subgroup_17_eq_conjugate_V4n).symm ▸ NoNoRepresentable_conjugate S4_V4_normal_subgroup (1) NoNoRepresentable_S4_V4_normal

theorem S4_subgroup_18_eq_conjugate_C4 :
    S4_subgroup_18 = S4_C4_cyclic_subgroup.map
      ((MulAut.conj ((Equiv.swap (1 : Fin 4) 2)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_18_set ↔
    ∃ x : S4Perm, x ∈ S4_C4_cyclic_set ∧ (Equiv.swap (1 : Fin 4) 2)⁻¹ * x * (Equiv.swap (1 : Fin 4) 2) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_18 :
    NoNoRepresentable S4_subgroup_18 :=
  (S4_subgroup_18_eq_conjugate_C4).symm ▸ NoNoRepresentable_conjugate S4_C4_cyclic_subgroup (Equiv.swap (1 : Fin 4) 2) NoNoRepresentable_S4_C4_cyclic

theorem S4_subgroup_19_eq_conjugate_C4 :
    S4_subgroup_19 = S4_C4_cyclic_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_19_set ↔
    ∃ x : S4Perm, x ∈ S4_C4_cyclic_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_19 :
    NoNoRepresentable S4_subgroup_19 :=
  (S4_subgroup_19_eq_conjugate_C4).symm ▸ NoNoRepresentable_conjugate S4_C4_cyclic_subgroup (1) NoNoRepresentable_S4_C4_cyclic

theorem S4_subgroup_20_eq_conjugate_C4 :
    S4_subgroup_20 = S4_C4_cyclic_subgroup.map
      ((MulAut.conj ((Equiv.swap (2 : Fin 4) 3)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_20_set ↔
    ∃ x : S4Perm, x ∈ S4_C4_cyclic_set ∧ (Equiv.swap (2 : Fin 4) 3)⁻¹ * x * (Equiv.swap (2 : Fin 4) 3) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_20 :
    NoNoRepresentable S4_subgroup_20 :=
  (S4_subgroup_20_eq_conjugate_C4).symm ▸ NoNoRepresentable_conjugate S4_C4_cyclic_subgroup (Equiv.swap (2 : Fin 4) 3) NoNoRepresentable_S4_C4_cyclic

theorem S4_subgroup_21_eq_conjugate_S3 :
    S4_subgroup_21 = S4_S3_padded_subgroup.map
      ((MulAut.conj (((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_21_set ↔
    ∃ x : S4Perm, x ∈ S4_S3_padded_set ∧ ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1))⁻¹ * x * ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_21 :
    NoNoRepresentable S4_subgroup_21 :=
  (S4_subgroup_21_eq_conjugate_S3).symm ▸ NoNoRepresentable_conjugate S4_S3_padded_subgroup ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 1)) NoNoRepresentable_S4_S3_padded

theorem S4_subgroup_22_eq_conjugate_S3 :
    S4_subgroup_22 = S4_S3_padded_subgroup.map
      ((MulAut.conj (((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2))⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_22_set ↔
    ∃ x : S4Perm, x ∈ S4_S3_padded_set ∧ ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2))⁻¹ * x * ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_22 :
    NoNoRepresentable S4_subgroup_22 :=
  (S4_subgroup_22_eq_conjugate_S3).symm ▸ NoNoRepresentable_conjugate S4_S3_padded_subgroup ((Equiv.swap (1 : Fin 4) 3 * Equiv.swap (3 : Fin 4) 2)) NoNoRepresentable_S4_S3_padded

theorem S4_subgroup_23_eq_conjugate_S3 :
    S4_subgroup_23 = S4_S3_padded_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_23_set ↔
    ∃ x : S4Perm, x ∈ S4_S3_padded_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_23 :
    NoNoRepresentable S4_subgroup_23 :=
  (S4_subgroup_23_eq_conjugate_S3).symm ▸ NoNoRepresentable_conjugate S4_S3_padded_subgroup (1) NoNoRepresentable_S4_S3_padded

theorem S4_subgroup_24_eq_conjugate_S3 :
    S4_subgroup_24 = S4_S3_padded_subgroup.map
      ((MulAut.conj ((Equiv.swap (2 : Fin 4) 3)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_24_set ↔
    ∃ x : S4Perm, x ∈ S4_S3_padded_set ∧ (Equiv.swap (2 : Fin 4) 3)⁻¹ * x * (Equiv.swap (2 : Fin 4) 3) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_24 :
    NoNoRepresentable S4_subgroup_24 :=
  (S4_subgroup_24_eq_conjugate_S3).symm ▸ NoNoRepresentable_conjugate S4_S3_padded_subgroup (Equiv.swap (2 : Fin 4) 3) NoNoRepresentable_S4_S3_padded

theorem S4_subgroup_25_eq_conjugate_D4 :
    S4_subgroup_25 = D_4_subgroup.map
      ((MulAut.conj ((Equiv.swap (1 : Fin 4) 2)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_25_set ↔
    ∃ x : S4Perm, x ∈ D_4_set ∧ (Equiv.swap (1 : Fin 4) 2)⁻¹ * x * (Equiv.swap (1 : Fin 4) 2) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_25 :
    NoNoRepresentable S4_subgroup_25 :=
  (S4_subgroup_25_eq_conjugate_D4).symm ▸ NoNoRepresentable_conjugate D_4_subgroup (Equiv.swap (1 : Fin 4) 2) NoNoRepresentable_D_4

theorem S4_subgroup_26_eq_conjugate_D4 :
    S4_subgroup_26 = D_4_subgroup.map
      ((MulAut.conj ((Equiv.swap (2 : Fin 4) 3)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_26_set ↔
    ∃ x : S4Perm, x ∈ D_4_set ∧ (Equiv.swap (2 : Fin 4) 3)⁻¹ * x * (Equiv.swap (2 : Fin 4) 3) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_26 :
    NoNoRepresentable S4_subgroup_26 :=
  (S4_subgroup_26_eq_conjugate_D4).symm ▸ NoNoRepresentable_conjugate D_4_subgroup (Equiv.swap (2 : Fin 4) 3) NoNoRepresentable_D_4

theorem S4_subgroup_27_eq_conjugate_D4 :
    S4_subgroup_27 = D_4_subgroup.map
      ((MulAut.conj ((1)⁻¹) : MulAut S4Perm) : S4Perm →* S4Perm) := by
  ext ρ
  rw [Subgroup.mem_map]
  change ρ ∈ S4_subgroup_27_set ↔
    ∃ x : S4Perm, x ∈ D_4_set ∧ (1)⁻¹ * x * (1) = ρ
  native_decide +revert

theorem NoNoRepresentable_S4_subgroup_27 :
    NoNoRepresentable S4_subgroup_27 :=
  (S4_subgroup_27_eq_conjugate_D4).symm ▸ NoNoRepresentable_conjugate D_4_subgroup (1) NoNoRepresentable_D_4

theorem not_representable_S4_subgroup_28 : ¬ Representable S4_subgroup_28 := by
  rw [S4_subgroup_28_eq_A4]
  exact not_representable_S4_A4

theorem NoNoRepresentable_S4_subgroup_29 : NoNoRepresentable S4_subgroup_29 := by
  rw [S4_subgroup_29_eq_top]
  exact NoNoRepresentable_S_4

/-! ## Exhaustive subgroup classifier -/

theorem s4_subgroup_classification (G : Subgroup S4Perm) :
    G = S4_subgroup_00 ∨
    G = S4_subgroup_01 ∨
    G = S4_subgroup_02 ∨
    G = S4_subgroup_03 ∨
    G = S4_subgroup_04 ∨
    G = S4_subgroup_05 ∨
    G = S4_subgroup_06 ∨
    G = S4_subgroup_07 ∨
    G = S4_subgroup_08 ∨
    G = S4_subgroup_09 ∨
    G = S4_subgroup_10 ∨
    G = S4_subgroup_11 ∨
    G = S4_subgroup_12 ∨
    G = S4_subgroup_13 ∨
    G = S4_subgroup_14 ∨
    G = S4_subgroup_15 ∨
    G = S4_subgroup_16 ∨
    G = S4_subgroup_17 ∨
    G = S4_subgroup_18 ∨
    G = S4_subgroup_19 ∨
    G = S4_subgroup_20 ∨
    G = S4_subgroup_21 ∨
    G = S4_subgroup_22 ∨
    G = S4_subgroup_23 ∨
    G = S4_subgroup_24 ∨
    G = S4_subgroup_25 ∨
    G = S4_subgroup_26 ∨
    G = S4_subgroup_27 ∨
    G = S4_subgroup_28 ∨
    G = S4_subgroup_29 := by
  have hmem0123 : s4p0123 ∈ G := by
    change (1 : S4Perm) ∈ G
    exact G.one_mem
  by_cases hcase1230 : s4p1230 ∈ G
  · have hmem1230 : s4p1230 ∈ G := hcase1230
    have hmem3012 : s4p3012 ∈ G :=
      mem_of_inv_eq hmem1230 (by native_decide)
    have hmem2301 : s4p2301 ∈ G :=
      mem_of_mul_eq hmem1230 hmem1230 (by native_decide)
    by_cases hcase0132 : s4p0132 ∈ G
    · have hmem0132 : s4p0132 ∈ G := hcase0132
      have hmem2310 : s4p2310 ∈ G :=
        mem_of_mul_eq hmem2301 hmem0132 (by native_decide)
      have hmem3021 : s4p3021 ∈ G :=
        mem_of_mul_eq hmem3012 hmem0132 (by native_decide)
      have hmem3201 : s4p3201 ∈ G :=
        mem_of_mul_eq hmem0132 hmem2301 (by native_decide)
      have hmem2013 : s4p2013 ∈ G :=
        mem_of_mul_eq hmem0132 hmem3012 (by native_decide)
      have hmem1320 : s4p1320 ∈ G :=
        mem_of_mul_eq hmem0132 hmem1230 (by native_decide)
      have hmem1203 : s4p1203 ∈ G :=
        mem_of_mul_eq hmem1230 hmem0132 (by native_decide)
      have hmem2130 : s4p2130 ∈ G :=
        mem_of_mul_eq hmem3021 hmem2301 (by native_decide)
      have hmem1302 : s4p1302 ∈ G :=
        mem_of_mul_eq hmem3021 hmem3012 (by native_decide)
      have hmem2103 : s4p2103 ∈ G :=
        mem_of_mul_eq hmem3021 hmem2310 (by native_decide)
      have hmem0231 : s4p0231 ∈ G :=
        mem_of_mul_eq hmem3021 hmem1203 (by native_decide)
      have hmem0213 : s4p0213 ∈ G :=
        mem_of_mul_eq hmem3021 hmem1230 (by native_decide)
      have hmem3102 : s4p3102 ∈ G :=
        mem_of_mul_eq hmem2301 hmem1320 (by native_decide)
      have hmem1023 : s4p1023 ∈ G :=
        mem_of_mul_eq hmem2301 hmem3201 (by native_decide)
      have hmem1032 : s4p1032 ∈ G :=
        mem_of_mul_eq hmem2310 hmem2310 (by native_decide)
      have hmem3120 : s4p3120 ∈ G :=
        mem_of_mul_eq hmem2310 hmem1203 (by native_decide)
      have hmem2031 : s4p2031 ∈ G :=
        mem_of_mul_eq hmem0132 hmem3021 (by native_decide)
      have hmem3210 : s4p3210 ∈ G :=
        mem_of_mul_eq hmem0132 hmem2310 (by native_decide)
      have hmem0321 : s4p0321 ∈ G :=
        mem_of_mul_eq hmem3201 hmem2013 (by native_decide)
      have hmem0312 : s4p0312 ∈ G :=
        mem_of_mul_eq hmem1203 hmem2301 (by native_decide)
      iterate 29 right
      exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_29) (S := S4_subgroup_29_set)
        (by intro σ; rfl)
        (by
          intro σ
          rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact iff_of_true hmem0123 (by native_decide)
          · exact iff_of_true hmem0132 (by native_decide)
          · exact iff_of_true hmem0213 (by native_decide)
          · exact iff_of_true hmem0231 (by native_decide)
          · exact iff_of_true hmem0312 (by native_decide)
          · exact iff_of_true hmem0321 (by native_decide)
          · exact iff_of_true hmem1023 (by native_decide)
          · exact iff_of_true hmem1032 (by native_decide)
          · exact iff_of_true hmem1203 (by native_decide)
          · exact iff_of_true hmem1230 (by native_decide)
          · exact iff_of_true hmem1302 (by native_decide)
          · exact iff_of_true hmem1320 (by native_decide)
          · exact iff_of_true hmem2013 (by native_decide)
          · exact iff_of_true hmem2031 (by native_decide)
          · exact iff_of_true hmem2103 (by native_decide)
          · exact iff_of_true hmem2130 (by native_decide)
          · exact iff_of_true hmem2301 (by native_decide)
          · exact iff_of_true hmem2310 (by native_decide)
          · exact iff_of_true hmem3012 (by native_decide)
          · exact iff_of_true hmem3021 (by native_decide)
          · exact iff_of_true hmem3102 (by native_decide)
          · exact iff_of_true hmem3120 (by native_decide)
          · exact iff_of_true hmem3201 (by native_decide)
          · exact iff_of_true hmem3210 (by native_decide)
        )
    · have hnot0132 : s4p0132 ∉ G := hcase0132
      by_cases hcase0213 : s4p0213 ∈ G
      · have hmem0213 : s4p0213 ∈ G := hcase0213
        have hmem1302 : s4p1302 ∈ G :=
          mem_of_mul_eq hmem0213 hmem2301 (by native_decide)
        have hmem3021 : s4p3021 ∈ G :=
          mem_of_mul_eq hmem0213 hmem3012 (by native_decide)
        have hmem2130 : s4p2130 ∈ G :=
          mem_of_mul_eq hmem0213 hmem1230 (by native_decide)
        have hmem2031 : s4p2031 ∈ G :=
          mem_of_mul_eq hmem2301 hmem0213 (by native_decide)
        have hmem3102 : s4p3102 ∈ G :=
          mem_of_mul_eq hmem3012 hmem0213 (by native_decide)
        have hmem1320 : s4p1320 ∈ G :=
          mem_of_mul_eq hmem1230 hmem0213 (by native_decide)
        have hmem3201 : s4p3201 ∈ G :=
          mem_of_mul_eq hmem0213 hmem3102 (by native_decide)
        have hmem1032 : s4p1032 ∈ G :=
          mem_of_mul_eq hmem0213 hmem2031 (by native_decide)
        have hmem2310 : s4p2310 ∈ G :=
          mem_of_mul_eq hmem0213 hmem1320 (by native_decide)
        have hmem0231 : s4p0231 ∈ G :=
          mem_of_mul_eq hmem3102 hmem2301 (by native_decide)
        have hmem0321 : s4p0321 ∈ G :=
          mem_of_mul_eq hmem3102 hmem2031 (by native_decide)
        have hmem1203 : s4p1203 ∈ G :=
          mem_of_mul_eq hmem3102 hmem1320 (by native_decide)
        have hmem1023 : s4p1023 ∈ G :=
          mem_of_mul_eq hmem3102 hmem1230 (by native_decide)
        have hmem0132 : s4p0132 ∈ G :=
          mem_of_mul_eq hmem3021 hmem1302 (by native_decide)
        exact False.elim (hnot0132 hmem0132)
      · have hnot0213 : s4p0213 ∉ G := hcase0213
        by_cases hcase0231 : s4p0231 ∈ G
        · have hmem0231 : s4p0231 ∈ G := hcase0231
          have hmem0312 : s4p0312 ∈ G :=
            mem_of_inv_eq hmem0231 (by native_decide)
          have hmem2130 : s4p2130 ∈ G :=
            mem_of_mul_eq hmem2301 hmem0312 (by native_decide)
          have hmem2013 : s4p2013 ∈ G :=
            mem_of_mul_eq hmem2301 hmem0231 (by native_decide)
          have hmem1203 : s4p1203 ∈ G :=
            mem_of_mul_eq hmem0312 hmem2301 (by native_decide)
          have hmem2031 : s4p2031 ∈ G :=
            mem_of_mul_eq hmem0312 hmem3012 (by native_decide)
          have hmem3120 : s4p3120 ∈ G :=
            mem_of_mul_eq hmem0312 hmem1230 (by native_decide)
          have hmem3201 : s4p3201 ∈ G :=
            mem_of_mul_eq hmem3012 hmem0312 (by native_decide)
          have hmem3102 : s4p3102 ∈ G :=
            mem_of_mul_eq hmem0231 hmem2301 (by native_decide)
          have hmem1023 : s4p1023 ∈ G :=
            mem_of_mul_eq hmem0231 hmem3012 (by native_decide)
          have hmem2310 : s4p2310 ∈ G :=
            mem_of_mul_eq hmem0231 hmem1230 (by native_decide)
          have hmem1302 : s4p1302 ∈ G :=
            mem_of_mul_eq hmem1230 hmem0231 (by native_decide)
          have hmem0321 : s4p0321 ∈ G :=
            mem_of_mul_eq hmem3102 hmem2031 (by native_decide)
          have hmem3210 : s4p3210 ∈ G :=
            mem_of_mul_eq hmem3102 hmem0312 (by native_decide)
          have hmem3021 : s4p3021 ∈ G :=
            mem_of_mul_eq hmem3102 hmem0231 (by native_decide)
          have hmem2103 : s4p2103 ∈ G :=
            mem_of_mul_eq hmem3102 hmem3120 (by native_decide)
          have hmem0213 : s4p0213 ∈ G :=
            mem_of_mul_eq hmem3102 hmem2310 (by native_decide)
          exact False.elim (hnot0213 hmem0213)
        · have hnot0231 : s4p0231 ∉ G := hcase0231
          by_cases hcase0312 : s4p0312 ∈ G
          · have hmem0312 : s4p0312 ∈ G := hcase0312
            have hmem0231 : s4p0231 ∈ G :=
              mem_of_inv_eq hmem0312 (by native_decide)
            exact False.elim (hnot0231 hmem0231)
          · have hnot0312 : s4p0312 ∉ G := hcase0312
            by_cases hcase1023 : s4p1023 ∈ G
            · have hmem1023 : s4p1023 ∈ G := hcase1023
              have hmem3201 : s4p3201 ∈ G :=
                mem_of_mul_eq hmem2301 hmem1023 (by native_decide)
              have hmem0312 : s4p0312 ∈ G :=
                mem_of_mul_eq hmem3012 hmem1023 (by native_decide)
              exact False.elim (hnot0312 hmem0312)
            · have hnot1023 : s4p1023 ∉ G := hcase1023
              by_cases hcase1203 : s4p1203 ∈ G
              · have hmem1203 : s4p1203 ∈ G := hcase1203
                have hmem2013 : s4p2013 ∈ G :=
                  mem_of_inv_eq hmem1203 (by native_decide)
                have hmem3021 : s4p3021 ∈ G :=
                  mem_of_mul_eq hmem2301 hmem1203 (by native_decide)
                have hmem0231 : s4p0231 ∈ G :=
                  mem_of_mul_eq hmem2301 hmem2013 (by native_decide)
                exact False.elim (hnot0231 hmem0231)
              · have hnot1203 : s4p1203 ∉ G := hcase1203
                by_cases hcase1302 : s4p1302 ∈ G
                · have hmem1302 : s4p1302 ∈ G := hcase1302
                  have hmem2031 : s4p2031 ∈ G :=
                    mem_of_inv_eq hmem1302 (by native_decide)
                  have hmem0213 : s4p0213 ∈ G :=
                    mem_of_mul_eq hmem2301 hmem2031 (by native_decide)
                  exact False.elim (hnot0213 hmem0213)
                · have hnot1302 : s4p1302 ∉ G := hcase1302
                  by_cases hcase1320 : s4p1320 ∈ G
                  · have hmem1320 : s4p1320 ∈ G := hcase1320
                    have hmem3021 : s4p3021 ∈ G :=
                      mem_of_inv_eq hmem1320 (by native_decide)
                    have hmem2130 : s4p2130 ∈ G :=
                      mem_of_mul_eq hmem3021 hmem2301 (by native_decide)
                    have hmem1302 : s4p1302 ∈ G :=
                      mem_of_mul_eq hmem3021 hmem3012 (by native_decide)
                    exact False.elim (hnot1302 hmem1302)
                  · have hnot1320 : s4p1320 ∉ G := hcase1320
                    by_cases hcase2013 : s4p2013 ∈ G
                    · have hmem2013 : s4p2013 ∈ G := hcase2013
                      have hmem1203 : s4p1203 ∈ G :=
                        mem_of_inv_eq hmem2013 (by native_decide)
                      exact False.elim (hnot1203 hmem1203)
                    · have hnot2013 : s4p2013 ∉ G := hcase2013
                      by_cases hcase2031 : s4p2031 ∈ G
                      · have hmem2031 : s4p2031 ∈ G := hcase2031
                        have hmem1302 : s4p1302 ∈ G :=
                          mem_of_inv_eq hmem2031 (by native_decide)
                        exact False.elim (hnot1302 hmem1302)
                      · have hnot2031 : s4p2031 ∉ G := hcase2031
                        by_cases hcase2130 : s4p2130 ∈ G
                        · have hmem2130 : s4p2130 ∈ G := hcase2130
                          have hmem3102 : s4p3102 ∈ G :=
                            mem_of_inv_eq hmem2130 (by native_decide)
                          have hmem0231 : s4p0231 ∈ G :=
                            mem_of_mul_eq hmem3102 hmem2301 (by native_decide)
                          exact False.elim (hnot0231 hmem0231)
                        · have hnot2130 : s4p2130 ∉ G := hcase2130
                          by_cases hcase2310 : s4p2310 ∈ G
                          · have hmem2310 : s4p2310 ∈ G := hcase2310
                            have hmem3201 : s4p3201 ∈ G :=
                              mem_of_inv_eq hmem2310 (by native_decide)
                            have hmem0132 : s4p0132 ∈ G :=
                              mem_of_mul_eq hmem2301 hmem2310 (by native_decide)
                            exact False.elim (hnot0132 hmem0132)
                          · have hnot2310 : s4p2310 ∉ G := hcase2310
                            by_cases hcase3021 : s4p3021 ∈ G
                            · have hmem3021 : s4p3021 ∈ G := hcase3021
                              have hmem1320 : s4p1320 ∈ G :=
                                mem_of_inv_eq hmem3021 (by native_decide)
                              exact False.elim (hnot1320 hmem1320)
                            · have hnot3021 : s4p3021 ∉ G := hcase3021
                              by_cases hcase3102 : s4p3102 ∈ G
                              · have hmem3102 : s4p3102 ∈ G := hcase3102
                                have hmem2130 : s4p2130 ∈ G :=
                                  mem_of_inv_eq hmem3102 (by native_decide)
                                exact False.elim (hnot2130 hmem2130)
                              · have hnot3102 : s4p3102 ∉ G := hcase3102
                                by_cases hcase3120 : s4p3120 ∈ G
                                · have hmem3120 : s4p3120 ∈ G := hcase3120
                                  have hmem1302 : s4p1302 ∈ G :=
                                    mem_of_mul_eq hmem2301 hmem3120 (by native_decide)
                                  exact False.elim (hnot1302 hmem1302)
                                · have hnot3120 : s4p3120 ∉ G := hcase3120
                                  by_cases hcase3201 : s4p3201 ∈ G
                                  · have hmem3201 : s4p3201 ∈ G := hcase3201
                                    have hmem2310 : s4p2310 ∈ G :=
                                      mem_of_inv_eq hmem3201 (by native_decide)
                                    exact False.elim (hnot2310 hmem2310)
                                  · have hnot3201 : s4p3201 ∉ G := hcase3201
                                    by_cases hcase0321 : s4p0321 ∈ G
                                    · have hmem0321 : s4p0321 ∈ G := hcase0321
                                      have hmem2103 : s4p2103 ∈ G :=
                                        mem_of_mul_eq hmem2301 hmem0321 (by native_decide)
                                      have hmem3210 : s4p3210 ∈ G :=
                                        mem_of_mul_eq hmem3012 hmem0321 (by native_decide)
                                      have hmem1032 : s4p1032 ∈ G :=
                                        mem_of_mul_eq hmem1230 hmem0321 (by native_decide)
                                      iterate 27 right
                                      left
                                      exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_27) (S := S4_subgroup_27_set)
                                        (by intro σ; rfl)
                                        (by
                                          intro σ
                                          rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          · exact iff_of_true hmem0123 (by native_decide)
                                          · exact iff_of_false hnot0132 (by native_decide)
                                          · exact iff_of_false hnot0213 (by native_decide)
                                          · exact iff_of_false hnot0231 (by native_decide)
                                          · exact iff_of_false hnot0312 (by native_decide)
                                          · exact iff_of_true hmem0321 (by native_decide)
                                          · exact iff_of_false hnot1023 (by native_decide)
                                          · exact iff_of_true hmem1032 (by native_decide)
                                          · exact iff_of_false hnot1203 (by native_decide)
                                          · exact iff_of_true hmem1230 (by native_decide)
                                          · exact iff_of_false hnot1302 (by native_decide)
                                          · exact iff_of_false hnot1320 (by native_decide)
                                          · exact iff_of_false hnot2013 (by native_decide)
                                          · exact iff_of_false hnot2031 (by native_decide)
                                          · exact iff_of_true hmem2103 (by native_decide)
                                          · exact iff_of_false hnot2130 (by native_decide)
                                          · exact iff_of_true hmem2301 (by native_decide)
                                          · exact iff_of_false hnot2310 (by native_decide)
                                          · exact iff_of_true hmem3012 (by native_decide)
                                          · exact iff_of_false hnot3021 (by native_decide)
                                          · exact iff_of_false hnot3102 (by native_decide)
                                          · exact iff_of_false hnot3120 (by native_decide)
                                          · exact iff_of_false hnot3201 (by native_decide)
                                          · exact iff_of_true hmem3210 (by native_decide)
                                        )
                                    · have hnot0321 : s4p0321 ∉ G := hcase0321
                                      by_cases hcase1032 : s4p1032 ∈ G
                                      · have hmem1032 : s4p1032 ∈ G := hcase1032
                                        have hmem3210 : s4p3210 ∈ G :=
                                          mem_of_mul_eq hmem2301 hmem1032 (by native_decide)
                                        have hmem0321 : s4p0321 ∈ G :=
                                          mem_of_mul_eq hmem3012 hmem1032 (by native_decide)
                                        exact False.elim (hnot0321 hmem0321)
                                      · have hnot1032 : s4p1032 ∉ G := hcase1032
                                        by_cases hcase2103 : s4p2103 ∈ G
                                        · have hmem2103 : s4p2103 ∈ G := hcase2103
                                          have hmem0321 : s4p0321 ∈ G :=
                                            mem_of_mul_eq hmem2301 hmem2103 (by native_decide)
                                          exact False.elim (hnot0321 hmem0321)
                                        · have hnot2103 : s4p2103 ∉ G := hcase2103
                                          by_cases hcase3210 : s4p3210 ∈ G
                                          · have hmem3210 : s4p3210 ∈ G := hcase3210
                                            have hmem1032 : s4p1032 ∈ G :=
                                              mem_of_mul_eq hmem3210 hmem2301 (by native_decide)
                                            exact False.elim (hnot1032 hmem1032)
                                          · have hnot3210 : s4p3210 ∉ G := hcase3210
                                            iterate 19 right
                                            left
                                            exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_19) (S := S4_subgroup_19_set)
                                              (by intro σ; rfl)
                                              (by
                                                intro σ
                                                rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                · exact iff_of_true hmem0123 (by native_decide)
                                                · exact iff_of_false hnot0132 (by native_decide)
                                                · exact iff_of_false hnot0213 (by native_decide)
                                                · exact iff_of_false hnot0231 (by native_decide)
                                                · exact iff_of_false hnot0312 (by native_decide)
                                                · exact iff_of_false hnot0321 (by native_decide)
                                                · exact iff_of_false hnot1023 (by native_decide)
                                                · exact iff_of_false hnot1032 (by native_decide)
                                                · exact iff_of_false hnot1203 (by native_decide)
                                                · exact iff_of_true hmem1230 (by native_decide)
                                                · exact iff_of_false hnot1302 (by native_decide)
                                                · exact iff_of_false hnot1320 (by native_decide)
                                                · exact iff_of_false hnot2013 (by native_decide)
                                                · exact iff_of_false hnot2031 (by native_decide)
                                                · exact iff_of_false hnot2103 (by native_decide)
                                                · exact iff_of_false hnot2130 (by native_decide)
                                                · exact iff_of_true hmem2301 (by native_decide)
                                                · exact iff_of_false hnot2310 (by native_decide)
                                                · exact iff_of_true hmem3012 (by native_decide)
                                                · exact iff_of_false hnot3021 (by native_decide)
                                                · exact iff_of_false hnot3102 (by native_decide)
                                                · exact iff_of_false hnot3120 (by native_decide)
                                                · exact iff_of_false hnot3201 (by native_decide)
                                                · exact iff_of_false hnot3210 (by native_decide)
                                              )
  · have hnot1230 : s4p1230 ∉ G := hcase1230
    by_cases hcase3012 : s4p3012 ∈ G
    · have hmem3012 : s4p3012 ∈ G := hcase3012
      have hmem1230 : s4p1230 ∈ G :=
        mem_of_inv_eq hmem3012 (by native_decide)
      exact False.elim (hnot1230 hmem1230)
    · have hnot3012 : s4p3012 ∉ G := hcase3012
      by_cases hcase1302 : s4p1302 ∈ G
      · have hmem1302 : s4p1302 ∈ G := hcase1302
        have hmem2031 : s4p2031 ∈ G :=
          mem_of_inv_eq hmem1302 (by native_decide)
        have hmem3210 : s4p3210 ∈ G :=
          mem_of_mul_eq hmem2031 hmem2031 (by native_decide)
        by_cases hcase0132 : s4p0132 ∈ G
        · have hmem0132 : s4p0132 ∈ G := hcase0132
          have hmem3201 : s4p3201 ∈ G :=
            mem_of_mul_eq hmem3210 hmem0132 (by native_decide)
          have hmem2013 : s4p2013 ∈ G :=
            mem_of_mul_eq hmem2031 hmem0132 (by native_decide)
          have hmem1320 : s4p1320 ∈ G :=
            mem_of_mul_eq hmem1302 hmem0132 (by native_decide)
          have hmem2310 : s4p2310 ∈ G :=
            mem_of_mul_eq hmem0132 hmem3210 (by native_decide)
          have hmem3021 : s4p3021 ∈ G :=
            mem_of_mul_eq hmem0132 hmem2031 (by native_decide)
          have hmem1203 : s4p1203 ∈ G :=
            mem_of_mul_eq hmem0132 hmem1302 (by native_decide)
          have hmem0312 : s4p0312 ∈ G :=
            mem_of_mul_eq hmem3210 hmem3021 (by native_decide)
          have hmem1023 : s4p1023 ∈ G :=
            mem_of_mul_eq hmem3210 hmem2310 (by native_decide)
          have hmem2130 : s4p2130 ∈ G :=
            mem_of_mul_eq hmem3210 hmem1203 (by native_decide)
          have hmem2103 : s4p2103 ∈ G :=
            mem_of_mul_eq hmem3021 hmem2310 (by native_decide)
          have hmem3012 : s4p3012 ∈ G :=
            mem_of_mul_eq hmem3021 hmem0132 (by native_decide)
          exact False.elim (hnot3012 hmem3012)
        · have hnot0132 : s4p0132 ∉ G := hcase0132
          by_cases hcase0231 : s4p0231 ∈ G
          · have hmem0231 : s4p0231 ∈ G := hcase0231
            have hmem0312 : s4p0312 ∈ G :=
              mem_of_inv_eq hmem0231 (by native_decide)
            have hmem3021 : s4p3021 ∈ G :=
              mem_of_mul_eq hmem3210 hmem0312 (by native_decide)
            have hmem3102 : s4p3102 ∈ G :=
              mem_of_mul_eq hmem3210 hmem0231 (by native_decide)
            have hmem2103 : s4p2103 ∈ G :=
              mem_of_mul_eq hmem2031 hmem0312 (by native_decide)
            have hmem2310 : s4p2310 ∈ G :=
              mem_of_mul_eq hmem2031 hmem0231 (by native_decide)
            have hmem1230 : s4p1230 ∈ G :=
              mem_of_mul_eq hmem1302 hmem0312 (by native_decide)
            exact False.elim (hnot1230 hmem1230)
          · have hnot0231 : s4p0231 ∉ G := hcase0231
            by_cases hcase0312 : s4p0312 ∈ G
            · have hmem0312 : s4p0312 ∈ G := hcase0312
              have hmem0231 : s4p0231 ∈ G :=
                mem_of_inv_eq hmem0312 (by native_decide)
              exact False.elim (hnot0231 hmem0231)
            · have hnot0312 : s4p0312 ∉ G := hcase0312
              by_cases hcase0321 : s4p0321 ∈ G
              · have hmem0321 : s4p0321 ∈ G := hcase0321
                have hmem3012 : s4p3012 ∈ G :=
                  mem_of_mul_eq hmem3210 hmem0321 (by native_decide)
                exact False.elim (hnot3012 hmem3012)
              · have hnot0321 : s4p0321 ∉ G := hcase0321
                by_cases hcase1023 : s4p1023 ∈ G
                · have hmem1023 : s4p1023 ∈ G := hcase1023
                  have hmem2310 : s4p2310 ∈ G :=
                    mem_of_mul_eq hmem3210 hmem1023 (by native_decide)
                  have hmem0231 : s4p0231 ∈ G :=
                    mem_of_mul_eq hmem2031 hmem1023 (by native_decide)
                  exact False.elim (hnot0231 hmem0231)
                · have hnot1023 : s4p1023 ∉ G := hcase1023
                  by_cases hcase1203 : s4p1203 ∈ G
                  · have hmem1203 : s4p1203 ∈ G := hcase1203
                    have hmem2013 : s4p2013 ∈ G :=
                      mem_of_inv_eq hmem1203 (by native_decide)
                    have hmem2130 : s4p2130 ∈ G :=
                      mem_of_mul_eq hmem3210 hmem1203 (by native_decide)
                    have hmem1320 : s4p1320 ∈ G :=
                      mem_of_mul_eq hmem3210 hmem2013 (by native_decide)
                    have hmem0321 : s4p0321 ∈ G :=
                      mem_of_mul_eq hmem2031 hmem1203 (by native_decide)
                    exact False.elim (hnot0321 hmem0321)
                  · have hnot1203 : s4p1203 ∉ G := hcase1203
                    by_cases hcase1320 : s4p1320 ∈ G
                    · have hmem1320 : s4p1320 ∈ G := hcase1320
                      have hmem3021 : s4p3021 ∈ G :=
                        mem_of_inv_eq hmem1320 (by native_decide)
                      have hmem0312 : s4p0312 ∈ G :=
                        mem_of_mul_eq hmem3210 hmem3021 (by native_decide)
                      exact False.elim (hnot0312 hmem0312)
                    · have hnot1320 : s4p1320 ∉ G := hcase1320
                      by_cases hcase2013 : s4p2013 ∈ G
                      · have hmem2013 : s4p2013 ∈ G := hcase2013
                        have hmem1203 : s4p1203 ∈ G :=
                          mem_of_inv_eq hmem2013 (by native_decide)
                        exact False.elim (hnot1203 hmem1203)
                      · have hnot2013 : s4p2013 ∉ G := hcase2013
                        by_cases hcase2103 : s4p2103 ∈ G
                        · have hmem2103 : s4p2103 ∈ G := hcase2103
                          have hmem1230 : s4p1230 ∈ G :=
                            mem_of_mul_eq hmem3210 hmem2103 (by native_decide)
                          exact False.elim (hnot1230 hmem1230)
                        · have hnot2103 : s4p2103 ∉ G := hcase2103
                          by_cases hcase2130 : s4p2130 ∈ G
                          · have hmem2130 : s4p2130 ∈ G := hcase2130
                            have hmem3102 : s4p3102 ∈ G :=
                              mem_of_inv_eq hmem2130 (by native_decide)
                            have hmem0231 : s4p0231 ∈ G :=
                              mem_of_mul_eq hmem3210 hmem3102 (by native_decide)
                            exact False.elim (hnot0231 hmem0231)
                          · have hnot2130 : s4p2130 ∉ G := hcase2130
                            by_cases hcase2310 : s4p2310 ∈ G
                            · have hmem2310 : s4p2310 ∈ G := hcase2310
                              have hmem3201 : s4p3201 ∈ G :=
                                mem_of_inv_eq hmem2310 (by native_decide)
                              have hmem1023 : s4p1023 ∈ G :=
                                mem_of_mul_eq hmem3210 hmem2310 (by native_decide)
                              exact False.elim (hnot1023 hmem1023)
                            · have hnot2310 : s4p2310 ∉ G := hcase2310
                              by_cases hcase3021 : s4p3021 ∈ G
                              · have hmem3021 : s4p3021 ∈ G := hcase3021
                                have hmem1320 : s4p1320 ∈ G :=
                                  mem_of_inv_eq hmem3021 (by native_decide)
                                exact False.elim (hnot1320 hmem1320)
                              · have hnot3021 : s4p3021 ∉ G := hcase3021
                                by_cases hcase3102 : s4p3102 ∈ G
                                · have hmem3102 : s4p3102 ∈ G := hcase3102
                                  have hmem2130 : s4p2130 ∈ G :=
                                    mem_of_inv_eq hmem3102 (by native_decide)
                                  exact False.elim (hnot2130 hmem2130)
                                · have hnot3102 : s4p3102 ∉ G := hcase3102
                                  by_cases hcase3201 : s4p3201 ∈ G
                                  · have hmem3201 : s4p3201 ∈ G := hcase3201
                                    have hmem2310 : s4p2310 ∈ G :=
                                      mem_of_inv_eq hmem3201 (by native_decide)
                                    exact False.elim (hnot2310 hmem2310)
                                  · have hnot3201 : s4p3201 ∉ G := hcase3201
                                    by_cases hcase0213 : s4p0213 ∈ G
                                    · have hmem0213 : s4p0213 ∈ G := hcase0213
                                      have hmem3120 : s4p3120 ∈ G :=
                                        mem_of_mul_eq hmem3210 hmem0213 (by native_decide)
                                      have hmem1032 : s4p1032 ∈ G :=
                                        mem_of_mul_eq hmem0213 hmem2031 (by native_decide)
                                      have hmem2301 : s4p2301 ∈ G :=
                                        mem_of_mul_eq hmem0213 hmem1302 (by native_decide)
                                      iterate 26 right
                                      left
                                      exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_26) (S := S4_subgroup_26_set)
                                        (by intro σ; rfl)
                                        (by
                                          intro σ
                                          rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          · exact iff_of_true hmem0123 (by native_decide)
                                          · exact iff_of_false hnot0132 (by native_decide)
                                          · exact iff_of_true hmem0213 (by native_decide)
                                          · exact iff_of_false hnot0231 (by native_decide)
                                          · exact iff_of_false hnot0312 (by native_decide)
                                          · exact iff_of_false hnot0321 (by native_decide)
                                          · exact iff_of_false hnot1023 (by native_decide)
                                          · exact iff_of_true hmem1032 (by native_decide)
                                          · exact iff_of_false hnot1203 (by native_decide)
                                          · exact iff_of_false hnot1230 (by native_decide)
                                          · exact iff_of_true hmem1302 (by native_decide)
                                          · exact iff_of_false hnot1320 (by native_decide)
                                          · exact iff_of_false hnot2013 (by native_decide)
                                          · exact iff_of_true hmem2031 (by native_decide)
                                          · exact iff_of_false hnot2103 (by native_decide)
                                          · exact iff_of_false hnot2130 (by native_decide)
                                          · exact iff_of_true hmem2301 (by native_decide)
                                          · exact iff_of_false hnot2310 (by native_decide)
                                          · exact iff_of_false hnot3012 (by native_decide)
                                          · exact iff_of_false hnot3021 (by native_decide)
                                          · exact iff_of_false hnot3102 (by native_decide)
                                          · exact iff_of_true hmem3120 (by native_decide)
                                          · exact iff_of_false hnot3201 (by native_decide)
                                          · exact iff_of_true hmem3210 (by native_decide)
                                        )
                                    · have hnot0213 : s4p0213 ∉ G := hcase0213
                                      by_cases hcase1032 : s4p1032 ∈ G
                                      · have hmem1032 : s4p1032 ∈ G := hcase1032
                                        have hmem2301 : s4p2301 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem1032 (by native_decide)
                                        have hmem0213 : s4p0213 ∈ G :=
                                          mem_of_mul_eq hmem2031 hmem1032 (by native_decide)
                                        exact False.elim (hnot0213 hmem0213)
                                      · have hnot1032 : s4p1032 ∉ G := hcase1032
                                        by_cases hcase2301 : s4p2301 ∈ G
                                        · have hmem2301 : s4p2301 ∈ G := hcase2301
                                          have hmem1032 : s4p1032 ∈ G :=
                                            mem_of_mul_eq hmem3210 hmem2301 (by native_decide)
                                          exact False.elim (hnot1032 hmem1032)
                                        · have hnot2301 : s4p2301 ∉ G := hcase2301
                                          by_cases hcase3120 : s4p3120 ∈ G
                                          · have hmem3120 : s4p3120 ∈ G := hcase3120
                                            have hmem0213 : s4p0213 ∈ G :=
                                              mem_of_mul_eq hmem3210 hmem3120 (by native_decide)
                                            exact False.elim (hnot0213 hmem0213)
                                          · have hnot3120 : s4p3120 ∉ G := hcase3120
                                            iterate 20 right
                                            left
                                            exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_20) (S := S4_subgroup_20_set)
                                              (by intro σ; rfl)
                                              (by
                                                intro σ
                                                rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                · exact iff_of_true hmem0123 (by native_decide)
                                                · exact iff_of_false hnot0132 (by native_decide)
                                                · exact iff_of_false hnot0213 (by native_decide)
                                                · exact iff_of_false hnot0231 (by native_decide)
                                                · exact iff_of_false hnot0312 (by native_decide)
                                                · exact iff_of_false hnot0321 (by native_decide)
                                                · exact iff_of_false hnot1023 (by native_decide)
                                                · exact iff_of_false hnot1032 (by native_decide)
                                                · exact iff_of_false hnot1203 (by native_decide)
                                                · exact iff_of_false hnot1230 (by native_decide)
                                                · exact iff_of_true hmem1302 (by native_decide)
                                                · exact iff_of_false hnot1320 (by native_decide)
                                                · exact iff_of_false hnot2013 (by native_decide)
                                                · exact iff_of_true hmem2031 (by native_decide)
                                                · exact iff_of_false hnot2103 (by native_decide)
                                                · exact iff_of_false hnot2130 (by native_decide)
                                                · exact iff_of_false hnot2301 (by native_decide)
                                                · exact iff_of_false hnot2310 (by native_decide)
                                                · exact iff_of_false hnot3012 (by native_decide)
                                                · exact iff_of_false hnot3021 (by native_decide)
                                                · exact iff_of_false hnot3102 (by native_decide)
                                                · exact iff_of_false hnot3120 (by native_decide)
                                                · exact iff_of_false hnot3201 (by native_decide)
                                                · exact iff_of_true hmem3210 (by native_decide)
                                              )
      · have hnot1302 : s4p1302 ∉ G := hcase1302
        by_cases hcase2031 : s4p2031 ∈ G
        · have hmem2031 : s4p2031 ∈ G := hcase2031
          have hmem1302 : s4p1302 ∈ G :=
            mem_of_inv_eq hmem2031 (by native_decide)
          exact False.elim (hnot1302 hmem1302)
        · have hnot2031 : s4p2031 ∉ G := hcase2031
          by_cases hcase2310 : s4p2310 ∈ G
          · have hmem2310 : s4p2310 ∈ G := hcase2310
            have hmem3201 : s4p3201 ∈ G :=
              mem_of_inv_eq hmem2310 (by native_decide)
            have hmem1032 : s4p1032 ∈ G :=
              mem_of_mul_eq hmem3201 hmem3201 (by native_decide)
            by_cases hcase0213 : s4p0213 ∈ G
            · have hmem0213 : s4p0213 ∈ G := hcase0213
              have hmem2031 : s4p2031 ∈ G :=
                mem_of_mul_eq hmem0213 hmem1032 (by native_decide)
              exact False.elim (hnot2031 hmem2031)
            · have hnot0213 : s4p0213 ∉ G := hcase0213
              by_cases hcase0231 : s4p0231 ∈ G
              · have hmem0231 : s4p0231 ∈ G := hcase0231
                have hmem0312 : s4p0312 ∈ G :=
                  mem_of_inv_eq hmem0231 (by native_decide)
                have hmem3021 : s4p3021 ∈ G :=
                  mem_of_mul_eq hmem0312 hmem1032 (by native_decide)
                have hmem1230 : s4p1230 ∈ G :=
                  mem_of_mul_eq hmem0312 hmem2310 (by native_decide)
                exact False.elim (hnot1230 hmem1230)
              · have hnot0231 : s4p0231 ∉ G := hcase0231
                by_cases hcase0312 : s4p0312 ∈ G
                · have hmem0312 : s4p0312 ∈ G := hcase0312
                  have hmem0231 : s4p0231 ∈ G :=
                    mem_of_inv_eq hmem0312 (by native_decide)
                  exact False.elim (hnot0231 hmem0231)
                · have hnot0312 : s4p0312 ∉ G := hcase0312
                  by_cases hcase0321 : s4p0321 ∈ G
                  · have hmem0321 : s4p0321 ∈ G := hcase0321
                    have hmem1230 : s4p1230 ∈ G :=
                      mem_of_mul_eq hmem1032 hmem0321 (by native_decide)
                    exact False.elim (hnot1230 hmem1230)
                  · have hnot0321 : s4p0321 ∉ G := hcase0321
                    by_cases hcase1203 : s4p1203 ∈ G
                    · have hmem1203 : s4p1203 ∈ G := hcase1203
                      have hmem2013 : s4p2013 ∈ G :=
                        mem_of_inv_eq hmem1203 (by native_decide)
                      have hmem0312 : s4p0312 ∈ G :=
                        mem_of_mul_eq hmem1032 hmem1203 (by native_decide)
                      exact False.elim (hnot0312 hmem0312)
                    · have hnot1203 : s4p1203 ∉ G := hcase1203
                      by_cases hcase1320 : s4p1320 ∈ G
                      · have hmem1320 : s4p1320 ∈ G := hcase1320
                        have hmem3021 : s4p3021 ∈ G :=
                          mem_of_inv_eq hmem1320 (by native_decide)
                        have hmem0312 : s4p0312 ∈ G :=
                          mem_of_mul_eq hmem3021 hmem1032 (by native_decide)
                        exact False.elim (hnot0312 hmem0312)
                      · have hnot1320 : s4p1320 ∉ G := hcase1320
                        by_cases hcase2013 : s4p2013 ∈ G
                        · have hmem2013 : s4p2013 ∈ G := hcase2013
                          have hmem1203 : s4p1203 ∈ G :=
                            mem_of_inv_eq hmem2013 (by native_decide)
                          exact False.elim (hnot1203 hmem1203)
                        · have hnot2013 : s4p2013 ∉ G := hcase2013
                          by_cases hcase2103 : s4p2103 ∈ G
                          · have hmem2103 : s4p2103 ∈ G := hcase2103
                            have hmem3012 : s4p3012 ∈ G :=
                              mem_of_mul_eq hmem1032 hmem2103 (by native_decide)
                            exact False.elim (hnot3012 hmem3012)
                          · have hnot2103 : s4p2103 ∉ G := hcase2103
                            by_cases hcase2130 : s4p2130 ∈ G
                            · have hmem2130 : s4p2130 ∈ G := hcase2130
                              have hmem3102 : s4p3102 ∈ G :=
                                mem_of_inv_eq hmem2130 (by native_decide)
                              have hmem1320 : s4p1320 ∈ G :=
                                mem_of_mul_eq hmem3102 hmem1032 (by native_decide)
                              exact False.elim (hnot1320 hmem1320)
                            · have hnot2130 : s4p2130 ∉ G := hcase2130
                              by_cases hcase3021 : s4p3021 ∈ G
                              · have hmem3021 : s4p3021 ∈ G := hcase3021
                                have hmem1320 : s4p1320 ∈ G :=
                                  mem_of_inv_eq hmem3021 (by native_decide)
                                exact False.elim (hnot1320 hmem1320)
                              · have hnot3021 : s4p3021 ∉ G := hcase3021
                                by_cases hcase3102 : s4p3102 ∈ G
                                · have hmem3102 : s4p3102 ∈ G := hcase3102
                                  have hmem2130 : s4p2130 ∈ G :=
                                    mem_of_inv_eq hmem3102 (by native_decide)
                                  exact False.elim (hnot2130 hmem2130)
                                · have hnot3102 : s4p3102 ∉ G := hcase3102
                                  by_cases hcase3120 : s4p3120 ∈ G
                                  · have hmem3120 : s4p3120 ∈ G := hcase3120
                                    have hmem2031 : s4p2031 ∈ G :=
                                      mem_of_mul_eq hmem1032 hmem3120 (by native_decide)
                                    exact False.elim (hnot2031 hmem2031)
                                  · have hnot3120 : s4p3120 ∉ G := hcase3120
                                    by_cases hcase0132 : s4p0132 ∈ G
                                    · have hmem0132 : s4p0132 ∈ G := hcase0132
                                      have hmem1023 : s4p1023 ∈ G :=
                                        mem_of_mul_eq hmem1032 hmem0132 (by native_decide)
                                      have hmem2301 : s4p2301 ∈ G :=
                                        mem_of_mul_eq hmem2310 hmem0132 (by native_decide)
                                      have hmem3210 : s4p3210 ∈ G :=
                                        mem_of_mul_eq hmem0132 hmem2310 (by native_decide)
                                      iterate 25 right
                                      left
                                      exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_25) (S := S4_subgroup_25_set)
                                        (by intro σ; rfl)
                                        (by
                                          intro σ
                                          rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                          · exact iff_of_true hmem0123 (by native_decide)
                                          · exact iff_of_true hmem0132 (by native_decide)
                                          · exact iff_of_false hnot0213 (by native_decide)
                                          · exact iff_of_false hnot0231 (by native_decide)
                                          · exact iff_of_false hnot0312 (by native_decide)
                                          · exact iff_of_false hnot0321 (by native_decide)
                                          · exact iff_of_true hmem1023 (by native_decide)
                                          · exact iff_of_true hmem1032 (by native_decide)
                                          · exact iff_of_false hnot1203 (by native_decide)
                                          · exact iff_of_false hnot1230 (by native_decide)
                                          · exact iff_of_false hnot1302 (by native_decide)
                                          · exact iff_of_false hnot1320 (by native_decide)
                                          · exact iff_of_false hnot2013 (by native_decide)
                                          · exact iff_of_false hnot2031 (by native_decide)
                                          · exact iff_of_false hnot2103 (by native_decide)
                                          · exact iff_of_false hnot2130 (by native_decide)
                                          · exact iff_of_true hmem2301 (by native_decide)
                                          · exact iff_of_true hmem2310 (by native_decide)
                                          · exact iff_of_false hnot3012 (by native_decide)
                                          · exact iff_of_false hnot3021 (by native_decide)
                                          · exact iff_of_false hnot3102 (by native_decide)
                                          · exact iff_of_false hnot3120 (by native_decide)
                                          · exact iff_of_true hmem3201 (by native_decide)
                                          · exact iff_of_true hmem3210 (by native_decide)
                                        )
                                    · have hnot0132 : s4p0132 ∉ G := hcase0132
                                      by_cases hcase1023 : s4p1023 ∈ G
                                      · have hmem1023 : s4p1023 ∈ G := hcase1023
                                        have hmem0132 : s4p0132 ∈ G :=
                                          mem_of_mul_eq hmem1032 hmem1023 (by native_decide)
                                        exact False.elim (hnot0132 hmem0132)
                                      · have hnot1023 : s4p1023 ∉ G := hcase1023
                                        by_cases hcase2301 : s4p2301 ∈ G
                                        · have hmem2301 : s4p2301 ∈ G := hcase2301
                                          have hmem3210 : s4p3210 ∈ G :=
                                            mem_of_mul_eq hmem2301 hmem1032 (by native_decide)
                                          have hmem0132 : s4p0132 ∈ G :=
                                            mem_of_mul_eq hmem2301 hmem2310 (by native_decide)
                                          exact False.elim (hnot0132 hmem0132)
                                        · have hnot2301 : s4p2301 ∉ G := hcase2301
                                          by_cases hcase3210 : s4p3210 ∈ G
                                          · have hmem3210 : s4p3210 ∈ G := hcase3210
                                            have hmem2301 : s4p2301 ∈ G :=
                                              mem_of_mul_eq hmem3210 hmem1032 (by native_decide)
                                            exact False.elim (hnot2301 hmem2301)
                                          · have hnot3210 : s4p3210 ∉ G := hcase3210
                                            iterate 18 right
                                            left
                                            exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_18) (S := S4_subgroup_18_set)
                                              (by intro σ; rfl)
                                              (by
                                                intro σ
                                                rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                · exact iff_of_true hmem0123 (by native_decide)
                                                · exact iff_of_false hnot0132 (by native_decide)
                                                · exact iff_of_false hnot0213 (by native_decide)
                                                · exact iff_of_false hnot0231 (by native_decide)
                                                · exact iff_of_false hnot0312 (by native_decide)
                                                · exact iff_of_false hnot0321 (by native_decide)
                                                · exact iff_of_false hnot1023 (by native_decide)
                                                · exact iff_of_true hmem1032 (by native_decide)
                                                · exact iff_of_false hnot1203 (by native_decide)
                                                · exact iff_of_false hnot1230 (by native_decide)
                                                · exact iff_of_false hnot1302 (by native_decide)
                                                · exact iff_of_false hnot1320 (by native_decide)
                                                · exact iff_of_false hnot2013 (by native_decide)
                                                · exact iff_of_false hnot2031 (by native_decide)
                                                · exact iff_of_false hnot2103 (by native_decide)
                                                · exact iff_of_false hnot2130 (by native_decide)
                                                · exact iff_of_false hnot2301 (by native_decide)
                                                · exact iff_of_true hmem2310 (by native_decide)
                                                · exact iff_of_false hnot3012 (by native_decide)
                                                · exact iff_of_false hnot3021 (by native_decide)
                                                · exact iff_of_false hnot3102 (by native_decide)
                                                · exact iff_of_false hnot3120 (by native_decide)
                                                · exact iff_of_true hmem3201 (by native_decide)
                                                · exact iff_of_false hnot3210 (by native_decide)
                                              )
          · have hnot2310 : s4p2310 ∉ G := hcase2310
            by_cases hcase3201 : s4p3201 ∈ G
            · have hmem3201 : s4p3201 ∈ G := hcase3201
              have hmem2310 : s4p2310 ∈ G :=
                mem_of_inv_eq hmem3201 (by native_decide)
              exact False.elim (hnot2310 hmem2310)
            · have hnot3201 : s4p3201 ∉ G := hcase3201
              by_cases hcase0231 : s4p0231 ∈ G
              · have hmem0231 : s4p0231 ∈ G := hcase0231
                have hmem0312 : s4p0312 ∈ G :=
                  mem_of_inv_eq hmem0231 (by native_decide)
                by_cases hcase1023 : s4p1023 ∈ G
                · have hmem1023 : s4p1023 ∈ G := hcase1023
                  have hmem2031 : s4p2031 ∈ G :=
                    mem_of_mul_eq hmem0231 hmem1023 (by native_decide)
                  exact False.elim (hnot2031 hmem2031)
                · have hnot1023 : s4p1023 ∉ G := hcase1023
                  by_cases hcase2103 : s4p2103 ∈ G
                  · have hmem2103 : s4p2103 ∈ G := hcase2103
                    have hmem2031 : s4p2031 ∈ G :=
                      mem_of_mul_eq hmem2103 hmem0231 (by native_decide)
                    exact False.elim (hnot2031 hmem2031)
                  · have hnot2103 : s4p2103 ∉ G := hcase2103
                    by_cases hcase3120 : s4p3120 ∈ G
                    · have hmem3120 : s4p3120 ∈ G := hcase3120
                      have hmem3201 : s4p3201 ∈ G :=
                        mem_of_mul_eq hmem3120 hmem0231 (by native_decide)
                      exact False.elim (hnot3201 hmem3201)
                    · have hnot3120 : s4p3120 ∉ G := hcase3120
                      by_cases hcase1032 : s4p1032 ∈ G
                      · have hmem1032 : s4p1032 ∈ G := hcase1032
                        have hmem1320 : s4p1320 ∈ G :=
                          mem_of_mul_eq hmem1032 hmem0231 (by native_decide)
                        have hmem1203 : s4p1203 ∈ G :=
                          mem_of_mul_eq hmem1032 hmem0312 (by native_decide)
                        have hmem2013 : s4p2013 ∈ G :=
                          mem_of_mul_eq hmem0231 hmem1032 (by native_decide)
                        have hmem3021 : s4p3021 ∈ G :=
                          mem_of_mul_eq hmem0312 hmem1032 (by native_decide)
                        have hmem3102 : s4p3102 ∈ G :=
                          mem_of_mul_eq hmem3021 hmem0312 (by native_decide)
                        have hmem3210 : s4p3210 ∈ G :=
                          mem_of_mul_eq hmem3021 hmem0231 (by native_decide)
                        have hmem2301 : s4p2301 ∈ G :=
                          mem_of_mul_eq hmem3021 hmem2013 (by native_decide)
                        have hmem2130 : s4p2130 ∈ G :=
                          mem_of_mul_eq hmem1032 hmem3021 (by native_decide)
                        by_cases hcase0132 : s4p0132 ∈ G
                        · have hmem0132 : s4p0132 ∈ G := hcase0132
                          have hmem3201 : s4p3201 ∈ G :=
                            mem_of_mul_eq hmem3210 hmem0132 (by native_decide)
                          exact False.elim (hnot3201 hmem3201)
                        · have hnot0132 : s4p0132 ∉ G := hcase0132
                          by_cases hcase0213 : s4p0213 ∈ G
                          · have hmem0213 : s4p0213 ∈ G := hcase0213
                            have hmem3120 : s4p3120 ∈ G :=
                              mem_of_mul_eq hmem3210 hmem0213 (by native_decide)
                            exact False.elim (hnot3120 hmem3120)
                          · have hnot0213 : s4p0213 ∉ G := hcase0213
                            by_cases hcase0321 : s4p0321 ∈ G
                            · have hmem0321 : s4p0321 ∈ G := hcase0321
                              have hmem3012 : s4p3012 ∈ G :=
                                mem_of_mul_eq hmem3210 hmem0321 (by native_decide)
                              exact False.elim (hnot3012 hmem3012)
                            · have hnot0321 : s4p0321 ∉ G := hcase0321
                              iterate 28 right
                              left
                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_28) (S := S4_subgroup_28_set)
                                (by intro σ; rfl)
                                (by
                                  intro σ
                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  · exact iff_of_true hmem0123 (by native_decide)
                                  · exact iff_of_false hnot0132 (by native_decide)
                                  · exact iff_of_false hnot0213 (by native_decide)
                                  · exact iff_of_true hmem0231 (by native_decide)
                                  · exact iff_of_true hmem0312 (by native_decide)
                                  · exact iff_of_false hnot0321 (by native_decide)
                                  · exact iff_of_false hnot1023 (by native_decide)
                                  · exact iff_of_true hmem1032 (by native_decide)
                                  · exact iff_of_true hmem1203 (by native_decide)
                                  · exact iff_of_false hnot1230 (by native_decide)
                                  · exact iff_of_false hnot1302 (by native_decide)
                                  · exact iff_of_true hmem1320 (by native_decide)
                                  · exact iff_of_true hmem2013 (by native_decide)
                                  · exact iff_of_false hnot2031 (by native_decide)
                                  · exact iff_of_false hnot2103 (by native_decide)
                                  · exact iff_of_true hmem2130 (by native_decide)
                                  · exact iff_of_true hmem2301 (by native_decide)
                                  · exact iff_of_false hnot2310 (by native_decide)
                                  · exact iff_of_false hnot3012 (by native_decide)
                                  · exact iff_of_true hmem3021 (by native_decide)
                                  · exact iff_of_true hmem3102 (by native_decide)
                                  · exact iff_of_false hnot3120 (by native_decide)
                                  · exact iff_of_false hnot3201 (by native_decide)
                                  · exact iff_of_true hmem3210 (by native_decide)
                                )
                      · have hnot1032 : s4p1032 ∉ G := hcase1032
                        by_cases hcase1203 : s4p1203 ∈ G
                        · have hmem1203 : s4p1203 ∈ G := hcase1203
                          have hmem2013 : s4p2013 ∈ G :=
                            mem_of_inv_eq hmem1203 (by native_decide)
                          have hmem3102 : s4p3102 ∈ G :=
                            mem_of_mul_eq hmem0312 hmem1203 (by native_decide)
                          have hmem1032 : s4p1032 ∈ G :=
                            mem_of_mul_eq hmem0312 hmem2013 (by native_decide)
                          exact False.elim (hnot1032 hmem1032)
                        · have hnot1203 : s4p1203 ∉ G := hcase1203
                          by_cases hcase1320 : s4p1320 ∈ G
                          · have hmem1320 : s4p1320 ∈ G := hcase1320
                            have hmem3021 : s4p3021 ∈ G :=
                              mem_of_inv_eq hmem1320 (by native_decide)
                            have hmem3102 : s4p3102 ∈ G :=
                              mem_of_mul_eq hmem3021 hmem0312 (by native_decide)
                            have hmem3210 : s4p3210 ∈ G :=
                              mem_of_mul_eq hmem3021 hmem0231 (by native_decide)
                            have hmem2013 : s4p2013 ∈ G :=
                              mem_of_mul_eq hmem0312 hmem3021 (by native_decide)
                            have hmem1032 : s4p1032 ∈ G :=
                              mem_of_mul_eq hmem0231 hmem3021 (by native_decide)
                            exact False.elim (hnot1032 hmem1032)
                          · have hnot1320 : s4p1320 ∉ G := hcase1320
                            by_cases hcase2013 : s4p2013 ∈ G
                            · have hmem2013 : s4p2013 ∈ G := hcase2013
                              have hmem1203 : s4p1203 ∈ G :=
                                mem_of_inv_eq hmem2013 (by native_decide)
                              exact False.elim (hnot1203 hmem1203)
                            · have hnot2013 : s4p2013 ∉ G := hcase2013
                              by_cases hcase2130 : s4p2130 ∈ G
                              · have hmem2130 : s4p2130 ∈ G := hcase2130
                                have hmem3102 : s4p3102 ∈ G :=
                                  mem_of_inv_eq hmem2130 (by native_decide)
                                have hmem3210 : s4p3210 ∈ G :=
                                  mem_of_mul_eq hmem3102 hmem0312 (by native_decide)
                                have hmem3021 : s4p3021 ∈ G :=
                                  mem_of_mul_eq hmem3102 hmem0231 (by native_decide)
                                have hmem2301 : s4p2301 ∈ G :=
                                  mem_of_mul_eq hmem0312 hmem3102 (by native_decide)
                                have hmem1320 : s4p1320 ∈ G :=
                                  mem_of_mul_eq hmem0312 hmem2130 (by native_decide)
                                exact False.elim (hnot1320 hmem1320)
                              · have hnot2130 : s4p2130 ∉ G := hcase2130
                                by_cases hcase2301 : s4p2301 ∈ G
                                · have hmem2301 : s4p2301 ∈ G := hcase2301
                                  have hmem2013 : s4p2013 ∈ G :=
                                    mem_of_mul_eq hmem2301 hmem0231 (by native_decide)
                                  exact False.elim (hnot2013 hmem2013)
                                · have hnot2301 : s4p2301 ∉ G := hcase2301
                                  by_cases hcase3021 : s4p3021 ∈ G
                                  · have hmem3021 : s4p3021 ∈ G := hcase3021
                                    have hmem1320 : s4p1320 ∈ G :=
                                      mem_of_inv_eq hmem3021 (by native_decide)
                                    exact False.elim (hnot1320 hmem1320)
                                  · have hnot3021 : s4p3021 ∉ G := hcase3021
                                    by_cases hcase3102 : s4p3102 ∈ G
                                    · have hmem3102 : s4p3102 ∈ G := hcase3102
                                      have hmem2130 : s4p2130 ∈ G :=
                                        mem_of_inv_eq hmem3102 (by native_decide)
                                      exact False.elim (hnot2130 hmem2130)
                                    · have hnot3102 : s4p3102 ∉ G := hcase3102
                                      by_cases hcase3210 : s4p3210 ∈ G
                                      · have hmem3210 : s4p3210 ∈ G := hcase3210
                                        have hmem3102 : s4p3102 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem0231 (by native_decide)
                                        exact False.elim (hnot3102 hmem3102)
                                      · have hnot3210 : s4p3210 ∉ G := hcase3210
                                        by_cases hcase0132 : s4p0132 ∈ G
                                        · have hmem0132 : s4p0132 ∈ G := hcase0132
                                          have hmem0321 : s4p0321 ∈ G :=
                                            mem_of_mul_eq hmem0132 hmem0231 (by native_decide)
                                          have hmem0213 : s4p0213 ∈ G :=
                                            mem_of_mul_eq hmem0132 hmem0312 (by native_decide)
                                          iterate 21 right
                                          left
                                          exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_21) (S := S4_subgroup_21_set)
                                            (by intro σ; rfl)
                                            (by
                                              intro σ
                                              rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              · exact iff_of_true hmem0123 (by native_decide)
                                              · exact iff_of_true hmem0132 (by native_decide)
                                              · exact iff_of_true hmem0213 (by native_decide)
                                              · exact iff_of_true hmem0231 (by native_decide)
                                              · exact iff_of_true hmem0312 (by native_decide)
                                              · exact iff_of_true hmem0321 (by native_decide)
                                              · exact iff_of_false hnot1023 (by native_decide)
                                              · exact iff_of_false hnot1032 (by native_decide)
                                              · exact iff_of_false hnot1203 (by native_decide)
                                              · exact iff_of_false hnot1230 (by native_decide)
                                              · exact iff_of_false hnot1302 (by native_decide)
                                              · exact iff_of_false hnot1320 (by native_decide)
                                              · exact iff_of_false hnot2013 (by native_decide)
                                              · exact iff_of_false hnot2031 (by native_decide)
                                              · exact iff_of_false hnot2103 (by native_decide)
                                              · exact iff_of_false hnot2130 (by native_decide)
                                              · exact iff_of_false hnot2301 (by native_decide)
                                              · exact iff_of_false hnot2310 (by native_decide)
                                              · exact iff_of_false hnot3012 (by native_decide)
                                              · exact iff_of_false hnot3021 (by native_decide)
                                              · exact iff_of_false hnot3102 (by native_decide)
                                              · exact iff_of_false hnot3120 (by native_decide)
                                              · exact iff_of_false hnot3201 (by native_decide)
                                              · exact iff_of_false hnot3210 (by native_decide)
                                            )
                                        · have hnot0132 : s4p0132 ∉ G := hcase0132
                                          by_cases hcase0213 : s4p0213 ∈ G
                                          · have hmem0213 : s4p0213 ∈ G := hcase0213
                                            have hmem0132 : s4p0132 ∈ G :=
                                              mem_of_mul_eq hmem0213 hmem0231 (by native_decide)
                                            exact False.elim (hnot0132 hmem0132)
                                          · have hnot0213 : s4p0213 ∉ G := hcase0213
                                            by_cases hcase0321 : s4p0321 ∈ G
                                            · have hmem0321 : s4p0321 ∈ G := hcase0321
                                              have hmem0213 : s4p0213 ∈ G :=
                                                mem_of_mul_eq hmem0321 hmem0231 (by native_decide)
                                              exact False.elim (hnot0213 hmem0213)
                                            · have hnot0321 : s4p0321 ∉ G := hcase0321
                                              iterate 10 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_10) (S := S4_subgroup_10_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_true hmem0231 (by native_decide)
                                                  · exact iff_of_true hmem0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
              · have hnot0231 : s4p0231 ∉ G := hcase0231
                by_cases hcase0312 : s4p0312 ∈ G
                · have hmem0312 : s4p0312 ∈ G := hcase0312
                  have hmem0231 : s4p0231 ∈ G :=
                    mem_of_inv_eq hmem0312 (by native_decide)
                  exact False.elim (hnot0231 hmem0231)
                · have hnot0312 : s4p0312 ∉ G := hcase0312
                  by_cases hcase1203 : s4p1203 ∈ G
                  · have hmem1203 : s4p1203 ∈ G := hcase1203
                    have hmem2013 : s4p2013 ∈ G :=
                      mem_of_inv_eq hmem1203 (by native_decide)
                    by_cases hcase0132 : s4p0132 ∈ G
                    · have hmem0132 : s4p0132 ∈ G := hcase0132
                      have hmem2031 : s4p2031 ∈ G :=
                        mem_of_mul_eq hmem2013 hmem0132 (by native_decide)
                      exact False.elim (hnot2031 hmem2031)
                    · have hnot0132 : s4p0132 ∉ G := hcase0132
                      by_cases hcase0321 : s4p0321 ∈ G
                      · have hmem0321 : s4p0321 ∈ G := hcase0321
                        have hmem2031 : s4p2031 ∈ G :=
                          mem_of_mul_eq hmem0321 hmem2013 (by native_decide)
                        exact False.elim (hnot2031 hmem2031)
                      · have hnot0321 : s4p0321 ∉ G := hcase0321
                        by_cases hcase3120 : s4p3120 ∈ G
                        · have hmem3120 : s4p3120 ∈ G := hcase3120
                          have hmem2310 : s4p2310 ∈ G :=
                            mem_of_mul_eq hmem3120 hmem2013 (by native_decide)
                          exact False.elim (hnot2310 hmem2310)
                        · have hnot3120 : s4p3120 ∉ G := hcase3120
                          by_cases hcase1032 : s4p1032 ∈ G
                          · have hmem1032 : s4p1032 ∈ G := hcase1032
                            have hmem0231 : s4p0231 ∈ G :=
                              mem_of_mul_eq hmem2013 hmem1032 (by native_decide)
                            exact False.elim (hnot0231 hmem0231)
                          · have hnot1032 : s4p1032 ∉ G := hcase1032
                            by_cases hcase1320 : s4p1320 ∈ G
                            · have hmem1320 : s4p1320 ∈ G := hcase1320
                              have hmem3021 : s4p3021 ∈ G :=
                                mem_of_inv_eq hmem1320 (by native_decide)
                              have hmem0231 : s4p0231 ∈ G :=
                                mem_of_mul_eq hmem3021 hmem1203 (by native_decide)
                              exact False.elim (hnot0231 hmem0231)
                            · have hnot1320 : s4p1320 ∉ G := hcase1320
                              by_cases hcase2130 : s4p2130 ∈ G
                              · have hmem2130 : s4p2130 ∈ G := hcase2130
                                have hmem3102 : s4p3102 ∈ G :=
                                  mem_of_inv_eq hmem2130 (by native_decide)
                                have hmem1032 : s4p1032 ∈ G :=
                                  mem_of_mul_eq hmem3102 hmem1203 (by native_decide)
                                exact False.elim (hnot1032 hmem1032)
                              · have hnot2130 : s4p2130 ∉ G := hcase2130
                                by_cases hcase2301 : s4p2301 ∈ G
                                · have hmem2301 : s4p2301 ∈ G := hcase2301
                                  have hmem1320 : s4p1320 ∈ G :=
                                    mem_of_mul_eq hmem2013 hmem2301 (by native_decide)
                                  exact False.elim (hnot1320 hmem1320)
                                · have hnot2301 : s4p2301 ∉ G := hcase2301
                                  by_cases hcase3021 : s4p3021 ∈ G
                                  · have hmem3021 : s4p3021 ∈ G := hcase3021
                                    have hmem1320 : s4p1320 ∈ G :=
                                      mem_of_inv_eq hmem3021 (by native_decide)
                                    exact False.elim (hnot1320 hmem1320)
                                  · have hnot3021 : s4p3021 ∉ G := hcase3021
                                    by_cases hcase3102 : s4p3102 ∈ G
                                    · have hmem3102 : s4p3102 ∈ G := hcase3102
                                      have hmem2130 : s4p2130 ∈ G :=
                                        mem_of_inv_eq hmem3102 (by native_decide)
                                      exact False.elim (hnot2130 hmem2130)
                                    · have hnot3102 : s4p3102 ∉ G := hcase3102
                                      by_cases hcase3210 : s4p3210 ∈ G
                                      · have hmem3210 : s4p3210 ∈ G := hcase3210
                                        have hmem1320 : s4p1320 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem2013 (by native_decide)
                                        exact False.elim (hnot1320 hmem1320)
                                      · have hnot3210 : s4p3210 ∉ G := hcase3210
                                        by_cases hcase0213 : s4p0213 ∈ G
                                        · have hmem0213 : s4p0213 ∈ G := hcase0213
                                          have hmem1023 : s4p1023 ∈ G :=
                                            mem_of_mul_eq hmem0213 hmem2013 (by native_decide)
                                          have hmem2103 : s4p2103 ∈ G :=
                                            mem_of_mul_eq hmem0213 hmem1203 (by native_decide)
                                          iterate 23 right
                                          left
                                          exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_23) (S := S4_subgroup_23_set)
                                            (by intro σ; rfl)
                                            (by
                                              intro σ
                                              rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              · exact iff_of_true hmem0123 (by native_decide)
                                              · exact iff_of_false hnot0132 (by native_decide)
                                              · exact iff_of_true hmem0213 (by native_decide)
                                              · exact iff_of_false hnot0231 (by native_decide)
                                              · exact iff_of_false hnot0312 (by native_decide)
                                              · exact iff_of_false hnot0321 (by native_decide)
                                              · exact iff_of_true hmem1023 (by native_decide)
                                              · exact iff_of_false hnot1032 (by native_decide)
                                              · exact iff_of_true hmem1203 (by native_decide)
                                              · exact iff_of_false hnot1230 (by native_decide)
                                              · exact iff_of_false hnot1302 (by native_decide)
                                              · exact iff_of_false hnot1320 (by native_decide)
                                              · exact iff_of_true hmem2013 (by native_decide)
                                              · exact iff_of_false hnot2031 (by native_decide)
                                              · exact iff_of_true hmem2103 (by native_decide)
                                              · exact iff_of_false hnot2130 (by native_decide)
                                              · exact iff_of_false hnot2301 (by native_decide)
                                              · exact iff_of_false hnot2310 (by native_decide)
                                              · exact iff_of_false hnot3012 (by native_decide)
                                              · exact iff_of_false hnot3021 (by native_decide)
                                              · exact iff_of_false hnot3102 (by native_decide)
                                              · exact iff_of_false hnot3120 (by native_decide)
                                              · exact iff_of_false hnot3201 (by native_decide)
                                              · exact iff_of_false hnot3210 (by native_decide)
                                            )
                                        · have hnot0213 : s4p0213 ∉ G := hcase0213
                                          by_cases hcase1023 : s4p1023 ∈ G
                                          · have hmem1023 : s4p1023 ∈ G := hcase1023
                                            have hmem0213 : s4p0213 ∈ G :=
                                              mem_of_mul_eq hmem2013 hmem1023 (by native_decide)
                                            exact False.elim (hnot0213 hmem0213)
                                          · have hnot1023 : s4p1023 ∉ G := hcase1023
                                            by_cases hcase2103 : s4p2103 ∈ G
                                            · have hmem2103 : s4p2103 ∈ G := hcase2103
                                              have hmem0213 : s4p0213 ∈ G :=
                                                mem_of_mul_eq hmem2103 hmem2013 (by native_decide)
                                              exact False.elim (hnot0213 hmem0213)
                                            · have hnot2103 : s4p2103 ∉ G := hcase2103
                                              iterate 11 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_11) (S := S4_subgroup_11_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_true hmem1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_true hmem2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
                  · have hnot1203 : s4p1203 ∉ G := hcase1203
                    by_cases hcase2013 : s4p2013 ∈ G
                    · have hmem2013 : s4p2013 ∈ G := hcase2013
                      have hmem1203 : s4p1203 ∈ G :=
                        mem_of_inv_eq hmem2013 (by native_decide)
                      exact False.elim (hnot1203 hmem1203)
                    · have hnot2013 : s4p2013 ∉ G := hcase2013
                      by_cases hcase1320 : s4p1320 ∈ G
                      · have hmem1320 : s4p1320 ∈ G := hcase1320
                        have hmem3021 : s4p3021 ∈ G :=
                          mem_of_inv_eq hmem1320 (by native_decide)
                        by_cases hcase0132 : s4p0132 ∈ G
                        · have hmem0132 : s4p0132 ∈ G := hcase0132
                          have hmem3012 : s4p3012 ∈ G :=
                            mem_of_mul_eq hmem3021 hmem0132 (by native_decide)
                          exact False.elim (hnot3012 hmem3012)
                        · have hnot0132 : s4p0132 ∉ G := hcase0132
                          by_cases hcase0213 : s4p0213 ∈ G
                          · have hmem0213 : s4p0213 ∈ G := hcase0213
                            have hmem3012 : s4p3012 ∈ G :=
                              mem_of_mul_eq hmem0213 hmem3021 (by native_decide)
                            exact False.elim (hnot3012 hmem3012)
                          · have hnot0213 : s4p0213 ∉ G := hcase0213
                            by_cases hcase2103 : s4p2103 ∈ G
                            · have hmem2103 : s4p2103 ∈ G := hcase2103
                              have hmem3201 : s4p3201 ∈ G :=
                                mem_of_mul_eq hmem2103 hmem3021 (by native_decide)
                              exact False.elim (hnot3201 hmem3201)
                            · have hnot2103 : s4p2103 ∉ G := hcase2103
                              by_cases hcase1032 : s4p1032 ∈ G
                              · have hmem1032 : s4p1032 ∈ G := hcase1032
                                have hmem0312 : s4p0312 ∈ G :=
                                  mem_of_mul_eq hmem3021 hmem1032 (by native_decide)
                                exact False.elim (hnot0312 hmem0312)
                              · have hnot1032 : s4p1032 ∉ G := hcase1032
                                by_cases hcase2130 : s4p2130 ∈ G
                                · have hmem2130 : s4p2130 ∈ G := hcase2130
                                  have hmem3102 : s4p3102 ∈ G :=
                                    mem_of_inv_eq hmem2130 (by native_decide)
                                  have hmem2301 : s4p2301 ∈ G :=
                                    mem_of_mul_eq hmem3102 hmem3021 (by native_decide)
                                  have hmem1203 : s4p1203 ∈ G :=
                                    mem_of_mul_eq hmem3102 hmem1320 (by native_decide)
                                  exact False.elim (hnot1203 hmem1203)
                                · have hnot2130 : s4p2130 ∉ G := hcase2130
                                  by_cases hcase2301 : s4p2301 ∈ G
                                  · have hmem2301 : s4p2301 ∈ G := hcase2301
                                    have hmem2130 : s4p2130 ∈ G :=
                                      mem_of_mul_eq hmem3021 hmem2301 (by native_decide)
                                    exact False.elim (hnot2130 hmem2130)
                                  · have hnot2301 : s4p2301 ∉ G := hcase2301
                                    by_cases hcase3102 : s4p3102 ∈ G
                                    · have hmem3102 : s4p3102 ∈ G := hcase3102
                                      have hmem2130 : s4p2130 ∈ G :=
                                        mem_of_inv_eq hmem3102 (by native_decide)
                                      exact False.elim (hnot2130 hmem2130)
                                    · have hnot3102 : s4p3102 ∉ G := hcase3102
                                      by_cases hcase3210 : s4p3210 ∈ G
                                      · have hmem3210 : s4p3210 ∈ G := hcase3210
                                        have hmem0312 : s4p0312 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem3021 (by native_decide)
                                        exact False.elim (hnot0312 hmem0312)
                                      · have hnot3210 : s4p3210 ∉ G := hcase3210
                                        by_cases hcase0321 : s4p0321 ∈ G
                                        · have hmem0321 : s4p0321 ∈ G := hcase0321
                                          have hmem1023 : s4p1023 ∈ G :=
                                            mem_of_mul_eq hmem0321 hmem3021 (by native_decide)
                                          have hmem3120 : s4p3120 ∈ G :=
                                            mem_of_mul_eq hmem0321 hmem1320 (by native_decide)
                                          iterate 24 right
                                          left
                                          exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_24) (S := S4_subgroup_24_set)
                                            (by intro σ; rfl)
                                            (by
                                              intro σ
                                              rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              · exact iff_of_true hmem0123 (by native_decide)
                                              · exact iff_of_false hnot0132 (by native_decide)
                                              · exact iff_of_false hnot0213 (by native_decide)
                                              · exact iff_of_false hnot0231 (by native_decide)
                                              · exact iff_of_false hnot0312 (by native_decide)
                                              · exact iff_of_true hmem0321 (by native_decide)
                                              · exact iff_of_true hmem1023 (by native_decide)
                                              · exact iff_of_false hnot1032 (by native_decide)
                                              · exact iff_of_false hnot1203 (by native_decide)
                                              · exact iff_of_false hnot1230 (by native_decide)
                                              · exact iff_of_false hnot1302 (by native_decide)
                                              · exact iff_of_true hmem1320 (by native_decide)
                                              · exact iff_of_false hnot2013 (by native_decide)
                                              · exact iff_of_false hnot2031 (by native_decide)
                                              · exact iff_of_false hnot2103 (by native_decide)
                                              · exact iff_of_false hnot2130 (by native_decide)
                                              · exact iff_of_false hnot2301 (by native_decide)
                                              · exact iff_of_false hnot2310 (by native_decide)
                                              · exact iff_of_false hnot3012 (by native_decide)
                                              · exact iff_of_true hmem3021 (by native_decide)
                                              · exact iff_of_false hnot3102 (by native_decide)
                                              · exact iff_of_true hmem3120 (by native_decide)
                                              · exact iff_of_false hnot3201 (by native_decide)
                                              · exact iff_of_false hnot3210 (by native_decide)
                                            )
                                        · have hnot0321 : s4p0321 ∉ G := hcase0321
                                          by_cases hcase1023 : s4p1023 ∈ G
                                          · have hmem1023 : s4p1023 ∈ G := hcase1023
                                            have hmem0321 : s4p0321 ∈ G :=
                                              mem_of_mul_eq hmem3021 hmem1023 (by native_decide)
                                            exact False.elim (hnot0321 hmem0321)
                                          · have hnot1023 : s4p1023 ∉ G := hcase1023
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem0321 : s4p0321 ∈ G :=
                                                mem_of_mul_eq hmem3120 hmem3021 (by native_decide)
                                              exact False.elim (hnot0321 hmem0321)
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              iterate 12 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_12) (S := S4_subgroup_12_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_true hmem1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_true hmem3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
                      · have hnot1320 : s4p1320 ∉ G := hcase1320
                        by_cases hcase3021 : s4p3021 ∈ G
                        · have hmem3021 : s4p3021 ∈ G := hcase3021
                          have hmem1320 : s4p1320 ∈ G :=
                            mem_of_inv_eq hmem3021 (by native_decide)
                          exact False.elim (hnot1320 hmem1320)
                        · have hnot3021 : s4p3021 ∉ G := hcase3021
                          by_cases hcase2130 : s4p2130 ∈ G
                          · have hmem2130 : s4p2130 ∈ G := hcase2130
                            have hmem3102 : s4p3102 ∈ G :=
                              mem_of_inv_eq hmem2130 (by native_decide)
                            by_cases hcase0213 : s4p0213 ∈ G
                            · have hmem0213 : s4p0213 ∈ G := hcase0213
                              have hmem3201 : s4p3201 ∈ G :=
                                mem_of_mul_eq hmem0213 hmem3102 (by native_decide)
                              exact False.elim (hnot3201 hmem3201)
                            · have hnot0213 : s4p0213 ∉ G := hcase0213
                              by_cases hcase0321 : s4p0321 ∈ G
                              · have hmem0321 : s4p0321 ∈ G := hcase0321
                                have hmem3201 : s4p3201 ∈ G :=
                                  mem_of_mul_eq hmem3102 hmem0321 (by native_decide)
                                exact False.elim (hnot3201 hmem3201)
                              · have hnot0321 : s4p0321 ∉ G := hcase0321
                                by_cases hcase1023 : s4p1023 ∈ G
                                · have hmem1023 : s4p1023 ∈ G := hcase1023
                                  have hmem1302 : s4p1302 ∈ G :=
                                    mem_of_mul_eq hmem3102 hmem1023 (by native_decide)
                                  exact False.elim (hnot1302 hmem1302)
                                · have hnot1023 : s4p1023 ∉ G := hcase1023
                                  by_cases hcase1032 : s4p1032 ∈ G
                                  · have hmem1032 : s4p1032 ∈ G := hcase1032
                                    have hmem1320 : s4p1320 ∈ G :=
                                      mem_of_mul_eq hmem3102 hmem1032 (by native_decide)
                                    exact False.elim (hnot1320 hmem1320)
                                  · have hnot1032 : s4p1032 ∉ G := hcase1032
                                    by_cases hcase2301 : s4p2301 ∈ G
                                    · have hmem2301 : s4p2301 ∈ G := hcase2301
                                      have hmem0231 : s4p0231 ∈ G :=
                                        mem_of_mul_eq hmem3102 hmem2301 (by native_decide)
                                      exact False.elim (hnot0231 hmem0231)
                                    · have hnot2301 : s4p2301 ∉ G := hcase2301
                                      by_cases hcase3210 : s4p3210 ∈ G
                                      · have hmem3210 : s4p3210 ∈ G := hcase3210
                                        have hmem0231 : s4p0231 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem3102 (by native_decide)
                                        exact False.elim (hnot0231 hmem0231)
                                      · have hnot3210 : s4p3210 ∉ G := hcase3210
                                        by_cases hcase0132 : s4p0132 ∈ G
                                        · have hmem0132 : s4p0132 ∈ G := hcase0132
                                          have hmem3120 : s4p3120 ∈ G :=
                                            mem_of_mul_eq hmem3102 hmem0132 (by native_decide)
                                          have hmem2103 : s4p2103 ∈ G :=
                                            mem_of_mul_eq hmem2130 hmem0132 (by native_decide)
                                          iterate 22 right
                                          left
                                          exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_22) (S := S4_subgroup_22_set)
                                            (by intro σ; rfl)
                                            (by
                                              intro σ
                                              rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                              · exact iff_of_true hmem0123 (by native_decide)
                                              · exact iff_of_true hmem0132 (by native_decide)
                                              · exact iff_of_false hnot0213 (by native_decide)
                                              · exact iff_of_false hnot0231 (by native_decide)
                                              · exact iff_of_false hnot0312 (by native_decide)
                                              · exact iff_of_false hnot0321 (by native_decide)
                                              · exact iff_of_false hnot1023 (by native_decide)
                                              · exact iff_of_false hnot1032 (by native_decide)
                                              · exact iff_of_false hnot1203 (by native_decide)
                                              · exact iff_of_false hnot1230 (by native_decide)
                                              · exact iff_of_false hnot1302 (by native_decide)
                                              · exact iff_of_false hnot1320 (by native_decide)
                                              · exact iff_of_false hnot2013 (by native_decide)
                                              · exact iff_of_false hnot2031 (by native_decide)
                                              · exact iff_of_true hmem2103 (by native_decide)
                                              · exact iff_of_true hmem2130 (by native_decide)
                                              · exact iff_of_false hnot2301 (by native_decide)
                                              · exact iff_of_false hnot2310 (by native_decide)
                                              · exact iff_of_false hnot3012 (by native_decide)
                                              · exact iff_of_false hnot3021 (by native_decide)
                                              · exact iff_of_true hmem3102 (by native_decide)
                                              · exact iff_of_true hmem3120 (by native_decide)
                                              · exact iff_of_false hnot3201 (by native_decide)
                                              · exact iff_of_false hnot3210 (by native_decide)
                                            )
                                        · have hnot0132 : s4p0132 ∉ G := hcase0132
                                          by_cases hcase2103 : s4p2103 ∈ G
                                          · have hmem2103 : s4p2103 ∈ G := hcase2103
                                            have hmem3120 : s4p3120 ∈ G :=
                                              mem_of_mul_eq hmem2103 hmem3102 (by native_decide)
                                            have hmem0132 : s4p0132 ∈ G :=
                                              mem_of_mul_eq hmem2103 hmem2130 (by native_decide)
                                            exact False.elim (hnot0132 hmem0132)
                                          · have hnot2103 : s4p2103 ∉ G := hcase2103
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem2103 : s4p2103 ∈ G :=
                                                mem_of_mul_eq hmem3102 hmem3120 (by native_decide)
                                              exact False.elim (hnot2103 hmem2103)
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              iterate 13 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_13) (S := S4_subgroup_13_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_true hmem2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_true hmem3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
                          · have hnot2130 : s4p2130 ∉ G := hcase2130
                            by_cases hcase3102 : s4p3102 ∈ G
                            · have hmem3102 : s4p3102 ∈ G := hcase3102
                              have hmem2130 : s4p2130 ∈ G :=
                                mem_of_inv_eq hmem3102 (by native_decide)
                              exact False.elim (hnot2130 hmem2130)
                            · have hnot3102 : s4p3102 ∉ G := hcase3102
                              by_cases hcase0132 : s4p0132 ∈ G
                              · have hmem0132 : s4p0132 ∈ G := hcase0132
                                by_cases hcase2301 : s4p2301 ∈ G
                                · have hmem2301 : s4p2301 ∈ G := hcase2301
                                  have hmem2310 : s4p2310 ∈ G :=
                                    mem_of_mul_eq hmem2301 hmem0132 (by native_decide)
                                  exact False.elim (hnot2310 hmem2310)
                                · have hnot2301 : s4p2301 ∉ G := hcase2301
                                  by_cases hcase3210 : s4p3210 ∈ G
                                  · have hmem3210 : s4p3210 ∈ G := hcase3210
                                    have hmem3201 : s4p3201 ∈ G :=
                                      mem_of_mul_eq hmem3210 hmem0132 (by native_decide)
                                    exact False.elim (hnot3201 hmem3201)
                                  · have hnot3210 : s4p3210 ∉ G := hcase3210
                                    by_cases hcase0213 : s4p0213 ∈ G
                                    · have hmem0213 : s4p0213 ∈ G := hcase0213
                                      have hmem0231 : s4p0231 ∈ G :=
                                        mem_of_mul_eq hmem0213 hmem0132 (by native_decide)
                                      exact False.elim (hnot0231 hmem0231)
                                    · have hnot0213 : s4p0213 ∉ G := hcase0213
                                      by_cases hcase0321 : s4p0321 ∈ G
                                      · have hmem0321 : s4p0321 ∈ G := hcase0321
                                        have hmem0312 : s4p0312 ∈ G :=
                                          mem_of_mul_eq hmem0321 hmem0132 (by native_decide)
                                        exact False.elim (hnot0312 hmem0312)
                                      · have hnot0321 : s4p0321 ∉ G := hcase0321
                                        by_cases hcase2103 : s4p2103 ∈ G
                                        · have hmem2103 : s4p2103 ∈ G := hcase2103
                                          have hmem2130 : s4p2130 ∈ G :=
                                            mem_of_mul_eq hmem2103 hmem0132 (by native_decide)
                                          exact False.elim (hnot2130 hmem2130)
                                        · have hnot2103 : s4p2103 ∉ G := hcase2103
                                          by_cases hcase3120 : s4p3120 ∈ G
                                          · have hmem3120 : s4p3120 ∈ G := hcase3120
                                            have hmem3102 : s4p3102 ∈ G :=
                                              mem_of_mul_eq hmem3120 hmem0132 (by native_decide)
                                            exact False.elim (hnot3102 hmem3102)
                                          · have hnot3120 : s4p3120 ∉ G := hcase3120
                                            by_cases hcase1023 : s4p1023 ∈ G
                                            · have hmem1023 : s4p1023 ∈ G := hcase1023
                                              have hmem1032 : s4p1032 ∈ G :=
                                                mem_of_mul_eq hmem0132 hmem1023 (by native_decide)
                                              iterate 14 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_14) (S := S4_subgroup_14_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_true hmem0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_true hmem1023 (by native_decide)
                                                  · exact iff_of_true hmem1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
                                            · have hnot1023 : s4p1023 ∉ G := hcase1023
                                              by_cases hcase1032 : s4p1032 ∈ G
                                              · have hmem1032 : s4p1032 ∈ G := hcase1032
                                                have hmem1023 : s4p1023 ∈ G :=
                                                  mem_of_mul_eq hmem0132 hmem1032 (by native_decide)
                                                exact False.elim (hnot1023 hmem1023)
                                              · have hnot1032 : s4p1032 ∉ G := hcase1032
                                                right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_01) (S := S4_subgroup_01_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_true hmem0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                              · have hnot0132 : s4p0132 ∉ G := hcase0132
                                by_cases hcase0213 : s4p0213 ∈ G
                                · have hmem0213 : s4p0213 ∈ G := hcase0213
                                  by_cases hcase0321 : s4p0321 ∈ G
                                  · have hmem0321 : s4p0321 ∈ G := hcase0321
                                    have hmem0312 : s4p0312 ∈ G :=
                                      mem_of_mul_eq hmem0213 hmem0321 (by native_decide)
                                    exact False.elim (hnot0312 hmem0312)
                                  · have hnot0321 : s4p0321 ∉ G := hcase0321
                                    by_cases hcase1032 : s4p1032 ∈ G
                                    · have hmem1032 : s4p1032 ∈ G := hcase1032
                                      have hmem2031 : s4p2031 ∈ G :=
                                        mem_of_mul_eq hmem0213 hmem1032 (by native_decide)
                                      exact False.elim (hnot2031 hmem2031)
                                    · have hnot1032 : s4p1032 ∉ G := hcase1032
                                      by_cases hcase2301 : s4p2301 ∈ G
                                      · have hmem2301 : s4p2301 ∈ G := hcase2301
                                        have hmem1302 : s4p1302 ∈ G :=
                                          mem_of_mul_eq hmem0213 hmem2301 (by native_decide)
                                        exact False.elim (hnot1302 hmem1302)
                                      · have hnot2301 : s4p2301 ∉ G := hcase2301
                                        by_cases hcase1023 : s4p1023 ∈ G
                                        · have hmem1023 : s4p1023 ∈ G := hcase1023
                                          have hmem2013 : s4p2013 ∈ G :=
                                            mem_of_mul_eq hmem0213 hmem1023 (by native_decide)
                                          exact False.elim (hnot2013 hmem2013)
                                        · have hnot1023 : s4p1023 ∉ G := hcase1023
                                          by_cases hcase2103 : s4p2103 ∈ G
                                          · have hmem2103 : s4p2103 ∈ G := hcase2103
                                            have hmem2013 : s4p2013 ∈ G :=
                                              mem_of_mul_eq hmem2103 hmem0213 (by native_decide)
                                            exact False.elim (hnot2013 hmem2013)
                                          · have hnot2103 : s4p2103 ∉ G := hcase2103
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem3210 : s4p3210 ∈ G :=
                                                mem_of_mul_eq hmem0213 hmem3120 (by native_decide)
                                              iterate 15 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_15) (S := S4_subgroup_15_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_true hmem0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_false hnot2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_true hmem3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_true hmem3210 (by native_decide)
                                                )
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              by_cases hcase3210 : s4p3210 ∈ G
                                              · have hmem3210 : s4p3210 ∈ G := hcase3210
                                                have hmem3120 : s4p3120 ∈ G :=
                                                  mem_of_mul_eq hmem3210 hmem0213 (by native_decide)
                                                exact False.elim (hnot3120 hmem3120)
                                              · have hnot3210 : s4p3210 ∉ G := hcase3210
                                                iterate 2 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_02) (S := S4_subgroup_02_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_true hmem0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                · have hnot0213 : s4p0213 ∉ G := hcase0213
                                  by_cases hcase0321 : s4p0321 ∈ G
                                  · have hmem0321 : s4p0321 ∈ G := hcase0321
                                    by_cases hcase1032 : s4p1032 ∈ G
                                    · have hmem1032 : s4p1032 ∈ G := hcase1032
                                      have hmem3012 : s4p3012 ∈ G :=
                                        mem_of_mul_eq hmem0321 hmem1032 (by native_decide)
                                      exact False.elim (hnot3012 hmem3012)
                                    · have hnot1032 : s4p1032 ∉ G := hcase1032
                                      by_cases hcase3210 : s4p3210 ∈ G
                                      · have hmem3210 : s4p3210 ∈ G := hcase3210
                                        have hmem3012 : s4p3012 ∈ G :=
                                          mem_of_mul_eq hmem3210 hmem0321 (by native_decide)
                                        exact False.elim (hnot3012 hmem3012)
                                      · have hnot3210 : s4p3210 ∉ G := hcase3210
                                        by_cases hcase1023 : s4p1023 ∈ G
                                        · have hmem1023 : s4p1023 ∈ G := hcase1023
                                          have hmem3021 : s4p3021 ∈ G :=
                                            mem_of_mul_eq hmem0321 hmem1023 (by native_decide)
                                          exact False.elim (hnot3021 hmem3021)
                                        · have hnot1023 : s4p1023 ∉ G := hcase1023
                                          by_cases hcase3120 : s4p3120 ∈ G
                                          · have hmem3120 : s4p3120 ∈ G := hcase3120
                                            have hmem1320 : s4p1320 ∈ G :=
                                              mem_of_mul_eq hmem0321 hmem3120 (by native_decide)
                                            exact False.elim (hnot1320 hmem1320)
                                          · have hnot3120 : s4p3120 ∉ G := hcase3120
                                            by_cases hcase2103 : s4p2103 ∈ G
                                            · have hmem2103 : s4p2103 ∈ G := hcase2103
                                              have hmem2301 : s4p2301 ∈ G :=
                                                mem_of_mul_eq hmem2103 hmem0321 (by native_decide)
                                              iterate 16 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_16) (S := S4_subgroup_16_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_true hmem0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_false hnot1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_true hmem2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_true hmem2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_false hnot3210 (by native_decide)
                                                )
                                            · have hnot2103 : s4p2103 ∉ G := hcase2103
                                              by_cases hcase2301 : s4p2301 ∈ G
                                              · have hmem2301 : s4p2301 ∈ G := hcase2301
                                                have hmem2103 : s4p2103 ∈ G :=
                                                  mem_of_mul_eq hmem0321 hmem2301 (by native_decide)
                                                exact False.elim (hnot2103 hmem2103)
                                              · have hnot2301 : s4p2301 ∉ G := hcase2301
                                                iterate 3 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_03) (S := S4_subgroup_03_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_true hmem0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                  · have hnot0321 : s4p0321 ∉ G := hcase0321
                                    by_cases hcase1023 : s4p1023 ∈ G
                                    · have hmem1023 : s4p1023 ∈ G := hcase1023
                                      by_cases hcase2301 : s4p2301 ∈ G
                                      · have hmem2301 : s4p2301 ∈ G := hcase2301
                                        have hmem3201 : s4p3201 ∈ G :=
                                          mem_of_mul_eq hmem2301 hmem1023 (by native_decide)
                                        exact False.elim (hnot3201 hmem3201)
                                      · have hnot2301 : s4p2301 ∉ G := hcase2301
                                        by_cases hcase3210 : s4p3210 ∈ G
                                        · have hmem3210 : s4p3210 ∈ G := hcase3210
                                          have hmem2310 : s4p2310 ∈ G :=
                                            mem_of_mul_eq hmem3210 hmem1023 (by native_decide)
                                          exact False.elim (hnot2310 hmem2310)
                                        · have hnot3210 : s4p3210 ∉ G := hcase3210
                                          by_cases hcase2103 : s4p2103 ∈ G
                                          · have hmem2103 : s4p2103 ∈ G := hcase2103
                                            have hmem1203 : s4p1203 ∈ G :=
                                              mem_of_mul_eq hmem2103 hmem1023 (by native_decide)
                                            exact False.elim (hnot1203 hmem1203)
                                          · have hnot2103 : s4p2103 ∉ G := hcase2103
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem1320 : s4p1320 ∈ G :=
                                                mem_of_mul_eq hmem3120 hmem1023 (by native_decide)
                                              exact False.elim (hnot1320 hmem1320)
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              by_cases hcase1032 : s4p1032 ∈ G
                                              · have hmem1032 : s4p1032 ∈ G := hcase1032
                                                have hmem0132 : s4p0132 ∈ G :=
                                                  mem_of_mul_eq hmem1023 hmem1032 (by native_decide)
                                                exact False.elim (hnot0132 hmem0132)
                                              · have hnot1032 : s4p1032 ∉ G := hcase1032
                                                iterate 4 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_04) (S := S4_subgroup_04_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_true hmem1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                    · have hnot1023 : s4p1023 ∉ G := hcase1023
                                      by_cases hcase1032 : s4p1032 ∈ G
                                      · have hmem1032 : s4p1032 ∈ G := hcase1032
                                        by_cases hcase2103 : s4p2103 ∈ G
                                        · have hmem2103 : s4p2103 ∈ G := hcase2103
                                          have hmem1230 : s4p1230 ∈ G :=
                                            mem_of_mul_eq hmem2103 hmem1032 (by native_decide)
                                          exact False.elim (hnot1230 hmem1230)
                                        · have hnot2103 : s4p2103 ∉ G := hcase2103
                                          by_cases hcase3120 : s4p3120 ∈ G
                                          · have hmem3120 : s4p3120 ∈ G := hcase3120
                                            have hmem1302 : s4p1302 ∈ G :=
                                              mem_of_mul_eq hmem3120 hmem1032 (by native_decide)
                                            exact False.elim (hnot1302 hmem1302)
                                          · have hnot3120 : s4p3120 ∉ G := hcase3120
                                            by_cases hcase2301 : s4p2301 ∈ G
                                            · have hmem2301 : s4p2301 ∈ G := hcase2301
                                              have hmem3210 : s4p3210 ∈ G :=
                                                mem_of_mul_eq hmem2301 hmem1032 (by native_decide)
                                              iterate 17 right
                                              left
                                              exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_17) (S := S4_subgroup_17_set)
                                                (by intro σ; rfl)
                                                (by
                                                  intro σ
                                                  rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                  · exact iff_of_true hmem0123 (by native_decide)
                                                  · exact iff_of_false hnot0132 (by native_decide)
                                                  · exact iff_of_false hnot0213 (by native_decide)
                                                  · exact iff_of_false hnot0231 (by native_decide)
                                                  · exact iff_of_false hnot0312 (by native_decide)
                                                  · exact iff_of_false hnot0321 (by native_decide)
                                                  · exact iff_of_false hnot1023 (by native_decide)
                                                  · exact iff_of_true hmem1032 (by native_decide)
                                                  · exact iff_of_false hnot1203 (by native_decide)
                                                  · exact iff_of_false hnot1230 (by native_decide)
                                                  · exact iff_of_false hnot1302 (by native_decide)
                                                  · exact iff_of_false hnot1320 (by native_decide)
                                                  · exact iff_of_false hnot2013 (by native_decide)
                                                  · exact iff_of_false hnot2031 (by native_decide)
                                                  · exact iff_of_false hnot2103 (by native_decide)
                                                  · exact iff_of_false hnot2130 (by native_decide)
                                                  · exact iff_of_true hmem2301 (by native_decide)
                                                  · exact iff_of_false hnot2310 (by native_decide)
                                                  · exact iff_of_false hnot3012 (by native_decide)
                                                  · exact iff_of_false hnot3021 (by native_decide)
                                                  · exact iff_of_false hnot3102 (by native_decide)
                                                  · exact iff_of_false hnot3120 (by native_decide)
                                                  · exact iff_of_false hnot3201 (by native_decide)
                                                  · exact iff_of_true hmem3210 (by native_decide)
                                                )
                                            · have hnot2301 : s4p2301 ∉ G := hcase2301
                                              by_cases hcase3210 : s4p3210 ∈ G
                                              · have hmem3210 : s4p3210 ∈ G := hcase3210
                                                have hmem2301 : s4p2301 ∈ G :=
                                                  mem_of_mul_eq hmem3210 hmem1032 (by native_decide)
                                                exact False.elim (hnot2301 hmem2301)
                                              · have hnot3210 : s4p3210 ∉ G := hcase3210
                                                iterate 5 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_05) (S := S4_subgroup_05_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_true hmem1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                      · have hnot1032 : s4p1032 ∉ G := hcase1032
                                        by_cases hcase2103 : s4p2103 ∈ G
                                        · have hmem2103 : s4p2103 ∈ G := hcase2103
                                          by_cases hcase3210 : s4p3210 ∈ G
                                          · have hmem3210 : s4p3210 ∈ G := hcase3210
                                            have hmem3012 : s4p3012 ∈ G :=
                                              mem_of_mul_eq hmem2103 hmem3210 (by native_decide)
                                            exact False.elim (hnot3012 hmem3012)
                                          · have hnot3210 : s4p3210 ∉ G := hcase3210
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem3102 : s4p3102 ∈ G :=
                                                mem_of_mul_eq hmem2103 hmem3120 (by native_decide)
                                              exact False.elim (hnot3102 hmem3102)
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              by_cases hcase2301 : s4p2301 ∈ G
                                              · have hmem2301 : s4p2301 ∈ G := hcase2301
                                                have hmem0321 : s4p0321 ∈ G :=
                                                  mem_of_mul_eq hmem2103 hmem2301 (by native_decide)
                                                exact False.elim (hnot0321 hmem0321)
                                              · have hnot2301 : s4p2301 ∉ G := hcase2301
                                                iterate 6 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_06) (S := S4_subgroup_06_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_true hmem2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                        · have hnot2103 : s4p2103 ∉ G := hcase2103
                                          by_cases hcase2301 : s4p2301 ∈ G
                                          · have hmem2301 : s4p2301 ∈ G := hcase2301
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              have hmem2031 : s4p2031 ∈ G :=
                                                mem_of_mul_eq hmem3120 hmem2301 (by native_decide)
                                              exact False.elim (hnot2031 hmem2031)
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              by_cases hcase3210 : s4p3210 ∈ G
                                              · have hmem3210 : s4p3210 ∈ G := hcase3210
                                                have hmem1032 : s4p1032 ∈ G :=
                                                  mem_of_mul_eq hmem3210 hmem2301 (by native_decide)
                                                exact False.elim (hnot1032 hmem1032)
                                              · have hnot3210 : s4p3210 ∉ G := hcase3210
                                                iterate 7 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_07) (S := S4_subgroup_07_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_true hmem2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                          · have hnot2301 : s4p2301 ∉ G := hcase2301
                                            by_cases hcase3120 : s4p3120 ∈ G
                                            · have hmem3120 : s4p3120 ∈ G := hcase3120
                                              by_cases hcase3210 : s4p3210 ∈ G
                                              · have hmem3210 : s4p3210 ∈ G := hcase3210
                                                have hmem0213 : s4p0213 ∈ G :=
                                                  mem_of_mul_eq hmem3210 hmem3120 (by native_decide)
                                                exact False.elim (hnot0213 hmem0213)
                                              · have hnot3210 : s4p3210 ∉ G := hcase3210
                                                iterate 8 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_08) (S := S4_subgroup_08_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_true hmem3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )
                                            · have hnot3120 : s4p3120 ∉ G := hcase3120
                                              by_cases hcase3210 : s4p3210 ∈ G
                                              · have hmem3210 : s4p3210 ∈ G := hcase3210
                                                iterate 9 right
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_09) (S := S4_subgroup_09_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_true hmem3210 (by native_decide)
                                                  )
                                              · have hnot3210 : s4p3210 ∉ G := hcase3210
                                                left
                                                exact subgroup_eq_of_mem_iff_finset (H := S4_subgroup_00) (S := S4_subgroup_00_set)
                                                  (by intro σ; rfl)
                                                  (by
                                                    intro σ
                                                    rcases s4_perm_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                                    · exact iff_of_true hmem0123 (by native_decide)
                                                    · exact iff_of_false hnot0132 (by native_decide)
                                                    · exact iff_of_false hnot0213 (by native_decide)
                                                    · exact iff_of_false hnot0231 (by native_decide)
                                                    · exact iff_of_false hnot0312 (by native_decide)
                                                    · exact iff_of_false hnot0321 (by native_decide)
                                                    · exact iff_of_false hnot1023 (by native_decide)
                                                    · exact iff_of_false hnot1032 (by native_decide)
                                                    · exact iff_of_false hnot1203 (by native_decide)
                                                    · exact iff_of_false hnot1230 (by native_decide)
                                                    · exact iff_of_false hnot1302 (by native_decide)
                                                    · exact iff_of_false hnot1320 (by native_decide)
                                                    · exact iff_of_false hnot2013 (by native_decide)
                                                    · exact iff_of_false hnot2031 (by native_decide)
                                                    · exact iff_of_false hnot2103 (by native_decide)
                                                    · exact iff_of_false hnot2130 (by native_decide)
                                                    · exact iff_of_false hnot2301 (by native_decide)
                                                    · exact iff_of_false hnot2310 (by native_decide)
                                                    · exact iff_of_false hnot3012 (by native_decide)
                                                    · exact iff_of_false hnot3021 (by native_decide)
                                                    · exact iff_of_false hnot3102 (by native_decide)
                                                    · exact iff_of_false hnot3120 (by native_decide)
                                                    · exact iff_of_false hnot3201 (by native_decide)
                                                    · exact iff_of_false hnot3210 (by native_decide)
                                                  )

end FullN4

/-- Full `n = 4` Q2nono theorem, dispatching all thirty subgroups of `S₄`. -/
theorem Q2NonoConjecture_at_n_eq_4_full :
    ∀ (G : Subgroup (Equiv.Perm (Fin 4))),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hGne hRep
  rcases FullN4.s4_subgroup_classification G with hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG | hG
  · exact False.elim (hGne (by rw [hG, FullN4.S4_subgroup_00_eq_bot]))
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_01
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_02
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_03
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_04
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_05
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_06
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_07
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_08
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_09
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_10
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_11
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_12
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_13
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_14
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_15
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_16
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_17
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_18
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_19
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_20
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_21
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_22
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_23
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_24
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_25
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_26
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_27
  · rw [hG] at hRep
    exact False.elim (FullN4.not_representable_S4_subgroup_28 hRep)
  · rw [hG]
    exact FullN4.NoNoRepresentable_S4_subgroup_29

end PermGroupBoolean.Q2nono
