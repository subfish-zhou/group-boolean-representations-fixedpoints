/-
# Q2nono/BridgesLayer5C_Sym67ExactReserveFamilies.lean

Round 9a extension of the exact setwise reserve certificate table to named
subgroups of `Sym(Fin 6)` and `Sym(Fin 7)`.

The format deliberately matches `BridgesLayer5C_ExactReserveFamilies`: every
positive certificate was first checked by Sage, then rechecked in Lean by a
finite `native_decide` stabilizer equality over the ambient symmetric group.
-/

import PermGroupBoolean.Q2nono.BridgesLayer5C_ExactReserveFamilies

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

/-! ## Additional finite-audit helpers -/

def cyclicListOf {n : ℕ} (g : Perm n) (k : ℕ) : List (Perm n) :=
  (List.range k).map (fun i => g ^ i)

def cyclicSetOf {n : ℕ} (g : Perm n) (k : ℕ) : Finset (Perm n) :=
  (cyclicListOf g k).toFinset

def pointwiseStabilizer {n : ℕ} (T : Finset (Fin n)) : Subgroup (Perm n) where
  carrier := {σ | ∀ i ∈ T, σ i = i}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb i hi
    rw [Equiv.Perm.mul_apply, hb i hi, ha i hi]
  inv_mem' := by
    intro a ha i hi
    exact Equiv.Perm.inv_eq_iff_eq.mpr (ha i hi).symm

def closureStep {α : Type} [Group α] [DecidableEq α] (L : List α) : List α :=
  (1 :: (L ++ L.map (fun a => a⁻¹) ++
    L.flatMap (fun a => L.map (fun b => a * b)))).eraseDups

def closureList {α : Type} [Group α] [DecidableEq α] : ℕ → List α → List α
  | 0, L => L.eraseDups
  | k + 1, L => closureList k (closureStep L)

/-! ## Basic permutations in degrees 6 and 7 -/

def c3_6a : Perm 6 := Equiv.swap 0 1 * Equiv.swap 1 2
def c3_6b : Perm 6 := Equiv.swap 3 4 * Equiv.swap 4 5
def c4_6a : Perm 6 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
def c5_6a : Perm 6 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def c3_7a : Perm 7 := Equiv.swap 0 1 * Equiv.swap 1 2
def c3_7b : Perm 7 := Equiv.swap 3 4 * Equiv.swap 4 5
def c4_7a : Perm 7 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
def c5_7a : Perm 7 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
def c6_7a : Perm 7 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 *
    Equiv.swap 3 4 * Equiv.swap 4 5

/-! ## Degree 6: cyclic witnesses -/

def S6_C2Trans01_list : List (Perm 6) :=
  cyclicListOf (Equiv.swap 0 1 : Perm 6) 2

def S6_C2Trans01_set : Finset (Perm 6) :=
  S6_C2Trans01_list.toFinset

def S6_C2Trans01 : Subgroup (Perm 6) :=
  subgroupOfFinset S6_C2Trans01_set
    (by native_decide)
    (mul_mem_of_list_audit S6_C2Trans01_list (by native_decide))
    (inv_mem_of_list_audit S6_C2Trans01_list (by native_decide))

def S6_C2Trans01_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [5, 6, 8, 24, 32]

theorem S6_C2Trans01_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_C2Trans01_reserve = S6_C2Trans01_reserve ↔
        σ ∈ S6_C2Trans01_set :=
  by native_decide

theorem S6_C2Trans01_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_C2Trans01_reserve ↔
      σ ∈ S6_C2Trans01 := by
  intro σ
  change concreteSmulSet σ S6_C2Trans01_reserve = S6_C2Trans01_reserve ↔
    σ ∈ S6_C2Trans01_set
  exact S6_C2Trans01_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_C2Trans01 :
    ExactSetwiseReserve S6_C2Trans01 :=
  exactSetwiseReserve_of_stab_iff
    S6_C2Trans01 S6_C2Trans01_reserve S6_C2Trans01_stab_iff

def S6_C2Double_gen : Perm 6 :=
  (Equiv.swap 0 1) * (Equiv.swap 2 3)

def S6_C2Double_list : List (Perm 6) :=
  cyclicListOf S6_C2Double_gen 2

def S6_C2Double_set : Finset (Perm 6) :=
  S6_C2Double_list.toFinset

def S6_C2Double : Subgroup (Perm 6) :=
  subgroupOfFinset S6_C2Double_set
    (by native_decide)
    (mul_mem_of_list_audit S6_C2Double_list (by native_decide))
    (inv_mem_of_list_audit S6_C2Double_list (by native_decide))

def S6_C2Double_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [1, 2, 21, 26]

theorem S6_C2Double_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_C2Double_reserve = S6_C2Double_reserve ↔
        σ ∈ S6_C2Double_set :=
  by native_decide

theorem S6_C2Double_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_C2Double_reserve ↔
      σ ∈ S6_C2Double := by
  intro σ
  change concreteSmulSet σ S6_C2Double_reserve = S6_C2Double_reserve ↔
    σ ∈ S6_C2Double_set
  exact S6_C2Double_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_C2Double :
    ExactSetwiseReserve S6_C2Double :=
  exactSetwiseReserve_of_stab_iff
    S6_C2Double S6_C2Double_reserve S6_C2Double_stab_iff

def S6_C3Diag33_gen : Perm 6 :=
  c3_6a * c3_6b

def S6_C3Diag33_list : List (Perm 6) :=
  cyclicListOf S6_C3Diag33_gen 3

def S6_C3Diag33_set : Finset (Perm 6) :=
  S6_C3Diag33_list.toFinset

def S6_C3Diag33 : Subgroup (Perm 6) :=
  subgroupOfFinset S6_C3Diag33_set
    (by native_decide)
    (mul_mem_of_list_audit S6_C3Diag33_list (by native_decide))
    (inv_mem_of_list_audit S6_C3Diag33_list (by native_decide))

def S6_C3Diag33_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [9, 11, 18, 22, 36, 37]

theorem S6_C3Diag33_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_C3Diag33_reserve = S6_C3Diag33_reserve ↔
        σ ∈ S6_C3Diag33_set :=
  by native_decide

theorem S6_C3Diag33_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_C3Diag33_reserve ↔
      σ ∈ S6_C3Diag33 := by
  intro σ
  change concreteSmulSet σ S6_C3Diag33_reserve = S6_C3Diag33_reserve ↔
    σ ∈ S6_C3Diag33_set
  exact S6_C3Diag33_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_C3Diag33 :
    ExactSetwiseReserve S6_C3Diag33 :=
  exactSetwiseReserve_of_stab_iff
    S6_C3Diag33 S6_C3Diag33_reserve S6_C3Diag33_stab_iff

def S6_C4Twist42_gen : Perm 6 :=
  c4_6a * Equiv.swap 4 5

def S6_C4Twist42_list : List (Perm 6) :=
  cyclicListOf S6_C4Twist42_gen 4

def S6_C4Twist42_set : Finset (Perm 6) :=
  S6_C4Twist42_list.toFinset

def S6_C4Twist42 : Subgroup (Perm 6) :=
  subgroupOfFinset S6_C4Twist42_set
    (by native_decide)
    (mul_mem_of_list_audit S6_C4Twist42_list (by native_decide))
    (inv_mem_of_list_audit S6_C4Twist42_list (by native_decide))

def S6_C4Twist42_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [17, 19, 20, 28, 34, 38, 40, 41]

theorem S6_C4Twist42_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_C4Twist42_reserve = S6_C4Twist42_reserve ↔
        σ ∈ S6_C4Twist42_set :=
  by native_decide

theorem S6_C4Twist42_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_C4Twist42_reserve ↔
      σ ∈ S6_C4Twist42 := by
  intro σ
  change concreteSmulSet σ S6_C4Twist42_reserve = S6_C4Twist42_reserve ↔
    σ ∈ S6_C4Twist42_set
  exact S6_C4Twist42_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_C4Twist42 :
    ExactSetwiseReserve S6_C4Twist42 :=
  exactSetwiseReserve_of_stab_iff
    S6_C4Twist42 S6_C4Twist42_reserve S6_C4Twist42_stab_iff

/-! ## Degree 6: dihedral and point-stabilizer witnesses -/

def S6_S3Fix345 : Subgroup (Perm 6) where
  carrier := {σ | σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    constructor
    · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
    constructor
    · rw [Equiv.Perm.mul_apply, hb.2.1, ha.2.1]
    · rw [Equiv.Perm.mul_apply, hb.2.2, ha.2.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.1.symm
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.2.symm

def S6_S3Fix345_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [9, 10, 12, 16]

theorem S6_S3Fix345_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_S3Fix345_reserve = S6_S3Fix345_reserve ↔
      σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 := by
  native_decide

theorem S6_S3Fix345_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_S3Fix345_reserve ↔
      σ ∈ S6_S3Fix345 := by
  intro σ
  change concreteSmulSet σ S6_S3Fix345_reserve = S6_S3Fix345_reserve ↔
    σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5
  exact S6_S3Fix345_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_S3Fix345 :
    ExactSetwiseReserve S6_S3Fix345 :=
  exactSetwiseReserve_of_stab_iff
    S6_S3Fix345 S6_S3Fix345_reserve S6_S3Fix345_stab_iff

def S6_S4Fix45 : Subgroup (Perm 6) where
  carrier := {σ | σ 4 = 4 ∧ σ 5 = 5}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    constructor
    · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
    · rw [Equiv.Perm.mul_apply, hb.2, ha.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.symm

def S6_S4Fix45_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [17, 18, 20, 24]

theorem S6_S4Fix45_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_S4Fix45_reserve = S6_S4Fix45_reserve ↔
      σ 4 = 4 ∧ σ 5 = 5 := by
  native_decide

theorem S6_S4Fix45_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_S4Fix45_reserve ↔
      σ ∈ S6_S4Fix45 := by
  intro σ
  change concreteSmulSet σ S6_S4Fix45_reserve = S6_S4Fix45_reserve ↔
    σ 4 = 4 ∧ σ 5 = 5
  exact S6_S4Fix45_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_S4Fix45 :
    ExactSetwiseReserve S6_S4Fix45 :=
  exactSetwiseReserve_of_stab_iff
    S6_S4Fix45 S6_S4Fix45_reserve S6_S4Fix45_stab_iff

def S6_S5Fix5 : Subgroup (Perm 6) where
  carrier := {σ | σ 5 = 5}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

def S6_S5Fix5_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [1, 2, 4, 8, 16]

theorem S6_S5Fix5_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_S5Fix5_reserve = S6_S5Fix5_reserve ↔
      σ 5 = 5 := by
  native_decide

theorem S6_S5Fix5_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_S5Fix5_reserve ↔
      σ ∈ S6_S5Fix5 := by
  intro σ
  change concreteSmulSet σ S6_S5Fix5_reserve = S6_S5Fix5_reserve ↔
    σ 5 = 5
  exact S6_S5Fix5_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_S5Fix5 :
    ExactSetwiseReserve S6_S5Fix5 :=
  exactSetwiseReserve_of_stab_iff
    S6_S5Fix5 S6_S5Fix5_reserve S6_S5Fix5_stab_iff

def S6_D4Fix45_list : List (Perm 6) :=
  dihedralList c4_6a (Equiv.swap 1 3) 4

def S6_D4Fix45_set : Finset (Perm 6) :=
  S6_D4Fix45_list.toFinset

def S6_D4Fix45 : Subgroup (Perm 6) :=
  subgroupOfFinset S6_D4Fix45_set
    (by native_decide)
    (mul_mem_of_list_audit S6_D4Fix45_list (by native_decide))
    (inv_mem_of_list_audit S6_D4Fix45_list (by native_decide))

def S6_D4Fix45_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [3, 6, 9, 12, 16]

theorem S6_D4Fix45_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_D4Fix45_reserve = S6_D4Fix45_reserve ↔
        σ ∈ S6_D4Fix45_set :=
  by native_decide

theorem S6_D4Fix45_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_D4Fix45_reserve ↔
      σ ∈ S6_D4Fix45 := by
  intro σ
  change concreteSmulSet σ S6_D4Fix45_reserve = S6_D4Fix45_reserve ↔
    σ ∈ S6_D4Fix45_set
  exact S6_D4Fix45_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_D4Fix45 :
    ExactSetwiseReserve S6_D4Fix45 :=
  exactSetwiseReserve_of_stab_iff
    S6_D4Fix45 S6_D4Fix45_reserve S6_D4Fix45_stab_iff

def S6_D5Fix5_list : List (Perm 6) :=
  dihedralList c5_6a ((Equiv.swap 1 4) * (Equiv.swap 2 3)) 5

def S6_D5Fix5_set : Finset (Perm 6) :=
  S6_D5Fix5_list.toFinset

def S6_D5Fix5 : Subgroup (Perm 6) :=
  subgroupOfFinset S6_D5Fix5_set
    (by native_decide)
    (mul_mem_of_list_audit S6_D5Fix5_list (by native_decide))
    (inv_mem_of_list_audit S6_D5Fix5_list (by native_decide))

def S6_D5Fix5_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [3, 6, 12, 17, 24]

theorem S6_D5Fix5_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_D5Fix5_reserve = S6_D5Fix5_reserve ↔
        σ ∈ S6_D5Fix5_set :=
  by native_decide

theorem S6_D5Fix5_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_D5Fix5_reserve ↔
      σ ∈ S6_D5Fix5 := by
  intro σ
  change concreteSmulSet σ S6_D5Fix5_reserve = S6_D5Fix5_reserve ↔
    σ ∈ S6_D5Fix5_set
  exact S6_D5Fix5_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_D5Fix5 :
    ExactSetwiseReserve S6_D5Fix5 :=
  exactSetwiseReserve_of_stab_iff
    S6_D5Fix5 S6_D5Fix5_reserve S6_D5Fix5_stab_iff

def S6_D6Regular_list : List (Perm 6) :=
  dihedralList (finRotate 6 : Perm 6)
    ((Equiv.swap 1 5) * (Equiv.swap 2 4)) 6

def S6_D6Regular_set : Finset (Perm 6) :=
  S6_D6Regular_list.toFinset

def S6_D6Regular : Subgroup (Perm 6) :=
  subgroupOfFinset S6_D6Regular_set
    (by native_decide)
    (mul_mem_of_list_audit S6_D6Regular_list (by native_decide))
    (inv_mem_of_list_audit S6_D6Regular_list (by native_decide))

def S6_D6Regular_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [3, 6, 12, 24, 33, 48]

theorem S6_D6Regular_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ S6_D6Regular_reserve = S6_D6Regular_reserve ↔
        σ ∈ S6_D6Regular_set :=
  by native_decide

theorem S6_D6Regular_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_D6Regular_reserve ↔
      σ ∈ S6_D6Regular := by
  intro σ
  change concreteSmulSet σ S6_D6Regular_reserve = S6_D6Regular_reserve ↔
    σ ∈ S6_D6Regular_set
  exact S6_D6Regular_smulSet_iff σ

theorem ExactSetwiseReserve_of_S6_D6Regular :
    ExactSetwiseReserve S6_D6Regular :=
  exactSetwiseReserve_of_stab_iff
    S6_D6Regular S6_D6Regular_reserve S6_D6Regular_stab_iff

/-! ## Degree 6: transitive `A5 ≃ PSL(2,5)` witness -/

def S6_PSL25_inversion : Perm 6 :=
  (Equiv.swap 0 5) * (Equiv.swap 1 4)

def S6_PSL25A5_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [7, 14, 19, 25, 28, 37, 41, 42, 50, 52]

theorem S6_PSL25_generators_preserve :
    concreteSmulSet c5_6a S6_PSL25A5_reserve = S6_PSL25A5_reserve ∧
    concreteSmulSet S6_PSL25_inversion S6_PSL25A5_reserve =
      S6_PSL25A5_reserve :=
  by native_decide

noncomputable def S6_PSL25A5 : Subgroup (Perm 6) :=
  (naturalBoolAction 6).stab S6_PSL25A5_reserve

theorem S6_PSL25A5_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab S6_PSL25A5_reserve ↔
      σ ∈ S6_PSL25A5 := by
  intro σ
  rfl

theorem ExactSetwiseReserve_of_S6_PSL25A5 :
    ExactSetwiseReserve S6_PSL25A5 :=
  exactSetwiseReserve_of_stab_iff
    S6_PSL25A5 S6_PSL25A5_reserve S6_PSL25A5_stab_iff

/-! ## Degree 7: cyclic witnesses -/

def S7_C2Trans01_list : List (Perm 7) :=
  cyclicListOf (Equiv.swap 0 1 : Perm 7) 2

def S7_C2Trans01_set : Finset (Perm 7) :=
  S7_C2Trans01_list.toFinset

def S7_C2Trans01 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_C2Trans01_set
    (by native_decide)
    (mul_mem_of_list_audit S7_C2Trans01_list (by native_decide))
    (inv_mem_of_list_audit S7_C2Trans01_list (by native_decide))

def S7_C2Trans01_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [4, 24, 41, 42]

theorem S7_C2Trans01_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_C2Trans01_reserve = S7_C2Trans01_reserve ↔
        σ ∈ S7_C2Trans01_set :=
  by native_decide

theorem S7_C2Trans01_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_C2Trans01_reserve ↔
      σ ∈ S7_C2Trans01 := by
  intro σ
  change concreteSmulSet σ S7_C2Trans01_reserve = S7_C2Trans01_reserve ↔
    σ ∈ S7_C2Trans01_set
  exact S7_C2Trans01_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_C2Trans01 :
    ExactSetwiseReserve S7_C2Trans01 :=
  exactSetwiseReserve_of_stab_iff
    S7_C2Trans01 S7_C2Trans01_reserve S7_C2Trans01_stab_iff

def S7_C2Double_gen : Perm 7 :=
  (Equiv.swap 0 1) * (Equiv.swap 2 3)

def S7_C2Double_list : List (Perm 7) :=
  cyclicListOf S7_C2Double_gen 2

def S7_C2Double_set : Finset (Perm 7) :=
  S7_C2Double_list.toFinset

def S7_C2Double : Subgroup (Perm 7) :=
  subgroupOfFinset S7_C2Double_set
    (by native_decide)
    (mul_mem_of_list_audit S7_C2Double_list (by native_decide))
    (inv_mem_of_list_audit S7_C2Double_list (by native_decide))

def S7_C2Double_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [17, 18, 37, 42]

theorem S7_C2Double_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_C2Double_reserve = S7_C2Double_reserve ↔
        σ ∈ S7_C2Double_set :=
  by native_decide

theorem S7_C2Double_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_C2Double_reserve ↔
      σ ∈ S7_C2Double := by
  intro σ
  change concreteSmulSet σ S7_C2Double_reserve = S7_C2Double_reserve ↔
    σ ∈ S7_C2Double_set
  exact S7_C2Double_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_C2Double :
    ExactSetwiseReserve S7_C2Double :=
  exactSetwiseReserve_of_stab_iff
    S7_C2Double S7_C2Double_reserve S7_C2Double_stab_iff

def S7_C3Diag33Fix6_gen : Perm 7 :=
  c3_7a * c3_7b

def S7_C3Diag33Fix6_list : List (Perm 7) :=
  cyclicListOf S7_C3Diag33Fix6_gen 3

def S7_C3Diag33Fix6_set : Finset (Perm 7) :=
  S7_C3Diag33Fix6_list.toFinset

def S7_C3Diag33Fix6 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_C3Diag33Fix6_set
    (by native_decide)
    (mul_mem_of_list_audit S7_C3Diag33Fix6_list (by native_decide))
    (inv_mem_of_list_audit S7_C3Diag33Fix6_list (by native_decide))

def S7_C3Diag33Fix6_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [9, 11, 18, 22, 36, 37]

theorem S7_C3Diag33Fix6_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_C3Diag33Fix6_reserve = S7_C3Diag33Fix6_reserve ↔
        σ ∈ S7_C3Diag33Fix6_set :=
  by native_decide

theorem S7_C3Diag33Fix6_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_C3Diag33Fix6_reserve ↔
      σ ∈ S7_C3Diag33Fix6 := by
  intro σ
  change concreteSmulSet σ S7_C3Diag33Fix6_reserve = S7_C3Diag33Fix6_reserve ↔
    σ ∈ S7_C3Diag33Fix6_set
  exact S7_C3Diag33Fix6_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_C3Diag33Fix6 :
    ExactSetwiseReserve S7_C3Diag33Fix6 :=
  exactSetwiseReserve_of_stab_iff
    S7_C3Diag33Fix6 S7_C3Diag33Fix6_reserve S7_C3Diag33Fix6_stab_iff

def S7_C4Twist42Fix6_gen : Perm 7 :=
  c4_7a * Equiv.swap 4 5

def S7_C4Twist42Fix6_list : List (Perm 7) :=
  cyclicListOf S7_C4Twist42Fix6_gen 4

def S7_C4Twist42Fix6_set : Finset (Perm 7) :=
  S7_C4Twist42Fix6_list.toFinset

def S7_C4Twist42Fix6 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_C4Twist42Fix6_set
    (by native_decide)
    (mul_mem_of_list_audit S7_C4Twist42Fix6_list (by native_decide))
    (inv_mem_of_list_audit S7_C4Twist42Fix6_list (by native_decide))

def S7_C4Twist42Fix6_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [17, 19, 20, 28, 34, 38, 40, 41]

theorem S7_C4Twist42Fix6_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_C4Twist42Fix6_reserve = S7_C4Twist42Fix6_reserve ↔
        σ ∈ S7_C4Twist42Fix6_set :=
  by native_decide

theorem S7_C4Twist42Fix6_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_C4Twist42Fix6_reserve ↔
      σ ∈ S7_C4Twist42Fix6 := by
  intro σ
  change concreteSmulSet σ S7_C4Twist42Fix6_reserve = S7_C4Twist42Fix6_reserve ↔
    σ ∈ S7_C4Twist42Fix6_set
  exact S7_C4Twist42Fix6_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_C4Twist42Fix6 :
    ExactSetwiseReserve S7_C4Twist42Fix6 :=
  exactSetwiseReserve_of_stab_iff
    S7_C4Twist42Fix6 S7_C4Twist42Fix6_reserve S7_C4Twist42Fix6_stab_iff

def S7_C6Fix6_list : List (Perm 7) :=
  cyclicListOf c6_7a 6

def S7_C6Fix6_set : Finset (Perm 7) :=
  S7_C6Fix6_list.toFinset

def S7_C6Fix6 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_C6Fix6_set
    (by native_decide)
    (mul_mem_of_list_audit S7_C6Fix6_list (by native_decide))
    (inv_mem_of_list_audit S7_C6Fix6_list (by native_decide))

def S7_C6Fix6_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 11, 12, 22, 24, 25, 33, 37, 44, 48, 50]

theorem S7_C6Fix6_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_C6Fix6_reserve = S7_C6Fix6_reserve ↔
        σ ∈ S7_C6Fix6_set :=
  by native_decide

theorem S7_C6Fix6_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_C6Fix6_reserve ↔
      σ ∈ S7_C6Fix6 := by
  intro σ
  change concreteSmulSet σ S7_C6Fix6_reserve = S7_C6Fix6_reserve ↔
    σ ∈ S7_C6Fix6_set
  exact S7_C6Fix6_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_C6Fix6 :
    ExactSetwiseReserve S7_C6Fix6 :=
  exactSetwiseReserve_of_stab_iff
    S7_C6Fix6 S7_C6Fix6_reserve S7_C6Fix6_stab_iff

/-! ## Degree 7: dihedral and point-stabilizer witnesses -/

def S7_S3Fix3456 : Subgroup (Perm 7) where
  carrier := {σ | σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    constructor
    · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
    constructor
    · rw [Equiv.Perm.mul_apply, hb.2.1, ha.2.1]
    constructor
    · rw [Equiv.Perm.mul_apply, hb.2.2.1, ha.2.2.1]
    · rw [Equiv.Perm.mul_apply, hb.2.2.2, ha.2.2.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.1.symm
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.2.1.symm
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.2.2.symm

def S7_S3Fix3456_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [9, 10, 12, 16, 48]

theorem S7_S3Fix3456_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_S3Fix3456_reserve = S7_S3Fix3456_reserve ↔
      σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6 := by
  native_decide

theorem S7_S3Fix3456_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_S3Fix3456_reserve ↔
      σ ∈ S7_S3Fix3456 := by
  intro σ
  change concreteSmulSet σ S7_S3Fix3456_reserve = S7_S3Fix3456_reserve ↔
    σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6
  exact S7_S3Fix3456_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_S3Fix3456 :
    ExactSetwiseReserve S7_S3Fix3456 :=
  exactSetwiseReserve_of_stab_iff
    S7_S3Fix3456 S7_S3Fix3456_reserve S7_S3Fix3456_stab_iff

def S7_S4Fix456 : Subgroup (Perm 7) where
  carrier := {σ | σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    constructor
    · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
    constructor
    · rw [Equiv.Perm.mul_apply, hb.2.1, ha.2.1]
    · rw [Equiv.Perm.mul_apply, hb.2.2, ha.2.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.1.symm
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.2.symm

def S7_S4Fix456_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [17, 18, 20, 24, 32]

theorem S7_S4Fix456_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_S4Fix456_reserve = S7_S4Fix456_reserve ↔
      σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6 := by
  native_decide

theorem S7_S4Fix456_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_S4Fix456_reserve ↔
      σ ∈ S7_S4Fix456 := by
  intro σ
  change concreteSmulSet σ S7_S4Fix456_reserve = S7_S4Fix456_reserve ↔
    σ 4 = 4 ∧ σ 5 = 5 ∧ σ 6 = 6
  exact S7_S4Fix456_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_S4Fix456 :
    ExactSetwiseReserve S7_S4Fix456 :=
  exactSetwiseReserve_of_stab_iff
    S7_S4Fix456 S7_S4Fix456_reserve S7_S4Fix456_stab_iff

def S7_S5Fix56 : Subgroup (Perm 7) where
  carrier := {σ | σ 5 = 5 ∧ σ 6 = 6}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    constructor
    · rw [Equiv.Perm.mul_apply, hb.1, ha.1]
    · rw [Equiv.Perm.mul_apply, hb.2, ha.2]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    constructor
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
    · exact Equiv.Perm.inv_eq_iff_eq.mpr ha.2.symm

def S7_S5Fix56_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [33, 34, 36, 40, 48]

theorem S7_S5Fix56_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_S5Fix56_reserve = S7_S5Fix56_reserve ↔
      σ 5 = 5 ∧ σ 6 = 6 := by
  native_decide

theorem S7_S5Fix56_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_S5Fix56_reserve ↔
      σ ∈ S7_S5Fix56 := by
  intro σ
  change concreteSmulSet σ S7_S5Fix56_reserve = S7_S5Fix56_reserve ↔
    σ 5 = 5 ∧ σ 6 = 6
  exact S7_S5Fix56_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_S5Fix56 :
    ExactSetwiseReserve S7_S5Fix56 :=
  exactSetwiseReserve_of_stab_iff
    S7_S5Fix56 S7_S5Fix56_reserve S7_S5Fix56_stab_iff

def S7_S6Fix6 : Subgroup (Perm 7) where
  carrier := {σ | σ 6 = 6}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

def S7_S6Fix6_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [1, 2, 4, 8, 16, 32]

theorem S7_S6Fix6_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_S6Fix6_reserve = S7_S6Fix6_reserve ↔
      σ 6 = 6 := by
  native_decide

theorem S7_S6Fix6_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_S6Fix6_reserve ↔
      σ ∈ S7_S6Fix6 := by
  intro σ
  change concreteSmulSet σ S7_S6Fix6_reserve = S7_S6Fix6_reserve ↔
    σ 6 = 6
  exact S7_S6Fix6_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_S6Fix6 :
    ExactSetwiseReserve S7_S6Fix6 :=
  exactSetwiseReserve_of_stab_iff
    S7_S6Fix6 S7_S6Fix6_reserve S7_S6Fix6_stab_iff

abbrev S7_D3Fix3456 : Subgroup (Perm 7) :=
  S7_S3Fix3456

theorem ExactSetwiseReserve_of_S7_D3Fix3456 :
    ExactSetwiseReserve S7_D3Fix3456 :=
  ExactSetwiseReserve_of_S7_S3Fix3456

def S7_D4Fix456_list : List (Perm 7) :=
  dihedralList c4_7a (Equiv.swap 1 3) 4

def S7_D4Fix456_set : Finset (Perm 7) :=
  S7_D4Fix456_list.toFinset

def S7_D4Fix456 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_D4Fix456_set
    (by native_decide)
    (mul_mem_of_list_audit S7_D4Fix456_list (by native_decide))
    (inv_mem_of_list_audit S7_D4Fix456_list (by native_decide))

def S7_D4Fix456_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 9, 12, 16, 48]

theorem S7_D4Fix456_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_D4Fix456_reserve = S7_D4Fix456_reserve ↔
        σ ∈ S7_D4Fix456_set :=
  by native_decide

theorem S7_D4Fix456_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_D4Fix456_reserve ↔
      σ ∈ S7_D4Fix456 := by
  intro σ
  change concreteSmulSet σ S7_D4Fix456_reserve = S7_D4Fix456_reserve ↔
    σ ∈ S7_D4Fix456_set
  exact S7_D4Fix456_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_D4Fix456 :
    ExactSetwiseReserve S7_D4Fix456 :=
  exactSetwiseReserve_of_stab_iff
    S7_D4Fix456 S7_D4Fix456_reserve S7_D4Fix456_stab_iff

def S7_D5Fix56_list : List (Perm 7) :=
  dihedralList c5_7a ((Equiv.swap 1 4) * (Equiv.swap 2 3)) 5

def S7_D5Fix56_set : Finset (Perm 7) :=
  S7_D5Fix56_list.toFinset

def S7_D5Fix56 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_D5Fix56_set
    (by native_decide)
    (mul_mem_of_list_audit S7_D5Fix56_list (by native_decide))
    (inv_mem_of_list_audit S7_D5Fix56_list (by native_decide))

def S7_D5Fix56_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 12, 17, 24, 32]

theorem S7_D5Fix56_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_D5Fix56_reserve = S7_D5Fix56_reserve ↔
        σ ∈ S7_D5Fix56_set :=
  by native_decide

theorem S7_D5Fix56_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_D5Fix56_reserve ↔
      σ ∈ S7_D5Fix56 := by
  intro σ
  change concreteSmulSet σ S7_D5Fix56_reserve = S7_D5Fix56_reserve ↔
    σ ∈ S7_D5Fix56_set
  exact S7_D5Fix56_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_D5Fix56 :
    ExactSetwiseReserve S7_D5Fix56 :=
  exactSetwiseReserve_of_stab_iff
    S7_D5Fix56 S7_D5Fix56_reserve S7_D5Fix56_stab_iff

def S7_D6Fix6_list : List (Perm 7) :=
  dihedralList c6_7a ((Equiv.swap 1 5) * (Equiv.swap 2 4)) 6

def S7_D6Fix6_set : Finset (Perm 7) :=
  S7_D6Fix6_list.toFinset

def S7_D6Fix6 : Subgroup (Perm 7) :=
  subgroupOfFinset S7_D6Fix6_set
    (by native_decide)
    (mul_mem_of_list_audit S7_D6Fix6_list (by native_decide))
    (inv_mem_of_list_audit S7_D6Fix6_list (by native_decide))

def S7_D6Fix6_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 12, 24, 33, 48]

theorem S7_D6Fix6_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_D6Fix6_reserve = S7_D6Fix6_reserve ↔
        σ ∈ S7_D6Fix6_set :=
  by native_decide

theorem S7_D6Fix6_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_D6Fix6_reserve ↔
      σ ∈ S7_D6Fix6 := by
  intro σ
  change concreteSmulSet σ S7_D6Fix6_reserve = S7_D6Fix6_reserve ↔
    σ ∈ S7_D6Fix6_set
  exact S7_D6Fix6_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_D6Fix6 :
    ExactSetwiseReserve S7_D6Fix6 :=
  exactSetwiseReserve_of_stab_iff
    S7_D6Fix6 S7_D6Fix6_reserve S7_D6Fix6_stab_iff

def S7_D7Regular_list : List (Perm 7) :=
  dihedralList (finRotate 7 : Perm 7)
    ((Equiv.swap 1 6) * (Equiv.swap 2 5) * (Equiv.swap 3 4)) 7

def S7_D7Regular_set : Finset (Perm 7) :=
  S7_D7Regular_list.toFinset

def S7_D7Regular : Subgroup (Perm 7) :=
  subgroupOfFinset S7_D7Regular_set
    (by native_decide)
    (mul_mem_of_list_audit S7_D7Regular_list (by native_decide))
    (inv_mem_of_list_audit S7_D7Regular_list (by native_decide))

def S7_D7Regular_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 12, 24, 48, 65, 96]

theorem S7_D7Regular_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ S7_D7Regular_reserve = S7_D7Regular_reserve ↔
        σ ∈ S7_D7Regular_set :=
  by native_decide

theorem S7_D7Regular_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_D7Regular_reserve ↔
      σ ∈ S7_D7Regular := by
  intro σ
  change concreteSmulSet σ S7_D7Regular_reserve = S7_D7Regular_reserve ↔
    σ ∈ S7_D7Regular_set
  exact S7_D7Regular_smulSet_iff σ

theorem ExactSetwiseReserve_of_S7_D7Regular :
    ExactSetwiseReserve S7_D7Regular :=
  exactSetwiseReserve_of_stab_iff
    S7_D7Regular S7_D7Regular_reserve S7_D7Regular_stab_iff

/-! ## Degree 7: Fano-plane `PSL(2,7) ≃ GL(3,2)` witness -/

def S7_FanoLines_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [7, 25, 42, 52, 76, 82, 97]

def S7_FanoA : Perm 7 :=
  (Equiv.swap 3 4) * (Equiv.swap 5 6)

def S7_FanoB : Perm 7 :=
  (Equiv.swap 0 1) * (Equiv.swap 1 3) *
    (Equiv.swap 2 5) * (Equiv.swap 5 4)

theorem S7_Fano_generators_preserve :
    concreteSmulSet S7_FanoA S7_FanoLines_reserve = S7_FanoLines_reserve ∧
    concreteSmulSet S7_FanoB S7_FanoLines_reserve = S7_FanoLines_reserve := by
  native_decide

noncomputable def S7_PSL27 : Subgroup (Perm 7) :=
  (naturalBoolAction 7).stab S7_FanoLines_reserve

theorem S7_PSL27_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab S7_FanoLines_reserve ↔
      σ ∈ S7_PSL27 := by
  intro σ
  rfl

theorem ExactSetwiseReserve_of_S7_PSL27 :
    ExactSetwiseReserve S7_PSL27 :=
  exactSetwiseReserve_of_stab_iff
    S7_PSL27 S7_FanoLines_reserve S7_PSL27_stab_iff

/-! ## Top groups in the new degrees -/

theorem ExactSetwiseReserve_of_S6_top :
    ExactSetwiseReserve (⊤ : Subgroup (Perm 6)) :=
  exactSetwiseReserve_top 6

theorem ExactSetwiseReserve_of_S7_top :
    ExactSetwiseReserve (⊤ : Subgroup (Perm 7)) :=
  exactSetwiseReserve_top 7

/-! ## Axiom-audit sentinels -/

#print axioms ExactSetwiseReserve_of_S6_C4Twist42
#print axioms ExactSetwiseReserve_of_S7_D7Regular
#print axioms ExactSetwiseReserve_of_S7_PSL27

end PermGroupBoolean.Q2nono
