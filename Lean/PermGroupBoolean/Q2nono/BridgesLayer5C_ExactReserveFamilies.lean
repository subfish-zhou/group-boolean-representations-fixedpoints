/-
# Q2nono/BridgesLayer5C_ExactReserveFamilies.lean

Concrete exact setwise reserve certificates for named small permutation
families.  Each certificate is a finite `native_decide` audit:

* the named subgroup is carried by an explicit finite set of permutations;
* the reserve is an explicit finite family of Boolean bit masks;
* the theorem checks, over all ambient permutations, that the reserve
  stabilizer is exactly the finite carrier.

No paper axiom is introduced here.  The only non-kernel trust in the concrete
certificates is Lean's standard `native_decide` reduction axiom.
-/

import PermGroupBoolean.Q2nono.BridgesLayer5B
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-! ## Finite audit helpers -/

/-- A Boolean sequence encoded by a natural-number bit mask.  Bit `i` is the
truth value at coordinate `i`. -/
def maskSeq {n : ℕ} (m : ℕ) : BoolSeq n :=
  fun i => Nat.testBit m i.val

/-- The reserve family encoded by a list of bit masks. -/
def reserveOfMasks (n : ℕ) [NeZero n] (masks : List ℕ) :
    Q2B2.BSet (naturalBoolAction n) :=
  (masks.map (fun m => maskSeq (n := n) m)).toFinset

/-- Executable copy of the natural Boolean set action.  The structure
`naturalBoolAction` is noncomputable because it stores a classical
`DecidableEq` instance for the ambient permutation group; this definition keeps
the computational audit focused on the concrete action only. -/
def concreteSmulSet {n : ℕ} (σ : Perm n) (S : Finset (BoolSeq n)) :
    Finset (BoolSeq n) :=
  S.image (fun x => x.rightAct σ⁻¹)

@[simp] theorem naturalBoolAction_smulSet_eq_concrete {n : ℕ} [NeZero n]
    (σ : Perm n) (S : Q2B2.BSet (naturalBoolAction n)) :
    (naturalBoolAction n).smulSet σ S = concreteSmulSet σ S :=
  rfl

theorem mem_naturalBoolAction_stab_iff_concrete {n : ℕ} [NeZero n]
    (σ : Perm n) (S : Q2B2.BSet (naturalBoolAction n)) :
    σ ∈ (naturalBoolAction n).stab S ↔ concreteSmulSet σ S = S := by
  rfl

/-- A subgroup whose carrier is an explicitly audited finite set. -/
def subgroupOfFinset {α : Type} [Group α] (S : Finset α)
    (hone : (1 : α) ∈ S)
    (hmul : ∀ {a b : α}, a ∈ S → b ∈ S → a * b ∈ S)
    (hinv : ∀ {a : α}, a ∈ S → a⁻¹ ∈ S) : Subgroup α where
  carrier := {a | a ∈ S}
  one_mem' := hone
  mul_mem' := by
    intro a b ha hb
    exact hmul ha hb
  inv_mem' := by
    intro a ha
    exact hinv ha

theorem mul_mem_of_list_audit {α : Type} [Group α] [DecidableEq α] (L : List α)
    (h : L.all (fun a => L.all (fun b => decide (a * b ∈ L.toFinset))) = true)
    {a b : α} (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) :
    a * b ∈ L.toFinset := by
  have haL : a ∈ L := (List.mem_toFinset.mp ha)
  have hbL : b ∈ L := (List.mem_toFinset.mp hb)
  have hrow : L.all (fun b => decide (a * b ∈ L.toFinset)) = true :=
    (List.all_eq_true.mp h) a haL
  exact of_decide_eq_true ((List.all_eq_true.mp hrow) b hbL)

theorem inv_mem_of_list_audit {α : Type} [Group α] [DecidableEq α] (L : List α)
    (h : L.all (fun a => decide (a⁻¹ ∈ L.toFinset)) = true)
    {a : α} (ha : a ∈ L.toFinset) : a⁻¹ ∈ L.toFinset := by
  have haL : a ∈ L := (List.mem_toFinset.mp ha)
  exact of_decide_eq_true ((List.all_eq_true.mp h) a haL)

theorem exactSetwiseReserve_of_stab_iff {n : ℕ} [NeZero n]
    (G : Subgroup (Perm n))
    (A : Q2B2.BSet (naturalBoolAction n))
    (h : ∀ σ : Perm n, σ ∈ (naturalBoolAction n).stab A ↔ σ ∈ G) :
    ExactSetwiseReserve G := by
  refine ⟨A, ?_⟩
  ext σ
  exact h σ

/-! ## Basic concrete permutations and finite carriers -/

def c3_4 : Perm 4 := Equiv.swap 0 1 * Equiv.swap 1 2
def c3_5 : Perm 5 := Equiv.swap 0 1 * Equiv.swap 1 2
def c4_4 : Perm 4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
def c4_5 : Perm 5 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

def dihedralList {n : ℕ} (r s : Perm n) (k : ℕ) : List (Perm n) :=
  ((List.range k).map (fun i => r ^ i)) ++
    ((List.range k).map (fun i => r ^ i * s))

def dihedralSet {n : ℕ} (r s : Perm n) (k : ℕ) : Finset (Perm n) :=
  (dihedralList r s k).toFinset

def cyclicList (n : ℕ) : List (Perm n) :=
  (List.range n).map (fun i => (finRotate n : Perm n) ^ i)

def cyclicSet (n : ℕ) : Finset (Perm n) :=
  (cyclicList n).toFinset

/-! ## Family 1: named subgroups of `Sym(Fin 3)` -/

def S3_C2_list : List (Perm 3) :=
  [1, Equiv.swap 0 1]

def S3_C2_set : Finset (Perm 3) :=
  S3_C2_list.toFinset

def S3_C2 : Subgroup (Perm 3) :=
  subgroupOfFinset S3_C2_set
    (by native_decide)
    (mul_mem_of_list_audit S3_C2_list (by native_decide))
    (inv_mem_of_list_audit S3_C2_list (by native_decide))

def S3_C2_reserve : Q2B2.BSet (naturalBoolAction 3) :=
  reserveOfMasks 3 [1, 2]

theorem S3_C2_smulSet_iff :
    ∀ σ : Perm 3,
      concreteSmulSet σ S3_C2_reserve = S3_C2_reserve ↔
        σ ∈ S3_C2_set :=
  by native_decide

theorem S3_C2_stab_iff :
    ∀ σ : Perm 3, σ ∈ (naturalBoolAction 3).stab S3_C2_reserve ↔ σ ∈ S3_C2 := by
  intro σ
  change concreteSmulSet σ S3_C2_reserve = S3_C2_reserve ↔
    σ ∈ S3_C2_set
  exact S3_C2_smulSet_iff σ

theorem ExactSetwiseReserve_of_S3_C2 :
    ExactSetwiseReserve S3_C2 :=
  exactSetwiseReserve_of_stab_iff S3_C2 S3_C2_reserve S3_C2_stab_iff

/-! ## Family 2: exact-reserve members among the named `Sym(Fin 4)` groups -/

def S4_C2_list : List (Perm 4) :=
  [1, Equiv.swap 0 1]

def S4_C2_set : Finset (Perm 4) :=
  S4_C2_list.toFinset

def S4_C2 : Subgroup (Perm 4) :=
  subgroupOfFinset S4_C2_set
    (by native_decide)
    (mul_mem_of_list_audit S4_C2_list (by native_decide))
    (inv_mem_of_list_audit S4_C2_list (by native_decide))

def S4_C2_reserve : Q2B2.BSet (naturalBoolAction 4) :=
  reserveOfMasks 4 [5, 6]

theorem S4_C2_smulSet_iff :
    ∀ σ : Perm 4,
      concreteSmulSet σ S4_C2_reserve = S4_C2_reserve ↔
        σ ∈ S4_C2_set :=
  by native_decide

theorem S4_C2_stab_iff :
    ∀ σ : Perm 4, σ ∈ (naturalBoolAction 4).stab S4_C2_reserve ↔ σ ∈ S4_C2 := by
  intro σ
  change concreteSmulSet σ S4_C2_reserve = S4_C2_reserve ↔
    σ ∈ S4_C2_set
  exact S4_C2_smulSet_iff σ

theorem ExactSetwiseReserve_of_S4_C2 :
    ExactSetwiseReserve S4_C2 :=
  exactSetwiseReserve_of_stab_iff S4_C2 S4_C2_reserve S4_C2_stab_iff

def S4_D4_list : List (Perm 4) :=
  dihedralList c4_4 (Equiv.swap 1 3) 4

def S4_D4_set : Finset (Perm 4) :=
  S4_D4_list.toFinset

def S4_D4 : Subgroup (Perm 4) :=
  subgroupOfFinset S4_D4_set
    (by native_decide)
    (mul_mem_of_list_audit S4_D4_list (by native_decide))
    (inv_mem_of_list_audit S4_D4_list (by native_decide))

def S4_D4_reserve : Q2B2.BSet (naturalBoolAction 4) :=
  reserveOfMasks 4 [3, 6, 9, 12]

theorem S4_D4_smulSet_iff :
    ∀ σ : Perm 4,
      concreteSmulSet σ S4_D4_reserve = S4_D4_reserve ↔
        σ ∈ S4_D4_set :=
  by native_decide

theorem S4_D4_stab_iff :
    ∀ σ : Perm 4, σ ∈ (naturalBoolAction 4).stab S4_D4_reserve ↔ σ ∈ S4_D4 := by
  intro σ
  change concreteSmulSet σ S4_D4_reserve = S4_D4_reserve ↔
    σ ∈ S4_D4_set
  exact S4_D4_smulSet_iff σ

theorem ExactSetwiseReserve_of_S4_D4 :
    ExactSetwiseReserve S4_D4 :=
  exactSetwiseReserve_of_stab_iff S4_D4 S4_D4_reserve S4_D4_stab_iff

/-- The copy of `S3` fixing vertex `3`. -/
def S4_S3Fix3 : Subgroup (Perm 4) where
  carrier := {σ | σ 3 = 3}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

def S4_S3Fix3_reserve : Q2B2.BSet (naturalBoolAction 4) :=
  reserveOfMasks 4 [1, 2, 4]

theorem S4_S3Fix3_smulSet_iff :
    ∀ σ : Perm 4,
      concreteSmulSet σ S4_S3Fix3_reserve = S4_S3Fix3_reserve ↔
        σ 3 = 3 :=
  by native_decide

theorem S4_S3Fix3_stab_iff :
    ∀ σ : Perm 4, σ ∈ (naturalBoolAction 4).stab S4_S3Fix3_reserve ↔ σ ∈ S4_S3Fix3 := by
  intro σ
  change concreteSmulSet σ S4_S3Fix3_reserve = S4_S3Fix3_reserve ↔
    σ 3 = 3
  exact S4_S3Fix3_smulSet_iff σ

theorem ExactSetwiseReserve_of_S4_S3Fix3 :
    ExactSetwiseReserve S4_S3Fix3 :=
  exactSetwiseReserve_of_stab_iff S4_S3Fix3 S4_S3Fix3_reserve S4_S3Fix3_stab_iff

/-! ## Family 3: exact-reserve members among named `Sym(Fin 5)` groups -/

def S5_C2_list : List (Perm 5) :=
  [1, Equiv.swap 0 1]

def S5_C2_set : Finset (Perm 5) :=
  S5_C2_list.toFinset

def S5_C2 : Subgroup (Perm 5) :=
  subgroupOfFinset S5_C2_set
    (by native_decide)
    (mul_mem_of_list_audit S5_C2_list (by native_decide))
    (inv_mem_of_list_audit S5_C2_list (by native_decide))

def S5_C2_reserve : Q2B2.BSet (naturalBoolAction 5) :=
  reserveOfMasks 5 [4, 9, 10]

theorem S5_C2_smulSet_iff :
    ∀ σ : Perm 5,
      concreteSmulSet σ S5_C2_reserve = S5_C2_reserve ↔
        σ ∈ S5_C2_set :=
  by native_decide

theorem S5_C2_stab_iff :
    ∀ σ : Perm 5, σ ∈ (naturalBoolAction 5).stab S5_C2_reserve ↔ σ ∈ S5_C2 := by
  intro σ
  change concreteSmulSet σ S5_C2_reserve = S5_C2_reserve ↔
    σ ∈ S5_C2_set
  exact S5_C2_smulSet_iff σ

theorem ExactSetwiseReserve_of_S5_C2 :
    ExactSetwiseReserve S5_C2 :=
  exactSetwiseReserve_of_stab_iff S5_C2 S5_C2_reserve S5_C2_stab_iff

def S5_V4_list : List (Perm 5) :=
  [1,
   (Equiv.swap 0 1) * (Equiv.swap 2 3),
   (Equiv.swap 0 2) * (Equiv.swap 1 3),
   (Equiv.swap 0 3) * (Equiv.swap 1 2)]

def S5_V4_set : Finset (Perm 5) :=
  S5_V4_list.toFinset

def S5_V4 : Subgroup (Perm 5) :=
  subgroupOfFinset S5_V4_set
    (by native_decide)
    (mul_mem_of_list_audit S5_V4_list (by native_decide))
    (inv_mem_of_list_audit S5_V4_list (by native_decide))

def S5_V4_reserve : Q2B2.BSet (naturalBoolAction 5) :=
  reserveOfMasks 5 [3, 12, 21, 26]

theorem S5_V4_smulSet_iff :
    ∀ σ : Perm 5,
      concreteSmulSet σ S5_V4_reserve = S5_V4_reserve ↔
        σ ∈ S5_V4_set :=
  by native_decide

theorem S5_V4_stab_iff :
    ∀ σ : Perm 5, σ ∈ (naturalBoolAction 5).stab S5_V4_reserve ↔ σ ∈ S5_V4 := by
  intro σ
  change concreteSmulSet σ S5_V4_reserve = S5_V4_reserve ↔
    σ ∈ S5_V4_set
  exact S5_V4_smulSet_iff σ

theorem ExactSetwiseReserve_of_S5_V4 :
    ExactSetwiseReserve S5_V4 :=
  exactSetwiseReserve_of_stab_iff S5_V4 S5_V4_reserve S5_V4_stab_iff

def S5_D4_list : List (Perm 5) :=
  dihedralList c4_5 (Equiv.swap 1 3) 4

def S5_D4_set : Finset (Perm 5) :=
  S5_D4_list.toFinset

def S5_D4 : Subgroup (Perm 5) :=
  subgroupOfFinset S5_D4_set
    (by native_decide)
    (mul_mem_of_list_audit S5_D4_list (by native_decide))
    (inv_mem_of_list_audit S5_D4_list (by native_decide))

def S5_D4_reserve : Q2B2.BSet (naturalBoolAction 5) :=
  reserveOfMasks 5 [3, 6, 9, 12]

theorem S5_D4_smulSet_iff :
    ∀ σ : Perm 5,
      concreteSmulSet σ S5_D4_reserve = S5_D4_reserve ↔
        σ ∈ S5_D4_set :=
  by native_decide

theorem S5_D4_stab_iff :
    ∀ σ : Perm 5, σ ∈ (naturalBoolAction 5).stab S5_D4_reserve ↔ σ ∈ S5_D4 := by
  intro σ
  change concreteSmulSet σ S5_D4_reserve = S5_D4_reserve ↔
    σ ∈ S5_D4_set
  exact S5_D4_smulSet_iff σ

theorem ExactSetwiseReserve_of_S5_D4 :
    ExactSetwiseReserve S5_D4 :=
  exactSetwiseReserve_of_stab_iff S5_D4 S5_D4_reserve S5_D4_stab_iff

/-- The copy of `S3` fixing vertices `3` and `4`. -/
def S5_S3Fix34 : Subgroup (Perm 5) where
  carrier := {σ | σ 3 = 3 ∧ σ 4 = 4}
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

def S5_S3Fix34_reserve : Q2B2.BSet (naturalBoolAction 5) :=
  reserveOfMasks 5 [9, 10, 12]

theorem S5_S3Fix34_smulSet_iff :
    ∀ σ : Perm 5,
      concreteSmulSet σ S5_S3Fix34_reserve = S5_S3Fix34_reserve ↔
        σ 3 = 3 ∧ σ 4 = 4 :=
  by native_decide

theorem S5_S3Fix34_stab_iff :
    ∀ σ : Perm 5, σ ∈ (naturalBoolAction 5).stab S5_S3Fix34_reserve ↔
      σ ∈ S5_S3Fix34 := by
  intro σ
  change concreteSmulSet σ S5_S3Fix34_reserve = S5_S3Fix34_reserve ↔
    σ 3 = 3 ∧ σ 4 = 4
  exact S5_S3Fix34_smulSet_iff σ

theorem ExactSetwiseReserve_of_S5_S3Fix34 :
    ExactSetwiseReserve S5_S3Fix34 :=
  exactSetwiseReserve_of_stab_iff S5_S3Fix34 S5_S3Fix34_reserve S5_S3Fix34_stab_iff

def S5_D5_list : List (Perm 5) :=
  dihedralList (finRotate 5 : Perm 5)
    ((Equiv.swap 1 4) * (Equiv.swap 2 3)) 5

def S5_D5_set : Finset (Perm 5) :=
  S5_D5_list.toFinset

def S5_D5 : Subgroup (Perm 5) :=
  subgroupOfFinset S5_D5_set
    (by native_decide)
    (mul_mem_of_list_audit S5_D5_list (by native_decide))
    (inv_mem_of_list_audit S5_D5_list (by native_decide))

def S5_D5_reserve : Q2B2.BSet (naturalBoolAction 5) :=
  reserveOfMasks 5 [3, 6, 12, 17, 24]

theorem S5_D5_smulSet_iff :
    ∀ σ : Perm 5,
      concreteSmulSet σ S5_D5_reserve = S5_D5_reserve ↔
        σ ∈ S5_D5_set :=
  by native_decide

theorem S5_D5_stab_iff :
    ∀ σ : Perm 5, σ ∈ (naturalBoolAction 5).stab S5_D5_reserve ↔ σ ∈ S5_D5 := by
  intro σ
  change concreteSmulSet σ S5_D5_reserve = S5_D5_reserve ↔
    σ ∈ S5_D5_set
  exact S5_D5_smulSet_iff σ

theorem ExactSetwiseReserve_of_S5_D5 :
    ExactSetwiseReserve S5_D5 :=
  exactSetwiseReserve_of_stab_iff S5_D5 S5_D5_reserve S5_D5_stab_iff

/-! ## Cyclic regular families -/

def C6_regular : Subgroup (Perm 6) :=
  subgroupOfFinset (cyclicSet 6)
    (by native_decide)
    (mul_mem_of_list_audit (cyclicList 6) (by native_decide))
    (inv_mem_of_list_audit (cyclicList 6) (by native_decide))

def C6_regular_reserve : Q2B2.BSet (naturalBoolAction 6) :=
  reserveOfMasks 6 [3, 6, 11, 12, 22, 24, 25, 33, 37, 44, 48, 50]

theorem C6_regular_smulSet_iff :
    ∀ σ : Perm 6,
      concreteSmulSet σ C6_regular_reserve = C6_regular_reserve ↔
        σ ∈ cyclicSet 6 :=
  by native_decide

theorem C6_regular_stab_iff :
    ∀ σ : Perm 6, σ ∈ (naturalBoolAction 6).stab C6_regular_reserve ↔
      σ ∈ C6_regular := by
  intro σ
  change concreteSmulSet σ C6_regular_reserve = C6_regular_reserve ↔
    σ ∈ cyclicSet 6
  exact C6_regular_smulSet_iff σ

theorem ExactSetwiseReserve_of_C6_regular :
    ExactSetwiseReserve C6_regular :=
  exactSetwiseReserve_of_stab_iff C6_regular C6_regular_reserve C6_regular_stab_iff

def C7_regular : Subgroup (Perm 7) :=
  subgroupOfFinset (cyclicSet 7)
    (by native_decide)
    (mul_mem_of_list_audit (cyclicList 7) (by native_decide))
    (inv_mem_of_list_audit (cyclicList 7) (by native_decide))

def C7_regular_reserve : Q2B2.BSet (naturalBoolAction 7) :=
  reserveOfMasks 7 [3, 6, 11, 12, 22, 24, 44, 48, 49, 65, 69, 88, 96, 98]

theorem C7_regular_smulSet_iff :
    ∀ σ : Perm 7,
      concreteSmulSet σ C7_regular_reserve = C7_regular_reserve ↔
        σ ∈ cyclicSet 7 :=
  by native_decide

theorem C7_regular_stab_iff :
    ∀ σ : Perm 7, σ ∈ (naturalBoolAction 7).stab C7_regular_reserve ↔
      σ ∈ C7_regular := by
  intro σ
  change concreteSmulSet σ C7_regular_reserve = C7_regular_reserve ↔
    σ ∈ cyclicSet 7
  exact C7_regular_smulSet_iff σ

theorem ExactSetwiseReserve_of_C7_regular :
    ExactSetwiseReserve C7_regular :=
  exactSetwiseReserve_of_stab_iff C7_regular C7_regular_reserve C7_regular_stab_iff

def C8_regular : Subgroup (Perm 8) :=
  subgroupOfFinset (cyclicSet 8)
    (by native_decide)
    (mul_mem_of_list_audit (cyclicList 8) (by native_decide))
    (inv_mem_of_list_audit (cyclicList 8) (by native_decide))

def C8_regular_reserve : Q2B2.BSet (naturalBoolAction 8) :=
  reserveOfMasks 8 [23, 46, 92, 113, 139, 184, 197, 226]

theorem C8_regular_smulSet_iff :
    ∀ σ : Perm 8,
      concreteSmulSet σ C8_regular_reserve = C8_regular_reserve ↔
        σ ∈ cyclicSet 8 :=
  by native_decide

theorem C8_regular_stab_iff :
    ∀ σ : Perm 8, σ ∈ (naturalBoolAction 8).stab C8_regular_reserve ↔
      σ ∈ C8_regular := by
  intro σ
  change concreteSmulSet σ C8_regular_reserve = C8_regular_reserve ↔
    σ ∈ cyclicSet 8
  exact C8_regular_smulSet_iff σ

theorem ExactSetwiseReserve_of_C8_regular :
    ExactSetwiseReserve C8_regular :=
  exactSetwiseReserve_of_stab_iff C8_regular C8_regular_reserve C8_regular_stab_iff

/-! ## Predicate-style exact subfamilies and restricted packets -/

def Sym3ExactReserveFamily (G : Subgroup (Perm 3)) : Prop :=
  G = S3_C2 ∨ G = ⊤

theorem ExactSetwiseReserve_of_Sym3ExactReserveFamily
    (G : Subgroup (Perm 3)) (hG : Sym3ExactReserveFamily G) :
    ExactSetwiseReserve G := by
  rcases hG with rfl | rfl
  · exact ExactSetwiseReserve_of_S3_C2
  · exact exactSetwiseReserve_top 3

def Sym4ExactReserveFamily (G : Subgroup (Perm 4)) : Prop :=
  G = S4_C2 ∨ G = S4_D4 ∨ G = S4_S3Fix3 ∨ G = ⊤

theorem ExactSetwiseReserve_of_Sym4ExactReserveFamily
    (G : Subgroup (Perm 4)) (hG : Sym4ExactReserveFamily G) :
    ExactSetwiseReserve G := by
  rcases hG with rfl | rfl | rfl | rfl
  · exact ExactSetwiseReserve_of_S4_C2
  · exact ExactSetwiseReserve_of_S4_D4
  · exact ExactSetwiseReserve_of_S4_S3Fix3
  · exact exactSetwiseReserve_top 4

def Sym5ExactReserveFamily (G : Subgroup (Perm 5)) : Prop :=
  G = S5_C2 ∨ G = S5_V4 ∨ G = S5_D4 ∨ G = S5_S3Fix34 ∨ G = S5_D5 ∨ G = ⊤

theorem ExactSetwiseReserve_of_Sym5ExactReserveFamily
    (G : Subgroup (Perm 5)) (hG : Sym5ExactReserveFamily G) :
    ExactSetwiseReserve G := by
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ExactSetwiseReserve_of_S5_C2
  · exact ExactSetwiseReserve_of_S5_V4
  · exact ExactSetwiseReserve_of_S5_D4
  · exact ExactSetwiseReserve_of_S5_S3Fix34
  · exact ExactSetwiseReserve_of_S5_D5
  · exact exactSetwiseReserve_top 5

def CyclicExactReserveFamily : Prop :=
  ExactSetwiseReserve C6_regular ∧
  ExactSetwiseReserve C7_regular ∧
  ExactSetwiseReserve C8_regular

theorem ExactSetwiseReserve_of_cyclic_6_7_8 :
    CyclicExactReserveFamily :=
  ⟨ExactSetwiseReserve_of_C6_regular,
   ExactSetwiseReserve_of_C7_regular,
   ExactSetwiseReserve_of_C8_regular⟩

/-- Restricted version of `ExactReserveOrDirectOrbitalPacket` for one fixed
ambient degree and one named family predicate. -/
def ExactReserveOrDirectOrbitalPacketOn {n : ℕ} [NeZero n]
    (Family : Subgroup (Perm n) → Prop) : Prop :=
  ∀ G : Subgroup (Perm n), Family G → G ≠ ⊥ → Representable G →
    ExactSetwiseReserve G ∨ DirectOrbitalCutWitness G

theorem Sym3ExactReserveFamily_directCut :
    ExactReserveOrDirectOrbitalPacketOn Sym3ExactReserveFamily := by
  intro G hG _ _
  exact Or.inl (ExactSetwiseReserve_of_Sym3ExactReserveFamily G hG)

theorem Sym4ExactReserveFamily_directCut :
    ExactReserveOrDirectOrbitalPacketOn Sym4ExactReserveFamily := by
  intro G hG _ _
  exact Or.inl (ExactSetwiseReserve_of_Sym4ExactReserveFamily G hG)

theorem Sym5ExactReserveFamily_directCut :
    ExactReserveOrDirectOrbitalPacketOn Sym5ExactReserveFamily := by
  intro G hG _ _
  exact Or.inl (ExactSetwiseReserve_of_Sym5ExactReserveFamily G hG)

/-! ## Axiom-audit sentinels

Run, for example:

```
#print axioms ExactSetwiseReserve_of_S5_D5
#print axioms ExactSetwiseReserve_of_C8_regular
```

The expected non-kernel entry is the theorem-local `native_decide` trust
constant, together with Lean/mathlib base axioms such as `propext` and
`Quot.sound`.
-/

#print axioms ExactSetwiseReserve_of_S3_C2
#print axioms ExactSetwiseReserve_of_S4_D4
#print axioms ExactSetwiseReserve_of_S5_D5
#print axioms ExactSetwiseReserve_of_C8_regular

end PermGroupBoolean.Q2nono
