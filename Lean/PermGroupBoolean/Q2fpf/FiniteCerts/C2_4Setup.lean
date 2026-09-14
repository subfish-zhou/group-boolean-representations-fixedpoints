import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import PermGroupBoolean.Core

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

/-! ## The regular `C_2^4` action on `Fin 16` -/

theorem nat_xor_lt_16 {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    Nat.xor a b < 16 := by
  interval_cases a <;> interval_cases b <;> decide

/-- Bitwise xor on `Fin 16`. -/
def xor16 (a b : Fin 16) : Fin 16 :=
  ⟨Nat.xor a.val b.val, nat_xor_lt_16 a.isLt b.isLt⟩

@[simp] theorem xor16_zero_left (a : Fin 16) : xor16 0 a = a := by
  fin_cases a <;> rfl

@[simp] theorem xor16_zero_right (a : Fin 16) : xor16 a 0 = a := by
  fin_cases a <;> rfl

@[simp] theorem xor16_self (a : Fin 16) : xor16 a a = 0 := by
  fin_cases a <;> rfl

theorem xor16_comm (a b : Fin 16) : xor16 a b = xor16 b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem xor16_assoc (a b c : Fin 16) :
    xor16 (xor16 a b) c = xor16 a (xor16 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem xor16_eq_zero_iff (a b : Fin 16) : xor16 a b = 0 ↔ a = b := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b <;> simp [xor16] at h ⊢
  · intro h
    subst h
    simp

/-- Right xor translation on `Fin 16`. -/
def c24Right (a : Fin 16) : Equiv.Perm (Fin 16) where
  toFun x := xor16 x a
  invFun x := xor16 x a
  left_inv x := by
    fin_cases a <;> fin_cases x <;> rfl
  right_inv x := by
    fin_cases a <;> fin_cases x <;> rfl

@[simp] theorem c24Right_apply (a x : Fin 16) : c24Right a x = xor16 x a := rfl

@[simp] theorem c24Right_symm_apply (a x : Fin 16) :
    (c24Right a).symm x = xor16 x a := rfl

@[simp] theorem c24Right_inv_apply (a x : Fin 16) :
    (c24Right a)⁻¹ x = xor16 x a := rfl

@[simp] theorem c24Right_zero_eq_one : c24Right 0 = 1 := by
  apply Equiv.Perm.ext
  intro x
  simp [c24Right]

theorem c24Right_mul (a b : Fin 16) :
    c24Right a * c24Right b = c24Right (xor16 b a) := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply, c24Right_apply]
  exact xor16_assoc x b a

/-- The regular `C_2^4` translation subgroup. -/
def C24 : Subgroup (Equiv.Perm (Fin 16)) :=
  Subgroup.closure (Set.range c24Right)

theorem c24Right_mem_C24 (a : Fin 16) : c24Right a ∈ C24 :=
  Subgroup.subset_closure ⟨a, rfl⟩

def C24RightSet : Set (Equiv.Perm (Fin 16)) := {σ | ∃ a : Fin 16, σ = c24Right a}

def C24RightSubgroup : Subgroup (Equiv.Perm (Fin 16)) where
  carrier := C24RightSet
  one_mem' := ⟨0, c24Right_zero_eq_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨xor16 b a, c24Right_mul a b⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    apply Equiv.Perm.ext
    intro x
    simp only [c24Right_inv_apply, c24Right_apply]

theorem C24_le_C24RightSubgroup : C24 ≤ C24RightSubgroup := by
  apply Subgroup.closure_le _ |>.mpr
  rintro σ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

theorem mem_C24_iff_exists_c24Right (σ : Equiv.Perm (Fin 16)) :
    σ ∈ C24 ↔ ∃ a : Fin 16, σ = c24Right a := by
  constructor
  · intro hσ
    exact C24_le_C24RightSubgroup hσ
  · rintro ⟨a, rfl⟩
    exact c24Right_mem_C24 a

theorem C24_exists_c24Right (g : C24) :
    ∃ a : Fin 16, (g : Equiv.Perm (Fin 16)) = c24Right a :=
  (mem_C24_iff_exists_c24Right (g : Equiv.Perm (Fin 16))).mp g.property

end PermGroupBoolean.Q2fpf.FiniteCerts
