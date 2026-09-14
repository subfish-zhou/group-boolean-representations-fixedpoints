import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean
namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry BoolSeq
variable {n : ℕ}

namespace BoolSeq

/-- Coordinatewise exclusive-or. -/
def xor (x c : BoolSeq n) : BoolSeq n := fun i => Bool.xor (x i) (c i)

@[simp] theorem xor_apply (x c : BoolSeq n) (i : Fin n) :
    xor x c i = Bool.xor (x i) (c i) := rfl

@[simp] theorem xor_zero_right (x : BoolSeq n) : xor x zero = x := by
  funext i
  cases h : x i <;> simp [xor, zero, h]

@[simp] theorem xor_zero_left (x : BoolSeq n) : xor zero x = x := by
  funext i
  cases h : x i <;> simp [xor, zero, h]

@[simp] theorem xor_self (x : BoolSeq n) : xor x x = zero := by
  funext i
  cases h : x i <;> simp [xor, zero, h]

@[simp] theorem xor_one_right (x : BoolSeq n) : xor x one = x.complement := by
  funext i
  cases h : x i <;> simp [xor, one, complement, h]

@[simp] theorem xor_rightAct (x c : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (xor x c).rightAct σ = xor (x.rightAct σ) (c.rightAct σ) := rfl

/-- XOR translation is cancellative in its code. -/
theorem xor_left_cancel {x c d : BoolSeq n} (h : xor x c = xor x d) : c = d := by
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hc : c i <;> cases hd : d i <;>
    simp [xor, hx, hc, hd] at hi ⊢

/-- A zero XOR translation is exactly the identity code. -/
theorem xor_eq_left_iff (x c : BoolSeq n) : xor x c = x ↔ c = zero := by
  constructor
  · intro h
    apply xor_left_cancel (x := x)
    simpa using h
  · rintro rfl
    exact xor_zero_right x

@[simp] theorem xor_left_cancel_iff {n : ℕ} (x y z : BoolSeq n) :
    xor x y = xor x z ↔ y = z := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simpa [xor] using hi
  · exact fun h => congrArg (xor x) h

theorem xor_comm {n : ℕ} (x y : BoolSeq n) : xor x y = xor y x := by
  funext i
  simp [xor, bne_comm]

end BoolSeq

end PermGroupBoolean.FixedPointFree
