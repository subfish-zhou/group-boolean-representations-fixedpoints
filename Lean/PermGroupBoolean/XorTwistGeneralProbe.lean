import PermGroupBoolean.Q2.Q2

open PermGroupBoolean

namespace PermGroupBoolean.XorTwist

open BoolSeq
open BooleanQ2

variable {n : Nat}

/-- Pointwise XOR of Boolean sequences. -/
def xorSeq (x y : BoolSeq n) : BoolSeq n := fun i => Bool.xor (x i) (y i)

/-- XOR twist of a Boolean transition function. -/
def twist (h : BoolSeq n → BoolSeq n) (x : BoolSeq n) : BoolSeq n :=
  xorSeq x.complement (h x)

private theorem bool_xor_left_cancel (a b c : Bool) :
    Bool.xor a b = Bool.xor a c ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Permuting coordinates commutes with pointwise XOR. -/
theorem xorSeq_rightAct (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (xorSeq x y).rightAct σ = xorSeq (x.rightAct σ) (y.rightAct σ) := by
  rfl

/-- Permuting coordinates commutes with bitwise complement. -/
theorem complement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  rfl

/-- The XOR twist preserves the exact symmetry group. -/
theorem Sym_twist (h : BoolSeq n → BoolSeq n) : Sym (twist h) = Sym h := by
  ext σ
  change
    (∀ x : BoolSeq n, twist h (x.rightAct σ) = (twist h x).rightAct σ) ↔
      (∀ x : BoolSeq n, h (x.rightAct σ) = (h x).rightAct σ)
  constructor
  · intro hσ x
    funext i
    apply (bool_xor_left_cancel (!(x (σ i))) _ _).mp
    simpa [twist, xorSeq, BoolSeq.complement, BoolSeq.rightAct] using
      congrFun (hσ x) i
  · intro hσ x
    funext i
    apply (bool_xor_left_cancel (!(x (σ i))) _ _).mpr
    exact congrFun (hσ x) i

/-- A point is fixed by the twist exactly when `h` takes the all-ones value there. -/
theorem twist_eq_self_iff (h : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    twist h x = x ↔ h x = BoolSeq.one := by
  constructor
  · intro hx
    funext i
    have hi := congrFun hx i
    cases hxi : x i <;>
      simp [twist, xorSeq, BoolSeq.complement, BoolSeq.one, hxi] at hi ⊢
    · exact hi
    · exact hi
  · intro hx
    funext i
    have hi := congrFun hx i
    cases hxi : x i <;>
      simp [twist, xorSeq, BoolSeq.complement, BoolSeq.one, hxi, hi]

/-- Avoiding the all-ones output makes the XOR twist fixed-point-free. -/
theorem fixedPointFree_twist (h : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x, h x ≠ BoolSeq.one) : FixedPointFree (twist h) := by
  intro x hx
  exact hAvoid x ((twist_eq_self_iff h x).mp hx)

/-- Group-level packaging: any exact representative avoiding `1^n` yields an
exact fixed-point-free representative by XOR twist. -/
theorem fpfRepresentable_of_avoiding_one
    (G : Subgroup (Equiv.Perm (Fin n))) (h : BoolSeq n → BoolSeq n)
    (hSym : Sym h = G) (hAvoid : ∀ x, h x ≠ BoolSeq.one) :
    FPFRepresentable G := by
  exact ⟨twist h, Sym_twist h ▸ hSym, fixedPointFree_twist h hAvoid⟩

end PermGroupBoolean.XorTwist
