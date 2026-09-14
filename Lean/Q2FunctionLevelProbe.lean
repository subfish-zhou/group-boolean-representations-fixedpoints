import PermGroupBoolean.Q2.Q2

open PermGroupBoolean
open BooleanQ2
open BoolSeq

namespace Q2FunctionLevelProbe

variable {n : Nat}

def idBool : BoolSeq n → BoolSeq n := id

theorem sym_idBool_eq_top : Sym (idBool : BoolSeq n → BoolSeq n) = ⊤ := by
  ext σ
  simp [Sym, idBool]

theorem idBool_not_fixedPointFree [NeZero n] :
    ¬ FixedPointFree (idBool : BoolSeq n → BoolSeq n) := by
  intro h
  exact h (fun _ => false) rfl

theorem idBool_not_noNoType [NeZero n] :
    ¬ NoNoType (idBool : BoolSeq n → BoolSeq n) := by
  intro h
  obtain ⟨σ, _hσ, _hne, hmove⟩ := h.2 (fun _ => false) rfl
  apply hmove
  funext i
  rfl

theorem literal_function_level_exhaustion_false [NeZero n] :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = ⊤ ∧ ¬ FixedPointFree f ∧ ¬ NoNoType f := by
  exact ⟨idBool, sym_idBool_eq_top, idBool_not_fixedPointFree,
    idBool_not_noNoType⟩

def zeroConst : BoolSeq n → BoolSeq n := fun _ _ => false

theorem sym_zeroConst_eq_top : Sym (zeroConst : BoolSeq n → BoolSeq n) = ⊤ := by
  apply le_antisymm le_top
  intro σ _hσ x
  rfl

theorem zeroConst_ne_id [NeZero n] :
    (zeroConst : BoolSeq n → BoolSeq n) ≠ id := by
  intro h
  have hfun := congrFun h (fun _ => true)
  have hi : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcoord := congrFun hfun ⟨0, hi⟩
  exact Bool.noConfusion hcoord

theorem zeroConst_not_fixedPointFree [NeZero n] :
    ¬ FixedPointFree (zeroConst : BoolSeq n → BoolSeq n) := by
  intro h
  exact h (fun _ => false) rfl

theorem zeroConst_not_noNoType [NeZero n] :
    ¬ NoNoType (zeroConst : BoolSeq n → BoolSeq n) := by
  intro h
  obtain ⟨σ, _hσ, _hne, hmove⟩ := h.2 (fun _ => false) rfl
  apply hmove
  funext i
  rfl

theorem excluding_identity_still_false [NeZero n] :
    ∃ f : BoolSeq n → BoolSeq n,
      f ≠ id ∧ Sym f = ⊤ ∧ ¬ FixedPointFree f ∧ ¬ NoNoType f := by
  exact ⟨zeroConst, zeroConst_ne_id, sym_zeroConst_eq_top,
    zeroConst_not_fixedPointFree, zeroConst_not_noNoType⟩

end Q2FunctionLevelProbe
