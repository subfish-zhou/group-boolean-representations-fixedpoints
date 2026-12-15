/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.Basic

open scoped Pointwise
open PermGroupBoolean

namespace BooleanFixedPointSymmetry

variable {n : Nat}

noncomputable def stateSetEquiv : BoolSeq n ≃ Set (Fin n) := by
  classical
  exact
    { toFun := fun x => {i | x i = true}
      invFun := fun s i => decide (i ∈ s)
      left_inv := by intro x; funext i; simp
      right_inv := by intro s; ext i; simp }

theorem stateSet_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    stateSetEquiv (x.rightAct σ) = σ⁻¹ • stateSetEquiv x := by
  ext i
  simp [stateSetEquiv, BoolSeq.rightAct, Set.mem_smul_set_iff_inv_smul_mem]

noncomputable def toSetFunction (f : BoolSeq n → BoolSeq n) : Set (Fin n) → Set (Fin n) :=
  fun s => stateSetEquiv (f (stateSetEquiv.symm s))

@[simp] theorem toSetFunction_apply (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    toSetFunction f (stateSetEquiv x) = stateSetEquiv (f x) := by
  simp [toSetFunction]

theorem aut_toSetFunction (f : BoolSeq n → BoolSeq n) : SetModel.Aut (toSetFunction f) = Sym f := by
  ext σ
  constructor
  · intro hσ
    have hinv := (SetModel.Aut (toSetFunction f)).inv_mem hσ
    intro x
    apply stateSetEquiv.injective
    have hcomm := hinv (stateSetEquiv x)
    rw [← stateSet_rightAct, toSetFunction_apply, toSetFunction_apply,
      ← stateSet_rightAct] at hcomm
    exact hcomm
  · intro hσ s
    obtain ⟨x, rfl⟩ := stateSetEquiv.surjective s
    have hinv := (Sym f).inv_mem hσ
    have hact : σ • stateSetEquiv x = stateSetEquiv (x.rightAct σ⁻¹) := by
      rw [stateSet_rightAct, inv_inv]
    rw [hact, toSetFunction_apply, hinv x, stateSet_rightAct, inv_inv, toSetFunction_apply]

noncomputable def toBoolFunction (f : Set (Fin n) → Set (Fin n)) : BoolSeq n → BoolSeq n :=
  fun x => stateSetEquiv.symm (f (stateSetEquiv x))

theorem toSet_toBool (f : Set (Fin n) → Set (Fin n)) : toSetFunction (toBoolFunction f) = f := by
  funext s
  simp [toSetFunction, toBoolFunction]

theorem sym_toBoolFunction (f : Set (Fin n) → Set (Fin n)) : Sym (toBoolFunction f) = SetModel.Aut f := by
  rw [← aut_toSetFunction, toSet_toBool]

theorem full_stateSet {G : Subgroup (Equiv.Perm (Fin n))} {x : BoolSeq n} :
    x ∈ fullyFixed G ↔ stateSetEquiv x ∈ SetModel.Full G := by
  constructor
  · intro hx σ hσ
    have h := congrArg stateSetEquiv (hx σ⁻¹ (G.inv_mem hσ))
    simpa only [stateSet_rightAct, inv_inv] using h
  · intro hx σ hσ
    apply stateSetEquiv.injective
    rw [stateSet_rightAct, hx σ⁻¹ (G.inv_mem hσ)]

end BooleanFixedPointSymmetry
