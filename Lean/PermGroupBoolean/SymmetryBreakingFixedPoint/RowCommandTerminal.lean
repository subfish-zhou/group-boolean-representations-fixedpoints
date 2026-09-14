import PermGroupBoolean.SymmetryBreakingFixedPoint.Statement

/-! Transparent row-command wiring, independent of concrete finite audits. -/

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

/-- On each input row, a member of `S` imitates `τ`; on every output row fixed
by the input stabilizer, that command still imitates `τ`. -/
def RowCommand {n : Nat} (S : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : BoolSeq n,
    ∃ a : {a : Equiv.Perm (Fin n) // a ∈ S},
      x.rightAct τ = x.rightAct (a : Equiv.Perm (Fin n)) ∧
      ∀ y : BoolSeq n,
        (∀ γ : {γ : Equiv.Perm (Fin n) // γ ∈ S},
          x.rightAct (γ : Equiv.Perm (Fin n)) = x →
            y.rightAct (γ : Equiv.Perm (Fin n)) = y) →
        y.rightAct (a : Equiv.Perm (Fin n)) = y.rightAct τ

/-- Terminal wiring from a concrete row command to membership in `Sym f`. -/
theorem rowCommand_mem_sym {n : Nat}
    {S : Finset (Equiv.Perm (Fin n))} {G : Subgroup (Equiv.Perm (Fin n))}
    {τ : Equiv.Perm (Fin n)}
    (hG : ∀ σ : Equiv.Perm (Fin n), σ ∈ G ↔ σ ∈ S)
    (hcommand : RowCommand S τ) {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) : τ ∈ Sym f := by
  intro x
  rcases hcommand x with ⟨a, hxa, hstab⟩
  calc
    f (x.rightAct τ) = f (x.rightAct (a : Equiv.Perm (Fin n))) := by rw [hxa]
    _ = (f x).rightAct (a : Equiv.Perm (Fin n)) := by
      exact hf a ((hG a).mpr a.property) x
    _ = (f x).rightAct τ := by
      exact hstab (f x) (by
        intro γ hxγ
        have h := hf γ ((hG γ).mpr γ.property) x
        rw [hxγ] at h
        exact h.symm)

end PermGroupBoolean.SymmetryBreakingFixedPoint
