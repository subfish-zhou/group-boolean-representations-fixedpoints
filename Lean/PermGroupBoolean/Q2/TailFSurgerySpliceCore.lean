import PermGroupBoolean.Q2.TailFSurgeryNormalForm

open PermGroupBoolean
namespace BooleanQ2.TailFSurgery
open BoolSeq
variable {n : Nat}

/-- The exact-symmetry core of representative-relative surgery.

The hypotheses mention only the properties needed by the three symmetry-breaking
cases.  In particular, no fixed-point condition is imposed on `h`, so the same
core supports both the deranging normal form and rooted-tail insertion. -/
theorem exists_relative_splice_of_aux
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f₀ : BoolSeq n → BoolSeq n)
    (hSym₀ : Sym f₀ = G)
    {h : BoolSeq n → BoolSeq n}
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G)
    (hh_rigid : ∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
        (∀ x ∈ fullyFixed G, h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ fullyFixed G, x.rightAct τ = x))
    (hh_orbit : ∀ y ∈ fullyFixed G,
        ∃ k : ℕ, h^[k] (fun _ => false : BoolSeq n) = y) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (∀ x, x ∉ fullyFixed G → f x = f₀ x) ∧
      (∀ x, x ∈ fullyFixed G → f x = h x) := by
  have hf₀_isGMap : IsGMap G f₀ := by
    rw [← hSym₀]
    exact isGMap_Sym f₀
  let f := spliceOnF (fullyFixed G) h f₀
  have hf_isGMap : IsGMap G f := spliceOnF_isGMap hf₀_isGMap hh_maps
  have hG_le_Sym : G ≤ Sym f := IsGMap.le_Sym hf_isGMap
  have hSym_le_G : Sym f ≤ G := by
    intro σ hσ_Sym
    by_contra hσ_not_G
    by_cases h_ptwise : ∀ x ∈ fullyFixed G, x.rightAct σ = x
    · obtain ⟨y, hy_break⟩ :=
        case_I_break (h := h) hSym₀ hf₀_isGMap hσ_not_G h_ptwise
      exact hy_break (hσ_Sym y)
    · by_cases h_setwise : ∀ x ∈ fullyFixed G, x.rightAct σ ∈ fullyFixed G
      · push_neg at h_ptwise
        obtain ⟨y, hy_break⟩ :=
          case_II_break (f₀ := f₀) hh_rigid h_setwise h_ptwise
        exact hy_break (hσ_Sym y)
      · push_neg at h_setwise
        obtain ⟨y, hy_break⟩ :=
          case_III_break (f₀ := f₀) hh_maps hh_orbit h_setwise
        exact hy_break (hσ_Sym y)
  refine ⟨f, le_antisymm hSym_le_G hG_le_Sym, ?_, ?_⟩
  · intro x hx
    exact spliceOnF_apply_not_mem hx
  · intro x hx
    exact spliceOnF_apply_mem hx


end BooleanQ2.TailFSurgery
