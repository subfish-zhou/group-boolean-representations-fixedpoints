import NONO.Minimum
import FPF.Ternary

/-!
# Connecting the two constructions

The input to criteria_of_coloring is the existence assertion of the three-color theorem
for this particular group. Its proof for every closed group is on paper.
The direct NONO equivalence in NONO.Main uses no such input.
-/

open BooleanFixedPointSymmetry PermGroupBoolean

namespace FPF
variable {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}

omit [NeZero n] in
theorem closed_of_fpf (h : FixedPointFreeRepresentable G) : Closed G := by
  obtain ⟨f, hf, -⟩ := h
  exact closed_of_representable ⟨f, hf⟩

theorem closed_of_nono (h : SymmetryBreakingFixedPointRepresentable G) :
    G ≠ ⊥ ∧ Closed G :=
  ⟨(nono_iff.mp h).1, closed_of_representable (nono_iff.mp h).2⟩

/-- Exact scope of the implication proved with the paper's coloring input. -/
theorem criteria_of_coloring (pack : Closed G → Ternary G) :
    (Representable G ↔ Closed G) ∧
    (FixedPointFreeRepresentable G ↔ Closed G) ∧
    (SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G) := by
  have step (hc : Closed G) : FixedPointFreeRepresentable G := ternary_to_fpf (pack hc)
  have rep : Representable G ↔ Closed G := by
    refine ⟨closed_of_representable, fun hc => ?_⟩
    obtain ⟨f,hf,-⟩ := step hc
    exact ⟨f,hf⟩
  exact ⟨rep, ⟨closed_of_fpf, step⟩, nono_iff.trans (and_congr_right fun _ => rep)⟩

end FPF
