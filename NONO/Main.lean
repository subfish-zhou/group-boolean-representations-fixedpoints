/-
Q2 · Adapted from the 6.2astra NONO solution (19 October 2026).
Original problem by Ziyu Zhou. Apache 2.0, see lakefile.lean.
Reorganized imports and proofs for the prescribed-orbit theorem.
-/
import NONO.BooleanModel
import NONO.Exact

open PermGroupBoolean

namespace BooleanFixedPointSymmetry

variable {n : Nat}

/-- Every nontrivial representable coordinate group has an exact representative
with a nonempty fixed-point set disjoint from the fully fixed layer. -/
theorem representable_imp_pointwiseSymmetryBreakingFixedPoint_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (hG : G ≠ ⊥) (hRep : Representable G) :
    PointwiseSymmetryBreakingFixedPointRepresentable G := by
  classical
  obtain ⟨old, hold⟩ := hRep
  obtain ⟨next, hnext, hfixed, houtside⟩ := SetModel.representable_fixed hG
    ⟨toSetFunction old, by rw [aut_toSetFunction, hold]⟩
  have hsym : Sym (toBoolFunction next) = G := by rw [sym_toBoolFunction, hnext]
  refine ⟨toBoolFunction next, hsym, ?_⟩
  apply (PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed hsym).mpr
  constructor
  · obtain ⟨state, hstate⟩ := hfixed
    refine ⟨stateSetEquiv.symm state, ?_⟩
    simp only [toBoolFunction, Equiv.apply_symm_apply, hstate]
  · intro state hstate hfull
    apply houtside (stateSetEquiv state) ?_ (full_stateSet.mp hfull)
    have heq := congrArg stateSetEquiv hstate
    simpa only [toBoolFunction, Equiv.apply_symm_apply] using heq

/-- The pointwise NONO variant is exactly representability together with
nontriviality. This does not assert the stronger uniform-`σ` condition. -/
theorem pointwise_nono_iff {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n] :
    PointwiseSymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Representable G := by
  classical
  constructor
  · rintro ⟨f, hf, ⟨x, hx⟩, hm⟩
    obtain ⟨σ, hσ, hne, -⟩ := hm x hx
    exact ⟨fun hbot => hne (Subgroup.mem_bot.mp ((hf.trans hbot) ▸ hσ)), f, hf⟩
  · rintro ⟨hG, hRep⟩
    exact representable_imp_pointwiseSymmetryBreakingFixedPoint_representable hG hRep

end BooleanFixedPointSymmetry
