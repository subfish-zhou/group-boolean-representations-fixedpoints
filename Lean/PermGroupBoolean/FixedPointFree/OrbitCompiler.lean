/-
# FixedPointFree/OrbitCompiler.lean — the honest source-orbit / union compiler

This file isolates the two facts which finite `KActExact` separation does not
supply: one label per source orbit, and exactness of the *union* of the selected
label graphs (rather than the intersection of their named stabilizers).
No axioms and no `sorry`.
-/

import PermGroupBoolean.FixedPointFree.KActExactDischarge
import PermGroupBoolean.FixedPointFree.Bridge2Helpers
import PermGroupBoolean.FixedPointFree.Bridge2

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- The exact extra datum needed by the source-orbit compiler.  Unlike
`RecoverableActiveBaseSelection`, this predicate concerns only the selected
label graph; it does not mention the zero background or the residual graph. -/
def OrbitSeparatedSelectedExact
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] ∧
    sourceOrbitSeparated labels ∧
    graphStabIn (outsideStab G) (selectedGraph labels) ≤ G

/-- Every `G`-equivariant label family, with its zero background, is preserved
by `G`.  This is the lower-bound half of the real union-graph compiler. -/
theorem le_graphStabIn_residualGraphOf
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) :
    G ≤ graphStabIn (outsideStab G) (residualGraphOf labels) := by
  intro g hgG
  refine ⟨le_outsideStab G hgG, ?_, ?_⟩
  · intro p hp
    cases hp with
    | inl hsel =>
      obtain ⟨α, hα, hpα⟩ := hsel
      left
      exact ⟨α, hα, α.source_invariant p.1 hpα.1 g hgG, by
        rw [hpα.2, α.equivariant g hgG p.1 hpα.1]⟩
    | inr hzero =>
      obtain ⟨hxC, hxNotSel, hy⟩ := hzero
      right
      refine ⟨?_, ?_, ?_⟩
      · intro hFg
        apply hxC
        have hEq : (p.1.rightAct g).rightAct g⁻¹ = p.1 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        exact fullyFixed_rightAct_mem hFg (G.inv_mem hgG)
      · intro hSelg
        apply hxNotSel
        have hEq : (p.1.rightAct g).rightAct g⁻¹ = p.1 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        obtain ⟨β, hβ, hxg⟩ := hSelg
        exact ⟨β, hβ, β.source_invariant _ hxg g⁻¹ (G.inv_mem hgG)⟩
      · rw [hy]
        exact zero_in_fullyFixed G g hgG
  · have hginv : g⁻¹ ∈ G := G.inv_mem hgG
    intro p hp
    cases hp with
    | inl hsel =>
      obtain ⟨α, hα, hpα⟩ := hsel
      left
      exact ⟨α, hα, α.source_invariant p.1 hpα.1 g⁻¹ hginv, by
        rw [hpα.2, α.equivariant g⁻¹ hginv p.1 hpα.1]⟩
    | inr hzero =>
      obtain ⟨hxC, hxNotSel, hy⟩ := hzero
      right
      refine ⟨?_, ?_, ?_⟩
      · intro hFg
        apply hxC
        have hEq : (p.1.rightAct g⁻¹).rightAct g = p.1 := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        exact fullyFixed_rightAct_mem hFg hgG
      · intro hSelg
        apply hxNotSel
        have hEq : (p.1.rightAct g⁻¹).rightAct g = p.1 := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        obtain ⟨β, hβ, hxg⟩ := hSelg
        exact ⟨β, hβ, β.source_invariant _ hxg g hgG⟩
      · rw [hy]
        exact zero_in_fullyFixed G g⁻¹ hginv

/-- Structural compiler: source-orbit separation plus an upper bound for the
actual selected union graph compiles to recoverability.  The zero background
cannot enlarge the stabilizer past the selected graph (`graphStab_residual_le...`),
and the preceding theorem supplies the reverse inclusion by equivariance. -/
theorem recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : OrbitSeparatedSelectedExact G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hne, hsep, hselected⟩ := h
  refine ⟨labels, hne,
    sourcePairwiseDisjoint_of_sourceOrbitSeparated hsep, ?_⟩
  apply le_antisymm
  · exact graphStab_residual_le_of_selected_le labels hselected
  · exact le_graphStabIn_residualGraphOf G labels

end PermGroupBoolean.FixedPointFree
