import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.IdentityInsertionCompiler

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- The full setwise stabilizer, on the original ground `Fin n`, of a Boolean
relation (a family of subsets represented by its characteristic functions). -/
def relationStabilizer (R : Set (BoolSeq n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, x.rightAct σ ∈ R ↔ x ∈ R}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [rightAct_mul, hτ, hσ]
  inv_mem' := by
    intro σ hσ x
    simpa [← rightAct_mul] using (hσ (x.rightAct σ⁻¹)).symm

/-- The relation terminal: fix precisely the members of `R`, and complement
all other cube points.  This construction does not change the ground action. -/
noncomputable def relationSymmetryBreakingFixedPointMap (R : Set (BoolSeq n)) (x : BoolSeq n) : BoolSeq n :=
  by
    classical
    exact if x ∈ R then x else x.complement

private theorem complement_ne_self [Nonempty (Fin n)] (x : BoolSeq n) :
    x.complement ≠ x := by
  intro h
  let i : Fin n := Classical.choice (inferInstance : Nonempty (Fin n))
  have hi := congrFun h i
  cases hx : x i <;> simp [BoolSeq.complement, hx] at hi

@[simp] theorem relationSymmetryBreakingFixedPointMap_fixed_iff [Nonempty (Fin n)]
    (R : Set (BoolSeq n)) (x : BoolSeq n) :
    relationSymmetryBreakingFixedPointMap R x = x ↔ x ∈ R := by
  classical
  by_cases hx : x ∈ R
  · simp [relationSymmetryBreakingFixedPointMap, hx]
  · simp [relationSymmetryBreakingFixedPointMap, hx, complement_ne_self x]

private theorem rightAct_cancel (x y : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (h : x.rightAct σ = y.rightAct σ) : x = y := by
  have h' := congrArg (fun z => z.rightAct σ⁻¹) h
  simpa [← rightAct_mul] using h'

/-- The symmetry group of the relation construction is exactly the full
setwise stabilizer of `R`; this is the same-ground relation-group terminal. -/
theorem sym_relationSymmetryBreakingFixedPointMap [Nonempty (Fin n)] (R : Set (BoolSeq n)) :
    Sym (relationSymmetryBreakingFixedPointMap R) = relationStabilizer R := by
  classical
  apply le_antisymm
  · intro σ hσ x
    rw [← relationSymmetryBreakingFixedPointMap_fixed_iff, ← relationSymmetryBreakingFixedPointMap_fixed_iff]
    constructor
    · intro hx
      have heq := hσ x
      rw [hx] at heq
      exact rightAct_cancel _ _ σ heq.symm
    · intro hx
      have heq := hσ x
      rw [hx] at heq
      exact heq
  · intro σ hσ x
    by_cases hx : x ∈ R
    · have hxσ : x.rightAct σ ∈ R := (hσ x).mpr hx
      simp [relationSymmetryBreakingFixedPointMap, hx, hxσ]
    · have hxσ : x.rightAct σ ∉ R := by
        intro h
        exact hx ((hσ x).mp h)
      simp only [relationSymmetryBreakingFixedPointMap, hx, hxσ, if_false]
      funext i
      rfl

/-- A moving defining relation gives an actual `SymmetryBreakingFixedPointRepresentable` witness,
not merely a moved-to-empty endpoint.  Its fixed points are exactly `R`. -/
theorem symmetryBreakingFixedPointRepresentable_of_moving_relation [Nonempty (Fin n)]
    (G : Subgroup (Equiv.Perm (Fin n))) (R : Set (BoolSeq n))
    (hstab : relationStabilizer R = G)
    (hne : R.Nonempty)
    (hmove : ∀ x ∈ R, ∃ σ : Equiv.Perm (Fin n),
      σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) :
    SymmetryBreakingFixedPointRepresentable G := by
  refine ⟨relationSymmetryBreakingFixedPointMap R, (sym_relationSymmetryBreakingFixedPointMap R).trans hstab, ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, (relationSymmetryBreakingFixedPointMap_fixed_iff R x).2 hx⟩
  · intro x hx
    have hxR := (relationSymmetryBreakingFixedPointMap_fixed_iff R x).1 hx
    obtain ⟨σ, hσG, hσne, hσx⟩ := hmove x hxR
    exact ⟨σ, by simpa [sym_relationSymmetryBreakingFixedPointMap R, hstab] using hσG, hσne, hσx⟩

end BooleanFixedPointSymmetry.DanusTransitive
