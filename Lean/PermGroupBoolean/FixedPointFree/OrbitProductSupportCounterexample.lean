/-
# A two-orbit obstruction to deletion-preservation

This file isolates the smallest diagonal-grid obstruction to the proposed
orbit-product support argument.  The two coordinates are the two source
orbits.  `overgroupConstraint` is the equivariance equation for the element
which swaps both source and target.  Removing the identity value in each
coordinate leaves one point, and that point satisfies the overgroup equation.

The same grid is realised by the action of `C₂ × C₂` on a two-point set through
the first projection.  Its nontrivial kernel is an exact stabilizer of a
constant map, whereas the unique fixed-point-free map is equivariant for the
whole group.  The paper report gives that group-action interpretation in full.
-/

import PermGroupBoolean.Basic

namespace PermGroupBoolean.FixedPointFree.OrbitProductSupportCounterexample

/-- Choices of target values on the two singleton source orbits. -/
abbrev Grid := Bool × Bool

/-- Delete the identity choice at each source point (`false`, respectively
`true`). -/
def IdentityFree (y : Grid) : Prop := y.1 ≠ false ∧ y.2 ≠ true

/-- The strict-overgroup equivariance equation.  The extra element swaps the
source points and complements the target, so its equation is `y₁ = !y₀`. -/
def OvergroupConstraint (y : Grid) : Prop := y.2 = !y.1

/-- A point outside the strict-overgroup diagonal exists in the full grid. -/
theorem fullGrid_avoids_overgroup :
    ∃ y : Grid, ¬ OvergroupConstraint y := by
  exact ⟨(false, false), by simp [OvergroupConstraint]⟩

/-- After deleting the identity in both coordinates, the grid collapses to the
single complement map.  This is the two-by-two deleted-grid lemma. -/
theorem identityFree_eq_complement {y : Grid} (hy : IdentityFree y) :
    y = (true, false) := by
  rcases y with ⟨a, b⟩
  simp only [IdentityFree, Bool.not_eq_false, Bool.not_eq_true] at hy
  simp [hy.1, hy.2]

/-- Every point of the coordinatewise-deleted grid lies on the strict-
overgroup diagonal.  Thus diagonal constraints do not in general preserve
support under deletion of one distinguished value per coordinate. -/
theorem deletedGrid_covered_by_overgroup {y : Grid} (hy : IdentityFree y) :
    OvergroupConstraint y := by
  rw [identityFree_eq_complement hy]
  simp [OvergroupConstraint]

/-- Exact support is nonempty before deletion but empty afterwards. -/
theorem support_not_preserved :
    (∃ y : Grid, ¬ OvergroupConstraint y) ∧
      ¬ (∃ y : Grid, IdentityFree y ∧ ¬ OvergroupConstraint y) := by
  refine ⟨fullGrid_avoids_overgroup, ?_⟩
  rintro ⟨y, hyFree, hyExact⟩
  exact hyExact (deletedGrid_covered_by_overgroup hyFree)

end PermGroupBoolean.FixedPointFree.OrbitProductSupportCounterexample
