/-
# SourceChangingStructuralCounterexample

A genuine Boolean-coordinate obstruction to universal source exchange.  For the
natural Klein four action on four coordinates, the stabilizer of the middle
source `X2_v4` contains `(01)(23)`, while the proposed target `Y1_v4` is moved
by that element.  Hence no equivariant label can carry `X2_v4` to `Y1_v4`.

This is an obstruction to the proposed *universal migration lemma*, not to the
total recoverability bridge: the same concrete action has the independent
certificate `V4_recoverable`.
-/

import PermGroupBoolean.FixedPointFree.SourceChangingCoverageClones
import PermGroupBoolean.FixedPointFree.FiniteCerts.V4

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry
open FiniteCerts

/-- The middle source is fixed by the nontrivial V4 element `klein_a`. -/
theorem v4_X2_fixed_by_klein_a :
    X2_v4.rightAct klein_a = X2_v4 := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [X2_v4, BoolSeq.rightAct, klein_a]

/-- The singleton target `Y1_v4` is moved by that same stabilizer element. -/
theorem v4_Y1_moved_by_klein_a :
    Y1_v4.rightAct klein_a ≠ Y1_v4 := by
  intro h
  have h2 := congrFun h 2
  simp [BoolSeq.rightAct, Y1_v4, klein_a] at h2

/-- A concrete failure of universal source migration on the same Boolean
coordinate set: no active FPF V4-equivariant label based at `X2_v4` can retain
the target `Y1_v4`.  The failure is the real stabilizer-inclusion obstruction,
not an abstract record or a shortage postulate. -/
theorem v4_no_sourceChangingLabel_X2_to_Y1 :
    ¬ ∃ β : ActiveFixedPointFreeLabel V4_group,
      X2_v4 ∈ β.source ∧ β.label X2_v4 = Y1_v4 := by
  intro hex
  have hcompat :=
    (sourceChangingLabel_iff_stabilizer_le V4_group X2_v4 Y1_v4).mp hex |>.1
  have hfixed := hcompat ⟨klein_a, klein_a_mem_V4⟩ v4_X2_fixed_by_klein_a
  exact v4_Y1_moved_by_klein_a hfixed

/-- The structural counterexample does not refute the headline bridge: this
same action has a checked recoverable active base selection. -/
theorem v4_sourceChangingFailure_still_recoverable :
    RecoverableActiveBaseSelection V4_group :=
  V4_recoverable

end PermGroupBoolean.FixedPointFree
