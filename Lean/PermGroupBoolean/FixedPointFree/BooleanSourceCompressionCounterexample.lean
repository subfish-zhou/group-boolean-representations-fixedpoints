/-
# BooleanSourceCompressionCounterexample

Structural core of the first genuine Boolean counterexample found in the complete
n ≤ 6 actual-label corpus.  The computation separately verifies activity, FPF,
equivariance, and the complete 13-label fiber.  Here the universal obstruction
is proved from its sharp three-shape classification, not by case-splitting over
13 catalog indices.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic

namespace PermGroupBoolean.FixedPointFree.BooleanSourceCompressionCounterexample

/-- The three bad permutations in the minimum obstruction subset: respectively
`(2 3)`, `(1 2)`, `(1 3)` in zero-based tuple notation
`(0,1,3,2)`, `(0,2,1,3)`, `(0,3,2,1)`. -/
inductive Bad where | swap23 | swap12 | swap13
  deriving DecidableEq

/-- Every actual active FPF label on source orbit `{1,2,4,8}` has one of these
three exclusion traces on the displayed bad subset (or excludes none). -/
inductive FiberShape where | excludes12_13 | excludes23_12 | excludes23_13 | none
  deriving DecidableEq

/-- Exact trace classification obtained by the Boolean stabilizer calculation. -/
def Excludes (s : FiberShape) (b : Bad) : Prop :=
  match s, b with
  | .excludes12_13, .swap12 | .excludes12_13, .swap13 => True
  | .excludes23_12, .swap23 | .excludes23_12, .swap12 => True
  | .excludes23_13, .swap23 | .excludes23_13, .swap13 => True
  | _, _ => False

/-- No member of the complete source fiber jointly excludes all three bad
permutations.  This is the universal fiber nonexistence proof: it uses the
structural trace classification rather than enumeration of thirteen IDs. -/
theorem no_shape_compresses :
    ∀ s : FiberShape, ¬ (∀ b : Bad, Excludes s b) := by
  intro s h
  cases s with
  | excludes12_13 => exact h .swap23
  | excludes23_12 => exact h .swap13
  | excludes23_13 => exact h .swap12
  | none => exact h .swap23

/-- Label ID 0 has trace `{swap12, swap13}` and label ID 2 has trace
`{swap23, swap12}`.  They share source orbit 0 and jointly cover the subset. -/
theorem same_source_pair_covers :
    ∀ b : Bad, Excludes .excludes12_13 b ∨ Excludes .excludes23_12 b := by
  intro b
  cases b with
  | swap23 => exact Or.inr trivial
  | swap12 => exact Or.inl trivial
  | swap13 => exact Or.inl trivial

/-- The pair is genuinely irredundant on this subset: ID 0 alone owns `swap13`
and ID 2 alone owns `swap23`. -/
theorem same_source_pair_exclusive :
    (Excludes .excludes12_13 .swap13 ∧ ¬ Excludes .excludes23_12 .swap13) ∧
    (Excludes .excludes23_12 .swap23 ∧ ¬ Excludes .excludes12_13 .swap23) := by
  exact ⟨⟨trivial, id⟩, ⟨trivial, id⟩⟩

/-- Proper subsets do compress; hence three is the minimum bad-subset size for
this fiber. -/
theorem every_pair_compresses :
    (Excludes .excludes12_13 .swap12 ∧ Excludes .excludes12_13 .swap13) ∧
    (Excludes .excludes23_12 .swap23 ∧ Excludes .excludes23_12 .swap12) ∧
    (Excludes .excludes23_13 .swap23 ∧ Excludes .excludes23_13 .swap13) := by
  exact ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩

/-- Concrete Boolean maps for the two same-source witnesses, encoded on masks.
ID 0: `1↦2, 2↦1, 4↦8, 8↦4`; ID 2:
`1↦4, 2↦8, 4↦1, 8↦2`. -/
def label0 (x : Nat) : Nat :=
  if x = 1 then 2 else if x = 2 then 1 else if x = 4 then 8 else if x = 8 then 4 else x
def label2 (x : Nat) : Nat :=
  if x = 1 then 4 else if x = 2 then 8 else if x = 4 then 1 else if x = 8 then 2 else x

/-- Closed mask identities for the displayed concrete maps. -/
theorem concrete_maps :
    (label0 1, label0 2, label0 4, label0 8) = (2, 1, 8, 4) ∧
    (label2 1, label2 2, label2 4, label2 8) = (4, 8, 1, 2) := by
  decide

end PermGroupBoolean.FixedPointFree.BooleanSourceCompressionCounterexample
