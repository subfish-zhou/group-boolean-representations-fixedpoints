/-
# RelationConstruction.A31_B2VennEmbedding — Sub-BC1 seam-(d) Venn embedding model (八千代 build)

Builds Noi's Sub-BC1 §F: the natural Venn-cell layer model that DERIVES A23's
`NaturalAnFlagInterface` embedding fields (`flagEmbed`, `flagEmbed_inj`,
`flag_equivariant`) from membership-pattern geometry, instead of carrying them as
opaque interface fields. This is the seam-(d) §6.1 construction model.

  [✓ Lean]  `flagEmbed_inj` DERIVED from `cellOf` membership-pattern injectivity
            (`cell_pattern` round-trips through `pattern`); `flag_equivariant`
            DERIVED from `qAct_pattern` (the qAct permutes membership patterns by
            θ). The interface fields become theorems about the Venn model.
  [△ paper] `NaturalVennLayer`'s geometry — that the first-faithful layer's cells
            ARE membership-pattern cells (`pattern`/`cellOf`/`cell_pattern`) and
            that `qAct` permutes patterns by `θ` (`qAct_pattern`) — is the §6.1
            Venn-layer construction, carried as fields. This is exactly the
            `[△ paper geometry]` Noi flagged: the natural model's existence.

**Honesty note (Noi Sub-BC1 §F catch, A23 v2):** A23 v2 already removed the
unconditional `q_action_maps` closure field. This file's `q_action h U := θ(h)·U`
is NOT required to map `flagSet` into itself for arbitrary `h` (a generic `A_n`
element does NOT preserve the initial-segment chain flag). A23 v2 DERIVES that
closure only under the per-`h` stabilizer hypothesis `qSetwise h selector =
selector`; so this file supplies only `flag_equivariant` (true for all `h`) and
global `flagEmbed_inj`, never a false global-closure claim.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A23_NaturalAnFlagInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA}

/-- **Sub-BC1 §F natural Venn-cell layer.** The §6.1 construction data: the
first-faithful layer's `Ω0` carries membership-pattern cells over a natural
coordinate family `X` (`|X|=n`), and the quotient `qAct` permutes patterns by an
`A_n`-model `θ`. The flag selector is the initial-segment family's cell image. -/
structure NaturalVennLayer (L : SeparatedFirstFaithfulLayer LD) where
  /-- the natural coordinate family `X` (`|X|=n`). -/
  X : Type
  x_fintype : Fintype X
  x_decEq : DecidableEq X
  /-- the `A_n`-model permutation type acting on `X`. -/
  theta : LD.H → Equiv.Perm X
  theta_id : Equiv.Perm X
  theta_id_eq : theta_id = 1
  /-- `θ`'s kernel is exactly `G`. -/
  theta_kernel : ∀ h : LD.H, theta h = 1 → (h : BA.K0) ∈ LD.G
  /-- membership pattern of an `Ω0`-cell against the natural coordinates. -/
  pattern : L.Ω0 → Finset X
  /-- the Venn cell realizing a given membership pattern. -/
  cellOf : Finset X → L.Ω0
  /-- **§6.1 cell existence/separation:** `cellOf` round-trips through `pattern`
  (distinct patterns ↦ distinct cells). Carried geometry. -/
  cell_pattern : ∀ U : Finset X, pattern (cellOf U) = U
  /-- **§6.1 cell faithfulness:** every `Ω0`-cell is recovered from its pattern by
  `cellOf` (pattern and cellOf are mutually inverse — the layer is exactly the
  Venn/Boolean layer of the natural coordinates). Carried geometry. -/
  cellOf_pattern : ∀ ω : L.Ω0, cellOf (pattern ω) = ω
  /-- **§6.1 equivariance:** `qAct h` permutes membership patterns by `θ h`.
  Carried geometry (the natural-model action). -/
  qAct_pattern : ∀ (h : LD.H) (ω : L.Ω0),
    pattern (L.qAct h ω) = (pattern ω).image (theta h)

namespace NaturalVennLayer

variable {L : SeparatedFirstFaithfulLayer LD} (V : NaturalVennLayer L)

attribute [instance] NaturalVennLayer.x_fintype NaturalVennLayer.x_decEq

/-- **`cellOf` is globally injective (DERIVED).** Distinct membership patterns give
distinct cells, because `pattern ∘ cellOf = id`. This is A23's `flagEmbed_inj`. -/
theorem cellOf_injective : Function.Injective V.cellOf := by
  intro U W h
  have : V.pattern (V.cellOf U) = V.pattern (V.cellOf W) := by rw [h]
  rwa [V.cell_pattern, V.cell_pattern] at this

/-- **Equivariance of `cellOf` (DERIVED).** `qAct h (cellOf U) = cellOf (U.image (θ h))`.
This is A23's `flag_equivariant`, proved from `qAct_pattern` + `cell_pattern`
injectivity. -/
theorem cellOf_equivariant (h : LD.H) (U : Finset V.X) :
    L.qAct h (V.cellOf U) = V.cellOf (U.image (V.theta h)) := by
  -- rewrite LHS via cellOf_pattern: qAct h (cellOf U) = cellOf (pattern (qAct h (cellOf U)))
  rw [← V.cellOf_pattern (L.qAct h (V.cellOf U))]
  -- now goal: cellOf (pattern (qAct h (cellOf U))) = cellOf (U.image (θ h))
  congr 1
  -- pattern (qAct h (cellOf U)) = (pattern (cellOf U)).image (θ h) = U.image (θ h)
  rw [V.qAct_pattern, V.cell_pattern]

/-- The flag object type for the natural model: subsets of `X` (we use the full
powerset as the carrier; the selector picks out the initial-segment flag). -/
def flagObjType : Type := Finset V.X

/-- **Build A23's `NaturalAnFlagInterface` from the Venn layer (DERIVED).** Given
the natural flag family `flagSet : Finset (Finset X)` and the Sub-D1' rigidity
witness (A24, transported to this model), this constructs the full interface with
`flagEmbed_inj` and `flag_equivariant` PROVED from the Venn geometry. -/
def toInterface
    (n : Nat) (hn : 5 ≤ n)
    (flagSet : Finset (Finset V.X))
    (rigid : ∀ h : LD.H,
      (∀ U ∈ flagSet, U.image (V.theta h) ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ W ∈ flagSet, W.image (V.theta h) = U) →
      V.theta h = 1) :
    NaturalAnFlagInterface L where
  n := n
  hn := hn
  QuotElt := Equiv.Perm V.X
  theta := V.theta
  theta_id := 1
  theta_kernel := V.theta_kernel
  FlagObj := Finset V.X
  flag_fintype := inferInstance
  flag_decEq := inferInstance
  flagEmbed := V.cellOf
  flagSet := flagSet
  selector := flagSet.image V.cellOf
  selector_eq := rfl
  flagEmbed_inj := V.cellOf_injective
  q_action := fun h U => U.image (V.theta h)
  flag_equivariant := V.cellOf_equivariant
  flag_stabilizer_trivial := rigid

/-- **End-to-end (seam d Branch-1 from Venn model):** the selector built from the
Venn layer is `Q`-regular, hence (via A17/A23 T4) yields the natural-branch cut. -/
theorem selector_rigid_of_venn
    (n : Nat) (hn : 5 ≤ n)
    (flagSet : Finset (Finset V.X))
    (rigid : ∀ h : LD.H,
      (∀ U ∈ flagSet, U.image (V.theta h) ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ W ∈ flagSet, W.image (V.theta h) = U) →
      V.theta h = 1) :
    L.IsQRegular ((V.toInterface n hn flagSet rigid).selector) :=
  (V.toInterface n hn flagSet rigid).selector_rigid_of_interface

end NaturalVennLayer

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction
