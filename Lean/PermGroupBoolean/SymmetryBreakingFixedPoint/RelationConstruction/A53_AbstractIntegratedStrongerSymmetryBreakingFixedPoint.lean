/-
# RelationConstruction.A53_AbstractIntegratedStrongerSymmetryBreakingFixedPoint — abstract-LD integrated wrapper (interface)

## Purpose

A52 gave a single-carrier integrated witness but with the rigidity residual `S3` as a
concrete EXTRA FIELD (`R = Perm (Fin 3)` supplied, not computed from `LD`).  Noi's caveat:
A52 does NOT close the abstract `LD` → residual/action construction; that is a separate
paper-side step.

This file takes the honest Lean step in that direction: it abstracts A52 away from the
concrete `S3` to an ARBITRARY local datum `LD` equipped with paper-supplied
K3-equivariant residual data whose image has no K3-side fixed point (A43).  The wrapper
DERIVES the A52 `rigid` (no-selector) clause and bundles it with the cut side into a
single-object `IntegratedStrongerSymmetryBreakingFixedPointWitness` on that abstract `LD`.

The residual on the three K3 directions `Fin 3` is taken to be the paper hom's image
action `q • w := d.φ q w` (`φ : Q →* Aut(triangleGraph)`, acting on `Fin 3` vertices).
Then A52's `rigid` field (`¬ ∃ w:Fin 3, ∀ q, q • w = w`) is EXACTLY A43's
`NoK3SideFixedPoint d.φ`, definitionally — no `sorry`, no placeholder.

Honest boundary: the K3-equivariant residual data `d` and its no-fixed-point property
`hfix` are `[△ paper]` INPUTS (the paper-side residual→matching construction for the
given symmetry-breaking fixed-point setting).  A53 does NOT construct them from `LD`; that abstract derivation
stays paper-side.  A53 adds the Lean IMPLICATION: *for any `LD`, once paper supplies
K3-equivariant residual data with no fixed point, the single-object integrated
stronger-symmetry-breaking fixed-point witness exists on `LD`.*  A52's concrete inhabitant is the special case
`d :=` A50's discharged `S3` data.

## Ledger seam

Interface-abstraction wrapper.  Imports A43 + A52; states one implication and re-derives
A52's concrete witness through it.  A52/A51 NOT modified.  No new primitive, no new axiom.
NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True`, NO `Cert.*`.  Expected
`#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.

### Ledger caveat (Noi, precise wording — preserve)

* **A53 `[✓ Lean interface implication]`.**  The proved content is exactly the implication
  surface
  `hcut + ResidualK3EquivariantData d + NoK3SideFixedPoint d.φ → IntegratedStrongerSymmetryBreakingFixedPointWitness LD`
  (`integratedWitness_of_equivariantData`).  The `imageAction d.φ` choice makes A52's
  `rigid` field *definitionally* the A43 `NoK3SideFixedPoint d.φ` statement under the
  induced action — no second residual-action primitive, no re-proof.
* **Inputs `d : ResidualK3EquivariantData` and `hfix : NoK3SideFixedPoint d.φ` remain
  `[△ paper]`** for an arbitrary symmetry-breaking fixed-point `LD`.  A53 does NOT prove that an arbitrary `LD`
  produces the K3 residual/matching data; it only says: *once paper supplies that data,
  the integrated stronger-symmetry-breaking fixed-point wrapper closes on `LD`.*
* **`recovers_A52` is a specialization, not a parallel object.**  A52's concrete inhabitant
  is this abstract implication instantiated at A50's discharged `S3` data
  (`s3EquivData` / `s3_noFixed`) — confirming A53 genuinely subsumes A52.
* No `A54` unless 子鱼 asks for the actual paper-side construction of
  `ResidualK3EquivariantData + hfix` from native `LD`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A43_ResidualK3Equivariance
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A52_IntegratedStrongerSymmetryBreakingFixedPoint

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace AbstractIntegratedStrongerSymmetryBreakingFixedPoint

open Equiv SimpleGraph

/-! ### A53.1 : the K3-image action on the three directions. -/

/-- The paper hom `φ : Q →* Aut(triangleGraph)` acts on the three K3 directions
`Fin 3` by `q • w := φ q w`.  Packaged as a `MulAction Q (Fin 3)` so it can fill A52's
`act_R` field. -/
def imageAction {Q : Type} [Group Q]
    (φ : Q →* (triangleGraph ≃g triangleGraph)) : MulAction Q (Fin 3) where
  smul q w := φ q w
  one_smul w := by
    show φ 1 w = w
    rw [map_one]; rfl
  mul_smul q r w := by
    show φ (q * r) w = φ q (φ r w)
    rw [map_mul]; rfl

@[simp] theorem imageAction_smul {Q : Type} [Group Q]
    (φ : Q →* (triangleGraph ≃g triangleGraph)) (q : Q) (w : Fin 3) :
    (letI := imageAction φ; q • w) = φ q w := rfl

/-! ### A53.2 : the abstract implication (paper residual data ⇒ integrated witness). -/

/-- **A53.2 — `integratedWitness_of_equivariantData`**: for ANY local datum `LD` that

* has a tier-1 cut (`hcut`), and
* comes with paper-supplied K3-equivariant residual data `d`
  (`ResidualK3EquivariantData Q k3Iso`, A43) whose image has no K3-side fixed point
  (`hfix : NoK3SideFixedPoint d.φ`),

the single-object integrated stronger-symmetry-breaking fixed-point witness (A52) exists on `LD` itself, with the
residual acting on the three directions via `d.φ`.  A52's `rigid` field is EXACTLY
`hfix` (definitionally, through `imageAction`) — no re-proof, no classification.

This abstracts A52 off the concrete `S3`: the residual is an arbitrary paper input. -/
def integratedWitness_of_equivariantData
    {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    (hcut : ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β)
    (d : ResidualK3EquivariantData Q k3Iso)
    (hfix : NoK3SideFixedPoint d.φ) :
    IntegratedStrongerSymmetryBreakingFixedPoint.IntegratedStrongerSymmetryBreakingFixedPointWitness LD where
  cut := hcut
  R := Q
  group_R := inferInstance
  act_R := imageAction d.φ
  rigid := by
    -- With `act_R := imageAction d.φ`, `q • w = d.φ q w`, so the goal
    -- `¬ ∃ w, ∀ q, q • w = w` is exactly `NoK3SideFixedPoint d.φ = ¬ ∃ w, ∀ q, d.φ q w = w`.
    rintro ⟨w, hw⟩
    exact hfix ⟨w, fun q => hw q⟩

/-! ### A53.3 : A52's concrete witness recovered as the special case. -/

/-- **A53.3 — `recovers_A52`**: the concrete A52 witness is the special case of A53's
abstract implication where the paper input is A50's discharged `S3` equivariance data
(`s3EquivData`) with its `s3_noFixed`.  This confirms A53 genuinely subsumes A52 (the
abstract wrapper, instantiated at the concrete discharged data, gives an integrated
witness on the concrete cut carrier). -/
noncomputable def recovers_A52 :
    IntegratedStrongerSymmetryBreakingFixedPoint.IntegratedStrongerSymmetryBreakingFixedPointWitness
      ConcreteV4MatchingBlock.blockLocalData :=
  integratedWitness_of_equivariantData
    ConcreteV4MatchingBlock.blockLocalData
    ConcreteV4MatchingBlock.concrete_yields_cut
    ConcreteS3DirectionFamily.s3EquivData
    ConcreteS3DirectionFamily.s3_noFixed

/-- **A53.3 — `abstract_integrated_nonempty`**: for any `LD` with a cut and paper
K3-equivariant no-fixed-point residual data, the integrated witness type is inhabited. -/
theorem abstract_integrated_nonempty
    {BA : BoolAction} (LD : LocalData BA)
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    {Q : Type} [Group Q] [MulAction Q V]
    {k3Iso : Λ ≃g triangleGraph}
    (hcut : ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β)
    (d : ResidualK3EquivariantData Q k3Iso)
    (hfix : NoK3SideFixedPoint d.φ) :
    Nonempty (IntegratedStrongerSymmetryBreakingFixedPoint.IntegratedStrongerSymmetryBreakingFixedPointWitness LD) :=
  ⟨integratedWitness_of_equivariantData LD hcut d hfix⟩

end AbstractIntegratedStrongerSymmetryBreakingFixedPoint

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
