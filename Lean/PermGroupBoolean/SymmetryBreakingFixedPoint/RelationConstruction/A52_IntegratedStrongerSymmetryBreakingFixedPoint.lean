/-
# RelationConstruction.A52_IntegratedStrongerSymmetryBreakingFixedPoint — single-object integrated stronger-symmetry-breaking fixed-point wrapper

## Purpose

A51 recorded the stronger-symmetry-breaking fixed-point interface as a *paired* non-vacuity conjunction: the cut
side on `ConcreteV4MatchingBlock.blockLocalData` and the rigidity side on
`ConcreteS3DirectionFamily.s3Family` — two DIFFERENT objects, proving the interfaces are
jointly consistent / non-overconstrained, NOT that one integrated `LocalData` carries
both simultaneously.  Noi accepted that caveat and flagged: an integrated wrapper, if
wanted, should be an ADDITIVE A52 that does not rewrite A51.

This is that A52.  It packages BOTH sides against a SINGLE carrier — the A49
`matchBoolAction` / `blockLocalData` cut object — by additionally equipping that same
local datum with a residual `S3`-action witness of the rigidity (no-selector) side.  The
result is one structure `IntegratedStrongerSymmetryBreakingFixedPointWitness` whose two projections give:

  (cut)   `∃ β, Admissible blockLocalData β ∧ CutsToG blockLocalData β`   (from A49); and
  (rigid) the residual action carried by the SAME witness has no invariant singleton
          selector                                                        (from A50).

The rigidity residual is the maximal `S3 = Perm (Fin 3)` action, carried as an explicit
field of the integrated witness (not a second free-floating object).  `integrated_witness`
exhibits a concrete inhabitant, so the stronger-symmetry-breaking fixed-point conclusion holds on a single named
carrier, closing the "one object, both clauses" question additively.

## Design

- carrier = A49's `blockLocalData` (cut side, untouched);
- the witness ADDS a residual group `R`, a `MulAction R (Fin 3)`, and the two rigidity
  facts (`s3EquivData`-style no-fixed-point + no-selector), instantiated at `R = S3`;
- projections reuse A49's `concrete_yields_cut` and A50's `s3_noSelector` / `s3_noFixed`
  verbatim — no proof is re-done, the wrapper only bundles them onto one record.

## Ledger seam

Additive integration wrapper.  Imports A49 + A50 + A51; introduces one structure and its
concrete inhabitant.  A51 is NOT modified.  No new primitive, no new axiom.  NO `sorry`,
NO `admit`, NO new `axiom`, NO `opaque`, NO `True`, NO `Cert.*`.  Expected `#print axioms`
cone: standard-only `[propext, Classical.choice, Quot.sound]`.

### Ledger caveat (Noi, precise wording — preserve)

* **A52 = integrated wrapper non-vacuity.**  One record (`IntegratedStrongerSymmetryBreakingFixedPointWitness`)
  carrying the cut-side `LD` plus an explicit `S3` rigidity residual; **0 carried proof
  fields** (both projections reuse A49/A50 verbatim).  It proves the stronger-symmetry-breaking fixed-point
  interface *can be bundled into one object without inconsistency*.
* **"single carrier" means single wrapper/record indexed by the cut-side `LD`.**  The `S3`
  residual (`R`, `group_R`, `act_R`, `rigid`) is an EXTRA FIELD of the wrapper — it is NOT
  derived from `LD`'s native residual structure.  So this file must NOT be phrased as
  "abstract `LocalData` internally implies its residual is `S3`" or "the same `LD` derives
  rigidity": the residual is *supplied as a field*, not *computed from `LD`*.
* **A52 does NOT close the abstract paper-side construction** that would derive the `S3`
  residual/action from an arbitrary `LD`.  That abstract-LD derivation is a separate,
  future obligation (only opened if 子鱼 asks for it) — A52 is non-vacuity packaging on a
  concrete carrier, not that closure.  No `A53` is needed for packaging alone.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A49_ConcreteV4MatchingBlock
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A50_ConcreteS3DirectionFamily
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A51_ConcreteStrongerSymmetryBreakingFixedPoint

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace IntegratedStrongerSymmetryBreakingFixedPoint

open Equiv SimpleGraph

/-! ### A52.1 : the integrated witness structure (one carrier, both clauses). -/

/-- **A52.1 — `IntegratedStrongerSymmetryBreakingFixedPointWitness`**: a single record carrying, on ONE cut
carrier `LD`, both stronger-symmetry-breaking fixed-point clauses:

* `cut` — the tier-1 cut existential for `LD` (the A47/A49 cut side); and
* a residual group `R` acting on the three K3 directions (`Fin 3`), together with
* `rigid` — that residual action has NO invariant singleton selector (the "stronger"
  rigidity clause).

Unlike A51 (two free objects), here the rigidity residual `R` and its action are FIELDS
of the same record that owns the cut, so a single inhabitant witnesses both clauses on
one carrier. -/
structure IntegratedStrongerSymmetryBreakingFixedPointWitness {BA : BoolAction} (LD : LocalData BA) where
  /-- The cut side: a genuine tier-1 cut existential for this carrier. -/
  cut : ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β
  /-- The rigidity residual group. -/
  R : Type
  /-- Group structure on the residual. -/
  group_R : Group R
  /-- The residual acts on the three K3 directions. -/
  act_R : MulAction R (Fin 3)
  /-- The rigidity clause: no residual-invariant singleton selector. -/
  rigid :
    letI := group_R
    letI := act_R
    ¬ ∃ v : Fin 3, ∀ q : R, q • v = v

/-! ### A52.2 : the concrete integrated inhabitant (S4/V4 cut ⊗ S3 rigidity). -/

/-- **A52.2 — `integrated_witness`**: the concrete inhabitant on the SINGLE carrier
`ConcreteV4MatchingBlock.blockLocalData`.  The cut field is A49's `concrete_yields_cut`;
the residual is the maximal `S3 = Perm (Fin 3)` carried as a field, with rigidity supplied
by A50's `s3_noSelector`.  One object, both stronger-symmetry-breaking fixed-point clauses, 0 carried seam field. -/
noncomputable def integrated_witness :
    IntegratedStrongerSymmetryBreakingFixedPointWitness ConcreteV4MatchingBlock.blockLocalData where
  cut := ConcreteV4MatchingBlock.concrete_yields_cut
  R := Perm (Fin 3)
  group_R := inferInstance
  act_R := inferInstance
  rigid := ConcreteS3DirectionFamily.s3_noSelector

/-! ### A52.3 : projections — both clauses from the one witness. -/

/-- **A52.3 — cut projection**: the integrated witness yields the tier-1 cut for its
carrier. -/
theorem integrated_cut :
    ∃ β : HomLabel ConcreteV4MatchingBlock.matchBoolAction,
      Admissible ConcreteV4MatchingBlock.blockLocalData β ∧
      CutsToG ConcreteV4MatchingBlock.blockLocalData β :=
  integrated_witness.cut

/-- **A52.3 — rigidity projection**: the SAME integrated witness's residual action has no
invariant singleton selector. -/
theorem integrated_rigid :
    ¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v :=
  integrated_witness.rigid

/-- **A52.3 — `integrated_stronger_no_no`**: both stronger-symmetry-breaking fixed-point clauses hold, carried by
ONE integrated witness on a single carrier (the strengthening of A51's two-object paired
conjunction into a single-object statement, as an additive wrapper). -/
theorem integrated_stronger_no_no :
    Nonempty (IntegratedStrongerSymmetryBreakingFixedPointWitness ConcreteV4MatchingBlock.blockLocalData) :=
  ⟨integrated_witness⟩

end IntegratedStrongerSymmetryBreakingFixedPoint

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
