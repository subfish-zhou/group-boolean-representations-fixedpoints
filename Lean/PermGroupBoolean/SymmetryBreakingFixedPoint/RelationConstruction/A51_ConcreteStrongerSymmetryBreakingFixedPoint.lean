/-
# RelationConstruction.A51_ConcreteStrongerSymmetryBreakingFixedPoint — end-to-end concrete stronger-symmetry-breaking fixed-point capstone

## Purpose

A49 gave a concrete cut-side instance (genuine tier-1 cut, 0 carried field) and A50 gave
a concrete ψ3-side instance (full-`S3` residual, no K3-side fixed point + no-selector,
0 carried field).  This capstone is the **paired non-vacuity / capstone conjunction** of
the two: it records that BOTH halves of the "stronger symmetry-breaking fixed-point" conclusion are inhabited by
concrete, kernel-checked objects, with every former seam field discharged.

**Ledger caveat (Noi 2026-07-01).**  This is a *paired conjunction*, NOT a single
integrated concrete local object.  The two conjuncts live on DIFFERENT concrete objects:
the cut side is witnessed on `ConcreteV4MatchingBlock.blockLocalData` (an `S4/V4` cut
object), and the rigidity side on `ConcreteS3DirectionFamily.s3Family` (a maximal-`S3`
residual on `Fin 3`).  The theorem proves the two interface families are **jointly
consistent / non-overconstrained** in the logical sense — it does NOT (yet) assert that
one and the same concrete `LocalData`+residual package carries both the cut-side V4 block
and the ψ3-side residual action.  If a single all-fields integrated object is wanted
later, add an *additive* product/record wrapper gluing A49 and A50 into one `LocalData`
package — do NOT rewrite this file.

The stronger-symmetry-breaking fixed-point theorem (Noi's RelationConstruction) says a matching-triangle exception is
*simultaneously*:
  (cut)   tier-1 — it cuts to `G`; and
  (rigid) has NO residual-invariant singleton selector (the "stronger" clause,
          strengthening the plain symmetry-breaking fixed-point by ruling out the selector escape).

A49 witnesses (cut) on a concrete `S4/V4` cut object; A50 witnesses (rigid) on a
concrete maximal-`S3` residual object.  `concrete_stronger_no_no` records that both
non-vacuity witnesses exist and are kernel-checked — the interface is not just
individually satisfiable but jointly inhabited (as a conjunction over the two concrete
objects), closing the non-vacuity question for the whole A41–A50 tower.

## Ledger seam

Capstone / aggregation file — a **paired capstone conjunction**, 0 new primitives,
demonstrating compatibility of the tower interfaces (NOT abstract-`LocalData` closure and
NOT a single integrated object).  Imports A49 + A50, states the combined non-vacuity
theorem.  No new primitive, no new axiom.  NO `sorry`, NO `admit`, NO new `axiom`,
NO `opaque`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A49_ConcreteV4MatchingBlock
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A50_ConcreteS3DirectionFamily

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace ConcreteStrongerSymmetryBreakingFixedPoint

open Equiv SimpleGraph

/-! ### A51.1 : the two concrete conclusions, restated at the capstone. -/

/-- **A51.1 — cut side (A49)**: a concrete `S4/V4` matching object yields a genuine
tier-1 cut existential, with all three former `[△ paper]` block fields discharged. -/
theorem concrete_cut_side :
    ∃ β : HomLabel ConcreteV4MatchingBlock.matchBoolAction,
      Admissible ConcreteV4MatchingBlock.blockLocalData β ∧
      CutsToG ConcreteV4MatchingBlock.blockLocalData β :=
  ConcreteV4MatchingBlock.concrete_yields_cut

/-- **A51.1 — rigidity side (A50)**: the maximal concrete `S3` residual has no
residual-invariant singleton selector — the "stronger" clause — with both former
carried fields (`closed`, `k3Iso_matches`) discharged. -/
theorem concrete_rigidity_side :
    ¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v :=
  ConcreteS3DirectionFamily.s3_noSelector

/-- **A51.1 — rigidity via no K3-side fixed point (A50)**: the equivalent
fixed-point form, likewise discharged. -/
theorem concrete_noK3Fixed :
    NoK3SideFixedPoint (permToAut.comp ConcreteS3DirectionFamily.s3Family.ψ3) :=
  ConcreteS3DirectionFamily.s3_noFixed

/-! ### A51.2 : the combined stronger-symmetry-breaking fixed-point non-vacuity theorem. -/

/-- **A51.2 — `concrete_stronger_no_no`**: the stronger-symmetry-breaking fixed-point interface is JOINTLY
inhabited by concrete, kernel-checked objects.  Both halves hold with 0 carried seam
field:

* the cut side — a concrete `S4/V4` matching object produces a genuine tier-1 cut
  (`∃ β, Admissible ∧ CutsToG`), the three A47 block fields all discharged (A49); and
* the rigidity side — the maximal concrete `S3` residual has no residual-invariant
  selector and no K3-side fixed point, both A46 carried fields discharged (A50).

This closes the non-vacuity question for the entire A41–A50 K3→matching-triangle tower:
every seam interface built along the way is demonstrably satisfiable by a concrete
paper-faithful object, not merely assumed. -/
theorem concrete_stronger_no_no :
    (∃ β : HomLabel ConcreteV4MatchingBlock.matchBoolAction,
        Admissible ConcreteV4MatchingBlock.blockLocalData β ∧
        CutsToG ConcreteV4MatchingBlock.blockLocalData β)
    ∧ (¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v)
    ∧ NoK3SideFixedPoint (permToAut.comp ConcreteS3DirectionFamily.s3Family.ψ3) :=
  ⟨concrete_cut_side, concrete_rigidity_side, concrete_noK3Fixed⟩

end ConcreteStrongerSymmetryBreakingFixedPoint

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
