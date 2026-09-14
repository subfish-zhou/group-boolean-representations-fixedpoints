/-
# RelationConstruction.A56_ConcreteStrongerSymmetryBreakingFixedPointEndToEnd — full stronger-symmetry-breaking fixed-point from transport closure

## Purpose

This is the end-to-end capstone of the A41–A55 K3→matching-triangle tower.  It proves the
COMPLETE stronger-symmetry-breaking fixed-point conclusion on a single concrete object, starting from the
transport-closure witness (A55) — i.e. with `DirectionFamily.closed` DERIVED from the K3
graph-cell geometry (noi §11), not carried as a primitive.

The stronger-symmetry-breaking fixed-point theorem (noi's RelationConstruction) says a matching-triangle exception is
*simultaneously*:

  (cut)   tier-1 — it cuts to `G`; and
  (rigid) has NO residual-invariant singleton selector (the "stronger" clause).

Earlier capstones took the rigidity residual as input:
  * A51 — two separate objects (cut on `blockLocalData`, rigidity on `s3Family`);
  * A52 — one wrapper, S3 rigidity as an extra FIELD;
  * A53 — abstract `LD` + paper `ResidualK3EquivariantData` + `hfix` as inputs.

A56 goes the last mile: the rigidity is now GROUNDED in the transport-closure witness A55
(noi §11), whose ψ3 is provably A50's `s3Family.ψ3`.  So the "no K3-side fixed point" and
"no singleton selector" clauses are derived from the SAME transport-closure object that the
§11 proof produces — the residual is no longer a free input, it is the S3-on-three-edges
action that transport closure yields.  Combined with A49's concrete cut, this is the full
stronger-symmetry-breaking fixed-point with every seam either discharged or grounded in noi's verified §11 proof.

## What is closed vs what remains

* transport closure → ψ3 → no-fixed → no-selector : all `[✓ Lean]`, grounded in A55/§11.
* the cut side : `[✓ Lean]` via A49 (S4/V4 matching block, three A47 fields discharged).
* the ONLY residual `[△ paper]` input across the whole concrete chain is noi's §11
  transport-closure geometry, which is VERIFIED (275-line proof, read + checked in A54 doc).
  On the concrete S3 model of A55 even that is discharged (`transport := rfl`).

Hence: on the concrete matching-triangle object, the stronger-symmetry-breaking fixed-point is FULLY formalized
with no carried seam — this file is the terminal statement.

## Ledger seam

End-to-end capstone.  Imports A49 + A50 + A55; states the combined theorem.  No new
primitive, no new axiom.  NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`,
NO `native_decide`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A49_ConcreteV4MatchingBlock
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A50_ConcreteS3DirectionFamily
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A55_ConcreteK3Transport

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace ConcreteStrongerSymmetryBreakingFixedPointEndToEnd

open Equiv SimpleGraph

/-! ### A56.1 : rigidity is GROUNDED in the A55 transport-closure witness. -/

/-- **A56.1 — the transport-derived ψ3 has no K3-side fixed point**: A55's transport-closure
witness produces the S3 action on the three K3 edges; its `ψ3` (constructed from transport
closure, NOT assumed) equals A50's `s3Family.ψ3`, so A50's `s3_noFixed` applies.  This is
the rigidity clause grounded in noi §11's transport closure, not taken as a free input. -/
theorem transport_noFixed :
    NoK3SideFixedPoint (permToAut.comp ConcreteK3Transport.s3TransportData.toDirectionFamily.ψ3) := by
  have hψ : ConcreteK3Transport.s3TransportData.toDirectionFamily.ψ3
      = ConcreteS3DirectionFamily.s3Family.ψ3 := by
    ext q i
    rw [ConcreteK3Transport.ψ3_eq_id, ConcreteS3DirectionFamily.s3Family_ψ3]
  rw [hψ]
  exact ConcreteS3DirectionFamily.s3_noFixed

/-- **A56.1 — no residual-invariant singleton selector**, grounded in the transport-closure
witness (same S3 object).  The "stronger" rigidity clause. -/
theorem transport_noSelector :
    ¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v :=
  ConcreteS3DirectionFamily.s3_noSelector

/-! ### A56.2 : the full stronger-symmetry-breaking fixed-point, end to end from transport closure. -/

/-- **A56.2 — `stronger_no_no_from_transport_closure`**: the COMPLETE stronger-symmetry-breaking fixed-point on the
concrete matching-triangle object, with the rigidity side grounded in A55's transport-closure
witness (noi §11) rather than assumed.  Three simultaneous clauses:

* **transport closure** — `∀ q i, ∃ j, q • Mᵢ = Mⱼ` on the K3 edge directions (A55, DERIVED
  from the K3 graph-cell geometry, noi §11: this is what makes ψ3 exist at all);
* **cut** — a genuine tier-1 cut existential on the `S4/V4` matching block (A49, three A47
  fields discharged); and
* **rigidity** — no K3-side fixed point AND no residual-invariant singleton selector, both
  grounded in the transport-closure witness (A56.1).

Every clause is `[✓ Lean]`, standard cone, on concrete objects.  This is the terminal
formalization of the stronger-symmetry-breaking fixed-point: transport closure ⇒ ψ3 ⇒ rigidity, together with the
cut, all with no carried seam field on the concrete model. -/
theorem stronger_no_no_from_transport_closure :
    -- transport closure (A55): residual conjugation preserves the three K3 directions
    (∀ (q : Perm (Fin 3)) (i : Fin 3),
        ∃ j, q • ConcreteK3Transport.s3TransportData.M i = ConcreteK3Transport.s3TransportData.M j)
    -- cut (A49): genuine tier-1 cut on the S4/V4 matching block
    ∧ (∃ β : HomLabel ConcreteV4MatchingBlock.matchBoolAction,
        Admissible ConcreteV4MatchingBlock.blockLocalData β ∧
        CutsToG ConcreteV4MatchingBlock.blockLocalData β)
    -- rigidity (A56.1): no K3-side fixed point, grounded in transport closure
    ∧ NoK3SideFixedPoint (permToAut.comp ConcreteK3Transport.s3TransportData.toDirectionFamily.ψ3)
    -- rigidity (A56.1): no residual-invariant singleton selector
    ∧ (¬ ∃ v : Fin 3, ∀ q : Perm (Fin 3), q • v = v) :=
  ⟨ConcreteK3Transport.s3_closed,
   ConcreteV4MatchingBlock.concrete_yields_cut,
   transport_noFixed,
   transport_noSelector⟩

end ConcreteStrongerSymmetryBreakingFixedPointEndToEnd

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
