/-
# PermGroupBoolean.Externals.Whitney

Formerly an axiom: Whitney line-graph reconstruction theorem.
**2026-07-03 (Whitney/Jung sprint Phase 5)**: Now a *theorem* backed by
the Jung 1966 Lean proof, no longer a project axiom.

## Reference

- Hassler Whitney, "Congruent Graphs and the Connectivity of Graphs",
  American Journal of Mathematics 54(1), 150–168 (1932),
  doi:10.2307/2371086.
- H. A. Jung, "Zu einem Isomorphiesatz von H. Whitney für Graphen",
  Math. Ann. 164 (1966), 270–271.

## Statement

For finite simple graphs `G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂`
without isolated vertices, without isolated edges, and without a 4-vertex
connected component: every line-graph isomorphism `G₁.lineGraph ≃g
G₂.lineGraph` lifts to a vertex isomorphism `G₁ ≃g G₂`.

## Status in Mathlib

Mathlib v4.28 has `Mathlib.Combinatorics.SimpleGraph.LineGraph` with
the basic API (`SimpleGraph.lineGraph`,
`SimpleGraph.lineGraph_adj_iff_exists`, `SimpleGraph.lineGraph_bot`)
but *not* Whitney's inverse theorem or the automorphism-descent
statement. This project supplies the missing content by formalising
Jung 1966 in `Externals/Whitney/Jung1966/`.

## Provenance

Concrete Lean proof is in
`PermGroupBoolean.Externals.Whitney.Jung1966.whitney_jung1966`
(composed from Phase 0-5 files under `Externals/Whitney/Jung1966/`).
This wrapper name is preserved for backwards compatibility with
downstream callers (`A.10` in `Q2B2/A10_MultiAtom.lean` and
`Q2B2/A91_VennNonrecoverablePairProducer.lean`) that still refer
to `Externals.Whitney.Whitney_line_graph_axiom`.

The suffix `_axiom` in the name is now historical only; the
declaration is a `theorem`, not an `axiom`.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Externals.Whitney.Jung1966.Main

namespace PermGroupBoolean.Externals.Whitney

open PermGroupBoolean.Q2nono.Q2B2.Cert

/-- **Whitney/Jung line-graph reconstruction theorem** —
Whitney (1932, Amer. J. Math. 54, 150–168) + Jung (1966, Math. Ann. 164).
Formerly an axiom; now discharged by
`PermGroupBoolean.Externals.Whitney.Jung1966.whitney_jung1966`. -/
theorem Whitney_line_graph_axiom : WhitneyLineGraphReconstructionStatement :=
  PermGroupBoolean.Externals.Whitney.Jung1966.whitney_jung1966

end PermGroupBoolean.Externals.Whitney
