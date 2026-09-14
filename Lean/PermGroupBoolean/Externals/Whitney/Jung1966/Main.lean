/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 — Main Theorem

Composes the five phases of the Jung 1966 formalization into a single
theorem discharging the concrete
`PermGroupBoolean.Q2nono.Q2B2.Cert.WhitneyLineGraphReconstructionStatement`
proposition.

Reference: H. A. Jung, "Zu einem Isomorphiesatz von H. Whitney für
Graphen", Math. Ann. 164 (1966), 270–271.

The five phases:
- Phase 0 (`Certificates.lean`): concrete def of the statement.
- Phase 1 (`LineGraphBridge.lean`): star ↔ line-graph adjacency bridge.
- Phase 2 (`UniqueAndStar.lean`): Uniqueness Lemma + Star-Injectivity.
- Phase 3 (`ClawPreservation.lean`): Step 1 claw preservation + `k₄`.
- Phase 4 (`ConstructPhi.lean`): Steps 2-5 construction of `φ` + graph iso.
- Phase 5 (this file): wiring.
-/

import PermGroupBoolean.Externals.Whitney.Jung1966.ConstructPhi

namespace PermGroupBoolean.Externals.Whitney.Jung1966

open PermGroupBoolean.Q2nono.Q2B2.Cert

/-- **Whitney/Jung 1966 line-graph reconstruction theorem** —
concrete Lean proof following Jung 1966. -/
theorem whitney_jung1966 : WhitneyLineGraphReconstructionStatement := by
  intro V₁ V₂ _ _ _ _ G₁ G₂
    hG₁_no_iso_vertex hG₁_no_iso_edge hG₁_no_4
    hG₂_no_iso_vertex hG₂_no_iso_edge hG₂_no_4 hIso
  obtain ⟨ψ⟩ := hIso
  exact ⟨phiAsGraphIso ψ hG₁_no_iso_vertex hG₁_no_iso_edge
    hG₂_no_iso_vertex hG₂_no_iso_edge hG₁_no_4 hG₂_no_4⟩

end PermGroupBoolean.Externals.Whitney.Jung1966
