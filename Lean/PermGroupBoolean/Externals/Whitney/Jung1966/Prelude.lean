/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 line-graph reconstruction — Prelude

Basic definitions used throughout the Jung 1966 formalization:

* `γ G v` — the *valence* (degree) of a vertex `v` in `G`, given as
  a natural number via `Finset.card`.
* `S G v` — the *star* of `v` in `G`, i.e. the set of edges incident
  to `v` (`SimpleGraph.incidenceSet`).
* `HasNoIsolatedVertex` / `HasNoIsolatedEdge` — recalled from
  `Q2nono.Q2B2.Certificates` for use inside the reconstruction proof.

Reference: H. A. Jung, "Zu einem Isomorphiesatz von H. Whitney für
Graphen", Math. Ann. 164 (1966), 270–271.

## Notation table (Jung's paper ↔ Lean)

| Jung | Lean |
|---|---|
| `E`         | `V` (vertex type)             |
| `K`         | `G.edgeSet : Set (Sym2 V)`    |
| `e ∈ E`     | `v : V`                        |
| `k = {e, e'}` | `s(v, w) : Sym2 V`, `s(v,w) ∈ G.edgeSet` |
| `S(e)`      | `G.incidenceSet v`             |
| `γ(e)`      | `Star G v |>.card` (in `SetLike` form) |
| `ψ : K → K'` | `G.lineGraph ≃g H.lineGraph` (restriction to edgeSet) |
| `φ : E → E'` | `G ≃g H`                       |

The Whitney/Jung theorem takes an edge iso `ψ` and produces a vertex
iso `φ` inducing `ψ`.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import PermGroupBoolean.Q2nono.Q2B2.Certificates

open scoped Classical

namespace PermGroupBoolean.Externals.Whitney.Jung1966

open PermGroupBoolean.Q2nono.Q2B2.Cert
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- **Star of `v` in `G`** (Jung's `S(e)`) — the set of edges of `G`
containing the vertex `v`.  This is `G.incidenceSet v` renamed for
paper-mirror clarity. -/
def Star (v : V) : Set (Sym2 V) := G.incidenceSet v

/-- **Valence of `v` in `G`** (Jung's `γ(e)`) — the number of edges
incident to `v`.  Uses the Mathlib `Fintype`-based `degree`. -/
noncomputable def valence (v : V) : ℕ :=
  (G.neighborSet v).toFinset.card

/-- The star of `v` is exactly the set of edges `k` such that `v ∈ k`. -/
theorem Star_def (v : V) :
    Star G v = {k : Sym2 V | k ∈ G.edgeSet ∧ v ∈ k} := by
  ext k
  simp [Star, SimpleGraph.incidenceSet, and_comm]

/-- No isolated vertex means every vertex has some neighbor, i.e. its
star is nonempty. -/
theorem Star_nonempty_of_no_isolated (h : HasNoIsolatedVertex G) (v : V) :
    (Star G v).Nonempty := by
  obtain ⟨w, hw⟩ := h v
  exact ⟨s(v, w), by
    refine ⟨?_, ?_⟩
    · exact (SimpleGraph.mem_edgeSet G).mpr hw
    · simp⟩

end PermGroupBoolean.Externals.Whitney.Jung1966
