/-
# RelationConstruction.A70_ConcreteTriangleShadow — 具体 triangleGraph ConnectedHomogeneousShadow instance

## Purpose

给出 `triangleGraph = completeGraph (Fin 3)` 上的具体 `ConnectedHomogeneousShadow` 实例.
CH1 connected (completeGraph connected)、CH3 local_transitive (S3 group action transports
any vertex to any other via `Equiv.swap`)、CH4 degree_constant (A39 `triangle_degree_constant`).

这是 A69 `V4BlockRouteBridge` 输入的最后一步 concrete 化 — `obstruction :
PairShadowObstructionData LD V Λ` 的 `shadow` 字段现在有具体 witness.

## Scope

- 完全具体化 `triangleGraph` 的 CH1/CH3/CH4.
- 与 A69 组合: caller 只需 supply `line_visible`, `no_edge_split`, `residual`,
  `triangle_witness`, 和 `V4MatchingBlockData` — 4 个仍然是 named paper primitive,
  但 `shadow` 已经归 Lean.
- NO 新 axiom, NO sorry, NO admit. Expected cone: standard-only.

## Ledger

Concrete-instance file (only touches `triangleGraph`). Imports A39. Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A39_ConnectedHomogeneousShadow
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace ConcreteTriangleShadow

open SimpleGraph

/-- **A70.1 — the triangle graph is connected.** `completeGraph (Fin 3)` on a nonempty
finite type is connected: any two vertices are directly adjacent (if distinct) or equal. -/
theorem triangleGraph_connected : triangleGraph.Connected where
  preconnected v w := by
    by_cases h : v = w
    · exact h ▸ Reachable.refl v
    · exact Adj.reachable (show triangleGraph.Adj v w from h)
  nonempty := ⟨0⟩

/-- **A70.2 — triangleGraph is vertex-transitive via `Equiv.swap`.**  For any two vertices
`v w : Fin 3`, `swap v w` is an automorphism of `triangleGraph` sending `v` to `w`. -/
theorem triangleGraph_local_transitive :
    ∀ v w : Fin 3, ∃ σ : triangleGraph ≃g triangleGraph, σ v = w := by
  intro v w
  -- The permutation `swap v w` induces a graph automorphism of any completeGraph.
  refine ⟨?_, ?_⟩
  · refine {
      toEquiv := Equiv.swap v w,
      map_rel_iff' := ?_
    }
    intro a b
    -- In completeGraph, adjacency ↔ inequality. Swap is a bijection, so preserves ≠.
    simp only [triangleGraph, completeGraph, SimpleGraph.top_adj, Equiv.swap_apply_def]
    constructor
    · intro h hab
      apply h
      subst hab
      rfl
    · intro h heq
      apply h
      exact (Equiv.swap v w).injective heq
  · -- σ v = swap v w v = w
    exact Equiv.swap_apply_left v w

/-- **A70.3 — the `triangleGraph` `ConnectedHomogeneousShadow` instance.**  All three CH
clauses discharged: CH1 via `triangleGraph_connected`, CH3 via `triangleGraph_local_transitive`,
CH4 via A39's `triangle_degree_constant`. -/
def triangleShadow : ConnectedHomogeneousShadow triangleGraph where
  connected_hidden := triangleGraph_connected
  local_transitive := triangleGraph_local_transitive
  degree_constant := triangle_degree_constant

end ConcreteTriangleShadow

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
