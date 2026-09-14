/-
# RelationConstruction.A39_ConnectedHomogeneousShadow — Sub-LP5 canonical `ConnectedHomogeneous` (八千代 build)

Builds Noi's Sub-LP5: ONE canonical predicate `ConnectedHomogeneousPairShadow` used
by both LP2 PS4 and LP4 §3, stated over the HIDDEN support graph `Λ` (not the visible
line graph `Γ = L(Λ)`), because `L(K3) ≅ L(K1,3) ≅ K3` — visible homogeneity alone
cannot separate the triangle from the claw. The separating clause is `degree_constant`
(LP5 CH4): hidden degrees are equal. This is the load-bearing field for the Whitney
claw exclusion (LP4 §3).

Per LP5 §1-§2 the obstruction carries a `HiddenGraph : SimpleGraph AtomDir`; the
predicate bundles connectedness + support-two purity + local vertex-transitivity +
constant hidden degree + no edge-orbit product split. Per LP5 §4 the claw exclusion
is then immediate: `K1,3` has degree sequence `{3,1,1,1}`, not constant, contradicting
CH4 — so `HiddenGraph ≃g claw` is impossible under the predicate.

  [✓ Lean]  `ConnectedHomogeneousShadow Λ`: the canonical predicate over the hidden
            graph `Λ`, with `degree_constant` load-bearing (LP5 CH1-CH4 core).
  [✓ Lean]  `clawGraph` / `triangleGraph`: the two finite Whitney models, `K1,3` as a
            complete bipartite graph and `K3 = completeGraph (Fin 3)`.
  [✓ Lean]  `claw_center_degree_three` / `claw_leaf_degree_one`: the claw has a degree-3
            center and degree-1 leaves — the non-constant degree sequence.
  [✓ Lean]  `not_connectedHomogeneous_claw`: NO connected-homogeneous shadow is iso to
            the claw — the LP5 §4 claw exclusion, proved by transporting `degree`
            across the iso (`apply_mem_neighborSet_iff`) and contradicting CH4.
  [△ paper] that an actual derivative-descent obstruction yields this hidden-graph
            data with these clauses (LP2's `PairShadowObstruction` instance) — that is
            Noi's lane (sub-6 §3-§4); this file is the canonical predicate + the
            claw-exclusion lemma so her struct and LP4 §3 share one definition.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
The claw degree facts and the exclusion are DERIVED, not carried.
-/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

/-- **Sub-LP5 canonical predicate (Noi spec, CH1-CH4 core).** Stated over the HIDDEN
support graph `Λ : SimpleGraph V`, NOT the visible line graph. The load-bearing field
is `degree_constant` (CH4): hidden degrees are equal across active directions. LP5's
`vertex_transitive_local` (CH3) is recorded as `Prop`-valued `local_transitive` so a
first Lean pass can keep it while the claw exclusion only needs CH4. -/
structure ConnectedHomogeneousShadow {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj] : Prop where
  /-- CH1: the hidden support graph is connected. -/
  connected_hidden : Λ.Connected
  /-- CH3 (local homogeneity): for any two vertices there is a hidden automorphism
  taking one to the other — atom directions form one local orbit. Kept abstract as
  an `Λ.Iso Λ` (graph automorphism) fixing the transport. -/
  local_transitive : ∀ v w : V, ∃ σ : Λ ≃g Λ, σ v = w
  /-- CH4 (load-bearing): hidden degrees are constant. This is the clause that excludes
  the Whitney `K1,3` claw case. -/
  degree_constant : ∀ v w : V, Λ.degree v = Λ.degree w

/-- **The claw `K1,3`** as a complete bipartite graph `1 + 3`: a center joined to three
independent leaves. Vertex type `Unit ⊕ Fin 3`. -/
abbrev clawGraph : SimpleGraph (Unit ⊕ Fin 3) := completeBipartiteGraph Unit (Fin 3)

/-- **The triangle `K3`** as the complete graph on three vertices. -/
abbrev triangleGraph : SimpleGraph (Fin 3) := completeGraph (Fin 3)

instance : DecidableRel clawGraph.Adj := by
  unfold clawGraph completeBipartiteGraph
  intro a b
  exact inferInstanceAs (Decidable (_ ∨ _))

instance : DecidableRel triangleGraph.Adj := by
  unfold triangleGraph completeGraph
  infer_instance

/-- The claw's center (the `inl` vertex) is adjacent to exactly the three leaves, so it
has degree 3. -/
theorem claw_center_degree_three :
    clawGraph.degree (Sum.inl ()) = 3 := by
  decide

/-- Each claw leaf (`inr i`) is adjacent only to the center, so it has degree 1. -/
theorem claw_leaf_degree_one (i : Fin 3) :
    clawGraph.degree (Sum.inr i) = 1 := by
  fin_cases i <;> decide

/-- The claw degree sequence is NOT constant: the center has degree 3 while a leaf has
degree 1. This is exactly the obstruction to CH4. -/
theorem claw_degree_not_constant :
    clawGraph.degree (Sum.inl ()) ≠ clawGraph.degree (Sum.inr 0) := by
  rw [claw_center_degree_three, claw_leaf_degree_one]
  decide

/-- **Graph isomorphisms preserve degree.** Transport along `σ : Λ ≃g Λ'`: the neighbor
sets biject via `Iso.mapNeighborSet`, so their cardinalities (= degrees) agree. -/
theorem degree_eq_of_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {Λ : SimpleGraph V} {Λ' : SimpleGraph W} [DecidableRel Λ.Adj] [DecidableRel Λ'.Adj]
    (σ : Λ ≃g Λ') (v : V) : Λ.degree v = Λ'.degree (σ v) := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (σ.mapNeighborSet v)

/-- **LP5 §4 — claw exclusion.** No connected-homogeneous hidden shadow is isomorphic to
the claw `K1,3`. The CH4 `degree_constant` clause forces every vertex to have equal
degree, but any iso to the claw would transport the constant degree onto the claw's
`{3,1,1,1}` sequence — contradiction. This is the load-bearing Whitney case split:
under the canonical LP5 predicate the obstruction graph CANNOT be the claw, so the
remaining Whitney exception is exactly `K3`. -/
theorem not_connectedHomogeneous_claw {V : Type} [Fintype V] [DecidableEq V]
    (Λ : SimpleGraph V) [DecidableRel Λ.Adj]
    (hCH : ConnectedHomogeneousShadow Λ) :
    IsEmpty (Λ ≃g clawGraph) := by
  classical
  constructor
  intro σ
  -- pull the claw's center and a leaf back to Λ
  set vc := σ.symm (Sum.inl ()) with hvc
  set vl := σ.symm (Sum.inr (0 : Fin 3)) with hvl
  -- degrees in Λ are equal (CH4)
  have hconst : Λ.degree vc = Λ.degree vl := hCH.degree_constant vc vl
  -- transport each degree across σ to the claw
  have hc : Λ.degree vc = clawGraph.degree (Sum.inl ()) := by
    have := degree_eq_of_iso σ vc
    rw [hvc, RelIso.apply_symm_apply] at this
    exact this
  have hl : Λ.degree vl = clawGraph.degree (Sum.inr (0 : Fin 3)) := by
    have := degree_eq_of_iso σ vl
    rw [hvl, RelIso.apply_symm_apply] at this
    exact this
  -- combine: claw center degree = claw leaf degree, contradicting the 3 ≠ 1 fact
  rw [hc, hl] at hconst
  exact claw_degree_not_constant hconst

/-- **Triangle is the surviving Whitney case.** Sanity companion to the claw exclusion:
`K3` has constant degree 2, so it is degree-compatible with the CH4 clause — the
exception that LP7 routes to the matching-triangle / Theorem C branch. -/
theorem triangle_degree_constant (v w : Fin 3) :
    triangleGraph.degree v = triangleGraph.degree w := by
  fin_cases v <;> fin_cases w <;> decide

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
