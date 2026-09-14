/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 line-graph reconstruction — bridge lemmas

This file records the elementary translations used at the start of the
Jung reconstruction argument.

The line graph has the edges of `G` as vertices, and two such vertices are
adjacent exactly when the corresponding edges share an endpoint.  Jung's
notation packages the edges through a vertex `v` as the star `S(v)`;
in this development that is `Star G v = G.incidenceSet v`.

The main exported facts below are:

* `lineGraph_adj_iff_stars_meet`: adjacency in `G.lineGraph` is the same
  as distinct edges with a common endpoint.
* `star_eq_edges_containing`: `Star G v` is exactly the set of edges
  containing `v`.
* `lineGraph_iso_maps_intersecting_edges`: a line-graph isomorphism
  preserves the "has a common endpoint" relation for distinct edges.
* `Star_map_of_iso`: a vertex graph isomorphism sends the star of `v`
  bijectively onto the star of `f v`.

The proofs intentionally lean on Mathlib's
`SimpleGraph.lineGraph_adj_iff_exists` and the already-local
`SimpleGraph.Iso.lineGraph` API rather than expanding the definition of
`lineGraph`.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import PermGroupBoolean.Q2nono.Q2B2.WhitneyReconstruction.IsoLineGraph
import PermGroupBoolean.Externals.Whitney.Jung1966.Prelude

open scoped Classical
open SimpleGraph

namespace PermGroupBoolean.Externals.Whitney.Jung1966

/-!
## Small `Sym2` and edge-set helpers

These are deliberately thin wrappers around existing Mathlib facts.  They
keep the required bridge proofs below readable, and they are useful in later
reconstruction phases where one repeatedly transports edges through graph
isomorphisms.
-/

/-- A graph isomorphism sends an edge of `G` to an edge of `H`. -/
theorem iso_map_edge_mem_edgeSet {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {k : Sym2 V} (hk : k ∈ G.edgeSet) :
    Sym2.map f k ∈ H.edgeSet := by
  simpa [SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet_coe]
    using (f.mapEdgeSet ⟨k, hk⟩).property

/-- The inverse direction of `iso_map_edge_mem_edgeSet`. -/
theorem iso_symm_map_edge_mem_edgeSet {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {k : Sym2 W} (hk : k ∈ H.edgeSet) :
    Sym2.map f.symm k ∈ G.edgeSet := by
  simpa [SimpleGraph.Iso.mapEdgeSet_apply, SimpleGraph.Hom.mapEdgeSet_coe]
    using (f.symm.mapEdgeSet ⟨k, hk⟩).property

/-- Membership in an unordered pair is preserved by applying an isomorphism. -/
theorem mem_sym2_map_of_mem {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {v : V} {k : Sym2 V} (hv : v ∈ k) :
    f v ∈ Sym2.map f k := by
  exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩

/-- Membership in an unordered pair is preserved by applying the inverse isomorphism. -/
theorem mem_sym2_map_symm_of_mem {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {w : W} {k : Sym2 W} (hw : w ∈ k) :
    f.symm w ∈ Sym2.map f.symm k := by
  exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩

/-- Mapping forward and then backward through a vertex isomorphism fixes unordered pairs. -/
theorem sym2_map_iso_symm {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : Sym2 W) :
    Sym2.map f (Sym2.map f.symm k) = k := by
  rw [Sym2.map_map]
  calc
    Sym2.map (f ∘ f.symm) k = Sym2.map id k := by
      apply Sym2.map_congr
      intro x _
      simp
    _ = k := by simp

/-- Mapping backward and then forward through a vertex isomorphism fixes unordered pairs. -/
theorem sym2_map_iso_symm' {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : Sym2 V) :
    Sym2.map f.symm (Sym2.map f k) = k := by
  rw [Sym2.map_map]
  calc
    Sym2.map (f.symm ∘ f) k = Sym2.map id k := by
      apply Sym2.map_congr
      intro x _
      simp
    _ = k := by simp

/-!
## Line-graph adjacency and stars
-/

/-- Two distinct edges are adjacent in the line graph iff they share a vertex,
i.e. iff their corresponding unordered pairs intersect. -/
theorem lineGraph_adj_iff_stars_meet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k₁ k₂ : G.edgeSet) :
    G.lineGraph.Adj k₁ k₂ ↔
      k₁ ≠ k₂ ∧ ∃ v, v ∈ (k₁ : Sym2 V) ∧ v ∈ (k₂ : Sym2 V) := by
  simpa only [exists_prop] using
    (SimpleGraph.lineGraph_adj_iff_exists (G := G) (e₁ := k₁) (e₂ := k₂))

/-- A common endpoint plus distinctness gives adjacency in the line graph. -/
theorem lineGraph_adj_of_stars_meet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k₁ k₂ : G.edgeSet}
    (hne : k₁ ≠ k₂)
    (hmeet : ∃ v, v ∈ (k₁ : Sym2 V) ∧ v ∈ (k₂ : Sym2 V)) :
    G.lineGraph.Adj k₁ k₂ := by
  exact (lineGraph_adj_iff_stars_meet G k₁ k₂).2 ⟨hne, hmeet⟩

/-- Adjacent line-graph vertices correspond to distinct edges. -/
theorem ne_of_lineGraph_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k₁ k₂ : G.edgeSet}
    (h : G.lineGraph.Adj k₁ k₂) :
    k₁ ≠ k₂ := by
  exact ((lineGraph_adj_iff_stars_meet G k₁ k₂).1 h).1

/-- Adjacent line-graph vertices correspond to edges with a common endpoint. -/
theorem stars_meet_of_lineGraph_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k₁ k₂ : G.edgeSet}
    (h : G.lineGraph.Adj k₁ k₂) :
    ∃ v, v ∈ (k₁ : Sym2 V) ∧ v ∈ (k₂ : Sym2 V) := by
  exact ((lineGraph_adj_iff_stars_meet G k₁ k₂).1 h).2

/-- The star of a vertex `v` is exactly the set of edges of `G` containing `v`. -/
theorem star_eq_edges_containing {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    Star G v = {k : Sym2 V | k ∈ G.edgeSet ∧ v ∈ k} := by
  exact Star_def G v

/-- Membership form of `star_eq_edges_containing`. -/
theorem mem_star_iff_edge_and_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : Sym2 V) :
    k ∈ Star G v ↔ k ∈ G.edgeSet ∧ v ∈ k := by
  rw [star_eq_edges_containing]
  rfl

/-- An element of a star is an edge of the graph. -/
theorem edge_mem_of_mem_star {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} {k : Sym2 V}
    (hk : k ∈ Star G v) :
    k ∈ G.edgeSet := by
  exact ((mem_star_iff_edge_and_mem G v k).1 hk).1

/-- An element of the star of `v` contains `v`. -/
theorem vertex_mem_of_mem_star {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} {k : Sym2 V}
    (hk : k ∈ Star G v) :
    v ∈ k := by
  exact ((mem_star_iff_edge_and_mem G v k).1 hk).2

/-- An edge containing `v` belongs to the star of `v`. -/
theorem mem_star_of_edge_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} {k : Sym2 V}
    (hk : k ∈ G.edgeSet) (hv : v ∈ k) :
    k ∈ Star G v := by
  exact (mem_star_iff_edge_and_mem G v k).2 ⟨hk, hv⟩

/-!
## Transporting star intersections
-/

/-- An iso of line graphs maps a pair of distinct intersecting edges to a
pair of intersecting edges in the target line graph. -/
theorem lineGraph_iso_maps_intersecting_edges
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G.lineGraph ≃g H.lineGraph) (k₁ k₂ : G.edgeSet) :
    (∃ v, v ∈ (k₁ : Sym2 V) ∧ v ∈ (k₂ : Sym2 V)) ∧ k₁ ≠ k₂ →
    ∃ w, w ∈ ((ψ k₁ : H.edgeSet) : Sym2 W) ∧ w ∈ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
  rintro ⟨hmeet, hne⟩
  rcases hmeet with ⟨v, hv₁, hv₂⟩
  have hadjG : G.lineGraph.Adj k₁ k₂ := by
    exact (SimpleGraph.lineGraph_adj_iff_exists (G := G) (e₁ := k₁) (e₂ := k₂)).2
      ⟨hne, ⟨v, hv₁, hv₂⟩⟩
  have hadjH : H.lineGraph.Adj (ψ k₁) (ψ k₂) := by
    exact (ψ.map_adj_iff).2 hadjG
  rcases (SimpleGraph.lineGraph_adj_iff_exists (G := H) (e₁ := ψ k₁) (e₂ := ψ k₂)).1
      hadjH with ⟨_, hmeetH⟩
  exact hmeetH

/-- A graph isomorphism maps one star into the corresponding target star. -/
theorem Star_map_subset_of_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) :
    (Star G v).image (fun k => Sym2.map f (k : Sym2 V)) ⊆ Star H (f v) := by
  rintro k ⟨l, hlStar, rfl⟩
  rw [star_eq_edges_containing] at hlStar ⊢
  exact ⟨iso_map_edge_mem_edgeSet f hlStar.1, mem_sym2_map_of_mem f hlStar.2⟩

/-- Every edge in the target star comes from the source star under the isomorphism. -/
theorem Star_subset_map_of_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) :
    Star H (f v) ⊆ (Star G v).image (fun k => Sym2.map f (k : Sym2 V)) := by
  intro k hkStar
  rw [star_eq_edges_containing] at hkStar
  refine ⟨Sym2.map f.symm k, ?_, ?_⟩
  · rw [star_eq_edges_containing]
    exact ⟨iso_symm_map_edge_mem_edgeSet f hkStar.1,
      Sym2.mem_map.mpr ⟨f v, hkStar.2, by simp⟩⟩
  · exact sym2_map_iso_symm f k

/-- A vertex iso maps the star of `v` bijectively onto the star of `f v`. -/
theorem Star_map_of_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) :
    (Star G v).image (fun k => Sym2.map f (k : Sym2 V)) = Star H (f v) := by
  exact Set.Subset.antisymm (Star_map_subset_of_iso f v) (Star_subset_map_of_iso f v)

/-!
## Tiny documentation check

The following checks are intentionally not load-bearing.  They give a
small concrete instance, `K₃`, where both the star and line-graph bridge
statements elaborate.
-/

section SmallExamples

#check Star (SimpleGraph.completeGraph (Fin 3)) (0 : Fin 3)
#check star_eq_edges_containing (SimpleGraph.completeGraph (Fin 3)) (0 : Fin 3)
#check lineGraph_adj_iff_stars_meet (SimpleGraph.completeGraph (Fin 3))
#check SimpleGraph.Iso.lineGraph

end SmallExamples

end PermGroupBoolean.Externals.Whitney.Jung1966
