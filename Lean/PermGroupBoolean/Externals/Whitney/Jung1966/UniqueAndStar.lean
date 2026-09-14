/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 — uniqueness and star injectivity

This file formalizes the two elementary lemmas immediately following
Jung's definition of edge isomorphism.

* `uniqueness_of_induced_vertex_map`: two vertex maps inducing the same
  edge map agree on the endpoints of any non-isolated edge.  In Jung's
  application every edge is non-isolated by the global no-isolated-edge
  hypothesis, so the exported statement below includes that hypothesis.
* `star_injectivity`: in a graph without isolated vertices and isolated
  edges, distinct vertices have distinct stars.

The prompt version of the uniqueness statement without `HasNoIsolatedEdge`
is false: on a single-edge graph, the two endpoint-swapping vertex maps
induce the same edge map.  The hypothesis below is exactly the one used in
Jung's printed proof.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Basic
import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Externals.Whitney.Jung1966.Prelude
import PermGroupBoolean.Externals.Whitney.Jung1966.LineGraphBridge

open scoped Classical
open SimpleGraph
open PermGroupBoolean.Q2nono.Q2B2.Cert

namespace PermGroupBoolean.Externals.Whitney.Jung1966

/-!
## Unordered-pair helpers

The proofs below repeatedly use the same elementary fact: two distinct
unordered pairs cannot have two common members.  This is the finite
`Sym2` version of "two distinct graph edges meet in at most one vertex."
-/

/-- Two distinct unordered pairs have at most one common member. -/
private theorem eq_of_common_members_of_ne {α : Type*} {p q : Sym2 α} {x y : α}
    (hpq : p ≠ q)
    (hxp : x ∈ p) (hxq : x ∈ q)
    (hyp : y ∈ p) (hyq : y ∈ q) :
    x = y := by
  by_contra hxy
  have hp : p = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxp, hyp⟩
  have hq : q = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxq, hyq⟩
  exact hpq (hp.trans hq.symm)

/-- Two incident source edges with the same first endpoint are distinct if
their second endpoints are distinct. -/
private theorem edgeSubtype_ne_of_second_ne
    {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    (⟨s(v, a), (SimpleGraph.mem_edgeSet G).mpr hva⟩ : G.edgeSet) ≠
      ⟨s(v, b), (SimpleGraph.mem_edgeSet G).mpr hvb⟩ := by
  intro h
  have hval : s(v, a) = s(v, b) := congrArg Subtype.val h
  exact hab ((Sym2.congr_right).mp hval)

/-!
## Section 1: Jung's uniqueness lemma

Jung proves uniqueness vertex-by-vertex.  The key local step is Case 1 of
the paper: if two different edges share a vertex `v`, then the images of
those two edges are two different unordered pairs, and both `φ₁ v` and
`φ₂ v` lie in their intersection.  Hence `φ₁ v = φ₂ v`.
-/

/-- Case 1 of Jung's uniqueness proof: two distinct edges at `v` force the
two inducing maps to agree at `v`. -/
private theorem induced_maps_agree_at_common_endpoint
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G.edgeSet ≃ H.edgeSet)
    (φ₁ φ₂ : V → W)
    (h_induces₁ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₁ (k : Sym2 V))
    (h_induces₂ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₂ (k : Sym2 V))
    {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    φ₁ v = φ₂ v := by
  let k₁ : G.edgeSet := ⟨s(v, a), (SimpleGraph.mem_edgeSet G).mpr hva⟩
  let k₂ : G.edgeSet := ⟨s(v, b), (SimpleGraph.mem_edgeSet G).mpr hvb⟩
  have hk_ne : k₁ ≠ k₂ := edgeSubtype_ne_of_second_ne hva hvb hab
  have hψ_ne :
      ((ψ k₁ : H.edgeSet) : Sym2 W) ≠ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
    intro hval
    exact hk_ne (ψ.injective (Subtype.ext hval))
  have hφ₁_k₁ : φ₁ v ∈ ((ψ k₁ : H.edgeSet) : Sym2 W) := by
    rw [h_induces₁ k₁]
    simp [k₁]
  have hφ₁_k₂ : φ₁ v ∈ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
    rw [h_induces₁ k₂]
    simp [k₂]
  have hφ₂_k₁ : φ₂ v ∈ ((ψ k₁ : H.edgeSet) : Sym2 W) := by
    rw [h_induces₂ k₁]
    simp [k₁]
  have hφ₂_k₂ : φ₂ v ∈ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
    rw [h_induces₂ k₂]
    simp [k₂]
  exact eq_of_common_members_of_ne hψ_ne hφ₁_k₁ hφ₁_k₂ hφ₂_k₁ hφ₂_k₂

/-- Once the two inducing maps agree at one endpoint of an edge, equality
of the induced unordered image of that edge gives agreement at the other
endpoint. -/
private theorem induced_maps_agree_at_other_endpoint
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G.edgeSet ≃ H.edgeSet)
    (φ₁ φ₂ : V → W)
    (h_induces₁ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₁ (k : Sym2 V))
    (h_induces₂ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₂ (k : Sym2 V))
    {v w : V}
    (hvw : G.Adj v w) (hv : φ₁ v = φ₂ v) :
    φ₁ w = φ₂ w := by
  let k : G.edgeSet := ⟨s(v, w), (SimpleGraph.mem_edgeSet G).mpr hvw⟩
  have hpair : s(φ₁ v, φ₁ w) = s(φ₂ v, φ₂ w) := by
    calc
      s(φ₁ v, φ₁ w) = Sym2.map φ₁ (k : Sym2 V) := by simp [k]
      _ = ((ψ k : H.edgeSet) : Sym2 W) := (h_induces₁ k).symm
      _ = Sym2.map φ₂ (k : Sym2 V) := h_induces₂ k
      _ = s(φ₂ v, φ₂ w) := by simp [k]
  rw [hv] at hpair
  exact (Sym2.congr_right).mp hpair

/-- **Jung 1966 Uniqueness Lemma**. If two vertex maps induce the same
edge bijection, then under Jung's no-isolated-edge hypothesis they agree
on the endpoints of every edge.

The no-isolated-edge assumption is necessary: without it a single isolated
edge admits two endpoint-swapping maps inducing the same edge map. -/
theorem uniqueness_of_induced_vertex_map
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G.edgeSet ≃ H.edgeSet)
    (φ₁ φ₂ : V → W)
    (h_induces₁ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₁ (k : Sym2 V))
    (h_induces₂ :
      ∀ (k : G.edgeSet), ((ψ k : H.edgeSet) : Sym2 W) = Sym2.map φ₂ (k : Sym2 V))
    (h_no_iso_edge : HasNoIsolatedEdge G)
    (e₁ e₂ : V) (hedge : G.Adj e₁ e₂) :
    φ₁ e₁ = φ₂ e₁ ∧ φ₁ e₂ = φ₂ e₂ := by
  rcases h_no_iso_edge hedge with h_at_left | h_at_right
  · rcases h_at_left with ⟨u, hu_ne, h_adj⟩
    have h₁ : φ₁ e₁ = φ₂ e₁ :=
      induced_maps_agree_at_common_endpoint ψ φ₁ φ₂ h_induces₁ h_induces₂
        hedge h_adj hu_ne.symm
    have h₂ : φ₁ e₂ = φ₂ e₂ :=
      induced_maps_agree_at_other_endpoint ψ φ₁ φ₂ h_induces₁ h_induces₂ hedge h₁
    exact ⟨h₁, h₂⟩
  · rcases h_at_right with ⟨u, hu_ne, h_adj⟩
    have h₂ : φ₁ e₂ = φ₂ e₂ :=
      induced_maps_agree_at_common_endpoint ψ φ₁ φ₂ h_induces₁ h_induces₂
        hedge.symm h_adj hu_ne.symm
    have h₁ : φ₁ e₁ = φ₂ e₁ :=
      induced_maps_agree_at_other_endpoint ψ φ₁ φ₂ h_induces₁ h_induces₂
        hedge.symm h₂
    exact ⟨h₁, h₂⟩

/-!
## Section 2: Jung's star-injectivity lemma

The formal proof follows the paper.  If `Star G e₁ = Star G e₂` and
`e₁ ≠ e₂`, every edge in the common star contains both vertices, hence is
the single edge `s(e₁,e₂)`.  The no-isolated-edge predicate then supplies
an extra incident edge at one endpoint, contradicting that conclusion.
-/

/-- **Jung 1966 Star-Injectivity Lemma**. In a graph without isolated
vertices and without isolated edges, the map `v ↦ Star G v` is injective. -/
theorem star_injectivity
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h_no_iso_vertex : HasNoIsolatedVertex G)
    (h_no_iso_edge : HasNoIsolatedEdge G)
    (e₁ e₂ : V)
    (h_star_eq : Star G e₁ = Star G e₂) :
    e₁ = e₂ := by
  by_contra hne
  obtain ⟨k, hk₁⟩ := Star_nonempty_of_no_isolated G h_no_iso_vertex e₁
  have hk₂ : k ∈ Star G e₂ := by
    simpa [h_star_eq] using hk₁
  have he₁_mem : e₁ ∈ k := vertex_mem_of_mem_star G hk₁
  have he₂_mem : e₂ ∈ k := vertex_mem_of_mem_star G hk₂
  have hk_eq : k = s(e₁, e₂) :=
    (Sym2.mem_and_mem_iff hne).mp ⟨he₁_mem, he₂_mem⟩
  have hedge : G.Adj e₁ e₂ := by
    have hk_edge : k ∈ G.edgeSet := edge_mem_of_mem_star G hk₁
    rw [hk_eq] at hk_edge
    exact (SimpleGraph.mem_edgeSet G).mp hk_edge
  rcases h_no_iso_edge hedge with h_left | h_right
  · rcases h_left with ⟨u, hu_ne, h_adj⟩
    let l : Sym2 V := s(e₁, u)
    have hl₁ : l ∈ Star G e₁ := by
      exact mem_star_of_edge_mem G ((SimpleGraph.mem_edgeSet G).mpr h_adj) (by simp [l])
    have hl₂ : l ∈ Star G e₂ := by
      simpa [h_star_eq] using hl₁
    have he₂_l : e₂ ∈ l := vertex_mem_of_mem_star G hl₂
    have hl_eq : l = s(e₁, e₂) :=
      (Sym2.mem_and_mem_iff hne).mp ⟨by simp [l], he₂_l⟩
    have hu_eq : u = e₂ := (Sym2.congr_right).mp hl_eq
    exact hu_ne hu_eq
  · rcases h_right with ⟨u, hu_ne, h_adj⟩
    let l : Sym2 V := s(e₂, u)
    have hl₂ : l ∈ Star G e₂ := by
      exact mem_star_of_edge_mem G ((SimpleGraph.mem_edgeSet G).mpr h_adj) (by simp [l])
    have hl₁ : l ∈ Star G e₁ := by
      simpa [h_star_eq] using hl₂
    have he₁_l : e₁ ∈ l := vertex_mem_of_mem_star G hl₁
    have hl_eq : l = s(e₂, e₁) :=
      (Sym2.mem_and_mem_iff (Ne.symm hne)).mp ⟨by simp [l], he₁_l⟩
    have hu_eq : u = e₁ := (Sym2.congr_right).mp hl_eq
    exact hu_ne hu_eq

end PermGroupBoolean.Externals.Whitney.Jung1966
