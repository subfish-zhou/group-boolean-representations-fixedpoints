/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 — construction of the vertex map

This file formalizes Steps 2--5 of Jung's reconstruction proof.  The
line-graph isomorphism `ψ` is an isomorphism between the edge sets, viewed
as vertices of the line graphs.  Since `Star G e` is a set of unordered
edges rather than a set of edge-subtype vertices, we use the small wrapper
`LineIsoImage ψ A` for the image of an edge set `A` under `ψ`.

The construction follows Jung's two cases:

* if two distinct edges pass through `e`, their images have a unique common
  endpoint, and claw preservation forces every edge in `S(e)` to map through
  that endpoint;
* if `e` has a single incident edge, the no-isolated-edge hypothesis moves
  to the other endpoint, where the first case applies, and the desired image
  vertex is the other endpoint of the image edge.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Externals.Whitney.Jung1966.Prelude
import PermGroupBoolean.Externals.Whitney.Jung1966.LineGraphBridge
import PermGroupBoolean.Externals.Whitney.Jung1966.UniqueAndStar
import PermGroupBoolean.Externals.Whitney.Jung1966.ClawPreservation

open scoped Classical
open SimpleGraph
open PermGroupBoolean.Q2nono.Q2B2.Cert

namespace PermGroupBoolean.Externals.Whitney.Jung1966

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The image, under a line-graph isomorphism, of a set of source unordered
edges.  The source set is written in the paper's `Sym2` language; `ψ` acts
on the edge-subtype vertices of the line graph. -/
def LineIsoImage (ψ : G.lineGraph ≃g H.lineGraph) (A : Set (Sym2 V)) :
    Set (Sym2 W) :=
  {l | ∃ k : G.edgeSet, (k : Sym2 V) ∈ A ∧ ((ψ k : H.edgeSet) : Sym2 W) = l}

private theorem eq_of_common_members_of_ne {α : Type*} {p q : Sym2 α} {x y : α}
    (hpq : p ≠ q)
    (hxp : x ∈ p) (hxq : x ∈ q)
    (hyp : y ∈ p) (hyq : y ∈ q) :
    x = y := by
  by_contra hxy
  have hp : p = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxp, hyp⟩
  have hq : q = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxq, hyq⟩
  exact hpq (hp.trans hq.symm)

private theorem edgeSet_ne_of_same_left
    {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    (⟨s(v, a), (SimpleGraph.mem_edgeSet G).mpr hva⟩ : G.edgeSet) ≠
      ⟨s(v, b), (SimpleGraph.mem_edgeSet G).mpr hvb⟩ := by
  intro h
  have hval : s(v, a) = s(v, b) := congrArg Subtype.val h
  exact hab ((Sym2.congr_right).mp hval)

private theorem edgeSet_eq_s_of_mem_star
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {e : V} (k : G.edgeSet) (hk : (k : Sym2 V) ∈ Star G e) :
    ∃ u, ∃ hu : G.Adj e u,
      k = ⟨s(e, u), (SimpleGraph.mem_edgeSet G).mpr hu⟩ := by
  rcases k with ⟨p, hp⟩
  change p ∈ Star G e at hk
  have he_mem : e ∈ p := vertex_mem_of_mem_star G hk
  induction p using Sym2.inductionOn with
  | hf x y =>
      have hxy : G.Adj x y := (SimpleGraph.mem_edgeSet G).mp (by simpa using hp)
      have he_cases : e = x ∨ e = y := by
        simpa [Sym2.mem_iff] using he_mem
      rcases he_cases with rfl | rfl
      · exact ⟨y, hxy, Subtype.ext rfl⟩
      · exact ⟨x, hxy.symm, Subtype.ext (by simp [Sym2.eq_swap])⟩

private theorem edgeSet_eq_s
    {V : Type} {G : SimpleGraph V} (k : G.edgeSet) :
    ∃ x y, ∃ hxy : G.Adj x y,
      k = ⟨s(x, y), (SimpleGraph.mem_edgeSet G).mpr hxy⟩ := by
  rcases k with ⟨p, hp⟩
  induction p using Sym2.inductionOn with
  | hf x y =>
      have hxy : G.Adj x y := (SimpleGraph.mem_edgeSet G).mp (by simpa using hp)
      exact ⟨x, y, hxy, Subtype.ext rfl⟩

private theorem other_endpoint_of_edge
    {W : Type} {H : SimpleGraph W} (l : H.edgeSet) {w₁ : W}
    (hw₁ : w₁ ∈ (l : Sym2 W)) :
    ∃ w, w ≠ w₁ ∧ (l : Sym2 W) = s(w, w₁) := by
  rcases l with ⟨p, hp⟩
  induction p using Sym2.inductionOn with
  | hf x y =>
      have hxy : H.Adj x y := (SimpleGraph.mem_edgeSet H).mp (by simpa using hp)
      have hw₁_cases : w₁ = x ∨ w₁ = y := by
        simpa [Sym2.mem_iff] using hw₁
      rcases hw₁_cases with rfl | rfl
      · exact ⟨y, hxy.ne.symm, by simp [Sym2.eq_swap]⟩
      · exact ⟨x, hxy.ne, rfl⟩

/-!
## Case A: at least two source edges at the vertex
-/

private theorem caseA_forward_edges
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    {e : V} {k₁ k₂ : G.edgeSet}
    (hk₁_star : (k₁ : Sym2 V) ∈ Star G e)
    (hk₂_star : (k₂ : Sym2 V) ∈ Star G e)
    (hk₁_ne_k₂ : k₁ ≠ k₂)
    {w : W}
    (hw₁ : w ∈ ((ψ k₁ : H.edgeSet) : Sym2 W))
    (hw₂ : w ∈ ((ψ k₂ : H.edgeSet) : Sym2 W)) :
    ∀ k : G.edgeSet, (k : Sym2 V) ∈ Star G e →
      w ∈ ((ψ k : H.edgeSet) : Sym2 W) := by
  intro k hk_star
  by_cases hk_eq₁ : k = k₁
  · simpa [hk_eq₁] using hw₁
  by_cases hk_eq₂ : k = k₂
  · simpa [hk_eq₂] using hw₂

  obtain ⟨c, hc, hk_eq⟩ := edgeSet_eq_s_of_mem_star k hk_star
  obtain ⟨a, ha, hk₁_eq⟩ := edgeSet_eq_s_of_mem_star k₁ hk₁_star
  obtain ⟨b, hb, hk₂_eq⟩ := edgeSet_eq_s_of_mem_star k₂ hk₂_star
  have hk_val : (k : Sym2 V) = s(e, c) := congrArg Subtype.val hk_eq
  have hk₁_val : (k₁ : Sym2 V) = s(e, a) := congrArg Subtype.val hk₁_eq
  have hk₂_val : (k₂ : Sym2 V) = s(e, b) := congrArg Subtype.val hk₂_eq
  have hc_ne_a : c ≠ a := by
    intro hca
    exact hk_eq₁ (Subtype.ext (by
      calc
        (k : Sym2 V) = s(e, c) := hk_val
        _ = s(e, a) := by simp [hca]
        _ = (k₁ : Sym2 V) := hk₁_val.symm))
  have hc_ne_b : c ≠ b := by
    intro hcb
    exact hk_eq₂ (Subtype.ext (by
      calc
        (k : Sym2 V) = s(e, c) := hk_val
        _ = s(e, b) := by simp [hcb]
        _ = (k₂ : Sym2 V) := hk₂_val.symm))
  have ha_ne_b : a ≠ b := by
    intro hab
    exact hk₁_ne_k₂ (Subtype.ext (by
      calc
        (k₁ : Sym2 V) = s(e, a) := hk₁_val
        _ = s(e, b) := by simp [hab]
        _ = (k₂ : Sym2 V) := hk₂_val.symm))
  have hdistinct : List.Nodup [e, c, a, b] := by
    simp [List.nodup_cons, hc.ne, ha.ne, hb.ne, hc_ne_a, hc_ne_b, ha_ne_b]
  obtain ⟨u, hu_k, hu_k₁, hu_k₂⟩ :=
    claw_preservation hG_no_4 hH_no_4 ψ e c a b hdistinct hc ha hb
  have hu_k' : u ∈ ((ψ k : H.edgeSet) : Sym2 W) := by
    simpa [hk_eq] using hu_k
  have hu_k₁' : u ∈ ((ψ k₁ : H.edgeSet) : Sym2 W) := by
    simpa [hk₁_eq] using hu_k₁
  have hu_k₂' : u ∈ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
    simpa [hk₂_eq] using hu_k₂
  have hψ_ne :
      ((ψ k₁ : H.edgeSet) : Sym2 W) ≠ ((ψ k₂ : H.edgeSet) : Sym2 W) := by
    intro hval
    exact hk₁_ne_k₂ (ψ.injective (Subtype.ext hval))
  have hu_eq_w : u = w :=
    eq_of_common_members_of_ne hψ_ne hu_k₁' hu_k₂' hw₁ hw₂
  simpa [hu_eq_w] using hu_k'

private theorem caseA_maps_star
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    {e : V} {k₁ k₂ : G.edgeSet}
    (hk₁_star : (k₁ : Sym2 V) ∈ Star G e)
    (hk₂_star : (k₂ : Sym2 V) ∈ Star G e)
    (hk₁_ne_k₂ : k₁ ≠ k₂) :
    ∃ w : W, LineIsoImage ψ (Star G e) = Star H w := by
  have hadjG : G.lineGraph.Adj k₁ k₂ := by
    exact lineGraph_adj_of_stars_meet G hk₁_ne_k₂
      ⟨e, vertex_mem_of_mem_star G hk₁_star, vertex_mem_of_mem_star G hk₂_star⟩
  have hadjH : H.lineGraph.Adj (ψ k₁) (ψ k₂) := (ψ.map_adj_iff).2 hadjG
  obtain ⟨w, hw₁, hw₂⟩ := stars_meet_of_lineGraph_adj H hadjH
  refine ⟨w, Set.Subset.antisymm ?_ ?_⟩
  · rintro l ⟨k, hk_star, rfl⟩
    have hw : w ∈ ((ψ k : H.edgeSet) : Sym2 W) :=
      caseA_forward_edges ψ hG_no_4 hH_no_4 hk₁_star hk₂_star hk₁_ne_k₂ hw₁ hw₂ k hk_star
    exact mem_star_of_edge_mem H (ψ k).property hw
  · intro l hl_star
    let lEdge : H.edgeSet := ⟨l, edge_mem_of_mem_star H hl_star⟩
    have hlEdge_star : (lEdge : Sym2 W) ∈ Star H w := by
      simpa [lEdge] using hl_star
    have hψ_ne : (ψ k₁ : H.edgeSet) ≠ ψ k₂ := by
      intro h
      exact hk₁_ne_k₂ (ψ.injective h)
    have hback :
        e ∈ ((ψ.symm lEdge : G.edgeSet) : Sym2 V) :=
      caseA_forward_edges (G := H) (H := G) ψ.symm hH_no_4 hG_no_4
        (k₁ := ψ k₁) (k₂ := ψ k₂)
        (mem_star_of_edge_mem H (ψ k₁).property hw₁)
        (mem_star_of_edge_mem H (ψ k₂).property hw₂)
        hψ_ne
        (by simpa using vertex_mem_of_mem_star G hk₁_star)
        (by simpa using vertex_mem_of_mem_star G hk₂_star)
        lEdge hlEdge_star
    refine ⟨ψ.symm lEdge,
      mem_star_of_edge_mem G (ψ.symm lEdge).property hback, ?_⟩
    change ((ψ (ψ.symm lEdge) : H.edgeSet) : Sym2 W) = l
    simp [lEdge]

/-!
## Case B: a single source edge at the vertex
-/

private theorem caseB_maps_star
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    {e a b : V} (hea : G.Adj e a) (hab : G.Adj a b) (hb_ne_e : b ≠ e)
    (hstar_e_single :
      ∀ l : G.edgeSet, (l : Sym2 V) ∈ Star G e →
        l = ⟨s(e, a), (SimpleGraph.mem_edgeSet G).mpr hea⟩) :
    ∃ w : W, LineIsoImage ψ (Star G e) = Star H w := by
  let k : G.edgeSet := ⟨s(e, a), (SimpleGraph.mem_edgeSet G).mpr hea⟩
  let m : G.edgeSet := ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr hab⟩
  have hk_star_e : (k : Sym2 V) ∈ Star G e := by
    exact mem_star_of_edge_mem G k.property (by simp [k])
  have hk_star_a : (k : Sym2 V) ∈ Star G a := by
    exact mem_star_of_edge_mem G k.property (by simp [k])
  have hm_star_a : (m : Sym2 V) ∈ Star G a := by
    exact mem_star_of_edge_mem G m.property (by simp [m])
  have hk_ne_m : k ≠ m := by
    intro h
    have hval : s(e, a) = s(a, b) := congrArg Subtype.val h
    have hval' : s(a, e) = s(a, b) := by
      simpa [Sym2.eq_swap] using hval
    exact hb_ne_e ((Sym2.congr_right).mp hval').symm
  obtain ⟨w₁, hstar_a⟩ :=
    caseA_maps_star ψ hG_no_4 hH_no_4 hk_star_a hm_star_a hk_ne_m
  have hψk_star_w₁ : ((ψ k : H.edgeSet) : Sym2 W) ∈ Star H w₁ := by
    have : ((ψ k : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G a) :=
      ⟨k, hk_star_a, rfl⟩
    simpa [hstar_a] using this
  have hw₁_mem_ψk : w₁ ∈ ((ψ k : H.edgeSet) : Sym2 W) :=
    vertex_mem_of_mem_star H hψk_star_w₁
  obtain ⟨w, hw_ne_w₁, hψk_eq⟩ := other_endpoint_of_edge (ψ k) hw₁_mem_ψk
  have hw_mem_ψk : w ∈ ((ψ k : H.edgeSet) : Sym2 W) := by
    rw [hψk_eq]
    simp
  have htarget_single :
      ∀ l : H.edgeSet, (l : Sym2 W) ∈ Star H w → l = ψ k := by
    intro l hl_star_w
    by_cases hl_eq : l = ψ k
    · exact hl_eq
    have hmeetH :
        ∃ x, x ∈ (l : Sym2 W) ∧ x ∈ ((ψ k : H.edgeSet) : Sym2 W) :=
      ⟨w, vertex_mem_of_mem_star H hl_star_w, hw_mem_ψk⟩
    have hadjH : H.lineGraph.Adj l (ψ k) :=
      lineGraph_adj_of_stars_meet H hl_eq hmeetH
    have hadjG : G.lineGraph.Adj (ψ.symm l) k := by
      have h := (ψ.symm.map_adj_iff).2 hadjH
      simpa [k] using h
    obtain ⟨x, hx_pre, hx_k⟩ := stars_meet_of_lineGraph_adj G hadjG
    have hx_cases : x = e ∨ x = a := by
      simpa [k, Sym2.mem_iff] using hx_k
    rcases hx_cases with hx_eq_e | hx_eq_a
    · have he_pre : e ∈ ((ψ.symm l : G.edgeSet) : Sym2 V) := by
        simpa [hx_eq_e] using hx_pre
      have hpre_star_e : ((ψ.symm l : G.edgeSet) : Sym2 V) ∈ Star G e :=
        mem_star_of_edge_mem G (ψ.symm l).property he_pre
      have hpre_eq : ψ.symm l = k := hstar_e_single (ψ.symm l) hpre_star_e
      calc
        l = ψ (ψ.symm l) := (ψ.apply_symm_apply l).symm
        _ = ψ k := by rw [hpre_eq]
    · have ha_pre : a ∈ ((ψ.symm l : G.edgeSet) : Sym2 V) := by
        simpa [hx_eq_a] using hx_pre
      have hpre_star_a : ((ψ.symm l : G.edgeSet) : Sym2 V) ∈ Star G a :=
        mem_star_of_edge_mem G (ψ.symm l).property ha_pre
      have hl_image_a : (l : Sym2 W) ∈ LineIsoImage ψ (Star G a) := by
        refine ⟨ψ.symm l, hpre_star_a, ?_⟩
        simp
      have hl_star_w₁ : (l : Sym2 W) ∈ Star H w₁ := by
        simpa [hstar_a] using hl_image_a
      have hval : (l : Sym2 W) = ((ψ k : H.edgeSet) : Sym2 W) :=
        Sym2.eq_of_ne_mem hw_ne_w₁
          (vertex_mem_of_mem_star H hl_star_w)
          (vertex_mem_of_mem_star H hl_star_w₁)
          hw_mem_ψk hw₁_mem_ψk
      exact Subtype.ext hval
  refine ⟨w, Set.Subset.antisymm ?_ ?_⟩
  · rintro l ⟨m, hm_star_e, rfl⟩
    have hm_eq : m = k := hstar_e_single m hm_star_e
    rw [hm_eq]
    exact mem_star_of_edge_mem H (ψ k).property hw_mem_ψk
  · intro l hl_star_w
    let lEdge : H.edgeSet := ⟨l, edge_mem_of_mem_star H hl_star_w⟩
    have hlEdge_star_w : (lEdge : Sym2 W) ∈ Star H w := by
      simpa [lEdge] using hl_star_w
    have hlEdge_eq : lEdge = ψ k := htarget_single lEdge hlEdge_star_w
    refine ⟨k, hk_star_e, ?_⟩
    change ((ψ k : H.edgeSet) : Sym2 W) = l
    simpa [lEdge] using (congrArg Subtype.val hlEdge_eq).symm

/-!
## Step 2: existence and uniqueness of the target star
-/

private theorem exists_maps_star
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    (e : V) :
    ∃ w : W, LineIsoImage ψ (Star G e) = Star H w := by
  obtain ⟨a, hea⟩ := hG_no_iso_vertex e
  let k : G.edgeSet := ⟨s(e, a), (SimpleGraph.mem_edgeSet G).mpr hea⟩
  have hk_star_e : (k : Sym2 V) ∈ Star G e := by
    exact mem_star_of_edge_mem G k.property (by simp [k])
  by_cases htwo : ∃ l : G.edgeSet, (l : Sym2 V) ∈ Star G e ∧ l ≠ k
  · obtain ⟨l, hl_star, hl_ne⟩ := htwo
    exact caseA_maps_star ψ hG_no_4 hH_no_4 hk_star_e hl_star hl_ne.symm
  · have hstar_e_single : ∀ l : G.edgeSet, (l : Sym2 V) ∈ Star G e → l = k := by
      intro l hl_star
      by_contra hne
      exact htwo ⟨l, hl_star, hne⟩
    rcases hG_no_iso_edge hea with hleft | hright
    · rcases hleft with ⟨u, hu_ne_a, heu⟩
      let l : G.edgeSet := ⟨s(e, u), (SimpleGraph.mem_edgeSet G).mpr heu⟩
      have hl_star : (l : Sym2 V) ∈ Star G e := by
        exact mem_star_of_edge_mem G l.property (by simp [l])
      have hl_ne : l ≠ k :=
        edgeSet_ne_of_same_left heu hea hu_ne_a
      exact False.elim (htwo ⟨l, hl_star, hl_ne⟩)
    · rcases hright with ⟨b, hb_ne_e, hab⟩
      simpa [k] using
        caseB_maps_star ψ hG_no_4 hH_no_4 hea hab hb_ne_e hstar_e_single

private theorem exists_unique_maps_star
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    (e : V) :
    ∃! w : W, LineIsoImage ψ (Star G e) = Star H w := by
  obtain ⟨w, hw⟩ :=
    exists_maps_star ψ hG_no_iso_vertex hG_no_iso_edge hG_no_4 hH_no_4 e
  refine ⟨w, hw, ?_⟩
  intro y hy
  exact star_injectivity H hH_no_iso_vertex hH_no_iso_edge y w (hy.symm.trans hw)

/-- **Jung 1966 Step 2**: for each vertex `e`, choose the unique target
vertex whose star is the image of `Star G e` under the line-graph
isomorphism. -/
noncomputable def phiOfLineGraphIso
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    (e : V) : W :=
  Classical.choose
    (exists_unique_maps_star ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e)

/-- Correctness of `phiOfLineGraphIso`: `ψ` maps the star of `e` to the
star of `φ e`. -/
theorem phi_maps_star_to_star
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    (e : V) :
    LineIsoImage ψ (Star G e) =
      Star H (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e) := by
  exact (Classical.choose_spec
    (exists_unique_maps_star ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e)).1

omit [Fintype W] [DecidableEq W] in
private theorem star_eq_of_lineIsoImage_eq
    (ψ : G.lineGraph ≃g H.lineGraph) {e₁ e₂ : V}
    (h :
      LineIsoImage ψ (Star G e₁) =
        LineIsoImage ψ (Star G e₂)) :
    Star G e₁ = Star G e₂ := by
  ext k
  constructor
  · intro hk₁
    have hkEdge : k ∈ G.edgeSet := edge_mem_of_mem_star G hk₁
    let kEdge : G.edgeSet := ⟨k, hkEdge⟩
    have himg₁ : ((ψ kEdge : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₁) :=
      ⟨kEdge, by simpa [kEdge] using hk₁, rfl⟩
    have himg₂ : ((ψ kEdge : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₂) := by
      simpa [h] using himg₁
    rcases himg₂ with ⟨l, hl₂, hψl⟩
    have hl_eq : l = kEdge := ψ.injective (Subtype.ext hψl)
    simpa [kEdge, hl_eq] using hl₂
  · intro hk₂
    have hkEdge : k ∈ G.edgeSet := edge_mem_of_mem_star G hk₂
    let kEdge : G.edgeSet := ⟨k, hkEdge⟩
    have himg₂ : ((ψ kEdge : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₂) :=
      ⟨kEdge, by simpa [kEdge] using hk₂, rfl⟩
    have himg₁ : ((ψ kEdge : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₁) := by
      simpa [h] using himg₂
    rcases himg₁ with ⟨l, hl₁, hψl⟩
    have hl_eq : l = kEdge := ψ.injective (Subtype.ext hψl)
    simpa [kEdge, hl_eq] using hl₁

private theorem phi_injective
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H) :
    Function.Injective
      (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4) := by
  intro e₁ e₂ hφ
  have h₁ := phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
    hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁
  have h₂ := phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
    hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂
  have himage_eq :
      LineIsoImage ψ (Star G e₁) = LineIsoImage ψ (Star G e₂) := by
    calc
      LineIsoImage ψ (Star G e₁) =
          Star H (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
            hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁) := h₁
      _ = Star H (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
            hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂) := by rw [hφ]
      _ = LineIsoImage ψ (Star G e₂) := h₂.symm
  exact star_injectivity G hG_no_iso_vertex hG_no_iso_edge e₁ e₂
    (star_eq_of_lineIsoImage_eq ψ himage_eq)

private theorem phi_surjective
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H) :
    Function.Surjective
      (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4) := by
  intro w
  let φ :=
    phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4
  have hφ_inj : Function.Injective φ :=
    phi_injective ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4
  obtain ⟨l, hl_star_w⟩ := Star_nonempty_of_no_isolated H hH_no_iso_vertex w
  let lEdge : H.edgeSet := ⟨l, edge_mem_of_mem_star H hl_star_w⟩
  let k : G.edgeSet := ψ.symm lEdge
  obtain ⟨x, y, hxy, hk_eq⟩ := edgeSet_eq_s k
  have hk_star_x : (k : Sym2 V) ∈ Star G x := by
    exact mem_star_of_edge_mem G k.property (by rw [hk_eq]; simp)
  have hk_star_y : (k : Sym2 V) ∈ Star G y := by
    exact mem_star_of_edge_mem G k.property (by rw [hk_eq]; simp)
  have hψk_eq_lEdge : ψ k = lEdge := by
    simp [k, lEdge]
  have hφx_mem_l : φ x ∈ l := by
    have himg : ((ψ k : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G x) :=
      ⟨k, hk_star_x, rfl⟩
    have hstar : ((ψ k : H.edgeSet) : Sym2 W) ∈ Star H (φ x) := by
      simpa [φ, phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 x] using himg
    have hmem := vertex_mem_of_mem_star H hstar
    simpa [lEdge] using (by
      rw [hψk_eq_lEdge] at hmem
      exact hmem)
  have hφy_mem_l : φ y ∈ l := by
    have himg : ((ψ k : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G y) :=
      ⟨k, hk_star_y, rfl⟩
    have hstar : ((ψ k : H.edgeSet) : Sym2 W) ∈ Star H (φ y) := by
      simpa [φ, phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 y] using himg
    have hmem := vertex_mem_of_mem_star H hstar
    simpa [lEdge] using (by
      rw [hψk_eq_lEdge] at hmem
      exact hmem)
  have hφ_ne : φ x ≠ φ y := by
    intro h
    exact hxy.ne (hφ_inj h)
  have hl_eq : l = s(φ x, φ y) :=
    (Sym2.mem_and_mem_iff hφ_ne).mp ⟨hφx_mem_l, hφy_mem_l⟩
  have hw_mem_l : w ∈ l := vertex_mem_of_mem_star H hl_star_w
  have hw_cases : w = φ x ∨ w = φ y := by
    rw [hl_eq] at hw_mem_l
    simpa [Sym2.mem_iff] using hw_mem_l
  rcases hw_cases with rfl | rfl
  · exact ⟨x, rfl⟩
  · exact ⟨y, rfl⟩

/-- **Jung 1966 Step 3**: the constructed vertex map is bijective. -/
theorem phi_bijective
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H) :
    Function.Bijective
      (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4) :=
  ⟨phi_injective ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4,
    phi_surjective ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4⟩

/-- **Jung 1966 Step 4**: `φ` induces `ψ` on edges. -/
theorem phi_induces_psi
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    {e₁ e₂ : V} (hedge : G.Adj e₁ e₂) :
    ((ψ ⟨s(e₁, e₂), (SimpleGraph.mem_edgeSet G).mpr hedge⟩ : H.edgeSet) : Sym2 W) =
      s(phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
          hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁,
        phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
          hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂) := by
  let φ :=
    phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4
  let k : G.edgeSet := ⟨s(e₁, e₂), (SimpleGraph.mem_edgeSet G).mpr hedge⟩
  have hk_star₁ : (k : Sym2 V) ∈ Star G e₁ := by
    exact mem_star_of_edge_mem G k.property (by simp [k])
  have hk_star₂ : (k : Sym2 V) ∈ Star G e₂ := by
    exact mem_star_of_edge_mem G k.property (by simp [k])
  have hφ₁_star : ((ψ k : H.edgeSet) : Sym2 W) ∈ Star H (φ e₁) := by
    have himg : ((ψ k : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₁) :=
      ⟨k, hk_star₁, rfl⟩
    simpa [φ, phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁] using himg
  have hφ₂_star : ((ψ k : H.edgeSet) : Sym2 W) ∈ Star H (φ e₂) := by
    have himg : ((ψ k : H.edgeSet) : Sym2 W) ∈ LineIsoImage ψ (Star G e₂) :=
      ⟨k, hk_star₂, rfl⟩
    simpa [φ, phi_maps_star_to_star ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂] using himg
  have hφ_ne : φ e₁ ≠ φ e₂ := by
    intro h
    exact hedge.ne
      (phi_injective ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 h)
  have hval :
      ((ψ k : H.edgeSet) : Sym2 W) = s(φ e₁, φ e₂) :=
    (Sym2.mem_and_mem_iff hφ_ne).mp
      ⟨vertex_mem_of_mem_star H hφ₁_star, vertex_mem_of_mem_star H hφ₂_star⟩
  simpa [φ, k] using hval

private theorem adj_of_phi_adj
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H)
    {e₁ e₂ : V}
    (hHadj :
      H.Adj
        (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
          hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁)
        (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
          hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂)) :
    G.Adj e₁ e₂ := by
  let φ :=
    phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4
  have hφ_inj : Function.Injective φ :=
    phi_injective ψ hG_no_iso_vertex hG_no_iso_edge
      hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4
  let l : H.edgeSet := ⟨s(φ e₁, φ e₂), (SimpleGraph.mem_edgeSet H).mpr hHadj⟩
  let k : G.edgeSet := ψ.symm l
  obtain ⟨a, b, hab, hk_eq⟩ := edgeSet_eq_s k
  have hψk_eq_l : ψ k = l := by
    simp [k, l]
  have hψ_ab := phi_induces_psi ψ hG_no_iso_vertex hG_no_iso_edge
    hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 hab
  have hpair : s(φ a, φ b) = s(φ e₁, φ e₂) := by
    have hval := congrArg Subtype.val hψk_eq_l
    have hψ_ab_k : ((ψ k : H.edgeSet) : Sym2 W) = s(φ a, φ b) := by
      simpa [φ, k, hk_eq] using hψ_ab
    have hψ_k_l : ((ψ k : H.edgeSet) : Sym2 W) = s(φ e₁, φ e₂) := by
      simpa [l] using hval
    exact hψ_ab_k.symm.trans hψ_k_l
  have he₁_mem : φ e₁ ∈ s(φ a, φ b) := by
    rw [hpair]
    simp
  have he₂_mem : φ e₂ ∈ s(φ a, φ b) := by
    rw [hpair]
    simp
  have he₁_cases : φ e₁ = φ a ∨ φ e₁ = φ b := by
    simpa [Sym2.mem_iff] using he₁_mem
  have he₂_cases : φ e₂ = φ a ∨ φ e₂ = φ b := by
    simpa [Sym2.mem_iff] using he₂_mem
  rcases he₁_cases with he₁a | he₁b
  · have e₁_eq_a : e₁ = a := hφ_inj he₁a
    rcases he₂_cases with he₂a | he₂b
    · have e₂_eq_a : e₂ = a := hφ_inj he₂a
      subst e₁
      subst e₂
      exact False.elim (hHadj.ne rfl)
    · have e₂_eq_b : e₂ = b := hφ_inj he₂b
      subst e₁
      subst e₂
      exact hab
  · have e₁_eq_b : e₁ = b := hφ_inj he₁b
    rcases he₂_cases with he₂a | he₂b
    · have e₂_eq_a : e₂ = a := hφ_inj he₂a
      subst e₁
      subst e₂
      exact hab.symm
    · have e₂_eq_b : e₂ = b := hφ_inj he₂b
      subst e₁
      subst e₂
      exact False.elim (hHadj.ne rfl)

/-- **Jung 1966 Step 5**: the constructed bijection is a graph isomorphism. -/
noncomputable def phiAsGraphIso
    (ψ : G.lineGraph ≃g H.lineGraph)
    (hG_no_iso_vertex : HasNoIsolatedVertex G) (hG_no_iso_edge : HasNoIsolatedEdge G)
    (hH_no_iso_vertex : HasNoIsolatedVertex H) (hH_no_iso_edge : HasNoIsolatedEdge H)
    (hG_no_4 : ¬ Has4VertexComponent G) (hH_no_4 : ¬ Has4VertexComponent H) :
    G ≃g H where
  toEquiv :=
    Equiv.ofBijective
      (phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4)
      (phi_bijective ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4)
  map_rel_iff' := by
    intro e₁ e₂
    constructor
    · intro hHadj
      exact adj_of_phi_adj ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 hHadj
    · intro hGadj
      have hψ := phi_induces_psi ψ hG_no_iso_vertex hG_no_iso_edge
        hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 hGadj
      have hEdge :
          s(phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
              hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₁,
            phiOfLineGraphIso ψ hG_no_iso_vertex hG_no_iso_edge
              hH_no_iso_vertex hH_no_iso_edge hG_no_4 hH_no_4 e₂) ∈ H.edgeSet := by
        rw [← hψ]
        exact (ψ ⟨s(e₁, e₂), (SimpleGraph.mem_edgeSet G).mpr hGadj⟩).property
      exact (SimpleGraph.mem_edgeSet H).mp hEdge

end PermGroupBoolean.Externals.Whitney.Jung1966
