/-
Copyright (c) 2026 PermGroupBoolean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Whitney/Jung 1966 — Step 1, claw preservation

This file formalizes the first step in Jung's proof.  The key point is
the auxiliary edge `k₄`: in a component with at least five vertices, an
edge leaves the four vertices of a claw through exactly one endpoint.  A
line-graph isomorphism preserves the number of the three claw-edges met
by `k₄`; a triangle would force that number to be exactly two, while the
source count is either one or three.
-/

import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Externals.Whitney.Jung1966.Prelude
import PermGroupBoolean.Externals.Whitney.Jung1966.LineGraphBridge
import PermGroupBoolean.Externals.Whitney.Jung1966.UniqueAndStar

open scoped Classical
open SimpleGraph
open PermGroupBoolean.Q2nono.Q2B2.Cert

namespace PermGroupBoolean.Externals.Whitney.Jung1966

/-!
## Small unordered-edge helpers

The proof below keeps Jung's edge-count argument explicit.  `Meets p q`
means that two unordered pairs share a vertex; for vertices of a line
graph, this is the nontrivial intersection relation once the two edge
subtypes are known to be distinct.
-/

/-- Two unordered edges meet when they share an endpoint. -/
private def Meets {α : Type*} (p q : Sym2 α) : Prop :=
  ∃ x, x ∈ p ∧ x ∈ q

/-- Four listed vertices give a four-element set. -/
private theorem ncard_four_of_nodup {α : Type*} [DecidableEq α] {a b c d : α}
    (h : List.Nodup [a, b, c, d]) :
    ({a, b, c, d} : Set α).ncard = 4 := by
  have hne : (¬ a = b ∧ ¬ a = c ∧ ¬ a = d) ∧
      (¬ b = c ∧ ¬ b = d) ∧ ¬ c = d := by
    simpa [List.nodup_cons, List.mem_cons, List.not_mem_nil] using h
  rcases hne with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  rw [Set.ncard_eq_four]
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩

/-- Inequalities supplied by `List.Nodup [a,b,c,d]`, in the order used here. -/
private theorem nodup_four_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (h : List.Nodup [a, b, c, d]) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hne : (¬ a = b ∧ ¬ a = c ∧ ¬ a = d) ∧
      (¬ b = c ∧ ¬ b = d) ∧ ¬ c = d := by
    simpa [List.nodup_cons, List.mem_cons, List.not_mem_nil] using h
  rcases hne with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
  exact ⟨hab, hac, had, hbc, hbd, hcd⟩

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

/-- A line-graph isomorphism preserves whether two distinct source edges
meet.  The reverse direction uses the inverse implication of adjacency
preservation and distinctness of the image edges. -/
private theorem lineGraph_iso_meets_iff
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G.lineGraph ≃g H.lineGraph) {k l : G.edgeSet} (hkl : k ≠ l) :
    Meets ((ψ k : H.edgeSet) : Sym2 W) ((ψ l : H.edgeSet) : Sym2 W) ↔
      Meets (k : Sym2 V) (l : Sym2 V) := by
  constructor
  · intro hmeet
    have hψne : (ψ k : H.edgeSet) ≠ ψ l := by
      intro h
      exact hkl (ψ.injective h)
    have hadjH : H.lineGraph.Adj (ψ k) (ψ l) :=
      lineGraph_adj_of_stars_meet H hψne hmeet
    have hadjG : G.lineGraph.Adj k l := (ψ.map_adj_iff).1 hadjH
    exact stars_meet_of_lineGraph_adj G hadjG
  · intro hmeet
    have hadjG : G.lineGraph.Adj k l :=
      lineGraph_adj_of_stars_meet G hkl hmeet
    have hadjH : H.lineGraph.Adj (ψ k) (ψ l) := (ψ.map_adj_iff).2 hadjG
    exact stars_meet_of_lineGraph_adj H hadjH

/-- In a genuine triangle, a fourth unordered edge distinct from the three
triangle edges cannot meet all three of them. -/
private theorem not_meets_all_of_triangle {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {q : Sym2 α}
    (hqab : q ≠ s(a, b)) (hqac : q ≠ s(a, c)) (hqbc : q ≠ s(b, c)) :
    ¬ (Meets q s(a, b) ∧ Meets q s(a, c) ∧ Meets q s(b, c)) := by
  intro h
  induction q using Sym2.inductionOn with
  | hf x y =>
      simp [Meets, Sym2.mem_iff] at h hqab hqac hqbc
      aesop

/-- In a triangle, an edge meeting `s(a,b)` also meets one of the other
two triangle edges. -/
private theorem not_meets_only_ab {α : Type*} {a b c : α} {q : Sym2 α} :
    ¬ (Meets q s(a, b) ∧ ¬ Meets q s(a, c) ∧ ¬ Meets q s(b, c)) := by
  intro h
  induction q using Sym2.inductionOn with
  | hf x y =>
      simp [Meets, Sym2.mem_iff] at h
      aesop

/-- In a triangle, an edge meeting only `s(a,c)` is impossible. -/
private theorem not_meets_only_ac {α : Type*} {a b c : α} {q : Sym2 α} :
    ¬ (¬ Meets q s(a, b) ∧ Meets q s(a, c) ∧ ¬ Meets q s(b, c)) := by
  intro h
  induction q using Sym2.inductionOn with
  | hf x y =>
      simp [Meets, Sym2.mem_iff] at h
      aesop

/-- In a triangle, an edge meeting only `s(b,c)` is impossible. -/
private theorem not_meets_only_bc {α : Type*} {a b c : α} {q : Sym2 α} :
    ¬ (¬ Meets q s(a, b) ∧ ¬ Meets q s(a, c) ∧ Meets q s(b, c)) := by
  intro h
  induction q using Sym2.inductionOn with
  | hf x y =>
      simp [Meets, Sym2.mem_iff] at h
      aesop

/-!
## Section 1: the fourth edge `k₄`

The path argument is encoded as a boundary-dart argument.  After choosing
a vertex outside the four claw vertices but in the same connected
component, take a walk from `e` to that vertex.  The Mathlib lemma
`Walk.exists_boundary_dart` returns the first dart of the walk that exits
the four-vertex set, which is the same edge as Jung's first-entry edge on
the reversed path.
-/

/-- Given four pairwise-distinct vertices in a component of size at least
five, there exists an edge that meets the four-vertex set in exactly one
vertex. -/
theorem k4_exists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h_no_4_comp : ¬ Has4VertexComponent G)
    (e e₁ e₂ e₃ : V) (h_distinct : List.Nodup [e, e₁, e₂, e₃])
    (h_conn_e : G.Adj e e₁) (h_conn_e2 : G.Adj e e₂) (h_conn_e3 : G.Adj e e₃) :
    ∃ (v_prev v_last : V), G.Adj v_prev v_last ∧
      ({v_prev, v_last} ∩ ({e, e₁, e₂, e₃} : Set V)).ncard = 1 := by
  let S₄ : Set V := {e, e₁, e₂, e₃}
  let C : G.ConnectedComponent := G.connectedComponentMk e
  have hS₄_card : S₄.ncard = 4 := by
    simpa [S₄] using ncard_four_of_nodup h_distinct
  have hS₄_sub_C : S₄ ⊆ (C.supp : Set V) := by
    intro x hx
    simp [S₄] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h_conn_e).symm
    · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h_conn_e2).symm
    · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h_conn_e3).symm
  have hC_ge_four : 4 ≤ (C.supp : Set V).ncard := by
    have hle : S₄.ncard ≤ (C.supp : Set V).ncard :=
      Set.ncard_le_ncard hS₄_sub_C
    simpa [hS₄_card] using hle
  have hC_ne_four : (C.supp : Set V).ncard ≠ 4 := by
    intro hC
    exact h_no_4_comp ⟨e, by simpa [C] using hC⟩
  have hC_gt_four : 4 < (C.supp : Set V).ncard := by
    omega
  have hS₄_lt_C : S₄.ncard < (C.supp : Set V).ncard := by
    simpa [hS₄_card] using hC_gt_four
  obtain ⟨v, hvC, hvS₄⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (s := S₄) (t := (C.supp : Set V)) hS₄_lt_C
  have hreach_ev : G.Reachable e v := by
    have hve : G.Reachable v e := SimpleGraph.ConnectedComponent.exact (by simpa [C] using hvC)
    exact hve.symm
  rcases hreach_ev with ⟨p⟩
  obtain ⟨d, _hdmem, hfstS₄, hsndS₄⟩ :=
    p.exists_boundary_dart S₄ (by simp [S₄]) hvS₄
  refine ⟨d.fst, d.snd, d.adj, ?_⟩
  have hinter : ({d.fst, d.snd} ∩ S₄ : Set V) = {d.fst} := by
    ext x
    constructor
    · rintro ⟨hxpair, hxS₄⟩
      simp at hxpair
      rcases hxpair with rfl | rfl
      · simp
      · exact False.elim (hsndS₄ hxS₄)
    · intro hx
      have hx' : x = d.fst := by simpa using hx
      subst x
      exact ⟨by simp, hfstS₄⟩
  simp [S₄, hinter]

/-!
## Section 2: Jung Step 1, claw preservation
-/

/-- **Jung 1966 Step 1: Claw preservation.** If neither `G` nor `H` has
a 4-vertex component, and `ψ : G.lineGraph ≃g H.lineGraph` is a line-
graph isomorphism, then the three edges of a `(1, 3)`-claw at `e` in `G`
map to three edges of `H` with a common endpoint.  Together with
bijectivity of `ψ`, this excludes the triangle alternative. -/
theorem claw_preservation
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h_G_no_4 : ¬ Has4VertexComponent G) (h_H_no_4 : ¬ Has4VertexComponent H)
    (ψ : G.lineGraph ≃g H.lineGraph)
    (e e₁ e₂ e₃ : V) (h_distinct : List.Nodup [e, e₁, e₂, e₃])
    (h_k₁ : G.Adj e e₁) (h_k₂ : G.Adj e e₂) (h_k₃ : G.Adj e e₃) :
    ∃ w : W,
      w ∈ ((ψ ⟨s(e, e₁), (SimpleGraph.mem_edgeSet G).mpr h_k₁⟩ : H.edgeSet) : Sym2 W) ∧
      w ∈ ((ψ ⟨s(e, e₂), (SimpleGraph.mem_edgeSet G).mpr h_k₂⟩ : H.edgeSet) : Sym2 W) ∧
      w ∈ ((ψ ⟨s(e, e₃), (SimpleGraph.mem_edgeSet G).mpr h_k₃⟩ : H.edgeSet) : Sym2 W) := by
  -- The target no-four-component hypothesis is part of Jung's symmetric
  -- statement; this forward direction uses the source-side `k₄`.
  have _hH := h_H_no_4
  let k₁ : G.edgeSet := ⟨s(e, e₁), (SimpleGraph.mem_edgeSet G).mpr h_k₁⟩
  let k₂ : G.edgeSet := ⟨s(e, e₂), (SimpleGraph.mem_edgeSet G).mpr h_k₂⟩
  let k₃ : G.edgeSet := ⟨s(e, e₃), (SimpleGraph.mem_edgeSet G).mpr h_k₃⟩
  obtain ⟨he_ne_e₁, he_ne_e₂, he_ne_e₃, he₁_ne_e₂, he₁_ne_e₃, he₂_ne_e₃⟩ :=
    nodup_four_ne h_distinct
  have hk₁_ne_k₂ : k₁ ≠ k₂ :=
    edgeSubtype_ne_of_second_ne h_k₁ h_k₂ he₁_ne_e₂
  have hk₁_ne_k₃ : k₁ ≠ k₃ :=
    edgeSubtype_ne_of_second_ne h_k₁ h_k₃ he₁_ne_e₃
  have hk₂_ne_k₃ : k₂ ≠ k₃ :=
    edgeSubtype_ne_of_second_ne h_k₂ h_k₃ he₂_ne_e₃

  obtain ⟨v_prev, v_last, h_adj₄, h_k₄_card⟩ :=
    k4_exists G h_G_no_4 e e₁ e₂ e₃ h_distinct h_k₁ h_k₂ h_k₃
  let k₄ : G.edgeSet := ⟨s(v_prev, v_last), (SimpleGraph.mem_edgeSet G).mpr h_adj₄⟩
  let S₄ : Set V := {e, e₁, e₂, e₃}
  let T : Set V := ({v_prev, v_last} : Set V) ∩ S₄
  have hT_card : T.ncard = 1 := by
    simpa [T, S₄] using h_k₄_card
  obtain ⟨x, hT_singleton⟩ := (Set.ncard_eq_one.mp hT_card)
  have hxT : x ∈ T := by
    rw [hT_singleton]
    simp
  have hxS₄ : x ∈ S₄ := hxT.2
  have hxk₄ : x ∈ (k₄ : Sym2 V) := by
    have hxpair : x ∈ ({v_prev, v_last} : Set V) := hxT.1
    simpa [k₄] using hxpair
  have hT_subsingleton : ∀ {y z : V}, y ∈ T → z ∈ T → y = z := by
    intro y z hy hz
    have hyx : y = x := by
      have : y ∈ ({x} : Set V) := by simpa [hT_singleton] using hy
      simpa using this
    have hzx : z = x := by
      have : z ∈ ({x} : Set V) := by simpa [hT_singleton] using hz
      simpa using this
    exact hyx.trans hzx.symm
  have hk₄_ne_k₁ : k₄ ≠ k₁ := by
    intro h
    have hval : (k₄ : Sym2 V) = (k₁ : Sym2 V) := congrArg Subtype.val h
    have heT : e ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he_mem : e ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₁]
      simpa [k₄] using he_mem
    have he₁T : e₁ ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he₁_mem : e₁ ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₁]
      simpa [k₄] using he₁_mem
    exact he_ne_e₁ (hT_subsingleton heT he₁T)
  have hk₄_ne_k₂ : k₄ ≠ k₂ := by
    intro h
    have hval : (k₄ : Sym2 V) = (k₂ : Sym2 V) := congrArg Subtype.val h
    have heT : e ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he_mem : e ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₂]
      simpa [k₄] using he_mem
    have he₂T : e₂ ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he₂_mem : e₂ ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₂]
      simpa [k₄] using he₂_mem
    exact he_ne_e₂ (hT_subsingleton heT he₂T)
  have hk₄_ne_k₃ : k₄ ≠ k₃ := by
    intro h
    have hval : (k₄ : Sym2 V) = (k₃ : Sym2 V) := congrArg Subtype.val h
    have heT : e ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he_mem : e ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₃]
      simpa [k₄] using he_mem
    have he₃T : e₃ ∈ T := by
      refine ⟨?_, by simp [S₄]⟩
      have he₃_mem : e₃ ∈ (k₄ : Sym2 V) := by
        rw [hval]
        simp [k₃]
      simpa [k₄] using he₃_mem
    exact he_ne_e₃ (hT_subsingleton heT he₃T)

  have h_unique_to_x : ∀ {y : V}, y ∈ (k₄ : Sym2 V) → y ∈ S₄ → y = x := by
    intro y hyk₄ hyS₄
    have hyT : y ∈ T := by
      exact ⟨by simpa [k₄] using hyk₄, hyS₄⟩
    exact hT_subsingleton hyT hxT
  have hmeet_k₁_iff : Meets (k₄ : Sym2 V) (k₁ : Sym2 V) ↔ x = e ∨ x = e₁ := by
    constructor
    · rintro ⟨y, hy₄, hy₁⟩
      have hy₁_cases : y = e ∨ y = e₁ := by simpa [k₁, Sym2.mem_iff] using hy₁
      have hyS₄ : y ∈ S₄ := by
        rcases hy₁_cases with rfl | rfl <;> simp [S₄]
      have hyx : y = x := h_unique_to_x hy₄ hyS₄
      rcases hy₁_cases with rfl | rfl
      · exact Or.inl hyx.symm
      · exact Or.inr hyx.symm
    · intro hx
      refine ⟨x, hxk₄, ?_⟩
      rcases hx with rfl | rfl <;> simp [k₁]
  have hmeet_k₂_iff : Meets (k₄ : Sym2 V) (k₂ : Sym2 V) ↔ x = e ∨ x = e₂ := by
    constructor
    · rintro ⟨y, hy₄, hy₂⟩
      have hy₂_cases : y = e ∨ y = e₂ := by simpa [k₂, Sym2.mem_iff] using hy₂
      have hyS₄ : y ∈ S₄ := by
        rcases hy₂_cases with rfl | rfl <;> simp [S₄]
      have hyx : y = x := h_unique_to_x hy₄ hyS₄
      rcases hy₂_cases with rfl | rfl
      · exact Or.inl hyx.symm
      · exact Or.inr hyx.symm
    · intro hx
      refine ⟨x, hxk₄, ?_⟩
      rcases hx with rfl | rfl <;> simp [k₂]
  have hmeet_k₃_iff : Meets (k₄ : Sym2 V) (k₃ : Sym2 V) ↔ x = e ∨ x = e₃ := by
    constructor
    · rintro ⟨y, hy₄, hy₃⟩
      have hy₃_cases : y = e ∨ y = e₃ := by simpa [k₃, Sym2.mem_iff] using hy₃
      have hyS₄ : y ∈ S₄ := by
        rcases hy₃_cases with rfl | rfl <;> simp [S₄]
      have hyx : y = x := h_unique_to_x hy₄ hyS₄
      rcases hy₃_cases with rfl | rfl
      · exact Or.inl hyx.symm
      · exact Or.inr hyx.symm
    · intro hx
      refine ⟨x, hxk₄, ?_⟩
      rcases hx with rfl | rfl <;> simp [k₃]

  let l₁ : H.edgeSet := ψ k₁
  let l₂ : H.edgeSet := ψ k₂
  let l₃ : H.edgeSet := ψ k₃
  let l₄ : H.edgeSet := ψ k₄
  have hl₁_ne_l₂ : l₁ ≠ l₂ := by
    intro h
    exact hk₁_ne_k₂ (ψ.injective h)
  have hl₄_ne_l₁ : l₄ ≠ l₁ := by
    intro h
    exact hk₄_ne_k₁ (ψ.injective h)
  have hl₄_ne_l₂ : l₄ ≠ l₂ := by
    intro h
    exact hk₄_ne_k₂ (ψ.injective h)
  have hl₄_ne_l₃ : l₄ ≠ l₃ := by
    intro h
    exact hk₄_ne_k₃ (ψ.injective h)
  have hmeet_l₄_l₁_iff : Meets (l₄ : Sym2 W) (l₁ : Sym2 W) ↔
      Meets (k₄ : Sym2 V) (k₁ : Sym2 V) := by
    simpa [l₄, l₁] using (lineGraph_iso_meets_iff ψ hk₄_ne_k₁)
  have hmeet_l₄_l₂_iff : Meets (l₄ : Sym2 W) (l₂ : Sym2 W) ↔
      Meets (k₄ : Sym2 V) (k₂ : Sym2 V) := by
    simpa [l₄, l₂] using (lineGraph_iso_meets_iff ψ hk₄_ne_k₂)
  have hmeet_l₄_l₃_iff : Meets (l₄ : Sym2 W) (l₃ : Sym2 W) ↔
      Meets (k₄ : Sym2 V) (k₃ : Sym2 V) := by
    simpa [l₄, l₃] using (lineGraph_iso_meets_iff ψ hk₄_ne_k₃)

  have hmeet_l₁_l₂ : Meets (l₁ : Sym2 W) (l₂ : Sym2 W) := by
    have hsrc : Meets (k₁ : Sym2 V) (k₂ : Sym2 V) := ⟨e, by simp [k₁], by simp [k₂]⟩
    simpa [l₁, l₂] using (lineGraph_iso_meets_iff ψ hk₁_ne_k₂).2 hsrc
  have hmeet_l₁_l₃ : Meets (l₁ : Sym2 W) (l₃ : Sym2 W) := by
    have hsrc : Meets (k₁ : Sym2 V) (k₃ : Sym2 V) := ⟨e, by simp [k₁], by simp [k₃]⟩
    simpa [l₁, l₃] using (lineGraph_iso_meets_iff ψ hk₁_ne_k₃).2 hsrc
  have hmeet_l₂_l₃ : Meets (l₂ : Sym2 W) (l₃ : Sym2 W) := by
    have hsrc : Meets (k₂ : Sym2 V) (k₃ : Sym2 V) := ⟨e, by simp [k₂], by simp [k₃]⟩
    simpa [l₂, l₃] using (lineGraph_iso_meets_iff ψ hk₂_ne_k₃).2 hsrc

  rcases hmeet_l₁_l₂ with ⟨w, hw₁, hw₂⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa [k₁, l₁]
  · simpa [k₂, l₂]
  · by_contra hw₃
    rcases hmeet_l₁_l₃ with ⟨a, ha₁, ha₃⟩
    rcases hmeet_l₂_l₃ with ⟨b, hb₂, hb₃⟩
    have ha_ne_w : a ≠ w := by
      intro h
      exact hw₃ (h ▸ ha₃)
    have hb_ne_w : b ≠ w := by
      intro h
      exact hw₃ (h ▸ hb₃)
    have ha_ne_b : a ≠ b := by
      intro hab
      have hb_as_a_l₂ : a ∈ (l₂ : Sym2 W) := by simpa [hab] using hb₂
      have hval : (l₁ : Sym2 W) = (l₂ : Sym2 W) :=
        Sym2.eq_of_ne_mem ha_ne_w.symm hw₁ ha₁ hw₂ hb_as_a_l₂
      exact hl₁_ne_l₂ (Subtype.ext hval)
    have hl₁_eq : (l₁ : Sym2 W) = s(w, a) :=
      (Sym2.mem_and_mem_iff ha_ne_w.symm).mp ⟨hw₁, ha₁⟩
    have hl₂_eq : (l₂ : Sym2 W) = s(w, b) :=
      (Sym2.mem_and_mem_iff hb_ne_w.symm).mp ⟨hw₂, hb₂⟩
    have hl₃_eq : (l₃ : Sym2 W) = s(a, b) :=
      (Sym2.mem_and_mem_iff ha_ne_b).mp ⟨ha₃, hb₃⟩
    have hl₄_ne₁ : (l₄ : Sym2 W) ≠ s(w, a) := by
      intro h
      exact hl₄_ne_l₁ (Subtype.ext (h.trans hl₁_eq.symm))
    have hl₄_ne₂ : (l₄ : Sym2 W) ≠ s(w, b) := by
      intro h
      exact hl₄_ne_l₂ (Subtype.ext (h.trans hl₂_eq.symm))
    have hl₄_ne₃ : (l₄ : Sym2 W) ≠ s(a, b) := by
      intro h
      exact hl₄_ne_l₃ (Subtype.ext (h.trans hl₃_eq.symm))

    have hx_cases : x = e ∨ x = e₁ ∨ x = e₂ ∨ x = e₃ := by
      simpa [S₄] using hxS₄
    rcases hx_cases with rfl | rfl | rfl | rfl
    · have hm₁ : Meets (l₄ : Sym2 W) (l₁ : Sym2 W) :=
        hmeet_l₄_l₁_iff.2 (hmeet_k₁_iff.2 (Or.inl rfl))
      have hm₂ : Meets (l₄ : Sym2 W) (l₂ : Sym2 W) :=
        hmeet_l₄_l₂_iff.2 (hmeet_k₂_iff.2 (Or.inl rfl))
      have hm₃ : Meets (l₄ : Sym2 W) (l₃ : Sym2 W) :=
        hmeet_l₄_l₃_iff.2 (hmeet_k₃_iff.2 (Or.inl rfl))
      exact not_meets_all_of_triangle ha_ne_w.symm hb_ne_w.symm ha_ne_b
        hl₄_ne₁ hl₄_ne₂ hl₄_ne₃
        ⟨by simpa [hl₁_eq] using hm₁,
         by simpa [hl₂_eq] using hm₂,
         by simpa [hl₃_eq] using hm₃⟩
    · have hm₁ : Meets (l₄ : Sym2 W) (l₁ : Sym2 W) :=
        hmeet_l₄_l₁_iff.2 (hmeet_k₁_iff.2 (Or.inr rfl))
      have hnm₂_src : ¬ Meets (k₄ : Sym2 V) (k₂ : Sym2 V) := by
        rw [hmeet_k₂_iff]
        exact not_or.mpr ⟨he_ne_e₁.symm, he₁_ne_e₂⟩
      have hnm₃_src : ¬ Meets (k₄ : Sym2 V) (k₃ : Sym2 V) := by
        rw [hmeet_k₃_iff]
        exact not_or.mpr ⟨he_ne_e₁.symm, he₁_ne_e₃⟩
      have hnm₂ : ¬ Meets (l₄ : Sym2 W) (l₂ : Sym2 W) :=
        fun h => hnm₂_src (hmeet_l₄_l₂_iff.1 h)
      have hnm₃ : ¬ Meets (l₄ : Sym2 W) (l₃ : Sym2 W) :=
        fun h => hnm₃_src (hmeet_l₄_l₃_iff.1 h)
      exact not_meets_only_ab
        (q := (l₄ : Sym2 W)) (a := w) (b := a) (c := b)
        ⟨by simpa [hl₁_eq] using hm₁,
         by simpa [hl₂_eq] using hnm₂,
         by simpa [hl₃_eq] using hnm₃⟩
    · have hnm₁_src : ¬ Meets (k₄ : Sym2 V) (k₁ : Sym2 V) := by
        rw [hmeet_k₁_iff]
        exact not_or.mpr ⟨he_ne_e₂.symm, he₁_ne_e₂.symm⟩
      have hm₂ : Meets (l₄ : Sym2 W) (l₂ : Sym2 W) :=
        hmeet_l₄_l₂_iff.2 (hmeet_k₂_iff.2 (Or.inr rfl))
      have hnm₃_src : ¬ Meets (k₄ : Sym2 V) (k₃ : Sym2 V) := by
        rw [hmeet_k₃_iff]
        exact not_or.mpr ⟨he_ne_e₂.symm, he₂_ne_e₃⟩
      have hnm₁ : ¬ Meets (l₄ : Sym2 W) (l₁ : Sym2 W) :=
        fun h => hnm₁_src (hmeet_l₄_l₁_iff.1 h)
      have hnm₃ : ¬ Meets (l₄ : Sym2 W) (l₃ : Sym2 W) :=
        fun h => hnm₃_src (hmeet_l₄_l₃_iff.1 h)
      exact not_meets_only_ac
        (q := (l₄ : Sym2 W)) (a := w) (b := a) (c := b)
        ⟨by simpa [hl₁_eq] using hnm₁,
         by simpa [hl₂_eq] using hm₂,
         by simpa [hl₃_eq] using hnm₃⟩
    · have hnm₁_src : ¬ Meets (k₄ : Sym2 V) (k₁ : Sym2 V) := by
        rw [hmeet_k₁_iff]
        exact not_or.mpr ⟨he_ne_e₃.symm, he₁_ne_e₃.symm⟩
      have hnm₂_src : ¬ Meets (k₄ : Sym2 V) (k₂ : Sym2 V) := by
        rw [hmeet_k₂_iff]
        exact not_or.mpr ⟨he_ne_e₃.symm, he₂_ne_e₃.symm⟩
      have hm₃ : Meets (l₄ : Sym2 W) (l₃ : Sym2 W) :=
        hmeet_l₄_l₃_iff.2 (hmeet_k₃_iff.2 (Or.inr rfl))
      have hnm₁ : ¬ Meets (l₄ : Sym2 W) (l₁ : Sym2 W) :=
        fun h => hnm₁_src (hmeet_l₄_l₁_iff.1 h)
      have hnm₂ : ¬ Meets (l₄ : Sym2 W) (l₂ : Sym2 W) :=
        fun h => hnm₂_src (hmeet_l₄_l₂_iff.1 h)
      exact not_meets_only_bc
        (q := (l₄ : Sym2 W)) (a := w) (b := a) (c := b)
        ⟨by simpa [hl₁_eq] using hnm₁,
         by simpa [hl₂_eq] using hnm₂,
         by simpa [hl₃_eq] using hm₃⟩

end PermGroupBoolean.Externals.Whitney.Jung1966
