/-
# FixedPointFree/FiniteStabDischarge.lean — Layer 3 W8: discharge finiteStab_to_recoverable

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W8
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-W7.md`) §6
directed W8 = finiteStab discharge (multi-pair, before relationDomain).
§6 exact plan:

1. Concrete `pairSourcesDisjoint` — done in Cert.lean §OP-multi (W8 step 1)
2. Pair-to-label constructor
3. `labels := pairs.map` + `sourcePairwiseDisjoint labels`
4. `selectedGraph labels = orbitalUnionGraph G pairs`
5. Exactness via `c.graphStab_exact` + W6a residual helper + equivariance

Multi-pair analogue of `HomPairDischarge.lean` (W7).

## Cone effect

Before W8: `finiteStab_to_recoverable` axiom.
After W8: theorem; cone drops to **4 axioms**.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Cert
import PermGroupBoolean.FixedPointFree.Bridge2Helpers
import PermGroupBoolean.FixedPointFree.Bridge2
import PermGroupBoolean.FixedPointFree.HomPairDischarge

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Section PLF — per-pair label function (analogue of `homPairLabel`) -/

/-- Per-pair label function: for `x ∈ sourceOrbitOfPair G p`, pick any
`g : G` with `x = p.1^g` and apply `p.2^g`. Analogue of `homPairLabel` for
individual pairs of a `FiniteStabilizerCert`. -/
noncomputable def finitePairLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (p : BoolSeq n × BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x =>
    open Classical in
    if h : ∃ g : G, x = p.1.rightAct (g : Equiv.Perm (Fin n)) then
      p.2.rightAct ((Classical.choose h : G) : Equiv.Perm (Fin n))
    else
      BoolSeq.zero

/-- **Witness simp lemma** for `finitePairLabel`. Given `c.pair_wellDefined p hp`
(supplied by caller), `finitePairLabel G p (p.1^g) = p.2^g`. -/
theorem finitePairLabel_apply_of_witness
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs) (g : G) :
    finitePairLabel G p (p.1.rightAct (g : Equiv.Perm (Fin n)))
      = p.2.rightAct (g : Equiv.Perm (Fin n)) := by
  unfold finitePairLabel
  have hEx : ∃ g' : G, p.1.rightAct (g : Equiv.Perm (Fin n))
                       = p.1.rightAct (g' : Equiv.Perm (Fin n)) :=
    ⟨g, rfl⟩
  open Classical in rw [dif_pos hEx]
  set gChosen : G := Classical.choose hEx
  have hSpec : p.1.rightAct (g : Equiv.Perm (Fin n))
               = p.1.rightAct (gChosen : Equiv.Perm (Fin n)) :=
    Classical.choose_spec hEx
  exact c.pair_wellDefined p hp gChosen g hSpec.symm

/-! ## Section PL — pair-to-label constructor (`ActiveFixedPointFreeLabel` from a pair) -/

/-- Construct an `ActiveFixedPointFreeLabel G` from a single pair `p ∈ pairs`. -/
noncomputable def finitePairActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs) :
    ActiveFixedPointFreeLabel G where
  source := sourceOrbitOfPair G p
  label := finitePairLabel G p
  source_outside := by
    intro x ⟨g, hx⟩ hxF
    exfalso
    have hBinFG : p.2.rightAct (g : Equiv.Perm (Fin n)) ∈ fullyFixed G := by
      intro τ hτ
      set gτ : G := ⟨(g : Equiv.Perm (Fin n)) * τ, G.mul_mem g.property hτ⟩
      have hAg_fixed : (p.1.rightAct (g : Equiv.Perm (Fin n))).rightAct τ
                       = p.1.rightAct (g : Equiv.Perm (Fin n)) := by
        subst hx
        exact hxF τ hτ
      have hAgt_eq : p.1.rightAct ((gτ : G) : Equiv.Perm (Fin n))
                     = p.1.rightAct (g : Equiv.Perm (Fin n)) := by
        show p.1.rightAct ((g : Equiv.Perm (Fin n)) * τ)
             = p.1.rightAct (g : Equiv.Perm (Fin n))
        have := hAg_fixed
        rw [← BoolSeq.rightAct_mul] at this
        exact this
      have hBgt_eq : p.2.rightAct ((gτ : G) : Equiv.Perm (Fin n))
                     = p.2.rightAct (g : Equiv.Perm (Fin n)) :=
        c.pair_wellDefined p hp gτ g hAgt_eq
      rw [← BoolSeq.rightAct_mul]
      show p.2.rightAct ((g : Equiv.Perm (Fin n)) * τ)
             = p.2.rightAct (g : Equiv.Perm (Fin n))
      exact hBgt_eq
    exact c.pair_active p hp g hBinFG
  source_invariant := by
    intro x ⟨g, hx⟩ σ hσG
    refine ⟨⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσG⟩, ?_⟩
    show x.rightAct σ = p.1.rightAct ((g : Equiv.Perm (Fin n)) * σ)
    rw [hx, ← BoolSeq.rightAct_mul]
  source_transitive := by
    intro x ⟨gx, hx⟩ y ⟨gy, hy⟩
    refine ⟨⟨(gx : Equiv.Perm (Fin n))⁻¹ * gy,
            G.mul_mem (G.inv_mem gx.property) gy.property⟩, ?_⟩
    show y = x.rightAct ((gx : Equiv.Perm (Fin n))⁻¹ * (gy : Equiv.Perm (Fin n)))
    rw [hx, ← BoolSeq.rightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, hy]
  equivariant := by
    intro σ hσG x ⟨g, hx⟩
    have hxσ : x.rightAct σ = p.1.rightAct ((g : Equiv.Perm (Fin n)) * σ) := by
      rw [hx, ← BoolSeq.rightAct_mul]
    set gσ : G := ⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσG⟩
    have hxσ_alt : x.rightAct σ = p.1.rightAct ((gσ : G) : Equiv.Perm (Fin n)) := hxσ
    rw [hxσ_alt, finitePairLabel_apply_of_witness c p hp gσ]
    rw [hx, finitePairLabel_apply_of_witness c p hp g]
    show p.2.rightAct ((g : Equiv.Perm (Fin n)) * σ)
         = (p.2.rightAct (g : Equiv.Perm (Fin n))).rightAct σ
    rw [BoolSeq.rightAct_mul]
  fixedPointFree := by
    intro x ⟨g, hx⟩ heq
    rw [hx] at heq
    rw [finitePairLabel_apply_of_witness c p hp g] at heq
    exact c.pair_fixedPointFree p hp g heq.symm
  active := by
    refine ⟨p.1, ⟨1, ?_⟩, ?_⟩
    · show p.1 = p.1.rightAct ((1 : G) : Equiv.Perm (Fin n))
      show p.1 = p.1.rightAct 1
      rw [BoolSeq.rightAct_one_perm]
    · have hp1eq : p.1 = p.1.rightAct ((1 : G) : Equiv.Perm (Fin n)) := by
        show p.1 = p.1.rightAct 1
        rw [BoolSeq.rightAct_one_perm]
      rw [hp1eq, finitePairLabel_apply_of_witness c p hp 1]
      exact c.pair_active p hp 1

/-- The source of `finitePairActiveLabel c p hp` is `sourceOrbitOfPair G p`. -/
@[simp] theorem finitePairActiveLabel_source
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs) :
    (finitePairActiveLabel c p hp).source = sourceOrbitOfPair G p := rfl

/-- The label of `finitePairActiveLabel c p hp` is `finitePairLabel G p`. -/
@[simp] theorem finitePairActiveLabel_label
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs) :
    (finitePairActiveLabel c p hp).label = finitePairLabel G p := rfl

/-! ## Section FL — labels list from `c.pairs.attach` -/

/-- The label family for a `FiniteStabilizerCert G`: one label per pair. -/
noncomputable def finiteStabLabels
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G) :
    List (ActiveFixedPointFreeLabel G) :=
  c.pairs.attach.map (fun ⟨p, hp⟩ => finitePairActiveLabel c p hp)

theorem finiteStabLabels_ne_nil
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G) :
    finiteStabLabels c ≠ [] := by
  unfold finiteStabLabels
  intro h
  have h1 : c.pairs.attach = [] := List.map_eq_nil_iff.mp h
  have h2 : c.pairs = [] := List.attach_eq_nil_iff.mp h1
  exact c.nonempty_pairs h2

/-- Any label in `finiteStabLabels c` is the `finitePairActiveLabel` of some
pair in `c.pairs`. -/
theorem mem_finiteStabLabels_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (α : ActiveFixedPointFreeLabel G) :
    α ∈ finiteStabLabels c ↔
      ∃ (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs),
        α = finitePairActiveLabel c p hp := by
  unfold finiteStabLabels
  constructor
  · intro h
    obtain ⟨⟨p, hp⟩, _, hα⟩ := List.mem_map.mp h
    exact ⟨p, hp, hα.symm⟩
  · rintro ⟨p, hp, hα⟩
    subst hα
    refine List.mem_map.mpr ⟨⟨p, hp⟩, ?_, rfl⟩
    exact List.mem_attach _ _

/-- `sourcePairwiseDisjoint (finiteStabLabels c)` follows from
`c.sourcePairwiseDisjoint_pairs`. -/
theorem sourcePairwiseDisjoint_finiteStabLabels
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G) :
    sourcePairwiseDisjoint (finiteStabLabels c) := by
  intro α hα β hβ hαβ
  obtain ⟨p, hp, hα_eq⟩ := (mem_finiteStabLabels_iff c α).mp hα
  obtain ⟨q, hq, hβ_eq⟩ := (mem_finiteStabLabels_iff c β).mp hβ
  subst hα_eq; subst hβ_eq
  -- Sources are sourceOrbitOfPair G p and sourceOrbitOfPair G q.
  -- If p = q then α = β, contradicting hαβ. So p ≠ q; apply c.sourcePairwiseDisjoint_pairs.
  have hpq : p ≠ q := by
    intro heq
    apply hαβ
    subst heq
    rfl
  simp only [finitePairActiveLabel_source]
  exact c.sourcePairwiseDisjoint_pairs p hp q hq hpq

/-! ## Section GE — graph equality -/

theorem labelGraph_finitePairActiveLabel_eq_orbitPairGraph
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G)
    (p : BoolSeq n × BoolSeq n) (hp : p ∈ c.pairs) :
    labelGraph (finitePairActiveLabel c p hp) = orbitPairGraph G p.1 p.2 := by
  ext r
  constructor
  · rintro ⟨hxSrc, hy⟩
    change r.1 ∈ sourceOrbitOfPair G p at hxSrc
    obtain ⟨g, hp1⟩ := hxSrc
    refine ⟨g, ?_⟩
    have hp2 : r.2 = p.2.rightAct (g : Equiv.Perm (Fin n)) := by
      rw [hy, finitePairActiveLabel_label, hp1,
          finitePairLabel_apply_of_witness c p hp g]
    exact Prod.ext hp1 hp2
  · rintro ⟨g, hp_eq⟩
    refine ⟨?_, ?_⟩
    · change r.1 ∈ sourceOrbitOfPair G p
      rw [show r.1 = p.1.rightAct (g : Equiv.Perm (Fin n)) from congrArg Prod.fst hp_eq]
      exact ⟨g, rfl⟩
    · rw [finitePairActiveLabel_label]
      have hp1eq : r.1 = p.1.rightAct (g : Equiv.Perm (Fin n)) := congrArg Prod.fst hp_eq
      have hp2eq : r.2 = p.2.rightAct (g : Equiv.Perm (Fin n)) := congrArg Prod.snd hp_eq
      rw [hp1eq, hp2eq, finitePairLabel_apply_of_witness c p hp g]

/-- **Graph equality** (Noi §6.4): `selectedGraph (finiteStabLabels c) =
orbitalUnionGraph G c.pairs`. Multi-pair analogue of W7 `selectedGraph
[α] = orbitPairGraph`. -/
theorem selectedGraph_finiteStabLabels_eq_orbitalUnionGraph
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G) :
    selectedGraph (finiteStabLabels c) = orbitalUnionGraph G c.pairs := by
  ext r
  constructor
  · rintro ⟨α, hα, hr⟩
    obtain ⟨p, hp, hα_eq⟩ := (mem_finiteStabLabels_iff c α).mp hα
    subst hα_eq
    -- r ∈ labelGraph (finitePairActiveLabel c p hp) = orbitPairGraph G p.1 p.2.
    have hLGeq := labelGraph_finitePairActiveLabel_eq_orbitPairGraph c p hp
    rw [hLGeq] at hr
    exact ⟨p, hp, hr⟩
  · rintro ⟨p, hp, hr⟩
    -- r ∈ orbitPairGraph G p.1 p.2 = labelGraph (finitePairActiveLabel c p hp).
    have hLGeq := labelGraph_finitePairActiveLabel_eq_orbitPairGraph c p hp
    refine ⟨finitePairActiveLabel c p hp, ?_, ?_⟩
    · exact (mem_finiteStabLabels_iff c _).mpr ⟨p, hp, rfl⟩
    · rw [hLGeq]
      exact hr

/-! ## Section HR — main W8 theorem -/

/-- **`finiteStab_to_recoverable_from_finiteStab`** (Layer 3 W8, 0 sorry).

Multi-pair analogue of W7 `homPair_to_recoverable_from_homPair`. -/
theorem finiteStab_to_recoverable_from_finiteStab
    {G : Subgroup (Equiv.Perm (Fin n))} (c : FiniteStabilizerCert G) :
    RecoverableActiveBaseSelection G := by
  set labels := finiteStabLabels c with hlabels_def
  refine ⟨labels, finiteStabLabels_ne_nil c,
          sourcePairwiseDisjoint_finiteStabLabels c, ?_⟩
  -- Step 3: selectedGraph labels = orbitalUnionGraph G c.pairs
  have hSel_eq : selectedGraph labels = orbitalUnionGraph G c.pairs :=
    selectedGraph_finiteStabLabels_eq_orbitalUnionGraph c
  -- Step 4: selected exactness = G
  have hSelExact : graphStabIn (outsideStab G) (selectedGraph labels) = G := by
    rw [hSel_eq]
    exact c.graphStab_exact
  have hSelLe : graphStabIn (outsideStab G) (selectedGraph labels) ≤ G :=
    le_of_eq hSelExact
  have hResLe : graphStabIn (outsideStab G) (residualGraphOf labels) ≤ G :=
    graphStab_residual_le_of_selected_le labels hSelLe
  -- Step 5: G ≤ residualGraphOf stab
  have hGLe : G ≤ graphStabIn (outsideStab G) (residualGraphOf labels) := by
    intro g hgG
    refine ⟨le_outsideStab G hgG, ?_, ?_⟩
    · -- g preserves residualGraphOf labels pairwise (multi-pair version of W7 lower bound).
      intro r hr
      cases hr with
      | inl hsel =>
        obtain ⟨α, hα, hrα⟩ := hsel
        left
        exact ⟨α, hα, α.source_invariant r.1 hrα.1 g hgG, by
          rw [hrα.2, α.equivariant g hgG r.1 hrα.1]⟩
      | inr hzero =>
        obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
        right
        refine ⟨?_, ?_, ?_⟩
        · intro hFg
          apply hxC
          have hginv : g⁻¹ ∈ G := G.inv_mem hgG
          have hEq : (r.1.rightAct g).rightAct g⁻¹ = r.1 := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
          rw [← hEq]
          exact fullyFixed_rightAct_mem hFg hginv
        · intro hSelg
          apply hxNotSel
          have hginv : g⁻¹ ∈ G := G.inv_mem hgG
          have hEq : (r.1.rightAct g).rightAct g⁻¹ = r.1 := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
          rw [← hEq]
          obtain ⟨β, hβ, hxg⟩ := hSelg
          exact ⟨β, hβ, β.source_invariant _ hxg g⁻¹ hginv⟩
        · rw [hy_zero]
          exact zero_in_fullyFixed G g hgG
    · -- Same for g⁻¹.
      have hginv : g⁻¹ ∈ G := G.inv_mem hgG
      intro r hr
      cases hr with
      | inl hsel =>
        obtain ⟨α, hα, hrα⟩ := hsel
        left
        exact ⟨α, hα, α.source_invariant r.1 hrα.1 g⁻¹ hginv, by
          rw [hrα.2, α.equivariant g⁻¹ hginv r.1 hrα.1]⟩
      | inr hzero =>
        obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
        right
        refine ⟨?_, ?_, ?_⟩
        · intro hFg
          apply hxC
          have hEq : (r.1.rightAct g⁻¹).rightAct g = r.1 := by
            rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
          rw [← hEq]
          exact fullyFixed_rightAct_mem hFg hgG
        · intro hSelg
          apply hxNotSel
          have hEq : (r.1.rightAct g⁻¹).rightAct g = r.1 := by
            rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
          rw [← hEq]
          obtain ⟨β, hβ, hxg⟩ := hSelg
          exact ⟨β, hβ, β.source_invariant _ hxg g hgG⟩
        · rw [hy_zero]
          exact zero_in_fullyFixed G g⁻¹ hginv
  exact le_antisymm hResLe hGLe

end PermGroupBoolean.FixedPointFree
