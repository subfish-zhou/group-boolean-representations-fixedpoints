/-
# FixedPointFree/Bridge2Helpers.lean — Layer 3 Bridge 2 discharge helpers (W5)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W5
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-layer2-W4.md`)
§5 specified 5 helper lemmas + `residualValue` construction pipeline for
Layer 3 `recoverable_to_fixedPointFreeRepresentable` discharge.

## What this file provides

The 5 helper lemmas (Noi §5) + supporting constructions for eventually
building the piecewise `f : BoolSeq n → BoolSeq n` needed by Bridge 2:

**Constructions**:

- `selectedLabel labels x hSel` — the unique label whose source contains
  `x` (from `sourcePairwiseDisjoint`).
- `selectedValue labels x` — the label value at `x` if selected, else
  `BoolSeq.zero`. Uses `Classical.choose`.

**5 helper lemmas** (all standard cone, 0 sorry):

1. `selected_value_mem_graph` — if `x ∈ selectedSource labels`, then
   `(x, selectedValue x) ∈ selectedGraph labels`.
2. `selected_graph_functional` — `sourcePairwiseDisjoint labels` ⇒
   `selectedGraph labels` is functional (unique target per source).
3. `residual_graph_is_graph_of_residualValue_on_C` — `residualGraphOf labels`
   on outside `C = (fullyFixed G)ᶜ` is exactly the graph of `residualValue`
   restricted to `C`.
4. `selected_targets_outside_F` — targets of selected pairs avoid `F_G`
   (from `ActiveFixedPointFreeLabel.active`).
5. `zero_background_targets_in_F` — `BoolSeq.zero ∈ fullyFixed G`.

Plus supporting helpers:

- `pairSourcesDisjoint` — concrete predicate for `FiniteStabilizerCert`
  future pin per Noi §4.

## Layer 3 pipeline (post-W5)

Bridge 2 (`recoverable_to_fixedPointFreeRepresentable`) needs one more piece — a
**tail on `fullyFixed G`** — before it can be fully discharged. That is
external (paper-side obligation, expose as `TailSpec G` in later slice).
Once tail is available, the pipeline is:

```
f x := if x ∈ fullyFixed G then tail x
       else residualValue labels x
```

with Sym f = G proved from tail-side stabilizer + residual-side stabilizer
+ this file's helpers. FixedPointFree proved from tail-FixedPointFree + label-FixedPointFree + zero ≠ x
(x ∉ F_G ⇒ x ≠ BoolSeq.zero since BoolSeq.zero ∈ F_G).
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Cert

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Section S — `selectedLabel` + `selectedValue` (unique-label extraction) -/

/-- **Helper 5** (`zero_background_targets_in_F`): the zero Boolean sequence
`BoolSeq.zero = fun _ => false` is always in `fullyFixed G`. -/
theorem zero_in_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro σ _
  funext i
  simp [BoolSeq.rightAct, BoolSeq.zero]

/-- Given `sourcePairwiseDisjoint labels` and `x ∈ selectedSource labels`,
extract *the* unique label whose source contains `x`.

Uses `Classical.choose` on the underlying `∃`. Uniqueness is not stated
here (only existence is used); when uniqueness is needed downstream, use
`sourcePairwiseDisjoint` directly. -/
noncomputable def selectedLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {x : BoolSeq n} (hSel : x ∈ selectedSource labels) :
    ActiveFixedPointFreeLabel G :=
  Classical.choose hSel

/-- `selectedLabel` is one of the input labels. -/
theorem selectedLabel_mem {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {x : BoolSeq n} (hSel : x ∈ selectedSource labels) :
    selectedLabel labels hSel ∈ labels := by
  unfold selectedLabel
  exact (Classical.choose_spec hSel).1

/-- `x` is in the source of `selectedLabel`. -/
theorem selectedLabel_source_mem {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {x : BoolSeq n} (hSel : x ∈ selectedSource labels) :
    x ∈ (selectedLabel labels hSel).source := by
  unfold selectedLabel
  exact (Classical.choose_spec hSel).2

/-- The value of the residual map at `x`: label value if selected, else zero. -/
noncomputable def residualValue {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) (x : BoolSeq n) : BoolSeq n :=
  open Classical in
  if hSel : x ∈ selectedSource labels then
    (selectedLabel labels hSel).label x
  else
    BoolSeq.zero

/-! ## Section H — 5 helper lemmas (Noi §5) -/

/-- **Helper 1** (`selected_value_mem_graph`): if `x ∈ selectedSource labels`,
then `(x, residualValue labels x) ∈ selectedGraph labels`. -/
theorem selected_value_mem_graph
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {x : BoolSeq n} (hSel : x ∈ selectedSource labels) :
    (x, residualValue labels x) ∈ selectedGraph labels := by
  refine ⟨selectedLabel labels hSel, selectedLabel_mem labels hSel, ?_, ?_⟩
  · -- (x, residualValue labels x).1 ∈ (selectedLabel labels hSel).source
    exact selectedLabel_source_mem labels hSel
  · -- (x, residualValue labels x).2 = (selectedLabel labels hSel).label (x, residualValue labels x).1
    -- Both projections reduce definitionally to x resp. residualValue labels x.
    show residualValue labels x = (selectedLabel labels hSel).label x
    unfold residualValue
    rw [dif_pos hSel]

/-- **Helper 2** (`selected_graph_functional`): under `sourcePairwiseDisjoint`,
the selected graph is functional — for each `x ∈ selectedSource`, the target
is uniquely determined. Formally: if `(x, y₁) ∈ selectedGraph labels` and
`(x, y₂) ∈ selectedGraph labels`, then `y₁ = y₂`. -/
theorem selected_graph_functional
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hDisj : sourcePairwiseDisjoint labels)
    {x y₁ y₂ : BoolSeq n}
    (h₁ : (x, y₁) ∈ selectedGraph labels)
    (h₂ : (x, y₂) ∈ selectedGraph labels) :
    y₁ = y₂ := by
  obtain ⟨α, hαL, hxα, hy₁⟩ := h₁
  obtain ⟨β, hβL, hxβ, hy₂⟩ := h₂
  -- After `obtain`, hxα : (x, y₁).1 ∈ α.source, hy₁ : (x, y₁).2 = α.label (x, y₁).1
  -- Reduce projections definitionally (Prod.fst/snd reduce on constructors).
  change x ∈ α.source at hxα
  change y₁ = α.label x at hy₁
  change x ∈ β.source at hxβ
  change y₂ = β.label x at hy₂
  by_cases hαβ : α = β
  · subst hαβ
    rw [hy₁, hy₂]
  · exfalso
    have hdisj : Disjoint α.source β.source := hDisj α hαL β hβL hαβ
    exact (Set.disjoint_iff.mp hdisj) ⟨hxα, hxβ⟩

/-- **Helper 3** (`residual_graph_is_graph_of_residualValue_on_C`):
`residualGraphOf labels` restricted to outside `C = (fullyFixed G)ᶜ` is
exactly the graph of `residualValue labels`.

Forward direction: `(x, y) ∈ residualGraphOf labels ∧ x ∉ F_G ⇒ y = residualValue labels x`.

Uses helper 2 for the selected case. -/
theorem residual_graph_forward
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hDisj : sourcePairwiseDisjoint labels)
    {x y : BoolSeq n}
    (hxy : (x, y) ∈ residualGraphOf labels)
    (hxC : x ∉ fullyFixed G) :
    y = residualValue labels x := by
  cases hxy with
  | inl hsel =>
    -- (x, y) ∈ selectedGraph: use helper 2 vs (x, residualValue x)
    have hSelSrc : x ∈ selectedSource labels := by
      obtain ⟨α, hαL, hxα, _⟩ := hsel
      exact ⟨α, hαL, hxα⟩
    have hy' := selected_value_mem_graph labels hSelSrc
    exact selected_graph_functional hDisj hsel hy'
  | inr hzero =>
    -- (x, y) ∈ zeroBackground: y = BoolSeq.zero, and x ∉ selectedSource ⇒ residualValue = zero
    obtain ⟨_hxC', hxNotSel, hy_zero⟩ := hzero
    -- After destructuring: hy_zero : (x, y).2 = BoolSeq.zero (reduces to y = ...)
    change y = BoolSeq.zero at hy_zero
    change x ∉ selectedSource labels at hxNotSel
    rw [hy_zero]
    unfold residualValue
    rw [dif_neg hxNotSel]

/-- Backward direction of helper 3: if `x ∉ F_G`, then
`(x, residualValue labels x) ∈ residualGraphOf labels`. -/
theorem residual_graph_backward
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {x : BoolSeq n} (hxC : x ∉ fullyFixed G) :
    (x, residualValue labels x) ∈ residualGraphOf labels := by
  by_cases hSel : x ∈ selectedSource labels
  · left
    exact selected_value_mem_graph labels hSel
  · right
    refine ⟨hxC, hSel, ?_⟩
    -- goal: (x, residualValue labels x).2 = BoolSeq.zero
    show residualValue labels x = BoolSeq.zero
    unfold residualValue
    rw [dif_neg hSel]

/-- **Helper 4** (`selected_targets_outside_F`): if `(x, y) ∈ selectedGraph labels`,
then `y ∉ fullyFixed G` (targets of selected pairs are outside `F_G`).

Uses `ActiveFixedPointFreeLabel.active` field which (by W4 `∀`-form) says every point
of the source orbit has target outside `F_G`. The `∀`-form applies to the
transitive orbit generated by `ActiveFixedPointFreeLabel.source`, but the field only
asserts existence of one outside point + equivariance implies all points
outside. In `ActiveFixedPointFreeLabel` (Definitions.lean §2) the `active` field is
`∃ x ∈ source, label x ∉ fullyFixed G`. So this helper needs the extra step
of propagating via `equivariant + source_transitive + source_invariant` to
show every `x ∈ source` has `label x ∉ F_G`.

For W5 we prove the ∀-propagation lemma. -/
theorem activeFixedPointFreeLabel_target_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G)
    {x : BoolSeq n} (hxα : x ∈ α.source) :
    α.label x ∉ fullyFixed G := by
  intro hLxF
  obtain ⟨x₀, hx₀α, hLx₀outside⟩ := α.active
  -- Get σ : G with x = x₀.rightAct σ (transitivity).
  obtain ⟨σ, hσeq⟩ := α.source_transitive x₀ hx₀α x hxα
  -- label x = label (x₀.rightAct σ) = (label x₀).rightAct σ.
  have hlab : α.label x = (α.label x₀).rightAct (σ : Equiv.Perm (Fin n)) := by
    rw [hσeq]
    exact α.equivariant σ σ.property x₀ hx₀α
  -- If α.label x ∈ F_G, then (label x).rightAct σ⁻¹ = label x, but
  -- also = label x₀ via inverting. So label x₀ ∈ F_G, contradicting hLx₀outside.
  apply hLx₀outside
  intro τ hτG
  -- Need: (α.label x₀).rightAct τ = α.label x₀.
  -- From hlab: α.label x₀ = (α.label x).rightAct σ⁻¹  (undo σ).
  have hlx₀ : α.label x₀
              = (α.label x).rightAct (σ : Equiv.Perm (Fin n))⁻¹ := by
    have h := congrArg (fun w => w.rightAct (σ : Equiv.Perm (Fin n))⁻¹) hlab
    simp only [← BoolSeq.rightAct_mul] at h
    have hcancel : (σ : Equiv.Perm (Fin n)) * (σ : Equiv.Perm (Fin n))⁻¹ = 1 :=
      mul_inv_cancel _
    rw [hcancel, BoolSeq.rightAct_one_perm] at h
    exact h.symm
  rw [hlx₀]
  -- Now goal: ((α.label x).rightAct σ⁻¹).rightAct τ = (α.label x).rightAct σ⁻¹.
  -- Use hLxF : α.label x ∈ F_G, so (α.label x).rightAct ρ = α.label x for any ρ ∈ G.
  -- Take ρ = σ⁻¹ * τ * σ ∈ G.
  have hρG : (σ : Equiv.Perm (Fin n))⁻¹ * τ * (σ : Equiv.Perm (Fin n)) ∈ G :=
    G.mul_mem (G.mul_mem (G.inv_mem σ.property) hτG) σ.property
  have hstab := hLxF _ hρG
  -- hstab : (α.label x).rightAct (σ⁻¹ * τ * σ) = α.label x.
  -- Compute LHS: ((α.label x).rightAct σ⁻¹).rightAct τ
  --           = (α.label x).rightAct (σ⁻¹ * τ)  (rightAct_mul reversed)
  -- Compare with (α.label x).rightAct σ⁻¹.
  -- Approach: apply rightAct σ⁻¹ to both sides of hstab.
  have hApp := congrArg (fun w => w.rightAct (σ : Equiv.Perm (Fin n))⁻¹) hstab
  -- hApp : ((α.label x).rightAct (σ⁻¹ * τ * σ)).rightAct σ⁻¹ = (α.label x).rightAct σ⁻¹
  simp only at hApp
  -- Rewrite LHS via rightAct_mul.
  have hLHS : ((α.label x).rightAct
              ((σ : Equiv.Perm (Fin n))⁻¹ * τ * (σ : Equiv.Perm (Fin n)))).rightAct
              (σ : Equiv.Perm (Fin n))⁻¹
              = (α.label x).rightAct
                ((σ : Equiv.Perm (Fin n))⁻¹ * τ * (σ : Equiv.Perm (Fin n)) *
                 (σ : Equiv.Perm (Fin n))⁻¹) := by
    rw [← BoolSeq.rightAct_mul]
  rw [hLHS] at hApp
  have hgrp : (σ : Equiv.Perm (Fin n))⁻¹ * τ * (σ : Equiv.Perm (Fin n)) *
              (σ : Equiv.Perm (Fin n))⁻¹
              = (σ : Equiv.Perm (Fin n))⁻¹ * τ := by
    rw [mul_assoc, mul_inv_cancel, mul_one]
  rw [hgrp] at hApp
  -- hApp : (α.label x).rightAct (σ⁻¹ * τ) = (α.label x).rightAct σ⁻¹
  -- goal:  ((α.label x).rightAct σ⁻¹).rightAct τ = (α.label x).rightAct σ⁻¹
  -- LHS of goal = (α.label x).rightAct (σ⁻¹ * τ)  by rightAct_mul, = hApp LHS.
  rw [← BoolSeq.rightAct_mul]
  exact hApp

/-- **Helper 4** (`selected_targets_outside_F`): targets of the selected
graph avoid `F_G`. -/
theorem selected_targets_outside_F
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    {p : BoolSeq n × BoolSeq n}
    (h : p ∈ selectedGraph labels) :
    p.2 ∉ fullyFixed G := by
  obtain ⟨α, _hαL, hxα, hy⟩ := h
  rw [hy]
  exact activeFixedPointFreeLabel_target_outside α hxα

/-! ## Section P — `sourceOrbitOfPair` and `pairSourcesDisjoint`

(W8 note: these two defs are now in `Cert.lean` §OP-multi so
`FiniteStabilizerCert.sourcePairwiseDisjoint_pairs` can reference them
concretely. Kept here only as a doc-pointer comment.) -/

/-! ## Section E — generic residual-exact helper (W6a, per Noi §2 option 2)

Noi §2 decision: instead of adding `residualGraphStab_exact` to every
certificate structure, prove a **generic** helper transporting selected-graph
stabilizer exactness to residual-graph stabilizer exactness. The route is
target-outside definability:

```
selectedGraph = {p ∈ residualGraphOf | p.2 ∉ fullyFixed G}
```

Once selectedGraph is definable inside residualGraphOf as a first-order
predicate on the target, any permutation preserving `fullyFixed G` pointwise
(i.e., in `outsideStab G`) and preserving residualGraphOf pairwise must
preserve selectedGraph pairwise, closing the transport. -/

/-- Boolean `zero` is not in `α.source` for any active FixedPointFree label `α`
(since `zero ∈ fullyFixed G` but `α.source ⊆ (fullyFixed G)ᶜ`). -/
theorem zero_not_in_source
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G) :
    (BoolSeq.zero : BoolSeq n) ∉ α.source := by
  intro h
  have hZeroOut : (BoolSeq.zero : BoolSeq n) ∈ (fullyFixed G)ᶜ :=
    α.source_outside h
  exact hZeroOut (zero_in_fullyFixed G)

/-- Boolean `zero` is not in `selectedSource labels` for any label family. -/
theorem zero_not_in_selectedSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) :
    (BoolSeq.zero : BoolSeq n) ∉ selectedSource labels := by
  intro ⟨α, _, h⟩
  exact zero_not_in_source α h

/-- **Selected-graph target-outside definability** (Noi §2 key lemma).

`selectedGraph labels = { p ∈ residualGraphOf labels | p.2 ∉ fullyFixed G }`.

Forward: selected edges have targets outside `F_G` (helper 4).
Backward: residual edges with target outside `F_G` are not zero-background
(zero ∈ `F_G`), hence must be selected. -/
theorem selectedGraph_eq_residual_target_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) :
    selectedGraph labels =
      { p : BoolSeq n × BoolSeq n |
          p ∈ residualGraphOf labels ∧ p.2 ∉ fullyFixed G } := by
  ext p
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · exact Or.inl hp
    · exact selected_targets_outside_F hp
  · rintro ⟨hpRes, hpOut⟩
    cases hpRes with
    | inl hsel => exact hsel
    | inr hzero =>
      exfalso
      obtain ⟨_, _, hy_zero⟩ := hzero
      -- p.2 = BoolSeq.zero, but p.2 ∉ fullyFixed G, contradicting zero ∈ F_G.
      rw [hy_zero] at hpOut
      exact hpOut (zero_in_fullyFixed G)

/-! ## Section F — `finalPiecewise` construction (W6b prep) -/

/-- The final piecewise function used by Bridge 2:

```
finalPiecewise tail labels y =
  if y ∈ fullyFixed G then tail y
  else residualValue labels y
```

Parameterized by a generic `tail0 : BoolSeq n → BoolSeq n` so it can be
referenced inside `TailSpec` structure fields (which need to talk about
the extension of their own `tail` field). -/
noncomputable def finalPiecewise (tail0 : BoolSeq n → BoolSeq n)
    {G : Subgroup (Equiv.Perm (Fin n))} (labels : List (ActiveFixedPointFreeLabel G))
    (y : BoolSeq n) : BoolSeq n :=
  open Classical in
  if _hyF : y ∈ fullyFixed G then tail0 y else residualValue labels y

@[simp] theorem finalPiecewise_of_fixed
    (tail0 : BoolSeq n → BoolSeq n)
    {G : Subgroup (Equiv.Perm (Fin n))} (labels : List (ActiveFixedPointFreeLabel G))
    {y : BoolSeq n} (hyF : y ∈ fullyFixed G) :
    finalPiecewise tail0 labels y = tail0 y := by
  unfold finalPiecewise
  open Classical in rw [dif_pos hyF]

@[simp] theorem finalPiecewise_of_outside
    (tail0 : BoolSeq n → BoolSeq n)
    {G : Subgroup (Equiv.Perm (Fin n))} (labels : List (ActiveFixedPointFreeLabel G))
    {y : BoolSeq n} (hyC : y ∉ fullyFixed G) :
    finalPiecewise tail0 labels y = residualValue labels y := by
  unfold finalPiecewise
  open Classical in rw [dif_neg hyC]

/-- **Residual → selected preservation** for `σ ∈ outsideStab G`.

If `σ` fixes every point of `fullyFixed G` pointwise and preserves
`residualGraphOf labels` pairwise, then it preserves `selectedGraph labels`
pairwise. Proof: rewrite selected as the target-outside subset of residual;
`σ ∈ outsideStab G` preserves `fullyFixed G` setwise (since it fixes
pointwise), so the target-outside predicate is `σ`-invariant. -/
theorem preservesPairwise_selected_of_residual
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (hRes : preservesPairwise (residualGraphOf labels) σ) :
    preservesPairwise (selectedGraph labels) σ := by
  intro p hp
  -- p ∈ selectedGraph ⇔ p ∈ residualGraphOf ∧ p.2 ∉ F_G  (by selectedGraph_eq_...)
  have hpRes : p ∈ residualGraphOf labels := Or.inl hp
  have hpOut : p.2 ∉ fullyFixed G := selected_targets_outside_F hp
  -- σ preserves residualGraphOf ⇒ (p.1^σ, p.2^σ) ∈ residualGraphOf
  have hRes' : (p.1.rightAct σ, p.2.rightAct σ) ∈ residualGraphOf labels :=
    hRes p hpRes
  -- σ ∈ outsideStab G ⇒ σ preserves fullyFixed G under rightAct.
  -- I.e., y ∈ F_G iff y.rightAct σ ∈ F_G. Show p.2.rightAct σ ∉ F_G.
  have hOutσ : (p.2.rightAct σ) ∉ fullyFixed G := by
    intro hFσ
    apply hpOut
    -- Goal: p.2 ∈ F_G. From (p.2^σ) ∈ F_G, apply σ⁻¹.
    -- (p.2^σ)^σ⁻¹ = p.2 (rightAct_mul + inv_cancel).
    -- Show p.2 = (p.2^σ)^σ⁻¹ ∈ F_G by applying G-invariance argument.
    -- fullyFixed G is closed under rightAct by any perm σ satisfying σ⁻¹∈outsideStab G.
    -- Here we use σ⁻¹ ∈ outsideStab G (since outsideStab is a subgroup) which fixes F_G pointwise.
    have hinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    -- Actually: F_G is defined by ∀ g ∈ G, rightAct = fixed. Membership of p.2 follows via:
    -- z := p.2^σ ∈ F_G, and z.rightAct σ⁻¹ = p.2 (undo σ). Then p.2 needs to satisfy:
    -- ∀ g ∈ G, p.2.rightAct g = p.2. From hFσ we have ∀ g ∈ G, (p.2^σ)^g = p.2^σ.
    -- Then p.2.rightAct g = (p.2^σ^σ⁻¹).rightAct g. Not directly reducible.
    -- Simpler: use hinvU which says σ⁻¹ fixes every point of F_G pointwise.
    -- So (p.2^σ).rightAct σ⁻¹ = p.2^σ  (via hinvU on p.2^σ ∈ F_G).
    have hstab : (p.2.rightAct σ).rightAct σ⁻¹ = p.2.rightAct σ :=
      hinvU (p.2.rightAct σ) hFσ
    -- LHS reduces to p.2 via rightAct_mul + mul_inv_cancel + rightAct_one_perm.
    have hLHS : (p.2.rightAct σ).rightAct σ⁻¹ = p.2 := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    -- So p.2 = p.2.rightAct σ, and p.2.rightAct σ ∈ F_G. Hence p.2 ∈ F_G.
    have hp2eq : p.2 = p.2.rightAct σ := hLHS.symm.trans hstab
    rw [hp2eq]
    exact hFσ
  -- Now (p.1^σ, p.2^σ) ∈ residualGraphOf with target outside F_G,
  -- so by selectedGraph_eq_..., it is in selectedGraph.
  rw [selectedGraph_eq_residual_target_outside]
  exact ⟨hRes', hOutσ⟩

/-- **Generic residual-exact helper** (Noi §2 option 2, W6a):

If the *selected-graph* stabilizer inside `outsideStab G` equals `G`, then
so does the *residual-graph* stabilizer.

Proof: `G ≤ residualStab` from equivariance (labels G-equivariant + zero
G-invariant); `residualStab ≤ selectedStab` (both inside `outsideStab G`) via
`preservesPairwise_selected_of_residual`; `selectedStab ≤ G` by hypothesis.

Note: currently phrased with the direction `selected → residual`. Callers
(HomPairCert, FiniteStabilizerCert) supply selected-exactness; this helper
generalizes to residual-exactness which matches `RecoverableActiveBaseSelection`. -/
theorem graphStab_residual_le_of_selected_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (hSelLe : graphStabIn (outsideStab G) (selectedGraph labels) ≤ G) :
    graphStabIn (outsideStab G) (residualGraphOf labels) ≤ G := by
  intro σ ⟨hσU, hσRes, hσResInv⟩
  apply hSelLe
  refine ⟨hσU, ?_, ?_⟩
  · exact preservesPairwise_selected_of_residual labels hσU hσRes
  · have hinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    exact preservesPairwise_selected_of_residual labels hinvU hσResInv

/-! ## Section GL — generic G ≤ residualGraphOf stabilizer lower bound (W9 factor)

Common pattern extracted from W7/W8 discharges (per noi §6.2): the lower
bound `G ≤ graphStabIn (outsideStab G) (residualGraphOf labels)` holds
for any label family, provided the labels are `G`-invariant and
`G`-equivariant (inherited from `ActiveFixedPointFreeLabel.source_invariant` and
`ActiveFixedPointFreeLabel.equivariant`). This bypasses zero G-stability via
`zero_in_fullyFixed`. -/

/-- Helper: if `y ∉ F_G` and `g ∈ G`, then `y.rightAct g ∉ F_G` too.
Follows from `F_G` being `G`-invariant. -/
private theorem outside_rightAct_of_G
    {G : Subgroup (Equiv.Perm (Fin n))}
    {y : BoolSeq n} (hyC : y ∉ fullyFixed G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    y.rightAct g ∉ fullyFixed G := by
  intro hFg
  apply hyC
  -- Show y ∈ F_G directly: for any τ ∈ G, y.rightAct τ = y.
  intro τ hτ
  -- y.rightAct τ = ((y.rightAct g).rightAct g⁻¹).rightAct τ  (undo g)
  --              = (y.rightAct g).rightAct (g⁻¹ * τ)          (via rightAct_mul)
  -- Since y.rightAct g ∈ F_G and g⁻¹ * τ ∈ G, RHS = y.rightAct g.
  -- Also y.rightAct g = (y.rightAct g).rightAct 1 = ((y.rightAct g).rightAct g⁻¹) * g
  -- rewrite (y.rightAct g).rightAct g⁻¹ = y in target using rightAct_mul + mul_inv_cancel.
  have hginv : g⁻¹ ∈ G := G.inv_mem hg
  have hgτG : g⁻¹ * τ ∈ G := G.mul_mem hginv hτ
  -- LHS y.rightAct τ; goal from `apply hyC` after `intro τ hτ`.
  have h1 : (y.rightAct g).rightAct (g⁻¹ * τ) = y.rightAct g := hFg _ hgτG
  -- (y^g)^(g⁻¹ * τ) = y^(g * (g⁻¹ * τ)) = y^((g * g⁻¹) * τ) = y^(1 * τ) = y^τ.
  have h2 : (y.rightAct g).rightAct (g⁻¹ * τ) = y.rightAct τ := by
    rw [← BoolSeq.rightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  -- (y^g)^(g⁻¹) = y^(g * g⁻¹) = y^1 = y.
  have h3 : (y.rightAct g).rightAct g⁻¹ = y := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  -- (y^g)^g⁻¹ = y^g  from hFg at g⁻¹.
  have h4 : (y.rightAct g).rightAct g⁻¹ = y.rightAct g := hFg g⁻¹ hginv
  -- Combining h3 (LHS = y) and h4 (LHS = y^g): y = y^g.
  have hy_eq_yg : y = y.rightAct g := h3.symm.trans h4
  -- Combining h1 = h2: y^τ = y^g. So y^τ = y^g = y (via hy_eq_yg reversed).
  have : y.rightAct τ = y := by
    rw [h2.symm.trans h1, ← hy_eq_yg]
  exact this

/-- **`subgroup_le_residualGraphStab_of_labels`** (W9 generic lower bound).

For any label family whose labels are `G`-equivariant on invariant sources,
`G ≤ graphStabIn (outsideStab G) (residualGraphOf labels)`.

Proof: for `g ∈ G`, `g ∈ outsideStab G` (via `le_outsideStab`); `g` and
`g⁻¹` preserve residual pairwise via case-split (selected uses
`ActiveFixedPointFreeLabel.source_invariant` + `equivariant`; zero uses zero-stability
under `G`). -/
theorem subgroup_le_residualGraphStab_of_labels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) :
    G ≤ graphStabIn (outsideStab G) (residualGraphOf labels) := by
  intro g hgG
  refine ⟨le_outsideStab G hgG, ?_, ?_⟩
  · -- g preserves residualGraphOf labels pairwise.
    intro p hp
    cases hp with
    | inl hsel =>
      obtain ⟨α, hαL, hxα, hy⟩ := hsel
      left
      exact ⟨α, hαL, α.source_invariant p.1 hxα g hgG, by
        rw [hy, α.equivariant g hgG p.1 hxα]⟩
    | inr hzero =>
      obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
      right
      refine ⟨?_, ?_, ?_⟩
      · exact outside_rightAct_of_G hxC hgG
      · intro hSelg
        apply hxNotSel
        have hginv : g⁻¹ ∈ G := G.inv_mem hgG
        have hEq : (p.1.rightAct g).rightAct g⁻¹ = p.1 := by
          rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        obtain ⟨β, hβ, hxg⟩ := hSelg
        exact ⟨β, hβ, β.source_invariant _ hxg g⁻¹ hginv⟩
      · rw [hy_zero]
        exact zero_in_fullyFixed G g hgG
  · -- g⁻¹ same argument.
    have hginv : g⁻¹ ∈ G := G.inv_mem hgG
    intro p hp
    cases hp with
    | inl hsel =>
      obtain ⟨α, hαL, hxα, hy⟩ := hsel
      left
      exact ⟨α, hαL, α.source_invariant p.1 hxα g⁻¹ hginv, by
        rw [hy, α.equivariant g⁻¹ hginv p.1 hxα]⟩
    | inr hzero =>
      obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
      right
      refine ⟨?_, ?_, ?_⟩
      · exact outside_rightAct_of_G hxC hginv
      · intro hSelg
        apply hxNotSel
        have hEq : (p.1.rightAct g⁻¹).rightAct g = p.1 := by
          rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
        rw [← hEq]
        obtain ⟨β, hβ, hxg⟩ := hSelg
        exact ⟨β, hβ, β.source_invariant _ hxg g hgG⟩
      · rw [hy_zero]
        exact zero_in_fullyFixed G g⁻¹ hginv

/-- **`graphStab_residual_eq_G_of_selected_le`** (W9 packaging).

Combines `graphStab_residual_le_of_selected_le` (upper bound) with
`subgroup_le_residualGraphStab_of_labels` (lower bound) to conclude
residual stabilizer equals `G`. -/
theorem graphStab_residual_eq_G_of_selected_le
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (hSelLe : graphStabIn (outsideStab G) (selectedGraph labels) ≤ G) :
    graphStabIn (outsideStab G) (residualGraphOf labels) = G :=
  le_antisymm
    (graphStab_residual_le_of_selected_le labels hSelLe)
    (subgroup_le_residualGraphStab_of_labels labels)

end PermGroupBoolean.FixedPointFree
