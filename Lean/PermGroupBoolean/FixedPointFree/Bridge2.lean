/-
# FixedPointFree/Bridge2.lean — Layer 3 W6b: main Bridge 2 discharge

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W6b
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-W6a.md`) §3
specified the W6b proof order: build `finalPiecewise` from `TailSpec` +
`RecoverableActiveBaseSelection`, prove `Sym = G`, prove FixedPointFree, package as
`FixedPointFreeRepresentable`.

## What this file provides

- **`recoverable_to_fixedPointFreeRepresentable_from_tailSpec`** — the main theorem:
  given a `TailSpec G` and a `RecoverableActiveBaseSelection G` witness,
  produce a `FixedPointFreeRepresentable G` witness by piecewise construction.

Uses `TailSpec.sym_forces_outsideStab` (W6b strengthened rigidity) to
avoid the W6a circularity noi §1 flagged.

## Proof structure (per Noi §3 W6b guide)

Given `T : TailSpec G` and `h : RecoverableActiveBaseSelection G`:

1. Unpack `h` → `⟨labels, hNonempty, hDisj, hExact⟩`.
2. Define `f := finalPiecewise T.tail labels`.
3. Prove `f` is FixedPointFree (3 cases — Section FP in Bridge2Helpers).
4. Prove `Sym f = G`:
   - `G ≤ Sym f` (Section GE): tail equivariance + label equivariance +
     zero G-stability (Case 1/2/3 by F_G / selected / neither).
   - `Sym f ≤ G` (Section SU): `T.sym_forces_outsideStab` → σ ∈ outsideStab G;
     then σ preserves residualGraphOf labels pairwise (both σ and σ⁻¹);
     then σ ∈ graphStabIn (outsideStab G) (residualGraphOf labels) = G by
     `hExact`.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Bridge2Helpers
import PermGroupBoolean.FixedPointFree.TailSpec

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Section GA — G-action helpers on fullyFixed / selectedSource -/

/-- `fullyFixed G` is `G`-invariant under `rightAct`: `y ∈ F_G ⇒ y^g ∈ F_G`
for `g ∈ G`. -/
theorem fullyFixed_rightAct_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {y : BoolSeq n} (hyF : y ∈ fullyFixed G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    y.rightAct g ∈ fullyFixed G := by
  intro τ hτG
  -- (y^g)^τ = y^(g * τ) via rightAct_mul.
  -- Also y ∈ F_G, so y^(g * τ) = y. Similarly y^g = y.
  -- Actually y^g might not equal y; F_G defined as ∀ σ ∈ G, y^σ = y.
  -- So y^g = y and y^(gτ) = y. Both give y^g under our rewrite.
  have hyg : y.rightAct g = y := hyF g hg
  have hygτG : g * τ ∈ G := G.mul_mem hg hτG
  have hygτ : y.rightAct (g * τ) = y := hyF (g * τ) hygτG
  -- goal: (y^g)^τ = y^g. Compute (y^g)^τ = y^(g*τ) = y = y^g.
  rw [← BoolSeq.rightAct_mul, hygτ, hyg]

/-- `outsideStab G` preserves `(fullyFixed G)ᶜ` setwise. That is, `y ∉ F_G`
implies `y^σ ∉ F_G` for `σ ∈ outsideStab G`. -/
theorem outsideStab_preserves_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    {y : BoolSeq n} (hyC : y ∉ fullyFixed G) :
    y.rightAct σ ∉ fullyFixed G := by
  intro hFσ
  apply hyC
  -- (y^σ) ∈ F_G, σ⁻¹ ∈ outsideStab G, so (y^σ)^σ⁻¹ = y^σ, and LHS = y.
  have hinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
  have hstab : (y.rightAct σ).rightAct σ⁻¹ = y.rightAct σ :=
    hinvU (y.rightAct σ) hFσ
  have hLHS : (y.rightAct σ).rightAct σ⁻¹ = y := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have hyeq : y = y.rightAct σ := hLHS.symm.trans hstab
  rw [hyeq]
  exact hFσ

/-- Selected-source is `G`-invariant under rightAct (each label source is). -/
theorem selectedSource_rightAct_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    {x : BoolSeq n} (hx : x ∈ selectedSource labels)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    x.rightAct g ∈ selectedSource labels := by
  obtain ⟨α, hαL, hxα⟩ := hx
  refine ⟨α, hαL, ?_⟩
  exact α.source_invariant x hxα g hg

/-- Conversely: `x.rightAct g ∈ selectedSource labels ⇒ x ∈ selectedSource labels`. -/
theorem selectedSource_rightAct_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (x : BoolSeq n) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    x.rightAct g ∈ selectedSource labels ↔ x ∈ selectedSource labels := by
  constructor
  · intro h
    have hginv : g⁻¹ ∈ G := G.inv_mem hg
    have h2 : (x.rightAct g).rightAct g⁻¹ ∈ selectedSource labels :=
      selectedSource_rightAct_mem h hginv
    have hLHS : (x.rightAct g).rightAct g⁻¹ = x := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    rw [hLHS] at h2
    exact h2
  · intro hx
    exact selectedSource_rightAct_mem hx hg

/-! ## Section FP — the FixedPointFree theorem (Step 7) -/

/-- **FixedPointFree for `finalPiecewise`**: given a `TailSpec G` and a label family,
the piecewise function `finalPiecewise T.tail labels` has no fixed points.

3-case split:
- `x ∈ F_G`: `T.fixedPointFree_on_fixed`.
- `x ∉ F_G` and selected: `selectedLabel.label`'s FixedPointFree (from `ActiveFixedPointFreeLabel.fixedPointFree`).
- `x ∉ F_G` and unselected: `residualValue = zero`; `x ≠ zero` since
  `x ∉ F_G` but `zero ∈ F_G`. -/
theorem finalPiecewise_fixedPointFree
    {G : Subgroup (Equiv.Perm (Fin n))}
    (T : TailSpec G) (labels : List (ActiveFixedPointFreeLabel G))
    (x : BoolSeq n) : finalPiecewise T.tail labels x ≠ x := by
  by_cases hxF : x ∈ fullyFixed G
  · rw [finalPiecewise_of_fixed T.tail labels hxF]
    exact T.fixedPointFree_on_fixed x hxF
  · rw [finalPiecewise_of_outside T.tail labels hxF]
    by_cases hSel : x ∈ selectedSource labels
    · have hres : residualValue labels x = (selectedLabel labels hSel).label x := by
        unfold residualValue
        open Classical in rw [dif_pos hSel]
      rw [hres]
      exact (selectedLabel labels hSel).fixedPointFree x (selectedLabel_source_mem labels hSel)
    · have hres : residualValue labels x = BoolSeq.zero := by
        unfold residualValue
        open Classical in rw [dif_neg hSel]
      rw [hres]
      intro heq
      apply hxF
      rw [← heq]
      exact zero_in_fullyFixed G

/-! ## Section GE — `G ≤ Sym finalPiecewise` (Step 3) -/

/-- **`G`-equivariance of `finalPiecewise`**: for `g ∈ G` and any `y`,
`finalPiecewise T.tail labels (y^g) = (finalPiecewise T.tail labels y)^g`.

Case-split on `y ∈ F_G` / `y ∈ selectedSource` / neither. -/
theorem finalPiecewise_G_equivariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    (T : TailSpec G) (labels : List (ActiveFixedPointFreeLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (y : BoolSeq n) :
    finalPiecewise T.tail labels (y.rightAct g)
      = (finalPiecewise T.tail labels y).rightAct g := by
  by_cases hyF : y ∈ fullyFixed G
  · -- Case 1: y ∈ F_G. Then y^g ∈ F_G by fullyFixed_rightAct_mem.
    have hygF : y.rightAct g ∈ fullyFixed G := fullyFixed_rightAct_mem hyF hg
    rw [finalPiecewise_of_fixed T.tail labels hygF,
        finalPiecewise_of_fixed T.tail labels hyF]
    exact T.G_equivariant_on_fixed ⟨g, hg⟩ y hyF
  · -- y ∉ F_G. Then y^g ∉ F_G by ... hmm, need G-invariance of F_G^c.
    -- fullyFixed_rightAct_mem gives F_G invariance. If y^g ∈ F_G, then
    -- y = (y^g)^g⁻¹ ∈ F_G (via inverse), contradiction.
    have hygC : y.rightAct g ∉ fullyFixed G := by
      intro hFyg
      apply hyF
      have hginv : g⁻¹ ∈ G := G.inv_mem hg
      have hy_eq : (y.rightAct g).rightAct g⁻¹ = y := by
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
      rw [← hy_eq]
      exact fullyFixed_rightAct_mem hFyg hginv
    rw [finalPiecewise_of_outside T.tail labels hygC,
        finalPiecewise_of_outside T.tail labels hyF]
    -- Now goal: residualValue labels (y^g) = (residualValue labels y)^g.
    by_cases hSel : y ∈ selectedSource labels
    · -- Case 2: y selected. Then y^g selected too (by selectedSource_rightAct_mem).
      have hSelYg : y.rightAct g ∈ selectedSource labels :=
        selectedSource_rightAct_mem hSel hg
      -- residualValue reduces to labelValue on both sides.
      have hLHS : residualValue labels (y.rightAct g)
                    = (selectedLabel labels hSelYg).label (y.rightAct g) := by
        unfold residualValue
        open Classical in rw [dif_pos hSelYg]
      have hRHS : residualValue labels y = (selectedLabel labels hSel).label y := by
        unfold residualValue
        open Classical in rw [dif_pos hSel]
      rw [hLHS, hRHS]
      -- Now goal: (selectedLabel labels hSelYg).label (y^g) = ((selectedLabel labels hSel).label y)^g.
      -- The two selectedLabels agree by disjointness: both contain some point.
      -- Actually we need the labels to be the SAME α, then use α.equivariant.
      -- selectedLabel labels hSel is some α with y ∈ α.source, and by source_invariant y^g ∈ α.source.
      -- selectedLabel labels hSelYg is some β with y^g ∈ β.source.
      -- If α ≠ β, both contain y^g, contradicting disjointness. So α = β.
      set α := selectedLabel labels hSel with hα_def
      set β := selectedLabel labels hSelYg with hβ_def
      have hyα : y ∈ α.source := selectedLabel_source_mem labels hSel
      have hygα : y.rightAct g ∈ α.source := α.source_invariant y hyα g hg
      have hygβ : y.rightAct g ∈ β.source := selectedLabel_source_mem labels hSelYg
      have hαL : α ∈ labels := selectedLabel_mem labels hSel
      have hβL : β ∈ labels := selectedLabel_mem labels hSelYg
      have hαβ : α = β := by
        by_contra hne
        have hdisj : Disjoint α.source β.source := hDisj α hαL β hβL hne
        exact (Set.disjoint_iff.mp hdisj) ⟨hygα, hygβ⟩
      rw [← hαβ]
      -- Now goal: α.label (y^g) = (α.label y)^g
      exact α.equivariant g hg y hyα
    · -- Case 3: y not selected. Then y^g not selected (via iff).
      have hSelYg : y.rightAct g ∉ selectedSource labels := by
        intro h
        exact hSel ((selectedSource_rightAct_iff labels y hg).mp h)
      have hLHS : residualValue labels (y.rightAct g) = BoolSeq.zero := by
        unfold residualValue
        open Classical in rw [dif_neg hSelYg]
      have hRHS : residualValue labels y = BoolSeq.zero := by
        unfold residualValue
        open Classical in rw [dif_neg hSel]
      rw [hLHS, hRHS]
      -- goal: BoolSeq.zero = BoolSeq.zero.rightAct g
      -- zero ∈ F_G (zero_in_fullyFixed), so zero.rightAct g = zero.
      have hzeroF : (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := zero_in_fullyFixed G
      have hzeroStab : (BoolSeq.zero : BoolSeq n).rightAct g = BoolSeq.zero :=
        hzeroF g hg
      rw [hzeroStab]

/-! ## Section SU — `Sym finalPiecewise ≤ G` (Steps 4-6) -/

/-- **`Sym finalPiecewise` preserves residualGraphOf labels pairwise** when
`σ ∈ outsideStab G`.

Given `σ ∈ outsideStab G` and `σ ∈ Sym (finalPiecewise T.tail labels)`,
show `σ` preserves `residualGraphOf labels` pairwise. Case-split
`(a, b) ∈ residualGraphOf` on selectedGraph vs zeroBackground. In both,
`a ∉ F_G` and `b = residualValue labels a` (using
`selected_graph_functional` + `hDisj` for the selected case). Then
`f(a^σ) = (f a)^σ = b^σ`; since `a^σ ∉ F_G`, `f(a^σ) = residualValue
labels (a^σ)`; so `(a^σ, b^σ) ∈ residualGraphOf labels` by
`residual_graph_backward`. -/
theorem finalPiecewise_sym_preserves_residual
    {G : Subgroup (Equiv.Perm (Fin n))}
    (T : TailSpec G) (labels : List (ActiveFixedPointFreeLabel G))
    (hDisj : sourcePairwiseDisjoint labels)
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (hσSymF : ∀ y, finalPiecewise T.tail labels (y.rightAct σ)
                    = (finalPiecewise T.tail labels y).rightAct σ) :
    preservesPairwise (residualGraphOf labels) σ := by
  intro p hp
  -- Extract a, b, aoutside, b determined by residualValue.
  have haOutside : p.1 ∉ fullyFixed G := by
    cases hp with
    | inl hsel =>
      obtain ⟨α, _, hxα, _⟩ := hsel
      change p.1 ∈ α.source at hxα
      exact α.source_outside hxα
    | inr hzero =>
      obtain ⟨hxC, _, _⟩ := hzero
      exact hxC
  have hbEq : p.2 = residualValue labels p.1 := by
    cases hp with
    | inl hsel =>
      -- p ∈ selectedGraph. p.1 ∈ selectedSource labels; use functional.
      have hSelSrc : p.1 ∈ selectedSource labels := by
        obtain ⟨α, hαL, hxα, _⟩ := hsel
        exact ⟨α, hαL, hxα⟩
      have hy2 := selected_value_mem_graph labels hSelSrc
      -- hsel : p ∈ selectedGraph labels; hy2 : (p.1, residualValue ...) ∈ selectedGraph labels.
      -- Apply selected_graph_functional.
      exact selected_graph_functional hDisj hsel hy2
    | inr hzero =>
      obtain ⟨_, hxNotSel, hy_zero⟩ := hzero
      change p.2 = BoolSeq.zero at hy_zero
      change p.1 ∉ selectedSource labels at hxNotSel
      rw [hy_zero]
      unfold residualValue
      open Classical in rw [dif_neg hxNotSel]
  -- Now p.2 = residualValue labels p.1 = finalPiecewise (p.1) (since p.1 ∉ F_G).
  have hfp1 : finalPiecewise T.tail labels p.1 = p.2 := by
    rw [finalPiecewise_of_outside T.tail labels haOutside, ← hbEq]
  -- Apply hσSymF at p.1: f(p.1^σ) = (f p.1)^σ = p.2^σ.
  have hσF := hσSymF p.1
  rw [hfp1] at hσF
  -- Now hσF : f(p.1^σ) = p.2^σ.
  -- Also p.1^σ ∉ F_G (by outsideStab_preserves_outside).
  have haσOut : p.1.rightAct σ ∉ fullyFixed G :=
    outsideStab_preserves_outside hσU haOutside
  -- So f(p.1^σ) = residualValue labels (p.1^σ).
  rw [finalPiecewise_of_outside T.tail labels haσOut] at hσF
  -- hσF : residualValue labels (p.1^σ) = p.2^σ.
  -- Use residual_graph_backward: (p.1^σ, residualValue labels (p.1^σ)) ∈ residualGraphOf labels.
  have hbwd := residual_graph_backward labels haσOut
  -- hbwd : (p.1^σ, residualValue labels (p.1^σ)) ∈ residualGraphOf labels.
  -- Rewrite via hσF to get (p.1^σ, p.2^σ) ∈ residualGraphOf labels.
  rw [hσF] at hbwd
  exact hbwd

/-! ## Section BR — main Bridge 2 theorem (W6b final) -/

/-- **Main Bridge 2 theorem** (Layer 3 W6b, 0 sorry).

Given a `TailSpec G` witness and a `RecoverableActiveBaseSelection G`
witness, produce a `FixedPointFreeRepresentable G` witness. -/
theorem recoverable_to_fixedPointFreeRepresentable_from_tailSpec
    {G : Subgroup (Equiv.Perm (Fin n))}
    (T : TailSpec G) (h : RecoverableActiveBaseSelection G) :
    FixedPointFreeRepresentable G := by
  obtain ⟨labels, _hNonempty, hDisj, hExact⟩ := h
  refine ⟨finalPiecewise T.tail labels, ?_, ?_⟩
  · -- Sym (finalPiecewise T.tail labels) = G
    apply le_antisymm
    · -- Sym f ≤ G
      intro σ hσSymF
      -- Step 1: σ ∈ outsideStab G via T.sym_forces_outsideStab.
      have hσU : σ ∈ outsideStab G :=
        T.sym_forces_outsideStab labels hDisj σ hσSymF
      -- Step 2: σ preserves residualGraphOf labels (both σ and σ⁻¹).
      have hResPres : preservesPairwise (residualGraphOf labels) σ :=
        finalPiecewise_sym_preserves_residual T labels hDisj hσU hσSymF
      -- For σ⁻¹: σ⁻¹ ∈ outsideStab G (subgroup), and σ⁻¹ ∈ Sym f (from Sym f subgroup).
      have hinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
      have hσinvSymF : ∀ y, finalPiecewise T.tail labels (y.rightAct σ⁻¹)
                        = (finalPiecewise T.tail labels y).rightAct σ⁻¹ := by
        intro y
        -- Apply hσSymF at y.rightAct σ⁻¹, then use σ⁻¹ * σ = 1.
        have := hσSymF (y.rightAct σ⁻¹)
        -- (y^σ⁻¹)^σ = y^(σ⁻¹ * σ) = y^1 = y.
        rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm] at this
        -- this : finalPiecewise T.tail labels y = (finalPiecewise T.tail labels (y^σ⁻¹))^σ.
        -- Apply σ⁻¹ to both sides.
        have hApp := congrArg (fun w => w.rightAct σ⁻¹) this
        simp only at hApp
        -- hApp : (finalPiecewise T.tail labels y).rightAct σ⁻¹ =
        --        ((finalPiecewise T.tail labels (y^σ⁻¹)).rightAct σ).rightAct σ⁻¹
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
            BoolSeq.rightAct_one_perm] at hApp
        exact hApp.symm
      have hResInvPres : preservesPairwise (residualGraphOf labels) σ⁻¹ :=
        finalPiecewise_sym_preserves_residual T labels hDisj hinvU hσinvSymF
      -- Step 3: σ ∈ graphStabIn (outsideStab G) (residualGraphOf labels) = G.
      have hσIn : σ ∈ graphStabIn (outsideStab G) (residualGraphOf labels) :=
        ⟨hσU, hResPres, hResInvPres⟩
      rw [hExact] at hσIn
      exact hσIn
    · -- G ≤ Sym f
      intro g hg y
      exact finalPiecewise_G_equivariant T labels hDisj hg y
  · exact finalPiecewise_fixedPointFree T labels

end PermGroupBoolean.FixedPointFree
