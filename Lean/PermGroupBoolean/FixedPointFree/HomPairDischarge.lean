/-
# FixedPointFree/HomPairDischarge.lean — Layer 3 W7: discharge homPair_to_recoverable

Author: 八千代 (Yachiyo)
Date: 2026-07-02 W7
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-W6b.md`) §4
specified W7 exact plan:
1. Construct `α : ActiveFixedPointFreeLabel G` from `c : HomPairCert G`
   (source = G-orbit of A, label = B via wellDefined + Classical.choose).
2. Use `labels = [α]`.
3. Prove selected exactness from `c.graphStab_exact` (target = orbitPairGraph).
4. Apply `graphStab_residual_le_of_selected_le` for residual upper bound.
5. Prove lower bound `G ≤ residualGraphOf stab` via equivariance.
6. Package.

## Helpers added

- `orbitPairGraph_mem_iff` (Section OP)
- `homPairLabel` (Section HL) + `homPairLabel_apply_of_witness` simp
- `singleton_sourcePairwiseDisjoint` (Section SP)
- `selectedGraph_singleton_eq_labelGraph` (Section SG)
- `labelGraph_homPairLabel_eq_orbitPairGraph` (Section EQ)
- `homPair_to_recoverable_from_homPair` — main W7 theorem (Section HR)

## Cone effect

Before W7: `homPair_to_recoverable` was axiom in Routing.lean.
After W7: axiom removed; conversion becomes a Lean theorem depending only
on standard cone + `graphStab_residual_le_of_selected_le` (which is in
standard cone). Net effect on fixedPointFree_theorem cone: `homPair_to_recoverable`
axiom removed → 5 axioms total.
-/

import PermGroupBoolean.FixedPointFree.Definitions
import PermGroupBoolean.FixedPointFree.Cert
import PermGroupBoolean.FixedPointFree.Bridge2Helpers
import PermGroupBoolean.FixedPointFree.Bridge2 -- for fullyFixed_rightAct_mem etc

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Section OP — `orbitPairGraph` membership -/

theorem orbitPairGraph_mem_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A B : BoolSeq n)
    (p : BoolSeq n × BoolSeq n) :
    p ∈ orbitPairGraph G A B ↔
      ∃ g : G, p = (A.rightAct (g : Equiv.Perm (Fin n)),
                     B.rightAct (g : Equiv.Perm (Fin n))) :=
  Iff.rfl

/-! ## Section HL — `homPairLabel` construction from `HomPairCert` -/

/-- The source of the `homPairLabel`: the `G`-orbit of `A`. -/
def homPairSource (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) :
    Set (BoolSeq n) :=
  { x | ∃ g : G, x = A.rightAct (g : Equiv.Perm (Fin n)) }

/-- Membership characterization for the `G`-orbit of `A`. -/
theorem homPairSource_mem_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BoolSeq n) (x : BoolSeq n) :
    x ∈ homPairSource G A ↔
      ∃ g : G, x = A.rightAct (g : Equiv.Perm (Fin n)) :=
  Iff.rfl

/-- The `homPairLabel` function: for `x ∈ homPairSource G c.A`, pick any
`g : G` with `x = c.A^g` (Classical.choose on the ∃), then apply `c.B^g`.
Well-definedness (via `c.wellDefined`) is proved separately below. -/
noncomputable def homPairLabel
    {G : Subgroup (Equiv.Perm (Fin n))} (c : HomPairCert G) :
    BoolSeq n → BoolSeq n :=
  fun x =>
    open Classical in
    if h : ∃ g : G, x = c.A.rightAct (g : Equiv.Perm (Fin n)) then
      c.B.rightAct ((Classical.choose h : G) : Equiv.Perm (Fin n))
    else
      BoolSeq.zero

/-- **Simp lemma** (Noi §5): `homPairLabel c (A^g) = B^g` for any `g : G`.

Uses `c.wellDefined` against the Classical.choose witness. -/
theorem homPairLabel_apply_of_witness
    {G : Subgroup (Equiv.Perm (Fin n))} (c : HomPairCert G) (g : G) :
    homPairLabel c (c.A.rightAct (g : Equiv.Perm (Fin n)))
      = c.B.rightAct (g : Equiv.Perm (Fin n)) := by
  unfold homPairLabel
  have hEx : ∃ g' : G, c.A.rightAct (g : Equiv.Perm (Fin n))
                       = c.A.rightAct (g' : Equiv.Perm (Fin n)) :=
    ⟨g, rfl⟩
  open Classical in rw [dif_pos hEx]
  -- Goal: c.B.rightAct (Classical.choose hEx : G) = c.B.rightAct g.
  set gChosen : G := Classical.choose hEx with hgc_def
  have hSpec : c.A.rightAct (g : Equiv.Perm (Fin n))
               = c.A.rightAct (gChosen : Equiv.Perm (Fin n)) :=
    Classical.choose_spec hEx
  exact c.wellDefined gChosen g hSpec.symm

/-! ## Section AF — homPairLabel packaged as ActiveFixedPointFreeLabel -/

/-- Construct an `ActiveFixedPointFreeLabel G` from a `HomPairCert G`. -/
noncomputable def homPairActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))} (c : HomPairCert G) :
    ActiveFixedPointFreeLabel G where
  source := homPairSource G c.A
  label := homPairLabel c
  source_outside := by
    intro x ⟨g, hx⟩ hxF
    -- x = c.A^g ∈ F_G. Want contradiction.
    -- We need c.A ∉ F_G in some sense; actually A's orbit lands in F_G would mean
    -- c.A itself is in F_G (via g⁻¹). Then B^g = A^g by trivial FixedPointFree fails? Actually
    -- we deduce from c.fixedPointFree and c.active: c.A^g ≠ c.B^g and c.B^g ∉ F_G. If c.A^g ∈ F_G,
    -- then... hmm, this needs c.A ∉ F_G somewhere. Actually orbit points are in F_G iff
    -- one is, since F_G is G-invariant. So c.A ∈ F_G ⇔ c.A^g ∈ F_G.
    -- If c.A ∈ F_G, then c.A^g = c.A (fixed). Then c.B^g must equal c.A (if wellDefined?)...
    -- Actually the honest statement is: we need to derive contradiction from x = c.A^g ∈ F_G.
    -- Use c.fixedPointFree and c.active as follows:
    -- If c.A ∈ F_G, we don't immediately get contradiction from c.fixedPointFree. But c.active says
    -- c.B^g ∉ F_G for all g. And wellDefined says the label is a function of A-translates.
    -- If A is fixed by G, then A^g = A for all g, so A only has 1 translate. Then the label
    -- output B^g is well-defined only if all B^g are equal. But c.active says B^g ∉ F_G,
    -- so B has non-trivial orbit, contradicting wellDefined at g and identity (both make
    -- A^g = A but B^g ≠ B^1 possibly). Actually let's just derive: if x = A^g ∈ F_G, then
    -- A^g is fixed by every element of G. Apply c.wellDefined (g, τ*g) for τ ∈ G: A^g = A^(τ*g),
    -- so B^g = B^(τ*g), meaning B^g is fixed by τ. So B^g ∈ F_G, contradicting c.active g.
    exfalso
    have hBinFG : c.B.rightAct (g : Equiv.Perm (Fin n)) ∈ fullyFixed G := by
      intro τ hτ
      -- Want: (c.B.rightAct g).rightAct τ = c.B.rightAct g.
      -- Compute: (c.B.rightAct g).rightAct τ = c.B.rightAct (g * τ)... wait,
      -- BoolSeq.rightAct_mul says (x^σ)^τ = x^(σ*τ). So (B^g)^τ = B^(g*τ).
      -- Meanwhile from wellDefined with (τ*g, g), we need A^(τ*g) = A^g.
      -- (A^g)^τ = A^(g*τ), and (A^g)^τ = A^g since A^g ∈ F_G.
      -- So A^(g*τ) = A^g. Apply wellDefined: B^(g*τ) = B^g.
      -- So (B^g)^τ = B^(g*τ) = B^g. Done.
      have hτG_mem : (g * ⟨τ, hτ⟩ : G) = ⟨(g : Equiv.Perm (Fin n)) * τ, G.mul_mem g.property hτ⟩ := rfl
      set gτ : G := ⟨(g : Equiv.Perm (Fin n)) * τ, G.mul_mem g.property hτ⟩
      -- A^(g*τ) = (A^g)^τ = A^g (since A^g ∈ F_G).
      have hAg_fixed : (c.A.rightAct (g : Equiv.Perm (Fin n))).rightAct τ
                       = c.A.rightAct (g : Equiv.Perm (Fin n)) := by
        subst hx
        exact hxF τ hτ
      have hAgt_eq : c.A.rightAct ((gτ : G) : Equiv.Perm (Fin n))
                     = c.A.rightAct (g : Equiv.Perm (Fin n)) := by
        show c.A.rightAct ((g : Equiv.Perm (Fin n)) * τ)
             = c.A.rightAct (g : Equiv.Perm (Fin n))
        have := hAg_fixed
        rw [← BoolSeq.rightAct_mul] at this
        exact this
      have hBgt_eq : c.B.rightAct ((gτ : G) : Equiv.Perm (Fin n))
                     = c.B.rightAct (g : Equiv.Perm (Fin n)) :=
        c.wellDefined gτ g hAgt_eq
      -- Goal: (c.B.rightAct g).rightAct τ = c.B.rightAct g.
      -- (c.B.rightAct g).rightAct τ = c.B.rightAct (g * τ) = c.B.rightAct gτ = c.B.rightAct g.
      rw [← BoolSeq.rightAct_mul]
      show c.B.rightAct ((g : Equiv.Perm (Fin n)) * τ)
             = c.B.rightAct (g : Equiv.Perm (Fin n))
      exact hBgt_eq
    exact c.active g hBinFG
  source_invariant := by
    intro x ⟨g, hx⟩ σ hσG
    -- x = c.A^g, want x^σ ∈ source, i.e., ∃ h : G, x^σ = c.A^h.
    -- x^σ = (c.A^g)^σ = c.A^(g*σ). Take h = g*σ.
    refine ⟨⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσG⟩, ?_⟩
    show x.rightAct σ = c.A.rightAct ((g : Equiv.Perm (Fin n)) * σ)
    rw [hx, ← BoolSeq.rightAct_mul]
  source_transitive := by
    intro x ⟨gx, hx⟩ y ⟨gy, hy⟩
    -- x = c.A^gx, y = c.A^gy. Find σ : G with y = x^σ.
    -- x^(gx⁻¹ * gy) = c.A^(gx * gx⁻¹ * gy) = c.A^gy = y. Take σ = gx⁻¹ * gy.
    refine ⟨⟨(gx : Equiv.Perm (Fin n))⁻¹ * gy, G.mul_mem (G.inv_mem gx.property) gy.property⟩, ?_⟩
    show y = x.rightAct ((gx : Equiv.Perm (Fin n))⁻¹ * (gy : Equiv.Perm (Fin n)))
    rw [hx, ← BoolSeq.rightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, hy]
  equivariant := by
    intro σ hσG x ⟨g, hx⟩
    -- x = c.A^g. Want homPairLabel c (x^σ) = (homPairLabel c x)^σ.
    -- x^σ = c.A^(g*σ), so homPairLabel c (x^σ) = c.B^(g*σ) via witness lemma.
    -- x = c.A^g, so homPairLabel c x = c.B^g.
    -- (c.B^g)^σ = c.B^(g*σ). Done.
    have hxσ : x.rightAct σ = c.A.rightAct ((g : Equiv.Perm (Fin n)) * σ) := by
      rw [hx, ← BoolSeq.rightAct_mul]
    set gσ : G := ⟨(g : Equiv.Perm (Fin n)) * σ, G.mul_mem g.property hσG⟩
    have hxσ_alt : x.rightAct σ = c.A.rightAct ((gσ : G) : Equiv.Perm (Fin n)) := hxσ
    rw [hxσ_alt, homPairLabel_apply_of_witness c gσ]
    rw [hx, homPairLabel_apply_of_witness c g]
    show c.B.rightAct ((g : Equiv.Perm (Fin n)) * σ)
         = (c.B.rightAct (g : Equiv.Perm (Fin n))).rightAct σ
    rw [BoolSeq.rightAct_mul]
  fixedPointFree := by
    intro x ⟨g, hx⟩ heq
    -- x = c.A^g. heq : homPairLabel c x = x. Then c.B^g = c.A^g via witness lemma.
    -- This contradicts c.fixedPointFree g.
    rw [hx] at heq
    rw [homPairLabel_apply_of_witness c g] at heq
    exact c.fixedPointFree g heq.symm
  active := by
    -- Pick x = c.A^1 (identity element), then label x = c.B^1, and c.active 1 says c.B^1 ∉ F_G.
    refine ⟨c.A, ⟨1, ?_⟩, ?_⟩
    · show c.A = c.A.rightAct ((1 : G) : Equiv.Perm (Fin n))
      show c.A = c.A.rightAct 1
      rw [BoolSeq.rightAct_one_perm]
    · -- Show homPairLabel c c.A ∉ F_G.
      have : c.A = c.A.rightAct ((1 : G) : Equiv.Perm (Fin n)) := by
        show c.A = c.A.rightAct 1
        rw [BoolSeq.rightAct_one_perm]
      rw [this]
      rw [homPairLabel_apply_of_witness c 1]
      exact c.active 1

/-! ## Section SP — singleton `sourcePairwiseDisjoint` -/

theorem singleton_sourcePairwiseDisjoint
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G) :
    sourcePairwiseDisjoint [α] := by
  intro β hβ γ hγ hβγ
  -- List membership: β ∈ [α] iff β = α; similarly γ = α. So β = γ, contradicting hβγ.
  simp only [List.mem_singleton] at hβ hγ
  subst hβ; subst hγ
  exact absurd rfl hβγ

/-! ## Section SG — selectedGraph of singleton -/

theorem selectedGraph_singleton_eq_labelGraph
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G) :
    selectedGraph [α] = labelGraph α := by
  ext p
  constructor
  · rintro ⟨β, hβ, hp⟩
    simp only [List.mem_singleton] at hβ
    subst hβ
    exact hp
  · intro hp
    exact ⟨α, List.mem_singleton.mpr rfl, hp⟩

/-! ## Section EQ — `labelGraph (homPairActiveLabel c)` equals `orbitPairGraph G c.A c.B` -/

theorem labelGraph_homPairActiveLabel_eq_orbitPairGraph
    {G : Subgroup (Equiv.Perm (Fin n))} (c : HomPairCert G) :
    labelGraph (homPairActiveLabel c) = orbitPairGraph G c.A c.B := by
  ext p
  constructor
  · rintro ⟨hxSrc, hy⟩
    -- p.1 ∈ homPairSource G c.A means ∃ g, p.1 = c.A^g.
    obtain ⟨g, hp1⟩ := hxSrc
    refine ⟨g, ?_⟩
    -- p = (p.1, p.2), p.1 = c.A^g, p.2 = homPairLabel c p.1 = c.B^g.
    -- Use hy which says p.2 = (homPairActiveLabel c).label p.1, and definitionally
    -- (homPairActiveLabel c).label = homPairLabel c.
    have hp2 : p.2 = c.B.rightAct (g : Equiv.Perm (Fin n)) := by
      have hlab : (homPairActiveLabel c).label = homPairLabel c := rfl
      rw [hy, hlab, hp1, homPairLabel_apply_of_witness c g]
    -- Package as p = (c.A^g, c.B^g) via Prod.ext.
    exact Prod.ext hp1 hp2
  · rintro ⟨g, hp⟩
    -- p = (c.A^g, c.B^g). Show p ∈ labelGraph (homPairActiveLabel c).
    refine ⟨?_, ?_⟩
    · -- p.1 ∈ homPairSource G c.A
      show p.1 ∈ homPairSource G c.A
      rw [show p.1 = c.A.rightAct (g : Equiv.Perm (Fin n)) from (congrArg Prod.fst hp)]
      exact ⟨g, rfl⟩
    · -- p.2 = (homPairActiveLabel c).label p.1
      -- (homPairActiveLabel c).label = homPairLabel c definitionally.
      have hlab : (homPairActiveLabel c).label = homPairLabel c := rfl
      rw [hlab]
      have hp1eq : p.1 = c.A.rightAct (g : Equiv.Perm (Fin n)) := congrArg Prod.fst hp
      have hp2eq : p.2 = c.B.rightAct (g : Equiv.Perm (Fin n)) := congrArg Prod.snd hp
      rw [hp1eq, hp2eq, homPairLabel_apply_of_witness c g]

/-! ## Section HR — main W7 theorem `homPair_to_recoverable_from_homPair` -/

/-- **`homPair_to_recoverable_from_homPair`** (Layer 3 W7, 0 sorry).

Given `c : HomPairCert G`, construct a `RecoverableActiveBaseSelection G`
witness by taking `labels = [homPairActiveLabel c]`. Exactness for the
residual graph follows from `c.graphStab_exact` via
`selectedGraph_singleton_eq_labelGraph` + `labelGraph_homPairActiveLabel_eq_orbitPairGraph`
+ `graphStab_residual_le_of_selected_le` (upper bound) + G-equivariance
of the label + zero-stability (lower bound). -/
theorem homPair_to_recoverable_from_homPair
    {G : Subgroup (Equiv.Perm (Fin n))} (c : HomPairCert G) :
    RecoverableActiveBaseSelection G := by
  set α := homPairActiveLabel c with hα_def
  refine ⟨[α], ?_, ?_, ?_⟩
  · -- labels ≠ []
    exact List.cons_ne_nil α []
  · -- sourcePairwiseDisjoint [α]
    exact singleton_sourcePairwiseDisjoint α
  · -- graphStabIn (outsideStab G) (residualGraphOf [α]) = G
    -- Step 1: selectedGraph [α] = labelGraph α = orbitPairGraph G c.A c.B
    have hSel_eq : selectedGraph [α] = orbitPairGraph G c.A c.B := by
      rw [selectedGraph_singleton_eq_labelGraph α]
      exact labelGraph_homPairActiveLabel_eq_orbitPairGraph c
    -- Step 2: selected exactness = G
    have hSelExact : graphStabIn (outsideStab G) (selectedGraph [α]) = G := by
      rw [hSel_eq]
      exact c.graphStab_exact
    -- Step 3: residual upper bound
    have hSelLe : graphStabIn (outsideStab G) (selectedGraph [α]) ≤ G :=
      le_of_eq hSelExact
    have hResLe : graphStabIn (outsideStab G) (residualGraphOf [α]) ≤ G :=
      graphStab_residual_le_of_selected_le [α] hSelLe
    -- Step 4: residual lower bound G ≤ residualGraphOf stab
    -- For g ∈ G, show g ∈ outsideStab G ∧ preserves residualGraphOf both σ and σ⁻¹.
    have hGLe : G ≤ graphStabIn (outsideStab G) (residualGraphOf [α]) := by
      intro g hgG
      refine ⟨le_outsideStab G hgG, ?_, ?_⟩
      · -- g preserves residualGraphOf [α] pairwise.
        intro p hp
        cases hp with
        | inl hsel =>
          -- p ∈ selectedGraph [α] ⇒ (p.1^g, p.2^g) ∈ selectedGraph [α]?
          -- Use labelGraph structure: p = (x, α.label x), and α.equivariant.
          rw [selectedGraph_singleton_eq_labelGraph α] at hsel
          obtain ⟨hxSrc, hy⟩ := hsel
          -- Want (p.1^g, p.2^g) ∈ residualGraphOf [α]; go via selectedGraph.
          left
          rw [selectedGraph_singleton_eq_labelGraph α]
          refine ⟨?_, ?_⟩
          · -- p.1^g ∈ α.source
            exact α.source_invariant p.1 hxSrc g hgG
          · -- p.2^g = α.label (p.1^g)
            rw [hy, α.equivariant g hgG p.1 hxSrc]
        | inr hzero =>
          obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
          -- Want (p.1^g, p.2^g) ∈ zeroBackground [α].
          right
          refine ⟨?_, ?_, ?_⟩
          · -- p.1^g ∉ fullyFixed G. Follows from hxC + F_G G-invariance.
            intro hFg
            apply hxC
            have hginv : g⁻¹ ∈ G := G.inv_mem hgG
            have hEq : (p.1.rightAct g).rightAct g⁻¹ = p.1 := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
            rw [← hEq]
            exact fullyFixed_rightAct_mem hFg hginv
          · -- p.1^g ∉ selectedSource [α]. Use G-invariance of selectedSource.
            intro hSelg
            apply hxNotSel
            have hginv : g⁻¹ ∈ G := G.inv_mem hgG
            have hEq : (p.1.rightAct g).rightAct g⁻¹ = p.1 := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
            rw [← hEq]
            obtain ⟨β, hβ, hxg⟩ := hSelg
            exact ⟨β, hβ, β.source_invariant _ hxg g⁻¹ hginv⟩
          · -- p.2^g = zero. p.2 = zero, zero^g = zero (zero_in_fullyFixed).
            rw [hy_zero]
            exact zero_in_fullyFixed G g hgG
      · -- g⁻¹ preserves residualGraphOf [α] pairwise (same argument, symmetric).
        have hginv : g⁻¹ ∈ G := G.inv_mem hgG
        intro p hp
        cases hp with
        | inl hsel =>
          rw [selectedGraph_singleton_eq_labelGraph α] at hsel
          obtain ⟨hxSrc, hy⟩ := hsel
          left
          rw [selectedGraph_singleton_eq_labelGraph α]
          refine ⟨α.source_invariant p.1 hxSrc g⁻¹ hginv, ?_⟩
          rw [hy, α.equivariant g⁻¹ hginv p.1 hxSrc]
        | inr hzero =>
          obtain ⟨hxC, hxNotSel, hy_zero⟩ := hzero
          right
          refine ⟨?_, ?_, ?_⟩
          · intro hFg
            apply hxC
            have hEq : (p.1.rightAct g⁻¹).rightAct g = p.1 := by
              rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
            rw [← hEq]
            exact fullyFixed_rightAct_mem hFg hgG
          · intro hSelg
            apply hxNotSel
            have hEq : (p.1.rightAct g⁻¹).rightAct g = p.1 := by
              rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
            rw [← hEq]
            obtain ⟨β, hβ, hxg⟩ := hSelg
            exact ⟨β, hβ, β.source_invariant _ hxg g hgG⟩
          · rw [hy_zero]
            exact zero_in_fullyFixed G g⁻¹ hginv
    -- Combine: hGLe + hResLe ⇒ equality
    exact le_antisymm hResLe hGLe

end PermGroupBoolean.FixedPointFree
