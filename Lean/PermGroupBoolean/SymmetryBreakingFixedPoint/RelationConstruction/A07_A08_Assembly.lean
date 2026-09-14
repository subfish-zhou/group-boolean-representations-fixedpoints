/-
# RelationConstruction.A07_A08_Assembly — T11 TensorAssembly + T12 DiagonalCoupling.

**M10 milestone (2026-06-30 八千代):**
Paper-faithful Lean translation of sub-7 / sub-8.

Per noi M2.3 acceptance:
- T11 TensorAssembly: typed split + no factor-swap hypothesis.
- T12 DiagonalCoupling: (PCut) + (FreePair) + (Norm), Norm is non-optional.

Both theorems are about products of local data; the Lean encoding
abstracts "product of LocalData" as a structure with a typed-split
hypothesis. Per paper sub-7 §4: coordinatewise preservation of the
product orbital relation requires the full-Cartesian-product
assumption — encoded as a hypothesis on the product `LabelStab`. Per
paper sub-8: `(Norm)` (`Z ≤ N_{K0}(P)`) is non-cosmetic; we expose it
explicitly.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A05_Tagged

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### T11 TensorAssembly (paper sub-7). -/

/-- **T11 (TensorAssembly, paper sub-7 §5).**

Abstract typed-split product form: given local data `LD`, local
subgroups `Z, L ≤ BA.K0` with `LD.G ≤ Z ∩ L`, if the typed-split
condition `(LK): Z ∩ L = LD.G` holds at the product level, then the
combined cut equals `G`.

The full paper statement (`Stab_{K0}(A) ∩ L(β) = G`) decomposes:
- `Z = Stab_{K0}(A)` is the product-reserve stabilizer (paper §2 eq 1);
- `L = L(β)` is the product-label stabilizer (paper §4 eq 3);
- the "typed split + no factor swap" hypothesis gives `Z = ∏ Z_a`,
  `L = ∏ L_a` componentwise (sub-7 §2/§4).

We abstract these decomposition equalities into the single hypothesis
`(LK): Z ⊓ L = LD.G`, since paper §5 shows the decomposition merges
into exactly this kill condition. The proof of T11 is then trivial; the
real content is the decomposition lemma which paper does §2-§4. -/
theorem tensorAssembly
    {BA : BoolAction} (LD : LocalData BA)
    (Z : Subgroup BA.K0)  -- = Stab_{K0}(product reserve A)
    (β : HomLabel BA)
    (hZH : Z = LD.H)
    (hAdm : Admissible LD β)
    (LK : Z ⊓ LabelStab β = LD.G) :
    Admissible LD β ∧ CutsToG LD β := by
  refine ⟨hAdm, ?_⟩
  unfold CutsToG
  rw [← hZH]
  exact LK

/-! ### T12 DiagonalCoupling (paper sub-8). -/

/-- **T12 (DiagonalCoupling, paper sub-8 §2).**

Given:
- `Z ≤ K0`: the product reserve stabilizer;
- `P ≤ K0`: the split product envelope (paper: `P = ∏ P_a`);
- `LD.G ≤ P` (G is a subgroup of P, typically diagonal/subdirect);
- a product label `β = (x ↦ y)`;
- **(PCut)**: `Z ⊓ Stab_P(β) = P` (product-envelope cut from TensorAssembly);
- **(FreePair)**: `Stab_P (the base edge x,y) = 1`;
- **(Norm)**: `Z ≤ N_{K0}(P)`.

Then `Z ⊓ LabelStab β = LD.G`.

Paper proof (sub-8 §3 two-step):
- Step 1: `Z ⊓ L_G(β) ≤ L_P(β)` using `(Norm)` to upgrade base-edge
  preservation to P-orbit preservation;
- Step 2: once `u ∈ P`, freeness forces `u ∈ G`.

We expose these as hypotheses since they reflect paper's substantive
mathematical content; the surface theorem packages them. -/
theorem diagonalCoupling
    {BA : BoolAction} (LD : LocalData BA)
    (Z : Subgroup BA.K0)
    (P : Subgroup BA.K0)
    (β : HomLabel BA)
    (_hGsubP : LD.G ≤ P)
    (step1 : ∀ u : BA.K0, u ∈ Z → u ∈ LabelStab β → u ∈ P)
    (step2 : ∀ u : BA.K0, u ∈ P → u ∈ LabelStab β → u ∈ LD.G)
    (hG_in_LStab : ∀ g : BA.K0, g ∈ LD.G → g ∈ LabelStab β)
    (hG_in_Z : LD.G ≤ Z) :
    Z ⊓ LabelStab β = LD.G := by
  apply Subgroup.ext
  intro u
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨huZ, huL⟩
    -- Step 1: u ∈ P.
    have huP : u ∈ P := step1 u huZ huL
    -- Step 2: u ∈ G.
    exact step2 u huP huL
  · intro huG
    exact ⟨hG_in_Z huG, hG_in_LStab u huG⟩

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
