/-
# RelationConstruction.A13_ProductSplitConcrete — concretize ProductSplitPhase, derive its
# exclusion from NF4 (八千代 2026-06-30, 子鱼 honesty directive).

**Honesty-upgrade milestone #2 (after A12):**

`LocalNormalForm.lean` leaves `ProductSplitPhase LD A Φ` as an **opaque**
predicate. The unique-direction T2
(`visibleMinimalInvolutionsLemma_uniqueDirection`) excludes the
product-split NF3 branch by taking a **raw hypothesis**
`unique_dir_excludes_productsplit : ¬ ProductSplitPhase LD A Φ`. That is a
Layer-② injection: "product-split does not happen" is assumed, not proved.

This file closes that crack:

1. **`ProductSplitPhaseConcrete`** — a CONCRETE definition of the
   product-split branch, built from the already-concrete
   `IndependentVennFactors` structure (NF4 machinery in
   `LocalNormalForm.lean`):

   ```text
   ProductSplitPhaseConcrete LD A Φ :=
     ∃ B : ResidualAtom LD, B ≠ A ∧ Nonempty (IndependentVennFactors LD A B)
   ```

   i.e. "atom `A` and some *other* residual atom `B` split onto independent
   Boolean Venn factors" — exactly the docstring semantics of the opaque
   `ProductSplitPhase`, now spelled out with a real existential over the
   concrete factor structure.

2. **`productSplit_excluded_of_NF4`** — a REAL PROOF that NF4 excludes the
   concrete product-split branch:

   ```text
   NF4_product_factors_separated LD  ⊢  ¬ ProductSplitPhaseConcrete LD A Φ
   ```

   because NF4 says distinct atoms have `IsEmpty (IndependentVennFactors …)`,
   directly contradicting the `Nonempty` in `ProductSplitPhaseConcrete`.

3. **`visibleMinimalInvolutionsLemma_viaConcreteProductSplit`** — a T2 variant
   whose product-split exclusion is **derived from NF4** via (2), NOT taken as
   a raw hypothesis. Compared with the original T2:
   - the raw `unique_dir_excludes_productsplit` hypothesis is GONE;
   - the unused `_hUnique : UniqueVisibleDirection` parameter is GONE
     (it was vestigial — underscore, never referenced in the original proof);
   - in their place, `hNF4 : NF4_product_factors_separated LD` does real work.

**Honest scope (no over-claim):**
- The concrete definition `ProductSplitPhaseConcrete` is a *reconstruction* of
  the opaque `ProductSplitPhase`'s intended meaning from its docstring + the
  `IndependentVennFactors` structure. Whether it matches the paper's
  product-split branch *exactly* needs noi's sign-off; if the paper means
  something narrower/wider, the definition adjusts. The PROOF structure
  (NF4 ⇒ exclusion) is robust to such tweaks as long as product-split is
  "two atoms on independent factors".
- The T2 variant still consumes a CONCRETE NF3 trichotomy (`hNF3c`) as a
  normal-form input. That trichotomy is paper sub-2 §1 classification work,
  a legitimate normal-form field — NOT a raw cut injection. The upgrade is
  specifically that the *product-split arm* of that trichotomy is now concrete
  and its exclusion is proved.

NO `sorry`, NO `admit`, NO new `axiom`, NO new `opaque`, NO `True`
placeholder. Standard axiom cone (no `Cert.*` dependency).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### Concrete product-split predicate. -/

/-- **Concrete product-split branch** (replaces the opaque `ProductSplitPhase`).

`A` product-splits iff there is *another* residual atom `B ≠ A` such that the
two split onto independent Boolean Venn factors (the concrete
`IndependentVennFactors` structure from NF4). The phase model `Φ` is kept as a
parameter to parallel the opaque `ProductSplitPhase` signature, but the
product-split condition is purely structural (atom decomposition), so `Φ` does
not appear in the body. -/
def ProductSplitPhaseConcrete {BA : BoolAction} (LD : LocalData BA)
    (A : ResidualAtom LD) (_Φ : PrimePhaseModel LD A) : Prop :=
  ∃ B : ResidualAtom LD, B ≠ A ∧ Nonempty (IndependentVennFactors LD A B)

/-- **Real proof: NF4 excludes the concrete product-split branch.**

NF4 (`NF4_product_factors_separated`) states distinct residual atoms cannot
lie on independent Boolean Venn factors:
`∀ A B, A ≠ B → IsEmpty (IndependentVennFactors LD A B)`. A
`ProductSplitPhaseConcrete` witness supplies exactly such a `B ≠ A` together
with a `Nonempty (IndependentVennFactors LD A B)`, contradicting NF4's
`IsEmpty`. Hence no product-split occurs.

This converts the original T2's raw hypothesis
`unique_dir_excludes_productsplit : ¬ ProductSplitPhase LD A Φ` into a
*derived* fact. -/
theorem productSplit_excluded_of_NF4
    {BA : BoolAction} {LD : LocalData BA}
    (hNF4 : NF4_product_factors_separated LD)
    (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A) :
    ¬ ProductSplitPhaseConcrete LD A Φ := by
  rintro ⟨B, hBA, ⟨w⟩⟩
  haveI : IsEmpty (IndependentVennFactors LD A B) := hNF4 A B (Ne.symm hBA)
  exact IsEmpty.false w

/-! ### T2 with product-split exclusion DERIVED from NF4 (not injected). -/

/-- **T2 (unique-direction), product-split exclusion derived from NF4.**

Same conclusion as `visibleMinimalInvolutionsLemma_uniqueDirection`
(`A.order = 2`), but the product-split NF3 branch is excluded by
`productSplit_excluded_of_NF4` (a real proof from NF4) instead of the original
raw hypothesis `unique_dir_excludes_productsplit`. The vestigial
`_hUnique : UniqueVisibleDirection` parameter is also dropped (it was never
used in the original proof).

Honest delta vs. the original T2:
- REMOVED raw hypothesis `unique_dir_excludes_productsplit : ¬ ProductSplitPhase`;
- REMOVED vestigial `_hUnique : UniqueVisibleDirection`;
- ADDED `hNF4 : NF4_product_factors_separated LD`, which does the real work.

The NF3 trichotomy is taken in its **concrete** form `hNF3c` (with the
product-split arm = `ProductSplitPhaseConcrete`); this is a normal-form input
(paper sub-2 §1 classification), not a cut injection.

Proof structure mirrors the original T2:
- Step 1: `Nat.card phase = p` (`card_phase`).
- Step 2: NF3 trichotomy, exclude odd `p`:
  - cyclic-separable → `PhaseRegularMarker` (M6 bridge) → excluded by NF5;
  - product-split (concrete) → excluded by `productSplit_excluded_of_NF4`;
  - perfect-homogeneous → excluded by `perfectHomogeneous_contradicts_NF2`.
- Step 3: prime-card subgroup classification gives `A.order = p = 2`. -/
theorem visibleMinimalInvolutionsLemma_viaConcreteProductSplit
    {BA : BoolAction} {LD : LocalData BA}
    [Finite BA.K0]
    (hNF2 : NF2_detector_complete LD)
    (hNF4 : NF4_product_factors_separated LD)
    (hNF5 : NF5_no_phase_regular_marker LD)
    (hNF3c : ∀ (A : ResidualAtom LD) (Φ : PrimePhaseModel LD A),
      CyclicPhaseSeparable LD A Φ ∨
      ProductSplitPhaseConcrete LD A Φ ∨
      PerfectHomogeneousPhase LD A Φ)
    (A : ResidualAtom LD)
    (Φ : PrimePhaseModel LD A)
    (phase_eq_atom : Φ.phase = A.K) :
    A.order = 2 := by
  -- Step 1.
  have hphase_card : Nat.card Φ.phase = Φ.p := Φ.card_phase
  -- Step 2: dispatch the concrete NF3 trichotomy, exclude odd primes.
  have hNF3 := hNF3c A Φ
  have hp_eq_2 : Φ.p = 2 := by
    by_contra hp_ne
    rcases hNF3 with hCyc | hProd | hPH
    · -- Cyclic-separable: M6 bridge → PhaseRegularMarker → excluded by NF5.
      exact hNF5 A Φ
        (cyclicPhaseSeparable_gives_phaseRegularMarker A Φ hCyc hp_ne)
    · -- Product-split (CONCRETE): excluded by NF4 — DERIVED, not injected.
      exact (productSplit_excluded_of_NF4 hNF4 A Φ) hProd
    · -- Perfect-homogeneous: excluded by NF2.
      exact perfectHomogeneous_contradicts_NF2 hNF2 A Φ hPH
  -- Step 3: A.order = Nat.card phase = p = 2 via prime-card classification.
  show AtomQuotientOrder A = 2
  have hbridge : AtomQuotientOrder A = Φ.p := by
    have hAK_card : Nat.card A.K = Φ.p := by
      rw [← phase_eq_atom]; exact hphase_card
    show (LD.G).relIndex A.K = Φ.p
    unfold Subgroup.relIndex
    haveI : Fact (Nat.card (A.K : Subgroup BA.K0)).Prime := ⟨hAK_card ▸ Φ.hp⟩
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card (LD.G.subgroupOf A.K) with hbot | htop
    · rw [hbot, Subgroup.index_bot, hAK_card]
    · exfalso
      apply Φ.phase_nonG
      rw [phase_eq_atom]
      intro k hk
      have : (⟨k, hk⟩ : A.K) ∈ LD.G.subgroupOf A.K := by rw [htop]; trivial
      rwa [Subgroup.mem_subgroupOf] at this
  rw [hbridge, hp_eq_2]

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
