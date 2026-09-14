/-
# RelationConstruction.A78_ProductSplitLabelData — caller-packed product-split label interface (hMeet Case 2)

Iter 21 (Noi CATCH iter 21 direction): the caller-packed label interface for **hMeet
Case 2** — the "product-split motion" case in which `h : LD.H` factors non-trivially
across a product-split direction. Same style as A76 (`SingletonMoveLabelData`, hMeet
Case 1). Case 3 (`DiagonalCouplingLabelData`) explicitly deferred per iter 21 direction.

## Design (matches Noi iter 21 spec)

`ProductSplitLabelData LD` bundles:
- `SplitDir : Type` — the split-direction carrier (paper: product-decomposition
  labels/partitions).
- `label : SplitDir → HomLabel BA` — the split-indexed Hom label constructor.
- `SplitStab : SplitDir → Subgroup BA.K0` — the caller-supplied form of each
  split-indexed stabilizer.
- `ProductMotion : (LD.H) → Prop` — a caller-supplied predicate on `LD.H` marking
  which elements factor non-trivially across the product split (kept as a field/
  predicate since there is no existing project-wide `ProductMotion` API).
- `admissible : ∀ s, Admissible LD (label s)` — all split-indexed labels are admissible.
- `stabilizer_eq : ∀ s, HomOrbitalStab LD (label s) = SplitStab s` — H-relative
  stabilizer equals the caller-named form.
- `separates_product_motion : ∀ (h : LD.H), ProductMotion h → ∃ s, (h : BA.K0) ∉ SplitStab s`
  — any product-motion `h` is excluded by at least one split-indexed stabilizer.

Two small consumer theorems (NOT full hMeet Case 2 assembly):
- `product_case_excludes_motion` — for a `ProductMotion h`, there exists a split index
  `s` such that `h ∉ HomOrbitalStab LD (label s)`.
- `product_case_detector_label` — packaged version: `ProductMotion h ⇒ ∃ β admissible with h ∉ HomOrbitalStab β`.

## Honest ledger

- Every field caller-supplied; no new paper primitive claimed here.
- Two `product_case_*` consumer theorems are **[✓ Lean]**, pure `obtain` + `rw` from
  `separates_product_motion` and `stabilizer_eq`.
- Full hMeet Case 2 finite-meet assembly explicitly deferred.
- Case 3 `DiagonalCouplingLabelData` explicitly deferred to a future A79.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Downstream unchanged: A73 / A75 / A76 / A77 all unchanged; A78 is a NEW interface.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A78.1 : the caller-packed product-split label record. -/

/-- **A78.1 — `ProductSplitLabelData`** (Noi CATCH iter 21): the caller-packed
product-split label interface for **hMeet Case 2**.

Every field is caller-supplied; downstream consumers project. Semantically the caller
asserts that a family of split-indexed Hom labels `label s` witness the failure of
"product motions" — those elements `h : LD.H` that factor non-trivially across the
product decomposition. `ProductMotion` is carried as a caller predicate because there
is no existing project-wide predicate. -/
structure ProductSplitLabelData {BA : BoolAction} (LD : LocalData BA) where
  /-- The split-direction carrier (paper: labels of factors in the product split). -/
  SplitDir : Type
  /-- The split-indexed Hom label constructor. -/
  label : SplitDir → HomLabel BA
  /-- The caller-named split-indexed stabilizer form. -/
  SplitStab : SplitDir → Subgroup BA.K0
  /-- The caller predicate marking product-motion elements of `LD.H`. -/
  ProductMotion : LD.H → Prop
  /-- **[caller field]**: all split-indexed labels are admissible. -/
  admissible : ∀ s, Admissible LD (label s)
  /-- **[caller field]**: H-relative stabilizer equals the caller-named `SplitStab`. -/
  stabilizer_eq : ∀ s, HomOrbitalStab LD (label s) = SplitStab s
  /-- **[caller field]**: any product-motion `h` is excluded by at least one split
  stabilizer. -/
  separates_product_motion :
    ∀ (h : LD.H), ProductMotion h → ∃ s, (h : BA.K0) ∉ SplitStab s

namespace ProductSplitLabelData

variable {BA : BoolAction} {LD : LocalData BA} (D : ProductSplitLabelData LD)

/-! ### A78.2 : consumer theorem — Case 2 excludes the product motion. -/

/-- **A78.2 — `product_case_excludes_motion`**: for any product-motion `h : LD.H`,
there exists a split index `s` such that `h ∉ HomOrbitalStab LD (label s)`. This is
the "cut" step in the hMeet Case 2 argument: the split family removes `h` from the
finite meet.

Proof: `obtain` a witness `s` from `separates_product_motion`, then rewrite
`HomOrbitalStab LD (label s)` to `SplitStab s` via `stabilizer_eq`. -/
theorem product_case_excludes_motion
    (h : LD.H) (hmotion : D.ProductMotion h) :
    ∃ s : D.SplitDir, (h : BA.K0) ∉ HomOrbitalStab LD (D.label s) := by
  obtain ⟨s, hs⟩ := D.separates_product_motion h hmotion
  refine ⟨s, ?_⟩
  rw [D.stabilizer_eq]
  exact hs

/-! ### A78.3 : consumer theorem — Case 2 admissible detector label. -/

/-- **A78.3 — `product_case_detector_label`**: combining `admissible` with
`product_case_excludes_motion`, we get an admissible label whose H-relative
stabilizer excludes the offending product motion. This is the packaged Case 2
"detector label" — paper: "for each product-motion `h`, add β = label(s(h)); its
HomOrbitalStab excludes that motion". -/
theorem product_case_detector_label
    (h : LD.H) (hmotion : D.ProductMotion h) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨s, hs⟩ := D.product_case_excludes_motion h hmotion
  exact ⟨D.label s, D.admissible s, hs⟩

end ProductSplitLabelData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
