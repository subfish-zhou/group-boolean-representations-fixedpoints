/-
# RelationConstruction.A80_DetectorLabelCaseData — unified detector-label case wrapper (Cases 1/2/3)

Iter 23 (Noi CATCH iter 23 direction): a unified case-agnostic wrapper subsuming
A76 (`SingletonMoveLabelData`, Case 1), A78 (`ProductSplitLabelData`, Case 2), and A79
(`DiagonalCouplingLabelData`, Case 3) via three adapters. Deliberately narrow: wrapper +
adapters + one common consumer only; NO Sum₃ dispatcher, NO finite-meet / hMeet
assembly, NO motion-coverage record (deferred to A81).

## Design

`DetectorLabelCaseData LD` is the least common ancestor of A78 and A79 (identical
shape modulo name swap), and subsumes A76 via a subtype `Dir` and a Motion predicate
that inlines the G-orbit precondition. Adapters:

- `ofProductSplit` — trivial rename of A78 fields.
- `ofDiagonal` — trivial rename of A79 fields.
- `ofSingletonMove` — nontrivial, requires an EXTRA hypothesis (see below).

The common consumer `detector_label` packages `Motion h ⇒ ∃ β, Admissible LD β ∧
(h : BA.K0) ∉ HomOrbitalStab LD β` uniformly.

## `ofSingletonMove` design note (extra hypothesis)

A76 `SingletonMoveLabelData` differs from A78/A79 in two structural ways:
1. `label` is pair-indexed `AtomDir → AtomDir → HomLabel BA`, not single-indexed.
2. `admissible_of_G_orbit` is CONDITIONAL on a `SameGOrbit A B` hypothesis; A78/A79
   have UNCONDITIONAL `admissible : ∀ d, Admissible LD (label d)`.

For (1), we set `Dir := AtomDir × AtomDir` (pair encoded as product), then restrict
via subtype (see below). For (2), we need G-orbit witnesses, so `Dir` becomes a
subtype carrying an existential G-orbit witness with each pair.

Chosen encoding: `Dir := { p : AtomDir × AtomDir // ∃ g : LD.G, actG g p.1 = p.2 }`.
`admissible` is unconditional over this restricted `Dir`; `separates_motion` uses
the adapter parameter `hGorbit` to build the subtype element from motion evidence.

`Motion h := ∃ A, actH h A ≠ A`.

`ofSingletonMove` takes an EXTRA hypothesis
  `hGorbit : ∀ h A, actH h A ≠ A → ∃ g : LD.G, actG g A = actH h A`
— paper Case 1's "orbit-preservation-under-H-motion" precondition (h moves A to hA,
and hA lies in A's G-orbit).

## Honest ledger

- Wrapper structure: caller-supplied fields; no new paper primitive.
- Three adapters: pure syntactic manipulation of A76/A78/A79.
- `ofSingletonMove` requires ONE extra hypothesis (`hGorbit`) documenting paper
  Case 1's orbit-preservation precondition.
- Common consumer `detector_label`: pure `obtain` + `rw` from wrapper fields.
- NO Sum₃ dispatcher, NO finite-meet / hMeet assembly, NO motion coverage record.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A76/A78/A79 unchanged; A80 is a NEW interface plus 3 adapters (pure lifts).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A76_SingletonMoveLabelData
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A78_ProductSplitLabelData
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A79_DiagonalCouplingLabelData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A80.1 : the unified detector-label case wrapper. -/

/-- **A80.1 — `DetectorLabelCaseData`** (Noi CATCH iter 23): a unified case-agnostic
wrapper for detector-label cases. Subsumes A76 `SingletonMoveLabelData`,
A78 `ProductSplitLabelData`, A79 `DiagonalCouplingLabelData` via adapters
(A80.3, A80.4, A80.5). -/
structure DetectorLabelCaseData {BA : BoolAction} (LD : LocalData BA) where
  /-- The direction carrier. -/
  Dir : Type
  /-- The direction-indexed Hom label constructor. -/
  label : Dir → HomLabel BA
  /-- The caller-named direction-indexed stabilizer form. -/
  Stab : Dir → Subgroup BA.K0
  /-- The caller predicate marking motion elements of `LD.H`. -/
  Motion : LD.H → Prop
  /-- **[caller field]**: all direction-indexed labels are admissible. -/
  admissible : ∀ d, Admissible LD (label d)
  /-- **[caller field]**: H-relative stabilizer equals the caller-named `Stab`. -/
  stabilizer_eq : ∀ d, HomOrbitalStab LD (label d) = Stab d
  /-- **[caller field]**: any motion `h` is excluded by at least one direction stab. -/
  separates_motion :
    ∀ (h : LD.H), Motion h → ∃ d, (h : BA.K0) ∉ Stab d

namespace DetectorLabelCaseData

variable {BA : BoolAction} {LD : LocalData BA} (D : DetectorLabelCaseData LD)

/-! ### A80.2 : the common `detector_label` consumer theorem. -/

/-- **A80.2 — `detector_label`**: the unified common consumer. For any motion
`h : LD.H`, there exists an admissible label `β` whose H-relative stabilizer excludes
`h`. Uniform packaging that subsumes A76 `case1_detector_label`,
A78 `product_case_detector_label`, A79 `diagonal_case_detector_label`. -/
theorem detector_label
    (h : LD.H) (hmotion : D.Motion h) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨d, hd⟩ := D.separates_motion h hmotion
  refine ⟨D.label d, D.admissible d, ?_⟩
  rw [D.stabilizer_eq]
  exact hd

end DetectorLabelCaseData

/-! ### A80.3 : `ofProductSplit` adapter (Case 2). -/

/-- **A80.3 — `ofProductSplit`**: trivial adapter from A78 `ProductSplitLabelData` to
the unified `DetectorLabelCaseData`. Pure field rename. -/
def DetectorLabelCaseData.ofProductSplit
    {BA : BoolAction} {LD : LocalData BA} (P : ProductSplitLabelData LD) :
    DetectorLabelCaseData LD where
  Dir := P.SplitDir
  label := P.label
  Stab := P.SplitStab
  Motion := P.ProductMotion
  admissible := P.admissible
  stabilizer_eq := P.stabilizer_eq
  separates_motion := P.separates_product_motion

/-! ### A80.4 : `ofDiagonal` adapter (Case 3). -/

/-- **A80.4 — `ofDiagonal`**: trivial adapter from A79 `DiagonalCouplingLabelData` to
the unified `DetectorLabelCaseData`. Pure field rename. -/
def DetectorLabelCaseData.ofDiagonal
    {BA : BoolAction} {LD : LocalData BA} (D : DiagonalCouplingLabelData LD) :
    DetectorLabelCaseData LD where
  Dir := D.DiagDir
  label := D.label
  Stab := D.DiagStab
  Motion := D.DiagonalMotion
  admissible := D.admissible
  stabilizer_eq := D.stabilizer_eq
  separates_motion := D.separates_diagonal_motion

/-! ### A80.5 : `ofSingletonMove` adapter (Case 1, needs extra hypothesis). -/

/-- **A80.5 — `ofSingletonMove`** — adapter from A76 `SingletonMoveLabelData` to the
unified `DetectorLabelCaseData`, requiring one EXTRA hypothesis `hGorbit`:

  `∀ (h : LD.H) (A : SM.AtomDir), actH h A ≠ A → ∃ g : LD.G, actG g A = actH h A`

This is paper Case 1's "orbit-preservation-under-H-motion" precondition: whenever an
H-element `h` moves an atom `A`, the target `actH h A` lies in `A`'s G-orbit. Without
this hypothesis, A76's `admissible_of_G_orbit` conditionality cannot be lifted to
A80's unconditional `admissible : ∀ d, Admissible LD (label d)`.

Encoding: `Dir := { p : AtomDir × AtomDir // ∃ g : LD.G, actG g p.1 = p.2 }` — a
subtype carrying the G-orbit witness with each pair. `Motion h := ∃ A, actH h A ≠ A`. -/
noncomputable def DetectorLabelCaseData.ofSingletonMove
    {BA : BoolAction} {LD : LocalData BA} (SM : SingletonMoveLabelData LD)
    (hGorbit : ∀ (h : LD.H) A, SM.actH h A ≠ A →
      ∃ g : LD.G, SM.actG g A = SM.actH h A) :
    DetectorLabelCaseData LD where
  Dir := { p : SM.AtomDir × SM.AtomDir // ∃ g : LD.G, SM.actG g p.1 = p.2 }
  label := fun d => SM.label d.1.1 d.1.2
  Stab := fun d => SM.SingletonMoveStab d.1.1 d.1.2
  Motion := fun h => ∃ A, SM.actH h A ≠ A
  admissible := fun d => SM.admissible_of_G_orbit d.1.1 d.1.2 d.2
  stabilizer_eq := fun d => SM.stabilizer_eq d.1.1 d.1.2
  separates_motion := fun h hmotion => by
    obtain ⟨A, hmoveA⟩ := hmotion
    refine ⟨⟨(A, SM.actH h A), hGorbit h A hmoveA⟩, ?_⟩
    exact SM.separates_H_move h A hmoveA

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
