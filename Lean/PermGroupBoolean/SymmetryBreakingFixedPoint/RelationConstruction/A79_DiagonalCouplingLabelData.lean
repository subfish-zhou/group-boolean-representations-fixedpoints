/-
# RelationConstruction.A79_DiagonalCouplingLabelData — caller-packed diagonal-coupling label interface (hMeet Case 3)

Iter 22 (Noi CATCH iter 22 direction): the caller-packed label interface for **hMeet
Case 3** — the "diagonal-coupling motion" case. Same style as A78
(`ProductSplitLabelData`, Case 2) and A76 (`SingletonMoveLabelData`, Case 1). Keeps
semantics agnostic (no NormalForm / DiagonalCoupling API assumed) so downstream
callers can plug in project-specific diagonal-coupling models.

## Design (matches Noi iter 22 spec)

`DiagonalCouplingLabelData LD` bundles:
- `DiagDir : Type` — the diagonal-direction carrier (paper: labels of diagonal
  couplings across factor pairs).
- `label : DiagDir → HomLabel BA` — the diagonal-indexed Hom label constructor.
- `DiagStab : DiagDir → Subgroup BA.K0` — the caller-supplied form of each
  diagonal-indexed stabilizer.
- `DiagonalMotion : LD.H → Prop` — a caller-supplied predicate on `LD.H` marking
  which elements exhibit a diagonal-coupling motion (no existing project-wide API).
- `admissible : ∀ d, Admissible LD (label d)` — all diagonal-indexed labels are
  admissible.
- `stabilizer_eq : ∀ d, HomOrbitalStab LD (label d) = DiagStab d` — H-relative
  stabilizer equals the caller-named form.
- `separates_diagonal_motion : ∀ (h : LD.H), DiagonalMotion h → ∃ d, (h : BA.K0) ∉ DiagStab d`
  — any diagonal-motion `h` is excluded by at least one diagonal-indexed stabilizer.

Two small consumer theorems (NOT full hMeet Case 3 assembly):
- `diagonal_case_excludes_motion` — `DiagonalMotion h ⇒ ∃ d, h ∉ HomOrbitalStab LD (label d)`.
- `diagonal_case_detector_label` — packaged: `DiagonalMotion h ⇒ ∃ β admissible with h ∉ HomOrbitalStab β`.

## Honest ledger

- Every field caller-supplied; no new paper primitive claimed here.
- Two `diagonal_case_*` consumer theorems are **[✓ Lean]**, pure `obtain` + `rw` from
  `separates_diagonal_motion` and `stabilizer_eq`.
- Full hMeet Case 3 finite-meet assembly explicitly deferred.
- Semantics agnostic: no `NormalForm` / `DiagonalCoupling` API imported — the record
  is a pure interface for callers to plug in diagonal-coupling models later.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Downstream unchanged: A73 / A75-A78 all unchanged; A79 is a NEW interface.

## Cross-case parallelism

Case 1 (A76 `SingletonMoveLabelData`) — motion = `h · A ≠ A`, label pair-indexed.
Case 2 (A78 `ProductSplitLabelData`) — motion = `ProductMotion h` predicate, existential over split index.
Case 3 (A79 `DiagonalCouplingLabelData`, this file) — motion = `DiagonalMotion h` predicate, existential over diagonal index.

Cases 2/3 share nearly identical shape; only the field names and paper interpretation
differ. Noi's iter 22 note ("After A79, we reassess whether a unified
`DetectorLabelCaseData` wrapper is worthwhile") anticipates a possible generalisation
to a single case-agnostic wrapper — deferred until case 3 is in.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A79.1 : the caller-packed diagonal-coupling label record. -/

/-- **A79.1 — `DiagonalCouplingLabelData`** (Noi CATCH iter 22): the caller-packed
diagonal-coupling label interface for **hMeet Case 3**.

Every field is caller-supplied; downstream consumers project. Semantically the caller
asserts that a family of diagonal-indexed Hom labels `label d` witness the failure of
"diagonal motions" — those elements `h : LD.H` that exhibit diagonal-coupling motion
across factor pairs. `DiagonalMotion` is carried as a caller predicate; the record is
semantics-agnostic (no `NormalForm` / `DiagonalCoupling` API assumed). -/
structure DiagonalCouplingLabelData {BA : BoolAction} (LD : LocalData BA) where
  /-- The diagonal-direction carrier (paper: labels of diagonal couplings). -/
  DiagDir : Type
  /-- The diagonal-indexed Hom label constructor. -/
  label : DiagDir → HomLabel BA
  /-- The caller-named diagonal-indexed stabilizer form. -/
  DiagStab : DiagDir → Subgroup BA.K0
  /-- The caller predicate marking diagonal-motion elements of `LD.H`. -/
  DiagonalMotion : LD.H → Prop
  /-- **[caller field]**: all diagonal-indexed labels are admissible. -/
  admissible : ∀ d, Admissible LD (label d)
  /-- **[caller field]**: H-relative stabilizer equals the caller-named `DiagStab`. -/
  stabilizer_eq : ∀ d, HomOrbitalStab LD (label d) = DiagStab d
  /-- **[caller field]**: any diagonal-motion `h` is excluded by at least one
  diagonal-indexed stabilizer. -/
  separates_diagonal_motion :
    ∀ (h : LD.H), DiagonalMotion h → ∃ d, (h : BA.K0) ∉ DiagStab d

namespace DiagonalCouplingLabelData

variable {BA : BoolAction} {LD : LocalData BA} (D : DiagonalCouplingLabelData LD)

/-! ### A79.2 : consumer theorem — Case 3 excludes the diagonal motion. -/

/-- **A79.2 — `diagonal_case_excludes_motion`**: for any diagonal-motion `h : LD.H`,
there exists a diagonal index `d` such that `h ∉ HomOrbitalStab LD (label d)`. This
is the "cut" step in the hMeet Case 3 argument: the diagonal family removes `h` from
the finite meet.

Proof: `obtain` a witness `d` from `separates_diagonal_motion`, then rewrite
`HomOrbitalStab LD (label d)` to `DiagStab d` via `stabilizer_eq`. -/
theorem diagonal_case_excludes_motion
    (h : LD.H) (hmotion : D.DiagonalMotion h) :
    ∃ d : D.DiagDir, (h : BA.K0) ∉ HomOrbitalStab LD (D.label d) := by
  obtain ⟨d, hd⟩ := D.separates_diagonal_motion h hmotion
  refine ⟨d, ?_⟩
  rw [D.stabilizer_eq]
  exact hd

/-! ### A79.3 : consumer theorem — Case 3 admissible detector label. -/

/-- **A79.3 — `diagonal_case_detector_label`**: combining `admissible` with
`diagonal_case_excludes_motion`, we get an admissible label whose H-relative
stabilizer excludes the offending diagonal motion. This is the packaged Case 3
"detector label" — paper: "for each diagonal-motion `h`, add β = label(d(h)); its
HomOrbitalStab excludes that motion". -/
theorem diagonal_case_detector_label
    (h : LD.H) (hmotion : D.DiagonalMotion h) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨d, hd⟩ := D.diagonal_case_excludes_motion h hmotion
  exact ⟨D.label d, D.admissible d, hd⟩

end DiagonalCouplingLabelData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
