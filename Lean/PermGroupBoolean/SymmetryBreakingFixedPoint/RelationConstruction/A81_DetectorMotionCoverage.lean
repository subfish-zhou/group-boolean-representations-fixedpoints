/-
# RelationConstruction.A81_DetectorMotionCoverage — pointwise motion-coverage record over unified cases

Iter 24 (Noi CATCH iter 24 direction): a caller-packed record bundling a finite
collection of unified `DetectorLabelCaseData` cases with the coverage guarantee that
every `h : LD.H \ LD.G` triggers at least one case's `Motion` predicate. Yields the
pointwise separator theorem `∀ h ∉ LD.G, ∃ admissible β with h ∉ HomOrbitalStab β`.

Deliberately NARROW: pointwise coverage only. NOT:
- `MeetStabFamily = LD.G` — needs finite choice/enumeration over `LD.H \ LD.G` and
  Fintype/Finset machinery. Deferred to A82 if flagged.
- Finite separator family extraction — same, deferred.
- Full hMeet assembly — deferred.

## Design (matches Noi iter 24 spec)

`DetectorMotionCoverageData LD`:
- `n : ℕ` — number of unified cases.
- `cases : Fin n → DetectorLabelCaseData LD` — the unified case family.
- `covers : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G → ∃ i, (cases i).Motion h` — every
  out-of-G element triggers at least one case's motion.

Consumer:
- `exists_detector_label_of_not_mem_G : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G →
    ∃ β, Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β`

Proof: `obtain ⟨i, hmotion⟩ := covers h hnotG; exact (cases i).detector_label h hmotion`.

## Honest ledger

- Every field caller-supplied; no new paper primitive.
- Consumer is pure `obtain` + delegation to A80's `detector_label`.
- NO `MeetStabFamily = LD.G` proof, NO finite meet, NO Fintype enumeration.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A76/A78/A79/A80 unchanged; A81 is a NEW record over A80's `DetectorLabelCaseData`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A80_DetectorLabelCaseData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A81.1 : the caller-packed motion-coverage record. -/

/-- **A81.1 — `DetectorMotionCoverageData`** (Noi CATCH iter 24): a caller-packed
record bundling a finite family of unified `DetectorLabelCaseData` cases plus the
coverage guarantee that every `h ∈ LD.H \ LD.G` triggers at least one case's motion.

Semantically the caller is asserting: "hMeet Cases 1/2/3 (or any collection of unified
detector-label cases) together cover every H-element outside G — i.e. the paper's case
analysis is exhaustive on `LD.H \ LD.G`."

The `n : ℕ` field allows any finite arity; typical RelationConstruction usage is `n = 3` for the
three-case analysis, but the record is agnostic. -/
structure DetectorMotionCoverageData {BA : BoolAction} (LD : LocalData BA) where
  /-- Number of unified cases. -/
  n : ℕ
  /-- The unified case family. -/
  cases : Fin n → DetectorLabelCaseData LD
  /-- **[caller field]**: every out-of-G element triggers at least one case's motion. -/
  covers : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G → ∃ i, (cases i).Motion h

namespace DetectorMotionCoverageData

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A81.2 : the pointwise separator consumer theorem. -/

/-- **A81.2 — `exists_detector_label_of_not_mem_G`**: for every `h : LD.H` with
`h ∉ LD.G`, there exists an admissible Hom label `β` whose H-relative stabilizer
excludes `h`. This is the pointwise separator statement — every out-of-G element is
excluded by some unified case's label.

Proof: dispatch on `covers` to get a case index `i` and a motion witness, then
apply that case's `detector_label` consumer. -/
theorem exists_detector_label_of_not_mem_G
    (C : DetectorMotionCoverageData LD)
    (h : LD.H) (hnotG : (h : BA.K0) ∉ LD.G) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨i, hmotion⟩ := C.covers h hnotG
  exact (C.cases i).detector_label h hmotion

end DetectorMotionCoverageData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
