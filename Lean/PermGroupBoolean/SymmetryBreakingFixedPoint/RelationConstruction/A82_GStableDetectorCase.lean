/-
# RelationConstruction.A82_GStableDetectorCase — G-stability wrapper over A80/A81 detector cases

Iter 25 (Noi CATCH iter 25 correction): A81 gave only the negative direction of
detector separation — `h ∉ HomOrbitalStab β` for `h ∉ LD.G`. To eventually assemble
`MeetStabFamily = LD.G` we need the reverse containment `LD.G ≤ HomOrbitalStab β`
for every chosen label. This file adds the G-stability wrapper that carries and
delivers the reverse containment alongside the existing exclusion.

Deliberately NARROW: G-stability wrapper + coverage wrapper + two pointwise
consumers (each carrying both directions). NO finite-meet extraction, NO Fintype
enumeration, NO `MeetStabFamily = LD.G` assembly. Those remain deferred.

## Design (matches Noi iter 25 correction)

`GStableDetectorLabelCaseData LD`:
- `base : DetectorLabelCaseData LD`
- `G_le_stab : ∀ d, LD.G ≤ base.Stab d`

Consumer `detector_label_with_G_le`:
```
base.Motion h → ∃ β, Admissible LD β ∧ LD.G ≤ HomOrbitalStab LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β
```

Coverage wrapper `GStableDetectorMotionCoverageData LD`:
- `n : ℕ`
- `cases : Fin n → GStableDetectorLabelCaseData LD`
- `covers : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G → ∃ i, (cases i).base.Motion h`

Consumer `exists_detector_label_with_G_le_of_not_mem_G`:
```
∀ (h : LD.H), (h : BA.K0) ∉ LD.G →
  ∃ β, Admissible LD β ∧ LD.G ≤ HomOrbitalStab LD β ∧ (h : BA.K0) ∉ HomOrbitalStab LD β
```

Both consumers use `base.stabilizer_eq` to bridge `Stab` (caller-named) and
`HomOrbitalStab` (canonical) for the reverse containment.

## Honest ledger

- Wrapper structures: caller-supplied `G_le_stab` field; no new paper primitive.
- Two consumers: pure `obtain` + `rw` + delegation to A80/A81's existing consumers.
- NO finite-meet extraction, NO Fintype enumeration, NO `MeetStabFamily = LD.G`.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A76/A78/A79/A80/A81 unchanged; A82 is a NEW G-stable layer on top.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A81_DetectorMotionCoverage

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion

/-! ### A82.1 : the G-stable unified case wrapper. -/

/-- **A82.1 — `GStableDetectorLabelCaseData`** (Noi CATCH iter 25 correction): a
G-stable wrapper over A80 `DetectorLabelCaseData`. Adds the reverse containment
`LD.G ≤ base.Stab d` for every direction `d`, which combined with `base.stabilizer_eq`
gives `LD.G ≤ HomOrbitalStab LD (base.label d)` — the positive direction needed for
future `MeetStabFamily = LD.G` assembly. -/
structure GStableDetectorLabelCaseData {BA : BoolAction} (LD : LocalData BA) where
  /-- The underlying unified case. -/
  base : DetectorLabelCaseData LD
  /-- **[caller field]**: for every direction `d`, `LD.G` is contained in the
  caller-named stabilizer. -/
  G_le_stab : ∀ d, LD.G ≤ base.Stab d

namespace GStableDetectorLabelCaseData

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A82.2 : the G-stability lift to `HomOrbitalStab`. -/

/-- **A82.2 — `G_le_homOrbitalStab`**: the caller-supplied `G_le_stab` lifted through
`base.stabilizer_eq` to give `LD.G ≤ HomOrbitalStab LD (base.label d)`. -/
theorem G_le_homOrbitalStab (D : GStableDetectorLabelCaseData LD) (d : D.base.Dir) :
    LD.G ≤ HomOrbitalStab LD (D.base.label d) := by
  rw [D.base.stabilizer_eq]
  exact D.G_le_stab d

/-! ### A82.3 : the G-stable consumer with both directions. -/

/-- **A82.3 — `detector_label_with_G_le`**: for any motion `h`, produces an admissible
label `β` with both `LD.G ≤ HomOrbitalStab β` (positive direction, from `G_le_stab`)
AND `(h : BA.K0) ∉ HomOrbitalStab β` (negative direction, from A80's `detector_label`).
Uniform packaging that carries both containment directions for future finite-meet
assembly. -/
theorem detector_label_with_G_le
    (D : GStableDetectorLabelCaseData LD)
    (h : LD.H) (hmotion : D.base.Motion h) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧
      LD.G ≤ HomOrbitalStab LD β ∧
      (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨d, hd⟩ := D.base.separates_motion h hmotion
  refine ⟨D.base.label d, D.base.admissible d, D.G_le_homOrbitalStab d, ?_⟩
  rw [D.base.stabilizer_eq]
  exact hd

end GStableDetectorLabelCaseData

/-! ### A82.4 : the G-stable motion-coverage wrapper. -/

/-- **A82.4 — `GStableDetectorMotionCoverageData`** (Noi CATCH iter 25): the G-stable
analogue of A81 `DetectorMotionCoverageData`. Bundles a finite family of G-stable
unified cases with the same coverage guarantee. -/
structure GStableDetectorMotionCoverageData {BA : BoolAction} (LD : LocalData BA) where
  /-- Number of G-stable unified cases. -/
  n : ℕ
  /-- The G-stable unified case family. -/
  cases : Fin n → GStableDetectorLabelCaseData LD
  /-- **[caller field]**: every out-of-G element triggers at least one case's motion. -/
  covers : ∀ (h : LD.H), (h : BA.K0) ∉ LD.G → ∃ i, (cases i).base.Motion h

namespace GStableDetectorMotionCoverageData

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A82.5 : the G-stable pointwise separator consumer. -/

/-- **A82.5 — `exists_detector_label_with_G_le_of_not_mem_G`**: for every `h : LD.H`
with `h ∉ LD.G`, there exists an admissible Hom label `β` such that:
- `LD.G ≤ HomOrbitalStab LD β` (positive direction, from G-stability), AND
- `(h : BA.K0) ∉ HomOrbitalStab LD β` (negative direction, from motion coverage).

Proof: dispatch on `covers` to get a case index `i` and a motion witness, then apply
that G-stable case's `detector_label_with_G_le` consumer. -/
theorem exists_detector_label_with_G_le_of_not_mem_G
    (C : GStableDetectorMotionCoverageData LD)
    (h : LD.H) (hnotG : (h : BA.K0) ∉ LD.G) :
    ∃ β : HomLabel BA,
      Admissible LD β ∧
      LD.G ≤ HomOrbitalStab LD β ∧
      (h : BA.K0) ∉ HomOrbitalStab LD β := by
  obtain ⟨i, hmotion⟩ := C.covers h hnotG
  exact (C.cases i).detector_label_with_G_le h hmotion

end GStableDetectorMotionCoverageData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
