/-
# RelationConstruction.A86_DegenerateCombine — unconditional DetectorCompletenessRecord producer

Iter 29 (Noi CATCH iter 29 direction): combine A84 (degenerate LD.G = LD.H) + A85
(non-degenerate outside-G nonempty) via `by_cases` on `Nonempty {h : LD.H // h.val ∉ LD.G}`,
producing `DetectorCompletenessRecord LD` unconditionally under `[Fintype outside-G]`.

Uses existing `LocalData.hGsubH : G ≤ H` (from A01) — no extra hypothesis needed;
reverse containment `LD.H ≤ LD.G` in empty branch is derived by contradiction from
`Nonempty` failing.

Deliberately NARROW: only the unconditional `DetectorCompletenessRecord` producer.
A87 (composition to A73) deferred per iter 29 direction.

## Design (matches Noi iter 29 spec)

Input:
- `C : GStableDetectorMotionCoverageData LD`
- `[Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]`

Output: `DetectorCompletenessRecord LD` (unconditional).

Proof:
```
by_cases hne : Nonempty {h : LD.H // (h : BA.K0) ∉ LD.G}
· -- nonempty: use A85
  exact (finiteSeparator_of_gstableCoverage_nonempty C hne).toDetectorCompletenessRecord
· -- empty: prove LD.G = LD.H, use A84
  have hGH : LD.G = LD.H := by
    apply le_antisymm
    · exact LD.hGsubH               -- from LocalData
    · intro x hxH                    -- reverse: LD.H ≤ LD.G
      by_contra hxG
      exact hne ⟨⟨⟨x, hxH⟩, hxG⟩⟩    -- contradiction with `Nonempty`
  exact trivialDetectorCompleteness_of_G_eq_H hGH
```

Note: `LD.hGsubH : LD.G ≤ LD.H` is a field of `LocalData` in `Basic.lean:114`. No new
hypothesis parameter needed.

## Honest ledger

- Uses `Classical.byCases` (via `by_cases`) — standard cone.
- Uses `LD.hGsubH` (existing) + contradiction argument.
- Composes cleanly with A84 / A85 pre-existing outputs.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A73/A75-A85 all unchanged; A86 is a NEW combine utility.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A84_EmptyOutsideGUtility
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A85_FintypeExtraction

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A86.1 : unconditional DetectorCompletenessRecord producer. -/

/-- **A86.1 — `detectorCompleteness_of_gstableCoverage`** (Noi CATCH iter 29):
unconditional combine of A84 (degenerate) and A85 (non-degenerate) under a single
`[Fintype outside-G]` hypothesis. Dispatches on `Nonempty` via `by_cases`:

- Nonempty branch: chain A85 `finiteSeparator_of_gstableCoverage_nonempty` through
  A83's `toDetectorCompletenessRecord`.
- Empty branch: derive `LD.G = LD.H` from `LD.hGsubH` (existing) plus contradiction
  with `¬ Nonempty` (any `x ∈ LD.H \ LD.G` would inhabit the subtype); then use A84
  `trivialDetectorCompleteness_of_G_eq_H`.

The composition A86 → A77 → A73 (into `B2StrongerSymmetryBreakingFixedPointSetup`) is deferred to A87 per
iter 29 direction. -/
noncomputable def detectorCompleteness_of_gstableCoverage
    {BA : BoolAction} {LD : LocalData BA}
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}] :
    DetectorCompletenessRecord LD := by
  by_cases hne : Nonempty {h : LD.H // (h : BA.K0) ∉ LD.G}
  · -- Nonempty branch: use A85 + A83.4
    exact (finiteSeparator_of_gstableCoverage_nonempty C hne).toDetectorCompletenessRecord
  · -- Empty branch: derive LD.G = LD.H then use A84
    have hGH : LD.G = LD.H := by
      apply le_antisymm
      · exact LD.hGsubH
      · intro x hxH
        by_contra hxG
        exact hne ⟨⟨⟨x, hxH⟩, hxG⟩⟩
    exact trivialDetectorCompleteness_of_G_eq_H hGH

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
