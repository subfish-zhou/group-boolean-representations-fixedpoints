/-
# Q2B2.A87_FullComposition — A86 → A77 → A73 full composition

Iter 30 (Noi CATCH iter 30 direction): pure composition wrappers retiring the old
`DetectorRecord` caller seam. Given a `GStableDetectorMotionCoverageData` plus
`[Fintype outside-G]`, produce (1) `DetectorRecord LD` via A86 → A77 chain,
(2) optional `B2StrongerNoNoSetup LD` bundle constructor, (3) optional top
convenience wrapper that delegates to A73's `q2b2_stronger_no_no_closed` /
`mount1_no_counterexample`.

No new math; pure composition.

## Design (matches iter 30 spec)

1. `detectorRecord_of_gstableCoverage`:
   ```
   inputs: hNF, C, [Fintype outside-G]
   output: DetectorRecord LD
   proof: (detectorCompleteness_of_gstableCoverage C).toDetectorRecord hNF
   ```

2. `setup_of_gstableCoverage`:
   ```
   inputs: hNF, C, [Fintype outside-G], stepOracle, pairShadowK3V4
   output: B2StrongerNoNoSetup LD
   ```
   Fields: detector := (target 1 above), stepOracle, pairShadowK3V4.

3. Top convenience `q2b2_closed_of_gstableCoverage`:
   ```
   inputs: same as (2) + hNoTier1
   output: ∃ β, Admissible ∧ CutsToG (delegate to A73)
   ```
   plus `mount1_no_counterexample_of_gstableCoverage` returning False.

## Honest ledger

- All composition; no new theorem content.
- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A73/A77/A86 unchanged; A87 is a NEW composition layer.
-/

import PermGroupBoolean.Q2nono.Q2B2.A86_DegenerateCombine
import PermGroupBoolean.Q2nono.Q2B2.A73_FinalPaperRecordConstruction

namespace PermGroupBoolean.Q2nono.Q2B2

open FinalPaperRecord

/-! ### A87.1 : DetectorRecord producer from coverage data. -/

/-- **A87.1 — `detectorRecord_of_gstableCoverage`**: A86 → A77 chain. Produce
`DetectorRecord LD` unconditionally from a `GStableDetectorMotionCoverageData` and
a normal-form record, under a single `[Fintype outside-G]` hypothesis. -/
noncomputable def detectorRecord_of_gstableCoverage
    {BA : BoolAction} {LD : LocalData BA}
    (hNF : LocalFactorNormalForm LD)
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}] :
    DetectorRecord LD :=
  (detectorCompleteness_of_gstableCoverage C).toDetectorRecord hNF

/-! ### A87.2 : B2StrongerNoNoSetup producer from coverage data. -/

/-- **A87.2 — `setup_of_gstableCoverage`**: assemble `B2StrongerNoNoSetup LD` from
detector coverage (A87.1) plus caller-supplied `StepOracleRecord` and
`PairShadowK3V4Record`. Pure record construction. -/
noncomputable def setup_of_gstableCoverage
    {BA : BoolAction} {LD : LocalData BA}
    (hNF : LocalFactorNormalForm LD)
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]
    (stepOracle : StepOracleRecord LD)
    (pairShadowK3V4 : PairShadowK3V4Record LD) :
    B2StrongerNoNoSetup LD where
  detector := detectorRecord_of_gstableCoverage hNF C
  stepOracle := stepOracle
  pairShadowK3V4 := pairShadowK3V4

/-! ### A87.3 : top convenience — tier-1 cut from coverage. -/

/-- **A87.3 — `q2b2_closed_of_gstableCoverage`**: end-to-end from
`GStableDetectorMotionCoverageData` + `[Fintype outside-G]` + all A73 sub-records +
`hNoTier1` to the tier-1 cut existential. Delegates to A73
`q2b2_stronger_no_no_closed`. -/
theorem q2b2_closed_of_gstableCoverage
    {BA : BoolAction} {LD : LocalData BA}
    (hNF : LocalFactorNormalForm LD)
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]
    (stepOracle : StepOracleRecord LD)
    (pairShadowK3V4 : PairShadowK3V4Record LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  q2b2_stronger_no_no_closed
    (setup_of_gstableCoverage hNF C stepOracle pairShadowK3V4) hNoTier1

/-! ### A87.4 : top convenience — no-counterexample form. -/

/-- **A87.4 — `mount1_no_counterexample_of_gstableCoverage`**: by-contradiction form
of A87.3, delegating to A73 `mount1_no_counterexample`. -/
theorem mount1_no_counterexample_of_gstableCoverage
    {BA : BoolAction} {LD : LocalData BA}
    (hNF : LocalFactorNormalForm LD)
    (C : GStableDetectorMotionCoverageData LD)
    [Fintype {h : LD.H // (h : BA.K0) ∉ LD.G}]
    (stepOracle : StepOracleRecord LD)
    (pairShadowK3V4 : PairShadowK3V4Record LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False :=
  mount1_no_counterexample
    (setup_of_gstableCoverage hNF C stepOracle pairShadowK3V4) hNoTier1

end PermGroupBoolean.Q2nono.Q2B2
