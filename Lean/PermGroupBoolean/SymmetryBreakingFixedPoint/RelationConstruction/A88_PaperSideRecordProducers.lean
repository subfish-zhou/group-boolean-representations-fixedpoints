/-
# RelationConstruction.A88_PaperSideRecordProducers — concrete paper-side setup + 5 producers

Iter 31 (Noi 2026-07-01 paper-side final record producers direction): bundle A87's
five caller records into a single concrete paper-side setup record
`B2ConcretePaperSetup LD`, and expose 5 pure projection producers plus one final
end-to-end composition theorem `mount1_no_counterexample_of_concretePaperSetup`.

## HONEST NOTE ON SCHEMA (八千代 audit, iter 31)

Noi's §0 sketch used 7 concept names that do NOT currently exist in the Lean
codebase: `FirstFaithfulResidualAction`, `CleanReserveBank`, `ReserveHallAbundance`,
`SingletonMoveCase`, `ProductSplitMotionCase`, `DiagonalCouplingMotionCase`,
`PairShadowNonrecoverableClassifier`. Grep-verified 0 matches in `PermGroupBoolean/`.

The honest path — used here — is to bundle A87's five ALREADY-CONSTRUCTED caller
records (motion coverage, step oracle, pair-shadow-K3-V4, normal form) plus
finiteness/decidability instances on `BA.K0`. Each of the 5 producers is then a
pure field projection (or `infer_instance` from the finiteness fields), NOT a
paper theorem re-proof of unformalized building blocks.

This means: `B2ConcretePaperSetup` here is an INTERFACE REPACKAGING of A87's
caller seams — it says "the paper has produced these five records; here they are
in one record". It does NOT claim to formalize the paper reduction from more
primitive first-faithful/reserve-bank/motion-classifier data. That deeper layer
remains genuine paper-side content and is NOT introduced as new fields whose
Lean types don't exist.

If future Lean formalization adds `FirstFaithfulResidualAction` etc. as real
structures, `B2ConcretePaperSetup` can be UPGRADED — its consumers (the 5
producers and A88.7 top theorem) will stay compatible since they only project
existing A87-shaped fields.

## Design

- `B2ConcretePaperSetup LD` — 7 fields:
  1. `fintypeK0 : Fintype BA.K0`
  2. `decEqK0 : DecidableEq BA.K0`
  3. `decMemG : DecidablePred (fun x : BA.K0 => x ∈ LD.G)`
  4. `normalForm : LocalFactorNormalForm LD`
  5. `motionCoverage : GStableDetectorMotionCoverageData LD`
  6. `stepOracle : StepOraclePaperData LD`  (= `StepOracleRecord LD`)
  7. `pairShadowK3V4 : PairShadowK3V4Record LD`

- 5 producers:
  1. `outsideGFintype_of_setup` — instance from (1)+(2)+(3), `infer_instance`.
  2. `hNF_of_setup` — projection of (4).
  3. `gstableCoverage_of_setup` — projection of (5).
  4. `stepOracle_of_setup` — projection of (6).
  5. `pairShadowK3V4_of_setup` — projection of (7).

- Final composition:
  `mount1_no_counterexample_of_concretePaperSetup S hNoTier1 : False` —
  applies A87.4 with the 4 projections + `letI` from the fintype instance.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- A87 unchanged; A88 is a NEW record + pure projections + one composition theorem.
- All 5 producer surfaces match names in Noi's §6 spec.
- Cert count unchanged at 18.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A87_FullComposition

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open FinalPaperRecord

/-! ### A88.1 : the concrete paper-side setup record. -/

/-- **A88.1 — `B2ConcretePaperSetup`** (Noi 2026-07-01 paper-side direction, honest
form): bundle A87's five caller records + finiteness / decidability instances on
`BA.K0`. Each field is either a Mathlib finiteness/decidability class or an
already-constructed A87-shaped record; no unformalized paper primitive is claimed. -/
structure B2ConcretePaperSetup {BA : BoolAction} (LD : LocalData BA) : Type _ where
  /-- **[finiteness field]**: `BA.K0` is a finite type. -/
  fintypeK0 : Fintype BA.K0
  /-- **[decidability field]**: `BA.K0` has decidable equality. -/
  decEqK0 : DecidableEq BA.K0
  /-- **[decidability field]**: membership in `LD.G` is decidable. -/
  decMemG : DecidablePred (fun x : BA.K0 => x ∈ LD.G)
  /-- **[caller field]**: paper normal-form record. -/
  normalForm : LocalFactorNormalForm LD
  /-- **[caller field]**: G-stable detector motion coverage record (A82). -/
  motionCoverage : GStableDetectorMotionCoverageData LD
  /-- **[caller field]**: paper step-oracle three-way dispatch data (A71/A73). -/
  stepOracle : StepOracleRecord LD
  /-- **[caller field]**: pair-shadow / K3 / V4 block record (A73). -/
  pairShadowK3V4 : PairShadowK3V4Record LD

namespace B2ConcretePaperSetup

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A88.2 : Fintype outside-G instance from setup. -/

/-- **A88.2 — `outsideGFintype_of_setup`**: derive `Fintype` on the outside-G
subtype from the setup's `fintypeK0` + `decEqK0` + `decMemG` fields. Pure
`infer_instance` after `letI`-registering the three finiteness/decidability
instances. -/
noncomputable instance outsideGFintype_of_setup (S : B2ConcretePaperSetup LD) :
    Fintype {h : LD.H // (h : BA.K0) ∉ LD.G} := by
  classical
  letI : Fintype BA.K0 := S.fintypeK0
  letI : DecidableEq BA.K0 := S.decEqK0
  letI : DecidablePred (fun x : BA.K0 => x ∈ LD.G) := S.decMemG
  infer_instance

/-! ### A88.3 : `hNF` producer — projection of `normalForm` field. -/

/-- **A88.3 — `hNF_of_setup`**: pure projection of the `normalForm` field. -/
def hNF_of_setup (S : B2ConcretePaperSetup LD) : LocalFactorNormalForm LD :=
  S.normalForm

/-! ### A88.4 : `gstableCoverage` producer — projection of `motionCoverage` field. -/

/-- **A88.4 — `gstableCoverage_of_setup`**: pure projection of the `motionCoverage`
field. -/
def gstableCoverage_of_setup (S : B2ConcretePaperSetup LD) :
    GStableDetectorMotionCoverageData LD :=
  S.motionCoverage

/-! ### A88.5 : `stepOracle` producer — projection of `stepOracle` field. -/

/-- **A88.5 — `stepOracle_of_setup`**: pure projection of the `stepOracle` field. -/
def stepOracle_of_setup (S : B2ConcretePaperSetup LD) : StepOracleRecord LD :=
  S.stepOracle

/-! ### A88.6 : `pairShadowK3V4` producer — projection of `pairShadowK3V4` field. -/

/-- **A88.6 — `pairShadowK3V4_of_setup`**: pure projection of the `pairShadowK3V4`
field. -/
def pairShadowK3V4_of_setup (S : B2ConcretePaperSetup LD) :
    PairShadowK3V4Record LD :=
  S.pairShadowK3V4

end B2ConcretePaperSetup

/-! ### A88.7 : final setup composition — assemble `B2StrongerSymmetryBreakingFixedPointSetup`. -/

/-- **A88.7 — `setup_of_concretePaperSetup`**: apply A87.2 with the 4 projections
+ `letI`-registered fintype instance. Pure composition. -/
noncomputable def setup_of_concretePaperSetup
    {BA : BoolAction} {LD : LocalData BA}
    (S : B2ConcretePaperSetup LD) : B2StrongerSymmetryBreakingFixedPointSetup LD := by
  letI : Fintype {h : LD.H // (h : BA.K0) ∉ LD.G} :=
    B2ConcretePaperSetup.outsideGFintype_of_setup S
  exact setup_of_gstableCoverage
    (B2ConcretePaperSetup.hNF_of_setup S)
    (B2ConcretePaperSetup.gstableCoverage_of_setup S)
    (B2ConcretePaperSetup.stepOracle_of_setup S)
    (B2ConcretePaperSetup.pairShadowK3V4_of_setup S)

/-! ### A88.8 : end-to-end no-counterexample theorem from concrete setup. -/

/-- **A88.8 — `mount1_no_counterexample_of_concretePaperSetup`** (Noi 2026-07-01 §6
final): end-to-end sub-MOUNT-1 stronger-symmetry-breaking fixed-point closure consuming ONLY the concrete
paper-side setup `S : B2ConcretePaperSetup LD` and `hNoTier1`. Delegates to A87.4
after `letI`-registering the Fintype instance from A88.2. -/
theorem mount1_no_counterexample_of_concretePaperSetup
    {BA : BoolAction} {LD : LocalData BA}
    (S : B2ConcretePaperSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False := by
  letI : Fintype {h : LD.H // (h : BA.K0) ∉ LD.G} :=
    B2ConcretePaperSetup.outsideGFintype_of_setup S
  exact mount1_no_counterexample_of_gstableCoverage
    (B2ConcretePaperSetup.hNF_of_setup S)
    (B2ConcretePaperSetup.gstableCoverage_of_setup S)
    (B2ConcretePaperSetup.stepOracle_of_setup S)
    (B2ConcretePaperSetup.pairShadowK3V4_of_setup S)
    hNoTier1

/-! ### A88.9 : tier-1 cut existential form from concrete setup. -/

/-- **A88.9 — `relationConstruction_closed_of_concretePaperSetup`**: existential-cut form of A88.8,
delegating to A87.3. Consumes only the concrete paper-side setup + `hNoTier1`. -/
theorem relationConstruction_closed_of_concretePaperSetup
    {BA : BoolAction} {LD : LocalData BA}
    (S : B2ConcretePaperSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  letI : Fintype {h : LD.H // (h : BA.K0) ∉ LD.G} :=
    B2ConcretePaperSetup.outsideGFintype_of_setup S
  exact relationConstruction_closed_of_gstableCoverage
    (B2ConcretePaperSetup.hNF_of_setup S)
    (B2ConcretePaperSetup.gstableCoverage_of_setup S)
    (B2ConcretePaperSetup.stepOracle_of_setup S)
    (B2ConcretePaperSetup.pairShadowK3V4_of_setup S)
    hNoTier1

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
