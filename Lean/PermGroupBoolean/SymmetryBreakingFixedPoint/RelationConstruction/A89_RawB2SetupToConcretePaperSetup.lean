/-
# RelationConstruction.A89_RawB2SetupToConcretePaperSetup — raw B2 local setup + producers into A88

Iter 32 (Noi 2026-07-01 "field producers complete" direction, honest form):
compress A88's `B2ConcretePaperSetup` field pack into a lower-level raw
`RawB2LocalSetup LD` record built from paper primitives + a universal G-stable
detector family, plus 5 producers projecting into A88 and one top theorem
`mount1_no_counterexample_of_raw` consuming only `(R : RawB2LocalSetup LD) +
hNoTier1`.

## HONEST AUDIT (八千代, iter 32)

Grepped Noi's raw-setup schema against current codebase:

- `SeparatedFirstFaithfulLayer` — EXISTS (CellLayer.lean).
- `HomOrbitalStab` — EXISTS (A59_MultiTagFusionInterface.lean).
- `LocalFactorNormalForm` — EXISTS (LocalNormalForm.lean).
- `HasTwoPrivateMarkers` / `NaiveRecoverableColors` — EXIST (A58).
- `StepOraclePaperData` / `StepOracleRecord` — EXIST (A71/A73).
- `PairShadowObstructionExists` — EXISTS (A60).
- `PairShadowK3V4Record` — EXISTS (A73).

MISSING from Noi's schema draft:
- `MarkerNeed LD δ next` — does NOT exist.
- `NonrecoverablePair LD δ next` — does NOT exist.
- `obstructionExists_of_raw` — no such lemma; Noi §5.1 hand-waves this from
  "A64/A71 yields an obstruction under hNoTier1" but no such extraction exists
  in current A87 path (A87 path is coverage → detector → setup → False; it does
  NOT expose the obstruction as a data extract).

## Design decisions

1. `firstFaithful` field is DROPPED (Noi §0 marks it "final paper theorem
   boundary", but §3 `universalDetectorCase` uses ONLY `label / label_admissible
   / label_G_le / label_separates`, never `firstFaithful`; keeping it would be
   unused ballast). If future need arises, add it back.

2. `privateMarkerPair` field REPLACED with direct `stepOracleDispatch : ∀ δ
   next, NaiveRecoverableColors LD δ next ⊕ HasTwoPrivateMarkers LD δ next ⊕
   PLift (PairShadowObstructionExists LD δ next)`. This is exactly the field of
   `StepOraclePaperData` — the raw setup carries the full three-way dispatch
   directly, avoiding the `MarkerNeed`/`NonrecoverablePair` primitives that do
   not exist.

3. `pairShadowFromNonrecoverable` field DROPPED (same reason as (2)).

4. `k3v4_of_obstruction` field DROPPED (Noi §5.3 acknowledges it needs
   `obstructionExists_of_raw` which does not exist in current codebase). Instead
   the raw setup carries `pairShadowK3V4 : PairShadowK3V4Record LD` as a direct
   caller-supplied A87-shape field. This is a modest regression from Noi's
   compression goal, but it is the honest option given current API. If a future
   iteration formalizes obstruction extraction from A87 path, this can be
   upgraded.

5. `Ω₀` / `fintypeΩ₀` / `decEqΩ₀` fields DROPPED — the CellLayer already
   requires `L.Ω₀` and provides `L.fintypeΩ₀`, `L.decEqΩ₀` as fields; adding
   them to `RawB2LocalSetup` would be redundant packaging. The `layer` field
   already carries them.

## Retained schema

```lean
structure RawB2LocalSetup {BA : BoolAction} (LD : LocalData BA) : Type _ where
  -- finite action layer
  fintypeK0 : Fintype BA.K0
  decEqK0 : DecidableEq BA.K0
  decMemG : DecidablePred (fun x : BA.K0 => x ∈ LD.G)

  -- normalized first faithful layer (already carries Ω₀ + finiteness)
  layer : SeparatedFirstFaithfulLayer LD

  -- finite detector universe with G-stable separating admissible labels
  Det : Type
  fintypeDet : Fintype Det
  label : Det → HomLabel BA
  label_admissible : ∀ d, Admissible LD (label d)
  label_G_le : ∀ d, LD.G ≤ MultiTagFusion.HomOrbitalStab LD (label d)
  label_separates : ∀ h : LD.H, (h : BA.K0) ∉ LD.G →
    ∃ d, (h : BA.K0) ∉ MultiTagFusion.HomOrbitalStab LD (label d)

  -- normal form produced by B2 normalization
  normalForm : LocalFactorNormalForm LD

  -- full step-oracle dispatch (three-way finite trichotomy)
  stepOracleDispatch : ∀ δ next : HomLabel BA,
    NaiveRecoverableColors LD δ next ⊕
    HasTwoPrivateMarkers LD δ next ⊕
    PLift (PairShadowObstructionExists LD δ next)

  -- pair-shadow K3/V4 record (Whitney + A39 + A40/A47 already in Cert boundary)
  pairShadowK3V4 : PairShadowK3V4Record LD
```

## Producers (all pure projections / A82 assembly)

- `outsideGFintype_of_raw` — `letI` × 3 + `infer_instance`.
- `hNF_of_raw` — projection of `normalForm`.
- `universalDetectorCase_of_raw` — assemble `GStableDetectorLabelCaseData` from
  `Det`/`label`/`label_admissible`/`label_G_le`/`label_separates`, using
  `Stab := HomOrbitalStab LD (label d)` (then `stabilizer_eq := rfl`).
- `gstableCoverage_of_raw` — `n := 1`, `cases := const universalDetectorCase`,
  `covers` via `Motion h := (h : BA.K0) ∉ LD.G` matching hypothesis directly.
- `stepOracle_of_raw` — pack `stepOracleDispatch` into `StepOraclePaperData`.
- `pairShadowK3V4_of_raw` — projection of `pairShadowK3V4`.
- `toConcretePaperSetup` — assemble `B2ConcretePaperSetup LD` from all fields.
- `mount1_no_counterexample_of_raw` — delegate to A88.7.
- `relationConstruction_closed_of_raw` — delegate to A88.8.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count unchanged at 18.
- A88 unchanged; A89 is a NEW compression layer projecting into A88.
- Compression: A88 requires `motionCoverage : GStableDetectorMotionCoverageData LD`
  (which itself needs `n / cases / covers` construction); A89 packs its
  construction into a lower-level `Det / label / label_admissible / label_G_le /
  label_separates` block with `n=1` universal detector family.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A88_PaperSideRecordProducers
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.CellLayer

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion VennFusion PairShadowObstructionInterface FinalPaperRecord

/-! ### A89.1 : the raw B2 local setup record. -/

/-- **A89.1 — `RawB2LocalSetup`** (Noi 2026-07-01 field-producers-complete direction,
八千代 honest form): a raw paper-side record built from finite-action + separated
first-faithful layer + universal G-stable detector family + normal form + full
step-oracle dispatch + K3/V4 pair-shadow record. Projections into A88's
`B2ConcretePaperSetup` are pure. -/
structure RawB2LocalSetup {BA : BoolAction} (LD : LocalData BA) : Type _ where
  /-- **[finiteness]**: `BA.K0` is finite. -/
  fintypeK0 : Fintype BA.K0
  /-- **[decidability]**: `BA.K0` has decidable equality. -/
  decEqK0 : DecidableEq BA.K0
  /-- **[decidability]**: membership in `LD.G` is decidable. -/
  decMemG : DecidablePred (fun x : BA.K0 => x ∈ LD.G)
  /-- **[caller field]**: the separated first-faithful layer. Carries `Ω₀`,
  `fintypeΩ₀`, `decEqΩ₀` internally. -/
  layer : SeparatedFirstFaithfulLayer LD
  /-- **[caller field]**: finite detector universe. -/
  Det : Type
  /-- **[caller field]**: `Det` is finite. -/
  fintypeDet : Fintype Det
  /-- **[caller field]**: detector-indexed Hom label. -/
  label : Det → HomLabel BA
  /-- **[caller field]**: every detector label is admissible. -/
  label_admissible : ∀ d, Admissible LD (label d)
  /-- **[caller field]**: G-stability — `LD.G` sits inside every detector label's
  `HomOrbitalStab`. -/
  label_G_le : ∀ d, LD.G ≤ HomOrbitalStab LD (label d)
  /-- **[caller field]**: separation — every `h ∈ H \ G` is excluded by at
  least one detector label's `HomOrbitalStab`. -/
  label_separates : ∀ h : LD.H, (h : BA.K0) ∉ LD.G →
    ∃ d, (h : BA.K0) ∉ HomOrbitalStab LD (label d)
  /-- **[caller field]**: paper normal form. -/
  normalForm : LocalFactorNormalForm LD
  /-- **[caller field]**: full step-oracle three-way dispatch (naive / marker /
  pair-shadow obstruction). Equivalent to the sole field of `StepOraclePaperData`. -/
  stepOracleDispatch : ∀ δ next : HomLabel BA,
    NaiveRecoverableColors LD δ next ⊕
    HasTwoPrivateMarkers LD δ next ⊕
    PLift (PairShadowObstructionExists LD δ next)
  /-- **[caller field]**: pair-shadow / K3 / V4 block record. -/
  pairShadowK3V4 : PairShadowK3V4Record LD

namespace RawB2LocalSetup

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A89.2 : Fintype outside-G instance from raw setup. -/

/-- **A89.2 — `outsideGFintype_of_raw`**: derive `Fintype` on the outside-G
subtype from the raw setup's finiteness + decidability fields. -/
noncomputable instance outsideGFintype_of_raw (R : RawB2LocalSetup LD) :
    Fintype {h : LD.H // (h : BA.K0) ∉ LD.G} := by
  classical
  letI : Fintype BA.K0 := R.fintypeK0
  letI : DecidableEq BA.K0 := R.decEqK0
  letI : DecidablePred (fun x : BA.K0 => x ∈ LD.G) := R.decMemG
  infer_instance

/-! ### A89.3 : `hNF` producer — projection of `normalForm`. -/

/-- **A89.3 — `hNF_of_raw`**: pure projection. -/
def hNF_of_raw (R : RawB2LocalSetup LD) : LocalFactorNormalForm LD :=
  R.normalForm

/-! ### A89.4 : universal G-stable detector case from raw setup. -/

/-- **A89.4 — `universalDetectorCase_of_raw`** (Noi §3 main compression):
assemble a single `GStableDetectorLabelCaseData LD` from the raw setup's
detector universe. `Motion h := (h : BA.K0) ∉ LD.G`, `Stab d :=
HomOrbitalStab LD (label d)`, so `stabilizer_eq := rfl`. -/
noncomputable def universalDetectorCase_of_raw (R : RawB2LocalSetup LD) :
    GStableDetectorLabelCaseData LD where
  base :=
    { Dir := R.Det
      label := R.label
      Stab := fun d => HomOrbitalStab LD (R.label d)
      Motion := fun h => (h : BA.K0) ∉ LD.G
      admissible := R.label_admissible
      stabilizer_eq := fun _ => rfl
      separates_motion := R.label_separates }
  G_le_stab := by
    intro d
    have := R.label_G_le d
    -- Stab d = HomOrbitalStab LD (label d) by definition, so this is immediate
    exact this

/-! ### A89.5 : `gstableCoverage` producer — one-case coverage. -/

/-- **A89.5 — `gstableCoverage_of_raw`**: bundle the universal G-stable
detector case into a `GStableDetectorMotionCoverageData LD` with `n=1`. -/
noncomputable def gstableCoverage_of_raw (R : RawB2LocalSetup LD) :
    GStableDetectorMotionCoverageData LD where
  n := 1
  cases := fun _ => universalDetectorCase_of_raw R
  covers := by
    intro h hnotG
    exact ⟨0, hnotG⟩

/-! ### A89.6 : `stepOracle` producer — pack dispatch into `StepOraclePaperData`. -/

/-- **A89.6 — `stepOracle_of_raw`**: pack the raw setup's dispatch field into
`StepOracleRecord LD` (= `StepOraclePaperData LD`). -/
noncomputable def stepOracle_of_raw (R : RawB2LocalSetup LD) :
    StepOracleRecord LD :=
  { naive_or_marker_or_obstruction := R.stepOracleDispatch }

/-! ### A89.7 : `pairShadowK3V4` producer — projection. -/

/-- **A89.7 — `pairShadowK3V4_of_raw`**: pure projection. -/
def pairShadowK3V4_of_raw (R : RawB2LocalSetup LD) : PairShadowK3V4Record LD :=
  R.pairShadowK3V4

end RawB2LocalSetup

/-! ### A89.8 : assemble `B2ConcretePaperSetup` from raw setup. -/

/-- **A89.8 — `toConcretePaperSetup`**: assemble A88's `B2ConcretePaperSetup LD`
from raw setup via 6 projections. -/
noncomputable def toConcretePaperSetup {BA : BoolAction} {LD : LocalData BA}
    (R : RawB2LocalSetup LD) : B2ConcretePaperSetup LD where
  fintypeK0 := R.fintypeK0
  decEqK0 := R.decEqK0
  decMemG := R.decMemG
  normalForm := RawB2LocalSetup.hNF_of_raw R
  motionCoverage := RawB2LocalSetup.gstableCoverage_of_raw R
  stepOracle := RawB2LocalSetup.stepOracle_of_raw R
  pairShadowK3V4 := RawB2LocalSetup.pairShadowK3V4_of_raw R

/-! ### A89.9 : end-to-end no-counterexample from raw setup. -/

/-- **A89.9 — `mount1_no_counterexample_of_raw`**: end-to-end sub-MOUNT-1
stronger-symmetry-breaking fixed-point closure consuming ONLY `(R : RawB2LocalSetup LD) + hNoTier1`.
Delegates to A88.8 via `toConcretePaperSetup`. -/
theorem mount1_no_counterexample_of_raw
    {BA : BoolAction} {LD : LocalData BA}
    (R : RawB2LocalSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False :=
  mount1_no_counterexample_of_concretePaperSetup (toConcretePaperSetup R) hNoTier1

/-! ### A89.10 : tier-1 cut existential from raw setup. -/

/-- **A89.10 — `relationConstruction_closed_of_raw`**: existential-cut form of A89.9, delegating
to A88.9. -/
theorem relationConstruction_closed_of_raw
    {BA : BoolAction} {LD : LocalData BA}
    (R : RawB2LocalSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  relationConstruction_closed_of_concretePaperSetup (toConcretePaperSetup R) hNoTier1

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
