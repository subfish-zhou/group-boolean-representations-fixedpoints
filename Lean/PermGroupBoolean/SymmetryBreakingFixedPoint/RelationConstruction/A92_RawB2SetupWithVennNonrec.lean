/-
# RelationConstruction.A92_RawB2SetupWithVennNonrec — additive A89 upgrade replacing caller
  `pairShadowK3V4` with a producer-side `VennNonrecoverablePairHypotheses` witness

Iter 34 (乃依 2026-07-02 A91-next-step-decision direction (a), 八千代 additive
migration per 乃依 §"A89 upgrade exact recommendation").

## Purpose

Land the A89 upgrade path A91.6 opened, **without** touching A89's stable surface.
`RawB2LocalSetup` still exposes `pairShadowK3V4 : PairShadowK3V4Record LD` as a
caller field; A92 exposes a parallel record where the pair-shadow K3/V4 data is
DERIVED from a `VennNonrecoverablePairHypotheses` witness via the A91 composed
producer chain

```text
VennNonrecoverablePairHypotheses
  → VennNonrecoverablePair                          -- A91.5
  → PairShadowK3V4Record                            -- A90 consumer
```

so callers can supply upstream Venn-nonrecoverability witnesses instead of a
pre-assembled `PairShadowK3V4Record`.

## Design (乃依 §"A89 upgrade exact recommendation")

- **Additive, not destructive**: A89's `RawB2LocalSetup` remains the stable
  consumer surface. A92 introduces `RawB2LocalSetupWithVennNonrec` alongside.
- **Flatten discipline preserved** (乃依 §"One concrete caution"): all 13 A89
  fields except `pairShadowK3V4` are re-declared flat in `RawB2LocalSetupWithVennNonrec`
  — no nested `base : RawB2LocalSetupCore` sub-record inference friction.
- **New Venn producer entry** replaces the one dropped field with 3 fields:
  `β₁ : HomLabel BA`, `β₂ : HomLabel BA`, and `vennNonrec :
  VennNonrecoverablePairHypotheses LD β₁ β₂`.
- **Bridge**: `toRawB2LocalSetup` projects `RawB2LocalSetupWithVennNonrec` back
  into A89's `RawB2LocalSetup` by copying all shared fields and deriving
  `pairShadowK3V4 := pairShadowK3V4_from_vennNonrecoverableHypotheses vennNonrec`.
- **End-to-end**: `mount1_no_counterexample_of_rawWithVennNonrec` and
  `relationConstruction_closed_of_rawWithVennNonrec` chain through `toRawB2LocalSetup` to A89's
  `mount1_no_counterexample_of_raw` / `relationConstruction_closed_of_raw`. Zero new math content
  — pure record-wiring bridge.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count UNCHANGED at 18.
- No new mathematical content: `pairShadowK3V4_from_vennNonrecoverableHypotheses`
  is the A91.6 composed producer; A92 is pure caller-side record surgery.
- A89's `RawB2LocalSetup` stays unchanged — no risk of destabilizing downstream
  consumers (A88 chain, `relationConstruction_closed_of_raw`, etc.).
- Whether to later swap `RawB2LocalSetup.pairShadowK3V4` for the new form
  (destructive step 乃依 §"Step A89.2") is deferred to a future iter once A92 is
  proven consumable end-to-end.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A89_RawB2SetupToConcretePaperSetup
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A91_VennNonrecoverablePairProducer

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open MultiTagFusion VennFusion PairShadowObstructionInterface FinalPaperRecord

/-! ### A92.1 : raw B2 local setup with Venn-nonrecoverable-hypotheses field. -/

/-- **A92.1 — `RawB2LocalSetupWithVennNonrec`** (乃依 2026-07-02 A91-next-step-decision
§"A89 upgrade exact recommendation" Step A89.1): additive A89 upgrade where the
`pairShadowK3V4` caller field is replaced by 3 new fields exposing the A91 producer
entry point:

* `β₁ β₂ : HomLabel BA` — the pair whose Venn fusion fails.
* `vennNonrec : VennNonrecoverablePairHypotheses LD β₁ β₂` — the bundled
  Venn-nonrecoverability hypotheses (Layer-1 quotient data + Layer-2 residual data
  + fusion-failure + 6 paper Props). See A91.4.

All other 13 fields from A89 `RawB2LocalSetup` are re-exposed flat, matching the
A89 shape one-for-one. Bridge `toRawB2LocalSetup` (below) derives A89's
`pairShadowK3V4` from `vennNonrec` via `pairShadowK3V4_from_vennNonrecoverableHypotheses`
(A91.6). -/
structure RawB2LocalSetupWithVennNonrec {BA : BoolAction} (LD : LocalData BA) :
    Type _ where
  /-- **[finiteness]**: `BA.K0` is finite. -/
  fintypeK0 : Fintype BA.K0
  /-- **[decidability]**: `BA.K0` has decidable equality. -/
  decEqK0 : DecidableEq BA.K0
  /-- **[decidability]**: membership in `LD.G` is decidable. -/
  decMemG : DecidablePred (fun x : BA.K0 => x ∈ LD.G)
  /-- **[caller field]**: the separated first-faithful layer. -/
  layer : SeparatedFirstFaithfulLayer LD
  /-- **[caller field]**: finite detector universe. -/
  Det : Type
  /-- **[caller field]**: `Det` is finite. -/
  fintypeDet : Fintype Det
  /-- **[caller field]**: detector-indexed Hom label. -/
  label : Det → HomLabel BA
  /-- **[caller field]**: every detector label is admissible. -/
  label_admissible : ∀ d, Admissible LD (label d)
  /-- **[caller field]**: G-stability of every detector label. -/
  label_G_le : ∀ d, LD.G ≤ HomOrbitalStab LD (label d)
  /-- **[caller field]**: separation via detector labels. -/
  label_separates : ∀ h : LD.H, (h : BA.K0) ∉ LD.G →
    ∃ d, (h : BA.K0) ∉ HomOrbitalStab LD (label d)
  /-- **[caller field]**: paper normal form. -/
  normalForm : LocalFactorNormalForm LD
  /-- **[caller field]**: full step-oracle three-way dispatch. -/
  stepOracleDispatch : ∀ δ next : HomLabel BA,
    NaiveRecoverableColors LD δ next ⊕
    HasTwoPrivateMarkers LD δ next ⊕
    PLift (PairShadowObstructionExists LD δ next)
  /-- **[NEW field]**: first color of the Venn-nonrecoverable pair. -/
  β₁ : HomLabel BA
  /-- **[NEW field]**: second color of the Venn-nonrecoverable pair. -/
  β₂ : HomLabel BA
  /-- **[NEW field]**: bundled Venn-nonrecoverable-pair hypotheses. Replaces
  A89's caller-supplied `pairShadowK3V4 : PairShadowK3V4Record LD`. The
  downstream `pairShadowK3V4` value is derived via
  `pairShadowK3V4_from_vennNonrecoverableHypotheses` in `toRawB2LocalSetup`. -/
  vennNonrec : VennNonrecoverablePairHypotheses LD β₁ β₂

namespace RawB2LocalSetupWithVennNonrec

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A92.2 : bridge back to A89 `RawB2LocalSetup`. -/

/-- **A92.2 — `toRawB2LocalSetup`** (乃依 §"A89 upgrade exact recommendation"
Step A89.1 bridge): project `RawB2LocalSetupWithVennNonrec` into A89's
`RawB2LocalSetup` by copying all 13 shared fields and deriving
`pairShadowK3V4` from `vennNonrec` via the A91.6 composed producer. Pure record
projection — no new mathematical content. -/
noncomputable def toRawB2LocalSetup (R : RawB2LocalSetupWithVennNonrec LD) :
    RawB2LocalSetup LD where
  fintypeK0 := R.fintypeK0
  decEqK0 := R.decEqK0
  decMemG := R.decMemG
  layer := R.layer
  Det := R.Det
  fintypeDet := R.fintypeDet
  label := R.label
  label_admissible := R.label_admissible
  label_G_le := R.label_G_le
  label_separates := R.label_separates
  normalForm := R.normalForm
  stepOracleDispatch := R.stepOracleDispatch
  pairShadowK3V4 := pairShadowK3V4_from_vennNonrecoverableHypotheses R.vennNonrec

/-! ### A92.3 : `pairShadowK3V4` producer — composed derivation. -/

/-- **A92.3 — `pairShadowK3V4_of_rawWithVennNonrec`**: the derived `PairShadowK3V4Record
LD` for a Venn-nonrec-carrying raw setup. Equal to
`pairShadowK3V4_from_vennNonrecoverableHypotheses R.vennNonrec` (via
`RawB2LocalSetup.pairShadowK3V4_of_raw` applied to the bridge). Convenience alias
for downstream consumers. -/
noncomputable def pairShadowK3V4_of_rawWithVennNonrec
    (R : RawB2LocalSetupWithVennNonrec LD) : PairShadowK3V4Record LD :=
  RawB2LocalSetup.pairShadowK3V4_of_raw (toRawB2LocalSetup R)

/-! ### A92.4 : `toConcretePaperSetup` — composed through bridge. -/

/-- **A92.4 — `toConcretePaperSetup_ofRawWithVennNonrec`**: assemble A88's
`B2ConcretePaperSetup` from a Venn-nonrec-carrying raw setup. Composed as
`A89.toConcretePaperSetup ∘ toRawB2LocalSetup`. -/
noncomputable def toConcretePaperSetup_ofRawWithVennNonrec
    (R : RawB2LocalSetupWithVennNonrec LD) : B2ConcretePaperSetup LD :=
  PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.toConcretePaperSetup (toRawB2LocalSetup R)

end RawB2LocalSetupWithVennNonrec

/-! ### A92.5 : end-to-end no-counterexample from Venn-nonrec raw setup. -/

/-- **A92.5 — `mount1_no_counterexample_of_rawWithVennNonrec`**: end-to-end
sub-MOUNT-1 stronger-symmetry-breaking fixed-point closure consuming ONLY
`(R : RawB2LocalSetupWithVennNonrec LD) + hNoTier1`. Delegates to A89.9
`mount1_no_counterexample_of_raw` via `toRawB2LocalSetup`. Zero new math. -/
theorem mount1_no_counterexample_of_rawWithVennNonrec
    {BA : BoolAction} {LD : LocalData BA}
    (R : RawB2LocalSetupWithVennNonrec LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False :=
  mount1_no_counterexample_of_raw (RawB2LocalSetupWithVennNonrec.toRawB2LocalSetup R)
    hNoTier1

/-! ### A92.6 : tier-1 cut existential from Venn-nonrec raw setup. -/

/-- **A92.6 — `relationConstruction_closed_of_rawWithVennNonrec`**: existential-cut form of A92.5,
delegating to A89.10 `relationConstruction_closed_of_raw` via `toRawB2LocalSetup`. -/
theorem relationConstruction_closed_of_rawWithVennNonrec
    {BA : BoolAction} {LD : LocalData BA}
    (R : RawB2LocalSetupWithVennNonrec LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  relationConstruction_closed_of_raw (RawB2LocalSetupWithVennNonrec.toRawB2LocalSetup R) hNoTier1

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
