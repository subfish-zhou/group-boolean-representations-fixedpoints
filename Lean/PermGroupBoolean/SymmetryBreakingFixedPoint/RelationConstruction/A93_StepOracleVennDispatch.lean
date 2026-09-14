/-
# RelationConstruction.A93_StepOracleVennDispatch — d-2a upgraded dispatch surface with Venn
  obstruction branch + projection back to A71 + branch-local K3V4 producer

Iter 34 (乃依 2026-07-02 A93-pick-d2-staged direction (d-2a), 八千代 additive
staged form).

## Purpose (乃依 §"Summary instruction" 1-3)

Strengthen the A71 `StepOraclePaperData` dispatch surface: obstruction branch
now carries the full `VennNonrecoverablePairHypotheses LD δ next` witness
instead of the weaker `PLift (PairShadowObstructionExists LD δ next)` existential.
The upgraded dispatch projects to the old one so all existing A71/A87 consumers
still work; a new branch-local `PairShadowK3V4Record` producer becomes available
from the payload directly.

**Not done in this file** (per 乃依 §"d-2b" / §"d-2c"):
- No routing of A87 main closure through the upgraded dispatch yet.
- No removal of A73 top-level `pairShadowK3V4` caller field.
- No destructive migration of A71/A87/A88/A89/A92.

d-2a is additive; d-2b/d-2c are the next-iter destructive stages, gated on
d-2a build-green and on a d-2b-side architecture check (see report at bottom
about A87's 4-param signature).

## What's here

- `A93.1 StepOracleVennPaperData` — upgraded dispatch record (乃依 §"A93 target").
- `A93.2 pairShadowObstructionExists_of_vennHyp` — helper: Venn hyp ⇒ old
  `PairShadowObstructionExists` existential (乃依 §"You may need to name the helper").
- `A93.3 StepOracleVennPaperData.toStepOraclePaperData` — projection down to A71.
- `A93.4 pairShadowK3V4_of_vennBranch` — branch-local K3V4 producer from Venn
  payload (乃依 §"If Lean sum-branch extraction is awkward, skip [...] and instead
  prove a theorem that takes the branch payload directly").

## Terminal boundary (乃依 2026-07-02 A93 pick-γ decision)

d-2a is the **terminal honest endpoint** for this producer lane. Neither d-2b-α
(critical-pair assertion wrapper) nor d-2b-β (6-file A72/A73/A87/A88/A89/A92 deep
refactor) is pursued.

Rationale (乃依 §"Why γ, not α/β"):

* **α rejected** — critical-pair-assertion wrapper only renames the caller field
  from `pairShadowK3V4 : PairShadowK3V4Record LD` to
  `δ★ + next★ + branchFiresVenn` assertion. Same independent-caller-field pattern,
  disguised.
* **β rejected on architecture-cost grounds** — full destructive rewrite of the
  main closure architecture (A72 bundle propagation + A73 §7 K3V4 8-field expansion
  + A72 `toTier1Cut` / A71.4 consumption) is not paper-forced and is disproportionate
  to the Lean gain in the current iter.

Formal ledger (乃依 §"What to record as the honest endpoint"):

```text
[✓ Lean] branch-local producer closed:
  VennNonrecoverablePairHypotheses LD δ next
    → PairShadowObstructionExists LD δ next          (A93.2)
    → PairShadowK3V4Record LD                        (A93.4)

[△ architecture boundary] global stronger-symmetry-breaking fixed-point closure still consumes
  upfront PairShadowK3V4Record LD at setup level (A87.4 signature);
  dispatch-generated K3V4 would require deep A72/A73/A87 bundle refactor
  (rejected as β above).
```

That is: **producer lane closed locally**; **global dispatch integration
intentionally not pursued**. This is the correct honest boundary — the semantic
hole is now visible as an explicit architecture boundary, not a hidden defect.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`, no `True`,
  no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count UNCHANGED at 18.
- No new mathematical content: `pairShadowObstructionExists_of_vennHyp` unpacks
  the flat A91.4 hypothesis record into A60.1's existential; `toStepOraclePaperData`
  is a three-way sum dispatch (naive/marker/venn ⇒ naive/marker/PLift-obstruction);
  `pairShadowK3V4_of_vennBranch` is a one-line alias for A91.6.
- The upgraded branch **still** does not depend the K3V4Record on `(δ, next)` via a
  Lean-level coherence constraint — but the payload does carry the full A91.4 record
  attributed to `(δ, next)`, so any branch that fires produces a K3V4Record whose
  V/Λ/obstruction are the same object the branch declared. This closes the semantic
  hole 乃依 §"That is exactly the hole A93 should eliminate" flagged, up to the
  d-2b routing (which A87 needs to actually consume it).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A71_StepOracleFromPaperData
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A91_VennNonrecoverablePairProducer

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open VennFusion PairShadowObstructionInterface FinalPaperRecord
open StepOracleFromPaper LeftFoldDichotomy

/-! ### A93.1 : upgraded dispatch record — obstruction branch = Venn hypotheses. -/

/-- **A93.1 — `StepOracleVennPaperData`** (乃依 2026-07-02 A93 pick-d-2a §"A93
target"): the upgraded A71 dispatch surface where the obstruction branch carries
the full A91.4 `VennNonrecoverablePairHypotheses LD δ next` witness (instead of
the weaker `PLift (PairShadowObstructionExists LD δ next)`).

Compared to A71.1 `StepOraclePaperData`, only the third sum branch changes:

```
naive   : NaiveRecoverableColors LD δ next          -- unchanged
marker  : HasTwoPrivateMarkers LD δ next            -- unchanged
venn    : PLift (VennNonrecoverablePairHypotheses LD δ next)   -- STRENGTHENED
```

Projection back to A71.1 via `toStepOraclePaperData` (A93.3). -/
structure StepOracleVennPaperData {BA : BoolAction} (LD : LocalData BA) :
    Type _ where
  /-- Per-`(δ, next)` three-way exhaustive paper dispatch, with the obstruction
  branch strengthened to a full A91.4 Venn-nonrecoverability hypothesis record. -/
  naive_or_marker_or_venn :
    ∀ δ next : HomLabel BA,
      NaiveRecoverableColors LD δ next ⊕
      HasTwoPrivateMarkers LD δ next ⊕
      PLift (VennNonrecoverablePairHypotheses LD δ next)

/-! ### A93.2 : Venn hypotheses ⇒ old obstruction existential (helper). -/

/-- **A93.2 — `pairShadowObstructionExists_of_vennHyp`** (乃依 §"You may need to
name the helper"): unpack the flat A91.4 `VennNonrecoverablePairHypotheses` record's
hidden-graph-carrier fields into the A60.1 `PairShadowObstructionExists` existential.

The A91.4 hypothesis record carries `V/fintypeV/decEqV/Λ/decRel/obstruction` as
flat fields (matching A73 `PairShadowK3V4Record` pattern), so this projection is
a pure anonymous-constructor rewrap. The `β₁ β₂` label pair is metadata; the A60.1
existential's `β γ` parameters are declarative ("attributed to this pair"), so we
pass them through. -/
def pairShadowObstructionExists_of_vennHyp
    {BA : BoolAction} {LD : LocalData BA}
    {β₁ β₂ : HomLabel BA}
    (h : VennNonrecoverablePairHypotheses LD β₁ β₂) :
    PairShadowObstructionExists LD β₁ β₂ :=
  ⟨h.V, h.fintypeV, h.decEqV, h.Λ, h.decRel, ⟨h.obstruction⟩⟩

/-! ### A93.3 : projection to old A71 dispatch. -/

/-- **A93.3 — `StepOracleVennPaperData.toStepOraclePaperData`** (乃依 §"Concrete
surfaces for d-2a" — projection to old paper data): the upgraded dispatch projects
onto A71.1 `StepOraclePaperData` by three-way sum dispatch:

* naive     ⇒ Sum.inl (naive)                                        -- unchanged
* marker    ⇒ Sum.inr (Sum.inl marker)                               -- unchanged
* venn hyp  ⇒ Sum.inr (Sum.inr (PLift.up (obstruction existential))) -- via A93.2

This gives additive compatibility: any A87/A88/A89 consumer that takes
`StepOraclePaperData` can consume `StepOracleVennPaperData` via this projection.
The strengthening is a **superset** of the old surface. -/
noncomputable def StepOracleVennPaperData.toStepOraclePaperData
    {BA : BoolAction} {LD : LocalData BA}
    (D : StepOracleVennPaperData LD) : StepOraclePaperData LD where
  naive_or_marker_or_obstruction := by
    intro δ next
    cases D.naive_or_marker_or_venn δ next with
    | inl hNaive => exact Sum.inl hNaive
    | inr rest =>
        cases rest with
        | inl hMarker => exact Sum.inr (Sum.inl hMarker)
        | inr hVenn =>
            exact Sum.inr (Sum.inr
              (PLift.up (pairShadowObstructionExists_of_vennHyp hVenn.down)))

/-! ### A93.4 : branch-local K3V4Record producer from Venn payload. -/

/-- **A93.4 — `pairShadowK3V4_of_vennBranch`** (乃依 §"If Lean sum-branch extraction
is awkward, skip [...] and instead prove a theorem that takes the branch payload
directly"): branch-local A91.6 alias. Given a Venn-nonrecoverability hypothesis
record for `(δ, next)`, produce the `PairShadowK3V4Record LD` via
`pairShadowK3V4_from_vennNonrecoverableHypotheses` (A91.6).

**This is the K3V4Record whose V/Λ/obstruction/k3Iso/block ARE the ones the Venn
hypotheses declared**, so consuming this alongside a dispatch branch that fires
`hVenn = ⟨...⟩` for the same `(δ, next)` closes the "K3V4 unrelated to declared
obstruction" semantic hole 乃依 §"Why not d-1" flagged.

Consumers that already know the branch payload directly should call this. -/
noncomputable def pairShadowK3V4_of_vennBranch
    {BA : BoolAction} {LD : LocalData BA}
    {δ next : HomLabel BA}
    (h : VennNonrecoverablePairHypotheses LD δ next) :
    PairShadowK3V4Record LD :=
  pairShadowK3V4_from_vennNonrecoverableHypotheses h

/-! ### A93.5 : convenience — derive A71 `toStepOracle` from upgraded dispatch. -/

/-- **A93.5 — `StepOracleVennPaperData.toStepOracle`**: end-to-end convenience,
composing A93.3 with A71.2 `StepOraclePaperData.toStepOracle`. Same result as
first `toStepOraclePaperData` then `.toStepOracle`, exposed for callers that only
want the final `∀ δ next, StepOracle LD δ next`. -/
noncomputable def StepOracleVennPaperData.toStepOracle
    {BA : BoolAction} {LD : LocalData BA}
    (D : StepOracleVennPaperData LD) : ∀ δ next, StepOracle LD δ next :=
  D.toStepOraclePaperData.toStepOracle

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
