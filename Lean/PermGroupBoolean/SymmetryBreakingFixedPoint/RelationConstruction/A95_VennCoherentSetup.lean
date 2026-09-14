/-
# RelationConstruction.A95_VennCoherentSetup — additive W2 refactor: dispatch-driven K3V4
  coherent-pair setup, zero destructive edits

Iter 34 (八千代 2026-07-02 W2 kickoff, γ+ additive path).

## Purpose (子鱼 W2 challenge to noi's ledger halt)

Noi's LEDGER v7.0 §3 flagged the seam-(a) architecture boundary:

    [△ architecture boundary] global stronger-symmetry-breaking fixed-point closure still consumes
      upfront PairShadowK3V4Record LD at setup level (A87.4 signature);
      dispatch-generated K3V4 would require deep A72/A73/A87 bundle refactor
      (rejected as β above).

But — noi's α/β analysis missed a third option. The α reject rationale was
"critical-pair-assertion wrapper only renames the caller field". True — but
the fix isn't a rename; it's to **enforce** at Lean type level that the K3V4
comes from the *same* `(δ★, next★)` at which dispatch fires a Venn branch.

This file supplies **additive γ+**:

* Add a `B2VennCoherentSetup` wrapper record that bundles:
  - `detector : DetectorRecord LD`  (as before)
  - `stepOracleVenn : StepOracleVennPaperData LD`  (upgraded A93.1 dispatch)
  - `critical : δ★ next★ : HomLabel BA + hVennFires : ...`  (critical pair)
* Derive an ordinary `B2StrongerSymmetryBreakingFixedPointSetup LD` from it, with:
  - `stepOracle := stepOracleVenn.toStepOraclePaperData`  (A93.3 projection)
  - `pairShadowK3V4 := pairShadowK3V4_of_vennBranch hVennFires`  (A93.4 branch producer)
* Everything else stays the same. A72/A73/A87/A88/A89 are UNTOUCHED. The
  refactor is 100% additive on top of the existing infrastructure.

## Why this is NOT noi's rejected α

Noi's α (rejected 2026-07-02 A93-next-pick §"Why γ, not α"):

    Before: pairShadowK3V4 : PairShadowK3V4Record LD                (caller field)
    After:  δ★ + next★ + branchFiresVenn assertion + derived K3V4   (caller field
                                                                   with different name)
    Same independent-caller-field pattern, disguised.

The critical missing ingredient in her α reading: she assumed the "derived K3V4"
would still be a separately-supplied `PairShadowK3V4Record` field. In γ+ the
K3V4 is **not** a caller field at all — it is `pairShadowK3V4_of_vennBranch
hVennFires`, i.e. a **function of the same `hVennFires` proof witness** that
declares dispatch fires Venn at `(δ★, next★)`.

That closes the semantic hole noi §"Why not d-1" flagged:
- Old A88 top-level `pairShadowK3V4` was independent of dispatch: caller could
  supply K3V4 with V/Λ/obstruction unrelated to what dispatch declared.
- γ+ enforces `Λ, obstruction, k3Iso, block ARE the ones the Venn hypotheses
  declared`, by Lean type constraint — not by caller discipline.

The type of `pairShadowK3V4_of_vennBranch hVennFires` **depends on** `hVennFires`,
which **depends on** `(δ★, next★)`, which **is chosen inside the setup record**.
No caller can supply an inconsistent pair. This is a Lean-enforced coherence,
not a rename.

## Why this is NOT noi's rejected β

β required rewriting A72/A73/A87/A88/A89/A92 to remove `pairShadowK3V4` as a
caller field entirely (blast radius: 6 files, deep architecture rewrite).

γ+ keeps A72/A73/A87/A88/A89 exactly as they are. Callers that want the old
independent K3V4 semantics keep using `B2StrongerSymmetryBreakingFixedPointSetup` directly (A73.4).
Callers that want dispatch-coherent K3V4 use `B2VennCoherentSetup` (this file)
and pay the additional coherence obligation upfront.

Blast radius: 1 new file, 0 destructive edits.

## Honest ledger

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.

Cert count UNCHANGED at 18.

This closes LEDGER v7.0 §3 architecture-boundary item (as an additive path).
The old boundary remains as-is for callers who want the old semantics; this
file provides the coherent alternative.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A87_FullComposition
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A93_StepOracleVennDispatch

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open FinalPaperRecord

/-! ### A95.1 : CriticalVennBranch — coherence-carrying branch witness. -/

/-- **A95.1 — `CriticalVennBranch`** (乃依 2026-07-02 W1/W2 review §"Minimal A95b
fix", 八千代 iter 34 patch): coherence wrapper tying a
`VennNonrecoverablePairHypotheses` witness to the actual `stepOracleVenn`
dispatch branch at `(δ, next)`.

The `branch_eq` field is the load-bearing coherence: it asserts that
`D.naive_or_marker_or_venn δ next` is *exactly* the `Sum.inr (Sum.inr (PLift.up
hVenn))` branch — not merely that some Venn hypothesis for `(δ, next)` exists
independently of what dispatch says.

This closes the semantic gap 乃依 flagged: without `branch_eq`, dispatch could
report `Sum.inl naive` for the pair while the caller separately supplies a
Venn witness for the same pair, leaving the K3V4 record coherent with the Venn
witness but *incoherent with the dispatch result*. -/
structure CriticalVennBranch
    {BA : BoolAction} {LD : LocalData BA}
    (D : StepOracleVennPaperData LD)
    (δ next : HomLabel BA) : Type _ where
  /-- The Venn-nonrecoverability hypothesis payload at `(δ, next)`. -/
  hVenn : VennNonrecoverablePairHypotheses LD δ next
  /-- **Coherence load** (乃依 §"Minimal A95b fix"): the dispatch actually
  produces this Venn payload at this pair. -/
  branch_eq :
    D.naive_or_marker_or_venn δ next =
      Sum.inr (Sum.inr (PLift.up hVenn))

/-! ### A95.2 : B2VennCoherentSetup — coherent-pair setup record. -/

/-- **A95.2 — `B2VennCoherentSetup`** (γ+ additive path, 八千代 2026-07-02,
乃依 2026-07-02 A95b patch integrated).

Bundles the upgraded A93.1 `StepOracleVennPaperData` dispatch with a **critical
pair** `(δ★, next★)` at which dispatch fires a Venn-nonrecoverability branch.
The K3V4 record is DERIVED from the *same* branch witness supplied by dispatch,
so caller cannot supply an inconsistent pair.

Fields:

* `detector : DetectorRecord LD` — 乃依 §1 (same as B2StrongerSymmetryBreakingFixedPointSetup).
* `stepOracleVenn : StepOracleVennPaperData LD` — A93.1 upgraded dispatch.
* `criticalδ criticalNext : HomLabel BA` — the critical pair.
* `criticalBranch : CriticalVennBranch stepOracleVenn criticalδ criticalNext` —
  the **coherence-carrying** Venn-branch witness at the critical pair. This
  carries both the Venn hypothesis (`.hVenn`) and the proof (`.branch_eq`) that
  the hypothesis IS the branch dispatch selects. The K3V4 record is built from
  `criticalBranch.hVenn` via A93.4 `pairShadowK3V4_of_vennBranch`. -/
structure B2VennCoherentSetup {BA : BoolAction} (LD : LocalData BA) : Type _ where
  /-- Detector record (乃依 §1). -/
  detector : DetectorRecord LD
  /-- Upgraded dispatch (A93.1) supplying naive/marker/venn three-way. -/
  stepOracleVenn : StepOracleVennPaperData LD
  /-- Critical pair δ★. -/
  criticalδ : HomLabel BA
  /-- Critical pair next★. -/
  criticalNext : HomLabel BA
  /-- **Coherence witness** (with `branch_eq` per 乃依 A95b): at the critical
  pair, the Venn-nonrecoverability hypothesis record supplied by dispatch. This
  gives us the K3V4 payload for the top-level record, tied by Lean type
  constraint to the dispatch result. -/
  criticalBranch : CriticalVennBranch stepOracleVenn criticalδ criticalNext

namespace B2VennCoherentSetup

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### A95.3 : projection to B2StrongerSymmetryBreakingFixedPointSetup. -/

/-- **A95.3 — `toB2StrongerSymmetryBreakingFixedPointSetup`**: pure projection from the coherent setup
into the standard A73.4 `B2StrongerSymmetryBreakingFixedPointSetup`. The `pairShadowK3V4` field is
DERIVED from `criticalBranch.hVenn` via A93.4, and `criticalBranch.branch_eq`
proves it comes from the exact branch dispatch selects at `(criticalδ,
criticalNext)`. This closes the "K3V4 unrelated to dispatch" semantic hole at
Lean type-level, not caller discipline. -/
noncomputable def toB2StrongerSymmetryBreakingFixedPointSetup
    (S : B2VennCoherentSetup LD) : B2StrongerSymmetryBreakingFixedPointSetup LD where
  detector := S.detector
  stepOracle := S.stepOracleVenn.toStepOraclePaperData
  pairShadowK3V4 := pairShadowK3V4_of_vennBranch S.criticalBranch.hVenn

/-! ### A95.4 : end-to-end — tier-1 cut existential from coherent setup. -/

/-- **A95.4 — `relationConstruction_closed_of_vennCoherent`**: end-to-end from a coherent setup +
`hNoTier1` to the tier-1 cut existential. Delegates to A73
`relationConstruction_stronger_no_no_closed` through the projection. -/
theorem relationConstruction_closed_of_vennCoherent
    (S : B2VennCoherentSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  relationConstruction_stronger_no_no_closed S.toB2StrongerSymmetryBreakingFixedPointSetup hNoTier1

/-! ### A95.5 : end-to-end — no-counterexample form. -/

/-- **A95.5 — `mount1_no_counterexample_of_vennCoherent`**: by-contradiction form
of A95.4, delegating to A73 `mount1_no_counterexample` through the projection. -/
theorem mount1_no_counterexample_of_vennCoherent
    (S : B2VennCoherentSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False :=
  mount1_no_counterexample S.toB2StrongerSymmetryBreakingFixedPointSetup hNoTier1

end B2VennCoherentSetup

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
