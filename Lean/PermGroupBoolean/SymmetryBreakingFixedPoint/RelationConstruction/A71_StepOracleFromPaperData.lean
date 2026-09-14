/-
# RelationConstruction.A71_StepOracleFromPaperData — MOUNT-1 iter 14 hStepOracle paper-side interface

## Purpose

MOUNT-1 iter 14 (乃依 2026-07-01 second-push) wire `hStepOracle` seam 到一个 paper-side
data record surface: `StepOraclePaperData`.  Caller supplies a per-(δ, next) three-way
dispatch (naive-tag success / marker-rescue success / obstruction) and the file derives
`∀ δ next, StepOracle LD δ next` via case dispatch.

Per Noi's `hStepOracle-concrete-case-analysis-or-axiom-boundary.md` §7 verdict:

> "No new `Cert.*` axiom.  If Lean cannot prove it immediately, keep it as a named
> theorem hypothesis, not `Cert.axiom`.  Do **not** add axiom #19."

Per Noi's §6:

> ```lean
> structure StepOraclePaperData (LD : LocalData BA) : Type where
>   ...
>   naive_or_marker_or_obstruction :
>     ∀ δ next,
>       NaiveRecoverableColors LD δ next ⊕
>       HasTwoPrivateMarkers LD δ next ⊕
>       PLift (PairShadowObstructionExists LD δ next)
>   ...
>
> def StepOraclePaperData.toStepOracle
>     (D : StepOraclePaperData LD) : ∀ δ next, StepOracle LD δ next := by
>   ...
> ```

## Iter 14 sub-tasks (delivered here)

1. `StepOraclePaperData LD : Type` — the paper-side data record: for every pair (δ, next)
   of Hom labels, a three-way exhaustive commitment (naive success / marker success /
   propositional obstruction existence).
2. `StepOraclePaperData.toStepOracle` — derive `∀ δ next, StepOracle LD δ next` via three-case
   dispatch.  Naive/marker branches project through A58's success theorems; obstruction
   branch stays propositional (PLift'ed).
3. `hStepOracle_of_paperData` — convenience direct-use alias: caller with a
   `StepOraclePaperData LD` can hand `hStepOracle_of_paperData D` directly to A65's
   `MinimalDetectingFamily_forces_obstruction` or A67's `minimalFamily_routes_to_classification5Way`.
4. End-to-end alias `minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block`:
   full pipeline consuming ONLY paper-side data records (V4 block + step oracle paper
   data + NF + LP1 family data), no residual named `hStepOracle` / `hRouteData` seam.

## Honest boundary

* NO axiom introduced.  `StepOraclePaperData` is a `Type`-valued structure record;
  callers must inhabit it with concrete paper-side data (A58 `NaiveRecoverableColors` /
  `HasTwoPrivateMarkers` structure instances for naive/marker cases, or propositional
  `PairShadowObstructionExists` evidence for obstruction case).  No `Cert.axiom` proxy.
* NO decomposition of `naive_or_marker_or_obstruction` into finer paper content.  The
  paper analyses (first faithful visible layer, derivative descent, marker availability)
  are documented in Noi's payload but NOT re-implemented here — the caller commits to
  the three-way outcome as their paper theorem.
* NO auto-extraction from `PairShadowObstructionExists β γ` to a `PairShadowObstructionData`
  witness.  The obstruction branch stays purely propositional.
* Cert count invariant: **18**.

## Ledger seam

Real-math interface file (small data record + case dispatch).  Imports A58 + A60 + A64
+ A65 + A67 + A68 + A69.  Nothing modified.  No new primitive, no new axiom.  Expected
`#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.

## Iter 14 exit posture

After iter 14, the Sub-MOUNT-1 K3/matching branch seam surface is:

```
minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block
    hNF                       -- LocalFactorNormalForm
    F hAll hMeet hNoSingle    -- LP1 minimal detecting family
    stepOracleData            -- StepOraclePaperData (paper §6)
    obstruction k3Iso block   -- V4 block route data (paper §7 via A69)
    → ∃ β, Admissible β ∧ CutsToG β
```

All inputs are named paper-side data records.  No residual `hStepOracle : ∀ δ next,
StepOracle LD δ next` blob; no residual `hRoute : PairShadowObstructionRoutesToMatching`
blob.  Paper writes concrete records, Lean composes.

**Cert 18 恒不变.**
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A64_LeftFoldDichotomy
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A65_MinimalFamilyDispatcher
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A67_MinimalFamilyClassificationWiring
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A68_RouteDataFromTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A69_V4BlockRouteBridge

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace StepOracleFromPaper

open VennFusion PairShadowObstructionInterface LeftFoldDichotomy
open MinimalFamilyDispatcher PairShadowRoute V4BlockRouteBridge

/-! ### A71.1 : StepOraclePaperData paper record. -/

/-- **A71.1 — `StepOraclePaperData`** (乃依 2026-07-01 second-push §6): paper-side data
record supplying the `hStepOracle` seam.

For every pair `(δ, next) : HomLabel BA × HomLabel BA`, the paper commits to one of
three exhaustive cases:
* `Sum.inl` — naive-tag success: an inhabitant of A58 `NaiveRecoverableColors LD δ next`
  (concrete fused label + admissibility + stab meet identity).
* `Sum.inr (Sum.inl _)` — marker-rescue success: an inhabitant of A58 `HasTwoPrivateMarkers
  LD δ next` (two markers + concrete fused label + admissibility + stab meet identity).
* `Sum.inr (Sum.inr _)` — obstruction: propositional evidence `PLift (PairShadowObstructionExists
  LD δ next)`.

This is exactly the paper `RecoverableColors ⊕ PLift Obstruction` shape.  The three cases
are exhaustive per Noi's paper §5: `RecoverableColors := NaiveRecoverableColors ⊕
HasTwoPrivateMarkers`; if it fails, the LP branch failure is exactly
`PairShadowObstructionExists`. -/
structure StepOraclePaperData {BA : BoolAction} (LD : LocalData BA) : Type where
  /-- Per-(δ, next) three-way exhaustive paper dispatch. -/
  naive_or_marker_or_obstruction :
    ∀ δ next : HomLabel BA,
      NaiveRecoverableColors LD δ next ⊕
      HasTwoPrivateMarkers LD δ next ⊕
      PLift (PairShadowObstructionExists LD δ next)

/-! ### A71.2 : derive the step oracle via three-case dispatch. -/

/-- **A71.2 — `StepOraclePaperData.toStepOracle`** (乃依 2026-07-01 second-push §6 body):
derive `∀ δ next, StepOracle LD δ next` from the paper data via three-case dispatch.

* Naive success → `Sum.inl (vennFusionSuccess_of_naive ...)` (A58.6 projection).
* Marker success → `Sum.inl (vennFusionSuccess_of_marker ...)` (A58.6 projection).
* Obstruction → `Sum.inr hObs` (PLift kept as-is; A64.1b `StepOracle` inr expects
  `PLift PairShadowObstructionExists`).

Pure case dispatch; no additional paper content added. -/
def StepOraclePaperData.toStepOracle
    {BA : BoolAction} {LD : LocalData BA}
    (D : StepOraclePaperData LD) : ∀ δ next, StepOracle LD δ next := by
  intro δ next
  cases D.naive_or_marker_or_obstruction δ next with
  | inl hNaive => exact Sum.inl (vennFusionSuccess_of_naive hNaive)
  | inr rest =>
      cases rest with
      | inl hMarker => exact Sum.inl (vennFusionSuccess_of_marker hMarker)
      | inr hObs => exact Sum.inr hObs

/-! ### A71.3 : convenience alias — hStepOracle from paper data. -/

/-- **A71.3 — `hStepOracle_of_paperData`**: convenience direct-use alias.  Same as
`StepOraclePaperData.toStepOracle` but reads better at A65/A67 call sites where the
oracle argument name is `hStepOracle`. -/
def hStepOracle_of_paperData {BA : BoolAction} {LD : LocalData BA}
    (D : StepOraclePaperData LD) : ∀ δ next, StepOracle LD δ next :=
  D.toStepOracle

/-! ### A71.4 : end-to-end tier-1 cut consuming only paper-side records. -/

/-- **A71.4 — `minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block`**
(乃依 second-push final manifest): end-to-end tier-1 cut theorem consuming ONLY paper-side
data records; NO residual `hStepOracle` / `hRoute` blob seams.

Inputs (all paper-side named records):
1. `hNF : LocalFactorNormalForm LD` — paper normal-form input.
2. `F : Fin (r+1) → HomLabel BA` + `hAll` + `hMeet` + `hNoSingle` — LP1 minimal detecting
   family paper data.
3. `stepOracleData : StepOraclePaperData LD` — LP2 step oracle paper data (A71.1).
4. `obstruction` + `k3Iso` + `block` — LP4c K3-branch route data (V4MatchingBlockData +
   obstruction record + triangle iso), fed through A69 route bridge.

Output: `∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β` (A35 tier-1 cut).

Pipeline: A71.3 supplies `hStepOracle`; A69.2 supplies `hRouteData`; A67.5 composes to
tier-1 cut. -/
theorem minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (hNF : LocalFactorNormalForm LD)
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (stepOracleData : StepOraclePaperData LD)
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (block : V4MatchingBlockData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  minimalFamily_forces_tier1_cut_via_classification_concrete
    hNF F hAll hMeet hNoSingle
    (hStepOracle_of_paperData stepOracleData)
    (routeDataOfV4Block obstruction k3Iso block)

/-! ### A71.5 : documentation — paper case analysis mirror (DOC-ONLY). -/

/-!
**A71.5 — Paper case analysis mirror (DOC-ONLY, Noi second-push §§2–5 archived)**:

Noi's paper §§2–5 give the exhaustive case analysis that justifies inhabiting
`StepOraclePaperData` from `LocalFactorNormalForm + FirstFaithfulVisibleLayer +
DerivativeDescentForVennFusion + MarkerAvailabilityOrObstruction`:

* **Case 1 (§2)** — naive tag success: the four difference regions `A0/A1/B0/B1` (from
  Venn algebra of `S,T,X,Y`) admit color-recovering Boolean formulas `φ0, φ1`.
  `fused_admissible` and `fused_stab_eq` fall out of "preserving fused source ↔ preserving
  both recovered colors".  → Yields `NaiveRecoverableColors`.

* **Case 2 (§3)** — marker rescue: naive fails but two private markers `m0, m1` in the
  first faithful layer exist, marker-defined component formulas recover colors.
  → Yields `HasTwoPrivateMarkers`.

* **Case 3 (§4)** — obstruction: neither naive nor marker recoverability.  Derivative
  descent routes support-1 (impossible in no-single LP) and product/split (routed
  outside).  Remaining case = indecomposable support-size-2 = A41 pair-shadow.
  → Yields `PLift PairShadowObstructionExists`.

* **Exhaustiveness (§5)** — `RecoverableColors := NaiveRecoverable ⊕ HasTwoPrivateMarkers`.
  If both fail, only case 3 remains after derivative descent.

The Lean surface here bundles the outcome (Case 1/2/3 per (δ, next)) as `StepOraclePaperData`
paper data.  The **inputs** producing this data (first faithful visible layer, derivative
descent theorem, marker availability theorem) are paper-side and NOT re-implemented here
per Noi's §6-§7 explicit direction:

> "If Lean cannot prove it immediately, keep it as a named theorem hypothesis, not
> Cert.axiom.  Do not add axiom #19."

If a future paper-side land supplies a
`FirstFaithfulVisibleLayer + DerivativeDescent + MarkerAvailability → StepOraclePaperData`
constructor, it slots in as `StepOraclePaperData.ofFirstFaithful...` between paper and
`toStepOracle`; the tier-1 cut theorem A71.4 then consumes the constructed record
unchanged.
-/

end StepOracleFromPaper

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
