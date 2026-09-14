/-
# RelationConstruction.A72_LocalFactorPaperRecordBundle — MOUNT-1 iter 15 paper record bundle wrapper

## Purpose

MOUNT-1 iter 15 (乃依 paper-record-construction 2026-07-01, 子鱼 dispatch): bundle all 8
paper-side records that A71.4 (`minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block`)
consumes into a **single caller-supplied structure**, so downstream callers assemble
paper inputs once and apply the tier-1 cut theorem in one call.

Per 乃依 paper-record-construction §6 final application:

> "The paper construction has now produced:
> ```lean
> hNF, F, hAll, hMeet, hNoSingle, stepOracleData, obstruction, k3Iso, block
> ```
> Feed them to `minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block`."

Per 乃依 §7 exact record-construction checklist:

> "No additional Lean packaging is required before wiring; these are the fields to instantiate."

**Note on packaging boundary**: this file adds a **bundle wrapper** (pure syntactic layer,
no new semantics) plus the one-step `toTier1Cut` alias.  Not paper-content, not new
math — just a caller-convenience `structure` grouping the 8-argument call into 1 record.
The 8 individual field types are UNCHANGED from A71.4's parameter list; instantiating
the bundle is exactly instantiating the 8 fields separately.

## Iter 15 sub-tasks (delivered here)

1. `LocalFactorPaperRecordBundle LD : Type` — the bundle of 8 paper-side records.
2. `LocalFactorPaperRecordBundle.toTier1Cut` — one-step: bundle → `∃ β, Admissible ∧ CutsToG`
   via A71.4.

## Honest boundary (per anti-fake-progress rule)

* NO axiom introduced.
* NO concrete instance construction of `LocalFactorPaperRecordBundle LD` for any specific
  LD.  The paper construction (乃依's paper-record-construction.md §§0-5) is the recipe
  for how to INHABIT the bundle in the by-contradiction context (`hNoTier1 : ¬ ∃ β,
  Admissible ∧ CutsToG` produces the 8 fields via paper analysis of first faithful visible
  layer + Whitney + A39/A40/A47).  That paper content is NOT re-implemented in Lean here.
* The bundle wrapper is PURE SYNTACTIC layer.  `.toTier1Cut` is a `letI`-transported call
  to A71.4 with the 8 fields projected out.  No new witnesses invented.
* Cert count invariant: **18**.

## Consumer usage pattern

Downstream callers (paper-side inhabitants of the bundle) do:

```lean
-- Paper theorem: from LD + hNoTier1 + normalization + Whitney + A39/A40/A47,
-- construct bundle:
have bundle : LocalFactorPaperRecordBundle LD :=
  { hNF := ...
    r := ...
    F := ...
    hAll := ...
    hMeet := ...
    hNoSingle := ...
    stepOracleData := ...
    V := ...
    fintypeV := ...
    decEqV := ...
    Λ := ...
    decRel := ...
    obstruction := ...
    k3Iso := ...
    block := ... }

-- One-step apply:
have hCut := bundle.toTier1Cut
-- hCut : ∃ β, Admissible LD β ∧ CutsToG LD β
```

The paper-side field instantiation is exactly the recipe in 乃依's
paper-record-construction.md §§1-5.

## Ledger seam

Real-math wrapper file (small `structure` + one-line theorem).  Imports A35 (for
`LocalFactorNormalForm`) + A71 (for the closure theorem + `StepOraclePaperData`).
Nothing modified.  No new primitive, no new axiom.  Expected `#print axioms` cone:
standard-only `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A35_Classification5Way
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A71_StepOracleFromPaperData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace PaperRecordBundle

open MultiTagFusion StepOracleFromPaper PairShadowObstructionInterface

/-! ### A72.1 : the paper record bundle. -/

/-- **A72.1 — `LocalFactorPaperRecordBundle`** (乃依 2026-07-01 paper-record-construction §6):
bundle of all 8 paper-side records that A71.4 consumes.  Instantiating this bundle is
exactly instantiating the 8 fields separately; nothing semantic is added.

**Fields**:
* `hNF` — 乃依 §1: `LocalFactorNormalForm LD` (NF1-NF5 from first faithful visible layer).
* `r`, `F`, `hAll`, `hMeet`, `hNoSingle` — 乃依 §2: LP1 minimal detecting family
  (finite minimal subfamily of admissible Hom-labels with meet = G).
* `stepOracleData` — 乃依 §3: `StepOraclePaperData LD` (per-(δ,next) three-way dispatch
  naive tag ⊕ marker rescue ⊕ obstruction).
* `V`, `fintypeV`, `decEqV`, `Λ`, `decRel`, `obstruction`, `k3Iso` — 乃依 §4: pair-shadow
  obstruction data with K3 iso (from Whitney + A39 claw exclusion).
* `block` — 乃依 §5: `V4MatchingBlockData LD` (V4 matching block from ρ + K_P + A40).

The `fintypeV`, `decEqV`, `decRel` fields are declared as plain fields (not `[]` type
class syntax) because the bundle's `toTier1Cut` uses `letI` to make them locally
available for `PairShadowObstructionData` type-class synthesis. -/
structure LocalFactorPaperRecordBundle {BA : BoolAction} (LD : LocalData BA) : Type 1 where
  /-- Normal-form data (乃依 §1). -/
  hNF : LocalFactorNormalForm LD
  /-- Minimal family length minus one. -/
  r : ℕ
  /-- Minimal detecting family (乃依 §2). -/
  F : Fin (r + 1) → HomLabel BA
  /-- Full-family admissibility (乃依 §2.2). -/
  hAll : ∀ i, Admissible LD (F i)
  /-- Detector property: meet equals G (乃依 §2.2). -/
  hMeet : MeetStabFamily LD F = LD.G
  /-- NoSingle clause (乃依 §2.3). -/
  hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G
  /-- Per-(δ,next) three-way step oracle paper data (乃依 §3). -/
  stepOracleData : StepOraclePaperData LD
  /-- Hidden graph vertex type. -/
  V : Type
  /-- `V` is finite. -/
  fintypeV : Fintype V
  /-- `V` has decidable equality. -/
  decEqV : DecidableEq V
  /-- Hidden graph. -/
  Λ : SimpleGraph V
  /-- Adjacency is decidable. -/
  decRel : DecidableRel Λ.Adj
  /-- Pair-shadow obstruction record (乃依 §4). -/
  obstruction : PairShadowObstructionData LD V Λ
  /-- K3 isomorphism from Whitney exceptional branch + A39 claw exclusion (乃依 §4.3). -/
  k3Iso : Λ ≃g triangleGraph
  /-- V4 matching block data (乃依 §5). -/
  block : V4MatchingBlockData LD

/-! ### A72.2 : one-step tier-1 cut. -/

/-- **A72.2 — `LocalFactorPaperRecordBundle.toTier1Cut`** (乃依 §6 final application):
one-step apply the bundle to A71.4, producing the tier-1 cut.

Uses `letI` to register the three type-class instances (`Fintype V`, `DecidableEq V`,
`DecidableRel Λ.Adj`) locally, since they are projected as plain fields rather than
declared with `[]` syntax in the structure.

Under `hNoTier1 : ¬ ∃ β, Admissible LD β ∧ CutsToG LD β`, this tier-1 cut contradicts
`hNoTier1`, closing the MOUNT-1 pair-shadow branch. -/
theorem LocalFactorPaperRecordBundle.toTier1Cut
    {BA : BoolAction} {LD : LocalData BA}
    (R : LocalFactorPaperRecordBundle LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  letI : Fintype R.V := R.fintypeV
  letI : DecidableEq R.V := R.decEqV
  letI : DecidableRel R.Λ.Adj := R.decRel
  exact minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block
    R.hNF R.F R.hAll R.hMeet R.hNoSingle R.stepOracleData
    R.obstruction R.k3Iso R.block

/-! ### A72.3 : instantiation-boundary remark (DOC-ONLY). -/

/-!
**A72.3 — Instantiation boundary (DOC-ONLY)**:

**What A72 provides**:
* A caller-friendly `structure` grouping the 8 paper records A71.4 consumes.
* A one-step `.toTier1Cut` alias for the 8-argument A71.4 call.

**What A72 does NOT provide** (per anti-fake-progress rule):
* NO concrete `LocalFactorPaperRecordBundle LD` instance for any specific LD.  The
  paper record construction (乃依's paper-record-construction.md §§0-5) uses:
  - `hNoTier1 : ¬ ∃ β, Admissible ∧ CutsToG` (by-contradiction setup)
  - already-built NF reduction machinery (A12/A13/A17-A38)
  - Whitney line-graph reconstruction (external classical theorem)
  - A39 claw exclusion, A40 matching triangle facts, A47 V4 block reduction (all Lean-ized)
  - first-faithful-visible-layer + marker Hall reserve + phase trichotomy analysis
    (paper content, not Lean-ized)

  These paper ingredients COULD be assembled in Lean into a concrete instance of the
  bundle, but only for a specific LD with known concrete Boolean action + normalization
  outputs.  For abstract LD, the bundle is a caller-supplied paper-side record, not a
  derived Lean value.

**Bundle instantiation trigger**:
The intended consumer is the future paper-side end-to-end MOUNT-1 closing theorem:

```lean
theorem mount1_closes {BA : BoolAction} (LD : LocalData BA)
    (hNoTier1 : ¬ ∃ β, Admissible LD β ∧ CutsToG LD β) :
    False := by
  -- Apply 乃依's paper §§1-5 recipe to construct bundle from LD + hNoTier1:
  have bundle : LocalFactorPaperRecordBundle LD := ...
  -- Get tier-1 cut:
  exact hNoTier1 bundle.toTier1Cut
```

The `have bundle := ...` step is the paper-side content whose Lean implementation
requires the un-Lean-ized paper primitives above.  Until those are Lean-ized, this
end-to-end theorem is paper-side.
-/

end PaperRecordBundle

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
