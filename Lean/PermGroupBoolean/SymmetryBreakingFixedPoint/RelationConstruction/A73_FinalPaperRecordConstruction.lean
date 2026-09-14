/-
# RelationConstruction.A73_FinalPaperRecordConstruction — MOUNT-1 iter 16-17 Sub-MOUNT-1 final paper setup + closure

## Purpose

MOUNT-1 iter 16 (乃依 stronger-symmetry-breaking fixed-point-final-puzzles-closed 2026-07-01 §7): build the final
paper setup record `B2StrongerSymmetryBreakingFixedPointSetup LD` packaging paper §§1-4 records into three
sub-records + top setup + `finalBundle_of_setup` + `relationConstruction_stronger_no_no_closed` +
`mount1_no_counterexample`.

MOUNT-1 iter 17 (乃依 CATCH A73 field decisions 2026-07-01 §1): **`hNoSingle` moved out
of `DetectorRecord`** and derived from `hNoTier1` via A74.1 `hNoSingle_of_hNoTier1`.
Top theorem shape now takes `hNoTier1` as explicit parameter.

Per 乃依 CATCH §1 (verbatim decision):

> "Decision: **remove `DetectorRecord.hNoSingle` as a caller-supplied field in the top
> by-contradiction theorem**. Keep a lower-level convenience theorem if useful, but the
> top setup should be: [structure DetectorRecord without hNoSingle]"

Per 乃依 CATCH §1 theorem shape:

> ```lean
> theorem relationConstruction_stronger_no_no_closed
>     (S : B2StrongerSymmetryBreakingFixedPointSetup LD)
>     (hNoTier1 : ¬ ∃ β, Admissible LD β ∧ CutsToG LD β) :
>     ∃ β, Admissible LD β ∧ CutsToG LD β :=
>   ... -- use hNoSingle_of_hNoTier1 hNoTier1
> ```

## Iter 16-17 sub-tasks (delivered here)

1. `DetectorRecord LD` — 乃依 §1 paper record: `hNF` + minimal detecting family (WITHOUT
   `hNoSingle` per iter 17 CATCH §1).
2. `StepOracleRecord LD` — 乃依 §2 paper record (abbrev over `StepOraclePaperData`).
3. `PairShadowK3V4Record LD` — 乃依 §§3-4 paper record: pair-shadow obstruction + K3 iso + V4 block.
4. `B2StrongerSymmetryBreakingFixedPointSetup LD` — top-level bundle of the three sub-records above.
5. `finalBundle_of_setup_with_hNoSingle` — assemble A72 `LocalFactorPaperRecordBundle`
   from setup + externally-supplied `hNoSingle` witness (which the caller derives via
   A74.1 from `hNoTier1`).
6. `relationConstruction_stronger_no_no_closed` — top theorem: setup + `hNoTier1` ⇒ tier-1 cut.  Derives
   `hNoSingle` from `hNoTier1` via A74.1, assembles bundle via A73.5, applies A72.2.
7. `mount1_no_counterexample` — by-contradiction shape: setup + `hNoTier1` ⇒ False.

## Honest boundary

* NO axiom introduced.  NO new Cert declaration.
* `hNoSingle` moved from caller-supplied paper primitive (A73 iter 16 version) to pure
  Lean derivation (A74.1) — one less paper primitive, per 乃依 CATCH §1 "F1 classification
  error correction".
* Three sub-records + top setup structure are PURE ORGANIZATION — regrouping A72 bundle
  fields into a paper-§§1-4-aligned shape.  No new mathematical content added.
* Cert count invariant: **18**.

## Ledger seam

Real-math setup-record file (three sub-records + top setup + 3-theorem assembly).
Imports A72 + A74.  Nothing modified.  No new primitive, no new axiom.  Expected
`#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A72_LocalFactorPaperRecordBundle
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A74_HiddenSeamsAudit

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace FinalPaperRecord

open PaperRecordBundle StepOracleFromPaper MultiTagFusion PairShadowObstructionInterface
open HiddenSeamsAudit

/-! ### A73.1 : DetectorRecord — 乃依 §1 detector completeness + minimal family. -/

/-- **A73.1 — `DetectorRecord`** (乃依 stronger-symmetry-breaking fixed-point-final-puzzles §1, iter 17 CATCH §1):
paper record for detector completeness and the minimal detecting family.

Per iter 17 CATCH §1: `hNoSingle` **REMOVED** from this record.  It is now derived from
`hNoTier1` externally via A74.1 `hNoSingle_of_hNoTier1` (`CutsToG LD β = LD.H ⊓ LabelStab
β = LD.G = HomOrbitalStab LD β` — same defintion, one-step Lean logic).

Fields (五 field, iter 17 shape):

* `hNF` — 乃依 §0/§1: `LocalFactorNormalForm LD` from B2 normalization.
* `r, F, hAll, hMeet` — 乃依 §1.3: inclusion-minimal detecting family with
  full-family admissibility and meet-equals-G detector property.

Paper primitive content (§1.2 case analysis on `h ∈ LD.H \ LD.G` via singleton-source
relation / relation-marker / clean private profile) is what INHABITS `hMeet` — not
recreated here. -/
structure DetectorRecord {BA : BoolAction} (LD : LocalData BA) : Type where
  /-- Normal-form data (乃依 §1). -/
  hNF : LocalFactorNormalForm LD
  /-- Minimal family length minus one. -/
  r : ℕ
  /-- Minimal detecting family (乃依 §1.3). -/
  F : Fin (r + 1) → HomLabel BA
  /-- Full-family admissibility. -/
  hAll : ∀ i, Admissible LD (F i)
  /-- Detector meet = G (from §1.2 detector completeness + §1.3 minimality). -/
  hMeet : MeetStabFamily LD F = LD.G

/-! ### A73.2 : StepOracleRecord — 乃依 §2 alias. -/

/-- **A73.2 — `StepOracleRecord`** (乃依 §2): paper record for the step-oracle three-way
dispatch.  Currently an `abbrev` over A71.1 `StepOraclePaperData` — no additional structure
needed at this level. -/
abbrev StepOracleRecord {BA : BoolAction} (LD : LocalData BA) : Type :=
  StepOraclePaperData LD

/-! ### A73.3 : PairShadowK3V4Record — 乃依 §§3-4 pair-shadow → V4 block. -/

/-- **A73.3 — `PairShadowK3V4Record`** (乃依 §§3-4): paper record for the pair-shadow
obstruction + K3 iso + V4 block chain.  Groups §§3-4 sub-outputs:

* `V, fintypeV, decEqV, Λ, decRel, obstruction` — 乃依 §3 pair-shadow obstruction data
  (from failure-of-recovery construction).
* `k3Iso` — 乃依 §3.2 K3 iso (from Whitney nonexceptional split + A39 claw exclusion).
* `block` — 乃依 §4 V4 matching block data (from A40 dictionary + residual analysis +
  active/passive kernel structure).

Universe `Type _` because `V : Type` (not `Prop`). -/
structure PairShadowK3V4Record {BA : BoolAction} (LD : LocalData BA) : Type _ where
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
  /-- Pair-shadow obstruction record (乃依 §3). -/
  obstruction : PairShadowObstructionData LD V Λ
  /-- K3 iso (乃依 §3.2 Whitney + A39). -/
  k3Iso : Λ ≃g triangleGraph
  /-- V4 matching block data (乃依 §4). -/
  block : V4MatchingBlockData LD

/-! ### A73.4 : B2StrongerSymmetryBreakingFixedPointSetup — top-level paper setup record. -/

/-- **A73.4 — `B2StrongerSymmetryBreakingFixedPointSetup`** (乃依 §7): top-level paper setup record, bundling
the three sub-records of §§1, 2, and 3-4.

Fields:

* `detector : DetectorRecord LD` — 乃依 §1 (WITHOUT `hNoSingle` per iter 17 CATCH §1).
* `stepOracle : StepOracleRecord LD` — 乃依 §2.
* `pairShadowK3V4 : PairShadowK3V4Record LD` — 乃依 §§3-4. -/
structure B2StrongerSymmetryBreakingFixedPointSetup {BA : BoolAction} (LD : LocalData BA) : Type _ where
  /-- 乃依 §1 detector + minimal family record (no hNoSingle field per iter 17 CATCH §1). -/
  detector : DetectorRecord LD
  /-- 乃依 §2 step oracle paper data record. -/
  stepOracle : StepOracleRecord LD
  /-- 乃依 §§3-4 pair-shadow + K3 iso + V4 block record. -/
  pairShadowK3V4 : PairShadowK3V4Record LD

/-! ### A73.5 : assemble A72 bundle from setup + externally-supplied hNoSingle. -/

/-- **A73.5 — `finalBundle_of_setup_with_hNoSingle`** (iter 17 CATCH §1 shape): assemble
the A72 `LocalFactorPaperRecordBundle` from the three sub-records of `B2StrongerSymmetryBreakingFixedPointSetup`
plus an externally-supplied `hNoSingle` witness.

The caller supplies `hNoSingle` externally (typically via
`HiddenSeamsAudit.hNoSingle_of_hNoTier1 hNoTier1` in the by-contradiction pattern);
`hNoSingle` is no longer a `DetectorRecord` field. -/
noncomputable def finalBundle_of_setup_with_hNoSingle
    {BA : BoolAction} {LD : LocalData BA}
    (S : B2StrongerSymmetryBreakingFixedPointSetup LD)
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G) :
    LocalFactorPaperRecordBundle LD :=
  { hNF := S.detector.hNF
    r := S.detector.r
    F := S.detector.F
    hAll := S.detector.hAll
    hMeet := S.detector.hMeet
    hNoSingle := hNoSingle
    stepOracleData := S.stepOracle
    V := S.pairShadowK3V4.V
    fintypeV := S.pairShadowK3V4.fintypeV
    decEqV := S.pairShadowK3V4.decEqV
    Λ := S.pairShadowK3V4.Λ
    decRel := S.pairShadowK3V4.decRel
    obstruction := S.pairShadowK3V4.obstruction
    k3Iso := S.pairShadowK3V4.k3Iso
    block := S.pairShadowK3V4.block }

/-! ### A73.6 : the top closure theorem — RelationConstruction stronger symmetry-breaking fixed-point closed from setup + hNoTier1. -/

/-- **A73.6 — `relationConstruction_stronger_no_no_closed`** (乃依 iter 17 CATCH §1 shape): given the
Sub-MOUNT-1 paper setup record + by-contradiction `hNoTier1`, produce a tier-1 cut via
A72.2.  The `hNoSingle` field of the A72 bundle is derived internally via A74.1
`hNoSingle_of_hNoTier1 hNoTier1`.

**Note on tautological-looking form**: the theorem's conclusion `∃ β, Admissible ∧ CutsToG`
appears to be contradicted by the hypothesis `hNoTier1 : ¬ (∃ β, ...)`.  This is the
standard by-contradiction shape (乃依 CATCH §1): the theorem is used inside
`mount1_no_counterexample` to derive `False`.  Under `hNoTier1`, the bundle assembly
via `finalBundle_of_setup_with_hNoSingle` + `.toTier1Cut` actually runs the paper-side
records through the A72 pipeline and produces a witness of `∃ β, ...`, which then
contradicts `hNoTier1` at the outer layer.  The recipe (bundle assembly + A72 pipeline)
is genuine computation, not `False.elim` short-circuit. -/
theorem relationConstruction_stronger_no_no_closed {BA : BoolAction} {LD : LocalData BA}
    (S : B2StrongerSymmetryBreakingFixedPointSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  (finalBundle_of_setup_with_hNoSingle S
    (hNoSingle_of_hNoTier1 hNoTier1)).toTier1Cut

/-! ### A73.7 : by-contradiction shape. -/

/-- **A73.7 — `mount1_no_counterexample`** (乃依 §0 by-contradiction shape): the classical
top-level shape of the MOUNT-1 closure: setup + `hNoTier1` yields `False`. -/
theorem mount1_no_counterexample {BA : BoolAction} {LD : LocalData BA}
    (S : B2StrongerSymmetryBreakingFixedPointSetup LD)
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) : False :=
  hNoTier1 (relationConstruction_stronger_no_no_closed S hNoTier1)

/-! ### A73.8 : residual paper Lean-ization boundary (DOC-ONLY). -/

/-!
**A73.8 — Residual paper Lean-ization boundary (DOC-ONLY)**:

**What A73 provides (iter 17)**:
* Three §§1-4-aligned paper sub-records (`DetectorRecord`, `StepOracleRecord`,
  `PairShadowK3V4Record`).
* Top-level `B2StrongerSymmetryBreakingFixedPointSetup` bundling the three.
* Bundle assembly `finalBundle_of_setup_with_hNoSingle` + `relationConstruction_stronger_no_no_closed`
  top theorem + `mount1_no_counterexample` by-contradiction shape.

**What was removed in iter 17 CATCH**:
* `DetectorRecord.hNoSingle` field — was miscategorized as paper primitive; now derived
  from `hNoTier1` via A74.1 `hNoSingle_of_hNoTier1` (one-step Lean logic).

**What A73 does NOT provide** (per anti-fake-progress rule + 乃依 §7 explicit direction):
* NO concrete instance of `B2StrongerSymmetryBreakingFixedPointSetup LD` for any specific LD.  All fields are
  caller-supplied paper records.
* NO Lean-ized versions of the paper primitives 乃依 §§1-4 depend on:
  - Whitney line-graph reconstruction (external classical theorem; existing Cert boundary)
  - First faithful visible layer construction (乃依 §1.1 / §2.1 / §3.1)
  - Boolean Venn algebra definability decision (乃依 §2.1)
  - Marker Hall reserve M16.3 abundance (乃依 §2.2)
  - Detector completeness case analysis on `h ∈ LD.H \ LD.G` (乃依 §1.2)
  - Finite minimization for LP1 (乃依 §1.3, iter 17 CATCH §4 marks Leanizable)
  - Residual action / active/passive kernel structure for V4 block (乃依 §§4.1-4.4)

**Iter 17 CATCH additional Lean-lane triggers**:
- A75 (future): finite minimization from `hMeet` + `Finset.filter` (CATCH §4 "Leanize").
- V4 passive block caller-packed record (CATCH §3): keep in V4 block construction, not `LocalData`.
- SingletonMoveLabelData (CATCH §2): if A05_Tagged lacks singleton API, add small record.

**No new axiom.  Cert count invariant: 18.**
-/

end FinalPaperRecord

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
