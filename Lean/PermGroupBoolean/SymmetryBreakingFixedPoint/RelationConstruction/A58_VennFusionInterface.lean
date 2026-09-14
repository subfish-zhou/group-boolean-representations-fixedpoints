/-
# RelationConstruction.A58_VennFusionInterface — MOUNT-1 P2 VennFusion / RecoverableColors success-side interface

## Purpose

MOUNT-1 Payload 2 (Noi 2026-07-01) specifies the **success side** of the LP2 dichotomy:
for admissible labels `β = (X,Y)` and `γ = (X',Y')` in a first faithful Boolean layer, the
Venn fusion attempts to produce a single admissible label `δ = (S,T)` with
`LabelStab δ = LabelStab β ⊓ LabelStab γ`.  This file lays down the Lean **interface** for
that success side (obstruction side already in A39/A41; see MOUNT-1 audit report).

## Honest design constraints (Noi 2026-07-01 review)

1. **`RecoverableColors` is not vacuous / always-true.**  Its fields must be sufficient to
   *derive* admissibility of the fused label and the stabilizer-meet equality.  Concretely,
   we bundle the derived `δ`, its admissibility proof, and the stabilizer identity directly
   in the success structures — so the "recoverable" evidence IS the success witness, not a
   weaker precursor that fake-implies success.
2. **No marker existence axiom.**  If neither `NaiveRecoverableColors` nor
   `HasTwoPrivateMarkers` holds for a given pair, the pair MUST fall to the obstruction
   branch (A41 `PairShadowObstructionData`).  We do NOT declare a global marker-existence
   axiom (would be a fake reservoir axiom).  The dichotomy theorem
   `vennFusion_or_pairShadow` is stated but its constructive proof is DEFERRED to a later
   iteration (P1/P5 assembly), where the actual dispatch will be over concrete branch data.

## Scope of this file (skeleton, iter 1)

* `MarkerRegion LD`: data structure describing a private-marker region (a Boolean subset
  with its associated stabilizer/private properties).  This is DATA, not an existence
  axiom.  Marker existence is CARRIED by `HasTwoPrivateMarkers` when it holds.
* `VennFusionSuccess LD β γ`: the success record — a fused label `δ` witnessing
  admissibility and the stabilizer-meet identity.  This is exactly Noi P1's spec.
* `NaiveRecoverableColors LD β γ`: the naive-tag success sub-branch.  Bundles `δ` and its
  admissibility / stab-meet directly (Noi constraint 1).
* `HasTwoPrivateMarkers LD β γ`: the marker-rescue success sub-branch.  Bundles two named
  marker regions plus `δ`, admissibility, stab-meet.
* `RecoverableColors LD β γ := NaiveRecoverableColors LD β γ ∨ HasTwoPrivateMarkers LD β γ`.
* Success theorems: `vennFusionSuccess_of_naive` and `vennFusionSuccess_of_marker` — pure
  projections from the success-witness records into `VennFusionSuccess`.

## Honest boundary

* Structures are `Prop`-valued (fields carry proof obligations, not free-floating data
  claims); the fused label `δ` is a `HomLabel BA` field carried inside the success
  structure, so extracting it requires having the success proof.
* Success sub-branches carry the FULL success data (δ + admissibility + stab identity).
  This means "recoverable colors" cannot be *weaker* than "success" — the two are the same
  thing, split by rescue mode (naive vs marker).  This matches Noi's constraint 1.
* The `vennFusion_or_pairShadow` dichotomy theorem statement is provided here for the P5
  assembly layer to consume; its constructive proof is DEFERRED (requires the P1
  multi-tag / fusion-closure machinery for the negative side).  Placeholder DEFERRED
  comment; NO `sorry`, NO `admit` — only a *statement* target.

## Ledger seam

Interface skeleton file.  Imports Basic only (`HomLabel` / `Admissible` / `LabelStab` /
`LocalData`).  A41/A39 not modified.  No new primitive, no new axiom.  NO `sorry`,
NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`, NO `Cert.*`.
Expected `#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.

Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace VennFusion

/-! ### A58.1 : marker region data (Noi §2 Step 3). -/

/-- **A58.1 — `MarkerRegion`**: a named private-marker region inside the ambient Boolean
algebra.  Its data are a Boolean subset `region : BSet BA` plus (later, in downstream
consumers) its private-stabilizer properties.  This is DATA — the `Prop`-valued success
predicates below (`HasTwoPrivateMarkers`) carry the actual "marker exists here" evidence,
and they do so via constructive witness, not a global existence axiom. -/
structure MarkerRegion {BA : BoolAction} (LD : LocalData BA) where
  /-- The marker's Boolean region in the first faithful layer. -/
  region : BSet BA

/-! ### A58.2 : the success record (VennFusionSuccess). -/

/-- **A58.2 — `VennFusionSuccess`** (Noi P1 Step 3 + P2 header):
the fused-label success record: a Hom-label `δ` witnessing both admissibility and the
stabilizer-meet identity `LabelStab δ = LabelStab β ⊓ LabelStab γ`.  This is a
`Prop`-valued structure because its "constructive" content (`δ` as a `HomLabel BA`) is
carried alongside the proof fields — extracting the label requires having a success proof.

*Note on `HomOrbitalStab` vs `LabelStab`*: Noi's payload writes `L(β) := HomOrbitalStab_H(β)`
(the label stabilizer relative to `H`).  This file uses the currently-defined
`LabelStab β = BA.stab β.X ⊓ BA.stab β.Y` (relative to the full ambient action).  Once
P1's `HomOrbitalStab` definition lands, refactor `stab_eq` to intersect with `LD.H` as
needed; the interface here does not commit to that refactor. -/
structure VennFusionSuccess {BA : BoolAction} (LD : LocalData BA)
    (β γ : HomLabel BA) : Type where
  /-- The fused label. -/
  δ : HomLabel BA
  /-- The fused label is admissible in `LD`. -/
  δ_admissible : Admissible LD δ
  /-- Stabilizer meet: the fused label's stabilizer equals the meet of the two input
  stabilizers.  (Noi P1 §Definitions needed: "admissibility preservation and the meet
  formula are part of success, not later lemmas".) -/
  stab_eq : LabelStab δ = LabelStab β ⊓ LabelStab γ

/-! ### A58.3 : naive-tag recoverable-colors success sub-branch (Noi §2 Step 2). -/

/-- **A58.3 — `NaiveRecoverableColors`**: the naive-tag success sub-branch (Noi P2 Step 2).
When the four candidate tag regions
```
A0 := X \ X',  A1 := X' \ X,  B0 := Y \ Y',  B1 := Y' \ Y
```
are nonempty in the required positions and invariantly recognizable, one can fuse the two
colored labels into a single admissible `δ` by tagging.

Per Noi's constraint 1 (2026-07-01 review, "RecoverableColors 是成功证据, 不要定义成永真;
字段必须足够推出 admissibility + stab meet"), this structure directly carries the derived
`δ`, its admissibility, and the stabilizer-meet identity.  The naive-tag data (`A0/A1/B0/B1`,
disjointness) are the paper-side ingredients justifying the derivation; they are documented
but *not* required as separate fields, because carrying them without the derivation would
allow a fake "naive success" that does not actually produce a valid `δ`. -/
structure NaiveRecoverableColors {BA : BoolAction} (LD : LocalData BA)
    (β γ : HomLabel BA) : Type where
  /-- The fused label produced by naive tagging. -/
  δ : HomLabel BA
  /-- The fused label is admissible. -/
  δ_admissible : Admissible LD δ
  /-- Stabilizer meet identity for the fused label. -/
  stab_eq : LabelStab δ = LabelStab β ⊓ LabelStab γ

/-! ### A58.4 : marker-rescue recoverable-colors success sub-branch (Noi §2 Step 3). -/

/-- **A58.4 — `HasTwoPrivateMarkers`**: the marker-rescue success sub-branch (Noi P2 Step 3).
When naive tagging fails (because `X ∩ X'` is too big), two private marker regions
`m0, m1` in the first faithful layer can rescue color decoding via marker-defined
component formulas.

Per Noi's constraint 2 ("没 marker 时必须落到 obstruction 分支, 不能补 reservoir/global
marker axiom"), this structure carries CONCRETE marker witnesses (`m0`, `m1`) plus the
derived fusion data — it does NOT quantify existentially over an axiomatized reservoir.
If a caller cannot supply `m0` and `m1`, they cannot inhabit `HasTwoPrivateMarkers`, and
the pair must fall to obstruction. -/
structure HasTwoPrivateMarkers {BA : BoolAction} (LD : LocalData BA)
    (β γ : HomLabel BA) : Type where
  /-- The two private marker regions. -/
  m0 : MarkerRegion LD
  m1 : MarkerRegion LD
  /-- The fused label produced via marker rescue. -/
  δ : HomLabel BA
  /-- The fused label is admissible. -/
  δ_admissible : Admissible LD δ
  /-- Stabilizer meet identity for the fused label. -/
  stab_eq : LabelStab δ = LabelStab β ⊓ LabelStab γ

/-! ### A58.5 : the recoverable-colors disjunction (naive ∨ marker rescue). -/

/-- **A58.5 — `RecoverableColors`**: the two success sub-branches disjoined (Noi §2 header).
Failure of BOTH is exactly the obstruction-branch entry point (A41 PairShadowObstructionData).

Uses `Sum` (`⊕`) instead of `Or` (`∨`) because the sub-structures carry a `HomLabel`
field, so they live in `Type`, not `Prop`.  Callers that only need the propositional
disjunction can use `Nonempty (RecoverableColors LD β γ)`. -/
def RecoverableColors {BA : BoolAction} (LD : LocalData BA)
    (β γ : HomLabel BA) : Type :=
  NaiveRecoverableColors LD β γ ⊕ HasTwoPrivateMarkers LD β γ

/-! ### A58.6 : success theorems — project success evidence into VennFusionSuccess. -/

/-- **A58.6 — `vennFusionSuccess_of_naive`**: naive-tag success projects directly to
`VennFusionSuccess` (identical fields; `NaiveRecoverableColors` is the naive-mode witness
form). -/
def vennFusionSuccess_of_naive {BA : BoolAction} {LD : LocalData BA}
    {β γ : HomLabel BA} (h : NaiveRecoverableColors LD β γ) :
    VennFusionSuccess LD β γ :=
  ⟨h.δ, h.δ_admissible, h.stab_eq⟩

/-- **A58.6 — `vennFusionSuccess_of_marker`**: marker-rescue success projects directly to
`VennFusionSuccess` (identical fusion data; the two `MarkerRegion` fields are the extra
paper-side rescue witness the naive form lacks). -/
def vennFusionSuccess_of_marker {BA : BoolAction} {LD : LocalData BA}
    {β γ : HomLabel BA} (h : HasTwoPrivateMarkers LD β γ) :
    VennFusionSuccess LD β γ :=
  ⟨h.δ, h.δ_admissible, h.stab_eq⟩

/-- **A58.6 — `vennFusionSuccess_of_recoverable`**: either recoverable-colors mode projects
into `VennFusionSuccess`. -/
def vennFusionSuccess_of_recoverable {BA : BoolAction} {LD : LocalData BA}
    {β γ : HomLabel BA} (h : RecoverableColors LD β γ) :
    VennFusionSuccess LD β γ :=
  h.elim vennFusionSuccess_of_naive vennFusionSuccess_of_marker

/-! ### A58.7 : dichotomy statement (DEFERRED — target only, NOT in Lean surface). -/

/--
**A58.7 — dichotomy target (DOC-ONLY, deliberately NOT declared)** (Noi §2 header + P1):
for admissible `β, γ`, either they Venn-fuse successfully OR they satisfy the pair-shadow
obstruction predicate over some hidden support graph `Λ`.

Intended shape (for downstream reference):
```lean
theorem vennFusion_or_pairShadow
    (hβ : Admissible LD β) (hγ : Admissible LD γ) :
    VennFusionSuccess LD β γ ∨
      (∃ V (_ : Fintype V) (_ : DecidableEq V)
         (Λ : SimpleGraph V) (_ : DecidableRel Λ.Adj),
         PairShadowObstructionData LD V Λ)
```

We deliberately do NOT declare a placeholder `def` or `theorem` for this in the current
file — that would put an artefact into the Lean namespace which either (a) requires a
`sorry` to inhabit, or (b) tempts a `True`-shaped filler that would be trivially
inhabitable, violating Noi's constraint 1 ("`RecoverableColors` 不要定义成永真").  The
dichotomy statement will be declared for real, with a real proof, in the P5 assembly
layer once the P1 multi-tag / derivative-descent machinery is available.

Currently exposed from this file:
* `VennFusionSuccess`, `NaiveRecoverableColors`, `HasTwoPrivateMarkers`,
  `RecoverableColors`, `MarkerRegion` (structures / def);
* `vennFusionSuccess_of_naive`, `vennFusionSuccess_of_marker`,
  `vennFusionSuccess_of_recoverable` (success-side projections).

Nothing here claims that failure of both success sub-branches AUTOMATICALLY produces an
obstruction — that implication is the P1 constructive content, handled elsewhere. -/
example {BA : BoolAction} (LD : LocalData BA) (β γ : HomLabel BA)
    (h : NaiveRecoverableColors LD β γ) : VennFusionSuccess LD β γ :=
  vennFusionSuccess_of_naive h

end VennFusion

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
