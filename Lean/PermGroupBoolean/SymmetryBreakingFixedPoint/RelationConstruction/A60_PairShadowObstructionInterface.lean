/-
# RelationConstruction.A60_PairShadowObstructionInterface — MOUNT-1 iter 3 obstruction existential surface

## Purpose

MOUNT-1 iter 3 (Noi 2026-07-01) delivers three interface pieces that sit between P2 (A58)
success-side and the eventual P1 induction / P5 assembly:

* `PairShadowObstructionExists LD β γ`: a `Prop`-level abbrev wrapping A41's
  `PairShadowObstructionData LD V Λ` via existential quantification over the hidden
  support graph data.  Per Noi 2026-07-01 iter 3, choice (β): explicit
  `∃ V _ _ Λ _, Nonempty (PairShadowObstructionData ...)` form; β / γ appear as
  declarative parameters (they name which pair the obstruction is "arising from") but do
  NOT enter the underlying data (A41's structure has no β / γ dependency).
* `no_single_of_multitag`: the small logical theorem discharging Noi payload 1's core
  contradiction — a `MultiTagFusionSuccess` on a family whose meet equals `LD.G` produces
  an admissible label `δ` with `HomOrbitalStab LD δ = LD.G`, contradicting the paper's
  `NoSingle` hypothesis.  Pure logic, one-line proof.
* `not_vennFusion_pair_to_obstruction_via_dichotomy`: the "no VennFusion ⇒ obstruction"
  surface, per Noi's iter 3 "若不能证, 结构化为 named input, 不 fake" directive.  This
  file does NOT claim to prove the dichotomy; it consumes a supplied dichotomy witness
  (a `hDicho : Nonempty (VennFusionSuccess ...) ∨ PairShadowObstructionExists ...`
  hypothesis) and resolves it against a `¬ Nonempty (VennFusionSuccess ...)` premise.

## Honest boundary

* `PairShadowObstructionExists` is a Prop-only wrapper.  No hidden marker existence, no
  reservoir axiom.  The A41 data source is fully transparent.
* `not_vennFusion_pair_to_obstruction_via_dichotomy` is HYPOTHESIS-CARRYING — it does
  NOT prove the dichotomy.  The dichotomy witness `hDicho` is a NAMED input, exactly
  matching Noi's "结构化为 named input" instruction.  Downstream (P5 assembly) supplies
  it by dispatching over concrete branch data.
* No induction anywhere in this file — per Noi's iter 3 explicit direction "iter 3 先不
  要碰 full Fin r induction. Full induction 需要 fusion closure/dependency tree, 现在
  直接做容易造假".
* No `sorry`, no `admit`, no `∨ True` filler, no dummy witnesses.

## Ledger seam

Interface / small-theorem file.  Imports A41 (for `PairShadowObstructionData`) + A58
(for `VennFusionSuccess`) + A59 (for `MultiTagFusionSuccess` and `MeetStabFamily`).  A41
/ A58 / A59 not modified.  No new primitive, no new axiom.  Expected `#print axioms`
cone: standard-only `[propext, Classical.choice, Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace PairShadowObstructionInterface

open VennFusion MultiTagFusion

/-! ### A60.1 : the pair-shadow obstruction existential surface (choice (β)). -/

/-- **A60.1 — `PairShadowObstructionExists`** (Noi 2026-07-01 iter 3, choice (β)):
a `Prop`-level abbrev saying "there exists an A41 obstruction packet arising from the
label pair `β, γ`".  The underlying `PairShadowObstructionData LD V Λ` (A41) does NOT
depend on `β, γ` (A41's structure carries no such dependency, per Noi's iter 3 note
"不要把 β γ 塞进 data 若 A41 现结构无此 dependency"); `β` and `γ` here are declarative
parameters naming which pair the obstruction is attributed to.

Uses the explicit `∃`-form (choice (β)) rather than a Σ-over-`V/Λ` wrapper: the caller
supplies the hidden graph carrier `V` and adjacency `Λ` alongside their `Fintype` /
`DecidableEq` / `DecidableRel` instances.  `Nonempty (PairShadowObstructionData ...)` is
the `Prop` shell around the A41 data record.

Doc note: the "arising from β γ" attribution is currently declarative-only — future
strengthenings could add a coherence field linking the obstruction data to the pair's
Boolean layer (not required by P1 target theorems). -/
def PairShadowObstructionExists {BA : BoolAction} (LD : LocalData BA)
    (_β _γ : HomLabel BA) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Λ : SimpleGraph V)
    (_ : DecidableRel Λ.Adj), Nonempty (PairShadowObstructionData LD V Λ)

/-! ### A60.2 : the small NoSingle contradiction (Noi P1 §Step 4 base case). -/

/-- **A60.2 — `no_single_of_multitag`** (Noi 2026-07-01 iter 3, second surface):
a `MultiTagFusionSuccess` on a family whose H-relative meet equals `LD.G` produces an
admissible label `δ` with `HomOrbitalStab LD δ = LD.G` — contradicting the paper's
`NoSingle` hypothesis.

This is the base-case contradiction inside Noi payload 1's §Step 4 induction: when the
full family compresses (via multi-tag fusion) to a single admissible label whose
H-relative stabilizer equals `G`, `NoSingle` fires.  Pure logic, one-line proof via
`stab_eq.trans hMeet`.

Note: the `NoSingle` hypothesis is stated in the paper convention `L(β) ≠ G` translated
to `HomOrbitalStab LD β ≠ LD.G`; both sides are `Subgroup BA.K0`, no coercion needed. -/
theorem no_single_of_multitag {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F : Fin r → HomLabel BA}
    (h : MultiTagFusionSuccess LD F)
    (hMeet : MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G) :
    False :=
  hNoSingle h.δ h.δ_admissible (h.stab_eq.trans hMeet)

/-! ### A60.3 : dichotomy-consuming surface (hypothesis-carrying, per iter 3 direction). -/

/-- **A60.3 — `not_vennFusion_pair_to_obstruction_via_dichotomy`** (Noi 2026-07-01 iter 3,
first surface, hypothesis-carrying per "若不能证, 结构化为 named input, 不 fake"):

If a dichotomy witness is supplied — asserting that for the given `β, γ` either the
`VennFusionSuccess` type is nonempty OR `PairShadowObstructionExists` — and if we know
the success side is empty, then the obstruction side follows.  Pure logic, one-line
`Or.resolve_left`.

This does NOT prove the dichotomy itself.  The dichotomy `hDicho` is a NAMED INPUT
supplied by the caller (in P5 assembly, by dispatching over concrete branch data).  This
file makes explicit the "consume the dichotomy" step so downstream code has a clean
theorem name to invoke, without pretending A58 / A60 alone can derive the dichotomy from
the marker-analysis paper content. -/
theorem not_vennFusion_pair_to_obstruction_via_dichotomy
    {BA : BoolAction} {LD : LocalData BA} {β γ : HomLabel BA}
    (hDicho : Nonempty (VennFusionSuccess LD β γ) ∨ PairShadowObstructionExists LD β γ)
    (hNoSucc : ¬ Nonempty (VennFusionSuccess LD β γ)) :
    PairShadowObstructionExists LD β γ :=
  hDicho.resolve_left hNoSucc

/-! ### A60.4 : deferred targets (DOC-ONLY). -/

/-!
**A60.4 — Deferred targets (DOC-ONLY, per Noi iter 3)**:

The following P1-payload targets are NOT declared in this file:

* `minimalDetectingFamily_multiTagFailure` (payload 1 §Final): needs `Fin r` induction
  over the family length, which Noi explicitly told us to defer:

  > "iter 3 先不要碰 full Fin r induction. Full induction 需要 fusion closure/dependency
  > tree, 现在直接做容易造假."

* `not_multiTagFusionSuccess_extract_pairShadow` (payload 1 §Step 5): needs the fusion
  closure / dependency tree machinery to project a failed multi-tag fusion back to an
  original leaf pair.

* Direct `vennFusion_or_pairShadow` dichotomy proof: needs the marker-analysis
  paper-side content that A58 explicitly deferred.

These remain intended future work.  A60 delivers only the interface pieces Noi's iter 3
directive named.
-/

end PairShadowObstructionInterface

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
