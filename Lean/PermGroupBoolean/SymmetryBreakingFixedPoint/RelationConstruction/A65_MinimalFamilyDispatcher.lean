/-
# RelationConstruction.A65_MinimalFamilyDispatcher — MOUNT-1 iter 9 P5 top-level dispatcher

## Purpose

MOUNT-1 iter 9 (Noi 2026-07-01) assembles the P5 **top-level dispatcher**: the pipeline
that connects the fusion-vs-obstruction spine (A58 → A59 → A60 → A61 → A62 → A63 → A64)
into a single named theorem consuming paper-side inputs and producing the
minimal-detecting-family obstruction conclusion.

Per Noi's iter 9 direction:

> "iter 9 转 P5 top-level 装配 kick-off. 目标不是证明 concrete step oracle, 而是把现在的
> pipeline 接到 classification skeleton:
> - 输入: minimal detecting family `F`, `hAllAdm`, `hMeet`, `hNoSingle`, `hStepOracle`.
> - 调 `leftFold_search` 得 `Result`.
> - obstruction 分支: 直接得到 `∃ i j, PairShadowObstructionExists ...`, 接 P4/A41
>   matching branch surface.
> - source 分支: `leftFold_to_source → multiTagClosure_of_source → A61 minimalFamily...`.
>
> 不要在 iter 9 构造 concrete `hStepOracle`; 这是 paper-side fusion-vs-obstruction
> dichotomy, 单独命名为 input.  P5 先证明 dispatcher consumes it."

## Iter 9 sub-tasks (delivered here)

1. `MinimalDetectingFamily_forces_obstruction` — the P5 top theorem: given paper-side
   inputs (full-family admissibility, meet-equals-G, NoSingle, step oracle), produce a
   distinct obstructed pair `∃ i j, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)`.
2. `MinimalDetectingFamily_forces_obstruction_from_dichotomy` — a `Prop`-only variant
   consuming `hStepDichotomy` (from `StepDichotomy` Prop instead of `StepOracle` Type),
   provided as a convenience surface for callers that only carry propositional dichotomy
   witnesses.  (Requires `Classical.choice` to lift Prop to Type oracle; the Type-oracle
   variant is preferred where available.)

## Pipeline structure

```
                          ┌─── Result.obstruction h ──→ return h
                          │
  leftFold_search hStep ──┤
                          │
                          └─── Result.source ⟨δ, src⟩ ──→ 
                                 hDicho := stepDichotomy_of_oracle ∘ hStep
                                 hClosure := multiTagClosure_of_source (leftFold_to_source src)
                                 A61.minimalFamily_forces_obstruction_given_multitagClosure
                                     hDicho hClosure hMeet hNoSingle
                                        ↓
                                 ∃ i j, i ≠ j ∧ PairShadowObstructionExists (F i) (F j)
```

Both branches produce the same conclusion type; both are honest (no `sorry`, no
fake construction).  The whole dispatcher takes paper-side inputs as named hypotheses.

## Honest boundary

* NO axiom introduced.  All existing axioms come from `PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Certificates`
  and remain 18.
* `hStepOracle` is a NAMED PAPER-SIDE INPUT.  This is exactly the
  fusion-vs-obstruction dichotomy paper content per Noi's iter 7-9 direction.  No
  attempt is made here to construct it from Boolean-layer data.
* The dispatcher reuses A61's `minimalFamily_forces_obstruction_given_multitagClosure`
  as recommended by Noi ("保持 spine 一致"): the source-branch supplies both `hDicho`
  and `hClosure` to A61's spine, so all logical reduction goes through the previously
  established minimal-family theorem.
* The obstruction branch's `∃ i j` witness uses `leftFold_search`'s search index
  (relabeled per A64.9 β/γ coherence caveat).

## Ledger seam

Real-math file (dispatcher only, all logic is 3-line `have` + `exact`).  Imports A60 +
A61 + A62 + A63 + A64.  Nothing modified.  No new primitive, no new axiom.  Expected
`#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.  Cert
count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A61_FusionClosureInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A62_FusionPlan
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A63_LeftFoldFusionSource
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A64_LeftFoldDichotomy

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace MinimalFamilyDispatcher

open VennFusion FusionPlan MultiTagFusion LeftFoldFusion FusionClosureInterface
open PairShadowObstructionInterface LeftFoldDichotomy

/-! ### A65.1 : the P5 top-level dispatcher (Noi iter 9 sub-task 1). -/

/-- **A65.1 — `MinimalDetectingFamily_forces_obstruction`** (Noi 2026-07-01 iter 9, P5
top-level dispatcher).

Given the paper-side inputs describing a minimal detecting family `F`:
* `hAll` — full-family admissibility (iter 8's corrected hypothesis shape).
* `hMeet` — the H-meet of the family equals `LD.G` (the detecting property).
* `hNoSingle` — the paper's `NoSingle` clause: no single admissible label reaches `LD.G`.
* `hStepOracle` — the paper-side fusion-vs-obstruction step oracle (`StepOracle`
  Type-valued, so `leftFold_search`'s Type-recursion can dispatch).

We produce a **distinct obstructed pair** in the family:
`∃ i j : Fin (r+1), i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)`.

Pipeline (per Noi iter 9 direction):

1. Invoke `leftFold_search hStepOracle r F hAll` → `Result LD F`.
2. **obstruction branch**: the result directly carries the conclusion.
3. **source branch**: package the source into a closure witness and hand to A61's
   `minimalFamily_forces_obstruction_given_multitagClosure`, which derives the same
   obstruction conclusion through the spine (all-pairs → multi-tag → NoSingle contradiction
   → False.elim). -/
theorem MinimalDetectingFamily_forces_obstruction
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, StepOracle LD δ next) :
    ∃ i j : Fin (r+1), i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j) := by
  match leftFold_search hStepOracle r F hAll with
  | .obstruction h => exact h
  | .source ⟨_δ, src⟩ =>
      -- Source branch: derive hDicho + hClosure, invoke A61's minimalFamily theorem.
      have hDicho : PairFusionDichotomyOnFamily LD F :=
        fun i j _ => stepDichotomy_of_oracle (hStepOracle (F i) (F j))
      have hClosure : MultiTagClosureOnFamily LD F :=
        multiTagClosure_of_source (leftFold_to_source src)
      exact minimalFamily_forces_obstruction_given_multitagClosure
        hDicho hClosure hMeet hNoSingle

/-! ### A65.2 : Prop-only convenience surface (Noi iter 9 sub-task 2, optional). -/

/-- **A65.2 — `MinimalDetectingFamily_forces_obstruction_from_dichotomy`** (Noi 2026-07-01
iter 9, convenience surface).

A `Prop`-only variant of A65.1: consumes the propositional pair-dichotomy `∀ i j,
PairFusionDichotomyOnFamily`-style predicate instead of the Type-valued step oracle.

Since A65.1 requires a Type-oracle to invoke `leftFold_search`, this variant simply
delegates to A61's minimal-family theorem directly (which is `Prop`-based throughout).
It bypasses the `leftFold_search` machinery entirely.  Provided for callers that have
already extracted a `PairFusionDichotomyOnFamily` witness by other means and don't need
the source-side computational search.

Both A65.1 and A65.2 produce the same conclusion.  A65.1 is preferred when the caller
has a step oracle (constructive dispatch, aligned with iter 8 spine); A65.2 is preferred
when the caller has a family-level dichotomy + closure witness prepared elsewhere. -/
theorem MinimalDetectingFamily_forces_obstruction_from_dichotomy
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F : Fin r → HomLabel BA}
    (hDicho : PairFusionDichotomyOnFamily LD F)
    (hClosure : MultiTagClosureOnFamily LD F)
    (hMeet : MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G) :
    ∃ i j : Fin r, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j) :=
  minimalFamily_forces_obstruction_given_multitagClosure
    hDicho hClosure hMeet hNoSingle

/-! ### A65.3 : downstream branch surfaces (DOC-ONLY, deferred to iter 10). -/

/-!
**A65.3 — Deferred downstream branches (DOC-ONLY, iter 10)**:

The P5 dispatcher's obstruction conclusion `∃ i j, PairShadowObstructionExists` feeds
into two independent downstream lanes (per Noi's iter 9 direction "接 P4/A41 matching
branch surface"):

1. **P4/A41 matching branch** (partially in A41 + A47):
   ```
   PairShadowObstructionExists → PairShadowObstructionData → V4MatchingBlockData
     → PairShadowTriangleTransport → MatchingTriangle
   ```
   Then A15's cut-transport machinery consumes the matching triangle.

2. **§3 K3→branch bridge** (partially in A47 + A41.no_claw + A57's PrimitiveNodeB
   dispatcher): the paired non-vacuity capstone (A51's caveat) + K3 transport closure
   (A54) route the matching triangle into the branch tower.

These bridges are ALREADY built (A41–A57); iter 10 would connect the P5 exit at
`∃ i j, ...` to the entry of one or both bridges, producing a fully composed
`stronger_no_no_from_...` end-to-end theorem.  Not attempted here — iter 9 charter is
just the dispatcher itself.
-/

end MinimalFamilyDispatcher

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
