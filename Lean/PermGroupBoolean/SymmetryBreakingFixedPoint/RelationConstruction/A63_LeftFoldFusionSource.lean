/-
# RelationConstruction.A63_LeftFoldFusionSource — MOUNT-1 iter 6 canonical left-fold fusion source

## Purpose

MOUNT-1 iter 6 (Noi 2026-07-01) corrects an implicit over-claim in iter 5's future work
mention (`allPairsFusion_produces_plan`):

> "AllPairsFusionSuccess → Plan 太强 / 不对: 原始 pair 全成功并不自动给生成标签 δ01 与 β2
> 的 fusion success.
>
> 正确做法: 固定顺序就够, 但 hypothesis 必须是'沿固定顺序的生成 fusion 数据', 不是任意
> 顺序."

This file delivers the corrected API: an explicit **left-fold** fusion source that
carries, at each step, the pair-fusion success between the currently-fused prefix label
and the newly-appended one.  Then constructs the derivation to `Plan` via recursion.

## Iter 6 sub-tasks (per Noi's direction)

1. `LeftFoldFusionSource LD F δ` — inductive Type: `single hβ` base case (length-1
   family with admissible label) + `step prev hNext hFuse` recursive case (extend
   prefix by one new label with its admissibility and its pair fusion with the fused
   prefix).
2. `leftFold_to_plan` — theorem: `LeftFoldFusionSource LD F δ → Plan LD F δ`, by
   recursion on the source; each `step` becomes a `Plan.node` with a leaf right child.
3. `leftFold_to_source` — the `LeftFoldFusionSource → MultiTagClosureSource` corollary
   (a Σ wrapper picking out `δ` alongside the plan).

## Anti-fake-progress boundary

* NO axiom.
* `LeftFoldFusionSource` requires the CANONICAL fixed-order sequence of pair fusions
  (against the running `δ`), NOT bare all-pairs success.  Anyone supplying this
  structure has already done the paper-side dependency-tree work.
* The stronger, IMPRECISE `AllPairsFusionSuccess → Plan` implication is NOT declared
  anywhere — per Noi's iter 6 correction, that statement is mathematically wrong.
* `generatedFusionClosure` and `globalRecoverableColors_to_leftFoldFusionSource` (Noi's
  even-stronger-lemma names) are doc-only mentions; not declared.

## Ledger seam

Real-math file.  Imports A58 (VennFusionSuccess) + A62 (Plan, appendFamily,
MultiTagClosureSource).  Nothing modified.  No new primitive, no new axiom.  Expected
`#print axioms` cone: standard.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A62_FusionPlan

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace LeftFoldFusion

open VennFusion FusionPlan

/-! ### A63.1 : the LeftFoldFusionSource inductive. -/

/-- **A63.1 — `LeftFoldFusionSource`** (Noi 2026-07-01 iter 6, sub-task 1): the honest
canonical left-fold fusion source.

* `single hβ`: base case, a length-1 family `fun _ : Fin 1 => β` with admissible `β`;
  the fused label is `β` itself.
* `step prev hNext hFuse`: extend a prefix source of length `r` (with fused prefix
  label `δ`) by ONE new label `next` (with its admissibility `hNext`) plus a pair
  fusion `hFuse : VennFusionSuccess LD δ next`.  The extended family is
  `appendFamily F (fun _ : Fin 1 => next)` (length `r+1`); the new fused label is
  `hFuse.δ`.

CRITICAL: unlike `Plan`, `LeftFoldFusionSource` REQUIRES the fusion success on the
CURRENT (already-fused) prefix label paired with the NEW leaf, not merely all pairs of
originals.  This is exactly the "沿固定顺序的生成 fusion 数据" Noi's iter 6 asked for. -/
inductive LeftFoldFusionSource {BA : BoolAction} (LD : LocalData BA) :
    {r : ℕ} → (Fin r → HomLabel BA) → HomLabel BA → Type where
  | single {β : HomLabel BA} (hβ : Admissible LD β) :
      LeftFoldFusionSource LD (fun _ : Fin 1 => β) β
  | step {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA}
      (prev : LeftFoldFusionSource LD F δ)
      {next : HomLabel BA} (hNext : Admissible LD next)
      (hFuse : VennFusionSuccess LD δ next) :
      LeftFoldFusionSource LD (appendFamily F (fun _ : Fin 1 => next)) hFuse.δ

/-! ### A63.2 : the left-fold source → Plan derivation. -/

/-- **A63.2 — `leftFold_to_plan`** (Noi 2026-07-01 iter 6, sub-task 2): a left-fold
fusion source recursively assembles into an A62 `Plan`.  Each `step` unfolds into a
`Plan.node` whose right sub-plan is a `Plan.leaf` for the new label.

Proof by recursion on the source. -/
def leftFold_to_plan {BA : BoolAction} {LD : LocalData BA}
    {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA}
    (src : LeftFoldFusionSource LD F δ) : Plan LD F δ :=
  match src with
  | .single hβ => Plan.leaf hβ
  | .step prev hNext hFuse =>
      Plan.node (leftFold_to_plan prev) (Plan.leaf hNext) hFuse

/-! ### A63.3 : the left-fold source → MultiTagClosureSource corollary. -/

/-- **A63.3 — `leftFold_to_source`**: a left-fold fusion source packages into A62's
`MultiTagClosureSource` (the Σ-form).  This is the corollary Noi's iter 6 direction
called `leftFoldFusionSource_to_plan`; the target is `MultiTagClosureSource` (Σ δ,
Plan) so downstream A61 machinery can consume it via `multiTagClosure_of_source`. -/
def leftFold_to_source {BA : BoolAction} {LD : LocalData BA}
    {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA}
    (src : LeftFoldFusionSource LD F δ) : MultiTagClosureSource LD F :=
  ⟨δ, leftFold_to_plan src⟩

/-! ### A63.4 : deferred stronger surfaces (DOC-ONLY, per Noi iter 6). -/

/-!
**A63.4 — Deferred (DOC-ONLY)**:

Noi's iter 6 direction notes two even-stronger paper theorems that could later derive
`LeftFoldFusionSource` from more permissive hypotheses:

```lean
-- If you want to derive left-fold from all-pairs recoverability (STRONGER PAPER LEMMA):
allPairsFusion_to_leftFoldFusionSource :
  AllPairsFusionSuccess LD F → LeftFoldFusionSource LD F ???  -- wrong shape, see below

globalRecoverableColors_to_leftFoldFusionSource :
  (globally-strong recoverability hyp) → LeftFoldFusionSource LD F ???

generatedFusionClosure :
  ∀ generated δ, ∀ next β, VennFusionSuccess δ β  -- an even stronger paper lemma
```

Per Noi 2026-07-01: **do NOT declare or prove any of these here**.  The paper content
needed to derive `LeftFoldFusionSource` from cheaper hypotheses is a separate paper-side
lemma, whose Lean surface is future work.

The theorem-spine payload currently closes to `LeftFoldFusionSource LD F δ` as input
(via `leftFold_to_source → multiTagClosure_of_source → MultiTagClosureOnFamily → A61.5`).
The ONLY remaining paper-side blocker for `∃ i j, obstruction` is: build a
`LeftFoldFusionSource` on the family from Boolean-layer analysis.
-/

end LeftFoldFusion

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
