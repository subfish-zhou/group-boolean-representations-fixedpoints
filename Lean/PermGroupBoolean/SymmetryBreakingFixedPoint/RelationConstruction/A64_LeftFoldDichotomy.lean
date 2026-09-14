/-
# RelationConstruction.A64_LeftFoldDichotomy — MOUNT-1 iter 7+8 left-fold source-or-obstruction

## Purpose

MOUNT-1 iter 7 (Noi 2026-07-01) defined the **left-fold dichotomy result** that
recursively decides, along the fixed left-fold order, whether the family compresses to
a `LeftFoldFusionSource` or terminates in a `PairShadowObstructionExists`.

MOUNT-1 iter 8 (Noi 2026-07-01) closes the recursion: with the corrected hypothesis
`∀ i, Admissible LD (F i)` (full-family admissibility, per Noi's iter 8 direction) and
a Type-valued step oracle, `leftFold_search` returns a `Result` for every finite family.

Per Noi's iter 7-8 direction:

> "start with β0; try to fuse current prefix label δk with β(k+1); if success, continue;
> if failure, output PairShadowObstructionExists; if all steps succeed, output
> LeftFoldFusionSource."
>
> iter 8: "把 `∀ i, Admissible LD (F i)` 显式放进 `leftFold_search` 是诚实且 Lean-friendly.
> Fin cast lemma 可只做局部 theorem, 不要暴露太大 API; 目标是让 source 分支 rewrite 到
> `appendFamily prefix last` 后用 `LeftFoldFusionSource.step`.  obstruction 分支 index lift:
> prefix obstruction 用 `Fin.castSucc`; generated-vs-leaf obstruction 用
> `obstruction_relabel` 临时投到 displayed pair, doc 保留 β/γ coherence caveat."

## Iter 7 sub-tasks (delivered here)

1. `StepDichotomy LD δ next : Prop` — per-step pair-fusion dichotomy prop (paper form).
2. `StepOracle LD δ next : Type` — the **Type-valued** oracle form: `VennFusionSuccess ⊕
   PLift PairShadowObstructionExists`.  Needed because `leftFold_search` is a `Type`-valued
   recursion; a `Prop`-valued dichotomy cannot be eliminated into `Type`.  The propositional
   `StepDichotomy` is derivable from the oracle (see `stepDichotomy_of_oracle`).
3. `Result LD F : Type` — inductive result: `.obstruction` (propositional `∃ i j : Fin (r+1),
   i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)`) or `.source` (Σ δ,
   `LeftFoldFusionSource LD F δ`).
4. `leftFold_search_base` — r=0 (length-1 family), always source.
5. `obstruction_relabel` — A60's β/γ-blind projection lemma.

## Iter 8 sub-tasks (delivered here)

6. `append_prefix_last` — local Fin-cast lemma: `appendFamily (F ∘ Fin.castSucc) (fun _ =>
   F (Fin.last r)) = F`.  Kept local (per iter 8 direction "不要暴露太大 API").
7. `sourceCast` — small transport helper for family-equality along `LeftFoldFusionSource`.
8. `leftFold_search` — **full recursion**: takes a Type-valued step oracle + full-family
   admissibility and returns a `Result` for every `F : Fin (r+1) → HomLabel`.

## Honest boundary

* NO axiom.  NO `sorry`, NO `admit`, NO `∨ True` filler.
* NO placeholder that pretends `AllPairsFusionSuccess → Plan` — the recursion honestly
  consumes the step oracle as its per-step paper input.
* The paper-side content encoded in the step oracle IS the entire fusion-dichotomy content
  Noi's LP2 §Step 3 wants; supplying it is the remaining paper-side blocker (already
  documented in A61's ledger).
* The `obstruction` witness relabels via `obstruction_relabel` (A60.β/γ-blind), doc'd as
  the β/γ coherence caveat Noi's iter 7 direction called out.
* Cert count invariant: **18**.

## Ledger seam

Real-math file (API + base case + full recursion).  Imports A60 + A63.  Nothing modified.
No new primitive, no new axiom.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A63_LeftFoldFusionSource

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace LeftFoldDichotomy

open VennFusion FusionPlan LeftFoldFusion PairShadowObstructionInterface

/-! ### A64.1 : step dichotomy prop (Noi iter 7 sub-task 1). -/

/-- **A64.1 — `StepDichotomy`** (Noi 2026-07-01 iter 7 sub-task 1): the per-step
pair-fusion dichotomy prop.  For any current prefix label `δ` and next label to fuse
`next`, either the Venn fusion succeeds or the pair-shadow obstruction exists.

Propositional form; sufficient for consumers that only need "one of the two holds".
For a computable/Type-valued dispatch (needed by `leftFold_search`), use `StepOracle`. -/
def StepDichotomy {BA : BoolAction} (LD : LocalData BA) (δ next : HomLabel BA) : Prop :=
  Nonempty (VennFusionSuccess LD δ next) ∨ PairShadowObstructionExists LD δ next

/-! ### A64.1b : step oracle (Type-valued dispatch, iter 8). -/

/-- **A64.1b — `StepOracle`** (Noi 2026-07-01 iter 8): the Type-valued step oracle.
`leftFold_search` recurses into a `Type`; a `Prop`-valued dichotomy cannot be eliminated
into `Type` (Lean's large-elimination restriction).  This oracle wraps the same content
in `Sum` (with `PLift` on the obstruction side to lift the `Prop` into `Type`).

Callers supplying `hStep : ∀ δ next, StepOracle LD δ next` have committed to a
constructive dispatch at every generated `δ` — this IS the paper's fusion-vs-obstruction
step content. -/
def StepOracle {BA : BoolAction} (LD : LocalData BA) (δ next : HomLabel BA) : Type :=
  VennFusionSuccess LD δ next ⊕ PLift (PairShadowObstructionExists LD δ next)

/-- **A64.1b′ — `stepDichotomy_of_oracle`**: an oracle immediately produces the
propositional dichotomy.  Directional: `StepOracle → StepDichotomy` is trivial; the
reverse requires classical choice (not needed here). -/
theorem stepDichotomy_of_oracle {BA : BoolAction} {LD : LocalData BA}
    {δ next : HomLabel BA} (h : StepOracle LD δ next) : StepDichotomy LD δ next :=
  match h with
  | .inl hFuse => Or.inl ⟨hFuse⟩
  | .inr hObs  => Or.inr hObs.down

/-! ### A64.2 : the left-fold dichotomy result type (Noi iter 7 sub-task 2). -/

/-- **A64.2 — `Result`** (Noi 2026-07-01 iter 7 sub-task 2): the result of the
left-fold dispatch.  Either there exists a distinct pair in the family with an
obstruction, or the family admits a canonical left-fold fusion source.

* `obstruction`: propositional `∃ i j : Fin (r+1), i ≠ j ∧ PairShadowObstructionExists
  LD (F i) (F j)`.  For `r = 0` (length-1 family) this constructor is vacuously
  unreachable (`Fin 1` cannot support `i ≠ j`).
* `source`: Σ δ, `LeftFoldFusionSource LD F δ`.

Per Noi's iter 7-8 "About original indices": the `obstruction` witness for a generated
`(δk, next)` pair is relabeled to a leaf pair via A60's β/γ-ignoring
`PairShadowObstructionExists` (`id` on the proof); this is the known β/γ coherence
caveat, documented until A41's data records originating labels. -/
inductive Result {BA : BoolAction} (LD : LocalData BA) :
    {r : ℕ} → (Fin (r+1) → HomLabel BA) → Type where
  | obstruction {r : ℕ} {F : Fin (r+1) → HomLabel BA}
      (h : ∃ i j : Fin (r+1), i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)) :
      Result LD F
  | source {r : ℕ} {F : Fin (r+1) → HomLabel BA}
      (h : Σ δ, LeftFoldFusionSource LD F δ) :
      Result LD F

/-! ### A64.3 : the left-fold search — BASE CASE (r=0, length-1 family). -/

/-- **A64.3 — `leftFold_search_base`** (Noi 2026-07-01 iter 7 sub-task 3, r=0 case):
for a length-1 family `F : Fin 1 → HomLabel BA` with `Admissible LD (F 0)`, the result
is always `.source ⟨F 0, .single h0⟩` (after rewriting `F` to `fun _ : Fin 1 => F 0`). -/
def leftFold_search_base {BA : BoolAction} {LD : LocalData BA}
    (F : Fin 1 → HomLabel BA) (h0 : Admissible LD (F 0)) : Result LD F :=
  .source ⟨F 0, by
    have hEq : F = (fun _ : Fin 1 => F 0) := by
      ext i; fin_cases i; rfl
    rw [hEq]
    exact .single h0⟩

/-! ### A64.4 : PairShadowObstructionExists relabeling helper. -/

/-- **A64.4 — `obstruction_relabel`**: A60's `PairShadowObstructionExists LD β γ` ignores
`β, γ` in its Prop body (declarative parameters only, see A60.1).  Therefore any
obstruction proof for `(β, γ)` is definitionally the same proof for any other pair
`(β', γ')`.  This trivial `id`-style lemma is named here for `leftFold_search`'s recursion,
where an obstruction found at a `(generated δ, next)` pair is relabeled to a leaf pair
`(F 0, F (Fin.last r))` — the same underlying `PairShadowObstructionData LD V Λ` witness
supports both.

Per Noi's iter 7 direction: this is HONESTLY DOCUMENTED as the β/γ coherence being
"not yet encoded"; future strengthening of A41 to remember originating labels would
render this relabeling non-trivial (and require a real projection lemma). -/
theorem obstruction_relabel {BA : BoolAction} {LD : LocalData BA}
    {β γ β' γ' : HomLabel BA}
    (h : PairShadowObstructionExists LD β γ) :
    PairShadowObstructionExists LD β' γ' :=
  h

/-! ### A64.5 : local Fin-cast lemma (iter 8 sub-task 6). -/

/-- **A64.5 — `append_prefix_last`** (Noi 2026-07-01 iter 8): the family-splitting
identity used by `leftFold_search`'s step case.  Splits `F : Fin (r+1) → α` into its
prefix `F ∘ Fin.castSucc : Fin r → α` and its last element `F (Fin.last r) : α`,
recovering `F` as their `appendFamily`.

Kept as a local theorem, not exported to RelationConstruction's public API, per Noi's iter 8 direction
"不要暴露太大 API". -/
theorem append_prefix_last {BA : BoolAction} (r : ℕ) (F : Fin (r+1) → HomLabel BA) :
    appendFamily (fun i : Fin r => F i.castSucc) (fun _ : Fin 1 => F (Fin.last r)) = F := by
  unfold appendFamily
  ext i
  refine Fin.addCases (motive := fun k =>
      Fin.append (fun i : Fin r => F i.castSucc) (fun _ : Fin 1 => F (Fin.last r)) k = F k)
      ?_ ?_ i
  · intro a
    rw [Fin.append_left]; rfl
  · intro b
    rw [Fin.append_right]
    have : b = 0 := Fin.eq_zero b
    subst this
    rfl

/-! ### A64.6 : source transport under family-equality (iter 8 sub-task 7). -/

/-- **A64.6 — `sourceCast`** (Noi 2026-07-01 iter 8): transport a `LeftFoldFusionSource`
along a family equality.  Given `F = G` at the same `Fin r`, a source for `F` is a source
for `G`.  Small helper needed because `▸` on the raw `Result.source` payload fails to
compute the motive automatically. -/
def sourceCast {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F G : Fin r → HomLabel BA} {δ : HomLabel BA}
    (hEq : F = G) (src : LeftFoldFusionSource LD F δ) : LeftFoldFusionSource LD G δ :=
  hEq ▸ src

/-! ### A64.7 : the full left-fold search (Noi iter 8 sub-task 8). -/

/-- **A64.7 — `leftFold_search`** (Noi 2026-07-01 iter 8): the full recursive dispatcher
along the fixed left-fold order.  Consumes a full-family admissibility hypothesis and a
Type-valued step oracle; returns `Result LD F` for every `F : Fin (r+1) → HomLabel BA`.

Per Noi's iter 8 direction on signature shape:

> "Paper 上 minimal detecting family 本来就是 admissible label family, 所以全族 admissibility
> 是已有输入, 不应从 `F 0` 推.  把它显式放进 `leftFold_search` 是诚实且 Lean-friendly."

Recursion structure:

* `r = 0`: single-element family, delegate to `leftFold_search_base` with `hAll 0`.
* `r+1`: recurse on prefix `F ∘ Fin.castSucc` (which has `r+1` elements) with the
  precomposed admissibility `hAll ∘ Fin.castSucc`.  Pattern-match on the prefix result:
  - **prefix obstruction** at indices `(i, j) : Fin (r+1)`: lift both indices via
    `Fin.castSucc` to obtain a valid obstruction witness in `Fin (r+2)`.
  - **prefix source** `⟨δ, prev⟩`: query `hStep δ (F (Fin.last (r+1)))`.
    - `Sum.inl hFuse` (fusion success): extend via `LeftFoldFusionSource.step`.  The
      raw step returns a source over `appendFamily prevF (fun _ => F last)`; rewrite to
      `F` using `append_prefix_last` + `sourceCast`.
    - `Sum.inr hObs` (obstruction): relabel via `obstruction_relabel` from `(δ, F last)`
      to `(F 0, F last)`, and package with `⟨0, Fin.last (r+1), _, _⟩` (indices
      distinct because `r+2 ≥ 2`).

Result type is `Type`-valued because the source case carries an inductive
`LeftFoldFusionSource` witness. -/
def leftFold_search {BA : BoolAction} {LD : LocalData BA}
    (hStep : ∀ δ next, StepOracle LD δ next) :
    ∀ (r : ℕ) (F : Fin (r+1) → HomLabel BA)
      (_hAll : ∀ i, Admissible LD (F i)),
      Result LD F
  | 0, F, hAll => leftFold_search_base F (hAll 0)
  | (r+1), F, hAll =>
      let prevF : Fin (r+1) → HomLabel BA := fun i => F i.castSucc
      let hAllPrev : ∀ i, Admissible LD (prevF i) := fun i => hAll i.castSucc
      match leftFold_search hStep r prevF hAllPrev with
      | .obstruction h =>
          Result.obstruction (by
            obtain ⟨i, j, hij, hObs⟩ := h
            exact ⟨i.castSucc, j.castSucc,
              fun heq => hij (Fin.castSucc_injective _ heq), hObs⟩)
      | .source ⟨δ, prev⟩ =>
          match hStep δ (F (Fin.last (r+1))) with
          | Sum.inl hFuse =>
              have hLast : Admissible LD (F (Fin.last (r+1))) := hAll (Fin.last (r+1))
              let step : LeftFoldFusionSource LD
                  (appendFamily prevF (fun _ : Fin 1 => F (Fin.last (r+1)))) hFuse.δ :=
                LeftFoldFusionSource.step prev hLast hFuse
              have hEq : appendFamily prevF (fun _ : Fin 1 => F (Fin.last (r+1))) = F :=
                append_prefix_last (r+1) F
              Result.source ⟨hFuse.δ, sourceCast hEq step⟩
          | Sum.inr hObs =>
              Result.obstruction ⟨0, Fin.last (r+1), by
                intro heq
                have h1 : (0 : ℕ) = r + 1 := by
                  have := congrArg (·.val) heq
                  simp at this
                exact absurd h1 (by omega),
                obstruction_relabel hObs.down⟩

/-! ### A64.8 : convenience theorem — leftFold_search always terminates in one of two shapes. -/

/-- **A64.8 — `exists_source_or_obstruction`** (Noi 2026-07-01 iter 8): for every finite
family with full-family admissibility and a step oracle, either a left-fold source exists
or a pair-shadow obstruction exists on some distinct pair.

This is the propositional projection of `leftFold_search`, giving downstream consumers a
`Prop`-only interface when the raw `Result` type is not needed. -/
theorem exists_source_or_obstruction {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hStep : ∀ δ next, StepOracle LD δ next) :
    (∃ δ, Nonempty (LeftFoldFusionSource LD F δ)) ∨
    (∃ i j : Fin (r+1), i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)) :=
  match leftFold_search hStep r F hAll with
  | .obstruction h => Or.inr h
  | .source ⟨δ, src⟩ => Or.inl ⟨δ, ⟨src⟩⟩

/-! ### A64.9 : coherence caveat (DOC-ONLY). -/

/-!
**A64.9 — β/γ coherence caveat (DOC-ONLY, per Noi iter 7-8)**:

The `obstruction` branch of `leftFold_search` invokes `obstruction_relabel` to project a
`PairShadowObstructionExists LD δ (F (Fin.last (r+1)))` at a *generated* prefix label `δ`
into a `PairShadowObstructionExists LD (F 0) (F (Fin.last (r+1)))` at the *displayed*
leaf pair `(F 0, F (Fin.last (r+1)))`.  This is trivially valid because A60.1's
`PairShadowObstructionExists` ignores its β/γ arguments in the body (they are declarative
parameters only).

**What this DOES NOT do**:

* It does NOT track which prefix label `δk` actually witnessed the obstruction internally.
* It does NOT establish that the underlying `PairShadowObstructionData LD V Λ` was
  originally constructed with reference to `(F 0, F last)` — it was constructed for the
  generated `(δ, F last)` pair.

**Why this is honest**:

* A41's `PairShadowObstructionData` records the pair-shadow graph combinatorics, NOT the
  originating label pair.  So the same data witness is genuinely re-labelable.
* Strengthening A41 to record originating labels (making relabel non-trivial) is a
  future paper enhancement, orthogonal to the current LP2 §Step 3 fusion-closure spine.

Downstream consumers (P5 assembly, A61 → §5 K3→branch bridge) currently only need the
propositional existence of *some* obstruction on *some* distinct leaf pair; this suffices.
-/

end LeftFoldDichotomy

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
