/-
# RelationConstruction.A61_FusionClosureInterface — MOUNT-1 iter 4 Fin r induction 技术准备 / fusion-closure helper

## Purpose

MOUNT-1 iter 4 (Noi 2026-07-01) attacks the technical preparation for the payload-1
`minimalDetectingFamily_multiTagFailure` theorem, WITHOUT doing the P5 skeleton (which
would only consume named hypotheses without reducing the main blocker).

Per Noi's iter 4 direction:

> "先攻 Fin r induction 技术准备 / fusion-closure helper, 不做 P5 skeleton.
> 理由: P5 现在只能消费 named hypothesis, 不能减少主 blocker; 而 MOUNT-1 真 delta 是
> P1/P2→obstruction. 先把 theorem spine 做实"

This file delivers the four theorem-spine pieces Noi named:

1. `PairFusionDichotomyOnFamily LD F` — family-level dichotomy pack (not per-pair
   over-packaging; just the `∀ i j, i≠j → success ∨ obstruction` shape).
2. `AllPairsFusionSuccess LD F` — the "all pairs Venn-fuse" success side of the family
   dichotomy.
3. `exists_obstruction_or_all_pairs_fuse` — Prop-level extraction: from the family
   dichotomy, either some pair carries an obstruction, or all pairs Venn-fuse.
   Proved constructively via `by_cases`.
4. `multiTagFusion_of_allPairsFusion` — the fusion closure statement.  Per Noi's iter 4
   direction "若现在不能证, 就作为 named hypothesis in next theorem, 不 fake", this is
   DECLARED as a hypothesis input (a type abbreviation for the hypothesis shape); NOT
   proved here.  The next theorem consumes it as a `MultiTagClosure` named input.
5. `minimalFamily_forces_obstruction_given_multitagClosure` — the closable target
   theorem: given the closure hypothesis + `MeetStabFamily = LD.G` + `NoSingle`, extracts
   `∃ i j, obstruction`.  Uses A60 `no_single_of_multitag` to derive contradiction on the
   all-pairs-fuse branch.

## Honest boundary

* No fusion-closure axiom.  `multiTagFusion_of_allPairsFusion` is a HYPOTHESIS shape
  (type abbreviation), consumed as named input.  Downstream (P5 assembly or a dedicated
  fusion-closure proof file) supplies it via dependency-tree / multi-tag construction.
* No `sorry`, no `admit`, no `∨ True` filler.
* No Fin r **structural** induction on the family length yet — the closable theorem uses
  case analysis on the dichotomy extraction (a decidable-classical `by_cases`), not
  induction on `r`.  Structural Fin-r induction remains a future iter target.

## Ledger seam

Interface + small-theorem file.  Imports A58 (`VennFusionSuccess`) + A59
(`MultiTagFusionSuccess`, `MeetStabFamily`, `HomOrbitalStab`) + A60
(`PairShadowObstructionExists`, `no_single_of_multitag`).  No modification of upstream
files.  No new primitive, no new axiom.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace FusionClosureInterface

open VennFusion MultiTagFusion PairShadowObstructionInterface

/-! ### A61.1 : family-level dichotomy pack (Noi iter 4 piece 1). -/

/-- **A61.1 — `PairFusionDichotomyOnFamily`** (Noi 2026-07-01 iter 4, direction 1):
family-level dichotomy pack.  For every distinct index pair in the family, either the
Venn fusion succeeds (`Nonempty (VennFusionSuccess ...)`) or the pair-shadow obstruction
exists (`PairShadowObstructionExists ...`).

Not per-pair over-packaged — just the pointwise Prop for every ordered distinct pair. -/
def PairFusionDichotomyOnFamily {BA : BoolAction} (LD : LocalData BA) {r : ℕ}
    (F : Fin r → HomLabel BA) : Prop :=
  ∀ i j : Fin r, i ≠ j →
    Nonempty (VennFusionSuccess LD (F i) (F j))
      ∨ PairShadowObstructionExists LD (F i) (F j)

/-! ### A61.2 : all-pairs Venn-fuse success pack (Noi iter 4 piece 2). -/

/-- **A61.2 — `AllPairsFusionSuccess`** (Noi 2026-07-01 iter 4, direction 2): the
"all pairs Venn-fuse" success side of the family dichotomy.  Directly the pointwise
`∀ i j, i≠j → Nonempty (VennFusionSuccess ...)` per Noi's directive:

> "`AllPairsFusionSuccess` 可以只是 `∀ i j, i≠j → Nonempty (VennFusionSuccess ...)`" -/
def AllPairsFusionSuccess {BA : BoolAction} (LD : LocalData BA) {r : ℕ}
    (F : Fin r → HomLabel BA) : Prop :=
  ∀ i j : Fin r, i ≠ j → Nonempty (VennFusionSuccess LD (F i) (F j))

/-! ### A61.3 : obstruction extraction (Noi iter 4 piece 3, CONSTRUCTIVE). -/

/-- **A61.3 — `exists_obstruction_or_all_pairs_fuse`** (Noi 2026-07-01 iter 4,
direction 3): from the family dichotomy, either some pair carries an obstruction, or
all pairs Venn-fuse.  Proved via classical `by_cases` on the obstruction-existence
disjunct.  Pure logic. -/
theorem exists_obstruction_or_all_pairs_fuse
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F : Fin r → HomLabel BA}
    (hDicho : PairFusionDichotomyOnFamily LD F) :
    (∃ i j : Fin r, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j))
      ∨ AllPairsFusionSuccess LD F := by
  by_cases h : ∃ i j : Fin r, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)
  · exact Or.inl h
  · refine Or.inr (fun i j hij => ?_)
    have hNoObs : ¬ PairShadowObstructionExists LD (F i) (F j) := by
      intro hObs
      exact h ⟨i, j, hij, hObs⟩
    exact (hDicho i j hij).resolve_right hNoObs

/-! ### A61.4 : fusion closure statement — HYPOTHESIS SHAPE (Noi iter 4 piece 4). -/

/-- **A61.4 — `MultiTagClosureOnFamily`** (Noi 2026-07-01 iter 4, direction 4, HYPOTHESIS
shape): the fusion-closure statement type "all-pairs Venn-fuse implies multi-tag fusion
success".  Per Noi's directive:

> "不要直接声称 `AllPairsFusionSuccess → MultiTagFusionSuccess F`, 这就是 fusion
> closure 的数学内容 ... 若现在不能证, 就作为 named hypothesis in next theorem, 不 fake"

We DECLARE this as a Prop abbreviation for the hypothesis, NOT as a proved theorem.
The next theorem (A61.5) consumes it as a `MultiTagClosure` named input.  Downstream code
(fusion-closure iter or P5 assembly) supplies it via the paper's dependency-tree /
multi-tag construction.

Uses `Nonempty (MultiTagFusionSuccess ...)` on the RHS since `MultiTagFusionSuccess` is
`Type`-valued (carries `δ`); the closure existence is a Prop. -/
def MultiTagClosureOnFamily {BA : BoolAction} (LD : LocalData BA) {r : ℕ}
    (F : Fin r → HomLabel BA) : Prop :=
  AllPairsFusionSuccess LD F → Nonempty (MultiTagFusionSuccess LD F)

/-! ### A61.5 : the closable target theorem (Noi iter 4 piece 5). -/

/-- **A61.5 — `minimalFamily_forces_obstruction_given_multitagClosure`** (Noi 2026-07-01
iter 4, direction 5, the CLOSABLE target).

Given:
* the family dichotomy `hDicho : PairFusionDichotomyOnFamily LD F`,
* the fusion-closure hypothesis `hClosure : MultiTagClosureOnFamily LD F`,
* the "detect G" clause `hMeet : MeetStabFamily LD F = LD.G`,
* the paper `NoSingle` hypothesis `hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G`,

we extract a distinct obstructed pair `∃ i j, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)`.

Proof: `exists_obstruction_or_all_pairs_fuse` gives a dichotomy.  The `Or.inl` branch is
exactly our conclusion.  The `Or.inr` branch (all-pairs fuse) enters the closure
hypothesis to obtain `MultiTagFusionSuccess LD F`, then A60 `no_single_of_multitag`
derives `False` from `MeetStabFamily = LD.G + NoSingle`.  A `False` in the `Or.inr` case
lets us fabricate the conclusion via `False.elim`.

This is exactly the Fin r induction Noi told us to defer, but with the induction step
(all-pairs → multi-tag) EXTRACTED into a named hypothesis (`MultiTagClosureOnFamily`),
so the ambient proof is purely deductive and contains no fake induction.  The remaining
work is exactly: prove `MultiTagClosureOnFamily` (fusion closure) in a future iter, and
this theorem becomes fully closed. -/
theorem minimalFamily_forces_obstruction_given_multitagClosure
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F : Fin r → HomLabel BA}
    (hDicho : PairFusionDichotomyOnFamily LD F)
    (hClosure : MultiTagClosureOnFamily LD F)
    (hMeet : MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G) :
    ∃ i j : Fin r, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j) := by
  rcases exists_obstruction_or_all_pairs_fuse hDicho with hObs | hAll
  · exact hObs
  · -- All-pairs fuse → invoke closure → get MultiTagFusionSuccess → NoSingle contradiction.
    obtain ⟨hMulti⟩ := hClosure hAll
    exact absurd (no_single_of_multitag hMulti hMeet hNoSingle) not_false

end FusionClosureInterface

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
