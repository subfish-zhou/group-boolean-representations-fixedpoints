/-
# RelationConstruction.A67_MinimalFamilyClassificationWiring — MOUNT-1 iter 11 downstream wiring to Classification5Way

## Purpose

MOUNT-1 iter 11 (Noi 2026-07-01) wires A66's `MatchingTriangleBranch` exit into A35's
`Classification5Way` disjunction — a **conditional wiring** only.  Nothing about the
concrete classification is claimed closed; the wiring composes existing constructors and
carries all paper-side seams explicitly.

Per Noi's iter 11 direction:

> "iter 11 走 downstream tail, 但只做 **conditional wiring**, 不要宣称 concrete
> classification closed.
>
> 目标: `minimalFamily_routes_to_classification5Way` (名字可按项目风格)
>
> 输入保留 named seams:
> - hStepOracle
> - hRouteData 或 hRoute
> - minimal family data F, hAll, hMeet, hNoSingle
> - 需要的 normal-form / branch dispatcher context
>
> 路线: A66 `minimalFamily_routes_to_matching` → `MatchingTriangleBranch LD` → 现有
> A11/A15/A35 branch injection → `Classification5Way LD`.
>
> 优先找已有 constructor/projection, 不要新造 branch semantics:
> - 若 A35 已有 `Classification5Way.matchingTriangle`/sum injection, 用它.
> - 若只有 `MatchingTriangleBranch → dispatch_witness`, 则 theorem 名改成
>   `minimalFamily_routes_to_dispatchWitness`, 不要硬造 Classification5Way.
>
> 不要接 `stronger_no_no_from_minimalDetectingFamily`, 除非 A35→A56 现有无缝 theorem
> 已存在.  iter 11 的验收是: A66 exit 能进入 main classification/dispatcher cone,
> 所有 remaining seams 显式输入."

## A35 API 现状

`Classification5Way LD : Prop` **是** 5-way `Or`-disjunction, 第 5 支为 `LocalFactor_MatchingTriangle
LD = Nonempty (MatchingTriangleBranch LD)`.  没有显式命名的 `Classification5Way.matchingTriangle`
constructor, 但 `Or.inr∘4 ⟨branch⟩` 一步 wrap 即可.  语义 clean, 不需 dispatch_witness
中转 —— 所以 iter 11 目标名保留 `minimalFamily_routes_to_classification5Way`.

`B2_reserveCover1_of_classification LD hNF hClass` 已在 A35, 接 `Classification5Way`
到 tier-1 cut `∃ β, Admissible β ∧ CutsToG β` (即 T16 unconditional shape 需要 NF).

## Iter 11 sub-tasks (delivered here)

1. `Classification5Way.ofMatchingTriangleBranch` — small injection helper: package a
   `MatchingTriangleBranch LD` into the 5th disjunct.  5-line `Or.inr∘4 ⟨·⟩` wrap.
2. `minimalFamily_routes_to_classification5Way` — main iter 11 wiring: A65 inputs +
   abstract route hypothesis → `Classification5Way LD`.
3. `minimalFamily_routes_to_classification5Way_concrete` — concrete variant using
   `PairShadowObstructionRouteData` (via `Classical.choice`-carrying
   `.toRoutesToMatching`).
4. `minimalFamily_forces_tier1_cut_via_classification` — final composition with A35's
   `B2_reserveCover1_of_classification` to reach tier-1 cut: A66 route + `LocalFactorNormalForm`
   input → `∃ β, Admissible β ∧ CutsToG β`.  **All 6 named seams (F/hAll/hMeet/hNoSingle
   /hStepOracle/hRoute + hNF) remain explicit paper-side inputs.**

## Honest boundary

* NO axiom introduced.  All axioms remain in `Certificates` (18) unchanged.
* NO claim that `Classification5Way` is closed.  Every declaration in this file needs
  paper-side named inputs (hStepOracle, hRoute/hRouteData) plus in the tier-1 target
  also `LocalFactorNormalForm`.
* NO `stronger_no_no_from_...`-style end-to-end assertion (per Noi's iter 11 explicit
  direction).  This file only asserts: "given A65 spine inputs + A66 route + NF, the
  minimal-family route enters the classification cone at the 5th (matching-triangle)
  branch, and A35's existing T16 wiring closes to tier-1 cut."
* NO fabricated `MatchingTriangleBranch` semantics.  The `ofMatchingTriangleBranch`
  helper is pure `Or.inr` + `Nonempty` wrap — no branch-content invention.

## Cone note

`minimalFamily_routes_to_classification5Way` is a **theorem** (Prop-valued conclusion,
`Classification5Way LD : Prop`).  Its cone should stay `[propext, Classical.choice,
Quot.sound]`.  The concrete variant uses `Classical.choice` via `RouteData.toRoutesToMatching`;
same cone.

## Ledger seam

Real-math file (small wiring + tier-1 composition).  Imports A35 + A66.  Nothing
modified.  No new primitive, no new axiom.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A35_Classification5Way
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A66_PairShadowRoutingInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace PairShadowRoute

open PairShadowObstructionInterface MinimalFamilyDispatcher LeftFoldDichotomy

/-! ### A67.1 : Classification5Way injection from a matching-triangle branch. -/

/-- **A67.1 — `Classification5Way.ofMatchingTriangleBranch`** (Noi 2026-07-01 iter 11
sub-task 1): a `MatchingTriangleBranch LD` witnesses the 5th disjunct of A35's
`Classification5Way`.  Pure `Or.inr∘4 ⟨·⟩` wrap — no branch semantics invented.

Named as a small helper to keep call sites tidy; the raw `Or.inr` chain is unwieldy. -/
def Classification5Way.ofMatchingTriangleBranch
    {BA : BoolAction} {LD : LocalData BA}
    (b : MatchingTriangleBranch LD) : Classification5Way LD :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨b⟩)))

/-! ### A67.2 : main iter 11 wiring (A65 inputs + abstract route → Classification5Way). -/

/-- **A67.2 — `minimalFamily_routes_to_classification5Way`** (Noi 2026-07-01 iter 11
sub-task 2, main): given A65's minimal-family inputs plus A66's abstract routing
hypothesis, route to `Classification5Way LD` via the 5th (matching-triangle) branch.

All paper-side seams are named inputs:
* `F, hAll, hMeet, hNoSingle` — A65 minimal-family paper data (unchanged from iter 9).
* `hStepOracle` — A64 step oracle (unchanged from iter 8).
* `hRoute` — A66 abstract routing hypothesis (new from iter 10). -/
theorem minimalFamily_routes_to_classification5Way
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, StepOracle LD δ next)
    (hRoute : PairShadowObstructionRoutesToMatching LD) :
    Classification5Way LD :=
  Classification5Way.ofMatchingTriangleBranch
    (minimalFamily_routes_to_matching F hAll hMeet hNoSingle hStepOracle hRoute)

/-! ### A67.3 : concrete-data variant using `PairShadowObstructionRouteData`. -/

/-- **A67.3 — `minimalFamily_routes_to_classification5Way_concrete`** (Noi 2026-07-01
iter 11 sub-task 3): concrete variant consuming `PairShadowObstructionRouteData` instead
of the abstract routing hypothesis.  Composes with A66's
`minimalFamily_routes_to_matching_concrete` (which itself uses `Classical.choice` for
existential extraction). -/
theorem minimalFamily_routes_to_classification5Way_concrete
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, StepOracle LD δ next)
    (hRouteData : PairShadowObstructionRouteData LD) :
    Classification5Way LD :=
  Classification5Way.ofMatchingTriangleBranch
    (minimalFamily_routes_to_matching_concrete F hAll hMeet hNoSingle hStepOracle hRouteData)

/-! ### A67.4 : tier-1 cut composition via A35 B2_reserveCover1_of_classification. -/

/-- **A67.4 — `minimalFamily_forces_tier1_cut_via_classification`** (Noi 2026-07-01
iter 11 sub-task 4): the full downstream composition to tier-1 cut.  Adds
`LocalFactorNormalForm` as an additional named input and applies A35's already-established
`B2_reserveCover1_of_classification` to package everything into the tier-1
`∃ β, Admissible β ∧ CutsToG β` conclusion.

**All 7 named seams remain explicit inputs**:
1. `F` — the minimal detecting family.
2. `hAll` — full-family admissibility.
3. `hMeet` — `MeetStabFamily F = LD.G` (detecting property).
4. `hNoSingle` — `NoSingle` clause.
5. `hStepOracle` — paper-side fusion-vs-obstruction step oracle.
6. `hRoute` — paper-side routing hypothesis.
7. `hNF` — `LocalFactorNormalForm LD` (paper normal-form input for T16).

This is the deepest downstream composition iter 11 attempts.  It is NOT
`stronger_no_no_from_minimalDetectingFamily` — the conclusion is A35's tier-1 shape,
not the sub-6 §1-§5 branch structure.  Everything upstream of `hRoute` is paper input;
the classification-content itself is still open (`LocalFactor_MatchingTriangle` is one
of five disjuncts and the ratifying witnesses for the other four are entirely orthogonal). -/
theorem minimalFamily_forces_tier1_cut_via_classification
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (hNF : LocalFactorNormalForm LD)
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, StepOracle LD δ next)
    (hRoute : PairShadowObstructionRoutesToMatching LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  B2_reserveCover1_of_classification LD hNF
    (minimalFamily_routes_to_classification5Way F hAll hMeet hNoSingle hStepOracle hRoute)

/-! ### A67.5 : concrete variant of tier-1 composition. -/

/-- **A67.5 — `minimalFamily_forces_tier1_cut_via_classification_concrete`**: concrete
variant of A67.4 consuming `PairShadowObstructionRouteData` instead of abstract routing
hypothesis. -/
theorem minimalFamily_forces_tier1_cut_via_classification_concrete
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (hNF : LocalFactorNormalForm LD)
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, StepOracle LD δ next)
    (hRouteData : PairShadowObstructionRouteData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  B2_reserveCover1_of_classification LD hNF
    (minimalFamily_routes_to_classification5Way_concrete
      F hAll hMeet hNoSingle hStepOracle hRouteData)

/-! ### A67.6 : deferred (DOC-ONLY). -/

/-!
**A67.6 — Deferred (DOC-ONLY, iter 11 charter boundary)**:

Per Noi's iter 11 explicit direction:

> "不要接 `stronger_no_no_from_minimalDetectingFamily`, 除非 A35→A56 现有无缝 theorem
> 已存在."

Not attempted here.  The A35→A56 path (`Classification5Way → stronger_no_no`) requires
consuming the other 4 branches (`LocalFactor_NaturalOrGK` / `LocalFactor_AffineExceptions`
/ `LocalFactor_RegularOrDRR` / `LocalFactor_ProductOrDiagonal`), each with its own
paper-side witnesses, plus the A56 K3 transport-closure spine (already at
`stronger_no_no_from_transport_closure`).  Composing all five branches into a single
`stronger_no_no_from_minimalDetectingFamily` end-to-end theorem is:

* Iter 12+ work if we continue the wiring lane;
* Paper-side (Noi) if we shift back to constructing concrete route/oracle from Boolean
  data.

**Iter 11 verification**: A66 exit (`MatchingTriangleBranch`) enters the main
classification/dispatcher cone via `Classification5Way.ofMatchingTriangleBranch`; A35's
`B2_reserveCover1_of_classification` closes to tier-1 cut; all remaining seams
(hStepOracle, hRoute/hRouteData, hNF, F/hAll/hMeet/hNoSingle) are visible explicit
inputs.  No hidden fake constructor; no un-supplied blocker.
-/

end PairShadowRoute

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
