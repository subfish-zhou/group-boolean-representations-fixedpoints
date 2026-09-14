/-
# RelationConstruction.A66_PairShadowRoutingInterface — MOUNT-1 iter 10 P4/A41 matching-branch routing

## Purpose

MOUNT-1 iter 10 (Noi 2026-07-01) builds the **honest first layer** of the downstream
bridge from A65's exit (`∃ i j, PairShadowObstructionExists`) to the classification
skeleton's matching-triangle branch.

Per Noi's iter 10 direction:

> "iter 10 不要直接 claim end-to-end `stronger_no_no_from_minimalDetectingFamily`, 因为
> A65 exit 现在是 `PairShadowObstructionExists` (βγ coherence erased) 而不是 explicit
> `PairShadowObstructionData + k3Iso + transport` branch witness.  先做下游 bridge 的
> honest first layer:
> 1. 定义 `PairShadowObstructionRoutesToMatching LD : Prop := ∀ β γ, PairShadowObstructionExists
>    LD β γ → MatchingTriangleBranch LD` (或项目 branch 名).
> 2. 证 dispatcher theorem: `minimalFamily_routes_to_matching : A65 inputs +
>    PairShadowObstructionRoutesToMatching LD → MatchingTriangleBranch LD`.
> 3. 若 A41 已有 `K3_pairShadow_to_matchingTriangleWitness` but needs explicit
>    `PairShadowTriangleTransport`, 再定义 route hypothesis 更贴近现 API:
>    `PairShadowObstructionRouteData LD` carries a function from `PairShadowObstructionExists`
>    to `PairShadowTriangleTransport ...` / `MultiAtomTier2GraphCellWitness LD`."

## Iter 10 sub-tasks (delivered here)

1. `PairShadowObstructionRoutesToMatching LD : Type _` — the **abstract routing
   hypothesis**: given propositional obstruction existence, produce a concrete
   `MatchingTriangleBranch`.  Type-valued (not Prop) because `MatchingTriangleBranch` is
   `Type _`; the function type `Prop → Type` itself is `Type` (function types), which
   sidesteps the large-elimination restriction (only *elimination* is restricted, not
   function abstraction).
2. `minimalFamily_routes_to_matching` — A65 inputs + routing hypothesis → concrete
   `MatchingTriangleBranch LD`.
3. `PairShadowObstructionRouteData LD` — the **concrete route data**: carries a
   `∀ β γ, PairShadowObstructionExists β γ → Σ V _ _ Λ _, PairShadowTriangleTransport LD Λ`
   function.  Closer to A41's actual API.
4. `PairShadowObstructionRouteData.toRoutesForAllPairs` — the concrete data yields a
   per-(β,γ) `MatchingTriangleBranch` via A41's `toMatchingTriangleBranch`.
5. `PairShadowObstructionRouteData.toRoutesToMatching` — the concrete data induces the
   abstract routing hypothesis (using `Classical.choice` inside `Exists.choose` to
   extract β,γ from the existential).

## Signature shape adjustment (iter 10 §1 refinement)

Noi's iter 10 §1 wrote the routing hypothesis as
`∀ β γ, PairShadowObstructionExists LD β γ → MatchingTriangleBranch LD`.  In Lean this
prevents the dispatcher's `by obtain ⟨i,j,_,hObs⟩ := ...; hRoute (F i) (F j) hObs`
pattern: `obtain` on a `Prop`-valued `∃` can only eliminate into `Prop`, not into
`Type`-valued `MatchingTriangleBranch`.  **Adjustment** (honest fit): re-shape the
routing hypothesis to consume the propositional existential `∃ β γ, PairShadowObstructionExists
LD β γ` (a single Prop input) rather than universally quantifying (β,γ).  This preserves
the semantic content — "for any β,γ where an obstruction exists, a matching branch
follows" — while letting `hRoute` apply in a Type-valued context.  The
`toRoutesForAllPairs` variant keeps the per-(β,γ) shape for callers that want it.

## Honest boundary

* NO axiom introduced.
* Route hypotheses are NAMED PAPER-SIDE INPUTS.  This iter 10 file does NOT construct
  concrete route data from Boolean-layer facts — that is the paper-side content of A41's
  §Step-C cut+k3Iso reconstruction (per Noi: "先把 route hypothesis interface 接到 branch").
* `Classical.choice` is used inside `PairShadowObstructionRouteData.toRoutesToMatching`
  to extract β,γ from an existential.  This is minimal, localized, and appears in the
  cone as `Classical.choice`; downstream consumers seeking to avoid classical choice can
  invoke `PairShadowObstructionRouteData.toRoutesForAllPairs` directly with specific β,γ.
* `MinimalDetectingFamily_forces_obstruction` (A65) already produces a propositional
  witness `∃ i j, ...`; the dispatcher packages it as `∃ β γ, ...` (via `⟨F i, F j, hObs⟩`)
  and hands to the routing hypothesis.  No fake constructor is invented.

## Ledger seam

Real-math file (small interface + dispatcher).  Imports A41 + A60 + A65.  Nothing
modified.  No new primitive, no new axiom.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A60_PairShadowObstructionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A65_MinimalFamilyDispatcher

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace PairShadowRoute

open PairShadowObstructionInterface MinimalFamilyDispatcher

/-! ### A66.1 : abstract routing hypothesis (Noi iter 10 sub-task 1). -/

/-- **A66.1 — `PairShadowObstructionRoutesToMatching`** (Noi 2026-07-01 iter 10 sub-task 1):
the abstract routing hypothesis.  Given the propositional existence of some pair-shadow
obstruction (β,γ,evidence), produce a concrete `MatchingTriangleBranch` witness.

**Type-valued** rather than `Prop`, because `MatchingTriangleBranch` is `Type _`.  The
function type itself is not restricted by large elimination (only *elimination* on a
`Prop` inductive is restricted, not function abstraction over `Prop` domains).

**Signature refinement** vs Noi's iter 10 §1 sketch (`∀ β γ, PairShadowObstructionExists
→ Branch`): reshaped to `(∃ β γ, PairShadowObstructionExists) → Branch`.  Semantically
equivalent under `∀`/`∃` currying; the reshaping is needed so the dispatcher can `obtain`
from A65's `∃ i j, ...` conclusion (Prop) and hand the wrapped existential to `hRoute` —
otherwise we'd need to eliminate the `∃` into `Type` (forbidden).  A per-(β,γ) variant
is provided by `PairShadowObstructionRouteData.toRoutesForAllPairs` below. -/
def PairShadowObstructionRoutesToMatching {BA : BoolAction} (LD : LocalData BA) : Type _ :=
  (∃ β γ : HomLabel BA, PairShadowObstructionExists LD β γ) → MatchingTriangleBranch LD

/-! ### A66.2 : the P5→matching dispatcher (Noi iter 10 sub-task 2). -/

/-- **A66.2 — `minimalFamily_routes_to_matching`** (Noi 2026-07-01 iter 10 sub-task 2):
the honest first-layer downstream dispatcher.  Given A65's inputs (paper-side family +
step oracle) plus the routing hypothesis, produce a concrete `MatchingTriangleBranch LD`.

Proof: apply A65 `MinimalDetectingFamily_forces_obstruction` to obtain `∃ i j, i ≠ j ∧
PairShadowObstructionExists LD (F i) (F j)`.  Repackage as `∃ β γ, ...` (dropping the
distinctness clause, which the routing hypothesis doesn't need).  Hand to `hRoute`. -/
def minimalFamily_routes_to_matching {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, LeftFoldDichotomy.StepOracle LD δ next)
    (hRoute : PairShadowObstructionRoutesToMatching LD) :
    MatchingTriangleBranch LD :=
  hRoute (by
    obtain ⟨i, j, _hij, hObs⟩ :=
      MinimalDetectingFamily_forces_obstruction F hAll hMeet hNoSingle hStepOracle
    exact ⟨F i, F j, hObs⟩)

/-! ### A66.3 : concrete route data closer to A41's API (Noi iter 10 sub-task 3). -/

/-- **A66.3 — `PairShadowObstructionRouteData`** (Noi 2026-07-01 iter 10 sub-task 3):
concrete route data.  Carries a function from `PairShadowObstructionExists LD β γ` to
a concrete `Σ V _ _ Λ _, PairShadowTriangleTransport LD Λ` — the exact `Type`-level
structure A41 expects for its `toMatchingTriangleBranch` construction.

This structure is closer to A41's actual API than the abstract `PairShadowObstructionRoutesToMatching`.
Downstream provers building A66 route hypotheses on top of Boolean-layer facts should
usually build a `PairShadowObstructionRouteData` and use `toRoutesToMatching` to obtain
the abstract routing hypothesis. -/
structure PairShadowObstructionRouteData {BA : BoolAction} (LD : LocalData BA) : Type _ where
  /-- The per-(β,γ) reconstruction of A41's transport data from propositional evidence. -/
  route : ∀ β γ, PairShadowObstructionExists LD β γ →
    Σ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (Λ : SimpleGraph V) (_ : DecidableRel Λ.Adj),
      PairShadowTriangleTransport LD Λ

/-! ### A66.4 : concrete → per-(β,γ) branch (Noi iter 10 sub-task 4). -/

/-- **A66.4 — `PairShadowObstructionRouteData.toRoutesForAllPairs`**: concrete route
data yields a `MatchingTriangleBranch` for every specified (β,γ) with propositional
obstruction evidence.  Composes `route` with A41's `PairShadowTriangleTransport.toMatchingTriangleBranch`. -/
def PairShadowObstructionRouteData.toRoutesForAllPairs
    {BA : BoolAction} {LD : LocalData BA}
    (h : PairShadowObstructionRouteData LD) :
    ∀ β γ, PairShadowObstructionExists LD β γ → MatchingTriangleBranch LD :=
  fun β γ hExists =>
    let ⟨_V, _, _, _Λ, _, t⟩ := h.route β γ hExists
    t.toMatchingTriangleBranch

/-! ### A66.5 : concrete → abstract routing hypothesis (Noi iter 10 sub-task 5). -/

/-- **A66.5 — `PairShadowObstructionRouteData.toRoutesToMatching`**: concrete route data
induces the abstract routing hypothesis.  Uses `Classical.choice` (via `Exists.choose`)
to extract concrete β,γ from the propositional existential input to
`PairShadowObstructionRoutesToMatching`.

**Cone note**: this declaration will pull `Classical.choice` into the cone (as expected
for any `Prop → Type` extraction).  Callers who want to avoid `Classical.choice` should
consume `toRoutesForAllPairs` directly with specific β,γ pairs. -/
noncomputable def PairShadowObstructionRouteData.toRoutesToMatching
    {BA : BoolAction} {LD : LocalData BA}
    (h : PairShadowObstructionRouteData LD) : PairShadowObstructionRoutesToMatching LD :=
  fun hExists =>
    let β := hExists.choose
    let hExistsInner := hExists.choose_spec
    let γ := hExistsInner.choose
    let hObs : PairShadowObstructionExists LD β γ := hExistsInner.choose_spec
    h.toRoutesForAllPairs β γ hObs

/-! ### A66.6 : full concrete dispatcher (composed convenience). -/

/-- **A66.6 — `minimalFamily_routes_to_matching_concrete`**: convenience composition:
given A65's inputs + concrete `PairShadowObstructionRouteData`, produce a
`MatchingTriangleBranch`.  Composes A66.2 (`minimalFamily_routes_to_matching`) with
A66.5 (`toRoutesToMatching`). -/
noncomputable def minimalFamily_routes_to_matching_concrete
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin (r+1) → HomLabel BA)
    (hAll : ∀ i, Admissible LD (F i))
    (hMeet : MultiTagFusion.MeetStabFamily LD F = LD.G)
    (hNoSingle : ∀ β, Admissible LD β → MultiTagFusion.HomOrbitalStab LD β ≠ LD.G)
    (hStepOracle : ∀ δ next, LeftFoldDichotomy.StepOracle LD δ next)
    (hRouteData : PairShadowObstructionRouteData LD) :
    MatchingTriangleBranch LD :=
  minimalFamily_routes_to_matching F hAll hMeet hNoSingle hStepOracle
    hRouteData.toRoutesToMatching

/-! ### A66.7 : boundary + coherence caveats (DOC-ONLY). -/

/-!
**A66.7 — Boundary + coherence caveats (DOC-ONLY, Noi iter 10)**:

**Not attempted here** (per Noi's iter 10 explicit direction):

1. **No construction of `hStepOracle`**: the paper-side fusion-vs-obstruction step
   oracle remains a NAMED PAPER-SIDE INPUT.  Constructing it from Boolean-layer data
   is the LP2 §Step-3 dispatch content, orthogonal to iter 10.
2. **No construction of `hRoute` / `hRouteData`**: iter 10 charter is the *interface*,
   not the concrete route.  Actual routes from Boolean-layer obstruction data to A41's
   `PairShadowTriangleTransport` require the paper's §2.2 reconstruction (`k3Iso` +
   `theoremC_cut` + `edges_to_matchings`).  Those are future paper-side inputs.
3. **β,γ coherence caveat** (inherited from A64.9): A60's `PairShadowObstructionExists`
   ignores its β,γ arguments; the dispatcher's re-labeling of `(F i, F j)` obstructions
   into any (β,γ) route input is trivially valid.  This is the same caveat A64.9 called
   out; A66's routing hypothesis is agnostic to which (β,γ) pair the route actually
   ran on — it just needs to produce a branch witness given *some* obstruction proof.

**Next iter (iter 11) expected charter**:

- Either continue building downstream: `MatchingTriangleBranch → Classification5Way`
  via A11's `toGraphCellWitness` / `toHypergraphDispatch` route into A35's classification,
  producing an end-to-end `stronger_no_no_from_minimalDetectingFamily` (still with named
  paper-side inputs `hStepOracle` and `hRouteData`).
- Or shift to paper-side: begin constructing concrete `PairShadowObstructionRouteData`
  or concrete `hStepOracle` (Noi's lane per hand-off rules; my worker lane defers unless
  explicitly redirected).
-/

end PairShadowRoute

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
