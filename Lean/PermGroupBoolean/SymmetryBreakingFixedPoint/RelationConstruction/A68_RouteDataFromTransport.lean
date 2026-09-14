/-
# RelationConstruction.A68_RouteDataFromTransport — MOUNT-1 iter 12 minimal paper-side pivot for hRoute seam

## Purpose

MOUNT-1 iter 12 (Noi 2026-07-01) does a **paper-side pivot Lean-side preparation**: shrinks
the `hRoute` seam of A66/A67 to the concrete API that A41's `PairShadowTriangleTransport`
already provides, so callers preparing a canonical paper transport can lift it into
A66's `PairShadowObstructionRouteData` shape via a small named surface.

Per Noi's iter 12 direction:

> "iter 12 不继续拼 stronger-symmetry-breaking fixed-point.  现在继续下游只会把其他 4 branch 的 hypotheses 再上移,
> 收益低且容易制造 '全闭' 错觉.
>
> 方向: paper-side pivot, 但 Lean 侧先做最小接口准备.  优先 hRouteData, 不是 hStepOracle.
>
> 原因: hStepOracle 是 LP2 full fusion-vs-obstruction dichotomy, 最大;
> hRouteData 是 P4/K3→matching witness route, A41/A47 已 90% 存在, 最可能被消掉.
>
> iter 12 任务建议:
> 1. 做 `PairShadowObstructionRouteData_of_transport` / 或 `..._of_A41Transport` theorem
>    surface, 输入显式 `t : PairShadowTriangleTransport LD Λ` 或 A41 existing record,
>    输出 `PairShadowObstructionRouteData LD` / `PairShadowObstructionRoutesToMatching LD`.
> 2. 若 A66 已有 concrete route data 需要 per βγ function, 就做 a wrapper from a
>    **global route oracle**: `RouteOracle LD := ∀ β γ, PairShadowObstructionExists LD β γ
>    → Σ V ... PairShadowTriangleTransport LD Λ`.
>    这可能已经等于 A66.3; 若是, 只补 doc/projection theorem, 不新语义.
> 3. 不要声称从 raw `PairShadowObstructionExists` 自动构造 route; 仍 named input.
>
> 目标: 把 hRoute seam 精确收缩到 '提供 PairShadowTriangleTransport for each obstruction'."

## Iter 12 sub-tasks (delivered here)

1. **`PairShadowObstructionRouteData.ofTransport`** — from a single concrete
   `PairShadowTriangleTransport LD Λ`, build a `PairShadowObstructionRouteData LD` whose
   `route` field ignores its inputs and returns the caller-supplied canonical transport.
   Semantically: "I've prepared one canonical paper transport (paper §2.2 K3 shadow);
   any obstruction that occurs is routed through this same transport."
2. **`PairShadowObstructionRouteData.ofSigmaTransport`** — symmetric variant taking the
   Sigma-packaged transport data (`Σ V _ _ Λ _, PairShadowTriangleTransport LD Λ`) as
   input.  Sometimes callers already have the Sigma bundle from other constructions.
3. **`PairShadowObstructionRouteData.toGlobalRouteOracle`** — projection identity: the
   `route` field IS the global route oracle Noi's iter 12 §2 named.  A66.3 `route` field
   already matches the shape verbatim; this projection makes the naming explicit
   (Noi §2 verified equal, no new semantics).
4. **`PairShadowObstructionRouteData.ofGlobalRouteOracle`** — reverse constructor:
   from a global route oracle function, wrap into `PairShadowObstructionRouteData`.  A
   trivial identity constructor (equal to `A66.3` structure literal).  Documented as
   the paired shape so caller code reads naturally when the oracle is prepared out-of-band.

## Signature discipline (per Noi §3)

* NO `raw PairShadowObstructionExists → route` extractor.  Each API here takes a
  caller-supplied concrete transport (or transport-shaped oracle) as input.
* Constant-route assignment (`ofTransport` / `ofSigmaTransport`): the caller commits to
  a canonical transport that applies uniformly to any obstruction evidence.  This is
  **honest** — `PairShadowObstructionExists β γ` is `Prop` and does not expose concrete
  `(V, Λ, obstruction)` data, so extractor semantics would require `Classical.choice` on
  the underlying `∃ V _ _ Λ _, ...` shell (unproductive: we'd just be choosing arbitrary
  V, Λ, not tied to any specific paper content).
* Global-route-oracle constructor (`ofGlobalRouteOracle`): consumes a function that
  MAKES the (β, γ, hExists) → transport dependency explicit.  Caller responsibility to
  supply an honest function; no auto-extraction here.

## Ledger seam

Real-math file (small interface — 4 declarations, all `by`-free `{ route := ... }`
constructions).  Imports A41 (`PairShadowTriangleTransport`) + A66
(`PairShadowObstructionRouteData`).  Nothing modified.  No new primitive, no new axiom.
Expected `#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.
Cert count invariant: **18**.

## What this changes in the seam surface

Before iter 12: `hRoute : PairShadowObstructionRoutesToMatching LD` (abstract) or
`hRouteData : PairShadowObstructionRouteData LD` (concrete with per-(β,γ) function).
Both take the whole routing responsibility as a single lump.

After iter 12: callers who have a canonical paper transport `t` can construct
`hRouteData := PairShadowObstructionRouteData.ofTransport t`, dispensing the (β,γ,hExists)
→ transport function via a constant assignment.  The `hRoute` seam **still exists** as a
named input, but its residual paper obligation is shrunk to **"provide one canonical
`PairShadowTriangleTransport LD Λ`"** — the exact paper §2.2 output.  Similarly for
callers with a Sigma-packaged bundle.

The `hStepOracle` seam is untouched — that remains the full LP2 §Step 3 paper content.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A66_PairShadowRoutingInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace PairShadowRoute

open PairShadowObstructionInterface

/-! ### A68.1 : `ofTransport` — from a canonical transport, build a constant route data. -/

/-- **A68.1 — `PairShadowObstructionRouteData.ofTransport`** (Noi 2026-07-01 iter 12
sub-task 1, main): given a caller-prepared canonical `PairShadowTriangleTransport LD Λ`
(the paper §2.2 K3-shadow output), build a `PairShadowObstructionRouteData LD` whose
`route` field maps EVERY obstruction (regardless of β, γ, or the underlying Prop-shell
existentially-bound V/Λ) to the SAME caller-supplied transport.

**Semantic honesty**: this is a "constant route" assignment.  If the paper's §2.2
identifies a single canonical shadow (typical when the local factor has one K3-typed
pair-shadow scenario), this exactly captures that identification — the same transport
applies to every obstruction that arises.

**Not extraction from raw evidence**: the `_hExists` argument is intentionally ignored
in the `route` body; the transport `t` comes from the caller.  This preserves the "route
is a named paper input" discipline per Noi's iter 12 §3. -/
def PairShadowObstructionRouteData.ofTransport
    {BA : BoolAction} {LD : LocalData BA}
    {V : Type} [Fintype V] [DecidableEq V]
    {Λ : SimpleGraph V} [DecidableRel Λ.Adj]
    (t : PairShadowTriangleTransport LD Λ) :
    PairShadowObstructionRouteData LD :=
  { route := fun _β _γ _hExists => ⟨V, inferInstance, inferInstance, Λ, inferInstance, t⟩ }

/-! ### A68.2 : `ofSigmaTransport` — symmetric variant taking Sigma-packaged data. -/

/-- **A68.2 — `PairShadowObstructionRouteData.ofSigmaTransport`**: symmetric variant of
`ofTransport` taking the Sigma-packaged transport bundle (`Σ V _ _ Λ _, PairShadowTriangleTransport
LD Λ`) as input.  Useful when the caller already has the bundle from another
construction (e.g. an intermediate transformation that returns the Sigma). -/
def PairShadowObstructionRouteData.ofSigmaTransport
    {BA : BoolAction} {LD : LocalData BA}
    (data : Σ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
              (Λ : SimpleGraph V) (_ : DecidableRel Λ.Adj),
              PairShadowTriangleTransport LD Λ) :
    PairShadowObstructionRouteData LD :=
  { route := fun _β _γ _hExists => data }

/-! ### A68.3 : `toGlobalRouteOracle` — projection to the "global route oracle" shape. -/

/-- **A68.3 — `PairShadowObstructionRouteData.toGlobalRouteOracle`** (Noi 2026-07-01
iter 12 sub-task 2, doc/projection): the `route` field of `PairShadowObstructionRouteData`
IS exactly the global route oracle shape Noi's iter 12 §2 named:
`∀ β γ, PairShadowObstructionExists β γ → Σ V _ _ Λ _, PairShadowTriangleTransport LD Λ`.
This projection makes the naming explicit for downstream doc; no new semantics.

Noi's iter 12 §2 explicitly checked this shape identity: "这可能已经等于 A66.3;
若是, 只补 doc/projection theorem, 不新语义." — confirmed equal here. -/
def PairShadowObstructionRouteData.toGlobalRouteOracle
    {BA : BoolAction} {LD : LocalData BA}
    (h : PairShadowObstructionRouteData LD) :
    ∀ β γ, PairShadowObstructionExists LD β γ →
      Σ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (Λ : SimpleGraph V) (_ : DecidableRel Λ.Adj),
        PairShadowTriangleTransport LD Λ :=
  h.route

/-! ### A68.4 : `ofGlobalRouteOracle` — pair to `toGlobalRouteOracle`. -/

/-- **A68.4 — `PairShadowObstructionRouteData.ofGlobalRouteOracle`**: pair to A68.3.
From a caller-supplied global route oracle function (matching A66.3's `route` shape),
wrap into `PairShadowObstructionRouteData`.  Trivial identity constructor.  Documented
as an explicit named constructor for symmetry with `toGlobalRouteOracle`. -/
def PairShadowObstructionRouteData.ofGlobalRouteOracle
    {BA : BoolAction} {LD : LocalData BA}
    (oracle : ∀ β γ, PairShadowObstructionExists LD β γ →
      Σ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (Λ : SimpleGraph V) (_ : DecidableRel Λ.Adj),
        PairShadowTriangleTransport LD Λ) :
    PairShadowObstructionRouteData LD :=
  { route := oracle }

/-! ### A68.5 : seam-contraction remark (DOC-ONLY). -/

/-!
**A68.5 — hRoute seam contraction remark (DOC-ONLY, iter 12 exit)**:

After iter 12, the paper obligation for `hRoute` / `hRouteData` seams is precisely:

> "Provide one `PairShadowTriangleTransport LD Λ` (or a per-(β,γ) function into such)."

This is exactly A41's §2.2 output.  The intermediate reshaping from
`PairShadowObstructionExists` to `MatchingTriangleBranch` (previously the whole `hRoute`
weight) is now covered by A66.4 (`toRoutesForAllPairs`) / A66.5 (`toRoutesToMatching`);
the residual paper-side work is exactly to construct concrete `PairShadowTriangleTransport`
records, which A41/A47 already model for the K3-shadow scenario.

**Not attempted** (per Noi iter 12 §3 explicit direction):

* NO construction of `PairShadowTriangleTransport` from Boolean-layer facts.  That IS
  the paper §2.2 content and remains Noi's paper-side lane.
* NO extraction of `PairShadowTriangleTransport` from raw `PairShadowObstructionExists`
  evidence.  The `∃`-shell in `PairShadowObstructionExists` deliberately erases
  originating V/Λ info, so any such extractor would be arbitrary (unproductive
  Classical.choice on shell contents).
* NO reduction of `hStepOracle` seam.  That remains the LP2 §Step 3 paper content;
  iter 12 charter is explicitly hRoute only.

**Iter 12 verification**: A66 exit / A67 tier-1 pipeline unchanged; the residual
paper-side work is exactly to construct concrete `PairShadowTriangleTransport` (or,
alternatively, a per-(β,γ) function producing such).  This IS the paper §2.2 output.
-/

end PairShadowRoute

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
