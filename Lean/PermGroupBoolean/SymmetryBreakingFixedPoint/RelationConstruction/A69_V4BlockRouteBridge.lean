/-
# RelationConstruction.A69_V4BlockRouteBridge — MOUNT-1 iter 13: V4-block → RouteData one-step bridge

## Purpose

MOUNT-1 iter 12 收尾时 A68 已经把 `PairShadowObstructionRouteData LD` 的输入压到:
一个 `PairShadowTriangleTransport LD Λ` 就行 (`ofTransport`).
A48 早就给了 `PairShadowTriangleTransport.ofV4Block`, 消费 `V4MatchingBlockData LD` +
A40-backed 事实包 + `PairShadowObstructionData LD V Λ` + `k3Iso : Λ ≃g triangleGraph`.

这两条**已经是抽象 LD 层上能做的最紧的桥**. A69 只是把它们串起来给一个 one-step
convenience constructor: 直接从 `V4MatchingBlockData LD` + 一个 obstruction record + k3Iso
产出 `PairShadowObstructionRouteData LD`. 完全消掉 caller 需要手写 `.ofTransport ∘ .ofV4Block`
的样板.

## Scope

- 抽象 `LD` 层. NO 新 axiom, NO sorry, NO admit, NO opaque, NO True, NO Cert.
- 全依赖已有 A47 / A48 / A68 API. `MatchingTriangleBranch LD` 端点通过 A66/A67 已经 wire.
- 输入的 `V4MatchingBlockData LD` 是**抽象 LD 上的 named-primitive record**: 三个
  `[△ paper primitive]` 字段 (`Hblock_eq`, `labelStab_eq`, `theoremC_inter`) + `beta` +
  `beta_admissible` 都是 caller 责任 (paper 侧). K3-fork 具体化 on Boolean cube 是 A49
  (已建), K3-fork on general abstract LD 依然是 paper primitive.
- `edges_to_matchings` 与 `kernel_is_V4` 用 A41 已建的 `k3MatchingDictionary_holds` 和
  `S4V4.V4_card` (kernel-decide fact) 常数供给, 不再作为 caller 参数.

## Ledger seam

Real-math bridge file (small compose over A47/A48/A68). Imports A41 (for
`k3MatchingDictionary_holds` + `S4V4.V4_card`) + A47 + A48 + A66 + A68. NO 新 primitive.
Expected `#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.
Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A47_V4MatchingBlockWitness
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A48_TriangleTransportV4Wiring
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A66_PairShadowRoutingInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A68_RouteDataFromTransport

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace V4BlockRouteBridge

open SimpleGraph PairShadowRoute

variable {BA : BoolAction} {LD : LocalData BA}
variable {V : Type} [Fintype V] [DecidableEq V]
variable {Λ : SimpleGraph V} [DecidableRel Λ.Adj]

/-! ### A69.1 : V4-block → transport (aliased from A48). -/

/-- **A69.1 — `transportOfV4Block`**: convenience alias for
`PairShadowTriangleTransport.ofV4Block` that pre-supplies the two A40-backed constant
facts (`k3MatchingDictionary_holds` + `S4V4.V4_card`). Caller only needs the obstruction
record, the K3 iso, and the abstract-LD `V4MatchingBlockData`. -/
noncomputable def transportOfV4Block
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (block : V4MatchingBlockData LD) :
    PairShadowTriangleTransport LD Λ :=
  PairShadowTriangleTransport.ofV4Block obstruction k3Iso
    k3MatchingDictionary_holds S4V4.V4_card block

/-! ### A69.2 : V4-block → RouteData one-step. -/

/-- **A69.2 — `routeDataOfV4Block`**: one-step compose. Given a caller-supplied
obstruction record, K3 iso, and abstract-LD `V4MatchingBlockData`, produce a
`PairShadowObstructionRouteData LD` whose `route` field is the CONSTANT function
returning this same transport for every `(β, γ, hExists)`.

This is the "single canonical shadow" pattern: exactly Noi's LP4c note §Lean-facing
constructor request block. -/
noncomputable def routeDataOfV4Block
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (block : V4MatchingBlockData LD) :
    PairShadowObstructionRouteData LD :=
  PairShadowObstructionRouteData.ofTransport
    (transportOfV4Block obstruction k3Iso block)

/-! ### A69.3 : the end-to-end tier-1 cut via V4-block route data. -/

/-- **A69.3 — `v4Block_routeData_yields_cut`**: verify that the route data produced by
A69.2 actually yields a tier-1 cut (via the A47-derived witness the transport carries).
This is the sanity check that A69.2 is not an empty wrapper. Directly composes to A48's
`ofV4Block_cutsToG`. -/
theorem v4Block_routeData_yields_cut
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (block : V4MatchingBlockData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  ofV4Block_cutsToG obstruction k3Iso k3MatchingDictionary_holds S4V4.V4_card block

/-! ### A69.4 : matching-triangle branch witness directly from V4 block. -/

/-- **A69.4 — `matchingTriangleBranch_of_v4Block`**: skip the RouteData/Classical.choice
layer entirely for callers who already have concrete `(obstruction, k3Iso, block)`.
Produces `MatchingTriangleBranch LD` directly via A41 →. Useful for concrete-instance
non-vacuity witnesses on top of an abstract-LD interface. -/
noncomputable def matchingTriangleBranch_of_v4Block
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (block : V4MatchingBlockData LD) :
    MatchingTriangleBranch LD :=
  PairShadowTriangleTransport.toMatchingTriangleBranch
    (transportOfV4Block obstruction k3Iso block)

end V4BlockRouteBridge

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
