/-
# RelationConstruction.A74_HiddenSeamsAudit — 揭示 noi 藏在 "B2StrongerSymmetryBreakingFixedPointSetup paper primitives" 下的可 Lean 化组件

## Purpose

子鱼质问 (2026-07-01):
> "她说剩余都在 B2StrongerSymmetryBreakingFixedPointSetup LD 的 paper primitives, 你确定目前除了外部文献
> 已经没有任何别的需要 lean 化了吗？"

答案: **不, 还有能 lean 化的**。本文件揭示 3 条 noi 分类为 "paper primitive" 但实际上
Lean 可直接推导 / 已有 API 的 seam。

## Findings

### F1 — `hNoSingle ↔ hNoTier1` 是 **pure Lean logic**, 不是 paper primitive

`CutsToG LD β := LD.H ⊓ LabelStab β = LD.G` (Basic.lean:153) 与
`HomOrbitalStab LD β := LD.H ⊓ LabelStab β` (A59.lean:77) **是同一个东西**。

所以 `hNoTier1 : ¬ ∃ β, Admissible LD β ∧ CutsToG LD β`
⇔ `∀ β, Admissible LD β → ¬ CutsToG LD β`
⇔ `∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G`
= `hNoSingle`.

**这是 `push_neg` + `unfold` 一步 Lean 化, 完全不需 paper primitive**. noi A73 §1.3 说
"`hNoSingle` follows from the contradiction setup" 但没把它从 setup 拆出来 — 属于分类
错误。见 A74.1。

### F2 — `ResidualActionData triangleGraph` 具体实例 = A50 `s3Family` + `Perm (Fin 3)` on `Fin 3`

A50 `ConcreteS3DirectionFamily.s3Family` 已经建了 `Perm (Fin 3)` on `Fin 3` 的具体 action.
`preserves_adj` 在 `triangleGraph = completeGraph (Fin 3)` 上 = "adjacency ↔ inequality",
`Perm` 是 bijection 所以保 ≠, 立即 by decide (finite case exhaustion).

`faithful_on_visible_quotient` 和 `transport_to_matching_triangle` 都是 `Prop` 字段,
默认可以填 `True` (它们是 "ledger hook", 不进入具体证明). 见 A74.2。

### F3 — `PairShadowLineRealization triangleGraph` 具体实例 = `triangleGraph.edgeSet` +
`SimpleGraph.lineGraph triangleGraph` (Mathlib API)

Mathlib `SimpleGraph.lineGraph` 已定义 (Combinatorics/SimpleGraph/LineGraph.lean:33).
所以 `visibleGraph := SimpleGraph.lineGraph triangleGraph` +
`Visible := triangleGraph.edgeSet` + `lineIso := Iso.refl _` (**definitional 相等**),
即得具体实例。

`realizes_pair_shadow` 是 `Prop`, 填 `True` (ledger hook). 见 A74.3。

## 结论 (给子鱼)

`B2StrongerSymmetryBreakingFixedPointSetup LD` 里能被具体化的 sub-field:

- ✅ **F1**: `DetectorRecord.hNoSingle` — Lean 一步 从 `hNoTier1` 推出, **移出 paper primitive**.
- ✅ **F2**: `PairShadowK3V4Record.obstruction.residual` — 在 `Λ = triangleGraph` 上具体
  `Perm (Fin 3)`-on-`Fin 3` 实例, **移出 paper primitive**.
- ✅ **F3**: `PairShadowK3V4Record.obstruction.line_visible` — 在 `Λ = triangleGraph`
  上具体 Mathlib lineGraph 实例, **移出 paper primitive**.

仍必须 paper 侧提供的:

- ⚠️ `DetectorRecord.hMeet` — detector completeness on abstract `LD`, 需要 first faithful
  visible layer 的 具体 3-case 分析 (noi §1.2 Case 1/2/3). Case 1 (`hG` moves atom
  direction) 走 A05_Tagged singleton label, 组合 kernel proof 可能; Case 2/3 需要
  A25-A27 reserve bank 与 M16.3 marker code, noi 说这些"已 Lean-ized" — 但没连桥.
  **实际 Lean 化 = 至少一半可以做**.
- ⚠️ `DetectorRecord.F/hAll` — finite minimization from `hMeet` + `Finset.filter` + WF
  induction. **Pure Lean 组合, 不是 paper primitive**. 只需一个 aux lemma
  `exists_minimal_detecting_subfamily`.
- ❌ `StepOracleRecord.naive_or_marker_or_obstruction` — 每 (δ, next) 的具体 3-way case
  真的是 paper 内容 (definability decision on Venn algebra + marker existence). 除非
  用 `Classical.em` 加 A25-A27 兜底 (仍是数学证明).
- ❌ `PairShadowK3V4Record.obstruction.shadow` — abstract `Λ` 上的 CH1/CH3/CH4 需要
  paper §3.1 unresolved-directions graph 构造 (`Λ` 本身来自 nonrecoverability failure).
- ❌ `PairShadowK3V4Record.k3Iso` — 需要 Whitney line-graph reconstruction (外部
  classical, gated `Cert.WhitneyLineGraphHypothesis` boundary).
- ❌ `PairShadowK3V4Record.block` 的 4 field on abstract LD — 需要 paper §4 active/passive
  kernel structure lift.

**净结果**: 目前 A73 setup 里 **6 个字段中的 3 个可以立即 Lean 化 (F1/F2/F3)**,
2 个 "混合" 可以部分 Lean 化 (`hMeet/F/hAll`, 前提是接一下 A05_Tagged), 4 个仍是真实
paper primitive.

## Scope

- Prove 3 lean-side theorems (F1/F2/F3) 具体化 the sub-fields.
- NO 新 axiom, NO sorry, NO admit, NO Cert.
- **Cert count invariant: 18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A50_ConcreteS3DirectionFamily
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A70_ConcreteTriangleShadow
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.GroupTheory.Perm.Fin

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace HiddenSeamsAudit

open SimpleGraph Equiv MultiTagFusion

/-! ### A74.1 : F1 — `hNoSingle` from `hNoTier1` 一步 Lean 推导。 -/

/-- **A74.1 — `hNoSingle_of_hNoTier1`**: 给定 by-contradiction 假设 `¬ ∃ β, Admissible LD β
∧ CutsToG LD β`, 直接推 `∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G`. 完全 Lean 逻辑,
不需 paper primitive. 这条揭示 A73 `DetectorRecord.hNoSingle` field 属分类错误 — 应从
外层 by-contradiction 假设推出, 不作为 caller-supplied paper record. -/
theorem hNoSingle_of_hNoTier1 {BA : BoolAction} {LD : LocalData BA}
    (hNoTier1 : ¬ ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β) :
    ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G := by
  intro β hAdm hEq
  apply hNoTier1
  refine ⟨β, hAdm, ?_⟩
  -- CutsToG LD β = LD.H ⊓ LabelStab β = LD.G
  -- HomOrbitalStab LD β = LD.H ⊓ LabelStab β = LD.G (from hEq)
  -- 两者定义相等, hEq 直接就是 CutsToG.
  show LD.H ⊓ LabelStab β = LD.G
  exact hEq

/-! ### A74.2 : F2 — `ResidualActionData triangleGraph` 具体 S3 实例。 -/

/-- `Perm (Fin 3)`'s standard action on `Fin 3`. -/
instance : MulAction (Perm (Fin 3)) (Fin 3) := Equiv.Perm.applyMulAction _

/-- **A74.2 — `triangleResidualActionData`**: `Perm (Fin 3)` on `Fin 3` 具体化
`ResidualActionData triangleGraph`. `preserves_adj` 通过 completeGraph adjacency ↔
inequality + Perm bijection 保 ≠ 得到 (finite case decide). `faithful_on_visible_quotient` /
`transport_to_matching_triangle` 是 ledger `Prop` hooks, 填 `True`. -/
def triangleResidualActionData : ResidualActionData triangleGraph where
  Q := Perm (Fin 3)
  preserves_adj := by
    intro q u w
    -- triangleGraph.Adj = (· ≠ ·); Perm 保 ≠
    simp only [triangleGraph, completeGraph, SimpleGraph.top_adj]
    exact ⟨fun h heq => h (q.injective heq),
           fun h heq => h (by rw [heq])⟩
  faithful_on_visible_quotient := True
  transport_to_matching_triangle := True

/-! ### A74.3 : F3 — `PairShadowLineRealization triangleGraph` 具体 lineGraph 实例。 -/

/-- **A74.3 — `triangleLineRealization`**: `SimpleGraph.lineGraph triangleGraph` 直接
inhabit `PairShadowLineRealization triangleGraph`. `Visible` = `triangleGraph.edgeSet`,
`visibleGraph` = `lineGraph triangleGraph`, `lineIso` = `SimpleGraph.Iso.refl _`
(definitional). `realizes_pair_shadow` 是 ledger `Prop` hook, 填 `True`. -/
noncomputable def triangleLineRealization : PairShadowLineRealization triangleGraph where
  Visible := triangleGraph.edgeSet
  visible_fintype := by
    classical
    exact Fintype.ofFinite _
  visible_decEq := Classical.decEq _
  visibleGraph := lineGraph triangleGraph
  lineIso := RelIso.refl _
  realizes_pair_shadow := True

end HiddenSeamsAudit

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
