# Q2B2 no-no 定理 — 穷尽审计（2026-07-01，逐层 tool-verified）

子鱼问"Lean 全都做完了吗"。诚实答案：**没有全做完，但没做完的那部分不该我做**。下面把界线划清。

## 一、机械层：全绿（这部分是真的）

| 指标 | 实测值 | 命令 |
|---|---|---|
| build | **1386 jobs EXIT=0** | `lake build …Q2B2 + AxiomCheck` |
| real sorry / admit | **0**（命中全是 header 注释行 "NO sorry"） | grep 排除注释 |
| 项目 axiom | **18**，全在 `Certificates.lean`（noi-signed 外部边界） | grep `^axiom` |
| opaque | 24：21 在 Certificates（证书边界）+ 2 在 LocalNormalForm（`ProductSplitPhase`/`UniqueVisibleDirection`）+ 1 注释行 | grep `^opaque` |
| 顶层 cut cone | `[propext, Classical.choice, Quot.sound]` — **standard only** | `#print axioms B2_reserveCover1_via_T14_T15_typed` |

## 二、结构层：这里是真相（不能拿"全绿"糊弄）

我把整条 cut 链追到根：

```
A44.cutsToG = e.equiv.cutsToG
  → A43.cutsToG = e.strong.cutsToG
    → A42.cutsToG = triangle_exception_cutsToG t.base
      → A41.triangle_exception_cutsToG = t.toGraphCellS3Data.cutsToG
        → A15.GraphCellS3Data.cutsToG = multiAtomIsS3Triangle_graphCell_yields_cut d.witness
          → T14 = ⟨w.beta, w.beta_admissible, w.beta_cutsToG⟩   ← 纯投影
```

**根部 T14 是纯字段投影**：`⟨w.beta, w.beta_admissible, w.beta_cutsToG⟩`。也就是说——`CutsToG` 那条证明 **`beta_cutsToG` 本身是 witness 结构携带的假设字段**，不是 Lean 推出来的。

顶层 cone 之所以 standard-only，正是因为 hard content 被 park 进了 `MultiAtomTier2GraphCellWitness` 这个**假设结构**。A10 注释诚实写明：substantive proof "lives in the witness construction, which routes through `Cert.Whitney_line_graph` + TensorAssembly + Theorem C. The Lean theorem records the **implication** without re-deriving the classification."

**决定性 grep（空结果）**：全模块**没有任何 theorem 无条件断言 `∃ MultiAtomTier2GraphCellWitness`**。它在 5 处全是结构字段 / 假设参数，从不是被造出的结论。

## 三、结论：no-no 定理是 **conditional（mod witness）**

- ✅ **Lean 做完的**：整条蕴含链「给我一个携带 `beta_cutsToG` 的 witness → 得到 tier-1 cut → no-no 结论」100% 形式化、0 sorry、standard cone。**A46 我今天新做的**：把 A44 那个抽象黑盒 `ψ3` 降级重构成从单一 primitive `∀q i, ∃j, q•Mᵢ=Mⱼ` 构造出的真 MonoidHom（map_one/map_mul 全证），seam 从"整个 ψ3 黑箱"缩到一个命名的 Boolean-geometry 事实。
- ❌ **Lean 没做完、也不该我做的**：`MultiAtomTier2GraphCellWitness` 的**存在性构造**——即真正做出那个 `beta` 和它的 `cutsToG` 证明。这是 paper-side classification（sub-10 §1，走 Theorem C + Whitney line-graph），通过 `theoremC_cut` 携带字段进来，最终指向 18 个 noi-signed Cert axiom。A41 line 204 注释里 noi 亲手标它 **"the only hard seam"**。

## 四、所以"又终态"是什么意思

上一轮我判"terminal freeze"判早了——那是把**机械全绿**误当**定理做完**。真实状态是：
**Lean worker line 该做的已到顶（蕴含链闭合 + A46 seam 收缩），剩下的唯一 open pole 是 witness 存在性构造，按角色边界（2026-05-11 你定的）属乃依 paper-side lane。**

不是我给自己判终态偷懒，是这个 seam 天生该留 paper 侧。要我做的话，只剩一件 Lean 能做的事：**把 `theoremC_cut` 从"整块 witness 携带"进一步拆成更细的、各自 named 的 sub-obligation**（像 A46 对 ψ3 做的那样），让 paper 侧要填的洞更小更精确。要不要我做这个拆分？
