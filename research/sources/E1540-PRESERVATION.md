# E1540：巨大 n=5 分类尝试的不迁建议与保全边界

**状态：工程中断／未验收，不是数学反例。这里只迁身份、失败机理与明确标注的原文片段；没有把全文缩写冒充完整原件。**

## 原件身份

- 原始ID：E1540；主题X08（不是额外一个数学路线）。
- 历史原路径：`/home/azureuser/.hermes/workspace/_tasks/routeC-codex-round22c-Q2NonoN5FullAssembly/attempt-artifacts/Q2NonoDirect_n5_full.lean`。
- 旧收尾准确原件：`audits/extra/originals/747ad63bccd6c23e3190d657a43e64c3c54a6d120038fbe863a95ba841fe39ca`，相对于旧收尾根；本发布未复制此对象。
- SHA-256：`747ad63bccd6c23e3190d657a43e64c3c54a6d120038fbe863a95ba841fe39ca`。
- 实际字节：7061332；严格UTF-8行数：94434。本轮对旧归档实测SHA匹配。
- 全称入口：`Q2NonoConjecture_at_n_eq_5_full`，任意 `Subgroup (Equiv.Perm (Fin 5))`；不是仅具体代表的消费者。

## 实际证据与工程边界

旧审计说此稿与统一n5模块的 witness + surjectivity 接口不同；本迁移没有编译或重新比较现行Lean模块。这里只核查E1540原件的声明位置、准确字节，以及同任务已归档旁证。

1. `done.json`（SHA `7266fdecda0c4b0c4a7a752ab411fbb1bd9c621c548a21461cc3bedc1cd846ef`）只有 `{"status":"done","task":"routeC-codex-round22c-Q2NonoN5FullAssembly"}`，没有成功退出码或绑定此Lean文件的成功build。
2. `BRIEF.md`（SHA `5af6bea971165038030677bb027e47c902914e742ed6f68d3f81e9488fc2e2d4`）要求 `lake build` 成功；要求本身不是成功证据。
3. `bg.log`（300403字节，SHA `06f6a3591819389ace9c08c36ae2652f99462eae3fe6f692476871c7030ec66c`）末段明确停止旧证明形状并拟重生成。原文末段：

> This is too slow for the current proof shape. I’m stopping it and will regenerate the classifier leaf proofs to avoid the repeated 120-fact `simp` calls.

重复的120-fact `simp`叶带来CPU-bound编译开销，是当时任务作者给出的性能诊断，不是本轮profile结论。未发现绑定此字节的成功回执，不能从done、没有显眼sorry、全称定理声明或后来的总体结果推导这份生成证明已被kernel接受。

## 为何本发布不复制全文

本发布是接班用研究锚点集，不是失败生成代码对象库。X08的独有价值是任意子群分类目标、surjectivity门与失败工程形状；这些由本文、旧审计结论及下面字面入口片段保留。完整7MB生成体不是接续纸面证明的必要正文，也不应加入生产Lean构建。此决定不是任意文件数限制。

**此原件是独有旧尝试，不能授权删除。** 若父级拟删除旧收尾根，须先另作受控冷存档（含这份原件及三份任务旁证）或明确作新的逐项处置决定。这里没有证明它可重建、属于冗余副本或可安全丢弃，也没有删除它。

## 明确不是全文替代的原文片段

### 原稿 12822–12829 行（逐字行片段）

```lean
/-! ## Exhaustive subgroup classifier -/

theorem s5_subgroup_classification (G : Subgroup S5Perm) :
    G = S5_subgroup_000 ∨
    G = S5_subgroup_001 ∨
    G = S5_subgroup_002 ∨
    G = S5_subgroup_003 ∨
    G = S5_subgroup_004 ∨
```
### 原稿 94115–94120 行（逐字行片段）

```lean

/-- Full `n = 5` Q2nono theorem, dispatching all 156 subgroups of `S₅`. -/
theorem Q2NonoConjecture_at_n_eq_5_full :
    ∀ (G : Subgroup (Equiv.Perm (Fin 5))),
      G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hGne hRep
```

## 旁证恢复定位（历史路径，不是当前依赖）

- `/home/azureuser/.hermes/workspace/_tasks/routeC-codex-round22c-Q2NonoN5FullAssembly/done.json` → 旧收尾 `audits/extra/originals/7266fdecda0c4b0c4a7a752ab411fbb1bd9c621c548a21461cc3bedc1cd846ef`；SHA `7266fdecda0c4b0c4a7a752ab411fbb1bd9c621c548a21461cc3bedc1cd846ef`。
- `/home/azureuser/.hermes/workspace/_tasks/routeC-codex-round22c-Q2NonoN5FullAssembly/BRIEF.md` → 旧收尾 `audits/extra/originals/5af6bea971165038030677bb027e47c902914e742ed6f68d3f81e9488fc2e2d4`；SHA `5af6bea971165038030677bb027e47c902914e742ed6f68d3f81e9488fc2e2d4`。
- `/home/azureuser/.hermes/workspace/_tasks/routeC-codex-round22c-Q2NonoN5FullAssembly/bg.log` → 旧收尾 `audits/extra/originals/06f6a3591819389ace9c08c36ae2652f99462eae3fe6f692476871c7030ec66c`；SHA `06f6a3591819389ace9c08c36ae2652f99462eae3fe6f692476871c7030ec66c`。

本文是本次编辑性保全说明，`unaltered=false`；原稿及原日志不做任何编辑。X08的其余证据引用来自旧 `audits/extra/REPORT.md`、`FINDINGS.json`、`INDEX.json`、`SUPPLEMENTARY_SOURCES.json`。
