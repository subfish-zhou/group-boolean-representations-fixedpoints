# Q2fpf `QCert` 外部公理有效性审计

日期：2026-08-13

## 裁决

当前仓库中的

```lean
PermGroupBoolean.Externals.QCert.qcertRecoverability_axiom
```

不能作为已发表外部文献定理接受，也不能据此把 `q2fpf_theorem` 标成无条件闭合。

正确状态是：

\[
\boxed{
\texttt{QCertRecoverabilityHypothesis}
\Longrightarrow
\texttt{Q2FpfConjecture}
}
\]

已经由 Lean 条件性闭合；但 `QCertRecoverabilityHypothesis` 本身仍是项目核心 producer 残差。

## 仓库中的实际依赖

`PermGroupBoolean/Q2fpf/Q2fpfMain.lean` 的 `q2fpf_theorem` 在第 105--108 行构造

```lean
have hQCert : QCertRecoverabilityHypothesis := fun G' hG'ne hK' hFin' =>
  PermGroupBoolean.Externals.QCert.qcertRecoverability_axiom G' hG'ne hK' hFin'
```

因此该 theorem 的无条件性完全来自 `Externals/QCert.lean` 中的 opaque axiom，而不是项目内证明。

`QCertLiterature.lean` 第 76--79 行给出的真实条件是：

\[
\forall G,\quad
G\ne\bot\to KActExact(G)\to
\neg KnownFiniteRecoverabilityCase(G)
\to RecoverableActiveBaseSelection(G).
\]

其结论已经包含“从所有 active labels 的共同 kernel exactness，抽出 source-disjoint 的有限 label family，并使实际 residual union graph 的 stabilizer 精确为 \(G\)”；这正是当前 Boolean noncover / CoupledActualization 难点，而不是现有分类定理的形式推论。

## 引文问题

`Externals/QCert.lean` 把该公理归于：

- “Cao--Hsiung (2024), Q2 dichotomy for Boolean permutation groups”；
- GK/DVS、DMH/Seress、Babai、Witt/Steiner 等分类结果的“aggregate consequence”。

这不足以支撑公理：

1. 当前已知 Cao--Hsiung 论文给出 Q2 的 FPF/no-no 二分与若干分支结果，并未证明任意 representable \(G\) 都有 FPF representative。
2. 其余文献分别提供 relation、primitive、DRR 或有限例外结构；它们不自动证明 source-disjoint active-label selection 的 actual union-graph exactness。
3. `RecoverableActiveBaseSelection` 的 actualization 条件比普通 subgroup intersection、branch routing 或有限证书列表更强。
4. 仓库注释中的 “2024 paper draft” 不是可核验的已发表定理来源，而且与项目当前掌握的 2026 Cao--Hsiung 文献信息不一致。

## 与当前主路线的对应

`KActExact G` 表示：在 \(U=Stab^{pt}(fullyFixed(G))\) 中，保持全部 active FPF labels 的共同 subgroup 是 \(G\)。由于 \(U\) 有限，可以抽出有限 labels 使其**群交**为 \(G\)。但 `RecoverableActiveBaseSelection` 还要求：

1. 每个 source orbit 至多选择一个 label，使 sources 两两不交；
2. labels 与 zero background 拼成一张真正函数图；
3. 该 actual union graph 的 stabilizer，而非命名群交，精确等于 \(G\)。

从有限群交到这三条的缺口，正是当前 A-local crossing-cylinder noncover、overlap-holonomy 与 coupled actualization residual。

## 合规状态

按“只有可明确引用的外部已发表定理可作为 axiom”的政策：

- `qcertRecoverability_axiom`：**不合规的项目核心公理**；
- `q2fpf_conditional`：条件性 theorem，有效；
- `q2fpf_theorem`：仅在显式承认上述不合规公理时成立，不能标为 unconditional mathematical closure；
- 一般 `00`：仍 OPEN；primitive、moving-relation、Young-product、显式有限叶等已证明子类不受此裁决影响。

本审计没有修改 Git 仓库文件。