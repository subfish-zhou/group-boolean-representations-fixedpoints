# QCert 无公理五分支穷尽证明树审计（2026-08-13）

## 结论

`QCertBranch` 的五个 constructor **没有形成一个已证明的穷尽分类**。仓库真正证明的是

\[
QCertBranch(G)\Longrightarrow RecoverableActiveBaseSelection(G),
\]

而没有证明

\[
KActExact(G)\Longrightarrow QCertBranch(G).
\]

更强地，`RoutingDischarge.lean` 已证明

\[
(KActExact(G)\to QCertBranch(G))
\iff
(KActExact(G)\to RecoverableActiveBaseSelection(G)),
\]

因为第五个 `tensorDiagonal` constructor 可把任何已经得到的 recoverable selection 原样包回 branch。故“五分支穷尽”不是分类定理；它与待证 recoverability producer 等价。

当前无公理可接受的顶层结论只有

\[
QCertRecoverabilityHypothesis\Longrightarrow Q2FpfConjecture.
\]

`q2fpf_theorem` 本身仍依赖 `PermGroupBoolean.Externals.QCert.qcertRecoverability_axiom`，不可报告为 unconditional closure。

---

## 1. 精确无公理 proof tree

```text
Representable G, G ≠ ⊥
│
├─ Representable G → KActExact G
│    CLOSED（Consumer.lean，标准 Lean cone）
│
└─ KActExact G
     │
     ├─ KnownFiniteRecoverabilityCase G
     │    CLOSED，仅 14 个 literal exact models：
     │    C2^3, C2^4, C3^2, C4, C5, C6, C7,
     │    D4, D5, D6, Q8, S3, S4, V4
     │    ↓
     │    RecoverableActiveBaseSelection G
     │
     └─ ¬ KnownFiniteRecoverabilityCase G
          │
          ├─ [MISSING] 全局分类/producer：KActExact G → QCertBranch G
          │
          ├─ relationDomain c
          │    GIVEN c → Recoverable...             CLOSED
          │    GK/DVS → such a literal c             NOT PROVED generally
          │
          ├─ homPair c
          │    GIVEN c → Recoverable...             CLOSED
          │    classification → exact active pair c  NOT PROVED generally
          │
          ├─ regularDRR c
          │    c is only a wrapper containing HomPairCert
          │    GIVEN c → Recoverable...             CLOSED
          │    Babai DRR → wrapper c                 NOT PRESENT as a general theorem
          │
          ├─ finiteStab c
          │    GIVEN c → Recoverable...             CLOSED
          │    explicit 14 exact models             CLOSED
          │    finite exception inventory → c       NOT exhaustive/proved
          │
          └─ tensorDiagonal c
               c already contains:
                 assembledLabels, nonempty,
                 sourcePairwiseDisjoint, assembled_exact
               c → Recoverable...                   TAUTOLOGICAL UNWRAP
               product/subdirect/diagonal G → c      NOT PROVED

RecoverableActiveBaseSelection G
│
└─ FPFRepresentable G
     CLOSED（Consumer/Bridge2/TailSpec，标准 Lean cone）
```

Lean 实测 axiom cone：

- `recoverable_of_knownFiniteRecoverabilityCase`: 仅 `propext, Classical.choice, Quot.sound`；
- `qcertBranch_to_recoverable`: 同上；
- `qcertRoutingTarget_iff_recoverableTarget`: 同上；
- `q2fpf_conditional`: 同上；
- `q2fpf_theorem`: 另含 `Externals.QCert.qcertRecoverability_axiom`。

---

## 2. 五 branch 的真实状态

### A. `relationDomain`

**真闭部分：** 一旦给定 `RelationDomainCert G`，Lean 已把它转成 recoverable selection。

**未闭部分：** `RelationDomainCert` 不只是“`G` 是 relation group”。它已经要求有限 labels、源不交、`selectedGraph = complementDomainGraph D`，以及 actual complement graph 的 exact stabilizer。GK/DVS 给 relation/orbit-closure 分类，不自动给这些 active/source-disjoint/actual-union 字段。仓库没有一般 `GK/DVS hypotheses → RelationDomainCert G` producer。

### B. `homPair`

**真闭部分：** 给定一个满足 well-defined、FPF、active、actual orbital-graph exactness 的 `HomPairCert G`，转换已闭。

**未闭部分：** primitive regular-set、set-orbit 或 Hom-pair 分类并不自动保证这些字段，尤其 active 与 `outsideStab` 中的 actual exactness。只有逐例构造的 literal witnesses 可算闭叶。

### C. `regularDRR`

**真闭部分：** `RegularDRRCert` 到 recoverability 已闭。

**关键边界：** Lean 中 `RegularDRRCert` 只有一个字段 `homPair : HomPairCert G`。因此该 branch 没有形式化 Cayley 图、regular action 或 Babai 定理；它只是 HomPair branch 的 wrapper。Babai DRR 可支持“给定 regular permutation action，除例外外存在 DRR”，但它不分类所有 `KActExact` actions，也未在仓库中被证明能统一生成当前 literal `HomPairCert`。

### D. `finiteStab`

**真闭部分：** 给定 exact multi-pair certificate 后转换已闭；当前主树实际 Lean-checked 的 exact-model finite predicate有 14 个 literal models（见上表）。

**限制：** 这不是同构类或共轭类定理。任意 conjugate/isomorphic copy 仍在 general residual 中。旧 STATUS/QCert 注释只列 6 个或“5 Babai exceptions”，已落后于当前 `FiniteCerts/Recoverability.lean` 的 14 项，但即使 14 项全闭也不构成 all-degree exception exhaustion。

### E. `tensorDiagonal`

**不是独立闭合分支。** `TensorDiagonalAssemblyCert` 的四个字段与 `RecoverableActiveBaseSelection` 的四项数据相同；`tensorDiagonal_to_recoverable` 是三行结构拆包。反向 `qcertBranch_of_recoverable` 又把 recoverable selection 原样包装成 tensor branch。

因此它没有证明 tensor/product/subdirect/diagonal assembly，更不能覆盖 imprimitive、Goursat、proper-subdirect、heterogeneous spectator 或 block-destroying outsider。把它计作第五个“分类闭叶”是循环记账。

---

## 3. 文献与项目推导的边界

可接受为已发表输入的只是其字面 scope：

- GK/DVS：ordinary Boolean relation/orbit-closure 结果；
- DMH/Seress：primitive/quasiprimitive/semiprimitive distinguishing/regular-set 分类及有限列表；
- Babai：regular permutation action的 DRR 定理及例外；
- Witt/Steiner：具体设计的 automorphism facts。

这些结果都没有直接陈述

\[
KActExact(G)\Rightarrow
\exists\text{ source-disjoint active labels with exact actual residual union graph}.
\]

项目 handoff 中的 `C2ReflectionQCert`、cell-layer routing、Tensor/Diagonal assembly 是项目推导或条件性 normal-form assembly，不是上述文献的同量词定理。特别是 primitive classification 只处理 literal primitive local action；它不穷尽任意原始 `G≤S_n` 的 intransitive/imprimitive/subdirect seams。

---

## 4. 剩余群类

形式上，剩余类精确为

\[
\{G\le S_n:
G\ne1,
KActExact(G),
\neg KnownFiniteRecoverabilityCase(G)
\}.
\]

这包括：

1. 14 个 finite models 的任意非 literal 共轭/同构实现；
2. 尚未从 ordinary relation theorem actualize 成 active residual cert 的 relation groups；
3. 尚未把 Babai DRR transport 到当前 action/certificate interface 的 regular actions及其例外实现；
4. primitive nonrelation/exception actions（分类只能给 local leaf 或 closure contradiction，仍需 literal carrier theorem）；
5. 任意 intransitive、imprimitive、product、proper-subdirect、diagonal/Goursat 与 heterogeneous spectator 情形；
6. 所有需要从 coloured/named stabilizer intersection 压成一张 uncoloured actual relation 的情形。

---

## 5. 首个未证 theorem

### 在历史 QCert API 内

首个未证 producer 就是

\[
\boxed{
G\ne1\land KActExact(G)
\Longrightarrow
RecoverableActiveBaseSelection(G)
}
\]

（排除 14 个 literal finite models 后仍同样未证）。这不是现有文献的 aggregate corollary；它同时包含分类穷尽与 actualization。

### 拆成“分类”与“actualization”两门

1. **首个未证分类门：** 一个全局、well-founded dispatcher，把任意实际 `KActExact` action 路由到 relation / regular / primitive finite / smaller quotient / product-subdirect terminal，并证明 quotient fidelity 与回拉 exactness。现有 primitive source tables 不是这个 dispatcher。
2. **首个未证 actualization 门：** 在 canonical pointed shell
   \[
   W(M)=\{(A,i):\varnothing\ne A\subsetneq M,
   i\notin A\}
   \]
   上证明 actual-W fixed-subspace noncover，等价地
   \[
   G=Cl_W(G)
   \Longrightarrow
   \exists Z\subseteq W(M),\quad Stab(Z)=G.
   \]
   这是当前更短、无 active-label 假语义的 `CRC_W` / exact orbit-union selector。它一旦成立，可直接编译为 FPF map；无需 TensorDiagonal wrapper。

当前有限 census、Kraft probes、primitive packet banks与 finite certs只是局部叶或有界证据，不能代替这两个全量词门。

---

## 6. 最终状态用语

应写：

> Q2fpf consumer chain、五 branch 的 certificate-to-recoverability conversions、以及 14 个 literal finite exact models 已无项目公理闭合；但五 branch 没有无公理 producer/exhaustion theorem。TensorDiagonal 是 recoverability 的 tautological wrapper。一般 Q2fpf (`00`) 仍 OPEN，首个锐化 residual 是 actual-W fixed-subspace noncover / `CRC_W`；`10` 仅继承 `00` residual。

不应写：

> GK/DVS + primitive classification + Babai DRR + finite certs + TensorDiagonal 已穷尽所有 representable/KActExact groups。
