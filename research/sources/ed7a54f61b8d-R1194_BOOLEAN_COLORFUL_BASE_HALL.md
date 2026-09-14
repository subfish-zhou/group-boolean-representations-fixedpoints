# R1194 — Boolean colorful-base Hall 定理：精确形式、可证部分与剩余障碍

**日期：** 2026-09-03  
**范围：** 中文纯理论；有限 ground \(\Omega\)，Boolean carrier \(B=2^\Omega\)，\(G\leq\operatorname{Sym}(\Omega)\)。有限扫描只作校准。  
**裁决：** 可以证明的是一个**精确的带重数 Hall 定理**，以及在“Boolean tests 已实际化为 labels”时的 distinguishing-number 对数公式。不能从目前的 `KActExact`、fixed-XOR 与“存在同稳定子 source orbits”三项单独推出所有非平凡 \(G\) 的 Hall 不等式。关键原因有二：

1. actual labels 是一个作用集中的**点**，其最小数是 base size；\(\lceil\log _2D\rceil\) 计算的是允许任意**二元 tests/子集**时的 test 数。两者不能无条件等同。
2. Boolean source supply 必须按 distinct actual source orbits、FPF legality 与 final-visible decoder 计数；形式 offsets 和等稳定子 subsets 都不能自动算 lanes。

本文给出正确的定理、抽象 Hall shortage、actual 候选必须满足的清单，并说明为什么现有 \(n\le 6\) 数据支持但不证明 unrestricted 命题。

---

## 1. 冻结语义

记
\[
F:=B^G=\operatorname{fullyFixed}(G),\qquad
U:=\operatorname{outsideStab}(G).
\tag{1.1}
\]
若 \(G\) 在 ground 上有 \(r\) 个 orbits，则
\[
(F,\triangle)\cong\mathbf F_2^r,
\qquad
U=\prod_{i=1}^r\operatorname{Sym}(\Omega_i).
\tag{1.2}
\]

对 active source orbit \(O=X^G\subseteq B\setminus F\)，令 \(\Lambda_O\) 为 source 恰为 \(O\) 的 actual active FPF label restrictions。对 \(\alpha\in\Lambda_O\)，写
\[
D_\alpha=\{(A,\alpha(A)):A\in O\},
\qquad K_\alpha=\operatorname{Stab}_U(D_\alpha).
\tag{1.3}
\]

`KActExact` 的 named 内容是
\[
\bigcap_O\bigcap_{\alpha\in\Lambda_O}K_\alpha=G.
\tag{1.4}
\]
它只说所有 labels 合起来切掉每个 outsider；它没有 source-capacity 结论。

一个 **certified lane** 不仅是一条 source orbit \(P\)，而是把某类 \(O\)-labels 搬到 \(P\) 的实际 producer，并满足：

1. 搬运后仍为 active、FPF、\(G\)-equivariant label；
2. component stabilizer 不变或变小；
3. \(P\) 是一条 distinct actual \(G\)-orbit；
4. final residual graph 中 lane tag 与 payload 可内禀读出，不能 swap/splice。

尤其，若 \(P=Z^G\) 且 \(G_Z=G_X\)，则 \(P\cong O\) 只给一个同构 \(G\)-set；它**尚未自动给 FPF writer**。把 \(\alpha\) 沿同构 pull back 后，仍必须验证输出不等于新的 source point。故下文所有 lane set 都只收录 certified lanes。

---

## 2. Distinguishing number 的 binary-log 公式

先把真正成立的抽象命题写清楚。

### 定义 2.1（二元 test complexity）

令有限群 \(Q\) 忠实作用在有限集 \(\Lambda\) 上。定义
\[
t_2(Q,\Lambda):=
\min\left\{t:\exists S_1,\ldots,S_t\subseteq\Lambda,
\ \bigcap_{j=1}^t\operatorname{Stab}_Q(S_j)=1\right\}.
\tag{2.1}
\]
这里 \(S_j\) 是对 \(\Lambda\) 的一个二元 test，而不是 \(\Lambda\) 中的一个点。

令 \(D(Q,\Lambda)\) 为 ordinary distinguishing number：使某个 colouring
\(c:\Lambda\to[q]\) 的 stabilizer 平凡的最小 \(q\)。

### 定理 2.2（binary coding lemma）

\[
\boxed{
t_2(Q,\Lambda)=\left\lceil\log_2D(Q,\Lambda)\right\rceil .}
\tag{2.2}
\]

**证明。** 若 \(S_1,\ldots,S_t\) 的共同 stabilizer 平凡，令
\[
c(x)=\bigl(1_{S_1}(x),\ldots,1_{S_t}(x)\bigr)\in\{0,1\}^t.
\]
保持 \(c\) 等价于逐个保持全部 \(S_j\)，故 \(c\) distinguishing；它至多使用 \(2^t\) 种 colours。因此 \(D\le2^t\)，即
\(t\ge\lceil\log_2D\rceil\)。

反之，取一个使用 \(D\) colours 的 distinguishing colouring，并把其 colours injectively 编码进 \(\{0,1\}^t\)，其中
\(t=\lceil\log_2D\rceil\)。第 \(j\) bit 为 1 的 colour classes 之并定义 \(S_j\)。逐个保持这些 \(S_j\) 就保持完整 bit word，因而保持原 colouring；共同 stabilizer 平凡。故反向不等式成立。\(\square\)

### 2.3 actual label 数不是该对数

若每次只能选择一个 point \(\lambda\in\Lambda\)，最小选择数是
\[
b(Q,\Lambda):=
\min\{|T|:T\subseteq\Lambda,
\ \bigcap_{\lambda\in T}Q_\lambda=1\},
\tag{2.3}
\]
即 ordinary base size。一般
\[
b(Q,\Lambda)\ne\lceil\log_2D(Q,\Lambda)\rceil.
\tag{2.4}
\]
例如 \(S_n\) 的自然作用满足
\[
b(S_n,[n])=n-1,
\qquad D(S_n,[n])=n,
\tag{2.5}
\]
所以当 \(n\ge5\) 时两者显著不同。

因此题设中的“同 bucket 最小 label 数
\(m(O)=\lceil\log_2D\rceil\)”只有在下列 **Boolean-test actualization gate** 下成立：

> 对 quotient choice action 上每个需要的二元 test \(S\subseteq\Lambda_O\)，存在一枚 actual active FPF label \(\tau_S\)，且其 stabilizer正好是 test stabilizer的 pullback；不同 tests 可独立选择，并保留 final-visible provenance。

若没有这个 gate，正确的 \(m(O)\) 是 actual label action 的 base number，而不是 binary logarithm。把任意 subset of labels 当成“一枚新 label”正是量词偷换。

非正规情形也不能直接写 \(U/G\)。应令相关 ambient stabilizer \(P_O\) 作用在 \(\Lambda_O\)，再 quotient 掉该作用的 kernel；若 kernel 不是 \(G\)，则这个 bucket 单独根本不能恢复 \(G\)。

---

## 3. Boolean lane supply 的精确组成

### 3.1 fixed-XOR lanes

对 \(Z\in F\)，同步 XOR
\[
(A,Y)\longmapsto(A\triangle Z,Y\triangle Z)
\tag{3.1}
\]
保持 active、FPF、equivariance，并在 \(U\) 中保持字面相同的 component stabilizer。令
\[
C_O:=\{Z\in F:O\triangle Z=O\}.
\tag{3.2}
\]
则 distinct physical fixed-XOR lanes 精确为
\[
\mathscr X(O)=\{O\triangle Z:Z\in F\},
\qquad
|\mathscr X(O)|=|F:C_O|.
\tag{3.3}
\]
不能把 \(|F|\) 个形式 offsets 都计成不同 lanes。

### 3.2 external equal-stabilizer lanes

令 \(K=G_X\)。一个 subset \(Z\) 满足 \(G_Z=K\)，只说明
\(Z^G\cong X^G\)。它成为供 \(O\) 使用的 lane，还需一个 actual writer，例如：

- fixed-XOR/complement 这种与 ambient 交换的 involution；
- reversible pair \((X,Y)\) 中 \(G_X=G_Y\) 所给 transpose writer；
- 带 natural parent decoder、FPF check 与 no-splicing seal 的 clone producer。

记全部已经通过这些门、且能承载第 \(a\) 个 demand 的 source orbits 为
\[
L(O,a)\subseteq B/G.
\tag{3.4}
\]
若 bucket 内每个 demand 有相同候选集，简写 \(L(O)\)。它至少包含可用的 fixed-XOR lanes，但不自动包含所有 \(G_Z=K\) 的 orbits。

---

## 4. 全局 colorful-base Hall 定理

设 \(I\) 为需要保存的 source buckets。bucket \(O\) 有 \(m(O)\) 个 determining demands；把它们展开为左顶点
\[
\mathcal D:=\{(O,a):O\in I,\ 1\le a\le m(O)\}.
\tag{4.1}
\]
右顶点是 actual source \(G\)-orbits；连接
\((O,a)\) 与 \(P\) 当且仅当 \(P\in L(O,a)\)。每条 source orbit capacity 为 1。

### 定理 4.1（exact Boolean colorful-base Hall theorem）

存在把全部 determining demands 搬到 pairwise distinct actual source orbits 的 assignment，当且仅当
\[
\boxed{
\left|\bigcup_{d\in S}L(d)\right|\ge |S|
\quad\text{对每个 }S\subseteq\mathcal D.}
\tag{4.2}
\]

若同 bucket 的所有 demands 有同一候选集 \(L(O)\)，则 (4.2) 等价于 bucket-compressed inequalities
\[
\boxed{
\left|\bigcup_{O\in J}L(O)\right|
\ge\sum_{O\in J}m(O)
\quad\text{对每个 }J\subseteq I.}
\tag{4.3}
\]

**证明。** (4.2) 是 Hall marriage theorem 直接应用于 demand–lane bipartite graph。

证明 compressed 形式：若 (4.2) 成立，取 \(S\) 为 \(J\) 中所有 demands 即得 (4.3)。反之，给任意 \(S\subseteq\mathcal D\)，令 \(J_S\) 为它接触的 buckets。由于同 bucket neighborhoods 相同，
\[
\bigcup_{d\in S}L(d)=\bigcup_{O\in J_S}L(O).
\]
由 (4.3)，右边大小至少 \(\sum_{O\in J_S}m(O)\ge|S|\)，故 (4.2) 成立。\(\square\)

### 推论 4.2（同 bucket sharp inequality）

若只有一个 bucket，且每个 demand 可使用全部 fixed-XOR lanes，则 placement 存在当且仅当
\[
m(O)\le |F:C_O|.
\tag{4.4}
\]
若另有 certified external lanes，右端改成去重后的 \(|L(O)|\)。

### 定理 4.3（从 Hall placement 到 recoverability）

再假设：

1. matched writers 的 component stabilizer meet 为 \(G\)；
2. final residual graph ambient-naturally恢复每个 matched component；
3. selected rows 与 zero background 不混合，components 之间无 swap/splice。

则 matched labels source-pairwise-disjoint，且 actual uncoloured residual graph 在 \(U\) 中的 stabilizer恰为 \(G\)。

**证明。** Hall 给出互异 source orbits。任一 residual automorphism由 2–3 逐个保持 components，故属于其 stabilizer meet \(G\)；反向包含由每个 writer 的 \(G\)-equivariance及 background 的 \(G\)-invariance得到。\(\square\)

因此 Hall 只关闭 storage/placement；它不是 no-splicing 定理。

---

## 5. 为什么目前不能证明对所有非平凡 \(G\) 自动满足 Hall

要从 Boolean lattice 自动推出 (4.3)，必须证明一个新的 supply–demand bridge：
\[
\left|\bigcup_{O\in J}L(O)\right|
\ge
\sum_{O\in J}m(O)
\qquad(J\subseteq I).
\tag{5.1}
\]
现有两边由不同数据控制：

- demand 来自 outsider 对 actual label choices 的 base/test complexity；
- fixed-XOR supply 来自 \(F/C_O\)；
- external supply 来自 actual equal-stabilizer clone producers、FPF 与 decoder。

`KActExact` 只给 total kernel，既不控制每个 bucket 的 base size，也不控制 \(C_O\)。Boolean lattice 很大也无效：右侧 Hall vertices 是 \(G\)-orbits，不是 subsets 或 pointed states 的总数。

### 5.1 抽象 shortage certificate

取
\[
U=A\times S_3,
\qquad G=A\times1,
\tag{5.2}
\]
其中 \(A=C_2\)，所以目标 \(G\) 非平凡。只有一个 source bucket，choices
\(\Lambda=\{1,2,3\}\)，并令
\[
K_i=A\times\operatorname{Stab}_{S_3}(i).
\tag{5.3}
\]
则
\[
K_1\cap K_2\cap K_3=G,
\tag{5.4}
\]
所以 aggregate exactness 成立；但任一 singleton choice 的 stabilizer严格大于 \(G\)，而两个不同 choices 已切到 \(G\)。故 actual-point demand 为
\[
m=b(S_3,[3])=2.
\tag{5.5}
\]
同时 \(D(S_3,[3])=3\)，所以即使采用 binary-test解释也有
\[
\lceil\log_2D\rceil=2.
\tag{5.6}
\]
现在给该 bucket 只有一条 certified lane；形式上可取一个 collision-full offset packet \(C_O=F\)，并假设没有 external certified lane。于是
\[
|L(O)|=1<2=m,
\tag{5.7}
\]
Hall 失败。

这是一份严格的**抽象 group-action/Hall countermodel**：它证明 (5.1) 不能只由 aggregate kernel、distinguishing demand 与 fixed-XOR 公式形式推出。它还不是 actual Boolean permutation-group counterexample，因为尚未在同一 \(2^\Omega\) 上同时 actualize collision-full source、三个 label graphs，并排除所有其它 source escapes。

### 5.2 Boolean 几何为何可能排除该抽象包

actual Boolean action 中 demand 与 supply 并非任意独立。已知最小模型
\[
V_4\triangleleft S_4,
\qquad S_4/V_4\cong S_3
\tag{5.8}
\]
确实在 regular \(V_4\) 的 weight-1 source 上 actualize natural \(S_3\) choice action：单 label不够，两枚不同 labels 的 meet为 \(V_4\)。但 weight-1 与 weight-3 是 complement lanes，恰好给两条 source slots，故
\[
m=2=|L(O)|.
\tag{5.9}
\]
actual residual witness已存在。另一方面，weight-2 orbits self-complement，fixed-XOR supply降为1；但其局部 quotient demand也没有产生上述 size-2 shortage。这个“高 demand 与 low supply 不能同现”的相关性正是 unrestricted theorem若为真所需的新结构引理；现有材料尚未证明它。

---

## 6. actual 反例候选的必要条件

若 unrestricted Hall theorem 为假，一个最小 actual candidate 至少应满足：

1. \(G\ne1\) 且 `KActExact(G)`；
2. 某 source bucket \(O=X^G\) 的 actual label action kernel为目标局部 kernel，且 actual point-base \(m(O)\ge2\)；若走 binary-log版本，还要实际证明 Boolean-test actualization；
3. \(|F:C_O|<m(O)\)，最尖锐情形是 self-complement/collision-full 的一条 fixed-XOR lane；
4. 所有 \(G_Z=G_X\) 的其它 Boolean source orbits，要么不是 distinct，要么没有 FPF writer，要么不能 final-visibly decode；
5. 所有 stabilizer-dominating refinement lanes同样不足；
6. 对其它 source buckets也不能重选一套 determining family绕开 shortage；
7. 最后必须穷举或理论排除所有 source-disjoint assignments，并对每个失败 assignment给 actual residual outsider，而不能只比较 named meet。

在 transitive case，\(F=\{\varnothing,\Omega\}\)，候选最自然地要求 \(O=O^c\) 且 local demand至少2。但 transitive \(n=6\) calibration 中，所有 `KActExact` positive rows已有 exact singleton label，因此未出现该形状。下一条真正的搜索线应是 transitive、nonnormal、self-complement source，并直接计算 source-set stabilizer对 strict-quotient label graphs 的 base，而不是虚构 \(U/G\)。

---

## 7. 有限校准（不承担证明）

现有 frozen scans 给出：

- \(n\le5\)：完整枚举全部32个非平凡 subgroup conjugacy classes；29个满足 `KActExact`，29个都有 actual recoverable residual witness，0个反例。
- \(n=6\) transitive：16个 transitive classes中11个满足 `KActExact`；这11个全部已有一枚 exact singleton label，故 colorful-base trivially SAT。
- 这不覆盖 degree-6 intransitive 的全部 subgroup classes，因而不能简称为“完整 \(n\le6\) 定理”。

对应证据：

- `/home/azureuser/R1192_NONTRIVIAL_RECOVERABILITY_SCAN.md`；
- `/home/azureuser/R1193_TRANSITIVE_N6_SCAN.md`；
- fixed-XOR精确 lane count见 `/home/azureuser/R1193_FIXED_XOR_LANE_THEOREM.md`；
- transitive reversible/strict-quotient residual见 `/home/azureuser/R1193_TRANSITIVE_COLORFUL_BASE.md`。

这些数据支持“Boolean geometry也许总能补足 Hall”，但不能替代 (5.1) 的一般证明。

---

## 8. 最终可引用定理与状态

> **Boolean colorful-base Hall 定理（精确条件式）。** 展开每个 source bucket \(O\) 的 determining demands为 \(m(O)\) 个左顶点，并把所有通过 active/FPF/stabilizer/decoder 审计的 actual source orbits作为右侧 capacity-one lanes。存在 source-pairwise-disjoint placement，当且仅当 demand–lane graph满足 Hall。若同 bucket demands有共同 neighborhood \(L(O)\)，该条件等价于
> \[
> \left|\bigcup_{O\in J}L(O)\right|
> \ge\sum_{O\in J}m(O)
> \quad(\forall J).
> \]
> fixed-XOR 对 \(O\) 提供恰 \(|F:C_O|\) 条 distinct lanes，而不是 \(|F|\) 条。加 component readout/no-splicing 后，Hall placement与 named meet \(G\) 推出 actual residual stabilizer \(G\)。
>
> 对一个 faithful quotient choice action \(Q\curvearrowright\Lambda\)，允许任意二元 tests 时所需 bit 数恰为
> \(\lceil\log_2D(Q,\Lambda)\rceil\)。但 actual labels若只是 \(\Lambda\) 中的 points，所需数是 base size；只有证明每个所需 test可 actualize为一枚 stabilizer-faithful active FPF label后，才能使用 binary-log公式。
>
> 目前没有一般定理把 distinguishing/base demand控制在 fixed-XOR与external certified-lane supply之下。\(A\times S_3\) 单-bucket模型给出 demand 2、supply 1 的抽象 Hall shortage，故任何 unrestricted证明必须使用额外的 actual Boolean结构。现有 \(n\le5\) complete及 \(n=6\) transitive scans未发现 actual obstruction，但只属有限校准。\(\square\)

### 状态 ledger

| 命题 | 状态 |
|---|---|
| binary tests数 \(=\lceil\log_2D\rceil\) | **已证** |
| actual point-label数 \(=\lceil\log_2D\rceil\) | **一般为假；应为 base size** |
| fixed-XOR supply \(=|F:C_O|\) | **已证** |
| global weighted Hall criterion | **已证，充要** |
| Hall + decoder/no-splicing \(\Rightarrow\) actual recoverability | **已证，条件式** |
| 每个 equal-stabilizer subset orbit自动是一条 lane | **假；缺 FPF writer/decoder** |
| 对所有非平凡 \(G\) 自动满足 Hall | **开放；现有前提不足以推出** |
| abstract demand-2/supply-1 obstruction | **已构造** |
| nontrivial actual Boolean obstruction | **未构造；\(n\le5\) complete与\(n=6\) transitive均无候选** |
