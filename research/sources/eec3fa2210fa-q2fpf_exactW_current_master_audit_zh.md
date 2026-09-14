# exact-`W` 当前主证明树 clean-room 审计：去旧语义、依赖重建与唯一首残差

## 0. 最终判决

固定 canonical pointed nonincidence carrier
\[
W(M)=\{(A,i):\varnothing\ne A\subsetneq M,\ i\notin A\}.
\]
当前 `00` 目标只有：对 \(G\le S_M\)，若 \(G\) 在 \(W(M)\) 上 orbit-closed，构造一个普通、无色的 \(G\)-轨道并
\[
Z\subseteq W(M),\qquad \operatorname{Stab}_{S_M}(Z)=G. \tag{0.1}
\]
由
\[
f_Z(A)=A^c\setminus Z_A,
\qquad Z_A=\{i:(A,i)\in Z\}, \tag{0.2}
\]
可逆地得到 FPF 对象，且
\[
\operatorname{Sym}(f_Z)=\operatorname{Stab}(Z). \tag{0.3}
\]
因此 \(Z_A=\varnothing\) 完全合法。

本轮 clean-room 判决为：

\[
\boxed{\textbf{当前 exact-}W\textbf{ 主定理尚未闭合。}}
\]

但残差已经可以唯一化。删除全部旧 `nonempty/active/reserve` 边后，primitive 分类、projection fail-closed 分类、natural \(A_m\) whole-strip、almost-simple finite banks、Abelian/Scott 的局部结构与 literal packet 都可以作为已证或条件式模块保留；它们仍没有给出下列一个全称结点：

> **U（actual-`W` uncolored noncover / 三线商排除）**：若 \(G\) 在 actual \(W(M)\) 上 orbit-closed，则完整 orbit-bit 空间中存在一个向量同时避开所有 outsider equality subspaces。

写成公式，令
\[
V_G=\mathbf F_2^{G\backslash W(M)},\qquad
B_s=V_{\langle G,s\rangle}\quad(s\in S_M\setminus G).
\]
唯一首残差是证明
\[
G=\operatorname{Cl}_{W(M)}(G)
\Longrightarrow
V_G\ne\bigcup_{s\notin G}B_s, \tag{U}
\]
等价地，只取 minimal overgroups：
\[
V_G\ne\bigcup_{K\gtrdot G}V_K. \tag{U'}
\]
这不是一个可由“每个 \(B_s\) proper”自动推出的线性代数引理；抽象的 \(S_3\) 三点作用给出三个 proper fixed hyperplanes 覆盖整个 Boolean 空间。actual \(W\) 必须排除这个三线商及一般 blocking-subspace quotient。

**循环审计：** 删去旧边后，保留下来的结构 DAG 本身无回边；但它在 U 处停止。任何把“选择一个 whole-target replacement”“把 faithful coloured family 直接压成一个 relation”或“对每个 outsider 有 moved orbit”当作 U 的证明，都是同一目标的循环重述或未实例化 producer，而不是闭合边。

---

## 1. 语义防火墙：必须永久删除的旧边

### 1.1 正确 selector 空间

所有 \(G\)-不变 \(Z\subseteq W(M)\) 恰对应
\[
V_G=\mathbf F_2^{G\backslash W(M)}. \tag{1.1}
\]
若按 source orbit 分块，每一块是完整 Boolean factor；允许全零。故下列对象不得再出现在 exact-`W` 主证明的前件或下降量中：

- 每个 source fibre 非空；
- `active(A)`、active support、active label；
- 每行 reserve atom、nonempty marker、zero-background；
- 删零 row product \(\prod_Q(2^{r_Q}-1)\)；
- 为避免空 fibre 而设的 complement-pair orientation；
- “self-complement half-half 是唯一 residual”；
- 从 coloured family 到 FPF 前再接一个 active compiler。

这些字段若出现在旧 lemma 中，只能被视为该旧构造的内部附加限制，不能成为 current exact-`W` 的承重边。

### 1.2 仍然真实的义务

删除旧语义不删除以下义务：

1. actual carrier 与 quotient carrier 的字面等变同构；
2. relative ambient 与 full ambient 的区分；
3. common transporter，禁止 \(\exists t\forall j\) 被拆成 \(\forall j\exists t_j\)；
4. coloured family 到单个 ordinary subset 的稳定子反射；
5. sector separation / 防 color migration；
6. quotient 的完整 fibre pullback；
7. outside-top 的同时排除；
8. same-ground 调用必须消费预先列出的结构门，不能重述原目标。

所以 `zero fibres` 消除了旧伪障碍，却不会自动证明 U。

---

## 2. clean-room 主证明树

下图只画 current exact-`W` 允许的边。

```text
E0  exact-W semantics: arbitrary orbit bits, zero fibres allowed
 |
 +-- E1  W -> FPF complement-minus                         CLOSED
 |
 +-- C0  orbit-closure necessity                           CLOSED
 |
 +-- P0  primitive routing (DVS / pointed strict ledger)
 |    |
 |    +-- P1 ordinary relation group -> pointed lift       CLOSED
 |    +-- P2 finite primitive nonrelation actions          FINITE BANK / actionwise
 |    +-- P3 natural A_n parity branch                     ROUTED
 |
 +-- Q0  projection dispatcher
 |    |
 |    +-- Q1 actual quotient + relative closure            CLOSED
 |    +-- Q2 child full-S closed -> lower-degree IH         LEGAL, conditional on fidelity
 |    +-- Q3 child only relative-closed -> strict seam      CLOSED AS CLASSIFICATION
 |         |
 |         +-- natural A/S seam                            -> S-A
 |         +-- finite nonnatural pointed strict rows        -> S-F
 |         +-- Goursat / affine / Scott coupling            -> J
 |
 +-- S-A natural A_m maximal whole-strip
 |    +-- m <= 1+2^I: full-independent-base packet         CLOSED
 |    +-- m > 1+2^I: odd diagonal is W-invisible           CLOSED obstruction
 |
 +-- S-F finite almost-simple / abstract twist banks        CLOSED in stated local base
 |
 +-- J coupling layer
      +-- J1 Abelian translation-period cut                CLOSED locally
      +-- J2 Scott maximal-strip local graph packets        CLOSED locally
      +-- J3 actual quotient/outside-top simultaneous bit   CONDITIONAL Kraft / finite rows
      +-- J4 uncolored full-ambient assembly                NOT TOTAL
             |
             v
             U  actual-W fixed-subspace noncover            OPEN (唯一首残差)
```

这里 “唯一首残差” 是依赖序意义：所有尚未无条件关闭的 affine outside-top、Scott copy-top、Goursat colour elimination、same-ground full replacement，若写回完整 orbit-bit 语言，都是 U 在某个 recovered ambient/sector 上的实例，而不是互不相干的四个新定理。

---

## 3. Primitive 叶：DVS 能给什么，不能给什么

### 3.1 ordinary relation-group 分支

Dalla Volta--Siemons 的 primitive relation-group 分类可用于 ordinary powerset closure。若已有
\[
\mathcal R\subseteq2^M,
\qquad \operatorname{Stab}_{S_M}(\mathcal R)=G,
\]
则
\[
\mathcal R^\bullet=
\{(A,i):A\in\mathcal R,\ \varnothing\ne A\ne M,\ i\notin A\}
\subseteq W(M) \tag{3.1}
\]
内在恢复 \(\mathcal R\setminus\{\varnothing,M\}\)，从而稳定子仍为 \(G\)。这是 literal exact-`W` 边，没有 nonempty compiler。

### 3.2 DVS 的边界

不能把以下命题混为一谈：

- primitive ordinary-powerset orbit-closed \(\Rightarrow\) relation group；
- primitive pointed-`W` orbit-closed \(\Rightarrow\) exact pointed relation。

后者需要先把非-relation primitive actions按 concrete permutation action处理。`primitive_pointed_strict_closure_classification_zh.md` 给出的 actual-`W` strict-pair ledger是：

- infinite natural \(A_n<S_n\)；
- 三个 finite nonnatural strict pairs（degree 6 exceptional \(S_5<S_6\)、degree 9 \(PSL(2,8)<P\Gamma L(2,8)\)、degree 10 的指定 \(A_6{:}2\) pair）。

它是 **strict projection source 分类**，不是自动的 exact-selector theorem。

### 3.3 finite primitive banks 的安全状态

已有多套 actionwise GAP/JSON 证书覆盖 DVS finite actions、pointed strict rows、small exact-`W` census 与定向 \(n\le10\) 危险族；它们支持 finite leaves，并能在匹配 concrete action、actual carrier 与 full ambient 后作为 terminal 调用。安全规则是：

1. 按 permutation action / GAP id 匹配，不按抽象群名或阶匹配；
2. 证书必须直接给 ordinary \(Z\subseteq W\) 的 full-ambient stabilizer，不能只给 ternary word、旧 nonempty difference map 或 relative stabilizer；
3. finite scan 不是 U 的一般证明。

因此 primitive finite rows不是当前的结构性首残差；若某条调用缺少 literal exact-`W` certificate，应在该叶 fail-closed，而不能用旧 active/FPF bank代替。不过即使全部 finite rows赠送为闭合，主树仍在 U 停止。

---

## 4. Projection closure classification：合法下降与禁止边

### 4.1 relative quotient fidelity

若 \(N\triangleleft K\)、\(N\le H\le K\)，对完整 quotient carrier \(N\backslash X\) 有
\[
\operatorname{Cl}^{K/N}_{N\backslash X}(H/N)
=
\operatorname{Cl}^{K}_{X}(H)/N. \tag{4.1}
\]
这是合法的 relative-ambient closure edge。它不推出 child 在更大的 full symmetric ambient 中 closed。

### 4.2 dispatcher

对每个 projection child：

- 先提交 actual quotient \(X_v=N_v\backslash X\)、liftable ambient \(L_v=K_v/N_v\) 及其与标准 carrier的等变同构；
- 若 child 在 full symmetric ambient 中 closed且 degree严格下降，才调用 IH；
- 若只在 \(L_v\) 中 closed，则记录 first strict seam，不作非法 projection descent。

primitive strict seam由 actual pointed classification路由到 natural \(A/S\) 或三个 finite nonnatural rows；非primitive seam保留 Goursat/affine/Scott provenance。

### 4.3 无循环结论

这个 dispatcher 本身无循环，只要：

- proper child严格降 ground degree；
- same-ground seam只进入一次命名 terminal；
- terminal不再调用“同 carrier、同 ambient 的 exact selector”。

旧证明中“若 patch 失败则重新选 whole-target exact replacement”违反第三条；它就是 U 在扩大 ambient 后的原命题，必须删除。

---

## 5. Natural \(A_m\) whole-strip：已关闭的精确范围

对 maximal natural strip \(C\)，令 \(|C|=I\)，base 为独立的 \(A_m^C\)。`q2fpf_Am_Scott_W_full_base_strip_theorem_zh.md` 给出真正的二分：

1. 若
   \[
   m\le1+2^I,
   \]
   用一个 marker copy 加 strip 内全部 \(I\) 个 membership bits构造单个 literal orbit \(Z_C\subseteq W\)，并由 Scott refinement及严格 orbit-product 不等式证明
   \[
   \operatorname{Stab}_{A_m^C}(Z_C)=\Delta_C A_m. \tag{5.1}
   \]
   这是 full independent-base exactness，不依赖 moving spectators。
2. 若
   \[
   m>1+2^I,
   \]
   每个 global atom都有一个 common odd transposition稳定其 strip trace，故 odd diagonal enlargement在 full global \(W\) 上与原 base逐 atom orbit-equivalent；closed target不可能保留这条 strict alternating strip。

这关闭 natural simple base seam，并且没有使用 source-fibre nonempty。旧文本中为构造 seed要求某些 subset columns非空，只是该特定 seed的合法性/可读性，不是全局 exact-`W` 语义。

它不自动关闭 copy-moving top或更大 normalizer outsiders；那些仍进入 actual quotient上的 U/Kraft 问题。

---

## 6. Finite banks 与 generic Scott：局部 producer 已有，total uncolored top 尚无

### 6.1 full almost-simple strip packets

`q2fpf_full_almost_simple_strip_FBGE_totality_FINAL_zh.md` 在其声明的 local full base 中覆盖：

- regular-subset branch；
- natural \(A_m/S_m\)，包括 degree 6 exceptional outer twists；
- 14 个 simple-socle finite rows、19 个 normalizer double-coset classes；
- 5 个非点实现 classes，包括 \(M_{12}\) 的 subset/marker repair。

这些证书给出 literal ordinary packet及 full-independent-base graph stabilizer，可把 local abstract twist producer记为 CLOSED。

### 6.2 不可越过的边界

local strip exactness不等于：

- copy-top exactness；
- 多 strips proper subdirect top exactness；
- full ground 中 sector swap / outer outsider 已排除；
- 多个 coloured packets裸并后仍 exact。

root-star pair packets只有在 edge sectors内禀可恢复时才能无色取并；copy-moving quotient仍须一次 joint 调用并保留 common transporter与 factor set。

### 6.3 Scott outside-top

constraint-rank 定理在 actual carrier
\[
Y=S\backslash W(M)
\]
上给出精确坏概率
\[
\Pr(B_g)=2^{-d(g)},
\qquad d(g)=|Q\backslash Y|-|\langle Q,g\rangle\backslash Y|. \tag{6.1}
\]
若去重 Kraft 和严格小于 1，则得到同一个 ordinary selector；这是正确的条件式 producer。可是 orbit-closed只保证 \(d(g)>0\)，不保证 Kraft 和小于 1。nonnormal outsider甚至可以只有 rank 1；不能无条件宣称 rank至少 2，也不能把 arbitrary equality graph送入 W-NEST seven/three 分类。

故 Scott local packet闭合不等于 Scott quotient totality；低秩 noncover仍是 U 的一类实例。

---

## 7. Affine 分支：period 已闭，outside-top 仍归 U

有限 Abelian fibre-cut可在 actual affine/coset fibres上构造一个 Boolean orbit union，使 translation period精确等于目标交，从而在 target tops覆盖的 ambient \(QM\) 中得到
\[
\operatorname{Stab}_{QM}(R)=Q. \tag{7.1}
\]
这一步可保留 odd prime、非裂 factor set与 nonnormal kernel intersection的 groupoid语义。

必须删除旧 theorem中的 “每个 source reserve” 输出条件。它对 direct exact-`W` 不需要，也不能作为后续下降资源。

若 full ambient仍含 \(F\setminus QM\) 的 outside tops，同一个 Boolean labeling必须同时避开它们的 affine equality fibres。joint transporter core只证明每个 outside lift至少移动某个 orbit；它不证明全部 bad affine subspaces不覆盖。旧 HET 路线的 unconditional W-NEST product chart已被 actual equality-graph审计否定：proper subdirect common phase使 \(Q\)-orbits一般不是局部 orbit sets 的 Cartesian product。

因此 affine 分支的诚实状态是：

```text
translation period / target tops          CLOSED
actual equality-fibre codimension         CLOSED
Kraft < 1                                 CONDITIONAL SUFFICIENT
arbitrary outside-top simultaneous cut    OPEN = U instance
```

---

## 8. Coloured-to-uncolored producer 审计

### 8.1 已证明的安全接口

若多个 payload位于 full ambient逐个保持的互不相交 intrinsic sectors，则普通并的稳定子等于各 payload稳定子的交。Goursat bipartite coset graph、shared-marker bundle或 whole-strip active-support tags在满足字面 sector separation时可用。

shared-marker bundle的正确不变量不是 coloured family的逐项 stabilizer交，而是无色 packet稳定子 \(C\) 的 normal core：
\[
\operatorname{Core}_Q(C)=1. \tag{8.1}
\]
若同 profile contexts可交换，必须把交换计入 \(C\)，不能把 construction-time index当颜色。

### 8.2 尚未实例化的 producer

以下推理都不成立：

- faithful coloured family \(\Rightarrow\) 其无色 union exact；
- \(\bigcap_t\operatorname{Core}(J_t)=1\Rightarrow\) actual carrier中已有一个 single context；
- 抽象 tuple \(Q/\bigcap J_t\) 存在 \(\Rightarrow\) actual pointed syntax有稳定子反射编码；
- 每个 outsider移动至少一个 orbit \(\Rightarrow\) 有一个共同二染色。

若没有 actual mixed-tuple constructor的合法性、等变性与稳定子反射，所谓 “uncolored producer” 仍未实例化。多因子 even-parity \(C_2^3\) 还说明 pairwise Goursat projections不足以恢复一般高元 coupling；需要 actual hypergraph packet及无色 flattening证明。

### 8.3 与 U 的关系

所有合法 \(G\)-orbit unions已经全部在 \(V_G\) 中。所谓 universal uncolored producer若无额外结构假设，恰好就是给出
\[
x\in V_G\setminus\bigcup_{s\notin G}B_s.
\]
所以它不是 U 之前的免费编译器，而是 U 本身。把它列为 lemma但不证明，会造成隐藏循环。

---

## 9. 循环与依赖污染检查表

| 候选边 | 判决 | 原因 |
|---|---|---|
| exact \(Z\to f_Z\) complement-minus | 保留 | 可逆、稳定子相等、允许空 fibre |
| nonempty/active/reserve compiler | 删除 | 非 current 语义 |
| primitive DVS ordinary lift | 保留 | literal \(W\) subset |
| finite bank | 按 concrete action条件保留 | 必须是 actual \(W\)+full ambient certificate |
| relative quotient closure | 保留 | 只在 liftable ambient |
| relative closed \(\Rightarrow\) full-S child closed | 删除 | 非法 ambient 扩张 |
| \(A_m\) whole-strip base | 保留 | full independent-base exact / full-`W` obstruction二分 |
| almost-simple strip finite graph bank | 保留 | local full base；不越权到 copy top |
| Abelian period selector | 保留 | 只关闭 target tops |
| transporter core empty for every outsider | 保留为必要 defect | 不推出 simultaneous Boolean noncover |
| arbitrary outside graph \(\Rightarrow\) W-NEST seven/three | 删除 | 缺 actual Cartesian chart |
| same-ground whole-target replacement | 删除为循环 | 直接重述原 exact-selector目标 |
| coloured family裸 union | 删除 | 可能 color migration |
| abstract core-free tuple \(\Rightarrow\) actual single context | 删除 | 缺稳定子反射 constructor |
| copy-top递归 | 条件保留 | 必须严格降 copy-index degree、保持 actual carrier与 common transporter |

删边之后没有有向环，但根到结论的路径在 U 处断开。

---

## 10. 唯一首残差的最小可验收形式

### 10.1 精确 statement

需证明下列 actual-carrier theorem，或给出等价的构造版本。

> **Exact-`W` fixed-subspace noncover theorem.** 对任意有限 \(M\) 与 \(G\le S_M\)，若
> \[
> G=\operatorname{Cl}_{W(M)}(G),
> \]
> 则
> \[
> \mathbf F_2^{G\backslash W(M)}
> \ne
> \bigcup_{K\gtrdot G}
> \mathbf F_2^{K\backslash W(M)}.
> \]
> 等价地，存在一个 ordinary \(G\)-orbit union \(Z\subseteq W(M)\)，满足
> \(\operatorname{Stab}_{S_M}(Z)=G\)。

### 10.2 为什么最小抽象障碍是三线商

对一般 \(S_3\curvearrowright\{1,2,3\}\)，\(G=1\)，三个换位给
\[
B_{12}=\{x_1=x_2\},\quad
B_{13}=\{x_1=x_3\},\quad
B_{23}=\{x_2=x_3\},
\]
且
\[
\mathbf F_2^3=B_{12}\cup B_{13}\cup B_{23},
\]
但每个 \(B_{ij}\) 都 proper。模掉常值直线后，就是 \(\mathbf F_2^2\) 的三条线覆盖。

因此一个可接受的新证明至少要提交以下之一：

1. actual \(W(M)\) incidence/source/complement结构排除所有三线商及高维 blocking quotients；
2. 一个全称 global cross-source code，显式证明等变、无冲突及稳定子反射；
3. 对所有 minimal-overgroup equality subspaces的结构性 noncover theorem；
4. 一个真正穷尽的分类，把每个 affine/Scott/Goursat低秩 family送到可复核 finite terminal，并证明递归严格下降。

仅有 finite \(n\le8\) 全表、定向 \(n\le10\) 无反例、Kraft充分条件、local codebook容量或 individual moved-orbit证书都不够。

### 10.3 下一步不应做什么

- 不再补 nonempty marker或 reserve；
- 不再把 self-complement half-half单列为首残差；
- 不再扩大 old HET finite rows来掩盖缺失的 actual product chart；
- 不再对 affine与Scott分别发明同义的“joint selector”名字；
- 不再用 whole-target replacement作为同次数出口。

下一步应直接攻击 U，优先从 minimal-overgroup cover的三线商/low-rank quotient分类入手，并让 A/S whole-strip、finite twist banks、Abelian period与Scott local packets作为排除具体结构类型的叶，而不是反向依赖 U。

---

## 11. 最终状态表

| 主结点 | clean-room 状态 |
|---|---|
| exact-`W` selector space为完整 orbit-bit空间 | **CLOSED** |
| 空 source fibre合法 | **CLOSED** |
| exact `W→FPF` complement-minus | **CLOSED** |
| old nonempty/active/reserve edges | **DELETED** |
| primitive DVS ordinary lift | **CLOSED** |
| primitive pointed strict-pair classification | **CLOSED AS ROUTING** |
| primitive finite actions | **ACTIONWISE BANK；调用须核 actual `W`/full ambient** |
| projection relative closure fidelity | **CLOSED** |
| projection full-S descent | **ONLY WHEN EXPLICITLY PROVED** |
| natural \(A_m\) maximal whole-strip | **CLOSED** |
| full almost-simple abstract-twist local strip bank | **CLOSED IN STATED BASE** |
| Abelian translation-period selector | **CLOSED LOCALLY** |
| Scott actual constraint-rank/Kraft | **CLOSED AS CONDITIONAL CRITERION** |
| arbitrary outside-top simultaneous noncover | **OPEN** |
| universal coloured-to-uncolored actual producer | **NOT INSTANTIATED; EQUIVALENT TO U IN GENERAL** |
| cycle after semantic cleanup | **NONE IN RETAINED DAG; old replacement edge removed as circular** |
| exact-`W` headline | **OPEN** |
| 唯一首残差 | **U：actual-`W` fixed-subspace noncover / 三线商排除** |

## 12. 一句话结论

**clean-room 后，exact-`W` 主树不再含任何 nonempty/active/reserve 边；primitive DVS、projection 分类、natural \(A_m\) whole-strip、finite almost-simple banks以及 affine/Scott 的局部 producer均可按各自精确作用域保留，且删去 same-ground replacement 后 DAG 无循环。但主树仍缺一个全称 ordinary uncolored producer；它与 actual \(W\) 上 minimal-overgroup fixed-subspace 不覆盖完全等价。故唯一首残差是排除 \(S_3\) 三线商及其 blocking-cover推广，而不是 self-complement、reserve、单独的 affine 或单独的 Scott 问题。**
