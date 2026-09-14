# source-empty natural-four 的全 Boolean incidence 归约

## 0. 裁决

设

\[
G\triangleleft N\triangleleft F\leq \operatorname{Sym}(M),\qquad
E=N/G\cong V_4,
\]

且 `F/G≅A4`，其中 `E` 是正规 Klein 四群；`G,F` ordinary subset-OE，`N,F` pointed-OE。假设 pointed `G`-cells 中恰有一个 regular `E`-component

\[
\mathcal Z=\{z_0,z_1,z_2,z_3\},
\qquad z_i=[(A_i,p_i)]_G,
\]

outer `C3` 把它扩成 natural four，其余 pointed `G`-cells 均被 `E` 固定。

全 Boolean incidence 给出如下严格结论。

1. 令 `B_i=A_i∪{p_i}`。若四个 `[B_i]_G` 不全相同，则 parent map 已在 ordinary subsets 上给出 `N/G` 可见的 orbit fusion，立即违反 `G,N`（从而 `G,F`）ordinary OE。
2. 因而四个 parents 必在同一 `G`-orbit。逐个作 `G`-gauge 后，可把四个 cells actualize 为同一 parent `B` 的四个 deletion flags
   \[
   z_i=[(B\setminus\{p_i\},p_i)]_G.
   \]
   四个 `p_i` 落在四个不同的 `G_B`-point-orbits；并且
   \[
   N_B/G_B\cong V_4,\qquad F_B/G_B\cong A_4
   \]
   在这四个 orbits 上分别作 regular 与 natural action。
3. 若 common source
   \[
   C:=B\setminus\{p_0,p_1,p_2,p_3\}
   \]
   已经剥离到空集，则 `B={p_0,p_1,p_2,p_3}`，`G_B` 逐点固定 `B`。此时每个跨 `V4`-matching 的二点 motion 都给出一个**明确的 correction-torsor Helly defect**：
   \[
   \operatorname{Corr}_q(B)\ne\varnothing,
   \quad
   \operatorname{Corr}_q(P)\ne\varnothing,
   \quad
   \operatorname{Corr}_q(B)\cap\operatorname{Corr}_q(P)=\varnothing.
   \]
4. 把 parents、sources、题设的一阶 deletions、unions/intersections 及 complements 全部加入，并不能消去这个空交。原因不是 incidence 不够多，而是 ordinary OE 的量词始终是
   \[
   \forall X\ \exists g_X,
   \]
   Boolean 运算并不把它升级成
   \[
   \exists g\ \forall X.
   \]
   一阶 deletions 已逐点生成 `B`（而 `M\setminus B` 暂可仍是一个 atom）；若允许对新生成的 sets 继续作单点 deletion，才会生成整个 Boolean lattice `P(M)`。无论采用哪种 closure，ordinary subset-OE 本来就已经对 `P(M)` 的每个元素逐个给出 correction，缺少的始终是 corrections 的同时性。

所以，在不另加 common-transporter/tuple-OE/parent-recovery 门时，不能诚实宣称得到 degree-free no-go。source-empty 底层被压成一个具体的有限 **四块 deletion-incidence design schema**，见 §6；它只涉及一个四元 parent 的 `1,2,3,4`-faces、其 `G`-替换 blocks、ordinary correction torsors 及 pointed deletion colors，不再只用 `CCHol` 作名称占位。

---

## 1. parent 不同必 ordinary leakage

parent map

\[
U:W(M)\to\mathcal P(M),\qquad U(A,p)=A\cup\{p\}
\]

是 `F`-等变的，故下降为

\[
\bar U:G\backslash W(M)\to G\backslash\mathcal P(M).
\]

`E` 在 `\mathcal Z` 上传递，所以 `[B_i]_G=\bar U(z_i)` 属于同一 `E`-orbit。若这些 parent colors 不全相同，则某个 `n∈N` 把一个 ordinary `G`-subset orbit 送到另一个 ordinary `G`-subset orbit。于是同一 `N`-orbit 分裂成至少两个 `G`-orbits，即

\[
G\backslash\mathcal P(M)\ne N\backslash\mathcal P(M),
\]

与 ordinary OE 矛盾。

故必须有

\[
[B_0]_G=[B_1]_G=[B_2]_G=[B_3]_G.
\tag{1.1}
\]

这一步不需要 deletion reconstruction，也没有量词漏洞。

---

## 2. 同 orbit parents 的共同-parent gauge

取 `B=B_0`。由 (1.1)，对每个 `i` 可选 `g_i∈G` 使 `B_i^{g_i}=B`。替换代表

\[
(A_i,p_i)\longmapsto(A_i^{g_i},p_i^{g_i})
\]

不改变 pointed `G`-cell，于是可写成

\[
(A_i,p_i)=(B\setminus\{p_i\},p_i).
\tag{2.1}
\]

四个 `p_i` 必互异。更强地，它们属于四个不同的 `G_B`-point-orbits：若 `h∈G_B` 把 `p_i` 送到 `p_j`，则由 (2.1)

\[
(B\setminus\{p_i\},p_i)^h=(B\setminus\{p_j\},p_j),
\]

从而 `z_i=z_j`，矛盾。

ordinary OE 对 parent `B` 给

\[
N=GN_B,
\qquad F=GF_B.
\tag{2.2}
\]

因此自然映射诱导同构

\[
N_B/G_B\cong N/G\cong V_4,
\qquad
F_B/G_B\cong F/G\cong A_4.
\tag{2.3}
\]

唯一 regular component 被整个 `F/G` 保持；由 (2.1)--(2.3)，(2.3) 在四个 `G_B`-point-orbits上正是 natural `A4`，其正规 `V4` 正则。

这说明“同一 parent”并非额外假设，而是 ordinary OE 与唯一性允许的 actual gauge。

---

## 3. deletion deck 的全 Boolean 重构

记

\[
D_i:=B\setminus\{p_i\},\qquad
P:=\{p_0,p_1,p_2,p_3\},\qquad
C:=B\setminus P,
\qquad O:=M\setminus B.
\]

四张 deletion cards 的 Boolean incidence 完全显式：

\[
\bigcap_{i\in I}D_i
 =B\setminus\{p_i:i\in I\}
 =C\cup\{p_j:j\notin I\},
\tag{3.1}
\]

对 `|I|≥2`，

\[
\bigcup_{i\in I}D_i=B,
\tag{3.2}
\]

且

\[
D_i^c=O\cup\{p_i\}.
\tag{3.3}
\]

所以仅由四张 cards 生成的 Boolean algebra 至多有六个 atoms：

\[
C,\quad O,\quad\{p_0\},\quad\{p_1\},\quad\{p_2\},\quad\{p_3\}.
\tag{3.4}
\]

若再按题意加入每个 `D_i\setminus\{a\}`，则

\[
D_i\setminus(D_i\setminus\{a\})=\{a\}.
\]

因此一阶 deletions 已把 `B` 内各点分离，四张 cards 加一阶 deletions 所生成的 algebra 至少含完整 `\mathcal P(B)`；若不再删除 complement 内的点，`O=M\setminus B` 可以仍作为一个 atom。若把“所有 deletions”理解为对每个新生成的 set 递归作单点 deletion，则同样会分离 `O` 中各点，最终生成整个 `\mathcal P(M)`。这一区别不影响结论：ordinary subset carrier 从一开始就是完整 `\mathcal P(M)`，但只逐状态提供 transporter。

### source-empty 的准确底层

source descent 剥掉 common core 后，`C=∅`。于是

\[
B=P=\{p_0,p_1,p_2,p_3\},
\qquad D_i=B\setminus\{p_i\}.
\tag{3.5}
\]

四个 `G_B`-point-orbits非空且 partition 四点集 `B`，所以每个都是 singleton：

\[
G_B\text{ 逐点固定 }B.
\tag{3.6}
\]

这正是 source-empty terminal 的最小 tetrahedral deck，不再有可下降的 common source。

---

## 4. ordinary leakage 尝试与精确量词障碍

固定每个 `q∈F_B/G_B≅A4` 的 lift `\widehat q∈F_B`。对任意 subset `X⊆M` 定义 correction torsor

\[
\operatorname{Corr}_q(X)
 :=\{g\in G:X^g=X^{\widehat q}\}.
\tag{4.1}
\]

`G,F` ordinary OE 等价于：对所有 `q,X`，(4.1) 非空。因为 `\widehat q` 固定 `B`，

\[
\operatorname{Corr}_q(B)=G_B.
\tag{4.2}
\]

取一个二点集 `P_{ij}={p_i,p_j}⊂B`，并取 `q` 把它送到不同的 `V4`-matching。natural `A4` 在六个 pairs上传递，而 `V4` 有三个二元 orbits。ordinary OE 给

\[
\operatorname{Corr}_q(P_{ij})\ne\varnothing.
\tag{4.3}
\]

但若 `g` 同时属于 (4.2) 与 (4.3)，则 `g∈G_B`；由 (3.6)，`g` 逐点固定 `B`，不可能实现非平凡 pair motion。因此

\[
\boxed{
\operatorname{Corr}_q(B)\cap
\operatorname{Corr}_q(P_{ij})=\varnothing.}
\tag{4.4}
\]

(4.4) 是 source-empty terminal 的 load-bearing finite obstruction。它不是 hidden source；它是 parent 与 face 的共同 transporter 失败。

任取 `g∈Corr_q(P_{ij})`，令 `B'=B^g`。则

\[
P_{ij}^{\widehat q}\subseteq B\cap B'.
\tag{4.5}
\]

且 `B'≠B`。所以 pair correction 必通过另一个 `G`-translate parent 完成。对三点 face `D_i` 同理：任何实现 `D_i\mapsto D_j` 的 correction 若不逐点固定该 face，都会产生

\[
B'=D_j\cup\{x\},\qquad x\in M\setminus B,
\qquad B\cap B'=D_j.
\tag{4.6}
\]

这给出实际的 replacement tetrahedron，而非形式 holonomy 标签。

---

## 5. 为什么 unions/intersections/complements 不能修复 (4.4)

对任意 `X,Y⊆M`，若同一个 `g` 同时属于 `Corr_q(X)` 与 `Corr_q(Y)`，则当然

\[
g\in Corr_q(X\cap Y)\cap Corr_q(X\cup Y),
\]

且

\[
Corr_q(M\setminus X)=Corr_q(X).
\tag{5.1}
\]

但反向不成立：分别存在

\[
g_X∈Corr_q(X),\qquad g_Y∈Corr_q(Y)
\]

不产生一个属于二者交集的 transporter。Boolean identities 约束 subsets，不约束为不同 subsets 选择的 witnesses 必须一致。

在这里，ordinary OE 给出的完整陈述是

\[
\forall q\in A_4\ \forall X\subseteq M\ 
\exists g_{q,X}\in G:
X^{g_{q,X}}=X^{\widehat q}.
\tag{5.2}
\]

要在 pair rank 制造 contradiction，需要至少

\[
\forall q\ \forall P_{ij}\ 
\exists g\in Corr_q(B)\cap Corr_q(P_{ij}),
\tag{5.3}
\]

而 (4.4) 正说 (5.3) 失败。即使不局限于 cards 所生成的 subalgebra，而让 `X` 直接取遍整个 `P(M)`，(5.2) 也不会变成 (5.3)。

因此下面的推理无效：

> “四张 deletion cards 合起来能重构 `B`；ordinary OE 对每张 card 都有 correction；故可选择一个 correction 同时保持重构出的 `B`。”

前半句是 deck reconstruction，后半句偷换了 `∀X∃g_X` 与 `∃g∀X`。

---

## 6. 明确的 finite incidence design schema

下面给出未被上述论证排除的底层对象。称其为 **SE4 Boolean deletion design**。这是一个有限可检验 schema，不以 `CCHol` 为定义。

### 6.1 数据

一个 SE4 design 包含：

1. 有限点集 `M` 与一个四元 block
   \[
   B=\{0,1,2,3\};
   \]
2. 一个置换群 `G≤Sym(M)`，block orbit
   \[
   \mathcal B=B^G
   \]
   是一个有限的 4-uniform incidence structure；
3. overgroup chain `G◁N◁F`，其中 `N/G≅V4`、`F/G≅A4`，且
   \[
   G_B=G_{(B)},\quad N_B/G_B\cong V_4,
   \quad F_B/G_B\cong A_4
   \]
   在 `B` 上分别为 trivial、regular、natural；
4. block-face flag sets
   \[
   \mathcal I_k=
   \{(B',X):B'∈\mathcal B,\ X⊆B',\ |X|=k\},
   \qquad 0≤k≤4;
   \]
5. deletion flags
   \[
   \Delta(B')=
   \{(B'\setminus\{x\},x):x∈B'\};
   \]
6. 每个 Boolean subset 的 ordinary `G`-color `[X]_G`，以及每个 deletion/pointed flag 的 pointed color `[(A,p)]_G`。

### 6.2 acceptance axioms

必须同时满足：

**(SE4-Ord)** 对每个 `X⊆M` 与 `f∈F`，
\[
X^f∈X^G.
\]
即所有 correction torsors非空。

**(SE4-Rep)** 对 base block `B`、每个 `q∈A4` 与每个 face `X⊂B`，存在 `g_{q,X}∈G` 使
\[
X^{g_{q,X}}=X^q.
\]
若 `q` 非平凡移动 `X`，则 `B^{g_{q,X}}≠B`。因此 target face `X^q` 同时位于 `B` 和 replacement block `B^{g_{q,X}}` 中。特别地：

- 对 triples，replacement block 与 `B` 的交恰为该 triple；
- 对 pairs，交至少含该 edge，大小为 2 或 3；
- 对 points，交至少含该 vertex。

**(SE4-Helly)** 对改变 `V4` pair-matching 的 `q` 与 pair `P⊂B`，
\[
Corr_q(B)\ne∅,
\quad Corr_q(P)\ne∅,
\quad Corr_q(B)\cap Corr_q(P)=∅.
\]

**(SE4-Point)** `E=N/G` 在 pointed `G`-colors上只有以下非平凡 orbit：
\[
\{[(B\setminus\{i\},i)]_G:i∈B\},
\]
并在其上 regular；所有其他 pointed `G`-colors被 `E` 固定。

**(SE4-Outer)** `F/N≅C3` 循环 `E\setminus\{1\}`，并在上述四个 deletion colors上给 natural `A4`；同时 `N,F` 在 pointed states 上 OE。

**(SE4-Faith)** 四个 base deletion colors确实互异；任何 replacement flag 若折回其中之一，必须通过一个 actual `G`-transporter实现，而非仅给同名 formal color。

这些条件均只量化有限集合 `P(M)`、有限 flags `I_k` 与有限 transporter sets，故是明确的 finite incidence design problem。

### 6.3 必要性

§1--§5 证明：任何 source-empty natural-four terminal 都产生一个 SE4 design。

- parent colors不同已被 §1 排除；
- common-parent gauge 与 local `A4` 由 §2 给出；
- source-empty 给四元 block 及 pointwise `G_B`；
- ordinary OE 给 SE4-Ord/Rep；
- pair matching差异给 SE4-Helly；
- unique regular component 与 pointed OE 给 SE4-Point/Outer。

### 6.4 反向边界

一个抽象 4-uniform design只有 incidence numbers还不够。要重构原 terminal，必须实际给出 `G◁N◁F≤Sym(M)` 及 SE4-Ord、SE4-Point 的 orbit statements。换言之，SE4 是**有限 permutation-incidence realization schema**，不是任意 `2-(v,4,λ)` design。

这一区分排除了把九点 affine rank-5 association scheme、纯 formal `A4` tetrahedron或没有 ordinary OE 的局部模型误当反例。

---

## 7. 可关闭 SE4 的最小附加门

以下任一条件都会立刻排除 SE4，因而给 degree-free no-go。

1. **two-set common correction**：对所有 `q,X`，
   \[
   Corr_q(B)\cap Corr_q(X)\ne∅.
   \]
   取跨 matching pair 与 (4.4) 矛盾。
2. **parent recovery**：任一把 `X⊂B` 送到另一个 `B`-face 的 `G`-element都保持 `B`。
3. **tuple/flag OE**：`G,F` 不仅在 subsets 上 OE，而且在 incidence flags `(B,X)` 上 OE。
4. **replacement replication**：证明任一 `B'≠B` 的 replacement deletion deck必产生第二 nontrivial pointed component。
5. **finite design exclusion**：直接证明不存在满足 SE4-Rep、SE4-Helly、SE4-Point 的 4-uniform `G`-block orbit。

原题假设本身只给这些条件的 marginals；它没有直接给其中任何一条。

---

## 8. 最终状态

全 Boolean incidence 已把 source-empty residual 压到如下 sharp form：

\[
\boxed{
\begin{array}{l}
[B_i]_G\text{ 不全相同}
\Rightarrow\text{ ordinary leakage};\\[2mm]
[B_i]_G\text{ 全相同}
\Rightarrow\text{ common four-point deletion deck};\\[2mm]
\text{source-empty 且无 leakage}
\Rightarrow\text{ SE4 finite incidence design};\\[2mm]
\text{SE4 的核心是 }
Corr_q(B)\cap Corr_q(P)=\varnothing,
\text{ 而非遗漏某个 Boolean subset。}
\end{array}}
\]

因此当前可安全宣称的是：

- **parent-orbit 分支已无条件关闭**；
- **deletion deck 与全部 Boolean atoms 已完全重构**；
- **Boolean operations 本身不修复 common-transporter 量词**；
- **一般 degree-free no-go 尚需排除 SE4，或加入 §7 的任一门**。

这比重复 `CCHol` 更具体：剩余对象是一个 4-uniform replacement-block incidence design，带一个可直接枚举/证明的 correction-torsor空交和唯一 deletion-color orbit。