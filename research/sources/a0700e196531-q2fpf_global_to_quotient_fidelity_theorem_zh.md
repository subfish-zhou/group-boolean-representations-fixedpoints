# GLOBAL-TO-QUOTIENT-FIDELITY：RPP quotient 节点的 compatible-lift / orbit-reflection 统一引理

## 0. 结论

本文关闭 RPP 所有合法 quotient 节点共同缺少的首个接口：

\[
\boxed{\textsf{GLOBAL-TO-QUOTIENT-FIDELITY}.}
\]

核心事实非常一般。设有限群 \(K\) 作用于有限集 \(W\)，且
\[
U\trianglelefteq K,\qquad U\le H\le K.
\]
令
\[
E=K/U,\qquad \Gamma=H/U,\qquad Y=U\backslash W
\]
（\(Y\) 是所有 \(U\)-轨道组成的集合）。则：

1. \(H\) 在 \(W\) 上的轨道与 \(\Gamma\) 在 \(Y\) 上的轨道自然双射；
2. 若 \(e\in E\) 逐个保持每个 \(\Gamma\)-轨道，则它的**任意** lift \(k\in K\) 逐个保持每个完整 \(H\)-轨道；
3. 因而只要 \(H\) 在完整 \(W\)-carrier 上相对于 \(K\) orbit-closed，就有 \(k\in H\) 和 \(e\in\Gamma\)，即 \(\Gamma\) 在完整 quotient carrier \(Y\) 上 orbit-closed；
4. 若 quotient terminal 在 \(Y\) 上产生 \(R\subseteq Y\) 且 \(\operatorname{Stab}_E(R)=\Gamma\)，则其拉回 \(\pi^{-1}(R)\subseteq W\) 满足
   \[
   \operatorname{Stab}_K(\pi^{-1}(R))=H.
   \]

因此，RPP 的 core、nonnormal induced-coset、abelian chief layer、Scott/Goursat lower-kernel 以及 nested ambient quotient 节点，都可统一改写为：

> 在 **full quotient carrier** \(U\backslash W\) 上调用 terminal；restriction 节点必须保留所有 intrinsic sectors 的完整不交并，禁止只取一个 sector 后声称 global orbit-closedness 已下降。

---

## 1. 记号与 closure 约定

群作用写在左边。令
\[
\pi:W\longrightarrow Y=U\backslash W,
\qquad \pi(w)=Uw.
\]
由于 \(U\trianglelefteq K\)，公式
\[
(kU)\cdot(Uw)=U(kw)
\tag{1.1}
\]
良定义，故 \(E=K/U\) 作用于 \(Y\)，且 \(\Gamma=H/U\le E\)。

对 \(L\le G\) 作用于集合 \(X\)，定义逐轨道闭包
\[
\operatorname{Cl}^{G}_{X}(L)
=
\{g\in G:\forall x\in X,\ gx\in Lx\}.
\tag{1.2}
\]
这等价于 \(g\) 逐个集合稳定每个 \(L\)-轨道。称 \(L\) 在 \(X\) 上相对于 \(G\) orbit-closed，若
\[
\operatorname{Cl}^{G}_{X}(L)=L.
\]

若已知更大全局 ambient \(S\ge K\) 中
\(\operatorname{Cl}^{S}_{W}(H)=H\)，则自动有
\[
\operatorname{Cl}^{K}_{W}(H)
=K\cap\operatorname{Cl}^{S}_{W}(H)=H.
\tag{1.3}
\]
所以 RPP 中的 global \(W\)-closedness 足以供应下文所需的每个 relative ambient 假设。

---

## 2. 主定理

### 定理 2.1（GLOBAL-TO-QUOTIENT-FIDELITY）

设有限群 \(K\curvearrowright W\)，且
\[
U\trianglelefteq K,
\qquad U\le H\le K.
\]
令 \(E,\Gamma,Y,\pi\) 如上。则：

#### (a) 轨道双射

映射
\[
\Phi:H\backslash W\longrightarrow \Gamma\backslash Y,
\qquad
Hw\longmapsto \Gamma(Uw)
\tag{2.1}
\]
是自然双射；其逆映射由
\[
\Psi:\Gamma(Uw)\longmapsto Hw
\tag{2.2}
\]
给出。更强地，对每个 \(w\in W\)，
\[
\pi^{-1}\bigl(\Gamma\pi(w)\bigr)=Hw.
\tag{2.3}
\]

#### (b) compatible lift

若 \(e\in E\) 满足
\[
\forall y\in Y,
\qquad ey\in\Gamma y,
\tag{2.4}
\]
则对 \(e\) 的任意 lift \(k\in K\)，
\[
\forall w\in W,
\qquad kw\in Hw.
\tag{2.5}
\]
换言之，
\[
q^{-1}\!\left(\operatorname{Cl}^{E}_{Y}(\Gamma)\right)
=
\operatorname{Cl}^{K}_{W}(H),
\tag{2.6}
\]
其中 \(q:K\to K/U\) 是商映射。等价地，
\[
\operatorname{Cl}^{E}_{Y}(\Gamma)
=
\operatorname{Cl}^{K}_{W}(H)/U.
\tag{2.7}
\]

#### (c) orbit-reflection

若
\[
\operatorname{Cl}^{K}_{W}(H)=H,
\tag{2.8}
\]
则
\[
\operatorname{Cl}^{E}_{Y}(\Gamma)=\Gamma.
\tag{2.9}
\]
特别地，任何逐个保持 \(\Gamma\)-轨道的 \(e\in E\) 都属于 \(\Gamma\)；其任意 lift 都属于 \(H\)。

#### (d) exact selector 的拉回

对任意 \(R\subseteq Y\)，
\[
\operatorname{Stab}_{K}\bigl(\pi^{-1}(R)\bigr)
=q^{-1}\bigl(\operatorname{Stab}_{E}(R)\bigr).
\tag{2.10}
\]
因而若 \(R\) 是 \(\Gamma\)-不变且
\[
\operatorname{Stab}_{E}(R)=\Gamma,
\tag{2.11}
\]
则 \(\pi^{-1}(R)\) 是 \(H\)-轨道并，且
\[
\operatorname{Stab}_{K}\bigl(\pi^{-1}(R)\bigr)=q^{-1}(\Gamma)=H.
\tag{2.12}
\]

### 证明

先证 (2.3)。对 \(x\in W\)，
\[
\begin{aligned}
\pi(x)\in\Gamma\pi(w)
&\iff Ux=(hU)(Uw)\quad\text{对某个 }h\in H\\
&\iff Ux=U(hw)\\
&\iff x=u(hw)\quad\text{对某个 }u\in U\\
&\iff x\in Hw.
\end{aligned}
\tag{2.13}
\]
最后一步使用 \(U\le H\)。故 (2.3) 成立，并立即给出 (2.1)--(2.2) 的良定义、单射与满射。

现在设 \(e=q(k)\) 满足 (2.4)。任取 \(w\in W\)。由商作用的定义，
\[
\pi(kw)=e\pi(w)\in\Gamma\pi(w).
\]
再用 (2.3) 得
\[
kw\in\pi^{-1}(\Gamma\pi(w))=Hw.
\]
所以 \(k\in\operatorname{Cl}^{K}_{W}(H)\)。这对任意 lift 成立；事实上两个 lift 相差 \(U\le H\)，故“某个 lift compatible”与“每个 lift compatible”在这里完全等价。

反过来，若 \(k\in\operatorname{Cl}^{K}_{W}(H)\)，则 \(kw\in Hw\) 对所有 \(w\) 成立，下降到 \(Y\) 即得
\[
q(k)\pi(w)=\pi(kw)\in\Gamma\pi(w).
\]
由于 \(\pi\) 满射，\(q(k)\in\operatorname{Cl}^{E}_{Y}(\Gamma)\)。这证明 (2.6)，再因 \(U\le H\le\operatorname{Cl}^{K}_{W}(H)\)，得到 (2.7)。令右端 closure 等于 \(H\)，即得 (2.9)。

最后，\(k\pi^{-1}(R)=\pi^{-1}(q(k)R)\)。因此 \(k\) 稳定 \(\pi^{-1}(R)\) 当且仅当 \(q(k)\) 稳定 \(R\)，证明 (2.10)。若 (2.11) 成立，则
\[
q^{-1}(\Gamma)=q^{-1}(H/U)=H,
\]
从而得到 (2.12)。证毕。\(\square\)

---

## 3. 为什么“full quotient carrier”是精确而非装饰性的条件

主定理使用的是
\[
Y=U\backslash W,
\]
不是从中任取的一个局部 fibre、一个 marker sector 或一个方便的 transitive component。等式 (2.3) 的内容是：**一个完整 \(H\)-轨道恰是一个完整 \(\Gamma\)-轨道的全部 fibres 的并**。若删掉 carrier 的一部分，最多得到轨道关系的单向影子，不能再从局部 orbit-preservation 反射回完整 \(H\)-orbit preservation。

### 反例 3.1（单 sector restriction 不反射 closure）

令 \(K=C_2=\langle t\rangle\)、\(H=U=1\)，并令
\[
W=W_0\sqcup W_1,
\qquad
W_0=\{a\},
\quad
W_1=\{b,c\}.
\]
令 \(t\) 固定 \(a\)，交换 \(b,c\)。在完整 \(W\) 上，\(H\)-轨道都是 singleton，故
\[
\operatorname{Cl}^{K}_{W}(H)=1=H.
\]
但若 restriction 节点只保留 sector \(W_0\)，则 \(t\) 在该 sector 上恒等，因而逐个保持所有受限 \(H\)-轨道，尽管 \(t\notin H\)。所以
\[
\operatorname{Cl}^{K}_{W_0}(H)=K>H.
\]
这说明 global orbit-closedness 不会自动下降到单 sector。

### RPP restriction 规则

若 actual one-marker carrier 有内在分解
\[
W=\bigsqcup_{s\in\mathcal S}W_s,
\tag{3.1}
\]
例如 marker 所在 point-orbit/block、pointed/binary endpoint type、occupancy/profile 所给的 intrinsic sectors，则合法 quotient carrier 始终是
\[
Y=U\backslash W.
\tag{3.2}
\]
若每个 \(W_s\) 都是 \(U\)-不变的，才可进一步写成
\[
Y=\bigsqcup_{s\in\mathcal S}U\backslash W_s.
\tag{3.3}
\]
若 \(U\) 会置换 sectors，则先把 \(\mathcal S\) 分成 \(U\)-轨道 \(\mathcal O\)，并使用 \(U\)-饱和块
\[
W_{\mathcal O}=\bigsqcup_{s\in\mathcal O}W_s,
\qquad
Y=\bigsqcup_{\mathcal O\in U\backslash\mathcal S}U\backslash W_{\mathcal O}.
\tag{3.4}
\]
因此任何情形都必须保留完整 sector family；不能把一个未饱和的 sector 形式地取商。

必须遵守：

1. **保留全部 intrinsic sectors。** terminal 可分 component 运算，但 closure 判定必须在它们的完整不交并上进行；
2. **禁止只取单 sector 推 orbit-reflection。** 单 sector 可用于寻找候选 selector，却不能单独证明 quotient target orbit-closed；
3. **若 ambient 会移动 sectors，单 sector 甚至不是 \(E\)-set。** 若改取该 sector 的 setwise stabilizer，就已经更换 ambient，必须对新 ambient 重新应用定理，而不能沿用原 global 结论；
4. **可删除的 sector 必须有独立等价性证明。** 只有证明被删除部分对每个 outsider 都是冗余检测、或有一个 \(E\)-等变 retract/decoder 保持全部轨道闭包时才能缩减；“此 terminal 只使用一个 sector”不是这种证明。

---

## 4. core 与 nonnormal induced-coset 节点

### 推论 4.1（core fidelity）

对任意 \(H\le K\)，取
\[
U=\operatorname{core}_{K}(H)=\bigcap_{k\in K}kHk^{-1}.
\]
则 \(U\trianglelefteq K\) 且 \(U\le H\)。因此主定理无条件适用：
\[
E=K/U,
\qquad
\Gamma=H/U.
\]
这正是 nonnormal strict pair \(H<K\) 的正确 quotient；禁止把非正规 \(H\) 形式地写成 \(K/H\) 作为群。若 \(H\) 在完整 \(W\) 上 orbit-closed，则 \(H/U\) 在完整 \(U\backslash W\) 上 orbit-closed。

这直接覆盖 exceptional \(S_5<S_6\) 一类 core-free endpoint：此时 \(U=1\)，有效群仍是整个 \(S_6\)，而不是由指数六虚构的 quotient。

### 推论 4.2（transitive induced-coset components）

设完整 \(K\)-carrier 分解为 transitive components
\[
W=\bigsqcup_{i\in I}K/L_i.
\tag{4.1}
\]
则
\[
U\backslash(K/L_i)
\cong
E/\overline L_i,
\qquad
\overline L_i=UL_i/U\le E,
\tag{4.2}
\]
其显式同构为
\[
U(kL_i)\longmapsto(kU)\overline L_i.
\tag{4.3}
\]
所以 full quotient carrier 是
\[
Y\cong\bigsqcup_{i\in I}E/\overline L_i.
\tag{4.4}
\]
在每个 component 上，\(H\)-轨道与 \(\Gamma\)-轨道仍由定理 2.1 双向对应；所有 components 合并后，compatible-lift 与 orbit-reflection 同时成立。

因此 affine induced bundle、nonnormal endpoint coset、left/right stabilizer与 double-coset packet 不需要另立 lift 公理：只要它们确实来自 actual \(W\) 的完整 \(U\)-轨道商，(4.2)--(4.4) 自动给 fidelity。抽象 coset bank 若未证明与这个 actual full quotient carrier 等变同构，则仍不能代替它。

### 推论 4.3（double-coset 读法）

在 component \(K/L\) 上，\(H\)-轨道由双陪集
\[
H\backslash K/L
\]
标记；商后 \(\Gamma\)-轨道由
\[
\Gamma\backslash E/(UL/U)
\]
标记。主定理给出自然双射
\[
H\backslash K/L
\cong
(H/U)\backslash(K/U)/(UL/U).
\tag{4.5}
\]
故 quotient packet 上保持每个实际 double-coset orbit 的元素，其每个 lift 都保持原 component 的完整 \(H\)-orbit；不需要选择逐 fibre correction，更不存在
\(\forall i\exists k_i\) 到 \(\exists k\forall i\) 的量词交换，因为一开始考察的就是同一个 \(e\) 及其同一个 lift \(k\) 在完整不交并上的作用。

---

## 5. nested ambient 与多层 lower kernels

### 定理 5.1（nested fidelity）

设
\[
H\le K_0\le K_1\le\cdots\le K_m\le S
\tag{5.1}
\]
均作用于同一个完整 carrier \(W\)，并假设
\[
\operatorname{Cl}^{S}_{W}(H)=H.
\tag{5.2}
\]
对每个 \(j\)，任取
\[
U_j\trianglelefteq K_j,
\qquad U_j\le H,
\tag{5.3}
\]
并置
\[
E_j=K_j/U_j,
\quad
\Gamma_j=H/U_j,
\quad
Y_j=U_j\backslash W.
\tag{5.4}
\]
则对每个 \(j\)：

1. \(H\backslash W\cong\Gamma_j\backslash Y_j\)；
2. \(q_j^{-1}(\operatorname{Cl}^{E_j}_{Y_j}(\Gamma_j))
   =\operatorname{Cl}^{K_j}_{W}(H)=H\)；
3. \(\operatorname{Cl}^{E_j}_{Y_j}(\Gamma_j)=\Gamma_j\)；
4. 每个 quotient exact selector 都可拉回为一个在 \(K_j\) 中稳定子恰为 \(H\) 的 lower-kernel-saturated selector。

### 证明

由 (5.2)，
\[
\operatorname{Cl}^{K_j}_{W}(H)
=K_j\cap\operatorname{Cl}^{S}_{W}(H)=H.
\]
逐个 \(j\) 应用定理 2.1 即得。\(\square\)

### 推论 5.2（同一 ambient 中的 quotient tower）

若
\[
U_0\le U_1\le\cdots\le U_r\le H,
\qquad U_i\trianglelefteq K,
\tag{5.5}
\]
则有自然满射
\[
W\to U_0\backslash W\to U_1\backslash W\to\cdots\to U_r\backslash W,
\tag{5.6}
\]
且每一层的轨道双射与 lift 关系可复合。对 \(i<j\)，
\[
(H/U_i)\backslash(U_i\backslash W)
\cong
(H/U_j)\backslash(U_j\backslash W)
\cong H\backslash W.
\tag{5.7}
\]
因此逐 chief layer商去 lower kernels 不会丢失目标轨道信息。若后一层使用 replacement，它必须在对应的完整 \(U_j\backslash W\) 上重算；若使用 patch，则仍需原有 nested-fixed-direction 条件来防止 selector 的 XOR 恢复旧 ghost。本文的 fidelity 引理关闭的是 quotient orbit-closedness 与 compatible lift，不替代 arbitrary-offset noncover 本身。

---

## 6. RPP dispatcher 的统一重写

所有 quotient 节点可按下面同一个模板处理。

### Q0：冻结 actual ambient 与完整 carrier

取当前 relative ambient \(K\) 和原始完整 actual carrier
\[
W_{\mathrm{full}}
=
\bigsqcup_{s\in\mathcal S}W_s,
\tag{6.1}
\]
其中 \(\mathcal S\) 含该节点全部 intrinsic sectors；不得预先只留一个 marker sector、一个 endpoint type或一个 transitive component。

### Q1：选择真实 lower kernel

取
\[
U\trianglelefteq K,
\qquad U\le H.
\tag{6.2}
\]
它可以是：

- \(\operatorname{core}_K(H)\)；
- 已冻结的 local/Goursat lower kernel；
- target 与 abelian chief layer 的交；
- Scott/semisimple 层中已商去的 normal target kernel；
- nested ambient 当前 step 的 kernel。

若候选 \(U\) 不正规于当前 \(K\)，则 \(K/U\) 不是群，不能进入此 quotient 节点；必须先取 core，或改写为 induced-coset/groupoid 节点。

### Q2：形成 full quotient carrier

置
\[
E=K/U,
\quad
\Gamma=H/U,
\quad
Y_{\mathrm{full}}=U\backslash W_{\mathrm{full}}.
\tag{6.3}
\]
可把 \(Y_{\mathrm{full}}\) 展开成所有实际 induced coset components
\[
\bigsqcup_{s,a}E/L_{s,a},
\tag{6.4}
\]
供 terminal 使用，但 (6.4) 必须等变覆盖 (6.3) 的全部 components。

### Q3：自动下降 orbit-closedness

由 global 假设
\[
\operatorname{Cl}^{S}_{W_{\mathrm{full}}}(H)=H
\]
及 \(H\le K\le S\)，定理 2.1 给
\[
\operatorname{Cl}^{E}_{Y_{\mathrm{full}}}(\Gamma)=\Gamma.
\tag{6.5}
\]
无需再把“任意 quotient orbit-preserver 有 compatible lift”列作额外假设；任意 lift 自动 compatible。

### Q4：调用相应 terminal

- abelian chief layer：在 full \(Y_{\mathrm{full}}\) 上调用 finite-abelian affine-complement/fibre-cut；
- core-free nonnormal endpoint：在 full induced-coset carrier 上调用 finite terminal；
- Scott/Goursat quotient：在所有 top-conjugate、twisted、multiport components 的完整不交并上调用 relative terminal；
- top/local quotient：在完整 intrinsic-sector family 上递归。

terminal 的输入假设“\(\Gamma\) orbit-closed”由 (6.5) 自动满足。

### Q5：拉回与 exactness

若 terminal 给出
\[
R\subseteq Y_{\mathrm{full}},
\qquad
\operatorname{Stab}_E(R)=\Gamma,
\tag{6.6}
\]
则
\[
\widetilde R=\pi^{-1}(R)\subseteq W_{\mathrm{full}}
\tag{6.7}
\]
是 lower-kernel-saturated 的 \(H\)-orbit union，并且
\[
\operatorname{Stab}_K(\widetilde R)=H.
\tag{6.8}
\]
这同时给出 quotient-to-global selector reflection。

### Q6：进入外一层

若 \(K<S\)，则 (6.8) 只是当前 ambient exactness。继续外层时使用：

- same-carrier replacement；或
- \(K\)-fixed arbitrary-offset patch；或
- 已证明的 outer/header recovery。

每个新 quotient node再次使用 Q0--Q5。compatible-lift 不再是残差，但 outer ambient recovery 的 noncover/dispatcher 穷尽性仍必须由相应 W-NEST 定理承担。

---

## 7. 节点覆盖表

| RPP 节点 | \(U\) 的合法选择 | full quotient carrier | fidelity 结论 |
|---|---|---|---|
| normal \(C_2/C_3\) chief layer | target lower kernel / 已冻结 kernel | 全部 actual induced fibres 的 \(U\)-轨道不交并 | affine target \(\Gamma\) 自动 orbit-closed；任意 quotient preserver 的任意 lift保持完整 \(H\)-轨道 |
| nonnormal \(K_0<C\) endpoint | \(\operatorname{core}_C(K_0)\) | full core quotient 上全部 coset components | 禁止 \(C/K_0\)；在 \(C/U\) 上 faithful reflection |
| Goursat common quotient | 当前 fibre product 的共同 normal lower kernel | 左右 aggregate 的全部 actual compatible components | 一个 \(e\) 的同一个 lift同步保持所有 components；无需逐端选择 lift |
| Scott / twisted diagonal | 已冻结 semisimple normal kernel | 所有 strips、twists、copy/top-conjugate sectors 的不交并 | full-carrier terminal可用；单 strip/单 sector不足 |
| intransitive marker restriction | 当前 ambient 正规且包含于 \(H\) 的 kernel | 所有 marker allocations / pointed-binary intrinsic sectors | 必须保留 full disjoint union；单 marker sector不继承 closure |
| nested ambient step | \(U_j\trianglelefteq K_j\), \(U_j\le H\) | \(U_j\backslash W_{\rm full}\) | 每层 orbit-reflection自动成立，selector exactness可拉回到 \(K_j\) |

---

## 8. 量词审计与禁止跳步

本定理精确关闭以下两个量词缺口：

\[
\begin{aligned}
&e\text{ 在 full }Y\text{ 上逐个保持所有 }\Gamma\text{-orbits}\\
&\qquad\Longrightarrow
\text{任意 lift }k\text{ 在 full }W\text{ 上逐个保持所有 }H\text{-orbits},
\end{aligned}
\tag{8.1}
\]
以及
\[
H\text{ global orbit-closed}
\Longrightarrow
\Gamma\text{ full-quotient orbit-closed}.
\tag{8.2}
\]

但不得把它误用成下列过强说法：

1. **局部 carrier 不够。** 在一个 sector 上保持轨道不推出在 full quotient carrier 上保持轨道；
2. **formal quotient 不够。** 若 \(U\not\trianglelefteq K\) 或 \(U\nleq H\)，主定理不适用；
3. **abstract packet 不够。** terminal 的抽象 coset set必须先证明与 actual \(U\backslash W\) 的完整 component family 等变一致；
4. **当前 ambient exact 不等于 full ambient exact。** \(\operatorname{Stab}_K=H\) 后仍可能有 \(S\setminus K\) outsiders；
5. **fidelity 不制造 terminal。** 它把 global closure忠实传给 quotient，但不自行证明 S5/S6、Scott、affine fibre-cut 或 W-NEST terminal 的 selector存在；
6. **fidelity 不替代 protected composition。** 多层 selector作 XOR 时仍需 fixed-direction patch、disjoint intrinsic profile或 same-carrier replacement。

---

## 9. 对首残差的判决

此前装配审计把下列条件留作开放接口：

> “任何逐个保持 quotient \(\Gamma\)-orbits 的 \(e\in E\)，是否存在（或任取）lift \(k\in K\) 逐个保持原完整 \(H\)-orbits？”

定理 2.1 给出更强的恒等式
\[
q^{-1}\!\left(\operatorname{Cl}^{E}_{U\backslash W}(H/U)\right)
=
\operatorname{Cl}^{K}_{W}(H),
\tag{9.1}
\]
所以答案是肯定的，而且不需选择特殊 lift。global \(W\)-closedness立即反射为 full quotient orbit-closedness。

因此可正式记：

```text
GLOBAL-TO-QUOTIENT compatible lift       CLOSED
GLOBAL-TO-QUOTIENT orbit reflection      CLOSED
CORE / NONNORMAL induced-coset fidelity  CLOSED
NESTED lower-kernel quotient fidelity    CLOSED
SINGLE-SECTOR restriction shortcut       FORBIDDEN
FULL intrinsic-sector disjoint union     REQUIRED
```

这关闭的是 RPP **所有合法 quotient 节点共同的 compatible-lift/orbit-reflection 首残差**。其后若仍有开放项，只能来自：

- dispatcher 是否真的把每个 actual first-change constructor 路由到某个合法 quotient/terminal；
- Scott/S5/S6 等 terminal 自身是否覆盖全部 actual multiport packets；
- full ambient outer/header 的 arbitrary-offset recovery；
- 多层 selector 的 protected composition。

这些是 terminal 覆盖或 W-NEST 问题，不再是 global-to-quotient fidelity 问题。

---

## 10. 有限穷举 sanity check（非证明依赖）

另以直接 permutation enumeration 对自然作用 \(S_n\curvearrowright\{1,\dots,n\}\) 的 \(n\le4\) 全部 subgroup triples
\[
U\trianglelefteq K,\qquad U\le H\le K
\]
核验了：轨道拉回等式、closure image 等式，以及所有 \(R\subseteq U\backslash W\) 的 stabilizer pullback 等式。实际输出为：

```text
n=1: subgroups=1 valid_triples=1 selector_subsets_checked=2 PASS
n=2: subgroups=2 valid_triples=4 selector_subsets_checked=14 PASS
n=3: subgroups=6 valid_triples=22 selector_subsets_checked=140 PASS
n=4: subgroups=30 valid_triples=260 selector_subsets_checked=2850 PASS
GLOBAL_TO_QUOTIENT_FINITE_SANITY_PASS
```

该穷举只作实现级 sanity check；一般定理由第 2 节的等式证明完成。

---

## 11. 可直接引用的统一引理

> **GLOBAL-TO-QUOTIENT-FIDELITY（引用版）。** 设有限群 \(K\curvearrowright W\)，\(U\trianglelefteq K\) 且 \(U\le H\le K\)。令 \(E=K/U\)、\(\Gamma=H/U\)、\(Y=U\backslash W\)。则自然映射给出 \(H\backslash W\cong\Gamma\backslash Y\)，并且
> \[
> q^{-1}(\operatorname{Cl}^{E}_{Y}(\Gamma))
> =\operatorname{Cl}^{K}_{W}(H).
> \]
> 因而若 \(H\) 在完整 \(W\)-carrier 上相对于 \(K\) orbit-closed，则 \(\Gamma\) 在完整 quotient carrier \(Y\) 上 orbit-closed；任何逐个保持 \(\Gamma\)-轨道的 quotient 元素的任意 lift 都逐个保持完整 \(H\)-轨道，并因此属于 \(H\)。此外
> \[
> \operatorname{Stab}_K(\pi^{-1}R)
> =q^{-1}(\operatorname{Stab}_E(R)),
> \]
> 所以 quotient exact selector 精确拉回。该结论适用于 core、actual induced-coset 与 nested lower-kernel quotients；restriction 节点必须使用所有 intrinsic sectors 的完整不交并，不能以单 sector 代替 full quotient carrier。