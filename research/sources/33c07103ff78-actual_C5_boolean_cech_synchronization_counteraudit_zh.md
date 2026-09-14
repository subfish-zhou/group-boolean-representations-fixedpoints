# actual orbit Čech 同步不能排除唯一 `C5` component：`q=5` 反审计

## 0. 裁决

拟议推理

\[
\text{每个 proper Boolean profile 的 }G\text{-orbit 被 }F/G\text{逐点固定}
\Longrightarrow
\text{在 }S^3\text{ nerve 上同步出一个共同 rotation lift}
\]

是假的。反例甚至可完全建立在 actual strict-`W` profiles 与 actual stabilizer lifts 上：所有 edge transitions 都由真实群元素给出，所有 triangle curvature 都严格为零，常系数 `G`-值 nonabelian Čech `1`-cocycle（本例 `G` 恰为 abelian 特例）确实是 coboundary；但没有任何一个 lift 能同时固定全部 profiles。

失败原因不是 `S^3` 的基本群，而是允许的 gauge 必须落在随 face 改变的实际 stabilizer `G_{z_S}` 中。普通常系数 `H^1` 忘掉了这个约束。该障碍是 full-support/Helly 型顶维相交障碍，不是 edge holonomy。

因此这条 Čech 路线**不能无条件关闭** normal hidden-`C5` residual。下面模型反驳的是同步接口，不是整个 strict-`W(M)` 上 isolated endpoint 的最终反例；模型在一个 `F`-不变 strict-`W` sector 中精确实现唯一 natural-five，而完整 `W(M)` 仍可能有其它可见 sectors。

---

## 1. actual permutation-group 模型

取五个互不相交的五点块

\[
B_i=\{i\}\times\mathbf F_5\qquad(0\le i<5)
\]

及一个固定 marker `m`，令

\[
M=\bigsqcup_{i=0}^4B_i\sqcup\{m\}.
\]

写 `V=F_5^5`。令 `V` 在每块逐坐标平移，令 `\iota` 在全部块同时取负并固定 `m`：

\[
F=V\rtimes\langle\iota\rangle,
\qquad
\iota v\iota^{-1}=-v.
\]

令

\[
G=\{v=(v_0,\ldots,v_4)\in V:\sum_i v_i=0\}.
\]

则 `G◁F`，且

\[
\pi:F\twoheadrightarrow D_{10},
\qquad
\pi(v,\epsilon)=\left(\sum_i v_i,\epsilon\right),
\qquad
F/G\cong F_5\rtimes_{-1}C_2=D_{10}.
\tag{1.1}
\]

### actual strict-`W` sector

对每个非空 `S⊆[5]`，令 `Ω_S` 为所有 pointed transversals

\[
z_{S,x}=\left(\{(i,x_i):i\in S\},m\right),
\qquad x\in F_5^S.
\tag{1.2}
\]

这些都是 literal strict-`W(M)` states：source 非空、proper，且不含 marker。由于 `F` 逐块作用，每个 `Ω_S` 及

\[
\Omega=\bigsqcup_{\varnothing\ne S\subseteq[5]}\Omega_S
\tag{1.3}
\]

都是 `F`-不变 actual sectors；`S` 不是外加颜色，而由 source 所遇到的 ground blocks 内禀恢复。

---

## 2. 该 sector 中恰有一个 nontrivial natural-five component

若 `S⊊[5]`，投影

\[
G\longrightarrow F_5^S
\]

满射：任给 `S` 上的坐标增量，用任一 `j∉S` 的增量补成总和零。因此 `G` 在 `Ω_S` 上传递。于是 `G\backslash\Omega_S` 只有一个点，当然被整个 `F/G` 固定。

若 `S=[5]`，则 `G`-orbits 恰由

\[
\sigma(x)=\sum_{i=0}^4x_i\in F_5
\tag{2.1}
\]

标号。商 rotation 作 `σ↦σ+a`，complement involution `\iota` 作 `σ↦-σ`。所以五个 actual `G`-cells 构成一份 natural `D10` five-set。

故在 `G\backslash\Omega` 上：

- 三十个 proper-face components 全部 `F/G`-fixed；
- full transversal sector 贡献唯一一个 nontrivial component，且它正是 natural five。

这与拟议 Boolean boundary 数据完全一致。

---

## 3. actual stabilizer identity 与逐 face lifts

令 `z_S=z_{S,0}`。一个元素 `(v,\epsilon)∈F` 固定 `z_S` 当且仅当

\[
v_i=0\qquad(i\in S);
\tag{3.1}
\]

`ε` 任意，因为零向量被 inversion 固定。因此由 actual identity

\[
\operatorname{Stab}_{F/G}(Gz_S)=\pi(F_{z_S})
\tag{3.2}
\]

直接得到

\[
\pi(F_{z_S})=
\begin{cases}
D_{10},&S\subsetneq[5],\\
\langle\iota G\rangle\cong C_2,&S=[5].
\end{cases}
\tag{3.3}
\]

特别地，每个 proper face 的 individual fixedness 确实提供 quotient generator `r=(1,0)` 的 actual lift。任选 `j(S)∉S`，取

\[
t_S=e_{j(S)}\in V\le F.
\tag{3.4}
\]

则 `π(t_S)=r` 且 `t_S∈F_{z_S}`。

---

## 4. full `q=5` Boolean flag complex 上 curvature 全零

proper Boolean lattice 的 order complex

\[
\mathcal N_5=\Delta(2^{[5]}\setminus\{\varnothing,[5]\})
\]

同胚于 `S^3`。对 inclusion edge `S⊂T` 定义 actual transition

\[
c_{ST}=t_S^{-1}t_T\in G.
\tag{4.1}
\]

它不仅是抽象 quotient label：`t_S,t_T` 都固定较小 profile `z_S`，故

\[
c_{ST}\in G_{z_S}.
\tag{4.2}
\]

对每条 chain `S⊂T⊂U`，严格有

\[
c_{ST}c_{TU}=t_S^{-1}t_U=c_{SU}.
\tag{4.3}
\]

所以每个 triangle 的 curvature 都是单位元。该 cocycle 甚至不需要使用 `π_1(S^3)=0` 才看出 flat；它由选择的 `t_S` 自动 telescope。若只在常系数群 `G` 中计算，它当然是 coboundary：固定一个 base lift `t_*`，令

\[
b_S=t_*^{-1}t_S\in G,
\qquad c_{ST}=b_S^{-1}b_T.
\tag{4.4}
\]

这正说明单连通性在这里没有增加所需的 transporter 信息。

---

## 5. 为什么 coboundary 不给共同 transporter

若存在一个共同 rotation lift `t=(v,\epsilon)` 同时固定全部 proper `z_S`，仅看五个 singleton faces `S={i}`，(3.1) 已迫使

\[
v_0=v_1=\cdots=v_4=0.
\]

于是 `π(t)` 的 rotation coordinate 为零，不能等于 `r=(1,0)`。事实上

\[
\pi\left(\bigcap_{\varnothing\ne S\subsetneq[5]}F_{z_S}\right)
=\{(0,0),(0,1)\}=C_2.
\tag{5.1}
\]

(4.4) 的 gauges `b_S` 虽属于 global kernel `G`，一般却不属于 local stabilizer `G_{z_S}`。用它把所有 `t_S` 改成同一个 `t_*` 后，新的 lift 不再固定 `z_S`。因此合法 gauge 对象不是常 sheaf `G`，而是 face-dependent stabilizer system

\[
S\longmapsto G_{z_S},
\tag{5.2}
\]

且 inclusion 下并不存在把普通 `G`-coboundary自动提升为 stabilizer-preserving coboundary的定理。

同样，“若不 flat 则产生另一 component”的二分也失效：本例 curvature 已全零，而把所有五个坐标同时加入后，stabilizer image 从 `D10` 降到 `C2`，产生的正是那一个 distinguished natural-five component，并非第二份 component。

---

## 6. 正确的剩余接口

actual-orbit Čech 思路若要继续，至少必须新增一个比 `S^3` 单连通性强得多的定理：

> 对 strict-`W` 中的 face-dependent acceptance cosets
> \[
> A_S(r)=F_{z_S}\cap\pi^{-1}(r),
> \]
> 由所有 proper-face fixedness、actual incidence 与 endpoint isolation 推出
> \[
> \bigcap_S A_S(r)\ne\varnothing,
> \]
> 或推出另一个与 full transversal component 内禀分离的 proper-stabilizer state。

本模型给

\[
A_S(r)\ne\varnothing\quad\text{对每个 proper }S,
\qquad
\bigcap_SA_S(r)=\varnothing,
\tag{6.1}
\]

且所有 edge/triangle transport均 flat。因此该新结论不能来自普通 nonabelian `H^1`；它必须使用额外的 full-carrier rank/profile、第二 namespace、或某种真实 Helly/replication 结构。

最终状态：

\[
\boxed{\text{actual orbit Čech flatness 不同步共同 rotation lift；唯一 }C_5\text{ residual 未由此排除。}}
\]

---

## 7. 机械回放

```bash
python3 /home/azureuser/verify_actual_C5_boolean_cech_countermodel.py
```

当前实测输出：

```text
ACTUAL_C5_BOOLEAN_CECH_COUNTERMODEL_PASS
F_order=6250, G_order=625, quotient_order=10
proper_face_vertices=30, nerve_edges=150, nerve_triangles=240
proper_G_components=30, full_G_components=5
common_stabilizer_image=[(0,0),(0,1)]
FLAT_COCYCLE_BUT_NO_SYNCHRONIZED_ROTATION_LIFT_PASS
```
