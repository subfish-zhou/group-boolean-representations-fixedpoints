# `Cl_map` / reduced-list 之后的 Q2fpf 全局证明树重算

日期：2026-08-19

## 0. 总裁决：general `00` 不应被 binary strict-`W` selector 阻塞

设有限非空底集为 `M`，`X=2^M`，`G≤S_M`，并假设 `G` 已有一张 exact Boolean self-map `f:X→X`：

\[
\operatorname{Sym}(f)=G.
\]

令

\[
F=\operatorname{fullyFixed}(G)
 =\{x\in X:\forall g\in G, x^g=x\},
\qquad
U=\operatorname{Fix}^{pt}_{S_M}(F).
\]

本轮重算的核心结论是：

\[
\boxed{
\text{general `00` 的最短充分主线是}
\quad
\text{one-avoiding `OutsideExactIn`}
\Longrightarrow
\text{ReverseTail}
\Longrightarrow
`00`,
}
\]

而不是

\[
\operatorname{Cl}_{map}(G)=G
\stackrel{?}{\Longrightarrow}
\exists Z\subseteq W(M),\ \operatorname{Stab}_{S_M}(Z)=G.
\]

后者要求把 strict-pointed 全轨道信息压成一个 ambient binary orbit union，是一个独立而更强的 regular-subset/noncover 命题。它若成立当然足以直接给 `00`，但**不是 ReverseTail 主线的必要 producer 前件**，因此不得再把它放在 general `00` 的唯一入口上。

当前准确状态为：

1. **无条件闭合：** exact map 自动给 `OutsideExactIn`；ReverseTail + XOR compiler 已闭；`Cl_map=Cl_W` 的闭包恒等式已闭；每个指定 outsider / minimal overgroup 都有局部 reduced-list escape；Venn、source complement、full Johnson、normal quotient、Goursat 等各自的精确条件式接口已闭。
2. **仍开放：** 从任意 exact map 同时选出一个 one-avoiding outside reduced selector；等价地，证明 actual reduced-list product 不被全部 minimal-overgroup bad sets 覆盖，或用 packing/exchange 工具构造这样一个 selector。
3. **过强且独立开放：** `Cl_map(G)=G ⇒` ambient binary strict-`W` selector。degree `≤12` census 支持它，但没有 degree-free theorem，也没有 actual strict-`W` 反例。
4. **因此：** unrestricted `00` 仍是 **OPEN**，但其 sharp 首残差是 reduced-list common assignment / actual packing，不是 binary strict-`W` compression；`10` 只继承 `00`，没有独立群论残差。

---

## 1. 三个层次必须分开

### 1.1 真正目标：一张 exact FPF map

`00` 要求存在 `p:X→X` 使

\[
\operatorname{Sym}(p)=G,
\qquad
\forall x\in X, p(x)\ne x.
\tag{1.1}
\]

### 1.2 ReverseTail 所需的充分 producer

定义 `OutsideExactIn(G,F,o)` 为：

\[
\operatorname{IsGMap}(G,o)
\]

且

\[
\forall \sigma\in S_M,
\Bigl[
(\forall x\in F, x^\sigma=x)
\land \sigma\notin G
\Bigr]
\Longrightarrow
\exists x\in X:
\begin{cases}
x\notin F,\\
x^\sigma\notin F,\\
o(x^\sigma)\ne o(x)^\sigma.
\end{cases}
\tag{1.2}
\]

ReverseTail 还只要求 outside one-avoidance：

\[
\forall x\notin F, o(x)\ne\mathbf1.
\tag{1.3}
\]

这是一个 **relative-`U` exact outside graph**；它不要求 `o` 单独在 ambient `S_M` 中 exact，也不要求从 `o` 恢复全部 pointed-orbit colouring。

### 1.3 Binary strict-`W` selector

令

\[
W(M)=\{(A,p):\varnothing\ne A\subsetneq M, p\notin A\}.
\]

binary selector 命题要求

\[
\exists Z\subseteq W(M),
\qquad Z^G=Z,
\qquad \operatorname{Stab}_{S_M}(Z)=G.
\tag{1.4}
\]

它把所有 local outputs 压成每个 strict-`W` orbit 的一个 bit。式 (1.4) 可经 complement-minus 直接编译成 exact FPF map，但它比 (1.2)–(1.3) 强：reduced-list selector允许每个 actual source orbit从通常远大于二元的 fixed-output list 中选值，且只需在 `U` 内 exact。

因此逻辑关系应写为

\[
\boxed{
\text{binary strict-`W` selector}
\Longrightarrow `00`,
}
\tag{1.5}
\]

以及

\[
\boxed{
\text{one-avoiding `OutsideExactIn`}
\Longrightarrow `00`,
}
\tag{1.6}
\]

但当前既没有证明 `(1.6)` 的 producer 必经 `(1.4)`，也没有理由要求它这样做。

---

## 2. 无条件闭合的主干桥：exact map 已免费给 outside exactness

### 2.1 `f(F)⊆F`

若 `x∈F` 且 `g∈G`，由 `f` 的 `G`-等变性，

\[
f(x)^g=f(x^g)=f(x),
\]

故 `f(x)∈F`。

### 2.2 automatic `OutsideExactIn`

取任意

\[
\sigma\in U\setminus G.
\]

因为 `Sym(f)=G`，存在 `x∈X` 使

\[
f(x^\sigma)\ne f(x)^\sigma.
\tag{2.1}
\]

该 witness 不可能在 `F`：若 `x∈F`，则 `x^\sigma=x`，又 `f(x)∈F` 且 `σ` 逐点固定 `F`，所以两边都等于 `f(x)`。此外 `σ` 逐点固定 `F`，故它也 setwise 保持 `F`；于是 `x∉F` 自动推出 `x^σ∉F`。因此

\[
\boxed{\operatorname{Sym}(f)=G
\Longrightarrow
\operatorname{OutsideExactIn}(G,F,f).}
\tag{2.2}
\]

这一步完全无条件。producer 的新任务只有：把 outside 的 `one` outputs 改掉，同时不丢失 relative exactness。不得再额外要求“先生产 outside-exact header”。

---

## 3. ReverseTail 充分路线：精确量词与闭合状态

因 `M` 非空，`\mathbf0≠\mathbf1`，且二者都在 `F`，所以 `|F|≥2`。在 `F` 上可取 rigid reverse tail `h`，满足：

\[
h(F)\subseteq F,
\qquad
\forall x, h(x)\ne\mathbf1,
\tag{3.1}
\]

从 `one` 出发的 forward orbit覆盖 `F`，并且任何 setwise 保持 `F` 且在 `F` 上与 `h` commute 的 ground permutation都逐点固定 `F`。

给定满足 (1.2)–(1.3) 的 `o`，令

\[
b(x)=
\begin{cases}
h(x),&x∈F,\\o(x),&x∉F.
\end{cases}
\]

已闭的 reverse-tail splice theorem 给

\[
\operatorname{Sym}(b)=G,
\qquad
\forall x, b(x)\ne\mathbf1.
\tag{3.2}
\]

再作 XOR twist

\[
p(x)=x^c\triangle b(x).
\]

则

\[
\operatorname{Sym}(p)=\operatorname{Sym}(b)=G,
\qquad
p(x)=x\iff b(x)=\mathbf1,
\]

故 `p` 满足 (1.1)。于是有已闭条件定理

\[
\boxed{
\begin{aligned}
&\exists o:X→X,
\quad OutsideExactIn(G,F,o),\\
&\qquad\forall x∉F, o(x)≠\mathbf1
\end{aligned}
\Longrightarrow
FPFRepresentable(G).
}
\tag{3.3}
\]

**状态：compiler 无条件 CLOSED；前件 producer OPEN。**

---

## 4. 真正的 reduced-list producer

### 4.1 actual local lists

令 outside actual source orbits 为

\[
\mathcal O=G\backslash(X\setminus F).
\]

对每个 `O=Gx` 固定代表 `x_O`，并定义

\[
A_O=\operatorname{Fix}_X(G_{x_O})\setminus\{\mathbf1\}.
\tag{4.1}
\]

每个 list 至少含三个两两不同的 canonical values

\[
\mathbf0, x_O, x_O^c.
\tag{4.2}
\]

选择

\[
a=(a_O)_{O∈\mathcal O}
\in
\mathcal L:=\prod_{O∈\mathcal O}A_O
\tag{4.3}
\]

唯一生成 outside `G`-map

\[
o_a(x_O^g)=a_O^g.
\tag{4.4}
\]

在 `F` 上补任一 `G`-equivariant baseline（例如 `0`）即可视为 total `G`-map。由 (4.1)，outside 自动避开 `one`。

### 4.2 exact common-assignment 判据

对每个 `U` 中的 direct/minimal overgroup

\[
H\gtrdot G
\]

定义 bad set

\[
E_H=
\{a∈\mathcal L:
H≤\operatorname{Stab}_U(\Gamma_{o_a})\}.
\tag{4.5}
\]

任意严格 overgroup of `G` in `U` 都含一个 direct overgroup，因此

\[
\operatorname{Stab}_U(\Gamma_{o_a})=G
\iff
a\notin\bigcup_{H\gtrdot G}E_H.
\tag{4.6}
\]

结合 ReverseTail，general `00` 的 sharp sufficient endpoint 是

\[
\boxed{
\mathcal L\setminus
\bigcup_{H\gtrdot G}E_H
\ne\varnothing.
}
\tag{4.7}
\]

这是实际 list product 上的 noncover，不是 orbit-bit cube 上的 binary noncover。

### 4.3 为什么它弱于 binary strict-`W`

binary strict-`W` 只允许每个 strict-pointed `G`-orbit取 `0/1`，并要求最终对象在整个 `S_M` 中 exact。式 (4.7) 则：

- 每个 source coordinate可从 `A_O` 中选任意 fixed output；
- source orbit本身提供 ownership；
- 只需在 `U=Fix^{pt}(F)` 中 exact，ambient outsiders由 reverse tail 处理；
- 不要求把多值 output family压成一个 uncoloured subset of `W`。

所以 `(4.7)` 是当前应置于 proof tree 主干的 producer；`CRC_W`/strict-`W` selector只能作为独立充分 fallback。

---

## 5. `Cl_map` 的正确位置：必要 obstruction，不是共同 selector producer

定义

\[
\operatorname{Cl}_{map}(G)
=
\bigcap\{\operatorname{Sym}(q):q\text{ 是 }G\text{-map}\}.
\]

已闭恒等式为

\[
\operatorname{Cl}_{map}(G)
=
\operatorname{Cl}_{\mathcal P(M)×M}(G)
=
\operatorname{Cl}_{W}(G).
\tag{5.1}
\]

因此：

\[
BooleanRepresentable(G)
\Longrightarrow
\operatorname{Cl}_{map}(G)=G.
\tag{5.2}
\]

若 `Cl_map(G)>G`，则 `G` 不可 Boolean representable；这是无条件不可表示 certificate。degree 6 class 46 是已知样例。

但 `Cl_map(G)=G` 的量词只是

\[
\forall \sigma∈S_M\setminus G,
\quad
\exists w∈W(M):
\quad w^\sigma\notin Gw.
\tag{5.3}
\]

binary selector要求

\[
\exists Z\subseteq W(M),
\quad
\forall \sigma∈S_M\setminus G,
\quad Z^\sigma\ne Z.
\tag{5.4}
\]

若 `I=G\backslash W(M)`，对 outsider `σ` 令 `L_σ⊊\mathbf F_2^I` 为保持 `σ` 的 equality subspace，则 (5.3) 只说每个 `L_σ` proper，而 (5.4) 要求

\[
\mathbf F_2^I
\setminus
\bigcup_{\sigma∉G}L_\sigma
\ne\varnothing.
\tag{5.5}
\]

proper subspaces可以覆盖 binary cube；natural `S_3` 三点作用给最小抽象例。当前 degree `≤12` 的 actual strict-`W` census中，所有 closed classes都有 exact selector，但这仅是有限证据。

故严格状态为：

\[
\boxed{
Cl_{map}(G)=G
\not\Longrightarrow_{\text{现有证明}}
\text{binary strict-`W` selector};
}
\]

且这个缺口不得反向阻塞 reduced-list 主线。

---

## 6. 一次 outsider / minimal-overgroup repair：已无条件闭合

对任意当前 `a∈\mathcal L` 与任意 `σ∈U\setminus G`，存在只改至多一个 actual source orbit的 `a'∈\mathcal L`，使 `σ` 不稳定 `o_{a'}`。

精确分两种情形。

### 6.1 genuine source splicing

若存在 `O=Gx` 使 `x^σ∉O`，destination row当前值固定为 `o_a(x^σ)`。在 source orbit `O` 上分别试 germs

\[
y\mapsto y,
\qquad
y\mapsto y^c.
\]

它们在 destination所要求的 outputs为 `x^σ` 与 `(x^σ)^c`，二者不同，故至少一个与当前 destination值不符并击破 `σ`。

### 6.2 source-orbit inert outsider

若 `σ` setwise 保持每个 actual `G`-source orbit，则 exact parent `f` 的某个 mismatch位于一个 such orbit `O`。该 orbit上的 `f` 不可能恒输出 `one`，否则 `σ` 在其中不会 mismatch；所以 `f|_O` 是合法 reduced-list germ。把该 orbit改回 `f|_O` 即击破 `σ`。

因此

\[
\forall σ∈U\setminus G,
\forall a∈\mathcal L,
\exists a'∈\mathcal L:
\begin{cases}
d_{orbit}(a,a')≤1,\\
σ\notin Stab_U(\Gamma_{o_{a'}}).
\end{cases}
\tag{6.1}
\]

若 `H=⟨G,σ⟩` 且 `H\gtrdot G`，则进一步

\[
\operatorname{Stab}_H(\Gamma_{o_{a'}})=G.
\tag{6.2}
\]

所以每个 `E_H` 都是 proper，并且从其中每一点都有 one-coordinate escape。

但已证量词是

\[
\forall H\gtrdot G,
\forall a∈E_H,
\exists a'∉E_H,
\tag{6.3}
\]

目标量词是

\[
\exists a∈\mathcal L,
\forall H\gtrdot G,
 a∉E_H.
\tag{6.4}
\]

`(6.3)` 不推出 `(6.4)`。repair可循环、共享同一 source、改写 destination后恢复旧等式，或引入另一个 ambient overgroup。这是当前 reduced-list 主线最纯粹的剩余量词门。

---

## 7. normal / nonnormal 分流后的真实状态

### 7.1 normal direct overgroup：单瓣已闭，共同 assignment 未闭

若

\[
G\trianglelefteq H\gtrdot G,
\]

则 `H/G≅C_p`。由 `Cl_W(G)=G`，该 quotient忠实作用在 strict-`W` 的 `G`-orbit labels上；任一被移动的 label singleton给一个 `H`-relative regular subset，从而该 normal petal 有显式 cut。

更一般地，任意 faithful abelian quotient `H/G` 在其 actual orbit-label action上有 binary regular subset。

这些结论的准确量词仍是

\[
\forall H\text{（normal direct）},
\quad
\exists Z_H:
\operatorname{Stab}_H(Z_H)=G,
\tag{7.1}
\]

不是一个同时对所有 `H` 有效的 `Z` 或 reduced selector。且 relative stabilizer不自动升级为 ambient stabilizer。

**CLOSED：** 每个 normal direct petal内部的 relative cut；faithful abelian quotient。

**OPEN：** 多个 normal/nonnormal petals的 simultaneous selection；一般 imprimitive/intransitive normal `S_3` 的 hidden `A_3` subdirect coupling/OE descent。primitive natural single-copy exceptions不能直接当 full strict-`W` counterexample。

### 7.2 nonnormal direct overgroup：单-orbit splicing repair已闭

对 `H\gtrdot G`，令

\[
N=\operatorname{core}_H(G),
\qquad Q=H/N,
\qquad K=G/N.
\]

则 `Q` 忠实 primitive 作用于 `Q/K`，但 actual selector carrier不是普通陪集 colouring，而是

\[
N\backslash(X\setminus F)
\quad\text{与}\quad
N\backslash((X\setminus F)×X)
\]

上的 owned graph germs。目标 stabilizer是 `K`，不是 `1`。因此 ordinary primitive distinguishing number不能替代 list ownership与 transporter equations。

**CLOSED：** 每个指定 nonnormal minimal overgroup的 actual one-orbit escape；core-free primitive skeleton与 actual quotient label bundle的正确保留。

**OPEN：** family `(E_H)_{H\gtrdot G}` 的 common-assignment noncover，或保证 repair无循环的势能。

### 7.3 partial mixing / Goursat

矩形化 proper-subdirect terminal

\[
P_X×_Q P_Y
\]

的共同 quotient `Q` 已正确识别；rank-one complete release的 exceptional cell分成两个 lower `G`-orbits，任取一个即给 edge-relative strict-`W` cut。三个 aligned Goursat edges可由两个**具名** selectors赋不同两位码。

**CLOSED：** rectangular complete-release rank-one edge；满足 faithful torsor/twisted-matching actualization gates的 diagonal compiler。

**OPEN：** non-thin/non-rectangular actual holonomy是否总在 full carrier产生额外 fusion；两个具名 channels如何在 source不冲突且可内禀解码时压入一张 literal map。局部 fork或 missing-corner不自动给 higher codimension。

---

## 8. complement / Venn / Johnson 之后，packing 真正剩什么

直接证明 (4.7) 不需要先构造 tagged detector。但另一条常用路线从 exact parent `f` 出发，令

\[
S=\{x∉F:f(x)=\mathbf1\},
\]

先重染 `S`，再用 detector恢复 `S`。tagged level有无条件恒等式：若 detector `D(S)` 自然恢复 `S`，则

\[
\operatorname{Stab}_U(\text{recoloured parent},D(S))=G.
\tag{8.1}
\]

困难是把 tagged pair装入**一张** one-avoiding Boolean map。此处各工具的状态如下。

### 8.1 source complement relocation：无条件闭合

\[
(Rq)(x)=q(x^c)
\]

保持 symmetry group与 one-avoidance，并把 payload从 `O` 搬到 `O^c`。它提供 canonical writer edge，但不增加 row alphabet容量；middle self-complement orbit仍需单列。

### 8.2 blockwise four-cell Venn：条件式闭合

在 Young ambient

\[
U=\prod_i Sym(B_i),
\]

ordered pair `(x,y)` 的 blockwise four-cell counts完全分类 `U`-orbits。flips

\[
y\mapsto y\triangle\varepsilon x\triangle\eta x^c
\]

给每个 component至多 `1/2/4` 个安全 signatures，并精确保留 stabilizer cut。source-disjoint jobs若其安全 palettes满足 Hall，可按 intrinsic signatures装入 single map。

但 same profile、equal signature本身既不是成功证书，也不是 obstruction。balanced singleton palette、same actual source、或 palette Hall deficiency仍可能发生；equal-signature aggregate还须直接审计 stabilizer。

### 8.3 full adjacent Johnson：精确 release gate已闭

对 actual component union `C`，完整相邻 rank的 up/down Johnson table可 one-avoiding、自然且无损地恢复 `C`。若覆盖 writer rank后的 rest payload为 `q_rest`，则成功的精确条件是

\[
\boxed{
\operatorname{Stab}_U(q_{rest})
\cap
\operatorname{Stab}_U(C)
=G.
}
\tag{8.2}
\]

当旧 local packet是唯一 load-bearing support时，writer release自动；一般 total parent在每个 rank都可能承重，故不能假设 adjacent rank fresh。

### 8.4 stabilizer-cut exchange：若干分支闭合，非模终端保留

normal residual、modular equal-rank exchange、rank-one residual已有充分定理。一般 exchange failure不能由“同 join、同大小、core-faithful”排除；`S_4` 给 sharp failure。complement可帮助 relocation，但 ambient-natural complement本身不制造新 cut。

### 8.5 sharp packing terminal

经过 four-cell、所有 partial complements 与安全 full Johnson writers 后，真实 terminal必须同时给出：

1. **minimal load-bearing family：** inclusion-minimal components `I` 与经证明不可释放的 old payload `Q`；
2. **local palette/capacity failure：** same-source冲突或 Venn palette Hall deficiency；
3. **complement saturation：** 每个 partial-complement slot均碰到 protected payload、unsafe合同，或只复制同一 bad cover；
4. **Johnson-star saturation：** 所有安全 adjacent writer layers都不能满足 (8.2)；
5. **actual transporter cover：** 在剩余 source-compatible assignment space `\mathcal A_Q` 上，
   \[
   \mathcal A_Q=\varnothing
   \quad\text{或}\quad
   \mathcal A_Q
   \subseteq
   \bigcup_{\sigma∈U\setminus G}B_\sigma.
   \tag{8.3}
   \]

这才是 **protected-star equal-signature saturation**。孤立 `S_4×S_2` 的 `K_4` 三色 core是真实 local no-go，但 free full cube中被 rank-two Johnson detector修复；当前只有 frozen arbitrary-payload 前件下的 actual conditional terminal，没有 payload-free full-cube counterexample。

因此 packing residual不能写成“binary selector不存在”或“same profile失败”，而必须交付 protected/release 与 full transporter-cover证书。

---

## 9. 更新后的全局 proof tree

```text
输入：非空 M，G≤S_M，BooleanRepresentable(G)
│
├─ 取 exact parent f，Sym(f)=G
│  │
│  ├─ F=fullyFixed(G), U=Fix^pt(F)
│  └─ f 自动满足 OutsideExactIn(G,F,f)                [CLOSED]
│
├─ 主线 A：直接 reduced-list producer（最短/较弱）
│  │
│  ├─ 对 O=Gx⊂X\F，A_O=Fix(G_x)\{one}
│  ├─ L=∏_O A_O，且 0,x,x^c∈A_O                    [CLOSED]
│  ├─ exact endpoint：L\⋃_{H⋗G}E_H≠∅               [等价重述 CLOSED]
│  │
│  ├─ 每个 outsider / 每个 minimal H 单独 one-orbit escape
│  │                                                     [CLOSED]
│  ├─ normal direct petal / abelian quotient relative cut [CLOSED]
│  ├─ nonnormal core skeleton + actual bundle             [CLOSED]
│  └─ 所有 petals simultaneous noncover / acyclic repair  [OPEN]
│
├─ 主线 B：exact one-set detector + packing（构造 A 的工具线）
│  │
│  ├─ tagged joint exactness                              [CLOSED]
│  ├─ source complement relocation                        [CLOSED]
│  ├─ blockwise Venn signature Hall                       [CONDITIONAL CLOSED]
│  ├─ full Johnson writer，joint gate (8.2)               [CONDITIONAL CLOSED]
│  ├─ normal/modular/rank-one stabilizer exchange          [CLOSED IN SCOPE]
│  └─ protected-star saturation / primitive-Goursat writer
│                                                        [OPEN TERMINALS]
│
├─ 一旦得到 one-avoiding OutsideExactIn packet o
│  ├─ F 上 rigid reverse tail、splice exactness            [CLOSED]
│  └─ XOR twist                                           [CLOSED]
│       => exact FPF map                                  [`00` CLOSED conditionally]
│
├─ 充分旁路 C：binary strict-W selector
│  │
│  ├─ Cl_map(G)=Cl_W(G)=G                                [必要闭包 CLOSED]
│  ├─ Cl_W closed ⇒ ambient exact binary orbit union       [OPEN, overstrong]
│  └─ 若有 Z，complement-minus 直接给 exact FPF            [CLOSED]
│
└─ `00` → rooted/reverse-tail insertion → `10`             [CLOSED compiler]
```

这一树的关键改动是：**C 不再支配 A。** binary strict-`W` noncover可以继续研究，也可作为某些结构分支的强力 closure，但 general `00` 的当前首残差应记在 A/B 的 actual lists、release与packing上。

---

## 10. 条件/无条件状态总表

| 节点 | 精确结论 | 状态 |
|---|---|---:|
| exact parent → outside exact | `Sym(f)=G ⇒ OutsideExactIn(G,F,f)` | **无条件 CLOSED** |
| ReverseTail splice | one-avoiding `OutsideExactIn ⇒` exact one-avoiding map | **无条件 compiler CLOSED** |
| XOR twist | image避开 `one ⇒` exact FPF | **无条件 CLOSED** |
| reduced lists | `A_O=Fix(G_x)\{one}`, 含 `0,x,x^c` | **无条件 CLOSED** |
| global reduced selector | `L\setminus⋃E_H≠∅` | **OPEN** |
| per-outsider escape | 至多改一 actual source orbit击破指定 outsider | **无条件 CLOSED** |
| per-minimal-overgroup | repair后 `Stab_H=G` | **无条件 CLOSED** |
| all minimal overgroups | 一个 selector同时避开全部 `E_H` | **OPEN** |
| `Cl_map=Cl_W` | pointed/full/strict closure一致 | **无条件 CLOSED** |
| strict-`W` exact binary selector | closed ⇒ exact orbit union | **OPEN；非主线必要条件** |
| finite strict-`W` evidence | degree `≤12` closed classes全有 selector | **有限证据** |
| normal direct petal | 单 orbit给 `H`-relative cut | **无条件 CLOSED** |
| faithful abelian quotient | relative binary regular subset | **无条件 CLOSED** |
| general normal `S_3` | hidden `A_3` coupling/OE descent | **OPEN** |
| nonnormal minimal petal | actual one-orbit repair | **无条件 CLOSED** |
| rectangular rank-one Goursat | exceptional orbit edge selector | **CLOSED** |
| nonrectangular holonomy | 是否强迫 full-carrier extra fusion | **OPEN** |
| source complement | stabilizer-preserving relocation | **无条件 CLOSED** |
| Venn compiler | 安全 palettes Hall ⇒ intrinsic packing | **条件式 CLOSED** |
| full Johnson | joint stabilizer gate (8.2) ⇒ single map | **条件式 CLOSED** |
| arbitrary lossless packing | `2^{|M|}` 状态进 `2^{|M|}-1` alphabet | **一般不可能** |
| payload-free full-cube terminal | 已证明 actual counterexample | **尚无 / OPEN** |
| protected frozen-payload terminal | 不 release/relocate 时 no-go | **条件式 actual no-go** |
| unrestricted `00` | 所有 representable `G` 有 exact FPF map | **OPEN** |
| unrestricted `10` | 继承 `00` | **OPEN only through `00`** |

---

## 11. 后续最小任务，不再追错 binary 门

### 11.1 首选：直接攻 reduced-list noncover

证明

\[
\mathcal L\ne\bigcup_{H\gtrdot G}E_H
\]

时必须利用 actual 特殊结构：

- 每个 coordinate含 `0,x,x^c`；
- exact parent给 source-inert events一个 non-one owned germ；
- 每个 `E_H` 从任一点都有 one-coordinate escape；
- source complement配对 canonical repairs；
- Young profiles限制 transporter equations；
- normal/nonnormal core pairs与 event dependencies。

可能的合格终点是：repair-acyclic potential，或带 actual fibre rank/dependency/overlap前件的 Hunter/LLL/Kraft noncover。仅“每个 event proper”不够。

### 11.2 次选：minimal stabilizer base + release/packing

从 tagged exact pair中取 inclusion-minimal stabilizer base `P`，有

\[
|P|≤\ell_U(G)≤\lfloor\log_2[U:G]\rfloor.
\]

把 jobs 放进 Venn/complement/Johnson compatibility graph：

- Hall 成功则直接构造 single map并重算最终 stabilizer；
- Hall失败则只得到 blocker/index amplification，不能直接宣称概率独立；
- 继续到 terminal时必须交付 §8.5 的 protected-star 与 transporter-cover证书。

### 11.3 binary strict-`W` 作为旁路继续，而非主线门卫

可以继续证明 special noncover、normalizer regular subset、natural-copy amplification、whole-cell completion或 actual countermodel。但无论该旁路暂时是否关闭，都不应阻止使用 richer reduced lists构造 one-avoiding `OutsideExactIn`。

---

## 12. 最短可引用结论

> 对任意 exact Boolean representative `f`，令 `F=fullyFixed(G)`、`U=Fix^{pt}(F)`，则 `f` 自动满足 `OutsideExactIn(G,F,f)`；producer 唯一新增义务是在 outside 删除输出 `one` 而保住 relative exactness。若对每个 outside actual source orbit `O=Gx` 从 `A_O=Fix(G_x)\setminus\{one\}` 选择一个 germ，global success精确等价于 reduced-list product `L=∏_O A_O` 不被 `U` 中 direct overgroups的 bad sets `E_H` 覆盖。每个指定 outsider、每个 normal或nonnormal minimal overgroup都已有局部 one-orbit escape/relative cut，但 `∀H∃repair` 尚未升级为 `∃selector∀H`。一旦该 reduced selector存在，已闭的 rigid ReverseTail splice与 XOR twist立即给 exact `00`，再由已闭 compiler给 `10`。`Cl_map(G)=Cl_W(G)=G` 只给逐 outsider detector；把它压成 ambient binary strict-`W` selector是独立、更强的 regular-subset noncover命题，虽有 degree `≤12` 正面 census但没有一般定理。故 unrestricted `00` 仍 OPEN，而正确首残差是 actual reduced-list common assignment及其 protected-star/Johnson/Venn/complement packing terminals，不是 binary selector 本身。

---

## 13. 主要依据

- `permgroup-boolean-navigation/references/clmap-strictw-one-avoidance-current.md`
- `permgroup-boolean-navigation/references/one-avoidance-producer-current-frontier.md`
- `permgroup-boolean-navigation/references/boolean-map-closure-one-avoidance.md`
- `permgroup-boolean-navigation/references/strict-w-regular-subset-frontier.md`
- `permgroup-boolean-navigation/references/exact-origin-one-set-detector-and-packing.md`
- `permgroup-boolean-navigation/references/protected-star-packing-and-exchange.md`
- `/home/azureuser/PermGroupBoolean/PermGroupBoolean/Q2fpf/ReverseTailCompiler.lean`
- `/home/azureuser/Clmap_to_strictW_selector_reassessment_zh.md`
- `/home/azureuser/nonnormal_one_avoiding_list_minimal_overgroup_attack_zh.md`
- `/home/azureuser/strictW_normal_overgroup_quotient_regular_subset_attack_zh`
- `/home/azureuser/post_Venn_complement_Johnson_same_profile_terminal_zh.md`
- `/home/azureuser/full_cube_residual_Johnson_single_map_theorem_zh.md`
- `/home/azureuser/strictW_partial_mixing_Goursat_rank1_terminal_attack_zh`
- `/home/azureuser/normal_S3_OE_monolith_block_induction_zh`
