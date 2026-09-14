# `GENERIC-SCOTT-FRAME`：frame-equivariant Scott 单 relation 编译器

## 0. 结论

本文件只解决 `GENERIC-SCOTT-FRAME` 中的 **frame 编译**义务。它的输入是每条 maximal Scott strip 已经通过 full-base gate 的 literal `W` packet；输出是一个单一、无色 relation，而不是若干带颜色的 relations。

令
\[
E=B\rtimes F,\qquad B=\prod_{i\in I}T_i\cong T^I,
\]
其中 `F` 置换 copy indices，并允许在搬运 copies 时施加 constituent isomorphism/outer twist。令 `H\le E`，并写
\[
S:=H\cap B,\qquad F_0:=\pi(H)\le F,
\]
其中 `S` 已由 Scott lemma 写成 pairwise disjoint maximal full strips 的直积
\[
S=\prod_{D\in\Pi}D_D.                                      \tag{0.1}
\]
不要求 `H` 在给定 section 下字面等于 `S\rtimes F_0`；允许任意 cocycle offset。

假设：

1. 每条 maximal strip `D` 已有 actual literal `W` packet，且在 **full independent base** 中 graph-exact；
2. strict smaller copy-index degree `|I|` 上的 q-word/`W` top theorem 已闭，因而可给出一个非空 top relation `Q`，满足
   \[
   \operatorname{Stab}_{F}(Q)=F_0;                         \tag{0.2}
   \]
3. 已闭的 top lifting normal form把每个 top atom `a=(C,j)` 放进一个 intrinsic profile sector：marker 位于 copy `j`，whole-copy occupancy profile编码 `C`，而 strip payload编码一条 strip 内的 **同一个 transporter**。

则存在一个 relation
\[
R_H\subseteq W(M),\qquad M=\bigsqcup_{i\in I}\Omega_i,
\]
满足
\[
\boxed{\operatorname{Stab}_{E}(R_H)=H.}                    \tag{0.3}
\]

构造不是把某个 base packet 对 `F_0` 作 orbit saturation。正确构造是先把 top relation逐 atom作 **等变膨胀**，再取这些已经带 intrinsic tags 的 packets 之并：
\[
R_H:=\bigcup_{a\in Q}\mathcal P_a.                         \tag{0.4}
\]

其核心是严格协变式
\[
\mathcal P_a^{\,u(f)}=\mathcal P_{a^f}
\qquad(f\in F_0),                                          \tag{0.5}
\]
其中 `u(f)\in H` 是 chosen lift。式 (0.5) 在代表稳定子上也成立，故 transporter choice-independent；这正是简单 orbit saturation 缺失的门。

---

## 1. 作用、Scott strips 与 cocycle lift

全文采用右作用。令
\[
\pi:E\to F
\]
为 quotient map。对每个 `f\in F_0` 选一个 lift
\[
u(f)\in H,\qquad \pi(u(f))=f,\qquad u(1)=1.              \tag{1.1}
\]
相对于 ambient splitting `E=B\rtimes F`，可写
\[
u(f)=c_f\widehat f,\qquad c_f\in B.                     \tag{1.2}
\]
一般并没有 `c_f=1`。因为两个 `H`-lifts 的差落在 `S=H\cap B`，有模 `S` 的 cocycle关系
\[
c_{fg}\,S=c_f\,{}^{f}c_g\,S.                              \tag{1.3}
\]
等价地，
\[
u(f)u(g)\in S\,u(fg).                                   \tag{1.4}
\]

`S\triangleleft H`，故每个 `u(f)` 共轭地置换 (0.1) 的 maximal strips，并同时搬运 strip 内 twists。这里真正作用在 framed strip data 上的是 `u(f)=c_f\widehat f`，不是裸 frame `\widehat f`。因此所有 packet transport 都必须沿 `u(f)` 定义；若忽略 `c_f`，即使 copy permutation正确，也可能把 twisted diagonal搬到错误的 graph。

对每条 `D\in\Pi`，输入 packet记为 `P_D`。它满足
\[
\operatorname{Stab}_{B}(P_D)=D_D\times B_{I\setminus D}.   \tag{1.5}
\]
这里 `P_D` 是 actual `W(M)` packet，strip 外 copies 不进入其 source/marker；因此 outside factors 在 (1.5) 中是真正自由，而不是 moving spectators。

---

## 2. Framed top carrier 与 exact selector

裸的 copy-index pair `(C,j)` 在 frame kernel 非平凡时不够：一个 outer twist可能固定所有 indices，却移动所选 strip graph packet。正确的 top alphabet因此包含一个 **packet-template state** `\vartheta`。写
\[
\mathfrak A=\{(C,j,\vartheta)\},
\]
其中 `\vartheta` 记录各 maximal strip 的 graph-template class；两个 templates在相差一个稳定该 strip packet的 Scott element时视为同一 state。为简化符号，以下仍把 framed atom写成 `a=(C,j)`，并约定 `C` 的 q-word/occupancy code同时编码 `\vartheta`。

`F` 对 `\mathfrak A` 的作用不仅置换 indices，还搬运 constituent twists和 template states。因此，一个 `f` 固定 framed atom，当且仅当它既固定 marker/profile，又把相应 packet template送回同一个 Scott-stable class。packet-template state不是外加颜色：膨胀后它由 reserved whole-copy occupancy subprofile和 strip payload共同恢复。

若 closed top compiler使用等价的 q-word normal form，以下都在该 framed carrier上进行。它仍只有 `|I|` 个 copy positions；增加有限 template alphabet不增加 copy-index degree。由 strict smaller-degree induction，选一个非空
\[
Q\subseteq\mathfrak A,\qquad \operatorname{Stab}_F(Q)=F_0. \tag{2.1}
\]
对其 index部分仍有
\[
(C,j)^f=(C^f,j^f),                                         \tag{2.2}
\]
而 `\vartheta` 同时按 transported graph变化。

`F_0=F` 时也取非空 invariant selector，不能取空 relation后丢掉 base约束。`|I|\le1` 的退化 top action没有 strict child，直接取一个 mandatory framed base sector，frame结论是平凡的。

重要的是，(2.1) 不把 arbitrary root-level `W(M)` carrier塞进一个 header外部；它只编码本次有限 framed atom list。common transporter仍由 actual strip payload承担。这样递归 degree是 `|I|`，严格小于原 ground degree `|M|`，也没有 same-degree self-call。

---

## 3. 单个 top atom 的 actual `W` 膨胀

### 3.1 Intrinsic sector

对 `a=(C,j)` 定义一个 sector `\Sigma_a\subseteq W(M)`。一个 atom `w=(A,z)` 属于 `\Sigma_a` 当且仅当：

1. `z\in\Omega_j`；
2. whole-copy occupancy vector
   \[
   \operatorname{occ}(w)=\bigl(|A\cap\Omega_i|\bigr)_{i\in I} \tag{3.1}
   \]
   落在分配给 codeword `C` 的 profile；
3. reserved strip subprofiles落在本次 Scott payload的 tags 中。

closed q-word/`W` lifting normal form只需给本次有限 atom list分配互异 profiles；它不声称把 arbitrary root-level full `W(M)` carrier嵌入 header外部。因而这里没有 protected-header capacity越权。

这些 sectors 满足：
\[
\Sigma_a\cap\Sigma_{a'}=\varnothing\quad(a\ne a'),         \tag{3.2}
\]
\[
\Sigma_a^b=\Sigma_a\quad(b\in B),                          \tag{3.3}
\]
以及
\[
\Sigma_a^g=\Sigma_{a^{\pi(g)}}\quad(g\in E).               \tag{3.4}
\]
原因分别是：marker copy和occupancy profile恢复 `a`；base不换 copies且保持每个 copy 内的 cardinality；frame按其 index permutation搬运整个 profile。

所以 `a` 是从 actual atom内在恢复的，不是外加颜色。特别地，任意 base element不能把两个 top sectors互换。

### 3.2 Strip payload与 common transporter

在 `\Sigma_a` 内放入 Scott payload。对每个 maximal strip `D`，使用 `P_D` 的 graph-exact normal form。若
\[
D_D=\{(\alpha_{D,i}(t))_{i\in D}:t\in T\},                 \tag{3.5}
\]
则同一个 payload atom中，`D` 上所有 coordinate components都由 **同一个** `t` 参数化。禁止把它写成逐 coordinate的 `t_i`，也禁止从 pairwise `\forall e\,\exists t_e` 推出全 strip 的 `\exists t\,\forall i`。

把 occupancy padding、marker-in-`j` slot 和 strip payload合成一个 actual atom，得到 packet `\mathcal P_a\subseteq\Sigma_a`。所用 normal-form encoder逐 coordinate可恢复 strip component，并且 `B`-equivariant。因此，对其 base stabilizer有
\[
K_a:=\operatorname{Stab}_{B}(\mathcal P_a)
 =\bigcap_{D\in\mathcal D(a)}
   \left(D_D\times B_{I\setminus D}\right).                \tag{3.6}
\]
这里 `\mathcal D(a)` 是该 top atom携带的 strips。标准实现让每个 `\mathcal P_a` 携带所有 maximal strips，于是 `K_a=S`；若为节省 sector容量而把 strips分配到不同 top atoms，则 closed lifting contract要求 coverage
\[
\bigcup_{a\in Q}\mathcal D(a)=\Pi,                         \tag{3.7}
\]
并由 strips互不相交得到
\[
\bigcap_{a\in Q}K_a
 =\bigcap_{D\in\Pi}(D_D\times B_{I\setminus D})
 =\prod_{D\in\Pi}D_D=S.                                   \tag{3.8}
\]

式 (3.6) 是 packet graph exactness的直接交，不是 orbit-size猜测。whole-copy padding只充当 tag；它不参与制造 diagonal exactness。

### 3.3 Stabilizer-induced tagged bundle：安全替代 saturation

固定一个 coarse top atom `a_0`，令
\[
K:=(F_0)_{a_0}.                                             \tag{3.9}
\]
先按 §3.2 构造一个 base-exact seed payload `P=P_{a_0}`；标准实现让它携带所有 maximal strips，所以 `\operatorname{Stab}_B(P)=S`。若采用分片 coverage版本，下述构造对每片分别进行，最后仍由 (3.8) 相交为 `S`。

定义
\[
L:=\{k\in K:P^{u(k)}=P\}.                                  \tag{3.10}
\]
由于 `u(k)u(r)\in S u(kr)` 且 `S` 稳定 `P`，`L\le K`。对每个右陪集 `Lk\in L\backslash K` 分配一个互异的 intrinsic occupancy subtag `\theta_{Lk}`，并把 transported payload `P^{u(k)}` 放进对应 sub-sector：
\[
\widetilde{\mathcal P}_{a_0}
 :=\bigcup_{Lk\in L\backslash K}
   \operatorname{Tag}_{\theta_{Lk}}\!\left(P^{u(k)}\right). \tag{3.11}
\]

这里 `Tag` 只改变 marker/whole-copy padding channel，不改变 strip graph payload；marker仍位于 `j`，不同 `\theta` sectors两两不交且逐个 `B`-invariant。所需 tag数为有限的 `[K:L]\le |F_0|`；它们正由假设 3 的 closed q-word/`W` top normal form分配，而不是声称存在 arbitrary full-carrier self-embedding。若换代表 `k` 为 `\ell k`、`\ell\in L`，则 `P^{u(\ell k)}=P^{u(k)}`（两 lifts只差稳定 packet的 `S` 元素），故 (3.11) 定义良好。

对任意 `r\in K`，右乘置换 tags
\[
\theta_{Lk}\longmapsto\theta_{Lkr},                        \tag{3.12}
\]
同时
\[
\left(P^{u(k)}\right)^{u(r)}
 =P^{u(k)u(r)}
 =P^{u(kr)},                                                \tag{3.13}
\]
其中最后等号使用 (1.4) 与 `S\le\operatorname{Stab}_B(P)`。因此
\[
\widetilde{\mathcal P}_{a_0}^{u(r)}
 =\widetilde{\mathcal P}_{a_0}\qquad(r\in K).              \tag{3.14}
\]

这就是缺失的 representative-stabilizer gate，但它不是假设 seed packet恰好 frame-invariant。若 `K` 移动 `P`，所有 images被放在 **不同可恢复 sectors** 中；base不能在它们之间作无色补偿。与旧 saturation的决定性区别是：旧法把 `P^{u(k)}` 合并在同一 sector，本法先附加 `\theta_{Lk}` 再合并。

此外，`u(k)` 规范化 `S`，故每个 transported payload仍有 base stabilizer `S`；tag encoder保持该 stabilizer，而不同 subtags 为 `B`-invariant。因此
\[
\operatorname{Stab}_B(\widetilde{\mathcal P}_{a_0})
 =\bigcap_{Lk\in L\backslash K}S=S.                        \tag{3.15}
\]

现在对 `a=a_0^f` 定义
\[
\mathcal P_a:=\widetilde{\mathcal P}_{a_0}^{u(f)}.          \tag{3.16}
\]
若 `a_0^f=a_0^g`，则 `fg^{-1}\in K`（右作用约定），而 (3.14) 加 (1.4) 表明两种定义相同。因此 (3.16) 与 transporter选择无关，并满足严格协变式
\[
\boxed{\mathcal P_a^{u(f)}=\mathcal P_{a^f}}
\qquad(a\in Q,\ f\in F_0).                                \tag{3.17}
\]

同型 strips的 permutation、outer template twist及 cocycle recentering都进入 `k\mapsto u(k)`；它们只置换 tagged bundle中的 sub-sectors。故无需假定一个 arbitrary graph packet本身被整个 frozen frame固定。

---

## 4. 单 relation 及其 base stabilizer

定义
\[
R_H:=\bigcup_{a\in Q}\mathcal P_a\subseteq W(M).            \tag{4.1}
\]
这是一个 ordinary subset，因此是单 relation、无颜色。packets的“类型”只由 actual atoms 的 marker block/occupancy/strip subprofiles恢复。

### 引理 4.1（top atoms 可恢复）

对任意 `g\in E`，
\[
R_H^g=R_H
\quad\Longrightarrow\quad
Q^{\pi(g)}=Q.                                               \tag{4.2}
\]

**证明。** 由 (3.2)--(3.4)，`g` 把 `\Sigma_a` 送到 `\Sigma_{a^{\pi(g)}}`。又因为 `\mathcal P_a` 非空，`R_H` 所遇到的 sectors恰由 `Q` 给出。稳定 `R_H` 必须稳定这组 sector labels，所以得到 (4.2)。`\square`

### 引理 4.2（base stabilizer）

\[
\boxed{\operatorname{Stab}_{B}(R_H)=S.}                    \tag{4.3}
\]

**证明。** 由 (3.3)，base逐个保持 `\Sigma_a`，故
\[
\operatorname{Stab}_{B}(R_H)
 =\bigcap_{a\in Q}\operatorname{Stab}_{B}(\mathcal P_a)
 =\bigcap_{a\in Q}K_a.
\]
再由 (3.8) 得 (4.3)。反向包含也逐 packet成立。`\square`

注意该证明没有让 base在若干 top images之间“补偿”；intrinsic sectors先迫使它逐 packet稳定，然后才相交 stabilizers。这正排除了无色 union常见的额外 base symmetry。

---

## 5. Frame stabilizer恰为 `F_0`

先由 (3.17) 与 `Q^{F_0}=Q` 得
\[
R_H^{u(f)}=R_H\qquad(f\in F_0).                             \tag{5.1}
\]
再由 `S` 稳定每个 packet，得到
\[
H=\bigsqcup_{f\in F_0}S\,u(f)
 \le\operatorname{Stab}_E(R_H).                            \tag{5.2}
\]

反过来，若 `g\in\operatorname{Stab}_E(R_H)`，引理 4.1 与 top exactness (2.1) 给
\[
\pi(g)\in\operatorname{Stab}_F(Q)=F_0.                     \tag{5.3}
\]
令 `f=\pi(g)`，取 **一次** common lift `u(f)\in H`。由 (5.1)，`u(f)` 稳定 `R_H`，所以
\[
b:=g\,u(f)^{-1}\in B\cap\operatorname{Stab}_E(R_H)
 =\operatorname{Stab}_B(R_H)=S.                             \tag{5.4}
\]
故
\[
g=b\,u(f)\in S\,u(f)\subseteq H.                         \tag{5.5}
\]
与 (5.2) 合并即得
\[
\boxed{\operatorname{Stab}_{E}(R_H)=H.}                    \tag{5.6}
\]

同时，(5.3) 字面给出
\[
\pi(\operatorname{Stab}_E(R_H))=F_0,                       \tag{5.7}
\]
即 frame stabilizer恰为 `F_0`。证明只选一次 global transporter `u(f)`；没有对每条 strip分别选择 `u_D(f)`。

---

## 6. Arbitrary cocycle offset 的完整检查

固定 `f\in F_0`。`H` 在 `f` 上的 fibre是
\[
H\cap\pi^{-1}(f)=S\,u(f)=S c_f\widehat f.                 \tag{6.1}
\]
由 (5.6)，`R_H` 的 stabilizer在该 fibre也恰为
\[
\operatorname{Stab}_E(R_H)\cap\pi^{-1}(f)
 =S c_f\widehat f.                                         \tag{6.2}
\]
因此 compiler不只恢复 abstract quotient `F_0`，还恢复每个 frame fibre中的正确 base coset。

若改选 lift
\[
u'(f)=s_f u(f),\qquad s_f\in S,                         \tag{6.3}
\]
则 `s_f` 稳定每个 `\mathcal P_a`，故 (3.17) 与最终 relation均不变。于是构造只依赖 cocycle class modulo `S`，恰好与 subgroup `H` 的 fibre data一致。

相反，若错误地用裸 `\widehat f` transport，则通常只能恢复 `S\widehat f`，而目标 fibre是 `S c_f\widehat f`。除非 `c_f\in S`，两者不同。因此“先造 split relation，再说 cocycle可吸收”是不合法的；本编译器从一开始就沿 `u(f)` transport。

---

## 7. 同型 strips 的 permutation

设 `D,D'\in\Pi` 是同型 maximal strips，且某个 `f\in F_0` 将 `D` 送到 `D'`。可能同时发生：

1. copy indices被置换；
2. coordinate actions经 outer isomorphisms重标；
3. cocycle `c_f` 对 packet graph作 base recentering；
4. 多条同型 strips被非平凡地整体置换。

构造中不预先给同型 strips一个被 frame固定的人工顺序。每个 payload component带的是 actual strip support/profile tag；`u(f)` 将
\[
(D,\text{twist graph},\text{common }t)
\]
整体送到
\[
(D',\text{transported twist graph},\text{common }t').
\]
所以它只重排 union中的 intrinsically tagged components。若 `f` 固定 top atom但置换同型 strips，所有这些 components仍作为一个集合被置换，正给 (3.9)。

这也解释为何不能逐 strip选择 transporters：对一个 permutation cycle
\[
D_1\mapsto D_2\mapsto\cdots\mapsto D_r\mapsto D_1
\]
独立 choices可能在绕一圈后积出非平凡 base offset，从而破坏 representative gate。使用单一 `u(f)` 及其 cocycle关系 (1.4)，绕圈所得 offset自动落在 `S`，而 `S` 已逐 packet稳定；故 descent严格闭合。

---

## 8. 为什么简单 orbit saturation 不安全

旧候选会取一个 base-exact packet `P`，然后写
\[
P^{F_0}:=\bigcup_{f\in F_0}P^{\widehat f}.                 \tag{8.1}
\]
这一步有三个独立漏洞。

### 8.1 无 representative-stabilizer gate

若 `f` 固定 packet的外部 strip/profile label，却把 `P` 送到同 sector中的另一 packet，则 (8.1) 的 union可能被额外 base element稳定。`\operatorname{Stab}_B(P)=S` 不推出
\[
\operatorname{Stab}_B(P^{F_0})=S.                          \tag{8.2}
\]

### 8.2 忽略 cocycle

目标 fibre是 `S c_f\widehat f`，而 (8.1) 使用 `\widehat f`。它编译的是某个 split frame，不一定是实际 `H`。

### 8.3 同型 sectors 可无色混合

若 images没有 marker/occupancy tags，base或 frame可能在 union中交换 indistinguishable packets。单 packet exactness不能阻止这种跨 image补偿。

本构造逐项修复：

* (3.2)--(3.4) 给 intrinsic disjoint sectors；
* (3.11)--(3.17) 给 tagged representative bundle与严格 equivariance；
* transport使用 `u(f)=c_f\widehat f`；
* (4.3) 先逐 sector相交 base stabilizers；
* (5.4) 最后只用一次 common lift。

所以 (0.4) 虽形式上也是一个 union，却不是未经验证的 orbit saturation；它是一个从 top `F`-set 到 actual packet `E`-set 的等变替换。

---

## 9. 可调用定理

> **定理（GENERIC-SCOTT-FRAME equivariant compiler）。**  
> 设 `E=B\rtimes F`，`B=T^I`，并令 `H\le E`、`S=H\cap B`、`F_0=\pi(H)`。假设 `S` 的每个 maximal Scott strip均有 actual literal `W` graph-exact packet，strip外 base factors自由；假设 strict smaller copy-index degree上的 q-word/`W` theorem给出非空 exact top selector `Q`；并假设其 actual lifting normal form提供 marker-copy/whole-copy-occupancy/strip-payload sectors，满足 profile recoverability、coverage (3.7) 与 lift-equivariance (3.17)。则 (4.1) 是一个 single uncoloured relation，且
> \[
> \operatorname{Stab}_E(R_H)=H.
> \]
> 结论允许任意 cocycle offset、任意 abstract constituent twists以及同型 maximal strips的任意 `F_0`-permutation。

证明已经在 §§4--7 完成。

---

## 10. 状态与边界

```text
unsafe bare-F0 orbit saturation                         REJECTED
strict smaller copy-index top selector                  INPUT: CLOSED q-word/W theorem
top atom recovery from marker + occupancy profile       PROVED BY LIFT NORMAL FORM
strip common-transporter payload                        REQUIRED / USED
base stabilizer                                          intersection = S
frame quotient stabilizer                                exactly F0
arbitrary cocycle fibre                                  exactly S c_f \hat f
isomorphic-strip permutation                             handled equivariantly
single global transporter                                YES
single uncoloured actual W relation                      YES
ambient stabilizer claimed                               E = B ⋊ F
full Sym(M) block/header-destroying outsiders            NOT CLAIMED HERE
finite no-regular packet producer totality               SEPARATE OBLIGATION
```

因此，在每条 maximal strip的 full-base actual packet已经交付后，`GENERIC-SCOTT-FRAME` 不再需要任何不安全的 orbit saturation：frame由严格较小的 copy-index top selector控制，cocycle由 actual lifts `u(f)` 控制，base coupling由 strip graph packets控制，三层信息在 intrinsic tagged sectors中合成一个 relation。剩余 finite no-regular producer manifest（若尚未交付）是 producer totality问题，不是 frame compiler问题。
