# Scott maximal strips 的 copy-moving frame quotient compiler

## 0. 结论

本节关闭 maximal Scott strips 之间仍会移动 copies/strips 的 frame 残差。正确的分层不是把 setwise strip stabilizer 全部塞进一个 local group，也不是对同一 strip sector 内的旧 socle packet 作 frame-orbit union，而是

\[
\boxed{
\text{kernel absorption}
\;\longrightarrow\;
\text{faithful strip quotient}
\;\longrightarrow\;
\text{严格较小 strip-count top recursion}.}
\]

设目标群为 \(H\)，其 frame image为 \(F\)。令 \(\Pi\) 为 maximal strips 集合，并令

\[
F_{\mathrm{fix}}
 :=\ker\bigl(F\to\operatorname{Sym}(\Pi)\bigr),
\qquad
P:=F/F_{\mathrm{fix}}.
\]

这里“fix”表示 **逐条 strip setwise 固定**，不是逐 copy 固定。假设 \(F_{\mathrm{fix}}\) 及每条 strip 的 setwise stabilizer restriction 已由上一层的 full almost-simple strip producer 吸收，而且该吸收是 kernel-exact 的。则 \(P\) 忠实置换 \(\Pi\)。在每个 \(P\)-orbit 只选一个 full-strip packet代表，沿目标 \(H\) 的 actual lifts transport；不同目标 strips由 intrinsic marker/strip-support sectors分开，所以 full base不能混合这些 fibres。再在整个 \(\Pi\) 上调用严格较小 strip-count 的 top relation递归，得到一个全局 selector，而不是逐 orbit 各自选择 transporter。最终把 payload 与 private top headers作普通无色 union，得到一个 literal 单关系

\[
R\subseteq W(M),
\qquad
\operatorname{Stab}_{\mathcal E}(R)=H.
\]

“quotient split”在本文中指编译器的 kernel/quotient 分层；**不声称群扩张在群论意义下裂开**。证明只需要集合截面及其 cocycle/factor-set。

---

## 1. 设置与强 absorption 合同

令

\[
M=\bigsqcup_{i\in I}X_i,
\qquad
B=\prod_{i\in I}T_i,
\]

其中各 \(T_i\cong T\) 是 faithful nonabelian-simple constituent。设

\[
H\le \mathcal E,
\qquad
S:=H\cap B=\prod_{C\in\Pi}D_C,
\]

是 Scott lemma 给出的 maximal full-strip 分解；\(\Pi\) 是 \(I\) 的 partition，\(D_C\) 支撑恰为 \(C\)。ambient \(\mathcal E\) 保持这套 strip system。记 frame投影为 \(\pi\)，并置

\[
F:=\pi(H).
\]

为同时处理 ambient outsiders，记 \(\bar F:=\pi(\mathcal E)\)，令 \(\bar P\le\operatorname{Sym}(\Pi)\) 为其 induced strip action；目标 induced subgroup是 \(P\le\bar P\)。

### 1.1 两种 kernel

目标 frame kernel为

\[
F_{\mathrm{fix}}
 =\{f\in F:C^f=C\text{ 对每个 }C\in\Pi\}.
\]

在 actual ambient 中令

\[
\mathcal K:=
\ker\bigl(\mathcal E\to\bar P\bigr),
\qquad
H_{\mathrm{fix}}:=H\cap\mathcal K.
\]

于是 \(H_{\mathrm{fix}}\) 包含 Scott base \(S\)，并包含已经吸收的 index-trivial / stripwise frame。后面的 payload必须满足强合同

\[
\boxed{
\operatorname{Stab}_{\mathcal K}(V)=H_{\mathrm{fix}}.}
\tag{1.1}
\]

同时在原 full independent simple base中保留

\[
\boxed{
\operatorname{Stab}_{B}(V)=S.}
\tag{1.2}
\]

(1.1) 是“已吸收”的精确含义。只证明每条 strip 上的 projection被某个 almost-simple \(L_C\) 吸收还不够：若 \(F_{\mathrm{fix}}\) 在不同 strips间有 diagonal correlation，把逐 strip稳定子直接相乘会把 diagonal kernel错误放大成 product kernel。此时必须由 full-strip producer交付联合 kernel-exact packet family，或另用一个严格较小的 kernel-relation编码该 correlation。本文不把 componentwise absorption冒充 (1.1)。

### 1.2 Local full-strip packets

对每条 \(P\)-orbit \(\mathcal O\subseteq\Pi\) 选代表 \(C_{\mathcal O}\)。设

\[
H_C:=\{h\in H:C^h=C\}.
\]

full almost-simple strip producer交付 literal packet

\[
V_C\subseteq W(M_C),
\qquad M_C:=\bigsqcup_{i\in C}X_i,
\]

满足：

1. \(V_C\) 在 full independent base中的稳定子是目标 full strip \(D_C\)，strip外 factors自由；
2. \(H_C\) 在 \(M_C\) 上的全部实际 restrictions（包括固定 \(C\) 但移动 \(C\) 内 copies 的 swap/C3 point stabilizer部分）稳定 \(V_C\)；
3. packet 的 active strip support、marker strip及 source profile可从 atom本身读出；
4. 所有代表 packets合成的联合 family满足 (1.1)，从而保留 strip间 kernel correlations。

第二项比只吸收 \(F_{\mathrm{fix}}\) 稍强，但正是 transporter-independence 所需的 point-stabilizer条件。它来自“full-strip”而非“逐 copy local”合同。

---

## 2. Exact sequences 与 cocycle lift

### 命题 2.1（两层 exact sequence）

有自然正合列

\[
1\longrightarrow S
 \longrightarrow H
 \overset{\pi}{\longrightarrow}F
 \longrightarrow1,
\tag{2.1}
\]

\[
1\longrightarrow F_{\mathrm{fix}}
 \longrightarrow F
 \longrightarrow P
 \longrightarrow1,
\tag{2.2}
\]

以及合成后的正合列

\[
1\longrightarrow H_{\mathrm{fix}}
 \longrightarrow H
 \overset{\rho}{\longrightarrow}P
 \longrightarrow1.
\tag{2.3}
\]

特别地，\(H/H_{\mathrm{fix}}\cong P\)，且 \(P\) 在 \(\Pi\) 上忠实。

**证明。** (2.1) 来自 \(S=H\cap\ker\pi\) 与 \(F=\pi(H)\)；(2.2) 是 faithful induced action 的 kernel-image正合列。映射 \(\rho\) 是 \(H\to F\to P\) 的合成，其 kernel恰为 \(H\cap\mathcal K=H_{\mathrm{fix}}\)，故第一同构定理给出 (2.3)。\(\square\)

### 2.2 两个 factor-sets

任取归一化集合截面

\[
u:F\to H,
\qquad u(1)=1,
\]

则存在 \(\alpha(f,g)\in S\) 使

\[
u(f)u(g)=\alpha(f,g)u(fg).
\tag{2.4}
\]

再任取归一化集合截面

\[
\sigma:P\to F,
\qquad \sigma(1)=1.
\]

存在 \(\beta(p,q)\in F_{\mathrm{fix}}\) 使

\[
\sigma(p)\sigma(q)=\beta(p,q)\sigma(pq).
\tag{2.5}
\]

定义 actual quotient lift

\[
\widetilde u(p):=u(\sigma(p))\in H.
\]

由 (2.4)--(2.5)，有某个 \(\kappa(p,q)\in H_{\mathrm{fix}}\) 满足

\[
\boxed{
\widetilde u(p)\widetilde u(q)
 =\kappa(p,q)\widetilde u(pq).}
\tag{2.6}
\]

这里 \(\kappa\) 是非阿贝尔 factor-set；结合 conjugation action，它满足结合律强制的 cocycle恒等式

\[
\kappa(p,q)\kappa(pq,r)
 ={}^{\widetilde u(p)}\!\kappa(q,r)\,\kappa(p,qr).
\tag{2.7}
\]

证明中不需要令 \(\alpha,\beta,\kappa\) 消失，也不需要 \(\sigma\) 或 \(\widetilde u\) 是同态。所有 (2.6) 的误差都落在已经由 (1.1) exact吸收的 \(H_{\mathrm{fix}}\) 中。这正保留 arbitrary cocycle offsets。

---

## 3. 由 orbit代表产生所有 strip fibres

固定 \(P\)-orbit \(\mathcal O\) 的代表 \(C=C_{\mathcal O}\)。若 \(D=C^p\)，定义

\[
V_D:=V_C^{\widetilde u(p)}.
\tag{3.1}
\]

### 引理 3.1（transporter-independence）

定义 (3.1) 与把 \(C\) 送到 \(D\) 的 \(p\) 的选择无关。

**证明。** 若 \(C^p=C^q\)，则 \(qp^{-1}\in P_C\)。相应 actual lifts的差属于 \(H_C\)：更精确地，由 (2.6) 可写成一个 \(H_{\mathrm{fix}}\)-因子乘以 \(P_C\) 的某个 lift。其在 \(M_C\) 上的 restriction属于 full-strip stabilizer，故按 §1.2(2) 稳定 \(V_C\)；\(H_{\mathrm{fix}}\) 的误差也由 absorption合同稳定该 packet family。因此

\[
V_C^{\widetilde u(p)}=V_C^{\widetilde u(q)}.
\]

\(\square\)

令

\[
V:=\bigcup_{C\in\Pi}V_C.
\tag{3.2}
\]

这个 union不是危险的 same-sector orbit saturation：对固定 strip sector只有一个 well-defined full-strip packet；只有真正把 \(C\) 移到不同 \(D\) 的 quotient元素才产生另一个 fibre。

### 3.2 Intrinsic marker/strip-support sectors

对 atom \(w=(A,z)\in W(M)\)，记录

\[
\operatorname{sig}(w)=
\bigl(
 \operatorname{stripSupp}(A),
 \operatorname{strip}(z),
 (|A\cap M_C|)_{C\in\Pi},
 \lambda(w)
\bigr),
\tag{3.3}
\]

其中 \(\lambda\) 是 producer冻结的有限 local profile。该 signature：

- 由最终 ordinary atom内在可读，不是颜色；
- 被 full independent base \(B\) 逐项保持；
- 在 frame下按 strip permutation协变；
- 对不同 payload fibres给出不交 sectors \(\Omega_C\)。

所以

\[
V_C=V\cap\Omega_C.
\tag{3.4}
\]

任意 \(b\in B\) 若稳定 \(V\)，便逐个稳定每个 \(V_C\)，不能把两个 translates互换。于是 Scott coverage给出

\[
\operatorname{Stab}_B(V)
 =\bigcap_{C\in\Pi}
 \left(D_C\times\prod_{i\notin C}T_i\right)
 =\prod_{C\in\Pi}D_C
 =S.
\tag{3.5}
\]

在 absorbed ambient kernel中，同一 sector的 full-port exactness及联合 kernel合同进一步给出

\[
\operatorname{Stab}_{\mathcal K}(V)=H_{\mathrm{fix}}.
\tag{3.6}
\]

式 (3.4)，而非“union stabilizer总是各 stabilizer交”，是 base不能混合的实际理由。

---

## 4. 严格较小 strip-count top recursion

令

\[
n:=|I|,
\qquad m:=|\Pi|.
\]

若存在非单点 maximal strip，则

\[
m<n.
\tag{4.1}
\]

因此可在 \(m\) 个 strip indices 的 actual induced ambient \(\bar P\) 上调用严格较小参数的 top relation定理。其输出是一个 ordinary single relation

\[
Q\subseteq W(\Pi)
\quad\text{满足}\quad
\operatorname{Stab}_{\bar P}(Q)=P.
\tag{4.2}
\]

如果 \(m=1\)，top平凡，取空 header并直接使用 payload。若 \(m=n\)，所有 maximal strips均为 singleton；此时没有非平凡 Scott coupling，必须转入 free/top dispatcher，而不能作同参数递归。故 (4.1) 正是 well-foundedness gate。

### 4.1 Literal private lift

对 top atom \((J,C)\in W(\Pi)\) 定义

\[
\operatorname{Hdr}(J,C)
 :=\left\{
 \left(\bigcup_{D\in J}M_D,z\right):z\in M_C
 \right\}\subseteq W(M).
\tag{4.3}
\]

这里 \(\varnothing\ne J\subsetneq\Pi\) 且 \(C\notin J\)，故 (4.3) 中 source非空、非全体且 marker在source外。置

\[
Q^{\uparrow}:=
\bigcup_{(J,C)\in Q}\operatorname{Hdr}(J,C).
\tag{4.4}
\]

每个 header在 source strips上使用整条 \(M_D\)，在其余 strips上为空，并遍历 marker strip \(M_C\)。因此：

1. \(Q^{\uparrow}\) 被 \(\mathcal K\) 逐 sector保持，不缩小 payload kernel stabilizer；
2. header的 \(0/|M_D|\) profile与至少一个 proper local count 的 payload profile内在不交；
3. 从 \(Q^{\uparrow}\) 可恢复唯一的 \(Q\)，所以其 induced strip stabilizer恰为 \(P\)；
4. lift没有覆盖或删除任何 payload source bits；payload和header只是作为不同 atoms取并。

若具体 producer的 payload也出现全/空 profile，则另选 private marker strip/profile层；验收条件始终是两类 atoms的 signature multisets不交，而不是假定它们自动不交。

### 4.2 为什么必须在所有 orbits上只调用一次

即使 \(P\) 在 \(\Pi\) 上有多个 orbits，也只在整个 \(\Pi\) 上构造一个 \(Q\)。若分别在 \(\mathcal O_1,\ldots,\mathcal O_t\) 上取 exact selectors再作并，所得 stabilizer一般只是各 orbit projection的直积，会丢失例如

\[
P=\{(p,p):p\in P_0\}
 \;<\;P_0\times P_0
\]

这样的跨 orbit correlation。全局 (4.2) 记录完整 subgroup \(P\)，并为所有 orbits恢复同一个 \(p\)。

---

## 5. Copy-moving quotient compiler 定理

### 定理 5.1

在 §1 的设置下，假设：

1. maximal Scott strips覆盖 \(S\)；
2. stripwise/index-trivial frame已按强合同 (1.1)--(1.2) 吸收；
3. 每个 \(P\)-orbit代表有满足 §1.2 的 literal full-strip packet；
4. (3.3) 的 payload sectors intrinsic、逐 \(B\)-不变且 frame-equivariant；
5. 严格较小 strip-count recursion给出 (4.2)，其 lift满足 §4.1 的 private separation；
6. 所有 strip fibres均沿同一个目标 actual lift \(\widetilde u(p)\) transport，而非逐 strip任选 transporters。

定义一个 ordinary uncoloured relation

\[
R:=V\cup Q^{\uparrow}\subseteq W(M).
\tag{5.1}
\]

则

\[
\boxed{\operatorname{Stab}_B(R)=S,}
\tag{5.2}
\]

\[
\boxed{\operatorname{Stab}_{\mathcal K}(R)=H_{\mathrm{fix}},}
\tag{5.3}
\]

并且

\[
\boxed{\operatorname{Stab}_{\mathcal E}(R)=H.}
\tag{5.4}
\]

### 证明

**第一步：\(H\) 稳定 payload。** 对 \(p,q\in P\)，由 (2.6)

\[
(V_C^{\widetilde u(p)})^{\widetilde u(q)}
 =V_C^{\kappa(p,q)\widetilde u(pq)}
 =V_C^{\widetilde u(pq)},
\tag{5.5}
\]

因为 \(\kappa(p,q)\in H_{\mathrm{fix}}\) 已被 full-strip absorption稳定。若 \(q\) 位于某个 strip的 point stabilizer，transporter-independence保证它稳定该 strip上唯一的 packet；若它移动 strip，则 (5.5) 把整个 packet送到另一 intrinsic sector。故 \(V^H=V\)。

**第二步：\(H\) 稳定 header。** \(H\) 在 strip indices上的 image是 \(P\)，而 \(Q\) 被 \(P\) 稳定；kernel \(H_{\mathrm{fix}}\) 逐个稳定 (4.3)。所以 \((Q^{\uparrow})^H=Q^{\uparrow}\)，进而

\[
H\le\operatorname{Stab}_{\mathcal E}(R).
\tag{5.6}
\]

**第三步：base与kernel exactness。** Payload/header signatures不交，且 headers逐 \(B\) 及逐 \(\mathcal K\) 固定其 strip-level incidence。因此加入 headers不会改变 (3.5)--(3.6)，给出 (5.2)--(5.3)。

**第四步：用一个共同 transporter排除 outsider。** 取

\[
g\in\operatorname{Stab}_{\mathcal E}(R).
\]

intrinsic decoder先分出 \(Q^{\uparrow}\)，再恢复 \(Q\)。由 (4.2)，\(g\) 在 \(\Pi\) 上的 image是某个 **单一** \(p\in P\)。选择同一个 actual lift

\[
h_p:=\widetilde u(p)\in H.
\]

由前两步，\(h_p\) 稳定整个 \(R\)。于是

\[
k:=g h_p^{-1}
\]

在每条 strip上诱导恒等 permutation，即 \(k\in\mathcal K\)，并且 \(k\) 仍稳定 \(R\)。由 (5.3)，\(k\in H_{\mathrm{fix}}\le H\)。所以

\[
g=k h_p\in H.
\tag{5.7}
\]

结合 (5.6) 即得 (5.4)。注意此处只选择一次 \(h_p\)；若对各 strips分别选择 \(h_{p,C}\)，(5.7) 不成立，跨 strip和跨 orbit correlation会被扩大。\(\square\)

---

## 6. Swap、\(C_3\) 与多 orbit

### 6.1 两 strip swap

设 \(\Pi=\{C_0,C_1\}\)，copy-moving quotient为

\[
P=\langle(C_0\ C_1)\rangle\cong C_2.
\]

选 \(C_0\) 的 full-strip packet \(V_0\)，令

\[
V_1=V_0^{\widetilde u(\tau)}.
\]

两者位于不同 strip-support/marker sectors。top relation可取

\[
Q=\{(\{C_0\},C_1),(\{C_1\},C_0)\}\subseteq W(\Pi),
\]

其在 \(S_2\) 中的稳定子正是 \(C_2=S_2\)。即使 actual swap lift满足

\[
\widetilde u(\tau)^2\in H_{\mathrm{fix}}
\quad\text{且可有}\quad
\widetilde u(\tau)^2\ne 1,
\]

(5.5) 仍成立；不需要把 lift改成 involution。这里 swap属于 copy-moving quotient，不能被谎称为逐 copy local outer automorphism。

### 6.2 三 strip \(C_3\)

设 \(\Pi=\{C_0,C_1,C_2\}\)，下标模 \(3\)，并令

\[
P=\langle(C_0\ C_1\ C_2)\rangle.
\]

取 oriented cycle

\[
Q=\{(\{C_i\},C_{i+1}):i\in\mathbf Z/3\mathbf Z\}.
\tag{6.1}
\]

则

\[
\operatorname{Stab}_{S_3}(Q)=C_3;
\]

反射会反转 orientation，故被排除。令

\[
V_i=V_0^{\widetilde u(p^i)}.
\]

三个 fibres由 sectors分开，而

\[
\widetilde u(p)^3\in H_{\mathrm{fix}}
\quad\text{且可有}\quad
\widetilde u(p)^3\ne 1
\]

同样由 kernel absorption吸收。因而 ordinary union \(V_0\cup V_1\cup V_2\cup Q^\uparrow\) 保留任意 order-three cocycle offset，并且稳定子恰为目标 \(H\)。这涵盖 natural \(A_5^3\rtimes C_3\) 型 copy-top，而不同于固定 copy indices 的 \(\operatorname{PSL}(2,8)\) field outer：后者属于 kernel absorption，不应进入 (6.1) 的 strip quotient。

### 6.3 多 orbit

设

\[
\Pi=\mathcal O_1\sqcup\cdots\sqcup\mathcal O_t.
\]

每个 \(\mathcal O_j\) 选一个代表 packet，并沿 **同一目标 \(H\)** transport得到该 orbit全部 fibres。然后只使用一个全局 \(Q\subseteq W(\Pi)\)。这同时处理：

- 每个 orbit内部的 swap、\(C_3\) 或更一般 permutation；
- orbit间 diagonal/graph subgroup correlation；
- actual lift在不同 orbits上的共同 cocycle offset；
- 非同构 strips不能互换时的 intransitive top。

不允许把 \(Q\) 拆成 \(Q_1\cup\cdots\cup Q_t\) 后只证明各自 projection exact；也不允许对每个 orbit选独立 quotient transporter。

---

## 7. 精确 fibre 与非裂扩张

任选 abstract ambient代表 \(\widehat p\) 并写

\[
\widetilde u(p)=c_p\widehat p,
\qquad c_p\in\mathcal K.
\]

则目标在 \(p\) 上方的 fibre恰为

\[
H\cap\rho^{-1}(p)
 =H_{\mathrm{fix}}\widetilde u(p)
 =H_{\mathrm{fix}}c_p\widehat p.
\tag{7.1}
\]

若 \(g=k\widehat p\) 稳定 \(R\)，共同 transporter证明给出

\[
g\widetilde u(p)^{-1}=kc_p^{-1}
 \in\operatorname{Stab}_{\mathcal K}(R)
 =H_{\mathrm{fix}}.
\]

所以

\[
g\in H_{\mathrm{fix}}c_p\widehat p,
\]

逐 fibre精确恢复 (7.1)。因此 compiler既不要求

\[
H\cong H_{\mathrm{fix}}\rtimes P,
\]

也不把实际 fibre \(H_{\mathrm{fix}}c_p\widehat p\) 错换成 \(H_{\mathrm{fix}}\widehat p\)。swap lift平方落入kernel、\(C_3\) lift立方落入kernel、以及多 orbit上的非平凡 factor-set都被同一论证覆盖。

---

## 8. Fail-closed 验收清单

以下各项缺一不可：

1. **Maximality：** payload必须覆盖整条 maximal strip，不能只编码 pair或partial strip；
2. **Strong absorption：** “各 projection进入 \(L_C\)”不能替代 \(\operatorname{Stab}_{\mathcal K}(V)=H_{\mathrm{fix}}\)；
3. **Point-stabilizer invariance：** 若两个 quotient transporters把代表送到同一 strip，其差必须稳定代表 packet；
4. **No same-sector union：** 固定 strip sector内只能有一个 full-port exact packet；index-trivial outer不得再作裸 saturation；
5. **Intrinsic separation：** strip support、marker strip及 profile必须从最终 atoms可读并逐 base不变；
6. **Strict descent：** 只有 \(|\Pi|<|I|\) 才调用本层 top recursion；全 singleton情形转 dispatcher；
7. **One global top relation：** 多 orbit时不得只编码各 projection而丢失 subgroup correlation；
8. **Private literal lift：** top headers作为单独 atoms加入，不能 whole-copy overwrite payload；
9. **Common transporter：** decoder必须恢复一个全局 \(p\) 和一个 actual lift \(\widetilde u(p)\)；
10. **Cocycle retention：** 只用 (2.6)，不得假设 section同态或扩张裂开；
11. **Ambient scope：** (5.4) 只在声明的 projection-preserving \(\mathcal E\) 中成立；full \(\operatorname{Sym}(M)\) outsiders仍需 outer header层排除；
12. **Recursive premise：** (4.2) 必须来自实际 induced carrier上的严格较小 single-\(W\)-relation theorem，而非把 full q-word relation未经证明地压进 \(W(\Pi)\)。

---

## 9. 编译接口摘要

```text
INPUT TARGET                         H <= E
SCOTT BASE                           S = product of maximal strips D_C
STRIP SYSTEM                         Pi
TARGET FRAME                         F = pi(H)
STRIPWISE KERNEL                     F_fix = ker(F -> Sym(Pi))
FAITHFUL MOVING QUOTIENT             P = F/F_fix <= Sym(Pi)

ABSORPTION CONTRACT                  Stab_K(V) = H_fix
SIMPLE-BASE CONTRACT                 Stab_B(V) = S
REPRESENTATIVES                      one full-strip packet per P-orbit
TRANSPORT                            actual target lifts u~(p)
SECTION LAW                          u~(p)u~(q)=kappa(p,q)u~(pq)
ERROR LOCATION                       kappa(p,q) in H_fix
FIBRE SEPARATION                     intrinsic strip support + marker/profile
TOP CALL                             one global strict-smaller |Pi| W relation Q
LITERAL LIFT                         private whole-strip header atoms
FINAL RELATION                       R = V union Q^up subset W(M)
BASE STABILIZER                      Stab_B(R) = S
KERNEL STABILIZER                    Stab_K(R) = H_fix
FULL STABILIZER                      Stab_E(R) = H
TRANSPORTER                          one common actual lift for all strips/orbits
GROUP-THEORETIC SPLITTING            NOT REQUIRED
```

因此，copy-moving残差现在与 index-trivial outer kernel结构性分离：kernel先由 full almost-simple strip packets精确吸收，faithful quotient再在严格较少的 maximal-strip indices上递归；representative packets只沿目标 \(H\) transport，不同 fibres由 intrinsic sectors保护；最后一个全局 top relation恢复同一个 quotient transporter，kernel exactness再恢复同一个 actual fibre。swap、\(C_3\)、非裂 cocycle及多 orbit correlation均由同一元素级证明覆盖。