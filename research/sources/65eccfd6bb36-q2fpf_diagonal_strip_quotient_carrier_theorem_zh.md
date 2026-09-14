# MAXIMAL DIAGONAL-STRIP QUOTIENT CARRIER 与 \(\operatorname{Out}(T)\times S_J\) 结构

## 0. 修正后的结论

设 full simple base 为
\[
B=\prod_{i\in I}T_i,
\]
而目标在 base 中的 Scott subgroup 是完整 maximal-strip product
\[
S=H\cap B=\prod_{C\in\Pi}D_C.
\tag{0.1}
\]
这里 \(\Pi\) 是 coordinate-copy 集 \(I\) 的 maximal-strip partition；若
\(J_C\) 是 strip \(C\) 所含 coordinate copies 的指标集，则
\(D_C\cong T_C\) 是支撑恰为 \(J_C\) 的 full twisted diagonal subgroup。

本文件修正如下两种错误替换：
\[
S\ne\prod_{i\in I}T_i,
\qquad
D_C\backslash\mathcal P\!\left(\bigsqcup_{j\in J_C}X_{C,j}\right)
\ne
\prod_{j\in J_C}\bigl(T_C\backslash\mathcal P(X_{C,j})\bigr)
\tag{0.2}
\]
（第二个“不等”表示一般不存在该自然 orbit 双射）。正确结构是：

1. \(S\backslash W(\Omega)\) 按 **maximal strips** 分解。每条 strip 贡献一个 simultaneous diagonal-orbit alphabet，而不是每个 copy 独立贡献一个字母。
2. 在忠实 monomial/centralizer-free gate 下，单条 \(J_C\)-copy strip 的实际 setwise normalizer quotient 满足
   \[
   N_C/D_C\hookrightarrow
   \operatorname{Out}(T_C)\times S_{J_C}.
   \tag{0.3}
   \]
   normalizer 条件迫使所有 coordinate automorphisms 在 strip identifications 下由同一个 \(\beta\in\operatorname{Aut}(T_C)\) 给出；模掉 \(D_C\) 只模掉一个共同的 inner automorphism。因此只有一个 uniform \(\operatorname{Out}(T_C)\)，不存在 \(\operatorname{Out}(T_C)^{J_C}\)。
3. (0.3) 中 uniform outer kernel 是可解的，须在完整 actual quotient carrier 上用任意素数的 Abelian chief layers 联合吸收；\(S_{J_C}\) 方向不是 outer kernel，而是 copy top。
4. copy top 必须作用于 diagonal-orbit actual carrier。若调用递归，正确子问题是下文定义的 `diagonal-orbit one-marker carrier` 及其 context-sector 增强版；递归 degree 是 \(J_C\)，并有
   \[
   J_C<J_C|X_C|\le |\Omega|=:n.
   \tag{0.4}
   \]
   不能把 simultaneous diagonal orbit 偷换成 canonical \(W(J_C)\)，也不能声称 marker fibre 有 \(J_C-1\) 个独立 \(T_C\)-payload factors。

---

## 1. 设置与作用域 gates

写
\[
\Omega=\bigsqcup_{C\in\Pi}M_C,
\qquad
M_C=\bigsqcup_{j\in J_C}X_{C,j},
\tag{1.1}
\]
其中各 \(X_{C,j}\) 是同一个 faithful \(T_C\)-set \(X_C\) 的 concrete copies。固定 strip identifications
\[
\iota_{C,j}:T_C\overset\sim\longrightarrow T_{C,j}.
\]
相应 twisted diagonal strip 是
\[
D_C=
\left\{
 d_C(t):=(\iota_{C,j}(t))_{j\in J_C}:t\in T_C
\right\}
\le \prod_{j\in J_C}T_{C,j}.
\tag{1.2}
\]
不同 \(D_C\) 支撑不交，故它们在不同 \(M_C\) 上独立作用，但同一 \(D_C\) 在 \(J_C\) 个 copies 上同步作用。

令
\[
W(\Omega)=
\{(A,z):\varnothing\ne A\subsetneq\Omega,
\ z\in\Omega\setminus A\}.
\tag{1.3}
\]
设
\[
N=N_K(S),\qquad S\le H\le N,
\qquad E=N/S,
\qquad \Gamma=H/S,
\qquad Y=S\backslash W(\Omega).
\tag{1.4}
\]
若此处来自 global closed target，则还假设 \(S\char H\)，从而 \(H\le N\)，并由 quotient fidelity 得到
\[
\operatorname{Cl}^{E}_{Y}(\Gamma)=\Gamma.
\tag{1.5}
\]

局部 normalizer 结构还需要如下不可省略的 gate。共轭在
\(B_C:=\prod_{j\in J_C}T_{C,j}\) 上的作用必须忠实并为 monomial；等价地，在所用实际 ambient 中已经除去或单独处理了 \(C_{N_C}(B_C)\)。否则 normalizer 可能还含逐 copy 的 permutation centralizers，(0.3) 不一定忠实。

---

## 2. actual \(S\)-orbit carrier 按 strips 分解

对每条 strip \(C\)，定义 non-marker diagonal-orbit alphabet
\[
\Lambda_C:=D_C\backslash\mathcal P(M_C),
\qquad
0_C:=D_C\varnothing,
\tag{2.1}
\]
以及 pointed marker alphabet
\[
\Delta_C:=D_C\backslash
\{(U,x):U\subseteq M_C,\ x\in M_C\setminus U\}.
\tag{2.2}
\]
再令
\[
\Delta_C^0:=D_C\backslash
\{(\varnothing,x):x\in M_C\}
\subseteq\Delta_C.
\tag{2.3}
\]
这些 orbit 都是 simultaneous diagonal orbits。例如，固定 identifications 后，
\[
D_C(U_j)_{j\in J_C}
=
\{(U_j^t)_{j\in J_C}:t\in T_C\},
\tag{2.4}
\]
而不是允许每个坐标另选 \(t_j\)。

定义 strip-derived carrier
\[
\mathscr Y(\Pi):=
\bigsqcup_{C_0\in\Pi}
\left(
 \Delta_{C_0}\times
 \prod_{C\ne C_0}\Lambda_C
\right)
\setminus\mathscr Z,
\tag{2.5}
\]
其中 all-empty-source configurations 恰为
\[
\mathscr Z=
\left\{
(C_0;\delta,(\lambda_C)_{C\ne C_0}):
\delta\in\Delta_{C_0}^0,
\ \lambda_C=0_C\ (C\ne C_0)
\right\}.
\tag{2.6}
\]
不需另删 all-full configuration，因为 marker 条件已经保证 \(z\notin A\)。

### 引理 2.1（maximal-strip orbit 双射）

存在自然双射
\[
\Phi:S\backslash W(\Omega)\overset\sim\longrightarrow\mathscr Y(\Pi).
\tag{2.7}
\]
若右端使用 \(N\) 在实际 diagonal-orbit labels 上诱导的 transport，则 \(\Phi\) 是 \(E=N/S\)-等变的。

**证明。** 对 \(w=(A,z)\)，令 \(C_0\) 为满足 \(z\in M_{C_0}\) 的唯一 marker strip，并写 \(A_C=A\cap M_C\)。定义
\[
\Phi(Sw)=
\left(
 C_0;
 D_{C_0}(A_{C_0},z),
 (D_CA_C)_{C\ne C_0}
\right).
\tag{2.8}
\]
各 \(D_C\) 支撑互不相交，所以该式在 \(S=\prod_CD_C\)-orbit 上不变。

若两点的 (2.8) 相同，则可对每条 strip **各选一个** \(d_C\in D_C\)：在非 marker strip 上把 \(A_C\) 送到 \(A'_C\)，在 marker strip 上同时把 \((A_{C_0},z)\) 送到 \((A'_{C_0},z')\)。于是 \(\prod_Cd_C\in S\) 送一者到另一者，故 \(\Phi\) 单射。反过来，从 (2.5) 中各 strip-orbit 选代表；未落入 (2.6) 保证并集 source 非空，pointed 条件保证 source 不是整个 \(\Omega\)，故得到 (1.3) 中的点。于是满射。

最后，\(N\) 正规化 \(S\)，所以它把 \(S\)-orbits 送到 \(S\)-orbits；其对 strip addresses、ordinary diagonal orbits 与 pointed diagonal orbits 的实际 transport 正是 (2.5) 上的作用，故等变。\(\square\)

### 2.2 为什么 copywise product 公式错误

在一条 strip 内，两个 tuples \((U_j)_j,(V_j)_j\) 位于同一 \(D_C\)-orbit 当且仅当存在 **同一个** \(t\in T_C\) 使
\[
U_j^t=V_j\quad(\forall j\in J_C).
\tag{2.9}
\]
逐 copy orbit labels 只要求
\(\forall j\,\exists t_j\)，交换了量词。因此自然映射
\[
D_C\backslash\mathcal P(M_C)
\longrightarrow
\prod_{j\in J_C}
\left(T_C\backslash\mathcal P(X_C)\right)
\tag{2.10}
\]
一般不是单射。故正确 product decomposition 的因子是 strips \(C\in\Pi\)，不是 copies \(j\in I\)。

---

## 3. 单 strip normalizer quotient

固定一条 strip，省略下标 \(C\)，写
\[
J=J_C,
\quad T=T_C,
\quad B_J=\prod_{j\in J}T_j,
\quad D=D_C.
\]
令 \(N_C\) 是实际 ambient 中 setwise stabilizes \(B_J,D\) 的诱导局部 normalizer。由 monomial gate，每个 \(n\in N_C\) 诱导一个 copy permutation
\[
\sigma_n\in S_J
\tag{3.1}
\]
及 coordinate isomorphisms。用固定 \(\iota_j:T\to T_j\) 拉回，定义
\[
a_j(n):=
\iota_{\sigma_n(j)}^{-1}
\circ c_n|_{T_j}
\circ\iota_j
\in\operatorname{Aut}(T).
\tag{3.2}
\]

### 引理 3.1（normalizer 迫使 coordinate automorphisms 一致）

若 \(n\in N_C\)，则存在唯一 \(\beta_n\in\operatorname{Aut}(T)\) 使
\[
a_j(n)=\beta_n\qquad(\forall j\in J).
\tag{3.3}
\]

**证明。** 对 \(t\in T\)，元素 \(d(t)\in D\) 在第 \(j\) 个输入坐标的分量是 \(\iota_j(t)\)。共轭后在第 \(\sigma_n(j)\) 个输出坐标的分量是
\[
\iota_{\sigma_n(j)}(a_j(n)(t)).
\]
因为 \(nDn^{-1}=D\)，该共轭 tuple 必须等于某个 \(d(\beta_n(t))\)，而 diagonal tuple 的每个拉回分量都相同。因此对每个 \(j,t\) 有
\(a_j(n)(t)=\beta_n(t)\)，即 (3.3)。唯一性显然。\(\square\)

### 命题 3.2（一个 outer factor，而不是 \(J\) 个）

映射
\[
\Theta:N_C/D\longrightarrow
\operatorname{Out}(T)\times S_J,
\qquad
nD\longmapsto([\beta_n],\sigma_n)
\tag{3.4}
\]
是良定义单射同态。因此
\[
\boxed{N_C/D\cong
\Theta(N_C/D)\le\operatorname{Out}(T)\times S_J.}
\tag{3.5}
\]

**证明。** 右乘 \(d(t)\) 把所有 (3.3) 中的 \(\beta_n\) 同时改变一个 \(\operatorname{Inn}(t)\)，而不改变 \(\sigma_n\)，所以 (3.4) 良定义。由于 \(\beta_n\) 对坐标 \(j\) 独立，composition 时 copy permutation 不会置换一组不同 outer coordinates；故乘法正是 direct product 中的乘法，\(\Theta\) 为同态。

若 \(\Theta(nD)=1\)，则 \(\sigma_n=1\) 且 \(\beta_n\) 是 inner。取 \(t\in T\) 使 \(\beta_n=\operatorname{Inn}(t)\)，并以 \(d(t)^{-1}\) 修正 \(n\)。修正后的元素逐 copy 固定且在每个 \(T_j\) 上诱导恒等 automorphism，因而 centralizes \(B_J\)。由忠实/centralizer-free gate，它为恒等；所以原 \(n\in D\)。故 \(\Theta\) 单射。\(\square\)

### 3.3 三个重要限定

1. (3.5) 的 \(S_J\) 表示 ambient 中实际实现的 compatible copy permutations 的像；对 twisted strip 不凭空断言像等于整个 \(S_J\)。
2. 若 ambient 是 full untwisted monomial normalizer，则确有
   \[
   N_C/D\cong\operatorname{Out}(T)\times S_J.
   \]
   一般只应声称是其 subgroup。
3. 不存在自然忠实映射到所谓“独立 outer frame”
   \(\operatorname{Out}(T)^J\times S_J\) 并把 \(J\) 个 outer coordinates 当作自由参数。normalizer 方程 (3.3) 已把它们压到 diagonal copy
   \[
   \Delta_J\operatorname{Out}(T)
   \cong\operatorname{Out}(T).
   \tag{3.6}
   \]

例如 \(D=\Delta_JA_5\) 的 full local normalizer quotient 是
\(C_2^{\mathrm{out}}\times S_J\)，不是 \((C_2)^J\rtimes S_J\)。

---

## 4. uniform outer kernel 与 copy top

对单 strip，把 (3.5) 的两个投影记作
\[
q_C:N_C/D_C\to S_{J_C},
\qquad
O_C:=\ker q_C.
\tag{4.1}
\]
则
\[
O_C\hookrightarrow\operatorname{Out}(T_C).
\tag{4.2}
\]
由 Schreier 定理，\(O_C\) 可解。对多条 setwise fixed strips，联合 uniform outer kernel 满足
\[
O\hookrightarrow\prod_{C\in\Pi}\operatorname{Out}(T_C),
\tag{4.3}
\]
仍可解。若 ambient 还置换同型 strips，则把这种 strip movement 连同每条 strip 内的 copy movement一起放入 permutation top；(4.3) 只描述固定实际 copy addresses 后剩下的 uniform outer kernel。

取一条 ambient-invariant solvable series
\[
1=O_0\triangleleft O_1\triangleleft\cdots
\triangleleft O_r=O
\tag{4.4}
\]
并细化，使有效 chief factors 为
\[
O_i/O_{i-1}\cong(C_{p_i})^{e_i}.
\tag{4.5}
\]
这里 \(p_i\) 可为任意素数。Schreier 只给出可解性，不自动给出 selector；每层必须在完整 actual carrier \(Y\) 的 induced affine fibres 上使用 finite-Abelian exact fibre cut。

尤其不得把完整目标 \(\Gamma\le E\) 替换为各 strip outer projections 的直积。若
\[
1\to O\to E\to P\to1
\tag{4.6}
\]
不裂，选择的 target section \(u:\bar\Gamma\to\Gamma\) 一般满足
\[
u(p)u(q)=\kappa(p,q)u(pq),
\qquad \kappa(p,q)\in\Gamma\cap O.
\tag{4.7}
\]
chief-layer cuts与 copy-top 必须使用同一个 actual lift，并保留 (4.7) 的 affine offset。

---

## 5. diagonal-orbit one-marker carrier

### 定义 5.1（局部 diagonal-orbit carriers）

固定 \(T\curvearrowright X\) 与 copy set \(J\)，令
\[
M(J,X)=\bigsqcup_{j\in J}X_j,
\qquad
D_J(T)=\{(t)_{j\in J}:t\in T\}.
\]
定义：

- 无 marker 的 simultaneous subset-orbit carrier
  \[
  \mathrm{DO}_0(T,X;J)
  :=D_J(T)\backslash\mathcal P(M(J,X));
  \tag{5.1}
  \]
- 允许 empty source 的 pointed carrier
  \[
  \mathrm{DO}_\bullet(T,X;J)
  :=D_J(T)\backslash
  \{(U,z):U\subseteq M(J,X),\ z\notin U\};
  \tag{5.2}
  \]
- **diagonal-orbit one-marker carrier**
  \[
  \boxed{
  \mathrm{DOM}(T,X;J)
  :=D_J(T)\backslash W(M(J,X)).}
  \tag{5.3}
  \]

一个点可字面写成
\[
[(U_j)_{j\in J};k,x]_D,
\qquad x\in X_k\setminus U_k,
\tag{5.4}
\]
其中等价关系是存在一个共同 \(t\in T\) 使全部 \(U_j\) 以及 marker \(x\) 同时被 \(t\) 搬运。copy permutation \(\sigma\in S_J\) 同时置换 \((U_j)_j\) 与 marker address \(k\)；uniform \([\beta]\in\operatorname{Out}(T)\) 在所有坐标上使用同一个字母 transport。因此 (5.3) 是 \(\operatorname{Out}(T)\times S_J\) 的 actual induced carrier。

注意：在 global carrier (2.5) 中，marker strip 的 local source 可以为空，只要别的 strip source非空。因此真正的递归合同不能只接受 (5.3)，还必须接受 (5.1)--(5.2) 的 context restrictions。

### 定义 5.2（增强的 diagonal-context IH）

`DCIH(r)` 表示以下 strengthened relative induction statement：对任意 \(|J|\le r\)、任意 faithful \(T\)-set \(X\)，以及由 (5.1) 或 (5.2) 取下列 intrinsic restrictions 所得的有限个 invariant sectors的 disjoint union \(Z\)：

- \(\mathrm{DO}_0\) 或 \(\mathrm{DO}_0\setminus\{D\varnothing\}\)；
- \(\mathrm{DO}_\bullet\) 或删去 empty-source pointed orbits 后的 \(\mathrm{DOM}\)；
- 在尚有 uniform outer twists 时，以上 marker/subset types 的完整 actual \(L\)-orbits，而不是任意 singleton types；

若 \(L\le\operatorname{Out}(T)\times S_J\) 以实际 transport 作用，且 \(G\le L\) 在完整 \(Z\) 上 relative orbit-closed，则 `DCIH(r)` 返回一个 ordinary subset
\[
Q_Z\subseteq Z,
\qquad
\operatorname{Stab}_L(Q_Z)=G.
\tag{5.5}
\]
当多个 marker addresses 或多个 context sectors 同时出现时，输出必须使用一个 common element of \(L\)，不能逐 fibre 只证明 \(\forall k\,\exists g_k\)。

该增强 IH 是需要递归定理真实声明的接口。仅有 canonical \(W(J)\) 上的 theorem，或仅观察到 (5.3) 含某个 binary slice，都不足以推出 (5.5)。

### 引理 5.3（严格下降）

设 strip \(C\) 有 \(J_C\) 个 copies，每个 copy ground \(X_C\) 的大小为 \(m_C\ge2\)，原问题 ground degree 为
\[
n=|\Omega|=\sum_{D\in\Pi}J_Dm_D.
\tag{5.6}
\]
则
\[
\boxed{J_C<J_Cm_C\le n.}
\tag{5.7}
\]
特别地，对 copy top \(P_C\le S_{J_C}\) 调用 `DCIH(J_C)` 是严格较小 ground-degree recursion。

**证明。** \(J_C\ge1\) 且 \(m_C\ge2\)，故 \(J_C<J_Cm_C\)；后者是 (5.6) 的一个非负 summand，故不超过 \(n\)。\(\square\)

在 nonabelian simple faithful primitive constituent 情形通常 \(m_C\ge5\)，但严格性只需 \(m_C>1\)。这里下降参数是 \(J_C<n\)，不是“\(J_C-1\) 个独立 payload copies”：diagonal \(D_C\) 仍同步耦合 strip 内所有 coordinates。

---

## 6. actual local quotient-carrier selector

固定一条 strip \(C\)，并先设其 uniform outer directions已由 §4 的 chief layers吸收，故 residual local top
\[
P_C\le S_{J_C}
\tag{6.1}
\]
只按实际 copy transport 作用于 \(\Lambda_C,\Delta_C\)。

把 global actual carrier \(Y\) 按“marker strip、其余 strips 的 diagonal-orbit context、以及 local type 的 \(P_C\)-orbit”分成 intrinsic、两两不交的 \(P_C\)-invariant sectors
\[
Y=\bigsqcup_{a\in\mathcal A_C}Y_a.
\tag{6.2}
\]
固定 outside context 后，\(C\)-坐标字面是以下四类之一：

1. marker 在别条 strip，outside source 已非空：\(\mathrm{DO}_0(T_C,X_C;J_C)\)；
2. marker 在别条 strip，outside source 为空：删去 \(D_C\varnothing\) 的 \(\mathrm{DO}_0\)；
3. marker 在 \(C\)，outside source 已非空：\(\mathrm{DO}_\bullet(T_C,X_C;J_C)\)；
4. marker 在 \(C\)，outside source 为空：\(\mathrm{DOM}(T_C,X_C;J_C)\)。

因此每个 \(Y_a\) 正是 `DCIH(J_C)` 允许的 actual diagonal-context sector，而不是抽象 \(W(J_C)\)。

设当前完整 local target 为 \(G\le P_C\)，且它在 full local actual carrier 上 closed。对每个 sector 定义
\[
C_a:=\operatorname{Cl}^{P_C}_{Y_a}(G).
\tag{6.3}
\]
则
\[
G=\bigcap_{a\in\mathcal A_C}C_a,
\qquad
\operatorname{Cl}^{P_C}_{Y_a}(C_a)=C_a.
\tag{6.4}
\]
第一式由 full carrier 是 (6.2) 的 disjoint union直接得到；第二式因为 \(C_a\) 与 \(G\) 在 \(Y_a\) 上有相同 orbits。

由 `DCIH(J_C)`，对每个 \(a\) 存在
\[
Q_a\subseteq Y_a,
\qquad
\operatorname{Stab}_{P_C}(Q_a)=C_a.
\tag{6.5}
\]
定义 ordinary uncoloured subset
\[
Q_C:=\bigsqcup_{a\in\mathcal A_C}Q_a\subseteq Y.
\tag{6.6}
\]
由于各 sector intrinsically invariant，
\[
\boxed{
\operatorname{Stab}_{P_C}(Q_C)
=igcap_aC_a=G.}
\tag{6.7}
\]
这就是 actual local quotient-carrier selector。

### 6.1 不能滥用 local selector

若 global top target 在不同 strips 之间是 diagonal/graph/subdirect subgroup，则不得分别构造各 \(Q_C\) 后声称恢复全局目标；那通常只恢复各 projections 的直积。此时应把所有相关 diagonal-context sectors作为一个 joint family，调用一次增强 multi-strip `DCIH`，并恢复一个 common top transporter。式 (6.2)--(6.7) 的 relative-closure方法仍适用，只是 ambient 和 target 必须保持为同一个 global subgroup。

同理，在 uniform outer 尚未吸收时，应按 \(\operatorname{Out}(T_C)\times S_{J_C}\) 的完整 type-orbits分 sector，并在 chief fibres与 top fibres间保留 (4.7)；不能先在任意方便的 single sector 上假定 target closed。

---

## 7. 联合 quotient compiler 与一次 pullback

### 定理 7.1（maximal diagonal-strip quotient carrier theorem）

保留 §§1--6 的设置，并假设：

1. monomial/centralizer-free gate成立；
2. \(\Gamma=H/S\) 在 actual carrier \(Y=S\backslash W(\Omega)\) 上 closed；
3. uniform outer kernel 的每个任意素数 Abelian chief/core layer都有 actual affine fibre-cut terminal；
4. 每个 copy top 均在 (5.1)--(5.3) 的 actual diagonal-context sectors上调用严格较小的增强 `DCIH`；若目标跨 strips相关，则调用 joint 版本并只恢复一个 common transporter；
5. 全程处理完整 \(\Gamma\)-fibres，保留 non-split factor-set，且每层只在已分开的 intrinsic child fibres内作 literal replacement。

则 quotient compiler 产生一个 ordinary subset
\[
Q\subseteq Y
\tag{7.1}
\]
满足
\[
\boxed{\operatorname{Stab}_{E}(Q)=\Gamma.}
\tag{7.2}
\]

**证明。** 由命题 3.2，逐 strip fixed-address kernel的每个局部成分只有一个 uniform outer factor；联合 kernel 嵌入 outer groups 的直积，故由 Schreier 可解。沿 (4.4) 用 actual affine cuts吸收其 chief layers。每层始终读取完整 \(\Gamma\)-fibre，因此 strip 间 outer correlation及 (4.7) 的 cocycle不丢失。

余下 copy movement通过实际 \(S_{J_C}\) top 作用于 §5 的 diagonal-orbit carriers。§6 对全部 intrinsic sectors取 relative closures并取 selector 的 disjoint union；跨 strips相关时使用 joint ambient，因此排除的是同一个 global outsider，而非各 projection outsiders。每条递归边由 (5.7) 严格下降。

若 \(e\in E\setminus\Gamma\)，closedness给出 \(y\in Y\) 使 \(ey\notin\Gamma y\)。比较 compiler 给 \(y,ey\) 的 nested actual addresses：首次差异若在 outer chief fibre，由相应 affine cut 排除；若在 copy top，由 actual diagonal-context selector排除；若 top image相同而 lift offset不同，则归一化后误差落回已吸收的 outer fibre。literal child replacement不擦除首次差异，故 \(\operatorname{Stab}_E(Q)\le\Gamma\)。反向包含由所有 cuts及 transports均为完整 \(\Gamma\)-orbit unions得到。于是 (7.2) 成立。\(\square\)

令 \(\pi_S:W(\Omega)\to Y\) 与 \(q:N\to E\) 为自然映射，并定义唯一的最终 relation
\[
R:=\pi_S^{-1}(Q)
=\{w\in W(\Omega):Sw\in Q\}.
\tag{7.3}
\]
则等变性给出
\[
\operatorname{Stab}_N(R)
=q^{-1}(\operatorname{Stab}_E(Q))
=q^{-1}(\Gamma)
=H.
\tag{7.4}
\]
不需要将旧 Scott packet、outer selector、top header与 (7.3) 作 union、XOR 或 `Nest`。

---

## 8. 强制 sanity checks

### 8.1 两 copies 的 \(\Delta A_5\)

在 full untwisted local normalizer 中，
\[
N_C/\Delta A_5
\cong\operatorname{Out}(A_5)\times S_2
\cong C_2\times C_2.
\]
一个 \(C_2\) 是所有 copies 上共同的 odd outer automorphism，另一个是 copy swap。错误的 \(\operatorname{Out}(A_5)^2\rtimes S_2\) 阶为 \(8\)，已明显过大。

### 8.2 三 copies 的 diagonal \(A_5\)

\[
N_C/\Delta_3A_5
\cong C_2^{\mathrm{out}}\times S_3
\]
在 full normalizer 中成立。特别地 \((123)\) centralizes diagonal subgroup，但它属于 \(S_3\) copy top，不属于 outer kernel。maximal-strip set虽只有一个点，strip 内 top仍非平凡。

### 8.3 simultaneous-orbit test

若 \(J=2\)，逐 copy labels 相同只说明存在 \(t_1,t_2\) 分别搬运两个 local subsets；diagonal orbit要求 \(t_1=t_2\)。任何 quotient-carrier公式若只保留两个 independent local orbit labels，就会合并本应不同的 \(D\)-orbits。

---

## 9. Fail-closed 清单

1. **Base：** \(S=\prod_CD_C\)，不是 \(\prod_iT_i\)。
2. **Carrier product：** \(S\backslash W\) 按 strips 分解；strip 内是 simultaneous diagonal orbit。
3. **Pointed marker：** marker strip必须记录 \(D_C(A_C,z)\)，不能只记录 \(D_CA_C\)。
4. **Empty deletion：** 只删全局 all-empty-source configurations；marker 条件已排除 all-full。
5. **Normalizer gate：** 若局部 centralizer未处理，不得声称 (3.5) 单射。
6. **Uniformity：** normalizer 条件给一个共同 \(\beta\)，模 \(D_C\) 给一个共同 outer class。
7. **No \(\operatorname{Out}(T)^J\)：** 独立 outer coordinates违反 (3.3)。
8. **Compatible top：** 只使用 ambient 实际实现的 \(S_J\)-subgroup。
9. **Schreier scope：** Schreier处理 uniform outer kernel，不处理可能不可解的 \(S_J\) top。
10. **Chief primes：** outer solvable layers允许任意素数，不限于 \(2\)。
11. **Actual recursion：** copy top作用于 \(\mathrm{DO}_0,\mathrm{DO}_\bullet,\mathrm{DOM}\)，不是 canonical \(W(J)\)。
12. **All sectors：** full-carrier closedness只给 relative closures 的交；不自动给任选 single sector closed。
13. **Strict measure：** 使用 \(J_C<J_C|X_C|\le n\)；不声称 diagonal fibre有 \(J_C-1\) 个 independent factors。
14. **Correlation：** 跨 strips相关目标必须 joint 编译，不能取 local projections 的直积。
15. **Cocycle：** outer 与 top 使用一个 common actual lift，不假设扩张裂开。
16. **Final object：** 只输出一个 \(Q\subseteq S\backslash W\) 及其一次 literal pullback。

---

## 10. 可直接引用的定理版

> **MAXIMAL-DIAGONAL-STRIP-QUOTIENT-CARRIER。** 设
> \(S=\prod_{C\in\Pi}D_C\) 是 full maximal Scott strip product，其中
> \(D_C\cong T_C\) diagonal 地支撑在 \(J_C\) 个 concrete copies 上。则
> \(S\backslash W(\Omega)\) 等变同构于按 marker strip \(C_0\) 的 disjoint union
> \[
> \bigsqcup_{C_0\in\Pi}
> \left(\Delta_{C_0}\times\prod_{C\ne C_0}\Lambda_C\right)
> \setminus\mathscr Z,
> \]
> 其中
> \(\Lambda_C=D_C\backslash\mathcal P(M_C)\)，
> \(\Delta_C=D_C\backslash\{(U,x):x\notin U\}\)，而 \(\mathscr Z\) 恰为全局 empty-source words。该分解按 strips 而非 copies；每个 local letter 是 simultaneous diagonal orbit。
>
> 在 faithful monomial/centralizer-free gate 下，单 strip normalizer满足
> \[
> N_C/D_C\hookrightarrow\operatorname{Out}(T_C)\times S_{J_C}.
> \]
> 这是因为任何 normalizer 元素的 coordinate automorphisms在 strip identifications 下必须全等于同一个 \(\beta\in\operatorname{Aut}(T_C)\)，而模 \(D_C\) 只把该共同 \(\beta\) 模掉一个 inner automorphism。因此 outer factor只有一个，不是
> \(\operatorname{Out}(T_C)^{J_C}\)；strip 内 copy permutations进入 \(S_{J_C}\) top。
>
> uniform outer kernel由 Schreier可解，并须在完整 actual carrier上沿任意素数 Abelian chief layers联合吸收。copy top作用于
> \[
> \mathrm{DOM}(T_C,X_C;J_C)=D_C\backslash W(M_C)
> \]
> 及其必要的 no-marker/empty-context增强 sectors。对全部 intrinsic sectors取 relative closures并应用增强 `DCIH(J_C)`，再取所得 selectors 的 disjoint union，得到 actual local quotient-carrier selector。递归严格下降，因为
> \[
> J_C<J_C|X_C|\le n.
> \]
> 对跨 strips相关目标必须 joint 调用并使用一个 common actual lift。最终得到单一
> \(Q\subseteq S\backslash W(\Omega)\) 使
> \(\operatorname{Stab}_{N/S}(Q)=H/S\)，其一次 pullback
> \(R=\{w:Sw\in Q\}\) 满足 \(\operatorname{Stab}_N(R)=H\)。
