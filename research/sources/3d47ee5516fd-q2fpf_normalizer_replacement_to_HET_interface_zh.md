# normalizer-quotient replacement 接入 HET 的安全接口

## 0. 结论

设当前实际 ground 为 \(B\)，one-marker carrier 为
\[
W(B)=\{(A,i):\varnothing\ne A\subsetneq B,\ i\in B\setminus A\}.
\]
令 \(N\le \operatorname{Sym}(B)\) 是 RPP 当前节点已经识别出的 **full normalizer ambient**，并设
\[
U\trianglelefteq N,\qquad U\le H\le N.
\]
在完整 actual quotient carrier
\[
Y=U\backslash W(B)
\]
上，若 normalizer-quotient producer 给出一个 ordinary binary selector
\[
Q\subseteq Y,
\qquad
\operatorname{Stab}_{N/U}(Q)=H/U,
\tag{0.1}
\]
则其 literal pullback
\[
R:=\pi_U^{-1}(Q)=\{w\in W(B):Uw\in Q\}
\tag{0.2}
\]
满足
\[
\boxed{\operatorname{Stab}_N(R)=H.}
\tag{0.3}
\]

这个 \(R\) 已经满足 HET 所需的“known ambient 内 single literal exact selector”合同。接入规则只有三种：

1. **root / full ambient：** 若 \(N\) 就是该节点最终 ambient，则直接返回 \(R\)，无需 header；
2. **proper child component：** 若 \(B\subsetneq\Omega\) 是 parent 的 whole-component union，则以 whole-component padding 把 \(R\) 嵌入 \(W(\Omega)\)；像自动位于 weight \(\ge2\)，故与 HET 的 weight-one ordered header 分离；
3. **same-ground proper ambient：** 若 ground 不变而 \(N<G\le\operatorname{Sym}(B)\)，dispatcher 先把 normalizer/block/point-orbit header **消费为 known ambient \(N\)**，在 \(N\) 内使用 \(R\)，最后调用 outer patch-or-replace 从 \(N\) 恢复到 \(G\)。不要求、也不应要求 \(R\) 与该 header 直接作 protected union。

因此 normalizer-quotient replacement 可以安全接入 HET；旧的 `protected same-ground Nest` 不是必要接口。

---

## 1. full-normalizer quotient 的 literal exactness

### 引理 1.1（quotient pullback）

在上述设置下，对任意 \(Q\subseteq U\backslash W(B)\)，
\[
\operatorname{Stab}_N(\pi_U^{-1}Q)
=q^{-1}\!\left(\operatorname{Stab}_{N/U}(Q)\right),
\tag{1.1}
\]
其中 \(q:N\to N/U\) 是商映射。

**证明。** 因 \(U\trianglelefteq N\)，有等变关系
\[
\pi_U(w^n)=\pi_U(w)^{q(n)}
\qquad(n\in N,w\in W(B)).
\tag{1.2}
\]
于是
\[
\begin{aligned}
n\in\operatorname{Stab}_N(\pi_U^{-1}Q)
&\Longleftrightarrow
  \bigl(Uw\in Q\iff Uw^n\in Q\bigr)
  \quad(\forall w)\\
&\Longleftrightarrow q(n)\in\operatorname{Stab}_{N/U}(Q).
\end{aligned}
\]
这给出 (1.1)。若 (0.1) 成立，则
\[
\operatorname{Stab}_N(R)=q^{-1}(H/U)=H,
\]
因为 \(U\le H\)。证毕。

这里不需要扩张裂开，不需要选择同态 section，也不受 lift cocycle 影响：\(R\) 是 \(U\)-saturated，所有 lift 差异都已吸收到同一个 \(U\)-orbit 中。

### 1.2 producer contract 的逐项核对

HET 不需要知道 \(Q\) 是经多少 chief layers、Scott strips 或 affine fibres 得到的；它只读取以下输出：

- **literal：** \(R\) 是 \(W(B)\) 的一个普通 subset，而不是 coloured tuple；
- **target invariant：** \(H\le\operatorname{Stab}_N(R)\)；
- **ambient exact：** 由 (0.3)，\(\operatorname{Stab}_N(R)=H\)；
- **actual carrier：** \(Q\) 必须定义在完整的 \(U\backslash W(B)\)，不能只在 abstract quotient bank 或方便的单 sector 上；
- **single replacement：** chief recursion 的中间 packets、offsets 和旧 Scott payload不进入最终接口；最终只保留 (0.2)；
- **common transporter：** quotient 中一个元素只由一个 \(N/U\)-元素表示，拉回时使用其同一个 actual lift；不存在逐 strip 独立选 lift 的量词交换。

所以 full-normalizer quotient 的 literal \(R\) 本身就是合格 producer output，而不是一个等待 `Nest` 才变合法的半成品。

---

## 2. 情形 I：\(N\) 是 root / full ambient

若当前目标稳定子就是在 \(N\) 中验收，即当前最终 ambient \(G=N\)，则 (0.3) 已经是所需结论：
\[
\operatorname{Stab}_G(R)=H.
\tag{2.1}
\]
此时没有 parent outsider，也没有“先用 header 把 full ambient 压回 \(N\)”的任务。额外加入 ordered header 不仅无用，还会把一个已经 exact 的 selector重新变成需要证明 no-mixing 的组合对象。

因此 root/full-ambient 接口是
\[
\boxed{(B,N,H,Q)\longmapsto R=\pi_U^{-1}(Q),}
\]
然后立即返回。这里不要求 \(R\) 避开 weight one；weight-private 条件只服务于 proper-parent 中 header/payload 的分离。

---

## 3. 情形 II：terminal 位于 proper child component

设 parent ground 分解为 ordered whole components，且
\[
\Omega=B\sqcup F,
\qquad B\subsetneq\Omega,
\qquad F\ne\varnothing,
\tag{3.1}
\]
其中 \(B,F\) 都是 whole components 的并。定义
\[
T_B:W(B)\to W(\Omega),
\qquad
T_B(A,i)=(A\cup F,i).
\tag{3.2}
\]

### 引理 3.1（padding 的合法性、等变性与 weight）

映射 \(T_B\) 是单射；对每个保持 ordered decomposition 的 parent ambient 元素 \(k\)，
\[
T_B(w^k)=T_B(w)^k;
\tag{3.3}
\]
并且
\[
\operatorname{wt}(T_B(A,i))=|A|+|F|\ge2.
\tag{3.4}
\]

**证明。** 因 \(i\in B\setminus A\)，故 \(i\notin A\cup F\)，而 \(A\cup F\) 非空且不等于 \(\Omega\)；所以像属于 \(W(\Omega)\)。由
\[
A=(A\cup F)\cap B
\]
得单射性。whole-component preservation 给 \(F^k=F\)，从而得到 (3.3)。最后 \(|A|\ge1\)、\(|F|\ge1\)，故 (3.4)。证毕。

注意 (3.4) **不要求原始 \(R\) 已预先 weight-normalized**。即使 \(R\) 含 source weight one，proper-child padding 后也自动变成 weight 至少二。

若 parent known ambient 为 \(K\)，其限制映射为
\[
\rho_B:K\to\operatorname{Sym}(B),
\]
且 \(N\) 是当前 child image，则由等变性与单射性，
\[
\operatorname{Stab}_K(T_B(R))
=\rho_B^{-1}(\operatorname{Stab}_N(R))
=\rho_B^{-1}(H)
\tag{3.5}
\]
（式中默认当前 packet 的 kernel 正是对 \(B\) 作用平凡的 spectator kernel；一般 RPP packet datum 中，这一 kernel 与其他 child/coupling packets共同求交）。因此 child 的 exactness没有因 padding 丢失。

HET universal ordered header \(U_K\) 位于 weight one，而 \(T_B(R)\) 位于 weights \(\ge2\)。全对称群保持 \(|A|\)，所以任何稳定最终 relation 的元素都必须分别稳定 weight-one header 与 padded payload。再结合 marker component、whole-component occupancy profile 和 RPP packet tag，可逐 packet解码。故 proper-child branch 完全满足 HET private-tagged producer contract。

---

## 4. 情形 III：same-ground \(N<G\) proper

这是旧 `protected same-ground Nest` 看似必要、实际上应改变组合顺序的情形。此时 \(R\subseteq W(B)\) 和 header 都在同一个 full ground 上；\(R\) 可能使用 weight one，也可能使用 carrier 的任意其他部分。不能假设存在一个 header-disjoint 的 faithful 自嵌入。

正确 dispatcher state 是
\[
(B;\ G\supsetneq N;\ H;\ \texttt{ambient-known}=N).
\tag{4.1}
\]
normalizer/block/point-orbit header 的作用是完成 structural first-change 并把当前搜索 ambient 设为 \(N\)。它是 **ambient certificate / consumed obligation**，不是必须与后续 \(R\) 作字面 union 的 protected payload。

在 known ambient \(N\) 内，由 §1 已有
\[
\operatorname{Stab}_N(R)=H.
\tag{4.2}
\]
最后从 \(N\) 恢复到 \(G\) 时，调用以下二者之一。

### 4.1 Outer patch

把 subsets 写成 \(\mathbf F_2^{W(B)}\) 中的 indicator。若 outer theorem 给出
\[
u\in \operatorname{Fix}(N)
\quad\text{且}\quad
\operatorname{Stab}_G(R\triangle u)=H,
\tag{4.3}
\]
则直接返回 \(R\triangle u\)。其中对 \(n\in N\)，因为 \(u^n=u\)，
\[
(R\triangle u)^n=R\triangle u
\Longleftrightarrow R^n=R,
\]
故
\[
\operatorname{Stab}_N(R\triangle u)=\operatorname{Stab}_N(R)=H.
\tag{4.4}
\]
patch 只负责排除 \(G\setminus N\)，不会恢复 \(N\setminus H\) 中已被 \(R\) 排除的元素。

### 4.2 Outer replacement

若 arbitrary-offset patch gate失败，而对应 finite/mechanism terminal提供 replacement，则丢弃 \(R\) 及旧 header，按同一目标 \(H\) 返回
\[
R'_H\subseteq W(B),
\qquad
\operatorname{Stab}_G(R'_H)=H.
\tag{4.5}
\]
replacement 的合同是 full-ambient stabilizer equality，而不是“保留旧 relation 的每个 atom”。因此它不需要把 \(R\) 放进 private fibre，也不需要恢复旧 header。\(R\) 在这里只用于证明/确定 known-ambient target \(H\)，不是最终必须保留的编码串。

两种出口可统一写成
\[
\operatorname{Outer}_{G\leftarrow N}(H,R)=
\begin{cases}
R\triangle u,&\text{patch branch};\\
R'_H,&\text{replacement branch}.
\end{cases}
\tag{4.6}
\]
其共同后置条件都是
\[
\operatorname{Stab}_G(\operatorname{Outer}_{G\leftarrow N}(H,R))=H.
\tag{4.7}
\]
这正是 HET 真正需要的 full-ambient输出。没有任何一步要求形成
\[
U_N\cup R,
\qquad
\operatorname{Nest}(U_N,R),
\quad\text{或}\quad
\operatorname{Nest}(P_{\rm Scott},R).
\]

---

## 5. 为什么不能把“known ambient”误读成 protected union

若要求对任意 same-ground selector \(R\subseteq W(B)\)，先放一个非空 exact header \(U_N\)，再把整个 carrier faithful 地嵌入 header 外，则需要 injection
\[
W(B)\hookrightarrow W(B)\setminus U_N,
\tag{5.1}
\]
这在有限集上不可能，因为右端严格更小。

最小容量冲突已经出现在 \(|B|=2\)：
\[
W(B)=\{(\{1\},2),(\{2\},1)\}.
\]
取 \(N=1<S_2\)，任一单 atom 都是 exact header，但 header 外只剩一个 atom，不能容纳两个 atom 的 full-carrier faithful copy。这个例子否定的是“universal protected same-ground self-embedding”，并不否定 §4 的 patch-or-replace：replacement 可以直接重选一个 full-ambient exact singleton。

所以删除 `protected same-ground Nest` 不只是简化；它避开了一个本来就不可能普遍成立的过强接口。

---

## 6. 无循环性

把 RPP/HET 调用图区分成三类边：

1. **proper-child edge：** 从 \(\Omega\) 到 \(B\subsetneq\Omega\)，ground degree严格下降；
2. **same-ground administrative edge：** normalizer/block/point-orbit first-change 被消费，状态从 `ambient unknown in G` 变为 `ambient known = N`；这一步不递归调用原 \((G,B)\) 节点；
3. **terminal edge：** quotient producer在 \(N\) 内返回 \(R\)，随后 outer patch 或 replacement直接返回 full-ambient relation，不产生 child。

若 quotient producer内部还有合法 normal-kernel chief recursion，则每次商去一个已选的非平凡 lower kernel，或消费一个 chief/core/affine obligation；literal pullback只是返回操作，不重新打开已消费的 structural header。

可取字典序秩
\[
\mu=(|B|,a,\ell),
\tag{6.1}
\]
其中：

- \(a\) 是当前 canonical structural queue 中尚未消费的 point-orbit/block/normalizer obligations 数；
- \(\ell\) 是当前 normalizer quotient producer 中尚未消费的 chief/core/terminal obligations 数。

proper child 使第一坐标严格下降；same-ground header establishment 使 \(a\) 严格下降；quotient producer 的内部步使 \(\ell\) 严格下降；patch/replacement 是 terminal。所有坐标都在 \(\mathbf N\) 中，故不存在无限下降链。

更直接地，唯一可能形成假循环的写法是
\[
\text{same-ground }R
\to\text{要求 protected header}
\to\text{重新调用同一个 same-ground producer}.
\]
本接口明确删除中间箭头：header 被标记为 consumed known ambient，\(R\) 返回后只能进入 terminal outer patch-or-replace。因此 call graph 中没有返回原节点的边。

---

## 7. 最终接口定理

> **定理（normalizer-quotient replacement \(\Rightarrow\) HET）。**  
> 设 RPP 节点在 ground \(B\) 上识别 full normalizer ambient \(N\)，且 \(U\trianglelefteq N\)、\(U\le H\le N\)。若 actual quotient producer在完整 \(U\backslash W(B)\) 上给出 \(Q\)，满足 \(\operatorname{Stab}_{N/U}(Q)=H/U\)，则 literal pullback \(R=\pi_U^{-1}(Q)\) 满足 \(\operatorname{Stab}_N(R)=H\)，并可按以下穷尽规则接入 HET：
>
> - \(N\) 为 root/full ambient：直接返回 \(R\)；
> - \(B\) 为 proper child whole-component union：用 \((A,i)\mapsto(A\cup(\Omega\setminus B),i)\) 推入 parent；像自动 weight \(\ge2\)，与 weight-one header分离；
> - same-ground \(N<G\)：把 structural header先消费为 known ambient \(N\)，然后以 \(R\) 为 \(N\)-exact offset调用 final outer patch-or-replace；不把 \(R\) 与 header直接 union。
>
> 在 proper-child 边上 degree严格下降；same-ground structural obligation只消费一次；quotient layers严格消费有限 chief/core queue；outer patch-or-replace为 terminal。因此该接口无递归循环，也不需要 protected same-ground `Nest`。

---

## 8. 作用域护栏

本结论关闭的是 **normalizer quotient producer 到 HET consumer 的组合缺口**。引用时仍需保留以下前件：

1. \(Q\) 必须是完整 actual quotient carrier上的 exact selector；solvability本身不制造 \(Q\)；
2. 必须有合法的 \(U\trianglelefteq N\) 且 \(U\le H\)，非正规 target 应先取 core 或进入 actual coset/affine terminal；
3. proper-child padding要求 complement 是 parent ambient 保持的 whole components 的并；
4. same-ground outer stage必须确有适用的 patch theorem或 replacement terminal；本文证明的是接口兼容性，不把一个尚未证明的 outer terminal凭空补出；
5. 多 packet 时，projection packets之外的 subdirect coupling仍由 RPP actual coupling packet承担；ordered header只负责 ambient/no-mixing，不替代 coupling；
6. replacement 可以丢弃旧 \(R\)，但必须直接验收最终 full-ambient稳定子等式。

在这些字面前件下，状态汇总为：

```text
QUOTIENT SELECTOR Q                  INPUT: exact on full actual U\W(B)
LITERAL PULLBACK R                   PROVED: Stab_N(R)=H
ROOT / FULL AMBIENT                  RETURN R; no header needed
PROPER CHILD                         whole-component padding
PADDED SOURCE WEIGHT                 automatically >= 2
HET WEIGHT-ONE HEADER SEPARATION     PROVED
SAME-GROUND N<G                      set N as known ambient first
FINAL OUTER STAGE                    patch-or-replace
DIRECT R UNION HEADER                NOT REQUIRED
PROTECTED SAME-GROUND NEST           ELIMINATED
RECURSION CYCLE                      ABSENT by degree/queue rank
UNIVERSAL PROTECTED SELF-EMBEDDING   FALSE already at |B|=2, and unused
```
