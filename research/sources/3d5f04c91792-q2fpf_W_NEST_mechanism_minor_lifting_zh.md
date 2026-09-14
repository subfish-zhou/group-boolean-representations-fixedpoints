# heterogeneous Kraft-exception 的 mechanism-minor lifting 定理

## 0. 结论与精确作用域

设
\[
 \Omega=\bigsqcup_{a=1}^r\Omega_a,
 \qquad K=\prod_{a=1}^rK_a,
 \qquad K_a=S_{d_a}\wr S_{t_a}\le S_{\Omega_a},
 \qquad |\Omega_a|=d_at_a,
\]
并把 \(d_a=1\) 或 \(t_a=1\) 规范化为 full-symmetric component。仍记
\[
 W(\Omega)=\{(A,i):\varnothing\ne A\subsetneq\Omega,
 \ i\in\Omega\setminus A\},
 \qquad (A,i)^g=(gA,gi).
\]

已知的 Kraft-exception mechanism-minors 是
\[
 S_m\times S_1,
 \qquad S_m\times S_1\times S_1,
 \qquad (S_2\wr S_2)\times S_m,                     \tag{0.1}
\]
以及无 spectator 的七个 terminals
\[
 (2,2),(2,3),(3,2),(2,4),(4,2),(2,5),(5,2).          \tag{0.2}
\]
本文证明：**(0.1) 的三个 spectator replacement 与 (0.2) 的七个
single-component replacement，沿实际 RPP/W-NEST 递归 selector 提升到每个派生的
heterogeneous Kraft failure。** 输出仍是同一个 literal \(W(\Omega)\) 上的一个无色
subset；不加点、不加颜色，也不要求把完整的 \(W(B)\)（更不要求把完整
\(W(\Omega)\)）复制到 header 外。每条非 terminal 递归边只编码实际调用所返回的
child exact selector，并严格降低 ground degree。

这里的量词必须读准确。定理覆盖的是由 authoritative RPP dispatcher 产生的
**exact-selector packets**：local/top child selectors、projection-preserving subdirect
coupling packets、Scott/affine terminal packets及其 ordered-component tags。它不声称：
给定任意 root-level \(Z\subseteq W(\Omega)\)，存在一个与非空 header 不交的
\(W(\Omega)\)-自嵌入。后一个过强命题受有限容量反例否定；本文根本不使用它。

---

## 1. weight-one 的统一 ordered-component/block header

### 1.1 有向图 header

在每个 \(\Omega_a\) 上固定 blocks
\(\mathcal B_a=\{C_{a,1},\ldots,C_{a,t_a}\}\)。在 \(\Omega\) 上定义有向图
\(\Gamma_K\)：对不同点 \(x,i\)，放弧 \(x\to i\) 当且仅当

1. \(x,i\) 位于同一个 block \(C_{a,j}\)；或
2. \(x\in\Omega_a,i\in\Omega_b\) 且 \(a<b\)。

令
\[
 U_K:=\{(\{x\},i):x\to i\text{ 是 }\Gamma_K\text{ 的弧}\}
 \subseteq W(\Omega).                                \tag{1.1}
\]
它完全位于 weight \(1\)。

### 1.2 header 的 full stabilizer

> **引理 1.1（ordered-component header）。**
> \[
> \operatorname{Stab}_{S_\Omega}(U_K)=K.             \tag{1.2}
> \]

**证明。** 稳定 \(U_K\) 等价于作为有向图 automorphism 稳定 \(\Gamma_K\)。图的强连通
分量恰为大小大于一的 blocks，加上 singleton blocks；同一 \(\Omega_a\) 内不同 blocks
之间没有任一方向的弧，而 \(\Omega_a,\Omega_b\)（\(a<b\)）之间所有弧都从前者指向
后者。因此：

* “两个强连通分量之间无弧”生成的极大等价类恰为同一个 component
  \(\Omega_a\) 内的 block 集；
* component quotient 是严格全序 \(1<\cdots<r\)，故没有非平凡 component
  permutation；
* 在固定 \(\Omega_a\) 内，automorphism 可任意置换每个 block 内的点，并可任意置换
  这些等大的 blocks，恰给 \(S_{d_a}\wr S_{t_a}\)。

退化情形也一致：一个 full-symmetric component 可看成一个 complete directed block；
singleton blocks 的同一无弧等价类给完整 symmetric action。故 automorphism group正是
\(\prod_aK_a\)。反向包含由定义显然。\(\square\)

这个 header 同时完成三件事：冻结 point-orbits 的**顺序**、冻结每个 imprimitive
block system，并排除同型 components 的 whole-component swap。它比逐 component 使用
不同 weight 更方便：所有 header atoms都留在唯一的 weight-one namespace。

---

## 2. 实际递归 selector 的 packet normal form

### 2.1 proper-child padding

若 \(B\subsetneq\Omega\) 是若干 ordered components 的 union，置 \(F=\Omega\setminus B\)。
定义
\[
 T_B:W(B)\longrightarrow W(\Omega),
 \qquad T_B(A,i)=(A\cup F,i).                         \tag{2.1}
\]
因为 \(i\in B\setminus A\)，像仍缺少 \(i\)，故属于 \(W(\Omega)\)。而且
\[
 A=(A\cup F)\cap B,                                  \tag{2.2}
\]
所以 \(T_B\) 单射。每个 \(k\in K\) 保持 \(B,F\)，故
\[
 T_B((A,i)^k)=T_B(A,i)^k.                             \tag{2.3}
\]
最后
\[
 \operatorname{wt}(T_B(A,i))=|A|+|F|\ge2.            \tag{2.4}
\]
所以 proper-child payload自动与 weight-one header 分离。

更一般地，实际 dispatcher 可使用 whole-component occupancy profile 作 tag。一个 tag
\(\tau\) 记录 marker component、哪些 ordered components 被完整填入第一坐标、哪些为
空，以及 RPP source/packet header。固定 \(K\) 后，这些 tag sectors
\(P_\tau\subseteq W(\Omega)\) 两两不交且逐个 \(K\)-不变。式 (2.1) 是“完整填入
\(F\)”这一最常用 tag。nested prefix、local/top source与 subdirect packet使用其他实际
occupancy profiles；关键不是把所有可能 profiles编码，而是只给本次递归实际返回的
有限 packet list分配互异 tags。

### 2.2 exact-selector packet contract

称一组数据
\[
 \mathscr D=(U_K;\,(P_\lambda,Z_\lambda)_{\lambda\in\Lambda})             \tag{2.5}
\]
为一个 **RPP exact-selector packet datum**，若：

1. \(U_K\) 是 (1.1) 的 ordered-component/block header；
2. 每个 \(P_\lambda\subseteq W(\Omega)\) 位于 weights \(\ge2\)，所有
   \(P_\lambda\) 两两不交且逐个 \(K\)-不变；
3. \(Z_\lambda\subseteq P_\lambda\) 是以下两类之一：
   * **child packet**：某个严格较小 ground \(B_\lambda\subsetneq\Omega\) 上的 actual
     exact selector 经 (2.1) 或其 tagged whole-component-padding 版本推入；
   * **terminal coupling packet**：RPP 对 projection-preserving Goursat/Scott seam、
     affine chief layer或 finite endpoint直接在 actual marker/occupancy sector中输出的
     single binary packet；它不是同次数递归调用；
4. 若
   \[
   Z_{\rm rec}:=\bigcup_{\lambda\in\Lambda}Z_\lambda,                   \tag{2.6}
   \]
   则 packet compiler 的 exactness 合同为
   \[
   \operatorname{Stab}_K(Z_{\rm rec})=H.                               \tag{2.7}
   \]

第 4 条不是把各 component 独立相交的错误假设。direct-product local packets只编码
projection；真正的 subdirect coupling 由专门的 RPP packet编码。因为 tag sectors逐个
\(K\)-不变，\(k\in K\) 稳定并集当且仅当逐个稳定 packets；于是 local/top、coupling、
chief-layer与 finite packets 的稳定子交正是 RPP 所计算的目标 \(H\)。特别地，diagonal
或 twisted diagonal不会被误写成两个 projection stabilizer 的直积。

### 2.3 为什么这里没有容量障碍

对 child packet，实际搬运的是 \(W(B_\lambda)\) 或其实际 selector orbit carrier，且
\[
 |B_\lambda|<|\Omega|.                                                    \tag{2.8}
\]
对 terminal coupling packet，producer直接在分配给它的 actual sector中输出一个 subset，
没有调用映射 \(W(\Omega)\hookrightarrow W(\Omega)\setminus U_K\)。因此本文从未要求
\[
 W(\Omega)\hookrightarrow W(\Omega)\setminus U_K,                         \tag{2.9}
\]
也不与 protected-header 的鸽巢反例冲突。

---

## 3. mechanism-minor lifting 的核心稳定子定理

> **定理 3.1（same-carrier packet lifting）。**
> 设 \(H\le K\) 的 RPP 递归返回一个满足 §2 合同的 exact-selector packet datum。令
> \[
> Z^\uparrow_H:=U_K\cup Z_{\rm rec}\subseteq W(\Omega).                  \tag{3.1}
> \]
> 则
> \[
> \boxed{\operatorname{Stab}_{S_\Omega}(Z^\uparrow_H)=H.}                \tag{3.2}
> \]

**证明。** 取
\(g\in\operatorname{Stab}_{S_\Omega}(Z^\uparrow_H)\)。full symmetric action保持
\(|A|\)，而 \(U_K\) 完全位于 weight \(1\)、\(Z_{\rm rec}\) 完全位于 weights
\(\ge2\)，故
\[
 U_K^g=U_K.                                                               \tag{3.3}
\]
由引理 1.1，\(g\in K\)。此后 \(g\) 逐个保持所有 tag sectors \(P_\lambda\)，所以
\[
 (Z^\uparrow_H)^g=Z^\uparrow_H
 \iff Z_\lambda^g=Z_\lambda\quad(\forall\lambda)
 \iff g\in\operatorname{Stab}_K(Z_{\rm rec})=H.                         \tag{3.4}
\]
反向包含也逐项成立：\(H\le K\) 稳定 \(U_K\)，并由 (2.7) 稳定
\(Z_{\rm rec}\)。故 (3.2) 成立。\(\square\)

值得强调，(3.4) 是 full stabilizer 的元素级双向证明；没有把
\(N_{S_\Omega}(K)\) 当作 \(K\)，也没有从群阶相等猜 exactness。

---

## 4. mechanism-minor 操作的严格降次数实现

mechanism-minor 分类允许：删除 spectators、把多个 spectators收缩为一个 symmetric
spectator、降低 active symmetric orbit到 fixed point、把 block-destroy active
component降到 \((2,2)\)。现在反向逐项提升。

### 4.1 恢复一个被删除的 spectator

设 parent ground 为 \(\Omega=B\sqcup C\)，其中 \(C\ne\varnothing\) 是要恢复的 ordered
spectator component。旧递归 selector位于 \(W(B)\)，经
\[
 (A,i)\longmapsto(A\cup C,i)                                             \tag{4.1}
\]
推入 parent。其 child degree满足
\[
 |B|=|\Omega|-|C|<|\Omega|,                                              \tag{4.2}
\]
且像 weight至少 \(|C|+1\ge2\)。spectator自身的 local selector在 \(W(C)\) 上计算，
同样有 \(|C|<|\Omega|\)，再由另一 marker-sector tag推入。若目标不是 projections 的直积，
额外加入 RPP subdirect coupling packet；该 packet 是当前 seam 的 terminal packet，而不是
一个 degree \(|\Omega|\) 的递归自调用。定理 3.1 完成 full-ambient pullback。

### 4.2 把 contracted symmetric spectator重新拆成多个 ordered components

设 spectators 的 union 为
\[
 S=C_1\sqcup\cdots\sqcup C_q,
 \qquad m=|S|.
\]
mechanism minor只保留 \(S_m\)。反向提升时，在严格较小 ground \(S\) 上递归构造实际
spectator subgroup、其 local/block数据及内部 RPP couplings 的 exact selector；因为 active
skeleton非空，
\[
 m<|\Omega|.                                                             \tag{4.3}
\]
parent 的 header (1.1) 把 \(C_1,\ldots,C_q\) 的次序及各自 block systems全部恢复，
child selector经 active component作为 whole-component padding推入 weight \(\ge2\)。
active--spectator 之间如有 subdirect coupling，再由一个 actual RPP packet读取共同
selector/共同 transporter。故“收缩 spectators”在证明树中不是同次数替换，而是一个
次数 \(m<n\) 的 child。

### 4.3 从 fixed active point恢复 \(S_k\)

第一 mechanism minor 的 active skeleton是一个 fixed point。对派生族
\(S_k\times S_m\)（以及再附加 spectators），在 active ground \(C\)、\(|C|=k\) 上递归
计算 local exact selector；其次数 \(k<n\)。base \(S_m\times S_1\) replacement所承担的
outer merge skeleton，被 parent 的 ordered header承担；\(C\)-local selector、
其余 spectator selector及所有 coupling packets进入互异 marker/profile sectors。
因此并没有把一个 fixed point“膨胀成 \(k\) 个不可区分点”而丢失内部 subgroup信息。

### 4.4 从两个 fixed active points恢复两个等大 active components

swap mechanism minor的两个 active parts先降为两个 fixed points。恢复大小 \(k\) 的两个
components时，两个 local/top child均有 degree \(k<n\)；ordered header中的全序弧把它们
逐个命名，即使二者同型、同大小，也不允许 whole-component swap。若目标允许某个受控
swap或 diagonal coupling，它不应由删除 header实现，而由相应 RPP top/coupling packet
精确重新加入。于是 parent 内稳定子仍由 (2.7) 决定，而 full ambient outsider先被
header压回 \(K\)。

### 4.5 从 \((2,2)\) 恢复一般 \((d,t)\)

block-destroy minor把 active imprimitive component降到 \(S_2\wr S_2\)。反向提升时，在
active ground \(C\)、\(|C|=dt<n\) 上调用 single-component W-NEST：

* 若 \((d,t)\) 满足大参数 Kraft gate，保留 child offset并 patch；
* 若 \((d,t)\) 属于 (0.2)，丢弃 child offset并调用已验证的 finite replacement；
* \((2,2)\) 正是第三 spectator base replacement的 active terminal。

得到的 child exact selector通过其他 components的 whole-component padding推入 parent。
parent header冻结 \(\mathcal B_C\)，所以 full ambient block-destroy outsider不能把 child
packet与别的 component混合。若 active component与 spectators有 subdirect coupling，仍由
RPP coupling packet处理，而不是假设 target 为 direct product。

综上，每次反向 mechanism-minor 操作都只有三种边：
\[
 \boxed{\text{strict smaller-degree child}\quad/\quad
        \text{RPP terminal packet}\quad/\quad
        \text{seven finite terminal}.}                                  \tag{4.4}
\]
不存在同一 ground degree 的 recursive self-call。

---

## 5. 全部派生 Kraft failures 的提升定理

> **定理 5.1（heterogeneous Kraft-exception mechanism-minor lifting）。**
> 设 heterogeneous signature \(K=\prod_a(S_{d_a}\wr S_{t_a})\) 的 sharpened
> elementwise arbitrary-offset Kraft gate失败，且目标 \(H\le K\) 是当前 RPP/W-NEST
> 节点的 actual \(W\)-closed target。假设已验收的 RPP producers 对每条
> projection-preserving seam输出 §2 的 tagged single binary coupling packet（包括
> affine、Scott及 nonnormal packets）。则存在
> \[
> Z_H\subseteq W(\Omega),
> \qquad \operatorname{Stab}_{S_\Omega}(Z_H)=H.                           \tag{5.1}
> \]
> 构造不保留失败 Kraft gate处的 arbitrary offset，而是在同一 carrier 上递归
> replacement。

**证明。** mechanism-minor 分类先把失败 summand唯一路由到 true merge、equal-size
whole-orbit permutation、internal block destroy之一；无 spectator时路由到且仅路由到
七个 single-component terminals。

有 spectator时，三类的最小 active skeleton分别为 (0.1)。对最小 skeleton使用已知三个
base spectator replacements。然后按 mechanism-minor reduction的逆序恢复：每次删去的
spectator用 §4.1，contracted spectator family用 §4.2，提高 active symmetric参数用
§§4.3--4.4，提高 block参数用 §4.5。所有 local/top/spectator递归调用的 ground都是
parent 的真子集，故 degree严格下降；projection-preserving seam由 RPP packet一次消费，
不递归回 parent。

对 degree作强归纳即可终止。归纳产物满足 §2 packet contract；最后调用定理 3.1，得到
(5.1)。\(\square\)

### 5.2 典型派生族

该定理立即覆盖：

* \(S_k\times S_m\) 及其任意多个 ordered spectator components；
* \(S_k\times S_k\times S_m\) 的 swap residual，包括受控 component-top 与 diagonal
  coupling；
* \((S_d\wr S_t)\times S_m\)，以及 active wreath component外再附加任意多个
  full-symmetric或imprimitive spectators；
* 多个重复同型 components：header冻结其顺序，RPP packet编码实际允许的 copy-top或
  subdirect coupling；
* 混合 local/top/affine/Scott packets：只要 producer给 actual tagged single selector，
  outer lifting不需要知道其内部群论实现。

所以“所有派生 family”不是指字面 signatures只剩三条；字面上有无穷多条。准确结论是：
它们没有新的 outer-recovery mechanism，且全部由三个 base skeleton、七个
single-component terminals、严格小次数 child selectors与 RPP coupling packets提升。

---

## 6. 良基性与 full-stabilizer exactness 的汇总

取 dispatcher 秩
\[
 \rho=(n,h,b,s,c)\in\mathbf N^5,                                         \tag{6.1}
\]
其中 \(n\) 是 ground degree，后四项分别是 canonical pending
header、block、semisimple packet与chief-layer obligations。则：

1. local/top/component/spectator child令第一坐标 \(n\) 严格下降；
2. same-degree ordered header消费一个 pending header；
3. block header消费一个 pending block；
4. RPP coupling/Scott packet一次消费整个 pending packet；
5. affine step消费一个 chief layer；
6. Kraft patch、base replacement与七个 census均为 terminal。

故不存在无限递归链。最终稳定子链逐字为
\[
\begin{aligned}
 g\in\operatorname{Stab}_{S_\Omega}(U_K\cup Z_{\rm rec})
 &\overset{\rm weight}{\Longrightarrow}U_K^g=U_K\\
 &\overset{(1.2)}{\Longrightarrow}g\in K\\
 &\overset{\rm tags}{\Longrightarrow}
      Z_\lambda^g=Z_\lambda\quad(\forall\lambda)\\
 &\overset{\rm RPP\ exactness}{\Longleftrightarrow}g\in H.
\end{aligned}                                                            \tag{6.2}
\]
反向包含逐项显然。因此每次拉回后的稳定子是在完整 \(S_\Omega\) 中 exact，而不只是在
nested ambient 中 exact。

---

## 7. 与过强 full-carrier embedding 命题的边界

本定理不撤销以下反例：非空 protected header存在时，不可能有 injection
\[
 W(\Omega)\hookrightarrow W(\Omega)\setminus U_K.                         \tag{7.1}
\]
四点 \(S_2\times S_2\) diagonal selector也说明，只并列 local component selectors无法
表达一般 subdirect subgroup。

本文避开两端障碍的方法分别是：

* **不注入完整 \(W(\Omega)\)**：只搬运真子 ground上的 child selector，或直接使用
  actual RPP terminal packet；
* **不把 coupling伪装成 direct product**：projection packets之外必须加入 subdirect
  coupling packet，ordered header只负责 no-mixing，不负责替代 coupling。

因此可安全引用的是 theorem 5.1 的“actual recursive selector”版本；不可引用的是
“任意 root selector 的 header-disjoint faithful self-embedding”。

---

## 8. 对 W-NEST proof tree 的最终接口

```text
heterogeneous signature, Kraft gate fails
  |
  |-- no spectator, r=1
  |     `-- exactly seven full-wreath replacements
  |
  `-- spectator present
        |-- true merge  -> base S_m x S_1
        |-- equal swap  -> base S_m x S_1 x S_1
        `-- block break -> base (S2 wr S2) x S_m
                |
                `-- reverse mechanism-minor reductions
                      - ordered weight-1 component/block header
                      - strict smaller-degree child exact selectors
                      - marker/occupancy sector tags
                      - RPP subdirect/Scott/affine coupling packets
                      - full S_Omega stabilizer pullback
```

状态可记为：

```text
THREE BASE SPECTATOR REPLACEMENTS                 INPUT / ACCEPTED
SEVEN r=1 FULL-WREATH TERMINALS                   INPUT / ACCEPTED
ORDERED-COMPONENT/BLOCK HEADER                    PROVED
PROPER-CHILD PADDING AND DEGREE DROP              PROVED
RPP PACKET-PRESERVING OUTER LIFT                  PROVED
DERIVED HETEROGENEOUS KRAFT FAILURES              CLOSED (relative to stated RPP producer contract)
ARBITRARY FULL-W CARRIER SELF-EMBEDDING            NOT CLAIMED / FALSE
```

最后一行是必要的量词护栏，不削弱前一行：Kraft-exception branch所需的对象是实际递归
selector packets，而不是任意 full-carrier offset。