# 用 two-edge Boolean packets 攻击 rooted four-layer bipartite coherent terminal

## 0. 裁决

设
\[
E_i\subseteq Q_L\times Q_R\qquad(i\in I,\ |I|=4)
\]
是 fully-equal mixed residual 中的四个非空、生成、两两边不交的 rooted 二分关系；`G` 逐层保持它们，`F/G\cong A_4` 按自然四点作用置换颜色。

对同一左端 `U` 上两条异色边
\[
(U,V)\in E_i,\qquad (U,V')\in E_j,
\]
确实可以在 **actual ground** 上形成
\[
(V\triangle V',p),\quad(V\cup V',p),\quad(V\cap V',p),
\quad(V\setminus V',p),\quad(V'\setminus V,p).
\]
这些构造：

1. `G`-不变；
2. 对颜色对作 `A_4`-协变；
3. 保留 literal root `p`；
4. 除空交集须删去外，都合法落在 strict rooted `W`；若需要固定 rank，可再按输出 rank 分层。

但是承重结论是负的：

\[
\boxed{\text{边不交只保证逐 occurrence 的 }V\ne V',
\text{不强迫任何聚合 Boolean packet 被 }A_4\text{ 移动。}}
\]

本文给出一个 actual-ground、Schurian、两 fibre 齐次的显式饱和反模型。在该模型中，四层是四个 `G`-edge orbits，`F/G\cong A_4` 自然置换四层，所有五类 two-edge Boolean packets 都与颜色对无关，因此全部 quotient-fixed。故 **two-edge symmetric-difference packets 不能无条件排除 coherent terminal**。

另一个必须修正的点是：即使某个无序色对 packet 不固定，也不能只由“`A_4` 作用在六个色对上”断言其稳定子必为 `C_2`。精确可能性为
\[
C_2,
\qquad V_4,
\qquad A_4,
\]
对应 packet 轨道大小 `6,3,1`。非固定分支仍足以与原 `C_3` component 横截组合，因为 `C_3\cap C_2=C_3\cap V_4=1`；但首先必须证明非固定，而边不交没有提供这一步。

---

## 1. 精确 rooted 记号

把顶点始终写成 literal rooted objects
\[
U=(A,p)\in Q_L,
\qquad V=(B,p)\in Q_R.
\]
若左右两侧底层 support 可能重合，可在二分 incidence 结构内部使用 side tags；Boolean 运算及最终 packet 必须投回实际未加 tag 的 support，并保留同一个 `p`。

对无序色对 `\alpha=\{i,j\}`，定义同左端 occurrence carrier
\[
\Omega_{ij}
=
\{(U,V,V'):(U,V)\in E_i,
 (U,V')\in E_j\}.
\tag{1.1}
\]
这里第一右端永远对应颜色 `i`，第二右端对应颜色 `j`。交换 `i,j` 会交换 `V,V'`。

定义以下 flat rooted packets：
\[
P^\triangle_{ij}
=
\{(B\triangle B',p):(U,(B,p),(B',p))\in\Omega_{ij}\},
\tag{1.2}
\]
\[
P^\cup_{ij}
=
\{(B\cup B',p):(U,(B,p),(B',p))\in\Omega_{ij}\},
\tag{1.3}
\]
\[
P^\cap_{ij,+}
=
\{(B\cap B',p):(U,(B,p),(B',p))\in\Omega_{ij},\ B\cap B'\ne\varnothing\},
\tag{1.4}
\]
以及有向差 packet
\[
P^{i\setminus j}_{ij}
=
\{(B\setminus B',p):(U,(B,p),(B',p))\in\Omega_{ij}\},
\tag{1.5}
\]
\[
P^{j\setminus i}_{ij}
=
\{(B'\setminus B,p):(U,(B,p),(B',p))\in\Omega_{ij}\}.
\tag{1.6}
\]

空交集本身不应伪装成 strict-`W` cell；可以如 (1.4) 删除，也可以把“交集为空”保留成一个单独的关系谓词。后者是 relation data，不是 rooted subset packet。

ordinary set union 忘掉 occurrence multiplicity与共同左端。所以下文先证明 packet 作为 flat set 的协变性；任何依赖“哪两个输出来自同一 `U`”的后续步骤，都需另加 occurrence decoder，不能从 (1.2)--(1.6) 的平面并集倒推。

---

## 2. `G`-不变性与 `A_4` covariance

令
\[
\pi:F\twoheadrightarrow F/G\cong A_4
\]
为颜色作用，并约定
\[
f(E_i)=E_{\pi(f)i}.
\tag{2.1}
\]

### 命题 2.1（逐 occurrence 协变）

对任意 `f\in F`，
\[
f(\Omega_{ij})=\Omega_{\pi(f)i,\pi(f)j}.
\tag{2.2}
\]

**证明。** 若 `(U,V)\in E_i` 与 `(U,V')\in E_j`，则
\[
(fU,fV)\in E_{\pi(f)i},
\qquad
(fU,fV')\in E_{\pi(f)j},
\]
且两条像边仍共享同一左端 `fU`。对 `f^{-1}` 应用同一论证得到反包含。`□`

### 命题 2.2（Boolean packet 协变）

地面置换与 Boolean 运算交换：
\[
f(B\star B')=fB\star fB'
\qquad
(\star\in\{\triangle,\cup,\cap,\setminus\}).
\tag{2.3}
\]
因此
\[
f(P^\star_{ij})
=P^\star_{\pi(f)i,\pi(f)j}
\tag{2.4}
\]
对 `\triangle,\cup,\cap` 成立；有向差满足
\[
f(P^{i\setminus j}_{ij})
=P^{\pi(f)i\setminus\pi(f)j}_{\pi(f)i,\pi(f)j}.
\tag{2.5}
\]
取 `g\in G=\ker\pi`，得到每个 packet 逐个 `G`-不变。

这一步是真正的 global invariance：不需要先选一个局部 `U` 再作 `G`-饱和；(1.1) 已经遍历整个 `G`-不变 edge relations。

---

## 3. strict-`W` 合法性及 rank 门槛

假设每条边的两个右端具有同一 root `p`，且
\[
p\notin B,
\qquad p\notin B'.
\tag{3.1}
\]
于是 `p` 不属于 `B,B'` 的并、交、差、对称差。所有非空输出都仍是实际 ground 上的 rooted subset `(C,p)`，而非抽象 side-tag object。

边不交在此给出一个精确但有限的结论。若 `i\ne j` 而同一 `U` 上有
\[
(U,V)\in E_i,
\qquad(U,V')\in E_j,
\]
则
\[
V\ne V'.
\tag{3.2}
\]
否则同一条边同时属于 `E_i,E_j`。所以
\[
B\triangle B'\ne\varnothing.
\tag{3.3}
\]
若所有右 support 都有相同大小 `h_R`，则 `B\ne B'` 还给出
\[
B\setminus B'\ne\varnothing,
\qquad B'\setminus B\ne\varnothing.
\tag{3.4}
\]
并集当然非空。交集则可能为空，必须使用 (1.4) 的非空切片。

由于 `p` 被排除，每个输出都是 `M` 的真子集。故在通常
\[
W(M)=\{(C,p):\varnothing\ne C\subsetneq M,
\ p\notin C\}
\]
意义下，(1.2)、(1.3)、(1.5)、(1.6) 均合法，(1.4) 在非空切片上合法。

### 3.1 固定 rank 与 nonmiddle 不是自动的

即使 `|B|=|B'|=h_R`，仍有
\[
|B\triangle B'|=2(h_R-|B\cap B'|),
\]
\[
|B\cup B'|=2h_R-|B\cap B'|,
\qquad
|B\setminus B'|=h_R-|B\cap B'|.
\tag{3.5}
\]
这些数可随 occurrence 改变。若下游 isolation 只对固定 rank `W_r(M)` 陈述，应定义
\[
P^\star_{ij}(r)=P^\star_{ij}\cap W_r(M).
\tag{3.6}
\]
rank 是 `F`-不变量，所以每个非空 rank slice 仍满足 (2.4)--(2.5)。

但不能只从边不交推出输出 rank 避开原 protected/middle rank。对称差或并集都可能恰落回 protected rank。故完整路线需要分别证明：

1. 某个非空 rank slice 被商移动；
2. 该 rank 确实属于可用的 nonmiddle isolation 范围。

本文第 6 节的反模型甚至把所有 Boolean 输出放在严格低于 parent rank 的层上，但它们仍全部 quotient-fixed；所以 rank 合法并不能补上 leakage 缺口。

---

## 4. 六个无序色对的稳定子：`C_2` 断言的精确修正

令
\[
\mathcal P=\binom I2,
\qquad |\mathcal P|=6.
\]
自然四点 `A_4` 在 `\mathcal P` 上传递。固定 `\alpha=\{i,j\}`，其集合稳定子为
\[
(A_4)_\alpha\cong C_2,
\tag{4.1}
\]
由同时交换 `i,j` 和另两个颜色的 double transposition 生成。

对任一无向 Boolean operation，协变映射
\[
\Phi_\star:\mathcal P\to\{\text{rooted packets}\},
\qquad
\alpha\mapsto P^\star_\alpha
\tag{4.2}
\]
是 `A_4`-equivariant。设
\[
H_\alpha
=\operatorname{Stab}_{A_4}(P^\star_\alpha).
\]
由 (4.1) 有
\[
C_2=(A_4)_\alpha\le H_\alpha\le A_4.
\tag{4.3}
\]
`A_4` 中包含该 `C_2` 的子群只有
\[
C_2,
\qquad V_4,
\qquad A_4.
\tag{4.4}
\]
因此 packet family 的像大小只有
\[
[A_4:H_\alpha]\in\{6,3,1\}.
\tag{4.5}
\]

结论：

- 六个 packet 两两不同 `\Longleftrightarrow H_\alpha=C_2`；
- 相对的两条 tetrahedron edges 发生系统碰撞时，可以只有三个 packet，此时 `H_\alpha=V_4`；
- 六个全相等时 `H_\alpha=A_4`，完全 quotient-fixed。

所以“某 pair packet 不 quotient-fixed”只能推出稳定子为 `C_2` **或** `V_4`，不能自动推出 `C_2`。

有向差以 ordered color pairs 为索引。`A_4` 在 12 个 ordered distinct pairs 上正则；索引稳定子为 `1`。但 flat packet equality 仍可扩大对象稳定子，甚至扩大到整个 `A_4`。索引作用正则不等于输出 packets 两两不同。

### 4.1 与原 `C_3` component 的条件式组合

原 natural-four component `z_i` 的商稳定子为点稳定子
\[
\operatorname{Stab}_{A_4}(i)\cong C_3.
\tag{4.6}
\]
若已找到一个非固定无序色对 packet，则其商稳定子为 `C_2` 或 `V_4`，而
\[
C_3\cap C_2=1,
\qquad
C_3\cap V_4=1.
\tag{4.7}
\]
因此在一个 **可恢复的 typed combination** 中，
\[
\operatorname{Stab}_F(z_i, P^\star_\alpha)=G.
\tag{4.8}
\]

若要把二元 typed object 扁平化成一个 ordinary uncoloured set，还须用不同 rank、side、rooted header 或其他内禀结构恢复两个 channel；否则只能得到
\[
\operatorname{Stab}_F(z_i\cup P^\star_\alpha)
\supseteq
\operatorname{Stab}_F(z_i)\cap
\operatorname{Stab}_F(P^\star_\alpha),
\]
不能无条件把等号逐 packet 展开。

(4.8) 是一个有效的 **条件式 closure lemma**，但它不证明非固定 packet 存在。

---

## 5. 为什么边不交没有强迫全局 leakage

边不交只给逐 occurrence 的局部信息
\[
V\ne V'.
\tag{5.1}
\]
而 packet equality 是聚合后的全局问题。例如
\[
P^\triangle_{ij}
=
\bigcup_U
\{(V\triangle V',p):V\in N_i(U),\ V'\in N_j(U)\}.
\tag{5.2}
\]

从 (5.1) 不能推出不同 `\{i,j\}` 的 (5.2) 不同。不同色对完全可能通过不同 occurrences 生成同一个 literal 输出全集。这里发生的是量词/边界丢失：
\[
\forall U\;N_i(U)\cap N_j(U)=\varnothing
\]
并不蕴含
\[
\bigcup_U \operatorname{Bool}(N_i(U),N_j(U))
\ne
\bigcup_U \operatorname{Bool}(N_r(U),N_s(U)).
\]
ordinary set union 既忘掉共同左端，也忘掉某个输出出现多少次。

下一节给出所有色对都饱和成相同输出全集的实际有限模型。

---

## 6. actual-ground 饱和反模型

### 6.1 抽象 incidence

令右标签集
\[
R=\{1,\dots,8\},
\qquad I=\{0,1,2,3\}.
\]
令 `L` 为所有 balanced colorings
\[
\varphi:R\to I,
\qquad |\varphi^{-1}(i)|=2\quad(i\in I).
\tag{6.1}
\]
于是
\[
|L|=\frac{8!}{(2!)^4}=2520.
\tag{6.2}
\]
定义完整二分图 `L\times R` 的四色分解
\[
(\varphi,r)\in E_i
\iff
\varphi(r)=i.
\tag{6.3}
\]
每个左点在每种颜色上度为 `2`；每个右点在每种颜色上度为
\[
\frac{7!}{1!(2!)^3}=630.
\tag{6.4}
\]
四层非空、生成、双正则、两两边不交，并覆盖 `L\times R`。

取
\[
G=\operatorname{Sym}(R)\cong S_8
\]
作用为
\[
(g\varphi)(r)=\varphi(g^{-1}r),
\qquad g(r)=gr.
\tag{6.5}
\]
`G` 保持每个 `E_i`。它在 `L`、`R` 以及每个 `E_i` 上都传递：对一条指定颜色 `i` 的 incident pair，只需把四个大小为 `2` 的颜色 fibre 分别送到目标 fibre，并把所选 `r` 送到目标所选点。

令一个独立 `A_4` 按自然四点作用后复合颜色：
\[
(a\varphi)(r)=a(\varphi(r)),
\qquad a(r)=r.
\tag{6.6}
\]
它与 (6.5) 交换。令
\[
F=G\times A_4.
\tag{6.7}
\]
则
\[
G\triangleleft F,
\qquad F/G\cong A_4,
\qquad a(E_i)=E_{a(i)}.
\tag{6.8}
\]
由 `G` 的 orbitals 得到的 completion 是 Schurian coherent configuration；`L,R` 分别是齐次 vertex fibres。因此这个模型确实通过“二 fibre coherent + 四个 `G`-edge orbits + natural `A_4` covariance”门槛。

### 6.2 嵌入 actual rooted ground

取互不相交的 ground atoms：

- root `p`；
- 左共同 padding `a_*`；
- 每个 `\varphi\in L` 一个左 atom `a_\varphi`；
- 右共同 padding `b_*`；
- 每个 `r\in R` 一个右 atom `b_r`。

定义
\[
U_\varphi=(\{a_*,a_\varphi\},p),
\qquad
V_r=(\{b_*,b_r\},p).
\tag{6.9}
\]
左右 supports 不交，且均为实际 rank-two rooted subsets。令
\[
z_i=
\{(\{a_*,a_\varphi,b_*,b_r\},p):\varphi(r)=i\}.
\tag{6.10}
\]
每个 parent support 是
\[
\{a_*,a_\varphi\}\sqcup\{b_*,b_r\}
\]
的唯一不交并，所以一条边恢复其 parent；四个 `z_i` 是 rank-four actual pointed `G`-orbits，并被 `F/G` 自然置换。其两个 multiplicity supports 正是 (6.9)，故 fully-equal projections 为共同 `Q_L,Q_R`。

`G,F` 按 (6.5)--(6.6) 置换带下标 atoms，并固定 `p,a_*,b_*`。所以这不是抽象 vertex naming：全部对象与 Boolean 输出都位于同一实际 ground。

### 6.3 所有色对的 Boolean packets完全相同

固定任意不同颜色 `i,j`。对任意不同 `r,s\in R`，都存在 balanced `\varphi` 使
\[
\varphi(r)=i,
\qquad
\varphi(s)=j.
\tag{6.11}
\]
因为指定这两个值后，余下六个位置只需分别补足颜色 multiplicities `1,1,2,2`。

于是对 **每一个** 无序色对 `\{i,j\}`，
\[
P^\triangle_{ij}
=
\{(\{b_r,b_s\},p):r\ne s\},
\tag{6.12}
\]
\[
P^\cup_{ij}
=
\{(\{b_*,b_r,b_s\},p):r\ne s\},
\tag{6.13}
\]
\[
P^\cap_{ij,+}
=
\{(\{b_*\},p)\},
\tag{6.14}
\]
\[
P^{i\setminus j}_{ij}
=P^{j\setminus i}_{ij}
=
\{(\{b_r\},p):r\in R\}.
\tag{6.15}
\]
右端均与 `i,j` 无关。因此所有 symmetric-difference、union、intersection 与两种 directed-difference packets 都被整个 `A_4` 固定。

这里 parent rank 为 `4`，而 (6.12)--(6.15) 的输出 ranks 分别为 `2,3,1,1`。所以它们全部是合法、非空、保根、严格低于 parent rank 的 actual strict-`W` packets。失败原因不是空集、rank collision 或 side tag，而纯粹是 flat aggregation saturation。

### 6.4 机械回归

用标准库枚举 `8` 点上的 `2520` 个 balanced colorings，逐个核对六个色对。输出为

```text
{'balanced_colorings': 2520,
 'edges_per_color': 5040,
 'pair_packet_size': 28,
 'difference_packet_size': 8,
 'right_color_degree': 630}
A4_TWO_EDGE_BOOLEAN_SATURATION_CHECK_OK
```

其中每个色对的 unordered endpoint-pair packet 都是全部 `\binom82=28` 对，每个 directed difference packet 都是全部 `8` 个右 atoms。

另一个独立枚举检查了 `A_4` 中包含固定色对稳定子 `C_2` 的全部 overgroups，并用 `S_8` 的相邻换位生成元直接遍历四个 edge orbits：

```text
pair_stabilizer 2 overgroup_orders [2, 4, 12]
edge_orbits [5040, 5040, 5040, 5040]
A4_STABILIZER_AND_G_ORBIT_CHECK_OK
```

Rethlas 外部 verifier 也被调用，但其 Codex backend 因 Azure endpoint 返回 `401 Unauthorized` 而以 HTTP 500 终止，未产生数学 verdict；本文不把该失败调用计作证据。

### 6.5 反模型的逻辑范围

该模型证明的是：

> 四层 `G`-edge orbits、自然 `A_4` covariance、coherent 两 fibre 齐次性、actual-ground rootedness、edge-disjointness 与 strict nonmiddle Boolean outputs，仍不足以强迫某个 two-edge Boolean packet 泄漏。

它不声称通过原大定理中所有可能的 full-powerset OE、全局 isolation 或 unique-component 条件；那些额外条件也许从其他 carrier 排除此模型。但如果要用这些额外条件关闭 terminal，必须明确指出它们如何阻止 (6.11) 的饱和，而不能把该结论归因于 edge-disjointness 本身。

---

## 7. 与最小 `K_{4,4}` one-factorization 的对照

在 `V_4`-translation 的 `K_{4,4}` 模型中，把右点编码成 singleton，则每个色对产生一个 perfect matching 的二点 packet。六个 tetrahedron edges 按三组 opposite pairs 碰撞，所以只有三个 symmetric-difference packets；其稳定子是 `V_4`，不是 `C_2`。

这个例子说明两点：

1. Boolean route 在某些 terminal 上确实会泄漏；
2. 即使泄漏，首先出现的也可为 orbit-size `3` / stabilizer `V_4`，直接反驳“非固定必为 `C_2`”的过强说法。

第 6 节的 balanced-coloring 模型再把这三个 packets 饱和成一个，说明从“有时泄漏”到“边不交强迫泄漏”之间缺少真正的 rigidity theorem。

---

## 8. 若要挽救该路线，所需附加门

以下任一条件可以成为后续目标，但都不是边不交的形式推论。

### 8.1 可恢复 occurrence packet

不要只保留输出 `B\star B'`，而保留一个能内禀恢复共同左端及两个输入的 typed frame。随后需证明 frame 可编译回 strict-`W` ordinary carrier，且 packet boundaries 在全 `F`-饱和后仍可恢复。

### 8.2 颜色对专属 witness

证明存在某个 literal output `C`，它只能由一类色对生成：
\[
C\in P^\star_{ij},
\qquad
C\notin P^\star_{rs}
\]
对某个 `\{r,s\}`。这正面排除第 6 节的全饱和机制。

### 8.3 bounded Boolean codegree

对输出 `C` 控制生成它的共同左端数、输入对数或色对数，并让该计数在实际 uncoloured carrier 中可读。仅知道 occurrence 存在不够，因为 flat set 不保存 multiplicity。

### 8.4 rank-profile separation

若不同色对的 Boolean 输出 rank spectra 不同，则某个 rank slice 会泄漏。但必须证明 spectra 不同；(6.12)--(6.15) 显示它们可以完全相同。

### 8.5 外加 OE/common-transporter 门

若原 ordinary OE 或 rooted OE 能直接读取异色二边 occurrence，而不仅是其 Boolean output，可以尝试从共同 transporter 矛盾关闭。但需明确处理
\[
\forall\text{ occurrence }\exists g
\quad\not\Rightarrow\quad
\exists g\ \forall\text{ occurrences}.
\]

---

## 9. Claim ledger

| 命题 | 状态 |
|---|---|
| two-edge Boolean outputs 位于 actual ground 并保留 root | **PROVED** |
| `G`-invariance | **PROVED** |
| natural `A_4` covariance | **PROVED** |
| `\triangle,\cup,\setminus` strict-`W` 非空合法 | **PROVED**；差集使用等 rank |
| `\cap` 自动非空 | **FALSE**；必须取非空切片 |
| 输出自动固定 rank | **FALSE**；须按 rank 分层 |
| 输出自动避开 protected/middle rank | **FALSE** |
| 非固定无序色对 packet 必有 `C_2` 稳定子 | **FALSE**；也可为 `V_4` |
| 非固定 packet 与原 `C_3` component 可在 typed level 横截到 `G` | **PROVED** |
| edge-disjointness 强迫至少一个 Boolean packet 泄漏 | **FALSE** |
| actual-ground coherent 饱和反模型存在 | **PROVED**；第 6 节 |
| two-edge symmetric difference 无条件排除 coherent terminal | **FALSE** |

---

## 10. 最短可引用结论

> 对 fully-equal rooted four-layer bipartite residual，同左端异色二边的对称差、并、交与差 packet 都是 actual-ground、保根、`G`-不变且 `A_4`-协变的；边不交保证异色右端不同，因此对称差与等 rank 两向差非空。可是 flat packet 聚合会忘掉共同左端与 multiplicity，边不交不强迫不同色对产生不同输出集合。无序色对 packet 的商稳定子可为 `C_2,V_4,A_4`，对应轨道大小 `6,3,1`；只有前两种才泄漏，并都与原 point-stabilizer `C_3` 横截。balanced `8`-point colorings 构造给出一个 actual-ground Schurian 反模型：四个 `G`-edge orbits 被 `A_4` 自然置换，而所有 Boolean packets 对六个色对完全相同，且输出 ranks `1,2,3` 均严格低于 parent rank `4`。故 two-edge symmetric-difference packets 不能仅凭 edge-disjointness 排除 coherent terminal；还需 occurrence decoder、专属 witness、Boolean codegree rigidity、rank-profile asymmetry 或更强 OE/common-transporter 门。
