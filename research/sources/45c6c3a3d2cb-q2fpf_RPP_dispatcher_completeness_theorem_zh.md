# `RPP-DISPATCHER-COMPLETENESS`：候选穷尽定理、良基性证明与失败封闭

## 0. 判决

令
\[
W(M)=\{(A,i):\varnothing\ne A\subsetneq M,\ i\notin A\},
\qquad S_M=\operatorname{Sym}(M),
\]
并设
\[
H=\operatorname{Cl}_{W(M)}(H)\le S_M.
\]
本文件对当前材料能支持的结论作如下区分。

1. **良基性已经可以无条件证明。** 只要 dispatcher 状态携带 canonical pending-obligation queues，而不是群结构的裸 orbit/block/strip 数，五元秩
   \[
   \mu(\mathfrak s)=(n,o,b,s,c)\in\mathbb N^5
   \]
   的字典序严格下降。
2. **候选 case tree 可以写成互斥形式。** transitive primitive/imprimitive、intransitive projection/Goursat、normal-core/generalized-Fitting first layer 的分支次序见 §§3–5。
3. **但按现有实物，不能诚实地把 dispatcher completeness 记为 CLOSED。** primitive pointed strict-closure 分类本身并不推出任意 projection-preserving actual Goursat seam 的 first effective section 必为
   \(A_6\)、\(C_2\)、\(C_3\) 或 core-free \(S_5^{\rm exc}<S_6\) source；此外，heterogeneous Kraft 的 mechanism-minor 分类并未给出从任意字面 signature 到三个已证 spectator replacement 的 actual stabilizer-preserving lift。

因此本文件证明的是下述**精确条件定理**，并把不能删除的两个群论桥列为明确失败义务：

\[
\boxed{
\textsf{RPP-SOURCE-EXTRACTION}
+
\textsf{HET-MINOR-LIFT}
\Longrightarrow
\textsf{RPP-DISPATCHER-COMPLETENESS}.}
\]

当前状态为

```text
LEXICOGRAPHIC WELL-FOUNDEDNESS                  PROVED
MUTUALLY EXCLUSIVE STRUCTURAL CASE TREE         PROVED
A6 SCOTT / S5-S6 / C2-C3 / QUOTIENT FIDELITY   AVAILABLE
RPP-SOURCE-EXTRACTION                           MISSING
HET-MINOR-LIFT                                  MISSING
RPP-DISPATCHER-COMPLETENESS                     NOT CLOSED
```

这不是把 O'Nan–Scott 名称当作证明；下文逐层写出需要的投影、核、Goursat 商与 generalized Fitting 分解。

---

## 1. 已冻结且可合法调用的输入

以下输入按其字面作用域使用。

### 1.1 Primitive terminal 与 strict-source inventory

已证 primitive pointed strict-closure inventory 给出四类 first strict endpoint：

1. natural \(A_m<S_m\)，新增 normal atom 为 \(C_2\)；
2. exceptional degree-six \(S_5^{\rm exc}<S_6\)，其 core 为 \(1\)，有效 source 为 \(S_6\)，包含 \(A_6\) 与 outer \(C_2\)；
3. \(\operatorname{PSL}(2,8)\triangleleft\operatorname{P\Gamma L}(2,8)\)，新增 atom 为 \(C_3\)；
4. degree-ten index-two row，新增 atom为 \(C_2\)。

若当前 action 本身 primitive 且 \(W\)-closed，则 primitive exact-\(W\) terminal直接结束，不需要递归。

### 1.2 已闭 relative terminals

- `A6-Scott`：对 \(A_6^I\) 的 projection-preserving Scott subdirect subgroup，private pair packets、四个 \(\operatorname{Out}(A_6)\) classes 及 Scott pair recovery 给一个单一 \(Z_{\rm Sc}\subseteq W\)，同时处理 diagonal、twisted diagonal、multi-strip 与 copy top。
- `S5/S6-two-sector`：一旦 actual endpoint extraction 给出 core-free \(S_5^{\rm exc}<S_6\)，两个 intrinsic marker sectors 的 full double-coset bank关闭全部 faithful \(S_6/J\) families。
- `Abelian-23`（即 Abelian `C2/C3` terminal）：在 full actual quotient carrier 上，每个 elementary abelian \(2\)-或 \(3\)-chief layer由 finite-Abelian affine-complement/fibre-cut terminal关闭，允许 nonnormal component stabilizer、linear top 与 cocycle。
- `GLOBAL-TO-QUOTIENT-FIDELITY`：若 \(U\trianglelefteq K\)、\(U\le H\le K\)，则 full quotient carrier \(Y=U\backslash W\) 上的 closure与原 action 精确对应；因此 quotient row不是新的递归调用。
- `W-NEST-equal`：单个 full equal-block ambient \(S_d\wr S_t\) 由大参数 patch或七个有限 replacement关闭。
- `W-NEST-heterogeneous`：对 product ambient，outsider 的 merge/swap/block-destroy 三分及 Kraft gate已证；三个最小 spectator families及 degree-five边界已有各自 replacement。

这些 terminal 只在其前件已经由 dispatcher 证明时可调用。

---

## 2. Canonical first-change state

### 2.1 状态数据

一个状态 \(\mathfrak s\) 包含：

- active ground set \(\Omega(\mathfrak s)\)，\(n=|\Omega(\mathfrak s)|\)；
- target \(H_{\mathfrak s}\le K_{\mathfrak s}\le S_{\Omega(\mathfrak s)}\)；
- 已冻结的 point-orbit partition、每个 transitive constituent 的 chosen minimal-block tree、local/top projections，以及已冻结的 Goursat links；
- 四个按 canonical 顺序排列的 pending queues：header/orbit、block/local-top、semisimple packet、solvable chief layer。

对 outsider \(g\in K_{\mathfrak s}\setminus H_{\mathfrak s}\)，置
\[
L=\langle H_{\mathfrak s},g\rangle.
\]
从上述有限有序数据中取第一个在 \(H_{\mathfrak s}\) 与 \(L\) 之间不同的 datum，称为 **first change**。若 earlier datum尚未冻结，就不允许越过它直接把后面的 difference命名为 first seam。

### 2.2 为什么 first change 唯一

队列由如下优先序构成：

1. point-orbit/header；
2. 当前 transitive node 的 block preservation；
3. top projection；
4. 按 block-orbit与坐标顺序排列的 proper local projections；
5. projection-preserving Goursat link；
6. link 内的 core/generalized-Fitting layer。

有限全序中的最小不同项唯一。因此同一 outsider不会同时属于两个 dispatcher rows。后文所谓“互斥”均指按此优先序分派，而不是声称一个群不能同时拥有多种结构。

---

## 3. 一级 case tree：transitive / intransitive

### 3.1 Transitive primitive：`P`

若 \(H_{\mathfrak s}\) 在 active ground 上 primitive，则任何 overgroup \(L\) 也 transitive且 primitive。调用 primitive \(W\)-closed terminal。该 row为 terminal。

### 3.2 Transitive imprimitive

固定 canonical chosen minimal block system \(\mathcal B\)。它的块大小 \(d\) 与块数 \(t\) 均严格小于 \(n=dt\)。

1. 若 \(g\) 不保存 \(\mathcal B\)，first change 为 block-destroying outer change，送入 `W_eq` 或 `W_het`。
2. 若 \(g\) 保存 \(\mathcal B\)，比较 top images
   \[
   H^{\mathcal B}\le L^{\mathcal B}\le S_{\mathcal B}.
   \]
   若严格，走 `T`，子次数为 \(t<n\)。
3. 若 top相同，依次比较 block stabilizer 在一个 block \(B\in\mathcal B\) 上的 local image
   \[
   H_B^B\le L_B^B\le S_B.
   \]
   第一处严格时走 `L`，子次数为 \(d<n\)。
4. 若 top与全部 local projections相同，difference只能位于这些投影之间的 subdirect coupling；走 `G`（§4）。

这里没有用“O'Nan–Scott 因而穷尽”。穷尽性只来自：一个保存 block system 的 permutation由 top image、各 local coordinates及它们之间的 subdirect compatibility决定。

### 3.3 Intransitive

写 target point-orbits为
\[
\Omega_1\sqcup\cdots\sqcup\Omega_r.
\]

1. 若 \(g\) 不逐个保存该 partition，first change 是真 merge或等大 whole-orbit permutation，走 `O/W_het`。
2. 若 \(g\) 逐个保存各 \(\Omega_i\)，比较投影
   \[
   \pi_i(H)\le \pi_i(L)\le S_{\Omega_i}.
   \]
   在第一处严格投影上作 component recursion；因 \(|\Omega_i|<n\)，次数严格下降。
3. 若所有投影相同，\(H<L\) 是 proper subdirect enlargement。把按顺序最早失效的左右 aggregate link写成 Goursat fibre product，走 `G`。

因此 intransitive row没有第四种可能：partition不保留、某投影改变、全部投影不变而 coupling改变三者按定义互斥且穷尽。

---

## 4. Projection-preserving Goursat row

冻结 first seam 前的全部数据。把最早改变的 link写成
\[
D=A\times_Q B
 =\{(a,b):\alpha(a)=\beta(b)\}
 <A\times B,
\]
其中 \(\alpha:A\twoheadrightarrow Q\)、\(\beta:B\twoheadrightarrow Q\)。左右可以是多轨道 aggregate；不得拆成逐端口 transporter。

置
\[
N=\ker\alpha,
\qquad M=\ker\beta.
\]
actual quotient carrier必须是 \(N\backslash X\) 与 \(M\backslash Y\)；在一个 pair fibre 上，diagonal seam 的 orbit由
\[
K_x\backslash Q/J_y
\]
参数化。这个 double-coset描述保留一个共同 transporter。

接下来取 first effective normal layer。精确做法是先商去在 full actual quotient carrier上平凡作用的 kernel，再对有效有限群 \(Q_{\rm eff}\) 取
\[
F^*(Q_{\rm eff})=F(Q_{\rm eff})E(Q_{\rm eff}),
\]
其中 \(F\) 是 Fitting subgroup，\(E\) 是 components 的 central product。按以下优先序：

1. 若 actual endpoint extraction得到 core-free
   \[
   S_5^{\rm exc}<S_6,
   \]
   走 `N`，由 core-free 性得到共同 quotient \(S_6\)，再调用 two-sector terminal。
2. 否则若 first noncentral normal layer位于 \(E(Q_{\rm eff})\)，把一个 top-conjugate isotypic packet整体取出。若其 simple type为 \(A_6\)，走 `S`，调用 `A6-Scott`；不得按 pairs递归。
3. 否则 first layer位于 solvable radical/Fitting部分。其 minimal normal section是 elementary abelian \(p\)-group；若 \(p=2\) 或 \(3\)，走 `A`，调用 affine terminal，并消费一个 chief layer。
4. 若出现别的 simple type或别的 prime，则现有 terminal inventory没有 row。

前三项互斥：`N` 由 nonnormal core-free endpoint geometry优先识别；去掉该 geometry后，generalized Fitting first layer要么有 component，要么在 solvable radical中；semisimple与solvable minimal normal layers不重合。

### 4.1 不能从 primitive 分类直接跳到前三项

primitive strict-source inventory只分类**已经抽取出的 primitive endpoint pair**。它本身不证明任意 actual projection-preserving seam必产生这样的 endpoint pair，也不排除抽象 Goursat quotient含 \(A_5\)、\(PSL(2,7)\) 等 simple section。

例如抽象群论允许
\[
\Delta(T)<T\times T
\]
对任意 nonabelian simple \(T\)。`A6-Scott` 只关闭 \(T=A_6\)，并不证明其他 \(T\) 不会成为 actual first-change state。要排除它们，必须有 §8.1 的 actual endpoint-extraction/provenance lemma。

---

## 5. Outer / `W-NEST` row

设 first change破坏 point-orbit header或 block ambient。规范 ambient写成
\[
K=\prod_a(S_{d_a}\wr S_{t_a}).
\]

1. 若只有一个 equal-block component，走 `W_eq`：满足数值 gate时用 arbitrary-offset patch；七个失败参数走 finite replacement。
2. 若有多个 heterogeneous components，outsider恰分为：
   - true point-orbit merge；
   - equal-size whole-orbit permutation；
   - point-orbit 内 block destroy。
3. sharpened owned-count Kraft sum小于 \(1\) 时，走 heterogeneous patch terminal。
4. gate失败时，现有 mechanism-minor分类把数值失败的最小 active skeleton归为
   \[
   S_m\times S_1,
   \quad S_m\times S_1\times S_1,
   \quad (S_2\wr S_2)\times S_m,
   \]
   或无 spectator 的七个 finite terminals。

前三种 outsider类别互斥且穷尽，因为一个 outsider或者不归一化 point-orbit partition，或者归一化但不逐 part固定，或者逐 part固定而在某 part破坏 block system。

然而“数值 summand有某个 mechanism-minor”不等于“原字面 signature的 target selector可由该 minor的 replacement拉回”。当前 spectator theorem只对三个字面 ambient给显式 header embedding；第三族甚至明确只接收 componentwise internal carrier \(W(B)\sqcup W(M)\)，不处理任意 cross-component subdirect target。故这里仍需 §8.2 的 minor-lift lemma。

---

## 6. 条件穷尽定理

> **定理 6.1（conditional `RPP-DISPATCHER-COMPLETENESS`）。**  假设：
>
> 1. primitive pointed strict-source inventory与 §1.2 的 terminals均按其 literal scope成立；
> 2. `RPP-SOURCE-EXTRACTION`：每个 projection-preserving actual first seam 的 first effective layer恰路由到 `N`、`S` 或 `A`；
> 3. `HET-MINOR-LIFT`：每个 Kraft-failing heterogeneous字面 signature恰路由到已证 spectator replacement、finite terminal或严格较小次数子状态。
>
> 则每个 first-change outsider恰落入以下一项：
>
> \[
> \boxed{
> P,\ T,\ L,\ O,\ N,\ S,\ A,\ W_{eq},\ W_{het}}
> \]
>
> 并分别到达 primitive terminal、strictly smaller-degree recursion、\(S_5/S_6\) two-sector terminal、\(A_6\) Scott terminal、Abelian \(C_2/C_3\) terminal、full/heterogeneous `W-NEST` terminal之一。

**证明。**

先按 target action 是 transitive还是 intransitive分支。transitive时再按 primitive/imprimitive分支；imprimitive时依次检查 block preservation、top projection、proper local projections，若均相同则只能剩 subdirect compatibility。intransitive时依次检查 point-orbit partition与各投影，若均相同则同样只能剩 subdirect compatibility。因此 §§3.1–3.3 穷尽所有 structural first changes，且按 canonical first-difference顺序互斥。

对 projection-preserving branch，Goursat lemma给 actual fibre product。商去平凡 action kernel后，假设 2 把 first effective layer恰分到 core-free exceptional endpoint、\(A_6\)-isotypic semisimple packet、elementary abelian \(2/3\)-chief layer三项，分别调用 `N,S,A`。global-to-quotient fidelity保证这些 quotient terminals 的 orbit-closed前件从 full carrier忠实下降，故不产生额外 constructor。

对 header/block-destroying branch，§5 的三分穷尽 outsiders。Kraft gate成功时 terminal；失败时假设 3给 spectator/finite terminal或较小次数子状态。故所有 rows都有 target，无遗漏。唯一性来自每一层均取 canonical first changed datum及固定优先序。\(\square\)

---

## 7. Lexicographic pending-obligation measure

### 7.1 定义

对 pending state定义
\[
\mu(\mathfrak s)=(n,o,b,s,c),
\]
其中：

- \(n\)：active ground degree；
- \(o\)：canonical header/orbit queue中尚未消费的 obligations数；
- \(b\)：chosen block/local/top decomposition queue中尚未消费的 obligations数；
- \(s\)：尚未送入 semisimple terminal 的 top-conjugate packets数；
- \(c\)：chosen invariant chief series中尚未消费的 nonzero Abelian layers数。

这些是**pending work counters**，不是群结构的裸计数。一个 transition可以在更右坐标新增任务，但必须删除最左侧当前 obligation。

### 7.2 Route-by-route 下降

| route | 递归行为 | 严格下降 |
|---|---|---|
| `P` | terminal | 无递归 |
| `T` | block-top problem | \(n'=t<n\) |
| `L` | proper local problem | \(n'=d<n\) |
| intransitive component | proper orbit/aggregate problem | \(n'<n\) |
| same-degree `O` normalization | 删除一个 header obligation | \(o'<o\) |
| same-degree block normalization | 删除一个 chosen block node | \(b'<b\) |
| `N` | two-sector terminal | 无递归 |
| `S` | 整个 semisimple packet一次 terminal 化 | terminal，或后继态 \(s'<s\) |
| `A` | 商去/冻结一个 nonzero chief layer | \(c'<c\) |
| equal/heterogeneous Kraft patch | terminal | 无递归 |
| finite replacement | terminal | 无递归 |
| spectator structural replacement | 只调用 proper child selectors | 每个子调用 \(n'<n\) |
| quotient fidelity | 行政变换 | 不是 recursive edge |
| patch/replacement composition | 行政/terminal | 不是 recursive edge |

特别地，Scott strip split可能增加裸 strip数，所以不能把 `#strips` 当下降量；它必须被视为一个 packet obligation的一次原子消费。

### 7.3 良基性证明

给 \(\mathbb N^5\) 取通常字典序。假设存在无限严格下降链。第一坐标 \(n\) 只能下降有限次，故某个尾段上恒定；在该尾段第二坐标 \(o\) 只能下降有限次，故再取尾段令其恒定。依次冻结 \(b,s\)，最后得到 \(c\in\mathbb N\) 的无限严格下降链，矛盾。因此 \(<_{\rm lex}\) 良基。

由 §7.2，每条真正 recursive edge严格降低 \(\mu\)，故不存在无限 dispatcher path。这个证明不依赖 terminal的数学正确性；它只证明一旦 row total，递归不会循环。

---

## 8. 当前缺少的具体群论引理

### 8.1 `RPP-SOURCE-EXTRACTION`（首要缺口）

需要证明以下 literal actual-carrier statement：

> 设 first projection-preserving seam为
> \[
> D=A\times_QB<A\times B
> \]
> 且此前 point-orbit、block、top与所有投影均已冻结。若 target在 full canonical \(W\)-carrier上 orbit-closed，则在 actual kernel-orbit Cartesian palette中存在一个 endpoint与一个实际 opposite fibre，使所得 first strict endpoint pair落入 primitive pointed strict-source完整表；并且：
> - nonnormal core-free情形恰为 \(S_5^{\rm exc}<S_6\)；
> - nonabelian normal first layer恰为 \(A_6^I\) 的一个完整 top-conjugate Scott packet；
> - 其余 minimal normal first layers恰为 elementary abelian \(2\)-或 \(3\)-groups；
> - endpoint extraction保持同一个 common transporter、两个 marker orientations及全局 nonempty boundary。

所需证明不能只引用“primitive classification”或“Scott lemma”。必须从所有 actual pair words上的 diagonal-vs-product orbit factorization
\[
Q=K_xJ_y
\]
推出一个**实际 endpoint strict pair**，并证明若对任意 endpoint都无 strictness，则 seam已经被 full \(W\)-orbit partition检测。现有 `S5` reduction只证明“若 endpoint是 \(S_5<S_6\)，则 \(Q=S_6\)”；`A6-Scott`只证明“若 semisimple base已是 \(A_6^I\)，则有 terminal”。二者均不证明该 extraction 的全称前件。

在该引理出现前，抽象候选
\[
\Delta(T)<T\times T
\]
对 \(T\not\cong A_6\) 没有被当前 case tree逻辑排除。

### 8.2 `HET-MINOR-LIFT`（outer totality 缺口）

需要证明：

> 对任意字面 heterogeneous ambient
> \[
> K=\prod_a(S_{d_a}\wr S_{t_a})
> \]
> 及任意 \(W\)-closed target \(H\le K\)，若 sharpened Kraft gate失败且某个 failing summand的 mechanism-minor属于三个最小 families之一，则存在一个 actual same-carrier、full-ambient stabilizer-preserving reduction：它或者直接给 exact replacement，或者只调用严格较小 degree 的 exact selectors，并由显式 header/decoder恢复原 \(H\)，包括所有跨 component Goursat/subdirect couplings。

“删除/合并 spectators”目前只是数值 mechanism-minor操作，不是群同态或 \(K\)-set embedding。要成为 dispatcher edge，至少必须给：

1. 一个实际的 subgroup/section map或等变 carrier map；
2. selector stabilizer的双向等式，而非 defect单调性；
3. 对重复同型 components、whole-orbit swaps及 cross-component diagonal coupling的 common-transporter保持；
4. 每个递归 child 的 degree严格小于原 degree。

现有三个 spectator replacement只证明三个字面 families；尤其 \((S_2\wr S_2)\times S_m\) 构造的 internal carrier是 \(W(B)\sqcup W(M)\)，其稳定子必按 componentwise数据读取，不能表示任意跨两端的 subdirect diagonal。故它不能自动处理例如 \((S_d\wr S_t)\times S_m\) 或带额外 heterogeneous spectators 的任意 coupled target。

---

## 9. 最终 case tree 与状态

```text
state (H <= K <= S_n), choose canonical first change
|
|-- H transitive
|   |-- primitive -------------------------- P  -> primitive terminal
|   `-- imprimitive, chosen blocks
|       |-- blocks destroyed --------------- W  -> equal/heterogeneous W-NEST
|       |-- top projection changes --------- T  -> recursion degree #blocks < n
|       |-- proper local projection changes  L  -> recursion degree block-size < n
|       `-- all projections same ----------- G
|
`-- H intransitive
    |-- orbit partition merged/permuted ---- O/W -> heterogeneous W-NEST
    |-- a proper projection changes -------- L   -> component recursion < n
    `-- all projections same --------------- G

G: actual Goursat seam A x_Q B
|
|-- core-free exceptional endpoint -------- N -> S5/S6 two-sector terminal
|-- semisimple first layer A6^I ------------ S -> A6 Scott terminal
|-- Abelian first layer (C2)^r/(C3)^r ------ A -> affine/fibre-cut terminal
`-- any other effective layer -------------- MISSING RPP-SOURCE-EXTRACTION

W_het:
|
|-- sharpened Kraft < 1 -------------------- heterogeneous patch terminal
|-- literal known spectator family --------- header-separated replacement
|-- finite equal-block/boundary ------------ finite replacement
`-- arbitrary signature with same minor ---- MISSING HET-MINOR-LIFT
```

所以当前最准确的结论是：

\[
\boxed{
\text{pending-obligation 良基性已证；case tree 的组合框架已互斥；}
\text{但 constructor coverage 与 heterogeneous terminal totality 仍各缺一个明确桥引理。}}
\]

在这两个引理落地前，不应把 `RPP-DISPATCHER-COMPLETENESS`、unconditional exact-\(W\) producer 或 `00/10` 标为 CLOSED。
