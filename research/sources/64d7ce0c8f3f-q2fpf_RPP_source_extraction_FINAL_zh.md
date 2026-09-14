# `RPP-SOURCE-EXTRACTION`（FINAL）：generic Scott 修复与 source-dispatcher completeness

## 0. 验收判决与作用域

令
\[
W(\Omega)=\{(A,i):\varnothing\ne A\subsetneq\Omega,
\ i\in\Omega\setminus A\},
\qquad H=\operatorname{Cl}_{W(\Omega)}(H)\le S_\Omega .
\]
这里 closure 指逐个保持每个 `H`-orbit 的最大群。

本稿修订旧版 `RPP-SOURCE-EXTRACTION` 中两个错误：

1. primitive pointed strict-pair 四行表只分类**已经到达 primitive endpoint 的 strict pair**，不能把内部 projection-preserving chief section 限成 `A6`；
2. “actual orbit split → already-known exact child”没有给单一无色 exact selector，也没有证明次数下降，因而不能作为递归边。

修订后的判决是

```text
RPP SOURCE-EXTRACTION DISPATCHER (projection-preserving scope)   CLOSED
ABELIAN CHIEF SOURCE                                            elementary abelian p
POINTED PRIMITIVE ENDPOINT PRIMES                               p=2 or 3
NONABELIAN CHIEF SOURCE                                         T^I, T arbitrary finite nonabelian simple
NONABELIAN ROUTE                                                GENERIC-NONABELIAN-SCOTT-W
ACTUAL ORBIT SPLIT -> UNKNOWN CHILD                             REMOVED
RECURSIVE SPLIT EDGES                                           strictly smaller degree
SAME-DEGREE SPLIT HANDLING                                      one atomic terminal call
CORE-FREE S5(exc)<S6 ENDPOINT                                   separate two-sector terminal
```

这里关闭的是 **RPP source-extraction / projection-preserving dispatcher completeness**。破坏 point-orbit header 或 chosen block system 的 outer `W-NEST`、以及独立的 heterogeneous `HET-MINOR-LIFT` 不在本定理量词内；本稿不据此越权宣称整个 `00/10` assembly 已关闭。

---

## 1. 两张表必须分开

### 1.1 Primitive pointed strict endpoints

对
\[
U<V\le \operatorname{Cl}_{W(\Lambda)}(U)
\]
且 `U` primitive，完整表仍是
\[
A_m<S_m,
\quad S_5^{\rm exc}<S_6,
\quad PSL(2,8)<P\Gamma L(2,8),
\quad 10T4<10T7.
\]
normal rows 的首个 Abelian effective source分别为 `C2,C3,C2`；唯一 nonnormal row是 core-free `S5^{exc}<S6`。所以**从 pointed primitive endpoint 回传的 Abelian prime只有**
\[
p\in\{2,3\}. \tag{1.1}
\]

### 1.2 Internal chief sections

projection-preserving Goursat link 在先取 effective core、再取 invariant chief series 后，一个 chief factor只能是
\[
E_j/E_{j-1}\cong
\begin{cases}
(C_p)^e, & p\text{ 为素数};\\
T^I, & T\text{ 为任意有限非阿贝尔单群}.
\end{cases} \tag{1.2}
\]
这是有限 minimal normal group 的标准二分。第二行中的 `T` **不能**由 primitive strict-pair 表缩成 `A6`。例如
\[
\Delta(A_5)<A_5\times A_5
\]
是合法的内部 Scott seam；它由 generic Scott packet关闭，而不是先伪造一个六点 `S5<S6` endpoint。

因此正确关系是：primitive 表限制 endpoint ghosts；chief 表分类内部 normal sections。两表不可拼成“所有 nonabelian chief factors 都是 `A6`”。

---

## 2. Canonical first-change 与严格下降分支

对 outsider `g\notin H` 置 `L=\langle H,g\rangle`，按以下固定次序取第一处改变：

1. point-orbit/header partition；
2. chosen block-system preservation；
3. top projection；
4. ordered proper local projections；
5. projection-preserving Goursat coupling；
6. effective core 后的第一条未消费 chief layer。

该顺序是有限全序，故分支互斥。

### 2.1 Intransitive

写 `H`-point-orbits 为 `Ω=⊔_r Ω_r`。逐个 orbit 被保持时，若第一处 projection 严格，则在 `Ω_r` 上递归，且
\[
|\Omega_r|<|\Omega|.
\]
若所有 projections 相同，difference 只能在 subdirect coupling，进入 §3；不把 coupling 叫作一个同次数 child。

### 2.2 Transitive imprimitive

固定 canonical nontrivial block system，块大小 `d`、块数 `t`，`n=dt`。

- top 严格：递归到 `t<n`；
- top 相同而 local projection 严格：递归到 `d<n`；
- top/local 全相同：difference 只在 wreath-base subdirect coupling，进入 §3。

### 2.3 Primitive

直接调用 primitive pointed exact terminal；这是同次数的一次 terminal，不是递归。

所以到达 Goursat row 以前，所有真正 recursive calls 都严格降低 ground degree。

---

## 3. `CORE BEFORE CHIEF`

设 canonical same-projection strict pair 为
\[
K<C.
\]
若 `K` 不正规，绝不书写不存在的 `C/K`。先取
\[
N=\operatorname{core}_{C}(K)=\bigcap_{c\in C}K^c,
\qquad N\trianglelefteq C,
\]
再在有效 quotient `C/N`（并商去 actual quotient carrier 的 action kernel）中选择 `C`-invariant chief series。每次只读取第一条未消费 factor，并按 (1.2) 分派。

这一步不能用“`K<C` 是 lattice cover”替代。有限 census 中两个 load-bearing sentinels 为：

- `(n,class)=(9,459)`：`|K|=162<648=|C|`，`K` 非正规且 pair 是 lattice cover；`|N|=54`，`C/N≅A4`，composition factors 为 `C3,C2,C2`；
- `(9,497)`：`|K|=324<1296=|C|`，同样非正规且为 lattice cover；`C/N≅S4`，factors 为 `C2,C3,C2,C2`。

`A4/S4` 都不是新 terminal type。它们在 core reduction 后逐 chief layer进入 Abelian route。此例同时证明：

```text
lattice cover  !=  one chief seam
nonnormal K<C  =>  core_C(K) first
whole C/core   !=  one source atom
```

---

## 4. 修正后的 chief dispatcher

### 4.1 Abelian chief factor

若 first factor 为 `(C_p)^e`，送入 finite-Abelian affine/fibre-cut terminal。该 terminal 本身对任意有限 Abelian translation group有效；在本 source-provenance 链中，若继续到 primitive pointed endpoint，(1.1) 强制实际 source prime为 `p=2` 或 `3`。top-conjugate copies组成一个 elementary Abelian chief packet，一次消费该 packet。

`A4/S4` sentinels 因而分别成为有限条 `p=2/3` Abelian terminal 调用，而不是未列 whole-quotient terminal。

### 4.2 任意 nonabelian chief factor

若 first factor 为
\[
B=T^I,
\]
其中 `T` 是任意有限 nonabelian simple group，立即调用

```text
GENERIC-NONABELIAN-SCOTT-W(T, primitive ports, twists, copy top)
```

不再检查 `T≅A6`。由 Scott lemma，`S=H∩B` 是 full diagonal strips 的直积；同 strip pair projection 是 automorphism graph `D_{ij}`，且所有这些 pair graphs恢复整个 `S`。

Generic Scott producer按每个 primitive `T`-port的 relation-group类型分派：

1. ordinary primitive relation action：graph header + ordinary relation lift；
2. natural `A_m`：actual marker-signature / chirality packet；
3. primitive finite nonrelation exception：actual `W` packet bank（nonabelian-simple额外行为 degree-nine `PSL(2,8)`）；
4. natural `A6` 的非几何 outer twists：actual `W12` 四 outer-class bank。

对 same-strip pairs 取具有内在 pair decoder 的 private packets并作普通无色并
\[
Z_{T,\mathrm{Sc}}=\bigcup_{i,j\text{ same strip}}P_{ij}\subseteq W(\Omega).
\]
Scott pair recovery与一次 common transporter 给出
\[
\operatorname{Stab}_{B}(Z_{T,\mathrm{Sc}})=S,
\qquad
\operatorname{Stab}_{BH}(Z_{T,\mathrm{Sc}})=H. \tag{4.1}
\]
这一次调用同时消费全部 top-conjugate strips、automorphism twists 与不同左右 aggregate 的 Goursat 写法。pair packets不是 recursive children。

### 4.3 Nonnormal endpoint

core-free `S5^{exc}<S6` 不是 normal simple chief factor，不得写成 `S6/S5`，也不混入 generic Scott。它继续走 full two intrinsic marker sectors 的 `S5/S6` terminal；若其后出现 `A6^I` normal layer，再回到 §4.2 的 generic Scott row。

---

## 5. 删除 “actual orbit split → unknown child”

设 atomic Goursat release 在一个 actual product fibre 上写成 diagonal-vs-product。其 orbits由
\[
K_x\backslash Q/J_y
\]
参数化；`Q=K_xJ_y` 当且仅当该 fibre不分裂。这个 double-coset criterion只负责确认 seam 在 actual carrier 上是否可见，并保留左右共用的同一个 transporter。

旧版在 `Q\ne K_xJ_y` 时写

```text
actual orbit split -> relative already-known exact child
```

这是无效边：一个 coloured orbit partition 可见，不自动产生单一无色 exact selector；而且 split 可留在原 ground degree。

修订后没有这条边。分派如下：

- 若 split 在 point-orbit projection、block top 或 proper local projection 已出现，调用对应 child；其 degree严格小于 `n`；
- 若所有这些 projections 已冻结，则 split 属于当前 same-projection effective chief release。先 `core before chief`，随后：
  - `(C_p)^e`：一次 Abelian terminal；
  - `T^I`：一次 generic Scott terminal；
  - core-free `S5^{exc}<S6` endpoint：一次 two-sector terminal。

actual split 是 terminal producer 的可见性/闭性输入，不再是一个 child 的名字。于是每个 split 只有两种合法出口：

\[
\boxed{
\text{strictly smaller-degree recursion}
\quad\text{or}\quad
\text{one same-degree atomic terminal}.}
\tag{5.1}
\]

不存在第三种 “actual split → unknown child”，也不存在 same-degree split recursion。

---

## 6. Source-dispatcher completeness 定理

> **定理（`RPP-SOURCE-EXTRACTION / DISPATCHER-COMPLETENESS`，projection-preserving scope）。** 设 point-orbit/header、chosen block、top 与 ordered local projections已按 canonical 顺序检查，并设 actual quotient fidelity保留 full two marker sectors、global nonempty boundary与一个 common transporter。则每个 first change 恰落入以下互斥行之一：
>
> 1. primitive exact terminal；
> 2. proper point-orbit / block-top / local child，且 degree严格下降；
> 3. core-free `S5^{exc}<S6` two-sector terminal；
> 4. elementary Abelian chief packet `(C_p)^e` 的 Abelian terminal；在 pointed primitive source ledger 中 `p=2,3`；
> 5. `T^I`（`T` 任意有限 nonabelian simple）的 generic Scott terminal。
>
> 不存在未路由 actual orbit split。

**证明。** canonical first-difference使 structural rows互斥。intransitive projection与 imprimitive top/local strictness给真小 support。若这些数据均不变，Goursat theorem穷尽剩余差异为 subdirect kernel/common-quotient改变。对任意 nonnormal `K<C` 先取 `core_C(K)`；在有效 quotient 的 invariant chief series中取第一条未消费 factor。有限 minimal normal group结构定理给 (1.2) 的穷尽二分。Abelian行调用 affine terminal；nonabelian行不再经 primitive endpoint反推，而对任意 `T` 调用 generic Scott theorem；core-free `S5<S6` 由其 nonnormal geometry优先分离。§5 把 actual split解释为这三个 producer的输入，而不是递归 constructor。因此没有其他 row。common-transporter、双 marker orientations及 nonempty boundary由 actual quotient fidelity与各 terminal合同保持。证毕。

---

## 7. 良基性与“同次数只 terminal 一次”

取 pending-obligation rank
\[
\mu=(n,o,b,s,c)
\]
按字典序，其中 `n` 是 active degree，`o,b` 是未消费 header/block queues，`s` 是未消费 semisimple packets，`c` 是未消费 Abelian chief layers。

- point-orbit/top/local child：第一坐标严格下降；
- canonical same-degree normalization：只消费最左 queue item，是行政步骤，不产生 child theorem调用；
- generic Scott：一次消费整个 top-conjugate `T^I` packet，terminal；
- Abelian route：一次消费当前完整 chief packet，terminal/replacement composition；
- `S5/S6` 与 primitive rows：terminal；
- quotient fidelity与packet union：行政组合，不是 recursive edge。

所以真正 recursive edges全部满足 `n'<n`；same-degree split只触发一次原子 terminal。`N^5` 的字典序良基，故不存在无限 dispatcher path。

---

## 8. `n≤10` 敌对普查与 direct verifier 验收

本轮重跑

```bash
python3 /home/azureuser/q2fpf_RPP_dispatcher_finite_adversarial_census_build.py
```

得到：

```text
subgroup conjugacy classes                         2632
strict pairs on literal W_n                       598
primitive strict                                  10
smaller orbit/top/local                           288 / 2 / 2
same-projection Goursat                           296
same-projection nonchief sentinels                7
same-projection nonnormal                         2
same-projection marker risks                      0
unrouted pairs                                    0
```

独立 direct verifier `q2fpf_RPP_dispatcher_finite_adversarial_census_verify.g` 不使用 subset-closure prefilter；它从 full `S_n` 开始，逐个相交 literal `W_n` 上所有 `K`-orbit 的 setwise stabilizers，并比较**子群本身**而不只比较阶。现存终止日志给：

```text
n=4:  DIRECT_VERIFY_PASS strict=1
n=5:  DIRECT_VERIFY_PASS strict=2
n=6:  DIRECT_VERIFY_PASS strict=10
n=7:  DIRECT_VERIFY_PASS strict=17
n=8:  DIRECT_VERIFY_PASS strict=58
n=9:  DIRECT_VERIFY_PASS strict=121
n=10: DIRECT_VERIFY_PASS strict=389
```

`n=1,2,3` 无 strict pairs；上列总和为 `598`。direct closure 重放覆盖全部 strict rows，随后 route reducer 得到 `unrouted=0`。重建后的稳定哈希为

```text
GAP source  4d738f5365ff7a66b84f96475f38d09a4fb23d17446758e54bfd9461984334ed
raw         e96dc8b561558524995c0c2fa6f94cb853b8d6bd589be888d5cdc8a402879f20
JSON        d8a4359792e7c6a7172f9325dc53902329fa39fef676fa2f0ab0af944e08ead8
```

另实际重跑 `gap -q verify_primitive_exception_witnesses.g`；十个 primitive finite-bank rows 全部返回 `exact=true`，包括 nonabelian-simple exception

```text
9/8 |G|=504 |O|=252 |Stab(O)|=504 exact=true
```

`A6` 四类 frame-safe `W12` bank 的脚本/输出哈希也保持为 `454f3e…` / `ca2ea3…`，四行均给 `NORMALIZER_ORDER=1440`、`base_stab_order=360`、`private_pair=true`（输出因 GAP 行宽把字段值换到下一行）。

有限结果不是全次数证明；它的用途是敌对验收 case implementation、钉住 `A4/S4` 的 core-before-chief失败模式，并验证 `598 strict / 0 unrouted`。任意次数的 completeness来自 §6 的结构二分与 generic Scott theorem，而不是从 `n≤10` 外推。

---

## 9. 最终 dispatcher

```text
canonical first change
|
|-- primitive --------------------------------> primitive exact terminal
|-- proper point-orbit projection ------------> child degree < n
|-- block top / proper local -----------------> child degree < n
`-- all projections frozen: Goursat
     |
     |-- take core_C(K), then effective chief series
     |
     |-- elementary abelian (C_p)^e ----------> Abelian terminal
     |      `-- pointed primitive provenance: p=2 or 3
     |
     |-- nonabelian T^I, T arbitrary ---------> GENERIC SCOTT terminal
     |      `-- all strips/twists/top packet at once
     |
     `-- core-free S5(exc)<S6 endpoint -------> two-sector terminal

actual orbit split:
     never an unnamed child;
     either it occurred on a strict smaller projection,
     or it is consumed by exactly one same-degree terminal above.
```

因此旧的 `ONLY-A6` semisimple inventory与 `actual split → unknown exact child` 分支均已撤销。修订后的 source dispatcher对 Abelian `p=2/3` primitive provenance、任意 nonabelian simple `T`、nonnormal core-free endpoint以及 nonchief `A4/S4` seams均有字面路由，projection-preserving scope 内 terminal totality 与良基性同时关闭。
