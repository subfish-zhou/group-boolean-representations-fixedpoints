# R1265：Boolean ground-DP cycle blocks 的闭合

**日期：** 2026-09-04  
**范围：** 中文纯理论；承接 R1246–R1248 与 R1258。  
**目标：** 对 genuine cycle block 上由 actual ground permutations 给出的 correspondence edges 作精确归约；分离 equality-holonomy、DP noncover、unary pin 与 complement pairing，并给出 cycle escape 或唯一的 Boolean odd-cycle terminal。

---

## 0. 结论先行

令 `Ω` 为有限非空 ground，

\[
0=\varnothing,\qquad \top=\Omega,
\]

并令 cycle vertices 为 `i∈Z/mZ`。在 vertex `i` 上取一个 Boolean list `L_i⊆2^Ω`，每条有向边 `i→i+1` 的 transport 为某个 actual ground permutation `ρ_i` 的限制

\[
\phi_i(a)=a^{\rho_i}:L_i\overset\sim\longrightarrow L_{i+1}.
\tag{0.1}
\]

因此

\[
\phi_i(0)=0,
\qquad \phi_i(\top)=\top,
\qquad \phi_i(a^c)=\phi_i(a)^c.
\tag{0.2}
\]

本文把这种 system 称为 **ground-derived DP cycle（GDP cycle）**。Edge bad event 是

\[
E_i=\{z:z_{i+1}=\phi_i(z_i)\}.
\tag{0.3}
\]

若 unary bad pins 已先删除，记实际允许 list 为 `A_i⊆L_i`。核心裁决如下。

1. **Holonomy 是 actual ground product。** 以 vertex `0` 为根，
   \[
   \mu=\phi_{m-1}\circ\cdots\circ\phi_0,
   \qquad
   \Pi=\rho_0\rho_1\cdots\rho_{m-1},
   \tag{0.4}
   \]
   其中 right-action 约定下 `μ(a)=a^Π`。故 `μ(\top)=\top`。同时满足全部 equality edges 的 sections 与 `Fix(μ)` 一一对应；包含一个 top 值的 section必为统一 top section。
2. **Even cycle 由 top/non-top shore cut 直接逃脱。** 若一个 parity shore 允许 `top`，另一 shore每点允许某个 non-top 值，则 alternating top/non-top assignment避开全部 edges。这正是 R1247 fixed-anchor bipartite mismatch 在 cycle block 上的特化。
3. **Odd cycle 只需打开一条 non-top defect edge。** 选一条 edge `j→j+1`；把它两端置于 non-top sector，其余 vertices 按 top/non-top 交替。除该 edge 外全部 edges因 sector mismatch自动失败。若可选
   \[
   a_j∈A_j\setminus\{\top\},\qquad
   a_{j+1}∈A_{j+1}\setminus\{\top\},
   \qquad a_{j+1}\ne\phi_j(a_j),
   \tag{0.5}
   \]
   且其余 non-top positions非空，就得到 common cycle escape。
4. **精确 terminal 只有 ordinary odd binary cycle。** 假设每个 `A_i` 都含 `top` 且 `|A_i|≥2`。若没有 assignment 同时避开全部 `E_i`，则必有
   \[
   A_i=\{\top,a_i\},
   \qquad \phi_i(a_i)=a_{i+1}
   \quad(\forall i),
   \qquad m\text{ odd}.
   \tag{0.6}
   \]
   反之 `(0.6)` 确实不可解。换言之，actual ground transports固定 top，消除了任意 DP 2-cover 的 twisted even-cycle terminal；剩下的恰是 gauge 后的 ordinary odd cycle `C_{2k+1}`。
5. **Unary pins 的作用必须按 polarity 写清。** 若 pin event 是 `{z_i=top}`，为了同时逃离它必须取 `z_i≠top`，即强迫 non-top；它可指定 odd-cycle 的 non-top defect位置，但不自动提供 `(0.5)`。若 pin event是 `{z_i=c}`、`c≠top`，逃离该 pin并不强迫 non-top，因为 top仍可用。
6. **Complement pairing 不产生独立第二 cycle。** 在 proper palette上，target complement给 chart equivalence `D_i`; paired cycle transports与原 cycle共轭，holonomy为 `D_0 μ D_0^{-1}`。Equality、escape与 terminal逐字同步。由于 `D_i(top)=0` 不在 nowhere-zero local factor，complement不能复制 top sector，也不能把 odd terminal形式地变成 even escape。

因此 sharp closeout 是

\[
\boxed{
\text{GDP cycle block}
\Longrightarrow
\begin{cases}
\text{even top/non-top shore-cut escape},\\
\text{odd one-edge non-top defect escape},\\
\text{或精确 ordinary odd binary terminal }(0.6).
\end{cases}}
\tag{0.7}
\]

这里的 terminal 是 actual whole-list DP terminal；它不是仅由一组 selected equations 或 construction-time charts 宣称出来的 shadow。

---

## 1. Typed model 与三道防火墙

### 1.1 Genuine binary edge

一条 edge 必须连接两个实际可写 variables。它保存：

- actual source-orbit ports `q_i,q_{i+1}`；
- representative/chart transports；
- ground element `ρ_i`；
- 对 actual lists 的双射 `(0.1)`；
- bad event `(0.3)` 在同一个 final patch family中的 whole interpretation。

R1247 的 fixed-baseline ZN/NZ failed atom不满足这一点：其 nonzero endpoint frozen，故方程

\[
z_{i+1}=\phi_i(z_i)
\]

在原 variable-zero carrier中退化为一枚 unary pin。只有 ZZ row 或明确扩大的 two-variable edit grammar 才能产生 genuine binary GDP edge。故在应用本文之前必须先做 typing：

\[
\boxed{\text{mixed fixed-baseline atom}=\text{unary pin},\quad
\text{not a cycle edge}.}
\tag{1.1}
\]

### 1.2 Actual ground transport，不是任意 matching

`φ_i` 不能只是同基数 lists 之间任选的 bijection。必须来自同一个 ground permutation action。于是 top 的唯一原像仍是 top：

\[
\phi_i(a)=\top\iff a=\top.
\tag{1.2}
\]

因此 proper sector

\[
P_i:=A_i\setminus\{\top\}
\tag{1.3}
\]

沿任何 edge与 top sector不混合。本文所有 sector arguments只使用 `(1.2)`；rank、intersection 与 complement structure是进一步可用但非必要的 Boolean信息。

### 1.3 Selected edge 与 whole owner event

一个 owner `H` 可在其完整 covariance ledger中给出多条 edges/unary rows。本文证明的是：若一个 cycle block的 bad events确实就是 `(E_i)` 加明示 unary pins，则何时其并不覆盖 product。它不允许从

\[
\text{某个 }h_i∈H_i\text{ 给一条 selected equality}
\]

跳到

\[
H_i\le\operatorname{Sym}(F_z).
\]

最终用于 exactness时，仍须在构造出的同一个 assignment上 replay 每位 owner的全部 rows、duplicate owners 与 packet-external owners。

---

## 2. Holonomy product 与 top section

### 2.1 Chronological product

定义 path transports

\[
\Theta_0=\mathrm{id}_{L_0},
\qquad
\Theta_i=\phi_{i-1}\circ\cdots\circ\phi_0:L_0\to L_i
\quad(1≤i<m).
\tag{2.1}
\]

闭路 composite 为

\[
\mu=\phi_{m-1}\circ\Theta_{m-1}:L_0\to L_0.
\tag{2.2}
\]

若 target 采用 right action，则

\[
\Theta_i(a)=a^{\rho_0\cdots\rho_{i-1}},
\qquad
\mu(a)=a^{\Pi},
\qquad
\Pi=\rho_0\cdots\rho_{m-1}.
\tag{2.3}
\]

这既固定乘积顺序，也说明 `μ` 是 literal ground permutation的限制。若 lists只是 edgewise domains而 composite未被证明回到 `L_0`，则尚无 holonomy permutation；只能保留 partial return relation。

### Lemma 2.1（equality sections = holonomy fixed points）

同时满足

\[
z_{i+1}=\phi_i(z_i)\quad(\forall i)
\tag{2.4}
\]

的 cycle sections与 `Fix(μ)` 一一对应。对应由

\[
a\in Fix(\mu)
\longmapsto
z_i=\Theta_i(a)
\tag{2.5}
\]

给出。

**证明。** 前 `m-1` 条 equations递推唯一决定 `(2.5)`；closing edge恰要求 `μ(a)=a`。`□`

### Corollary 2.2（统一 top section）

`top∈Fix(μ)`，故只要每个 list允许 top，就始终存在 equality section

\[
z_i=\top\quad(\forall i).
\tag{2.6}
\]

而且任一满足全部 equalities 的 section若某处为 top，则由 `(1.2)` 沿正反两个方向传播，必等于 `(2.6)`。

这回答“何时 top 统一着色”：

- 对 **满足全部 equality demands** 的问题，top 在所有 lists 中时总给统一 top section；
- 对 **避开全部 edge bad events** 的 DP 问题，统一 top恰好落入每个 `E_i`，是最坏 assignment，不是 escape；
- 若 unary 条件要求 `z_j≠top`，它删除 `Fix(μ)` 中的 top fixed point，剩余 equality section必须来自 proper fixed locus `Fix(μ)∩P_0`。

### 2.3 Nontrivial holonomy 的准确效力

如果 unary conditions迫使某个指定 root germ `a` 沿全部 equality edges传播，而 `μ(a)≠a`，则 conjunction `(2.4)` 不可满足。这是 moved-germ obstruction。

但

\[
\mu\ne\mathrm{id}
\]

本身不推出 DP escape，也不推出所有 owner events同时失败：`μ` 可能仍固定当前 germ；并且“不能同时满足所有 edges”只说明至少一条 equality失败。本文后续的 cycle-colouring论证才构造 **每条** equality都失败的 assignment。

---

## 3. Sector mismatch lemma

### Lemma 3.1（top/proper mismatch）

若 `a=top`、`b≠top`，或 `a≠top`、`b=top`，则

\[
b\ne\phi_i(a).
\tag{3.1}
\]

**证明。** 由 `(1.2)`。`□`

所以只要给 cycle vertices 一个 sector bit

\[
s_i=
\begin{cases}
T,&z_i=top,\\
N,&z_i≠top,
\end{cases}
\tag{3.2}
\]

每条 sector-different edge自动安全；只有 `TT` 或 `NN` edge需要继续检查。又因为 `φ_i(top)=top`，`TT` edge永远是 bad。故任何完全安全的 sector word：

1. 不含 `TT`；
2. 每个 `NN` edge必须由具体 proper values打破 transported equality。

这个两行观察给出 even/odd 全部分支。

---

## 4. Even cycle：fixed-anchor bipartite escape

### Theorem 4.1（even GDP cycle escape）

设 `m` 为偶数。若以下两个 orientation之一成立：

\[
\top∈A_i\quad(i\text{ even}),
\qquad
P_i=A_i\setminus\{\top\}\ne\varnothing\quad(i\text{ odd}),
\tag{4.1}
\]

或交换 even/odd，则存在 assignment `z_i∈A_i` 避开全部 `E_i`。

**证明。** 在 top shore取 `z_i=top`；另一 shore任取 `z_i∈P_i`。偶 cycle每条 edge跨越两 shores，Lemma 3.1 逐边给 `z_{i+1}≠φ_i(z_i)`。`□`

这正是 R1247 的 anchor-cut theorem，其中共同 anchor从 `0` 换成了 punctured Boolean palette仍保留的 `top`。它不依赖 holonomy、edge multiplicity或 transports彼此相同。

### 4.2 Unary pins 与 orientation

若 unary bad pins在 vertex `i` 删除集合 `U_i`，则

\[
A_i=L_i\setminus U_i.
\tag{4.2}
\]

Theorem 4.1 的全部要求只是：存在一个 bipartition orientation，使 top shore上 `top∉U_i`，non-top shore上 `L_i\setminus(U_i∪\{top\})` 非空。

特别：

- pin event `{z_i=top}` 被要求逃离时，`top∈U_i`，所以该 vertex必须放到 non-top shore；
- 两个 opposite-parity vertices都被 top-pin force non-top不妨碍同一 orientation；
- 两个 same-parity constraints若要求一个 top、一个 non-top，可能堵住纯 sector cut，但不证明 GDP cycle无解；还可用具体 proper values打开 `NN` edges。

---

## 5. Odd cycle：唯一 defect edge

在 odd cycle中不存在全 sector-different word。由于 `TT` edge必坏，一个 sector-level escape必须至少有一条 `NN` edge。最佳情形是恰有一条。

### Lemma 5.1（odd one-defect sector word）

固定 odd cycle的一条 edge `e_j=(j,j+1)`。存在唯一（交换 cyclic indexing后）sector pattern满足：

- `e_j` 是唯一 monochromatic edge；
- `e_j` 的两端均为 `N`；
- 其它 edges均为 `TN/NT`。

**证明。** 先给 `j,j+1` 标 `N`，沿删去 `e_j` 后的 even-length path交替传播。因原 cycle长度 odd，closing parity正好一致，且没有 `TT`。`□`

### Theorem 5.2（odd GDP cycle escape）

设 `m` 为 odd。若存在 edge `e_j=(j,j+1)` 及 values

\[
a_j∈P_j,
\qquad a_{j+1}∈P_{j+1},
\qquad a_{j+1}\ne\phi_j(a_j),
\tag{5.1}
\]

并且 Lemma 5.1 pattern中：

- 每个 `T` position允许 top；
- 每个其余 `N` position有至少一个允许 proper value；

则 cycle有 simultaneous escape。

**证明。** 在 defect endpoints取 `(a_j,a_{j+1})`，其它 `N` positions任取 proper值，`T` positions取 top。Defect edge由 `(5.1)` 安全；其它 edges由 Lemma 3.1 安全。`□`

### 5.3 Unary top pin如何帮助、又缺什么

若要同时逃离 unary event `{z_r=top}`，则 `r` 必须是 `N`。在 odd one-defect pattern中，可选择一条 incident defect edge，使 `r` 成为其 endpoint；也可令 `r` 位于其它 `N` position。

但 unary top pin只给

\[
z_r∈P_r,
\]

不保证 defect edge两端存在不匹配 pair `(5.1)`。若两个 proper palettes都是 singleton且 transport恰把一个 singleton送到另一个，则该 edge的 `NN` pair仍落入 bad matching。因此“有 top pin”不能单独宣布 cycle escape；它只排除了 uniform-top equality section并指定 sector。

---

## 6. 精确 odd-cycle terminal

下面给出本稿的主闭合定理。它是 degree-list cycle theorem在 top-fixed ground transport情形的 sharp 版本。

### Theorem 6.1（GDP cycle block classification）

假设：

1. `C_m` 是 genuine cycle block；
2. 每条 edge relation是 actual ground transport graph `(0.3)`；
3. unary pins已吸收到 lists `A_i`；
4. 对每个 `i`，
   \[
   \top∈A_i,
   \qquad |A_i|≥2.
   \tag{6.1}
   \]

则恰有以下二者之一：

**Escape：** 存在 `z_i∈A_i` 使

\[
z_{i+1}\ne\phi_i(z_i)
\quad(\forall i);
\tag{6.2}
\]

**Odd binary terminal：** `m` 为 odd，且存在唯一 proper germs `a_i` 使

\[
A_i=\{\top,a_i\},
\qquad
\phi_i(a_i)=a_{i+1}
\quad(\forall i).
\tag{6.3}
\]

在第二种情形 `(6.2)` 无解。

**证明。**

**Step 1：若某个 list至少三元，则 escape。** 选该 vertex为最后着色点 `r`。删去 `r` 后得到一条 path。其余 vertices依次着色：每一步只需避开前一 edge决定的至多一个 forbidden value，而 list大小至少 `2`，故可选。最后给 `r` 着色时，两条 incident edges合计禁止至多两个 values；`|A_r|≥3`，仍有选择。因此 `(6.2)` 成立。

**Step 2：故无解时全部 lists二元。** 由 `(6.1)`，写

\[
A_i=\{\top,a_i\},\qquad a_i\ne\top.
\tag{6.4}
\]

若某条 edge满足 `φ_i(a_i)≠a_{i+1}`，则在该 edge取 `NN` pair `(a_i,a_{i+1})` 是安全的；Theorem 5.2 在 odd cycle给 escape，而在 even cycle可直接用 Theorem 4.1。故无解迫使

\[
\phi_i(a_i)=a_{i+1}
\quad(\forall i).
\tag{6.5}
\]

**Step 3：归约为 ordinary 2-colouring。** 由 `φ_i(top)=top` 与 `(6.5)`，edge bad event恰是两端取同一个 binary sector；安全 condition恰为相邻 sectors不同。故 `(6.2)` 存在当且仅当 `C_m` 二部，即 `m` even。无解当且仅当 `m` odd，于是得到 `(6.3)`。

反之若 `(6.3)` 成立，每条安全 edge要求 binary sector翻转；绕 odd cycle翻转奇数次不可能回到初值，故无解。`□`

### Corollary 6.2（没有 twisted even GDP terminal）

一般 abstract DP 2-cover 的 cycle obstruction可依赖 closing matching的 twist；但在本模型中每条 transport固定 top。对 binary list `{top,a_i}`，一旦 edge matching在两点上 saturated，它必须同时固定/对应 top 与 proper germ，不能交换两 sectors。因此 holonomy在 binary chart上恒为 identity，而不是 transposition。故 even cycle总可 alternating escape；唯一 terminal是 ordinary odd cycle。

### 6.3 若 top 被 unary pins删除

Theorem 6.1 明确要求每个 reduced list仍含 top。若某个 `{z_i=top}` unary bad pin被同时规避，则 `top∉A_i`，这通常帮助 sector escape，但会离开 exact classification的共同-anchor前提。

此时正确 router是：

1. 先用 Theorem 5.2 寻找以被迫 non-top vertex为起点的 one-defect pattern；
2. 若某 list有至少三值，用 Step 1 的 last-vertex greedy，不需要 top；
3. 若所有 reduced lists二元但没有共同 fixed top，保留 genuine 2-cover holonomy；此时 abstract twisted even terminal可能重新出现，必须按 actual `μ` 计算，不能套 Corollary 6.2；
4. 若某 reduced list是 singleton，则先传播 forced values并删除 satisfied/failed edges，所得对象是 path、较短 cycle或 literal contradiction，不再无条件称为 degree-list cycle block。

所以 unary pins“迫使 non-top”是一个 escape trigger，而不是允许忽略 reduced-list大小与 closing holonomy的万能定理。

---

## 7. 与 fixed-baseline bipartite mismatch 的连接

### 7.1 Even block就是 shore cut

Even cycle二部。若 top在一 shore允许，而另一 shore逐点有 non-top值，则 Theorem 4.1 与 R1247 的 Boolean punctured top-cut完全相同：

\[
\text{top shore}\mid\text{non-top shore}.
\tag{7.1}
\]

所有 actual ground transports固定 top，故每条 matching同时失败。Cycle holonomy在这里完全多余。

### 7.2 Odd block为什么只剩一条 edge

删除 odd cycle任一 edge后得到 bipartite path。对该 path使用 `(7.1)`，只有删去的 closing edge可能未被 shore mismatch击破。选择其两端均 non-top并支付 `(5.1)`，就关闭它。这说明 odd cycle不是一个神秘 global obstruction；它的全部 residual集中在 **一条 non-top closing matching**。

### 7.3 Mixed baseline edges先降 unary

若 cycle某条 alleged edge来自 fixed-baseline ZN/NZ failed row，则应先按 R1247 降为 unary pin。降完后：

- 若 primal binary cycle断开，按 paths/trees逐步选择；
- 若仍有 genuine ZZ/enlarged-grammar cycle，才应用本文；
- 不得把 frozen nonzero companions画成第二 shore来制造虚假的 odd terminal。

因此 theorem consumption顺序是

\[
\boxed{
\text{baseline typing}
\to\text{unary reduction}
\to\text{genuine GDP blocks}
\to\text{even/odd classification}.}
\tag{7.2}
\]

---

## 8. Complement-paired cycles

### 8.1 Proper complement chart

令 `\bar q_i=q_i^c`。选 representative transporter `g_i∈G`，在 proper palettes上定义

\[
D_i:P_i\overset\sim\longrightarrow \bar P_i,
\qquad
D_i(a)=(a^c)^{g_i}.
\tag{8.1}
\]

它不能延拓到 full nowhere-zero local factor，因为

\[
D_i(\top)=0.
\tag{8.2}
\]

设原 edge transport为 `φ_i`。与 source complement相容的 paired edge transport必须为

\[
\bar\phi_i=D_{i+1}\phi_iD_i^{-1}
\quad\text{on proper palettes}.
\tag{8.3}
\]

这不是额外假设的 arbitrary matching，而是 ground action与 complement交换的结果，连同 chart transport修正。

### Lemma 8.1（paired holonomy conjugacy）

paired cycle的 holonomy满足

\[
\bar\mu=D_0\mu D_0^{-1}.
\tag{8.4}
\]

**证明。** 将 `(8.3)` 沿 cycle相乘，中间的 `D_i^{-1}D_i` telescoping。`□`

因此 proper fixed points、moved germs及 non-top defect pairs一一对应：

\[
b\ne\phi_i(a)
\iff
D_{i+1}(b)\ne\bar\phi_i(D_i(a)).
\tag{8.5}
\]

### 8.2 Pairing不会改变 parity terminal

若原 odd binary terminal有 `A_i={top,a_i}`，complement只能把 proper germs `a_i` 送到 `D_i(a_i)`；它不能把 top送到 paired nowhere-zero list。故 paired object不是第二份完整 binary cycle `{top,D_i(a_i)}`，除非另有独立 top row producer。

即使调用处确实有两个 distinct writable complement namespaces，并在 proper sector施加 coupling `\bar z_i=D_i(z_i)`，由 `(8.5)`：

- 原 edge equality与 paired edge equality等价；
- 原 edge mismatch与 paired edge mismatch等价；
- paired row不是第二个独立机会；
- odd terminal只是被镜像，不会因“有两条 cycles”自动变成 even block。

这正对应 R1258 的 paired-pin结论：complement pairing把 proper values成对记录，却不制造 top 的合法 complement partner，也不交换存在量词与 owner量词。

### 8.3 何时两份 cycles 真有额外容量

只有另证以下全部 gates时，complement companion才能作为独立第二 coordinate：

1. `q_i` 与 `q_i^c` 是 distinct writable source orbits；
2. 两份 assignments不是由 `D_i` 强制决定，而可独立选择；
3. source namespaces在 final map中可恢复且无 splicing；
4. 两份 edge ledgers在同一 owner replay中 genuine distinct；
5. top boundary另有合法 writer，因为 `(8.2)`。

缺任一项，只能称为 complement-paired cycle marker，不能用“两 copy”编码来删除 odd terminal。

---

## 9. Terminal 的 actualness 与下游路由

Theorem 6.1 给出的是 combinatorial block classification。要把 `(6.3)` 升级为 permutation-group证明中的 terminal，调用处必须补齐：

- **C1 port actualization：** vertices是 actual writable source-orbit coordinates；
- **C2 edge actuality：** `φ_i` 来自 literal ground permutations并有 coherent charts；
- **C3 list exactness：** `A_i` 是 unary replay后的完整允许 list，不是挑出的两枚 germs；
- **C4 whole-event fidelity：** edge event等于相应 owner在该 block上的 complete surviving condition；
- **C5 no hidden rows：** 其它 covariance rows不会扩大或缩小 claimed event而未入 ledger；
- **C6 owner completeness：** duplicate、parallel、packet-external owners在同一个 final candidate上重放；
- **C7 final visibility：** 若把 odd cycle保留为 relation marker，其 ports、cyclic incidence与 edge transports从最终无色 Boolean object内生恢复；
- **C8 stabilizer audit：** marker的 full ground stabilizer需实际计算；`G`-invariant不等于 stabilizer恰为 `G`。

通过 C1–C6 后，odd binary block确实是 selected edit grammar的 UNSAT terminal。通过 C7–C8 后，它才可继续走 ordinary relation/direct-FPF 或 ambient-seam intersection。仅有 holonomy/parity不允许直接调用 `KActExact`：仍缺 whole-owner subgroup preservation与 universal active-label invisibility。

---

## 10. Theorem-ready 压缩版

> **Theorem R1265（Boolean GDP cycle block closeout）。**  
> 设 `C_m` 的 vertex `i` 携带 reduced Boolean list `A_i⊆2^Ω`，每条 edge `i→i+1` 的 forbidden correspondence为 actual ground permutation restriction `φ_i(a)=a^{ρ_i}`。于是 `φ_i(top)=top` 且 top 的唯一原像为 top。闭路 holonomy是 chronological ground product `Π=ρ_0⋯ρ_{m-1}` 的限制；全部 edge equalities的 sections与 `Fix(Π)` 一一对应，top总给统一 section，且任何含 top 的 equality section均统一 top。
>
> 若 `m` 偶，且一个 parity shore允许 top、另一 shore逐点允许 non-top值，则 top/non-top shore cut同时避开全部 edge events。若 `m` 奇，选择一条 edge作为唯一 `NN` defect；只要其两端有 `b≠φ(a)` 的 proper pair、其余 `N` positions proper-nonempty且 `T` positions允许 top，就有 simultaneous escape。
>
> 特别，若每个 reduced list都含 top且大小至少二，则 cycle无 escape当且仅当 `m` 奇并且每个 list恰为 `{top,a_i}`、每条 transport满足 `φ_i(a_i)=a_{i+1}`。这是 gauge 后的 ordinary odd binary cycle；actual top-fixing排除了 twisted even binary terminal。Unary top-pin在 avoidance polarity下会强迫 non-top，但只指定 defect sector，不自动提供 defect pair。Fixed-baseline ZN/NZ rows必须先降为 unary pins，不能充当 cycle edges。Complement-paired proper cycles的 holonomy共轭、mismatch逐边等价；因 complement把 top送到被 puncture的 zero，pairing不产生独立 top sector，也不自动删除 odd terminal。`□`

---

## 11. Claim ledger

| Claim | 裁决 |
|---|---|
| actual ground edge transport固定 `top` | **真** |
| cycle holonomy是 edge ground permutations 的 chronological product | **真；需 coherent return domain** |
| 全 equality sections由 holonomy fixed points参数化 | **真** |
| top允许时总有统一 top equality section | **真** |
| 统一 top assignment是 DP noncover escape | **假；它满足全部 forbidden equalities** |
| even cycle可由 top/non-top shore cut逃脱 | **真；需对应 lists允许这些 sectors** |
| odd cycle必须整体分析所有 edges | **假；可把 residual集中到一条 `NN` defect edge** |
| defect edge两端 non-top就自动安全 | **假；仍需 `b≠φ(a)`** |
| unary event `{z=top}` 在 avoidance polarity下迫使 non-top | **真** |
| non-top unary pin `{z=c}` 的 avoidance迫使 non-top | **假；top仍可用** |
| 每 list含 top且至少二时，某 list大小至少三保证 cycle escape | **真；last-vertex greedy** |
| 二元 GDP cycle可有 twisted even terminal | **在共同 top-fixed前提下假** |
| 唯一共同-top terminal是 odd `{top,a_i}` cycle | **真** |
| fixed-baseline ZN/NZ failed atom可作 genuine binary cycle edge | **假；原 carrier上是 unary pin** |
| nontrivial holonomy自动给 full DP escape | **假；只给 moved-germ/equality-conjunction信息** |
| target complement给 full local-factor equivalence | **假；`top↦0`** |
| proper complement-paired cycle holonomy与原 holonomy共轭 | **真** |
| complement pair提供独立第二 cycle constraint | **通常假；coupled rows逻辑等价** |
| odd binary terminal自动给 exact relation group | **假；仍需 actualness、visibility与 stabilizer audit** |

---

## 12. Router

对任何声称剩余为 Boolean cycle block 的分支，按以下顺序执行。

1. **Typing：** 把 fixed-baseline ZN/NZ occurrences降为 unary pins；只保留 genuine two-variable edges。
2. **Reduce lists：** 将所有 unary bad pins吸收到 `A_i`，检查 empty/singleton vertices并先传播。
3. **Actualize transports：** 写出 ground `ρ_i`、chart修正与 edge map `φ_i`；验证 top固定、proper sector闭合与 return domain。
4. **Even test：** 尝试两种 top/non-top bipartition orientations；任一成功即输出 literal common escape。
5. **Odd test：** 对每条 candidate defect edge测试 proper mismatch pair `(5.1)`，并检查相应 sector pattern上的 unary compatibility。
6. **Greedy test：** 若某 reduced list大小至少三，把该 vertex留到最后，直接解 cycle。
7. **Binary audit：** 若全 lists大小二且含 top，检查每条 proper germ是否被 transport到下一 germ；有一条失败即 escape，全部成立则仅在 odd长度输出 terminal。
8. **Complement audit：** 只在 proper sector使用 `D_i`；把 paired rows视为共轭 ledger，除非 independent-writer gates全部证明。
9. **Final replay：** 在同一个 assignment上重放 whole owners。若保留 terminal marker，审计 full stabilizer与 no-splicing。

最终不得输出含糊的“cycle holonomy obstruction”。允许的精确标签只有：

\[
\texttt{EVEN TOP/NONTOP ESCAPE},
\quad
\texttt{ODD ONE-DEFECT ESCAPE},
\quad
\texttt{ORDINARY ODD BINARY GDP TERMINAL},
\quad
\texttt{UNTYPED/INCOMPLETE CYCLE MARKER}.
\tag{12.1}
\]

---

## 13. 一句话结论

\[
\boxed{
\text{actual ground transports固定 top，故 GDP cycle先由 sector parity简化：}
\ 
\text{even cycle走 bipartite shore cut，odd cycle只剩一条 non-top defect；}
\ 
\text{若该 defect始终打不开，则所有 lists被迫为 transported }\{top,a_i\},
\text{并且唯一 terminal正是 ordinary odd cycle。}
}
\]
