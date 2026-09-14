# R1265：Boolean clique blocks 的 actual correspondence closure

**日期：** 2026-09-04  
**范围：** 中文纯理论；承接 R1243、R1244、R1247、R1248。本文只处理 complete multigraph correspondence block；不把 matching envelope 的不可着色性偷换成 full-owner cover，也不把 selected transport 偷换成 `KActExact` 的 universal invisibility。

---

## 0. 裁决

设 `V` 是一组 actual Boolean source orbits。每个 `v∈V` 有完整非零 local factor

\[
L_v=\operatorname{LocalFactor}(G,v)\setminus\{0\},
\qquad
q_v:=|L_v|=2^{r_v}-1,
\quad r_v=|G_{A_v}\backslash\Omega|,
\]

并含共同的 distinguished germ

\[
\top:=\Omega\in L_v.
\]

每条 labelled edge occurrence `e:u→v` 的 correspondence由 literal ground permutation诱导：

\[
\phi_e:L_u\overset\sim\longrightarrow L_v,
\qquad E_e^{\rm env}=\{D:D_v=\phi_e(D_u)\}.
\]

由于 ground permutations固定 `Ω`，且 proper subset不可能被双射送到 `Ω`，每个 transport严格保持

\[
L_v=\{\top\}\sqcup N_v,
\qquad N_v:=L_v\setminus\{\top\}.
\tag{0.1}
\]

因此 complete multigraph block 的结论不是“所有 clique 都可着色”，而是以下 sharp dispatcher。

1. **Top-sector exact reduction。** complete support 上任一安全着色至多使用一次 `⊤`；反过来，把某个 vertex `x` 置 `⊤` 后，所有 incident edges自动安全，剩余问题正是 `V\setminus{x}` 上的 non-top correspondence CSP。故整个 block不可着色，当且仅当每个 vertex deletion后的 non-top CSP都不可着色。
2. **LocalFactor cardinal closure。** 若存在 `x` 和 `V\setminus{x}` 的 ordering，使每个 vertex从 earlier vertices收到的 distinct forbidden non-top values少于 `|N_v|=2^{r_v}-2`，则 block可着色。特别，对 simple `K_n`，若每个 `q_v≥n`，必可着色；若每对至多有 `μ` 个 effective restrictions，`2^{r_v}-2>μ(n-2)` 也足够。
3. **三平行的 `5/9` 结论。** 两个 ternary full factors之间，不论多少 ground transports，其 union均包含于
   \[
   \{(\top,\top)\}\cup(N_u\times N_v),
   \]
   所以至多占 `1+2·2=5<9` cells。三平行不能封死一个 vertex pair；它最多把全部 non-top pairs封死，留下四个 mixed-sector cells。
4. **真正不可着色的 ternary clique profile。** 当所有 `q_v=3` 时，每个 effective pair bundle在 `N_u×N_v` 上只有三种状态：单个 parity matching `0`、单个 parity matching `1`、或两者皆有的 saturated pair `*`。完整 profile可着色，当且仅当存在一个 vertex `x`：所有 saturated pairs都 incident to `x`，且 `V\setminus{x}` 上的 single-parity constraints cycle-consistent。对 `K_4`，等价地说，四个 deletion triangles中至少一个既无 saturated edge且 gain-xor为 `1`；不可着色恰当且仅当四个 deletion triangles各自含 saturated edge，或其 gain-xor为 `0`。simple `K_4` 的唯一型（up to vertex switching）不可着色 profile就是 flat ordinary equality `K_4`。
5. **大 clique 并不由 top 自动关闭。** simple flat ternary `K_n` 对每个 `n≥4` 都不可着色；这是合法的 matching-envelope obstruction。它说明 common-top只关闭单 pair cover和二部 shore-cut，不关闭 non-bipartite/高 clique sector obstruction。
6. **Actual mixed unary provenance重新击穿 `K_4`。** 若 `K_4` 的每个 complete actual owner trace除 pair matching shadow外还带一枚 actual unary pin，则 R1243/R1244 的 private-edge argument给共同 escape。若同一 support有 parallel owners，删边后可能留下整个 parallel packet；此时必须同时避开该 packet的 pin fibres。唯一诚实边界是 unary saturation（最小 ternary边界为 three-full-slab star），不是 bare clique。
7. **`G≠1` 与 `KActExact`。** 一个 actual ternary `K_4` 需要四个不同 nonendpoint source orbits。若 `G=1`，`q_v=3` 强迫 `|Ω|=2`，但此时只有两个 nonempty proper Boolean sources，故 actual ternary `K_4` 不存在；所以 genuine full-factor `K_4` 自动落在 `G≠1`。另一方面，uncolorable correspondence envelope不否定 `KActExact`：owners可随 candidate改变。只有另证一个固定 `K>G` universally保持所有 active labels，才可调用 `¬KActExact`。

---

## 1. 精确对象：complete labelled multigraph，而非 simple shadow

令 `\mathcal M` 是 `V` 上的 finite loopless labelled multigraph，并假设其 simple support complete：每对 `u≠v` 至少有一个 occurrence。对 oriented occurrence `e:u→v`，保留：

- actual owner label `H_e`；
- literal transporter `h_e∈H_e`；
- typed bijection `\phi_e(a)=a^{h_e}`；
- direction reversal `\phi_{\bar e}=\phi_e^{-1}`；
- 若来自 full owner trace，所有 companion equations与 unary pins。

Matching-envelope colouring问题为

\[
D\in\prod_{v∈V}L_v,
\qquad
D_v\ne\phi_e(D_u)
\quad(\forall e:u→v).
\tag{1.1}
\]

同一 pair上的重复 occurrences只有在其 restrictions不同才增加 effective load。令

\[
\Phi_{uv}:=\{\phi_e|_{N_u}: e\text{ joins }u,v\}
\tag{1.2}
\]

为去重后的 non-top restriction bundle。raw owner multiplicity仍须留在 final replay ledger 中，但 colouring load由 `|Φ_{uv}|` 而非 raw multiplicity控制。

因为每个 `φ_e` 是 full-palette bijection，而 complete support连通，所有 `q_v`（从而所有 `s_v=q_v-1`）实际相等。后文仍保留 vertex下标，是为了让 ordering theorem可直接用于只在相关值上定义的 partial-transport推广；在本文 full-bijection主范围可把它们写成共同 `q,s`。

### 1.1 Actual trace与 envelope的方向

若 `\mathcal E_e` 是完整 owner event，则通常只有

\[
\mathcal E_e\subseteq E_e^{\rm env}.
\tag{1.3}
\]

mixed provenance进一步给

\[
\mathcal E_e
 \subseteq
 E_e^{\rm env}\cap\{D_{r_e}=p_e\}.
\tag{1.4}
\]

所以：

- envelope有着色 `⇒` 所有这些 actual traces有共同 escape；
- envelope无着色 `⇏` actual traces覆盖；
- parallel envelope bundle saturated `⇏` parallel actual owner packet saturated。

本文所有“不可着色 profile”若未特别说明，均指 `(1.1)` 的 matching-envelope profile。

---

## 2. Ground permutations固定 top 并保持 sector

### Lemma 2.1（top/non-top sector preservation）

对任意 ground permutation `h∈Sym(Ω)` 与任意 `A⊆Ω`，

\[
Ω^h=Ω,
\qquad
A^h=Ω\Longleftrightarrow A=Ω.
\tag{2.1}
\]

故每个 closed LocalFactor transport满足

\[
\phi_e(\top)=\top,
\qquad
\phi_e(N_u)=N_v.
\tag{2.2}
\]

**证明。** `h` 是 `Ω` 的双射，故保持 cardinality；只有 `Ω` 自身有 cardinality `|Ω|`。`□`

### Corollary 2.2（mixed sectors永远安全）

若 `D_u=⊤`、`D_v∈N_v`，或反之，则对连接 `u,v` 的每个 occurrence `e`，

\[
D_v\ne\phi_e(D_u).
\tag{2.3}
\]

平行 edges、gain holonomy和owner multiplicity均不影响此结论。

### Theorem 2.3（vertex-deletion exact reduction）

设 simple support complete且 `|V|≥2`。则 `(1.1)` 有解，当且仅当存在 `x∈V`，使 induced bundle system `\mathcal M-x` 在 non-top product

\[
\prod_{v\ne x}N_v
\tag{2.4}
\]

上有解。

**证明。**

- 若右侧有 non-top assignment，把 `D_x` 置 `⊤`。所有 incident constraints由 Corollary 2.2失败，其余 constraints由假设失败。
- 反向设 `D` 是 `(1.1)` 的解。complete support意味着两个 vertices不能同时取 `⊤`，因为任一 connecting transport含 `(⊤,⊤)`。若恰一个 vertex取 `⊤`，删掉它即得 `(2.4)` 的解。若没有 vertex取 `⊤`，任删一个 `x`，restriction仍是 non-top解。`□`

因此

\[
\boxed{
\mathcal M\text{不可着色}
\Longleftrightarrow
\forall x∈V,
\ \mathcal M-x\text{的 non-top CSP不可着色}.}
\tag{2.5}
\]

这就是 Boolean clique residual 的精确 combinatorial core。common top不是“额外第四色可任意使用”：complete support中它只能删除一个 vertex。

---

## 3. LocalFactor cardinal 与 weighted greedy closure

记

\[
s_v:=|N_v|=2^{r_v}-2.
\tag{3.1}
\]

### Theorem 3.1（effective-load ordering）

若存在 `x∈V` 及 ordering

\[
v_1,\ldots,v_{n-1}
\quad\text{of }V\setminus\{x\}
\]

使对每个 `i`

\[
\sum_{j<i}|\Phi_{v_jv_i}|<s_{v_i},
\tag{3.2}
\]

则 `(1.1)` 有解。

**证明。** 先置 `D_x=⊤`。按顺序给 `v_i` 选择 non-top值。每个 earlier value经每个 distinct restriction至多禁止一个 `N_{v_i}` 中的值，故 forbidden union大小至多 `(3.2)` 左侧，严格小于 palette大小。选一个遗漏值即可。`□`

`(3.2)` 可进一步以实际 distinct image数替代 restriction数；displayed bound只是容易消费的充分条件。

### Corollary 3.2（simple clique）

若每对只有一个 effective restriction，且

\[
s_v\ge n-1
\quad(v∈V),
\tag{3.3}
\]

则 `K_n` block可着色。等价的 LocalFactor条件是

\[
q_v=2^{r_v}-1\ge n.
\tag{3.4}
\]

因为删去任一 `x` 后，greedy ordering中最多有 `n-2` 个 earlier neighbours，而 `n-2<s_v`。

### Corollary 3.3（uniform parallel load）

若每对至多有 `μ` 个 effective restrictions，且

\[
2^{r_v}-2>μ(n-2)
\quad(v∈V),
\tag{3.5}
\]

则 block可着色。

这说明 large clique只有在 local entropy相对 clique size/parallel load过小才可能残留。不能从“complete support”本身推出 obstruction。

---

## 4. 三平行 `5/9` noncover 的准确消费

假设 `q_u=q_v=3`。写

\[
L_u=\{⊤,a_0,a_1\},
\qquad
L_v=\{⊤,b_0,b_1\}.
\]

每个 ground transport graph恰为

\[
\{(⊤,⊤)\}
\cup
\{(a_0,b_{g}), (a_1,b_{1\oplus g})\}
\tag{4.1}
\]

for a unique `g∈F_2`。故不论有多少 parallel occurrences，去重后只有两种 restrictions；其 union至多为

\[
\{(⊤,⊤)\}\cup(N_u×N_v),
\tag{4.2}
\]

大小 `1+4=5`。完整 pair product大小为 `3·3=9`，余下四格恰是两个 mixed sectors

\[
\{⊤\}×N_v
\quad\sqcup\quad
N_u×\{⊤\}.
\tag{4.3}
\]

所以 R1248 的 `5/9` 结论应解读为：

- 三平行不能单独成为 two-vertex full-factor obstruction；
- 若两种 non-top restrictions都出现，该 pair成为 **sector inequality**：安全 assignment必须恰有一端为 `⊤`；
- 在 clique中，多个 sector inequalities可全局冲突。最小冲突是 saturated pairs形成不能由一个 vertex覆盖的结构，而不是一条三平行 pair自身覆盖九格。

---

## 5. Ternary complete multigraph 的 exact classification

对每对 `uv`，将去重后的 bundle记为：

\[
\lambda_{uv}=
\begin{cases}
0,&\Phi_{uv}=\{a\mapsto a\};\\
1,&\Phi_{uv}=\{a\mapsto a\oplus1\};\\
*,&\Phi_{uv}=Sym(F_2).
\end{cases}
\tag{5.1}
\]

这里 vertexwise换 chart `a↦a⊕s_v` 会把 single labels按

\[
\lambda_{uv}\mapsto\lambda_{uv}\oplus s_u\oplus s_v
\tag{5.2}
\]

switch；`*` 不变。

若 pair是 single label `g`，non-top安全条件为

\[
x_v\ne x_u\oplus g,
\quad\text{即}\quad
x_u\oplus x_v=1\oplus g.
\tag{5.3}
\]

若 pair是 `*`，两个 non-top values之间没有任何安全 pair。

### Theorem 5.1（ternary clique profile classifier）

设 `|V|≥3`。complete ternary multigraph `(1.1)` 可着色，当且仅当存在 `x∈V` 满足：

1. 每条 saturated pair `uv` 都 incident to `x`；
2. 在 `V\setminus{x}` 上，single equations `(5.3)` cycle-consistent。

对 complete simple residual，第二项等价于对每个 triangle `uvw⊆V\setminus{x}`，

\[
\lambda_{uv}\oplus\lambda_{vw}\oplus\lambda_{wu}=1.
\tag{5.4}
\]

**证明。** 由 Theorem 2.3，只需分类删去 `x` 后的 binary CSP。saturated pair在 binary product中禁止全部四格，所以 residual不能含 saturated pair。余下全是 affine equations `(5.3)`；它们有解当且仅当每个 closed walk的右端 xor为零。complete graph的 cycle space由 triangles生成，而 triangle上三个 `(1⊕λ)` 的 xor为零恰等价 `(5.4)`。`□`

这一定理同时处理 arbitrary raw parallel multiplicity：重复同 restriction不改变 colourability；出现两种 restrictions立即把该 pair标成 `*`。

### Corollary 5.2（`K_4` sharp form）

在四 vertices `1,2,3,4` 上，profile不可着色当且仅当对每个 deletion triangle `T=V\setminus\{x\}`：

- `T` 含一条 saturated pair；或
- `T` 的三条边均为 single，且
  \[
  \bigoplus_{e∈E(T)}\lambda_e=0.
  \tag{5.5}
  \]

若无 saturated pair，则四个 deletion triangles全部满足 `(5.5)` 当且仅当 signed complete graph是 flat：存在 vertex potentials `s_v` 使 switching后所有 `λ_{uv}=0`。所以 simple ternary `K_4` 唯一不可着色型（up to switching）是 ordinary equality `K_4`。

这正是 R1242/R1243 中的 abstract ternary clique，而不是新的 profile。

### Corollary 5.3（large simple ternary clique）

无 saturated pair时，`K_n` 可着色当且仅当存在 `x`，使 `V\setminus{x}` 的每个 triangle满足 `(5.4)`。因此：

- flat equality `K_n` 对所有 `n≥4` 不可着色；
- 非平凡 holonomy不自动给 escape：它必须足以让某个 entire deletion `K_{n-1}` 的所有 cycle equations consistent；
- 对 `n≥5`，只修复一个 triangle通常不够，因为 top只可删除一个 vertex。

所以 “K4已关闭”不能简写为“所有大 clique已关闭”。R1243关闭的是带每-edge actual pin的 `K4` owner packet；pure large matching envelopes仍由 Theorem 5.1 的 deletion criterion控制。

---

## 6. Unary-pinned actual boundaries

### 6.1 单 owner per support：`K_4` 已闭合

若每条 `K_4` support edge `e` 对应一个 complete actual trace，并有

\[
\mathcal E_e
\subseteq
\{D_v=\phi_e(D_u)\}
\cap
\{D_{r_e}=p_e\},
\tag{6.1}
\]

则在 flat chart中删除任一 `e`，给 `K_4-e` 三着色；`e` 是唯一 monochromatic edge。global `S_3` relabelling（graph root）或独立 external-factor edit（external root）避开 `p_e`，从而排除最后一位 owner。这是 R1243/R1244 的 literal escape。

### 6.2 Parallel support：必须按 packet而非 edge shadow处理

若同一 support `uv` 上有 owners `e_1,…,e_m`，删除 support `uv` 后仍可能留下整个 packet

\[
\mathcal P_{uv}:=\{\mathcal E_{e_i}:1≤i≤m\}.
\]

private colouring只保证其它 supports失败；要排除 `\mathcal P_{uv}`，还需一个共同 relabelling/completion同时避开全部 pin conditions。令 `\mathcal O` 是该 private colouring在 global `S_3` 下的三值 orbit。若

\[
\mathcal O\subseteq\bigcup_i\{D:D_{r_{e_i}}=p_{e_i}\},
\tag{6.2}
\]

则单-pin argument停止。`(6.2)` 的最小 graph-root形态就是三个 pin values全被占满；若 actual traces在各 pin slab上仍有 proper companion条件，则该 slab中有额外 completion可逃。

因此真正 surviving boundary必须保留：

1. 同一 support上的全部 distinct actual owners；
2. 每位 owner的 pin root/value与complete companions；
3. 一个共同 frozen external fibre；
4. pin slabs对 relabelling orbit的真实 cover；
5. packet外 owners的 final replay。

仅有三个 pin names不够。

### 6.3 three-full-slab star 是 sharp unary terminal

在最小 ternary root `q` 上，若三位 owners分别 pin `A_q,A_q^c,Ω`，则只有当三 actual events分别等于三个完整 pin slabs，并且没有 external completion escape时，才可能覆盖该 root fibre。R1248 的 ground transports不能把这三 slabs解释为一个 `3×3` matching cover；它们是 three-full-slab minimal-owner star。

这就是 unary pinned边界的正确名字。它仍不是 group-level non-FPF counterexample：还需证明 complete full-carrier cover，而非一个 patch grammar中的局部饱和。

---

## 7. Actual Boolean realization强迫 `G≠1` 的最小边界

### Proposition 7.1（trivial-group ternary `K_4` 不可 actualize）

假设 `G=1`，且某 source orbit的完整 nonzero LocalFactor大小为三。则

\[
3=|L_v|=2^{|Ω|}-1,
\]

故 `|Ω|=2`。此时 nonempty proper Boolean sources只有两个 singletons。因此不可能有四个不同 nonendpoint `G`-source orbits作为 ternary `K_4` vertices。

所以任何 genuine full-factor ternary `K_4` actual packet都满足

\[
G\ne1.
\tag{7.1}
\]

这也解释 R1248 六点 fixture为何只能 actualize **top-deleted restricted slice**：其 `G=1` 时完整 LocalFactor远大于三元 singleton slice；它不是 full-factor clique counterexample。

### 7.2 `q_v=3` 的 stabilizer几何

一般地，`q_v=3` 给

\[
r_v=|G_{A_v}\backslash Ω|=2.
\]

因 `A_v` 是非empty proper且由 `G_{A_v}` setwise保持，这两个 point orbits恰为

\[
A_v,\quad A_v^c,
\]

故

\[
L_v=\{A_v,A_v^c,Ω\}.
\tag{7.2}
\]

任何 transport自动固定 `Ω`，并在 shore pair `{A_v,A_v^c}` 上诱导一个 `C_2` sign。这正是 §5 parity classifier的 literal Boolean来源；没有把 arbitrary `S_3` gain偷渡进 full LocalFactor。

---

## 8. 与 `KActExact` 的准确关系

`KActExact(G)` 需要一族 actual active labels，其 stabilizer meet为 `G`。要由某个 overgroup否定它，量词形状必须是

\[
\exists K>G\quad
\forall\alpha\in\operatorname{ActiveFPFLabel}(G),
\quad K\le\operatorname{Stab}(\alpha).
\tag{8.1}
\]

而一个不可着色 clique envelope只给

\[
\forall D\in\prod_vL_v\quad
\exists e(D)\quad D\in E^{\rm env}_{e(D)}.
\tag{8.2}
\]

即 blocker owner随 assignment改变。`(8.2)` 既不提供一个固定 outsider，也不说明 whole `H_e` 保持 label，更不说明每个 active label都 factor through该 clique block。因此

\[
\boxed{
\text{uncolorable Boolean clique envelope}
\not\Rightarrow
\neg KActExact(G).}
\tag{8.3}
\]

合法的 `KActExact` route必须额外证明：

1. 每个 occurrence是 whole-owner invariant，而非 selected transporter；
2. join `K=⟨H_e:e∈E⟩` 严格大于 `G`；
3. `K` 对所有 active labels universally invisible；
4. full carrier、packet external rows与decoder均保留该 invisibility。

在 pure flat `K_4` one-pair-fusion chart中，owners在四 source labels上的 image生成 `S_4`；这给一个可见 quotient/ordinary relation marker，不给 `(8.1)`。若 mixed provenance存在，unary pins已经先由 §6关闭 `K_4`。若只有 ZZ edges，它们在 baseline上满足而不是 failed selector，必须另找 owner-killing literal。无论哪一支，都不能从 bare clique直接宣布 `KActExact` 矛盾。

---

## 9. Complete router

面对一个 alleged Boolean clique residual，按以下顺序处理。

1. **Full-factor gate。** 验证每个 palette真是完整 nonzero `LocalFactor`；若删了 `Ω`，只能保留 restricted-slice residual。
2. **Ground gate。** 验证每条 correspondence由 literal ground permutation诱导；于是获得 `(2.2)`。
3. **Deduplicate restrictions。** raw owner labels全保留，但 colouring load按 `Φ_{uv}` 计算。
4. **Top deletion。** 对每个候选 top vertex `x`，研究 `V\setminus{x}` 的 non-top CSP。
5. **Cardinality/greedy。** 先试 `(3.2)`；simple clique优先消费 `q_v≥n`。
6. **Ternary exact classifier。** 若所有 `q_v=3`，标记每 pair为 `0/1/*`，调用 Theorem 5.1；`K_4` 用四个 deletion triangles直接判定。
7. **Mixed typing。** baseline ZN/NZ selected equation降为 unary pin；不得把 frozen companion重新画成 independent binary edge。
8. **Parallel packet replay。** private edge colouring后，排除整包 surviving same-support owners，而非只排除一个 representative。
9. **Unary saturation。** 三 pin覆盖只有在 full slabs与同一 completion fibre上才是 residual；否则 companion strictness给 escape。
10. **Actual trace firewall。** envelope UNSAT只有在 `⋃_e\mathcal E_e` 真覆盖完整 assignment product时才成为 actual owner obstruction。
11. **`G≠1` boundary。** full ternary `K_4` 自动满足 `G≠1`；不要用 R1248 的 trivial-group restricted slice反驳它。
12. **`KActExact` firewall。** 只有固定 join的 universal label invisibility可触发；varying blockers不够。

---

## 10. Claim ledger

| Claim | 裁决 |
|---|---|
| ground transports固定 top并保持 top/non-top sector | **真** |
| 三平行 full ternary matchings可覆盖 `3×3` | **假；union至多 `5/9`** |
| `5/9` 自动推出任意 clique可着色 | **假；top在 complete support中至多用一次** |
| complete block可着色 iff 某个 vertex deletion non-top CSP可着色 | **真** |
| simple `K_n` 且每个 `q_v≥n` 必可着色 | **真；weighted greedy** |
| ternary pair有 arbitrary `S_3` gain | **假；full Boolean transport只给 shore `C_2` sign并固定 top** |
| ternary parallel bundle有三种 effective states `0/1/*` | **真** |
| simple ternary `K_4` 不可着色型 up to switching只有 flat equality | **真** |
| flat ternary `K_n`, `n≥4`, 可用 top逃逸 | **假；删一 vertex后仍有不可二着色 clique** |
| 一条 saturated pair自身覆盖full pair product | **假；mixed sectors永远安全** |
| saturated pairs全部incident同一 vertex且残余 signs consistent时可着色 | **真；该 vertex取 top** |
| single-owner-per-edge pinned `K_4`仍不可着色 | **假；private-edge + pin escape** |
| parallel pinned packet可逐 representative使用同一 argument | **假；须同时避开整包 pins** |
| 三 pin names已构成 actual cover | **假；需 three-full-slab purity与external fibre cover** |
| `G=1` 可 actualize full ternary `K_4` | **假；`|Ω|=2` 时只有两个 proper nonempty sources** |
| restricted top-deleted三元 slice可由 `G=1` actualize | **真；R1248 fixture，但不反驳full-factor theorem** |
| clique envelope UNSAT推出 `¬KActExact` | **假；blocker随 assignment变化** |
| 固定 `K>G` universally保持所有 active labels时推出 `¬KActExact` | **真；但这是额外 whole-subgroup theorem** |

---

## 11. 可引用主定理

> **Theorem R1265（Boolean complete-multigraph clique closure）。**  
> 设 `V` 上有 loopless complete-support labelled multigraph；每个 vertex palette是完整非零 Boolean `LocalFactor`，每条 edge correspondence由 literal ground permutation诱导。则所有 transports固定 `⊤=Ω` 并保持 non-top sector。整个 correspondence assignment可着色，当且仅当存在一个 vertex `x`，使删去 `x` 后的 non-top correspondence CSP可着色；正向 construction把 `x` 置 `⊤`。若存在 ordering满足每点 earlier effective restriction load严格小于 `2^{r_v}-2`，则可着色；特别，simple `K_n` 在 `2^{r_v}-1≥n` 时必可着色，uniform pair load `μ` 时 `2^{r_v}-2>μ(n-2)` 足够。
>
> 在 sharp ternary情形，每对 effective bundle只有 `0/1/*` 三型。profile可着色，当且仅当存在 `x` 包含所有 `*` pairs，且 `V\setminus{x}` 上的 sign equations cycle-consistent；在 complete residual上这等价于每个 residual triangle的 gain-xor为 `1`。故 simple ternary `K_4` 的唯一不可着色型（up to switching）是 flat equality `K_4`；parallel edges只通过生成 saturated `*` pairs增加 obstruction。三平行在一个 pair上至多覆盖 `5/9` cells，绝不单独构成 full-factor cover。
>
> 若 edge traces来自 actual mixed owners，则每位还带 unary pin。single-owner-per-edge `K_4` 由 private-edge三着色与 pin avoidance关闭；parallel support的唯一诚实剩余是整包 unary saturation，最小为 three-full-slab star，并仍须支付complete companion/external-owner replay。genuine full-factor ternary `K_4` 强迫 `G≠1`。任何 envelope不可着色结论都不自动否定 `KActExact`；只有固定真 overgroup对所有 active labels的 universal whole-subgroup invisibility才能如此。`□`

---

## 12. 最终一句话

\[
\boxed{
\text{Boolean top把 clique DP问题精确降为“删一个 vertex后的 non-top CSP”；}
\quad
K_4\text{ 的真 envelope residual是 flat ternary equality或parallel saturation，}
\quad
actual mixed pins再把前者击穿；
\quad
余下的是 unary full-slab/whole-owner问题，不是 }KActExact\text{ 的自动反例。}
\]
