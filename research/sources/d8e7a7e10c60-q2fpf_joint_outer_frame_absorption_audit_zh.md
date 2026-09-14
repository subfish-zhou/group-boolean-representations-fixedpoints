# solvable outer-frame chief-layer compiler：量词与作用域反方验收

## 0. 判决

\[
\boxed{\mathbf{REJECT}}
\]

“逐 strip 只保留 socle \(T\) 的 graph-exact packet，再把所有
\(T<L\le \operatorname{Aut}(T)\) 以及跨 strip 的 \(L\)-correlation 一律压到
\(Q\le\prod\operatorname{Out}(T)\)，最后由 solvable chief layers 编译”在群论投影层面有一个**条件性正确的归约**，但它不是一个无条件 exact-\(W\) producer。决定性缺口是：

\[
\text{Schreier solvability}
\quad\not\Longrightarrow\quad
\text{目标外商在 actual quotient carrier 上可由一个 relation 精确实现。}
\]

而且 natural \(A_m\) 在 contexts 不足时给出一个无限族直接反例：actual outer quotient 在 socle-orbit carrier 上可以完全平凡，因此 chief series没有任何可用 row。这个反例还可做成“两条 strip、每条 local projection 都是 proper \(S_m\)，但目标只允许 diagonal outer parity”的版本；所以它同时击中 clean-room 指出的：

1. proper almost-simple overgroups 的全称量词；
2. natural \(A_m\) same-sector odd frame；
3. 跨 strip outer correlations 的 joint exactness。

结论是：该方案至多把 `ABSORB` 缺叶改写成
`SOLVABLE-OUTER-QUOTIENT EXACT-RELATION ON THE ACTUAL S-ORBIT CARRIER`；它没有关闭该缺叶。

---

## 1. 群论上真正成立的 quotient reduction

设 Scott base
\[
S=\prod_{C\in\Pi}D_C,
\qquad D_C\cong T_C,
\]
并只看逐条固定 maximal strips 的元素。应先把候选稳定子缩到
\[
N:=N_{\mathcal K}(S),
\]
而不能直接对整个 ambient kernel \(\mathcal K\) 取外商：full independent base中的一般元素并不规范化 diagonal strips。若已有 payload \(V\) 满足
\(\operatorname{Stab}_B(V)=S\)，则任何稳定 \(V\) 的 ambient 元素确实规范化 \(S\)，因为
\[
gSg^{-1}
=g\operatorname{Stab}_B(V)g^{-1}
=\operatorname{Stab}_B(V)=S.
\]
这才是进入 \(N\) 的合法理由。

对 \(N\) 的共轭作用给出
\[
N\longrightarrow\prod_{C\in\Pi}\operatorname{Aut}(D_C).
\]
若且仅若另有 centralizer gate
\[
C_N(S)=1,                                                    \tag{1.1}
\]
该映射才是单射。模去 \(S=\prod\operatorname{Inn}(D_C)\) 后得到
\[
N/S\hookrightarrow
\prod_{C\in\Pi}\operatorname{Out}(T_C).                    \tag{1.2}
\]
若允许置换 strips，则右端应改为带 strip permutation 的 wreath/semidirect ambient；只有逐 strip setwise fixed kernel 才落在直积 (1.2)。若存在中心化 \(S\) 的非平凡 frame，(1.2) 失败，该 frame也不能被称为 outer layer，必须另作 terminal 或细化 sector。

Schreier 定理（依赖有限单群分类）说明每个有限非阿贝尔单群的
\(\operatorname{Out}(T_C)\) 可解，所以 (1.2) 的子群 \(Q=N/S\) 可解。这一段群论归约是可接受的，但其精确量词是：

> 在 stripwise-fixed、normalizer-restricted、centralizer-free 的实际稳定子 ambient 中，且已经有 \(S\le H_{\rm fix}\le N\) 时，目标外层
> \(Q_H=H_{\rm fix}/S\) 是某个 solvable
> \(Q=N/S\le\prod_C\operatorname{Out}(T_C)\) 的子群。

它没有说 \(Q_H\) 在任何给定 permutation carrier 上是 relation group。

---

## 2. 决定性无限反例：两个 natural strips 的 diagonal odd correlation

### 2.1 构造

固定 \(J\ge1\)，取
\[
m>2^J+1,
\]
并取两条 maximal strips \(C_1,C_2\)，每条由 \(J\) 份 natural
\([m]\) copy 组成。令
\[
S=(\Delta_J A_m)\times(\Delta_J A_m),
\qquad
N=(\Delta_J S_m)\times(\Delta_J S_m).
\]
这里每个 \(\Delta_J\) 都是在该 strip 的 \(J\) 份 natural copies 上作共同重标号。于是
\[
N/S\cong C_2\times C_2.
\]
令目标为 parity-diagonal subgroup
\[
H=
\{(\sigma_1,\sigma_2)\in
\Delta_J S_m\times\Delta_J S_m:
\operatorname{sgn}(\sigma_1)=
\operatorname{sgn}(\sigma_2)\}.
\]
则
\[
S<H<N,
\qquad
H/S=\Delta C_2<C_2^2.                                      \tag{2.1}
\]
尤其，\(H\) 在每条 strip 上的 local projection都是
\(\Delta_J S_m\)：这是 socle \(\Delta_J A_m\) 的 proper almost-simple extension；目标的非平凡信息完全是“两条 strip 的 odd parity 必须相同”这一跨 strip correlation。

### 2.2 每个 literal atom都看不见独立 odd parity

令 full ground 为两条 strips 的全部 \(2Jm\) 个点，并取任意 literal one-marker atom
\[
w=(A,z)\in W(M).
\]
在 strip \(C_a\) 中，对每个 natural label \(x\in[m]\) 记录 membership vector
\[
\epsilon_a(x)=
\bigl(1_{(a,j,x)\in A}\bigr)_{j=1}^J\in\{0,1\}^J.          \tag{2.2}
\]
它至多有 \(2^J\) 种值。

若 marker \(z\) 位于 \(C_a\)，记其 label 为 \(x_0\)。在其余 \(m-1>2^J\) 个 labels 中，由鸽巢原理有两个不同 labels具有相同 (2.2)；交换这两个 labels得到一个 odd transposition，它在该 strip 的所有 \(J\) 份 copies上共同作用，逐点保持 \(A\) 的 membership，并固定 marker。若 marker不在 \(C_a\)，同一论证更容易，因为全部 \(m>2^J\) 个 labels可用。

因此，对每个 atom \(w\) 和每条 strip \(C_a\)，都存在
\[
	au_{a,w}\in \Delta_J S_m\setminus\Delta_J A_m
\]
只在 \(C_a\) 上作用且固定 \(w\)。所以 \(N/S\) 的四个 parity cosets都与点稳定子 \(N_w\) 相交，进而
\[
w^S=w^N.                                                    \tag{2.3}
\]
对所有 \(w\in W(M)\) 都成立，故
\[
S\backslash W(M)=H\backslash W(M)=N\backslash W(M).        \tag{2.4}
\]

### 2.3 exact relation 不存在

任何 \(H\)-invariant ordinary relation \(R\subseteq W(M)\) 都是
\(H\)-orbits之并。由 (2.4)，它也是 \(N\)-orbits之并，因此
\[
N\le\operatorname{Stab}_N(R).
\]
于是不存在
\[
R\subseteq W(M)
\quad\text{使}\quad
\operatorname{Stab}_N(R)=H.                                \tag{2.5}
\]
在 actual quotient carrier
\[
Y=S\backslash W(M)
\]
上，\(Q=N/S=C_2^2\) 的作用事实上是平凡的；目标
\(Q_H=\Delta C_2\) 不是 actual orbit-closed，更不可能是一个 subset stabilizer。把 \(Q\) 写成 chief series
\(1<C_2<C_2^2\) 不会制造不存在的区分 row。

这个反例是 relative ambient \(N\) 内的失败，因此扩大到 full-ground ambient只会更坏，不会修复 (2.5)。

---

## 3. 它如何同时击中 clean-room 的两个缺口

### 3.1 natural \(A_m\) same-sector odd frame

只取上述一条 strip，令
\[
S=\Delta_J A_m,
\qquad N=\Delta_J S_m.
\]
同一计数给出当 \(m>2^J+1\) 时
\[
S\backslash W(M)=N\backslash W(M).
\]
所以目标若不含 common odd relabelling，任何 \(S\)-invariant relation仍自动被该 odd frame稳定。这正是 clean-room 所说的 same-sector outsider：它不移动 strip、copy、marker species或 cardinality sector，不能交给 copy-moving top；而 chief-layer版也不能处理，因为 outer \(C_2\) 在 actual quotient palette上没有 faithful action。

因此，“whole-strip matching在 full independent simple base中 exact”仍然只说明
\[
\operatorname{Stab}_{A_m^J}(P)=\Delta_J A_m;
\]
它不说明在 \(\Delta_J S_m\) ambient中能排除 odd frame。

### 3.2 proper almost-simple overgroups与跨 strip correlation

两-strip版本中，每条 local projection已经是 proper overgroup
\(S_m>A_m\)，所以即使接受“每条 strip 的 \(T<L\le\operatorname{Aut}(T)\) 均被投影到 outer quotient”，仍需在 \(C_2^2\) 中恢复目标 \(\Delta C_2\)。式 (2.5) 证明这一 joint correlation在 actual literal carrier上不可恢复。

这也说明：

- “proper overgroups不产生新的 automorphism double-coset class”只控制 class inventory；
- “所有 local images都落入 \(\operatorname{Out}(T)\)”只控制群同态；
- 两者都不推出目标 subgroup在 quotient carrier上的 stabilizer equality。

所以现有 simple-socle FBGE证书不能仅靠 solvable outer bookkeeping升级成任意 proper almost-simple及任意跨-strip correlation的全称定理。

---

## 4. chief-layer调用缺少的精确前件

### 4.1 actual quotient carrier，而非抽象 \(Q\)

合法对象应是
\[
Y=S\backslash W(M)
\]
或 producer明确给出的、可由 literal atoms内在恢复的 \(S\)-orbit subcarrier。需要证明的是存在
\[
Z\subseteq Y,
\qquad
\operatorname{Stab}_{Q}(Z)=Q_H,                             \tag{4.1}
\]
并且其 pullback与原 socle payload/header sectors兼容。只知道
\(Q_H\le Q\) 且 \(Q\) solvable不蕴含 (4.1)。反例中 \(Q\) 在 \(Y\) 上平凡。

更弱的“所有 \(Q_H\)-orbits 的共同 stabilizer恰为 \(Q_H\)”也必须先证明；而要得到一个 single ordinary relation，还需把多个 separating rows压成一个 subset而不产生新 setwise permutations。不能把 abstract chief factors当作自动可用的独立 bits。

### 4.2 任意素数 \(p\)

solvable chief factors确实是 elementary abelian
\(V\cong\mathbf F_p^r\)，其中 \(p\) 可以是任意素数。但最终 relation choice的 indicator cube是 characteristic two；这与 chief factor的特征 \(p\) 不是一回事。对每个实际 \(V\)-action仍需证明：

1. actual quotient palette上作用忠实；
2. 有足够的真实、互异 orbit rows；
3. bad affine cosets在当前 offset下不覆盖可选 cube；
4. 后层 patch不会恢复前层已排除 outsiders。

`q_ge3_rcfc_chief_layer_affine_compiler_theorem_zh.md` 的输入是 full
\(q\)-ary word palette、\(q\ge3\)，并显式假设 global
\(q\)-closedness。它不能在没有新桥接定理时直接套到当前 one-marker binary
\(W\)-quotient carrier。尤其其 odd-\(p\) regular-subset/row-freezing分支依赖实际 orbit inventory；Schreier没有提供该 inventory。

### 4.3 nonnormal target

一般 \(Q_H\le Q\) 可以不是正规子群。此时不能把 \(Q/Q_H\) 当群逐 chief factor处理。至少必须先取
\[
K_0=\operatorname{core}_Q(Q_H)
\]
并在 actual coset/quotient carrier上处理 core-free action，再对 normal kernels作 chief refinement。需要证明每个 nonnormal affine或 nonabelian primitive branch都由**当前 actual carrier**检测。反例中的
\(Q_H=\Delta C_2\triangleleft C_2^2\) 甚至是正规子群，仍然失败；所以补一句“nonnormal时取 core”远不足以修复方案。

### 4.4 cocycle与 actual fibres

在 fixed-strip absorption层，若
\[
S\le H_{\rm fix}\le N_N(S),
\]
则 \(H_{\rm fix}\) 已是 quotient map \(N\to N/S\) 下
\(Q_H=H_{\rm fix}/S\) 的完整原像：
\[
H_{\rm fix}=\pi^{-1}(Q_H).
\]
因此一旦 (4.1) 真正成立，其 pullback自动保留所有 \(S\)-cosets；集合截面的 factor-set落在 \(S\) 中，不要求扩张裂开。换言之，cocycle在这个正确 quotient接口上不是首要障碍。

但若 compiler只编码 abstract frame representatives而不是 actual \(S\)-orbits，或 target并不包含完整 \(S\)，则上述原像等式失效，必须重新证明 fibre exactness。后续 copy-moving层仍必须用一个 common actual lift；outer chief layers不能授权逐 strip独立选择 lifts。

关键是：cocycle论证只能证明“已有 exact quotient selector可以安全拉回”，不能证明该 selector存在。反例正是在 selector存在性之前失败。

---

## 5. 对拟议 compiler 的逐门验收

| 门 | 判定 | 理由 |
|---|---:|---|
| 逐 strip socle \(T\) graph exact | **局部 PASS** | 现有 FBGE只在声明的 full simple base ambient中支持此项 |
| 候选稳定子进入 \(N_{\mathcal K}(S)\) | **CONDITIONAL** | 需先有 `Stab_B(payload)=S` |
| \(N/S\le\prod\operatorname{Out}(T_C)\) | **CONDITIONAL** | 需 stripwise fixed、无 strip permutation、且 \(C_N(S)=1\) |
| Schreier给 \(Q\) solvable | **PASS（CFSG依赖）** | 对有限非阿贝尔简单 socles成立 |
| 所有 proper \(T<L\le\operatorname{Aut}(T)\) 自动处理 | **FAIL** | subgroup inventory不等于 actual packet stabilizer equality |
| 跨 strip \(L\)-correlations自动由 chief layers处理 | **FAIL** | 两-strip \(\Delta C_2<C_2^2\) 反例 |
| natural \(A_m\) same-sector odd frame | **FAIL** | \(m>2^J+1\) 时 outer quotient在 \(S\backslash W\) 上平凡 |
| 任意 prime \(p\) | **NOT PROVED** | 需 actual odd-\(p\) orbit rows、noncover和保护证明 |
| nonnormal target | **NOT PROVED** | chief series of ambient不能替代 core-free actual action |
| arbitrary cocycle | **PASS only after exact quotient selector** | full-preimage pullback安全，但不产生 selector |
| actual quotient orbit-closedness | **FAIL in general** | 反例给出平凡 quotient action |
| `Stab_𝒦(V)=H_fix` | **NOT DERIVED** | 原缺叶仍在，只是改名 |

---

## 6. 可接受的修正版接口

若要保留该思路，定理必须 fail closed 地写成：

1. 先用 socle packets证明候选 stabilizer位于
   \(N=N_{\mathcal K}(S)\) 且 base stabilizer恰为 \(S\)；
2. 验证 stripwise-fixed与 \(C_N(S)=1\)，得到 actual solvable
   \(Q=N/S\le\prod_C\operatorname{Out}(T_C)\)；
3. 在**实际 carrier** \(Y=S\backslash W(M)\)（或经证明 faithful、literal、intrinsic 的 subcarrier）上，独立证明目标
   \(Q_H=H_{\rm fix}/S\) 有 single-relation exact selector；
4. chief-layer递归必须显式覆盖任意 \(p\)、nonnormal core branch、active affine-coset保护和 single-relation压缩；
5. selector pull回后实际验证
   \[
   \operatorname{Stab}_N(V)=H_{\rm fix},
   \qquad
   \operatorname{Stab}_B(V)=S;
   \]
6. 若 natural \(A_m\) 出现 \(m>2^J+1\) 的 orbit-equivalence，则不得把它路由到 outer-chief terminal；必须继续到一个真正扩大 contexts 的较小/不同结构分支，或承认该 relative target在当前 carrier上不是 \(W\)-closed。

第 3 项正是当前未证且一般为假的 universal premise。若把它作为假设，所得只是一条正确但条件性的 quotient pullback lemma；若不把它作为假设，第二节反例否定定理。

---

## 7. 最终状态

```text
SOCLE-T STRIP GRAPH EXACTNESS                         LOCAL PASS
NORMALIZER / OUTER QUOTIENT REDUCTION                CONDITIONAL PASS
SCHREIER SOLVABILITY                                 PASS (CFSG)
SOLVABILITY => ACTUAL SINGLE-RELATION SELECTOR        FALSE
PROPER ALMOST-SIMPLE LOCAL PROJECTIONS                NOT SUFFICIENT
CROSS-STRIP OUTER CORRELATIONS                        COUNTEREXAMPLE
NATURAL A_m SAME-SECTOR ODD FRAME                     COUNTEREXAMPLE
ARBITRARY PRIME p CHIEF COMPILER                      NOT PROVED
NONNORMAL TARGET                                      NOT PROVED
COCYCLE PULLBACK                                      SAFE ONLY AFTER SELECTOR
ACTUAL QUOTIENT ORBIT-CLOSEDNESS                      FAILS IN GENERAL
JOINT KERNEL-EXACT ABSORPTION                         STILL OPEN
```

因此，solvable outer-frame chief-layer方案**没有同时修复** clean-room 的 proper almost-simple overgroups与 natural \(A_m\) same-sector odd frame。首要阻塞不是 Schreier，而是 actual quotient action的 faithfulness/orbit-closedness；两条 large-natural strips 的 diagonal-parity构造已给出一个直接、无限族、relative-ambient反例。