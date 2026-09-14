# `GENERIC-NONABELIAN-SCOTT-W`（FINAL）：full-`T^I` 版本

## 0. 修订判决

旧稿把 natural `A_m` 的 moving-spectator chirality packet 从较小的 common-relabeling envelope 升格为 full independent base `A_m^I` 中的 pair-exact packet；该步无效。本稿删除 contextual pair packet，并把 generic Scott 终端改写为 **whole-strip packets**。

只允许三类 producer：

1. **regular-subset graph orbit**；
2. **natural `A_m` maximal whole-strip**；
3. **finite no-regular exceptions**。

前两类在本文中给出 full-`T^I` 稳定子证明。第三类被明确写成有限 bank 合同；没有该合同的逐行实物时，不得把总定理称为无条件 CLOSED。

---

## 1. Scott 数据与正确目标

令
\[
M=\bigsqcup_{i\in I}X_i,\qquad
B=\prod_{i\in I}T_i,
\]
其中每个 `T_i` 是同一个有限非阿贝尔单群 `T` 的 faithful primitive permutation representation。设 `B\trianglelefteq E\le S_M`，`H\le E`，且
\[
S:=H\cap B
\]
向每个 `T_i` 满射。Scott lemma 给出 partition `\Pi` of `I`，使
\[
S=\prod_{C\in\Pi}D_C,
\qquad
D_C=\{(\alpha_i(t))_{i\in C}:t\in T\},                 \tag{1.1}
\]
其中 `\alpha_i:T\to T_i` 是 isomorphisms。

对 strip `C` 记
\[
B_C=\prod_{i\in C}T_i,
\qquad B_{C^c}=\prod_{i\notin C}T_i.
\]
一个合格的 whole-strip packet `P_C\subseteq W(M)` 必须满足：

- **full-base exactness**
  \[
  \operatorname{Stab}_{B}(P_C)=D_C\times B_{C^c};       \tag{1.2}
  \]
- **outside-strip freedom**：每个 atom 的 source 与 marker 均只用 `\bigsqcup_{i\in C}X_i`，所以 `B_{C^c}` 点态固定 packet；
- **intrinsic strip tag**：从 atom 的 source-support blocks 与 marker block恢复 `C`，故不同 strips 的 namespaces 不混合；
- **frame gate**：令 `F_C` 是 `H` 中 setwise stabilizing `C` 的实际 strip frame image，packet 必须对 `F_C` 不变。若做不到，必须返回 `OPEN`，不能以任意 frame saturation 代替证明。

注意 (1.2) 是在 **full `T^I`** 中的等式；只在 context envelope 中 exact 不合格。

---

## 2. Producer R：regular-subset graph orbit

假设每个 port action `T_i\curvearrowright X_i` 有 regular subset `R_i\subset X_i`：
\[
\operatorname{Stab}_{T_i}(R_i)=1.                       \tag{2.1}
\]
对非平凡 `T_i`，`R_i` 自动既非空也非全集。固定 `r\in C` 与 `m_r\in X_r\setminus R_r`，令
\[
x_C=\left(\bigcup_{i\in C}R_i,\,m_r\right)
   \in W\!\left(\bigsqcup_{i\in C}X_i\right).           \tag{2.2}
\]
由 (2.1)，
\[
\operatorname{Stab}_{B_C}(x_C)=1.                       \tag{2.3}
\]

先定义 base graph orbit
\[
P_C^0:=x_C^{D_C}.                                         \tag{2.4}
\]
若 `b\in B_C` 稳定 `P_C^0`，则 `x_C^b=x_C^d` 对某个 `d\in D_C`；现在 `bd^{-1}\in B_C`，所以由 (2.3) 得 `b=d\in D_C`。反向包含显然，因此
\[
\operatorname{Stab}_{B_C}(P_C^0)=D_C.                   \tag{2.5}
\]
把 packet 以 empty spectators 嵌入 `W(M)`，立即得到 (1.2)。

这一步同时处理 permutation-nonisomorphic ports 与 abstract automorphism twists：twist 已进入 `D_C`，证明只使用 regular seed 在整个 `B_C` 中自由，不要求 twist 由点集 bijection实现。

令 `F_C` 为 frozen `H` 中 setwise stabilizing `C` 的实际 frame image。**必须另外检查**
\[
fP_C^0=P_C^0\qquad(\forall f\in F_C).                   \tag{2.6}
\]
若 (2.6) 成立，取 `P_C=P_C^0`。若失败，不能把 `P_C^0` 任意扩大成 `F_C`-orbit union后仍引用 (2.5)：`f` 不在 `B_C` 时，从 `x^b=x^f` 不能使用 `\operatorname{Stab}_{B_C}(x)=1` 推出 `b=f`。因此 frame saturation必须另有 exactness证明；没有证明就 fail-closed。

**关键修复。** 不是先造 pair packet再让 moving spectators帮助它 exact；而是一次使用 strip 内所有 coordinates，使 seed 对整个 `B_C` 自由。strip 外 coordinates完全不参与。base exactness无条件成立；top/frame equivariance是独立 gate，绝不由 regularity偷推。

---

## 3. Producer A：natural `A_m` maximal whole-strip

设 `T_i=A_m(X_i)` 为 natural action，且 strip twists由 bijections
\[
f_i:\Lambda\to X_i,\qquad |\Lambda|=m
\]
实现。`A_6` 的 exceptional non-geometric outer twists不属于本节，进入 finite bank。

### 3.1 Maximal whole-strip matching packet

对 `|C|\ge2` 定义
\[
P_C^{\rm nat}:=
\left\{
  (\{f_i(a)\},f_j(a)):
  a\in\Lambda,\ i,j\in C,\ i\ne j
\right\}.                                                \tag{3.1}
\]
这是 literal `W` 的 weight-one subset；source 与 marker只用 strip `C`。它包含 strip 内**全部 ordered copy pairs**，所以不选 root、不选 spanning tree、不选 parity half。

若 `g=(g_i)_{i\in C}\in\prod_{i\in C}S(X_i)` 稳定 (3.1)，则对每个 `i\ne j`，perfect matching
\[
f_i(a)\longleftrightarrow f_j(a)
\]
被保持。因此存在同一个 `s\in S_m` 使
\[
g_i=f_i s f_i^{-1}\qquad(\forall i\in C).               \tag{3.2}
\]
反之这样的 common relabelling显然保持 (3.1)。故
\[
\operatorname{Stab}_{\prod S(X_i)}(P_C^{\rm nat})
 =\widetilde D_C\cong S_m.                               \tag{3.3}
\]
与 independent even base 相交即得
\[
\operatorname{Stab}_{B_C}(P_C^{\rm nat})
 =\widetilde D_C\cap A_m^C=D_C.                          \tag{3.4}
\]
所以 natural producer 在 full `A_m^C` 中 exact；它不需要 contextual spectators，也不需要 `m\le1+2^J` 的 chirality阈值。

若 `C={i}`，则 `D_C=B_C`，该 strip无需任何约束，取空 packet即可。

### 3.2 Top/frame 安全

(3.1) 是 maximal whole-strip 对象：它包含全部 ordered pairs，故任何保持 strip、natural label identifications 与 twisted diagonal `D_C` 的实际 copy permutation/common relabelling都保持它。不存在“edge stabilizer交换两个 parity halves”的问题，因为本构造根本不选 parity half。

natural odd common relabelling可稳定 packet，但它不在 base `A_m^C` 中；(3.4) 只把 base稳定子切到 `D_C`。若该 odd frame属于 `H`，保留它正是正确行为；若不属于 frozen `H`-frame，则不能把它加入 `N_C`，应由更早的 frame/top row排除。

这正是旧稿 moving-spectator 缺口的修复：packet只依赖当前 strip，full-base calculation由 (3.3)--(3.4) 完成，strip 外完全自由。

---

## 4. Producer F：finite no-regular exceptions

Seress 的 primitive no-regular-subset classification留下 natural alternating family与有限 exception list。natural family已由 §3 接收。其余 finite rows必须由一个**actual whole-strip bank**接收。

对每个 exception action、每个实际 automorphism-twist/frame type及每个所需 strip size，bank 必须给
\[
P_{C,\xi}\subseteq
W\!\left(\bigsqcup_{i\in C}X_i\right)                   \tag{4.1}
\]
并逐行验证：

1. `P_{C,\xi}` 是一个无色 subset，不是 coloured words 或 relation tuple；
2. `\operatorname{Stab}_{B_C}(P_{C,\xi})=D_C`，以元素包含或 containment+order equality验证；
3. packet 对实际 `F_C` invariant；
4. active support恰为 `C`，所以 strip 外 `B_{C^c}` 自由；
5. 不同 top-conjugate strips的 support tag内在可恢复；
6. finite table的 universe 来自明确的 no-regular classification，而非 bounded-degree外推。

可用 pair bank时，全部 same-strip pairs的 ordinary union可以恢复 `D_C`，但每个 pair packet也必须在 independent pair base中 exact且对 pair frame invariant。若这些检查只对一个 seed orbit、一个 q-word relation或较小 context envelope成立，就不满足 (4.1)。

现有 `A_6` 四 outer-class `W_{12}` bank 满足 pair exactness、normalizer invariance与 private-pair条件，可按 Scott pair recovery扩展任意 strip。其他 finite rows是否满足本节合同，必须由各自实物决定；不能由“十行 q-word witness exact”自动推出。

---

## 5. Whole-strip assembly

假设每个 `C\in\Pi` 已由 R/A/F 三者之一产生合格 packet `P_C`。对 `H` 在 strips 上的每个 orbit选代表；frame invariance保证
\[
P_{hC}:=hP_C
\]
与 transporter选择无关。置
\[
Z_{\rm Sc}:=\bigcup_{C\in\Pi}P_C\subseteq W(M).          \tag{5.1}
\]
这是普通无色并。

### 5.1 Full-base exactness

不同 strip packets 的 active support `C` 内在可恢复；`B` 不置换 blocks。因此 `b\in B` 稳定 (5.1) 当且仅当逐个稳定 `P_C`。由 (1.2)，
\[
\operatorname{Stab}_{B}(Z_{\rm Sc})
 =\bigcap_{C\in\Pi}(D_C\times B_{C^c})
 =\prod_{C\in\Pi}D_C=S.                                 \tag{5.2}
\]
这里没有 contextual envelope，也没有逐 pair 的 moving spectators。

### 5.2 Common transporter

由 construction，`HZ_{\rm Sc}=Z_{\rm Sc}`。若 `g\in BH` 稳定 `Z_{\rm Sc}`，写 `g=bh`，其中 `b\in B,h\in H`。则
\[
b=gh^{-1}\in\operatorname{Stab}_{B}(Z_{\rm Sc})=S\le H,
\]
故 `g\in H`。于是
\[
\operatorname{Stab}_{BH}(Z_{\rm Sc})=H.                 \tag{5.3}
\]
这是一次 `\exists h\,\forall C` 的 common transporter，不是逐 strip transporter拼接。

---

## 6. 精确定理与 fail-closed 状态

> **Generic Scott theorem（producer-complete form）。** 若 Scott packet `T^I` 的每个 strip均落入 R/A/F 三类之一，且对应 packet通过 full-base、outside-free、intrinsic-tag、actual-frame 四项 gate，则 (5.1) 是一个 literal `Z_{Sc}\subseteq W(M)`，满足 (5.2)--(5.3)。

其中：

- R（regular-subset graph orbit）：full-base exactness无条件证明；actual frame equivariance必须通过 (2.6)，失败时不得饱和越权；
- A（natural `A_m` maximal whole-strip）：本文无条件证明，包含所有 geometric twists与其 natural frame；
- F（finite no-regular exceptions）：有限、可判定，但必须逐行有 actual whole-strip/frame-safe bank。

因此本文件给出了**正确的 generic theorem schema**，并彻底删除旧 moving-spectator 升格。但在 R-frame gate未证明对所有 regular rows total、且 F-bank未逐行验收前，字面状态只能是

```text
REGULAR-SUBSET BASE PRODUCER            PROVED
REGULAR-SUBSET FRAME EQUIVARIANCE       FAIL-CLOSED GATE / NOT AUTOMATIC
NATURAL A_m MAXIMAL WHOLE-STRIP         PROVED
MOVING-SPECTATOR PAIR UPGRADE           DELETED
OUTSIDE-STRIP FREEDOM                   PROVED
FULL-T^I BASE EXACTNESS                 PROVED FOR R/A
TOP/FRAME COMPATIBILITY                 PROVED FOR A; GATED FOR R/F
FINITE NO-REGULAR BANK                  REQUIRES ROW-BY-ROW CONTRACT
GENERIC SCOTT TOTALITY                  CONDITIONAL ON R-FRAME + FINITE BANK
FULL-GROUND BLOCK/HEADER OUTSIDERS       NOT CLAIMED HERE
```

`S5^{exc}<S6` 仍是 core-free nonnormal two-sector endpoint，不属于 `T^I` Scott producer。full-ground point-orbit/block destroyers仍交给 outer/RPP/W-NEST；本定理只处理 projection-preserving semisimple packet。