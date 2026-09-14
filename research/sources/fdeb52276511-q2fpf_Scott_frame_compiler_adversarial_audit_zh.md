# frame-equivariant Scott compiler：终审敌对审计与四模式首残差

## 0. 判决

\[
\boxed{\textbf{REJECT 当前 frame compiler；不能接成无条件 exact-}W\textbf{ producer。}}
\]

更准确地说：

- 已有 Scott **base** packet（regular-subset whole-strip、natural \(A_m\) whole-strip）可在各自声明的 full independent base 中 exact；
- 但“把一个 top atom 的 whole-copy lift 与一个 base strip packet塞进同一个 global \(W\)-atom”不是一个合法的一般编译器；
- 当前材料没有给出既保留 top quotient、又保留 base subset signatures、又对 actual frame/cocycle 等变的 literal 多原子替代构造；
- 因此 source extraction 的结构骨架与 HET lifting lemma可保留，但 generic Scott producer premise尚未解除。

当前四模式状态仍是

| mode | 状态 |
|---|---|
| `01` | CLOSED |
| `11` | CLOSED（由 `01` rooted insertion） |
| `00` | **OPEN / conditional** |
| `10` | **OPEN / conditional**（依赖 `00`） |

首残差为

\[
\boxed{\textsf{GENERIC-SCOTT-FRAME-EQUIVARIANT-PRODUCER-TOTALITY}.}
\]

它至少包含 regular-port actual-frame 等变选择与 finite no-regular frame-safe bank；本审计还表明，若拟议修复使用“top whole-copy occupancy 与 base packet逐 atom叠加”，则在到达那两个旧 gate 以前已经失败。

---

## 1. 冻结拟议编译器的字面对象

设 copies 为 \(X_i\)，global carrier 为
\[
W(M)=\{(A,z):\varnothing\ne A\subsetneq M,\ z\notin A\}.
\]
一个 top atom \((J,r)\in W(I)\) 的标准 whole-copy lift要求：

- \(i\in J\Rightarrow X_i\subseteq A\)；
- marker 位于 \(X_r\)，且 \(r\notin J\)；
- 若要由该 profile字面恢复 top atom，至少必须能内在辨认“whole occupied copies”与 marked unoccupied copy。

一个 regular-subset Scott seed则要求在每个 active strip coordinate \(i\in C\) 中保留一个 proper subset \(R_i\subsetneq X_i\)，并由这些 local components恢复同一个 diagonal parameter。natural \(A_m\) signature seed同样要求每个 strip copy提供真实 membership bit；maximal matching packet则要求 source singleton与另一 copy中的 marker。

这两种数据使用的是同一个 source \(A\) 与同一个 marker \(z\)，不是两个可独立叠放的字段。

---

## 2. 最小实际反例：whole-copy occupancy 抹掉 base signatures

取最小 nonabelian natural Scott 实例
\[
X_1\sqcup X_2,\qquad
B=A_5(X_1)\times A_5(X_2),\qquad
D=\operatorname{diag}(A_5)<B.
\]
在 copy set \(\{1,2\}\) 上取 top atom
\[
(J,r)=(\{1\},2).
\]
其 whole-copy/marked-empty lift只能具有
\[
A\cap X_1=X_1,\qquad A\cap X_2=\varnothing,
\qquad z=f_2(p)\in X_2.
\tag{2.1}
\]
于是：

1. copy 1 的任何 base subset \(R_1\) 被 whole occupancy覆盖：\(X_1\cup R_1=X_1\)；
2. copy 2 若加入 nonempty \(R_2\)，便破坏“marked empty copy 2”的 top profile；若不加入，则第二个 base bit完全丢失；
3. 唯一 marker已经用于 top 的 marked copy，不能再提供一个独立 base marker字段。

坚持保持 top profile (2.1) 时，所得到的 diagonal orbit为
\[
P=(X_1,f_2(p))^D
 =\{(X_1,f_2(a)):a\in[5]\}.
\]
但 \(A_5\) 在五点上可迁，且第一因子把 \(X_1\) 作为全集固定，故
\[
\operatorname{Stab}_{B}(P)=B>D.
\tag{2.2}
\]
所以该 atom没有编码 diagonal coupling；旧 base ghost整个恢复。这个反例是 literal \(W(X_1\sqcup X_2)\) 反例，不依赖有限搜索、外加颜色或作用域扩大。

本轮另以独立穷举重放：生成五点自然作用的全部 60 个偶置换，枚举 \(B=A_5^2\) 的 3600 个元素并逐个检验 \(P\) 的 setwise stabilizer，输出为

```text
A5_order=60
B_order=3600
D_order=60
P_size=5
Stab_B(P)_order=3600
Stab_equals_B=True
Stab_equals_D=False
```

对 regular-subset seed同理：selected whole copy把 proper regular subset变成全集，marked-empty copy禁止放入其 regular subset。对 natural maximal matching packet也同理：whole copy与 singleton source不是同一 occupancy sector。

因此以下一般断言为假：

> 每个 top atom都可由一个 global one-marker atom同时携带 whole-copy top datum与一个 full-strip base-exact packet。

可能存在使用**多个** global atoms与专门 profile code的修复，但那是一个尚未给出的新 theorem，不能由单 atom叠加推出。

---

## 3. 一个 marker 的双重用途并未被证明

“marker同时标 top copy与 base strip”只在非常特殊的 incidence下可能：top marked copy必须落在相关 strip内，而且 base packet必须容许该 copy的 source restriction与 top 的 empty/occupancy要求相容。一般 first-change tree没有这两个保证：

- top marked copy可在当前 Scott strip之外；
- 即使在 strip内，regular/signature seed通常要求该 copy中有 nonempty proper source，而 top atom要求它 empty；
- 改把 marker放进另一 copy会改变 top atom；增加第二 marker则离开 canonical \(W\) carrier。

因此“global \(W\) 只有一个 marker”不是免费复用资源，而是一个真实兼容性约束。当前 compiler没有给出对所有 top atoms、strips及 marker sectors的总定义。

---

## 4. 不同 top atoms 的无色并：缺少 common transporter

需要区分三个命题：

1. 每个 decorated atom仍落在其目标 orbit中；
2. stabilizer保持每个 top-orbit species或其无色并；
3. 存在一个共同 \(h\in H\) 同时匹配全部 top/frame data。

前两项不推出第三项。closure 型信息只有
\[
\forall w\ \exists h_w\in H,
\]
而 Scott/HET assembly需要
\[
\exists h\in H\ \forall\text{ packet fibres}.
\]

若对不同 top atoms分别取 transported base packets再作普通并，必须额外证明：

- top fibres在最终 relation中可内在恢复；
- 无色 union的 induced top stabilizer恰为目标 top，而不只是保持各目标 orbit；
- representative stabilizer固定所选 base packet；
- transporter choice相差的元素落在已证明的 base stabilizer中。

当前拟议 compiler只给逐 atom/逐 orbit transport，没有给最终 union的 induced-top stabilizer等式。尤其在 §2 的 occupancy覆盖后，原本应区分 fibres的 base signatures已经消失，不能再用 construction-time namespace补救。

只有先得到一个真正 exact 的较小 top selector，并证明其 lift是 orbit-reflecting且与 base payload处于不冲突的 intrinsic sectors，才能从 top image选出**一个** common transporter。现有“whole-copy top atom + 同 atom base payload”不满足该前件。

---

## 5. frame/cocycle twists 会恢复旧 base ghosts

regular seed自由只证明
\[
\operatorname{Stab}_{B_C}(x_C)=1,
\qquad
\operatorname{Stab}_{B_C}(x_C^{D_C})=D_C.
\]
它不证明 frozen frame \(F_C\) 固定该 \(D_C\)-orbit。若 \(f\notin B_C\)，从
\[
x_C^b=x_C^f
\]
不能使用 \(B_C\)-regularity推出 \(b=f\)。因此把 frame images饱和为
\[
\bigcup_{f\in F_C}(x_C^{D_C})^f
\]
后，base stabilizer可能严格扩大。

natural parity-half给出最直观的 regression sentinel：一个 odd frame交换两个 \(A_m\)-halves；把两 half合并正好恢复 \(S_m\)-orbit。故“frame不固定所选 half，就把 frame orbit全并起来”会重新引入 \(A_m<S_m\) ghost。只有当该 odd lift确属目标、且最终 ambient/common-transporter计算逐字包含它时才是正确行为；任意 normalizer saturation不合法。

非分裂 extension还要求对 actual lifts而非抽象 top元素检查。若 top representative带 cocycle/base correction，正确条件是
\[
P_C^{\widetilde f}=P_C
\quad(\widetilde f\text{ 为目标中的 actual lift}),
\tag{5.1}
\]
并且不同 representatives的差必须由 \(D_C\) 吸收。仅证明 abstract frame规范化 \(D_C\)，或仅证明 top action置换 strips，都不推出 (5.1)。当前材料没有对所有 regular actions/twist classes给出这种 equivariant orbit choice，也没有证明 saturation后的 base stabilizer仍为 \(D_C\)。

---

## 6. 可保留与不可接回的链条

### 可保留

- Scott decomposition与已有 R/A packet的 full-base exactness定理；
- outside-strip freedom（在 packet确实只用 strip内数据时）；
- source extraction的 `core before chief`、minimal-normal二分及严格降次骨架；
- quotient fidelity；
- HET same-carrier lifting作为**条件 lemma**；
- exact \(Z\subseteq W\Rightarrow00\) 的 complement-minus compiler；
- rooted insertion：`00→10`、`01→11`。

### 当前不可接回为无条件结论

\[
\text{generic Scott total}
\Rightarrow
\text{RPP producer contract discharged}
\Rightarrow
\text{HET unconditional}
\Rightarrow
\exists Z\subseteq W\text{ exact}
\Rightarrow00/10.
\]

第一箭头的前件未成立；§2 已反驳当前逐 atom frame compiler。下游 theorem不能修复上游 producer缺失。

---

## 7. 关闭义务

要把判决改为 ACCEPT，至少须提交一个新 literal compiler并逐项证明：

1. **carrier formula**：明确每个 global atom的 source与唯一 marker；不得把 top/base当作两个独立字段；
2. **occupancy compatibility**：whole-copy header不得覆盖 regular/signature components；若用多原子，给出不冲突的 intrinsic profile sectors；
3. **top exactness**：最终无色 union的 induced top stabilizer恰为目标 top；
4. **base exactness**：在每个 top fibre及总 union中均证明 `Stab_B=S`，不是只证明 seed orbit；
5. **actual-frame equivariance**：对 actual cocycle lifts验证 representative-stabilizer gate，而非 abstract normalizer invariance；
6. **common transporter**：从最终 relation推出一个 `∃h∀C`，不得使用逐 atom的 `∀w∃h_w`；
7. **finite rows**：完成所有 no-regular action/twist/frame types的 actual-`W` manifest与稳定子重放；
8. **regression**：必须显式通过本报告的 `A5^2`, top atom `({1},2)` sentinel。

在这些义务完成前，任何 `four_pattern_unconditional_FINAL_*` 中把 generic Scott、HET producer contract及 `00/10` 标成无条件 CLOSED 的标题均应撤回或降级为条件性陈述。

---

## 8. 最终状态块

```text
ONE-MARKER TOP+BASE SINGLE-ATOM COMPILER       REJECT
WHOLE-COPY OCCUPANCY PRESERVES BASE SIGNATURE  FALSE
MINIMAL SENTINEL                               diag(A5) < A5^2, top ({1},2)
DECORATED TOP UNION -> COMMON TRANSPORTER       NOT PROVED
REGULAR ACTUAL-FRAME EQUIVARIANT CHOICE         OPEN
COCYCLE-LIFT REPRESENTATIVE GATE                OPEN
FINITE NO-REGULAR FRAME-SAFE BANK               OPEN

SCOTT BASE PACKETS (in stated base scope)       RETAIN
RPP STRUCTURAL EXTRACTION                       RETAIN
HET LIFTING LEMMA                               RETAIN AS CONDITIONAL
HET PRODUCER CONTRACT                           NOT DISCHARGED
GLOBAL EXACT SINGLE-W PRODUCER                  OPEN

01 / 11                                         CLOSED
00 / 10                                         OPEN / CONDITIONAL
FIRST FOUR-MODE RESIDUAL                        GENERIC-SCOTT-FRAME-EQUIVARIANT-PRODUCER-TOTALITY
```
