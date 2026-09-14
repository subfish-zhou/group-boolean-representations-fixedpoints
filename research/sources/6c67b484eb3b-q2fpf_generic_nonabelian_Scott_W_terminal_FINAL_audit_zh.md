# `GENERIC-NONABELIAN-SCOTT-W`（FINAL）敌对验收与 RPP/四模式状态

## 0. 最终判决

对

- `/home/azureuser/q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_zh.md`

作 full-carrier、full-base、outside-strip、top/frame 与 downstream producer-contract 审计，判决为：

\[
\boxed{\text{修复后的 R/A full-base 数学内核 ACCEPT；generic total theorem 当前仍 CONDITIONAL。}}
\]

旧审计的最小反例——natural `A_m` moving spectators只在 `B_nat` 中 exact，却被当作 `A_m^I` pair exact——已被真正删除。新的 natural packet是 maximal whole-strip matching relation，在 full independent base中直接计算稳定子。

但 producer R 的 base graph orbit虽 exact，regularity本身不保证 frozen frame保持所选 orbit；任意 frame saturation也不保 exact。与此同时，现有 finite evidence尚未逐行证明所有 no-regular exceptions 的 **whole-strip、actual-frame-safe、full-base** bank。故不能把 source extraction、HET producer contract、`00/10` 与四模式重新标成无条件 CLOSED。

当前首残差应合并写成
\[
\boxed{\textsf{GENERIC-SCOTT-FRAME/FINITE-PRODUCER-TOTALITY}.} \tag{0.1}
\]

它含两个字面子义务：regular graph-orbit 对每个 actual strip frame的 equivariant exact choice，以及 finite no-regular whole-strip bank。它早于 downstream HET lifting：后者的 lifting lemma本身可保留，但其 Scott producer premise尚未完全实例化。

---

## 1. 审计标准

对每个 Scott strip `C`，审计不是问 packet 是否在某个 convenient envelope 中 exact，而是逐字检查：

1. packet 是否为 literal `P_C\subseteq W(M)`；
2. 是否
   \[
   \operatorname{Stab}_{T^I}(P_C)=D_C\times T^{I\setminus C}; \tag{1.1}
   \]
3. strip 外 coordinates 是否真正自由，而不是作为 moving spectators参与 exactness；
4. strip tag是否由 atom内在恢复；
5. top/frame transport是否 choice-independent；
6. frame saturation是否有稳定子证明，而非一句“闭性会排除额外元素”；
7. whole-strip assembly是否使用一次 common transporter；
8. producer universe是否恰由 regular / natural / finite-no-regular 三分穷尽。

---

## 2. Producer R：base exactness ACCEPT；frame totality OPEN

### 2.1 Full-`T^I` exactness

regular subsets `R_i` 使 whole-strip seed `x_C` 满足
\[
\operatorname{Stab}_{B_C}(x_C)=1.
\]
取 base graph orbit `P_C^0=x_C^{D_C}`。若 `b\in B_C` 稳定该 orbit，则
\[
x_C^b=x_C^d
\]
对某个 `d\in D_C`；此时 `bd^{-1}\in B_C`，seed自由性迫使 `b=d\in D_C`。这是合法的元素级双向包含。

### 2.2 Outside strips

seed 的 source 与 marker均只在 `C` 内；empty-spectator embedding使 `B_{C^c}` 点态固定 packet。因此 (1.1) 字面成立，而不是只在 `B_C` 中成立。

### 2.3 Top/frame 的敌对反查

regularity只给 `\operatorname{Stab}_{B_C}(x_C)=1`，不控制 `B_C` 外的 frame。若直接取 `x_C^{N_C}`，从 `x_C^b=x_C^n` 只能得到 `bn^{-1}\in\operatorname{Stab}_{\langle B_C,N_C\rangle}(x_C)`；不能用较小的 `B_C`-stabilizer推出 `b=n`。因此旧式 normalizer saturation证明无效。

正确 gate 是逐 actual strip stabilizer检查 `fP_C^0=P_C^0`。通过则 packet兼容 frame；失败则必须另造 frame-equivariant exact packet或继续 context expansion，不能饱和后仍引用 base exactness。

判定：

```text
REGULAR SEED IN FULL STRIP BASE       PASS
ABSTRACT TWISTS IN D_C                PASS
OUTSIDE STRIPS FREE                   PASS
BASE GRAPH-ORBIT EXACTNESS            PASS
ACTUAL FRAME EQUIVARIANCE             GATED / NOT AUTOMATIC
ARBITRARY NORMALIZER SATURATION       REJECT
FULL-GROUND BLOCK DESTROYERS          OUT OF SCOPE, CORRECTLY
```

---

## 3. Producer A：ACCEPT，并关闭旧 fatal gap

### 3.1 不再使用 contextual chirality

新 packet
\[
P_C^{nat}=
\{(\{f_i(a)\},f_j(a)):a\in[m],\ i\ne j\in C\}
\]
只使用 strip `C` 内的 weight-one matching atoms。没有任何 strip外 signature bit，也没有 `m\le1+2^J` 的 parity-half前提。

### 3.2 Full independent base calculation

在 `\prod_{i\in C}S(X_i)` 中，稳定全部 ordered matchings恰强制一个 common `s\in S_m`；故稳定子是 twisted diagonal `S_m`。与 `A_m^C` 相交恰为 twisted diagonal `A_m`：
\[
\operatorname{Stab}_{A_m^C}(P_C^{nat})=D_C.
\]
这是 full independent coordinate product中的等式。旧稿所缺的推理现在不再需要。

### 3.3 Outside strips 与 top

packet不读取 outside coordinates，故它们自由。取全部 ordered copy pairs使 packet对 strip copy permutations canonical；不选 root、tree或 parity half，因而不存在 edge stabilizer交换两 half 的越权。

natural odd frame稳定 packet只说明 full symmetric strip graph仍存在；在 base `A_m^C` 中其交仍为 `D_C`。odd frame是否属于目标由 frozen top/frame row决定；本 packet不替该 row作决定。

判定：

```text
OLD MOVING-SPECTATOR UPGRADE          REMOVED
NATURAL FULL-A_m^C EXACTNESS          PASS
ALL m, NO SIGNATURE THRESHOLD         PASS
GEOMETRIC TWISTS                      PASS
A6 EXCEPTIONAL OUTER TWISTS           CORRECTLY EXCLUDED TO F-BANK
```

---

## 4. Producer F：当前不通过 totality gate

### 4.1 已有实物真正证明了什么

现存 evidence 支持：

- primitive exception q-word/三色 witness 对列入的 action exact；
- 十行 entered rows 的 finite witness检查通过；
- `A_6` 四个 outer classes 的 `W_{12}` pair packets具有 base graph stabilizer `360`、normalizer invariance与 private-pair property；
- `PSL(2,8)` degree-nine row有 exact q-word witness。

其中 `A_6` 四类 bank足以通过 generic Scott所需 pair-frame合同，并可由 private pairs + Scott recovery扩展任意 strip。

### 4.2 尚未由现有实物推出什么

“single-action q-word relation exact”不自动推出：

1. 对任意 automorphism twist有一个 actual `W` graph packet；
2. packet在 independent pair/whole-strip base中的稳定子恰为 automorphism graph；
3. packet对实际 pair/strip frame invariant；
4. normalizer orbit saturation后不会把 base stabilizer扩大；
5. 任意 strip size与 top-conjugate frame均由同一有限 bank total地接收。

尤其，旧十行 certificate验证的是 entered q-word/action rows，不是本轮合同所要求的 `(action, twist/frame type, strip packet)` 全表。`PSL(2,8)` 的 exact word本身不能替代 whole-strip frame-safe `W` packet的稳定子计算。

因此 finite producer当前只能记为

```text
A6 OUTER FOUR-CLASS BANK              PASS
OTHER ENTERED FINITE ACTION WITNESSES PARTIAL EVIDENCE
FINITE WHOLE-STRIP/FRAME TABLE        NOT YET EXHIBITED
FINITE PRODUCER TOTALITY              OPEN
```

### 4.3 最小关闭条件

只需有限工作，不是新无限分类。应对 no-regular classification中除 natural family外的每个 simple port row，枚举实际 `Aut(T)` twist/frame types，并输出：

- literal packet atoms；
- `D_C\le Stab_{B_C}(P_C)`；
- `|Stab_{B_C}(P_C)|=|D_C|` 或元素集相等；
- `F_C P_C=P_C`；
- private whole-strip/pair support；
- complete row manifest 与 hashes。

在该 manifest出现前，(0.1) 是真实首残差。

---

## 5. Whole-strip assembly：条件性 ACCEPT

假设每个 strip均有通过 gate 的 R/A/F packet。intrinsic support tag使不同 strips不混合，故
\[
\operatorname{Stab}_{B}\Bigl(\bigcup_C P_C\Bigr)
 =\bigcap_C(D_C\times B_{C^c})
 =\prod_CD_C=S.
\]
H-transport由 strip stabilizer/frame invariance保证 choice-independent。再对 `g\in BH` 只选一次 `h\in H`，令 `b=gh^{-1}\in B`，得到 `b\in S`。因此
\[
\operatorname{Stab}_{BH}(Z_{Sc})=H.
\]

该 assembly通过以下敌对项：

- exactness在 full `T^I`，不是 context envelope；
- outside strips自由；
- no pairwise `\forall C\exists h_C`；
- top/frame只用 actual frozen frame；
- 不声称排除 full-ground block/header outsiders。

所以 assembly lemma本身合格；唯一阻塞是 F-row totality。

---

## 6. 接回 `RPP-SOURCE-EXTRACTION`

`q2fpf_RPP_source_extraction_FINAL_zh.md` 的下列结构修复仍可保留：

1. primitive strict endpoints与 internal chief sections分表；
2. `core_C(K)` before chief；
3. finite minimal normal dichotomy：`(C_p)^e` 或 `T^I`；
4. actual orbit split不得成为 unnamed same-degree child；
5. smaller projection/top/local child严格降 degree；
6. pending-obligation rank的良基性。

但其 §4.2、§6、§9 把 generic Scott当作 total terminal，因此当前状态必须降级：

```text
RPP STRUCTURAL CONSTRUCTOR SKELETON         RETAINED
CORE-BEFORE-CHIEF                           RETAINED
ARBITRARY T^I ROUTING                       CORRECT ROUTE
GENERIC SCOTT R/A ROWS                      CLOSED
GENERIC SCOTT F ROW                         OPEN
RPP TERMINAL TOTALITY                       CONDITIONAL
RPP SOURCE-EXTRACTION CLOSED HEADLINE       WITHDRAWN PENDING (0.1)
```

这不是恢复旧“only A6”错误。正确 row仍是 arbitrary `T^I`；只是该 row的第三个 producer尚未完成 finite manifest。

---

## 7. 接回 HET mechanism-minor producer contract

`q2fpf_W_NEST_mechanism_minor_lifting_zh.md` 的 same-carrier lifting theorem是一个条件接口：它假设每个 projection-preserving seam已经返回 tagged single binary packet，并用 weight-one outer header、weights≥2 payload与严格小次数 child完成 full-ambient pullback。

该 lifting论证本身不需要重写，但 producer-contract discharge表应更新为：

| producer row | 状态 |
|---|---|
| smaller point-orbit/top/local child | accepted under strict-degree induction |
| full-carrier quotient fidelity | CLOSED |
| finite Abelian affine/fibre-cut | CLOSED as stated terminal |
| core-free `S5^{exc}<S6` | separate two-sector terminal |
| nonabelian `T^I`, regular ports: base graph orbit | CLOSED by Producer R |
| regular-port actual frame equivariance | **OPEN unless gate (2.6) is verified** |
| nonabelian `T^I`, natural `A_m` geometric | CLOSED by Producer A |
| natural `A6` exceptional outers | CLOSED by existing finite `W12` bank |
| remaining finite no-regular simple rows/frames | **OPEN (0.1)** |

所以

```text
HET SAME-CARRIER LIFTING LEMMA          ACCEPT
HET RPP-PACKET PREMISE                  NOT FULLY DISCHARGED
HET UNCONDITIONAL HEADLINE              CONDITIONAL ON (0.1)
```

不能用 outer header来补 Scott packet：header只把 full stabilizer压回 `K`，不制造 subdirect coupling selector。

---

## 8. 四模式重新判定

采用最新 supersession顺序：

- global-to-quotient fidelity：CLOSED（full quotient carrier）；
- complement-minus exact `W -> 00`：CLOSED；
- `01`：由既有 published-input route CLOSED；
- `11`：由 `01` rooted insertion CLOSED；
- `10`：只在 `00` 后由 rooted insertion继承。

由于 (0.1) 使 unconditional exact single-`W` producer尚未完成，当前数学状态是：

| mode | 状态 | 原因 |
|---|---|---|
| `01` | CLOSED | 独立 Q2nono route |
| `11` | CLOSED | `01 -> 11` rooted insertion |
| `00` | **OPEN / conditional** | exact-`W` producer卡在 finite no-regular Scott bank totality |
| `10` | **OPEN / conditional** | 依赖 `00 -> 10` |

因此四模式仍有首残差，且当前唯一应前置报告的是
\[
\boxed{\textsf{GENERIC-SCOTT-FRAME/FINITE-PRODUCER-TOTALITY}.}
\]

在 regular-frame equivariant choice与 finite manifest均完成后，若没有新反例，则链条为
\[
\text{generic Scott total}
\Rightarrow\text{RPP packet contract discharged}
\Rightarrow\text{HET lifting unconditional}
\Rightarrow\exists Z\subseteq W\text{ exact}
\Rightarrow 00
\Rightarrow 10,
\]
再与 `01/11` 合并，数学四模式首残差才降为空。

Lean 状态另算：即使上述 paper-side finite bank完成，也仍须有实现 theorem terms、成功 build及无 external QCert/sorry axiom cone，才能称 Lean unconditional closure。

---

## 9. 最终状态块

```text
OLD CONTEXTUAL NATURAL PAIR PACKET              REJECTED / REMOVED
REGULAR-SUBSET WHOLE-STRIP BASE PRODUCER        ACCEPT
REGULAR-SUBSET ACTUAL FRAME EQUIVARIANCE        OPEN / FAIL-CLOSED GATE
NATURAL A_m MAXIMAL WHOLE-STRIP PRODUCER         ACCEPT
A6 EXCEPTIONAL OUTER BANK                        ACCEPT
OTHER FINITE NO-REGULAR FRAME-SAFE BANK          OPEN
GENERIC FRAME/FINITE PRODUCER TOTALITY           OPEN  <-- FIRST RESIDUAL

FULL-T^I EXACTNESS FOR AVAILABLE PACKETS         ACCEPT
OUTSIDE-STRIP FREEDOM                            ACCEPT
INTRINSIC STRIP NO-MIXING                        ACCEPT
ACTUAL TOP/FRAME GATE                            ACCEPT / FAIL-CLOSED
COMMON TRANSPORTER                               ACCEPT

RPP STRUCTURAL SOURCE EXTRACTION                 RETAINED
RPP TERMINAL TOTALITY                            CONDITIONAL
HET SAME-CARRIER LIFTING                         ACCEPT AS LEMMA
HET PRODUCER CONTRACT                            NOT FULLY DISCHARGED
UNCONDITIONAL EXACT SINGLE-W PRODUCER            OPEN

01 / 11                                          CLOSED
00 / 10                                          OPEN / CONDITIONAL
FULL FOUR-MODE MATHEMATICAL THEOREM               NOT YET UNCONDITIONAL
```
