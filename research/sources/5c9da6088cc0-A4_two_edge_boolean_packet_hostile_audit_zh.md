# normal-`A4` two-edge Boolean packet 敌意反审计

## 0. 裁决

对 fully-equal mixed rooted-incidence residual，设共同的两侧 rooted support vertices 为
\[
Q_1,Q_2,
\]
四个颜色层为
\[
E_i\subseteq Q_1\times Q_2\qquad(i=0,1,2,3),
\]
它们非空、两两边不交、分别 `G`-不变，并由 `F/G\cong A_4` 的 natural action 置换。每个 `E_i` 在两侧双正则，四种颜色的左右度相同。拟议 two-edge Boolean route 对同色两条边的同侧 supports 取
\[
X\cup X',\qquad X\cap X',\qquad X\triangle X',
\]
然后只保留所得 ordinary support set family。

敌意结论是：

\[
\boxed{\text{该 support-only route 不可能由双正则性推出颜色泄漏。}}
\]

本文给出一个完全显式、有限、保根、actual-size、disjoint-parent 模型，其中：

1. `F/G\cong A4` 对四个颜色非平凡且自然传递；
2. 四个 `E_i` 是边不交的 `(1,1)`-biregular spanning layers（四个 perfect matchings）；
3. 每条边 `(U,V)` 满足 `U\cap V=\varnothing`，`|U|=3`、`|V|=4`，parent 真的是 `U\sqcup V`，root 是 literal marker；
4. 对每个颜色，在每一侧取所有无序 distinct edge pairs 后，union、intersection、symmetric-difference 三种 **support families 四色完全相等**；
5. 若 two-edge 指“共享端点的两条边”，则四层全是 matching，所有这类 packets 都为空；
6. 颜色并未消失：保留左右两侧 Boolean outputs 的**共同 occurrence pairing**后，四个 induced pair relations 仍两两不同。

因此最精确的判决是：

```text
single-side / marginal Boolean support family          COUNTEREXAMPLE: ALL FOUR EQUAL
adjacent-two-edge packet under biregularity             COUNTEREXAMPLE: ALL FOUR EMPTY
ordinary-set support equality -> occurrence equality    FALSE IN GENERAL
left/right occurrence correlation                       RETAINS THE FOUR COLOURS HERE
paired relational packet -> unary strict-W packet       NEEDS AN EXTRA DECODER THEOREM
endpoint theorem                                         NOT REFUTED BY THIS INTERFACE MODEL
support-only two-edge closure                            INVALID
```

最后一行的范围很重要：该模型精确满足题目所列的 colored-biregular、actual support sizes 与 disjoint parent 接口；本文没有伪称它已实现 mixed multiplicity `c_p` 的全部上游来源条件。因此它是对 two-edge Boolean packet **逻辑蕴含**的反例，不自动是整个 normal-`A4` endpoint 的反例。

---

## 1. 三层对象必须分开

对颜色 `i` 的两条不同边
\[
e=(u,v),\qquad e'=(u',v')\in E_i
\]
有三种不同对象。

### 1.1 带发生来源的 two-edge occurrence

\[
\omega=\{e,e'\}.
\]

它保留：颜色 `i`、两条边、左 pair `\{u,u'\}`、右 pair `\{v,v'\}`，以及二者由同一对 edges 产生这一 correlation。

### 1.2 Paired Boolean occurrence

对 Boolean operation `\circ\in\{\cup,\cap,\triangle\}`，可保留有序 side pair
\[
\Bigl(\operatorname{supp}(u)\circ\operatorname{supp}(u'),
      \operatorname{supp}(v)\circ\operatorname{supp}(v')\Bigr).
\tag{1.1}
\]

这仍是 binary/relational datum，不是一个 ordinary support set。它可能保留颜色，因为左 pair 与右 pair 的 matching relation仍在。

### 1.3 Support-only ordinary set family

如果只取一侧，定义
\[
\mathcal B^{L,\circ}_i
 =\{\operatorname{supp}(u)\circ\operatorname{supp}(u'):
       \{e,e'\}\in\tbinom{E_i}{2}\},
\tag{1.2}
\]
右侧 `\mathcal B^{R,\circ}_i` 同理。这里 ordinary set braces 会忘掉：

- 哪两条 edges 产生该 support；
- opposite side 的 pair 是什么；
- 同一 support 出现多少次；
- 左右 outputs 是否来自同一个 two-edge occurrence；
- construction-time color。

本反例击中的是 (1.2)。若论证实际使用 (1.1)，它必须明确承认自己保留了 relational occurrence，并支付 literal unary compiler，而不能把 (1.1) 悄悄称为“support family”。

---

## 2. 显式 `A4` 模型

令
\[
H=A_4.
\]
取 `H` 中一个大小为 `4` 的 3-cycle 共轭类
\[
S=\{s_0,s_1,s_2,s_3\}.
\]
`H` 以共轭作用传递且忠实地作用在 `S` 上；一点稳定子阶为 `3`，故这是 natural degree-four `A4` action。

取两个 tagged copies
\[
X_L=H,\qquad X_R=H.
\]
对 `s\in S` 定义
\[
E_s:=\{(x,xs):x\in H\}\subseteq X_L\times X_R.
\tag{2.1}
\]

### 2.1 四层是边不交 perfect matchings

右乘 `s` 是 `H` 上的 bijection，所以每个 `E_s` 是 perfect matching：
\[
\deg^L_{E_s}(x)=\deg^R_{E_s}(y)=1.
\]
若 `(x,xs)=(x,xt)`，则 `s=t`，所以不同 `s,t\in S` 给
\[
E_s\cap E_t=\varnothing.
\tag{2.2}
\]
因此四层 nonempty、spanning、pairwise edge-disjoint，并有共同左右度 `(1,1)`。

### 2.2 `G\triangleleft F` 与 natural color action

令 diagonal left regular action 为
\[
L_g:(x,y)\mapsto(gx,gy),
\]
令 diagonal right regular action为
\[
R_h:(x,y)\mapsto(xh,yh).
\]
左右作用交换。置
\[
G=L(H),\qquad F=L(H)R(H)\cong H\times H.
\]
因为 `Z(A4)=1`，有
\[
F/G\cong H\cong A_4.
\]
由 (2.1)：
\[
E_s^{L_g}=E_s,
\qquad
E_s^{R_h}=E_{h^{-1}sh}.
\tag{2.3}
\]
所以 `G` 逐色固定四层，而 quotient 按 natural action非平凡置换四层。这不是四个外加名字；它是 actual group action。

---

## 3. Actual rooted supports 与 disjoint parent

取互不相交的 literal banks
\[
C_L=\{c^L_1,c^L_2\},
\qquad
C_R=\{c^R_1,c^R_2,c^R_3\},
\]
再取彼此不同的 variable points
\[
\ell_x\ (x\in H),
\qquad
r_y\ (y\in H),
\]
使 left bank、right bank与 root `p` 全部互不相交。定义
\[
U_x=C_L\cup\{\ell_x\},
\qquad
V_y=C_R\cup\{r_y\}.
\tag{3.1}
\]
于是
\[
|U_x|=3,
\qquad |V_y|=4,
\qquad U_x\cap V_y=\varnothing,
\qquad p\notin U_x\cup V_y.
\tag{3.2}
\]
每条 `(x,xs)\in E_s` 给 actual pointed parent
\[
z_{s,x}:=(U_x\sqcup V_{xs},p)\in W_7(M).
\tag{3.3}
\]
由于两个 banks disjoint 且 variable labels唯一，(3.3) 恢复 `x` 与 `xs`；故不同 edges 给不同 parents，不同 colors 也不发生 parent collision。

让 (2.3) 同时置换 `\ell_x,r_y`，固定 cores 与 `p`。则每个
\[
z_s=\{z_{s,x}:x\in H\}
\]
是一个 `G`-orbit，四个 `z_s` 由 `F/G` natural 置换。共同 projections 正是
\[
Q_1=\{(U_x,p):x\in H\},
\qquad
Q_2=\{(V_y,p):y\in H\}.
\]
因此这个例子不是抽象无根图；它逐字实现 literal root、固定 support ranks与 disjoint parent `U\sqcup V`。

---

## 4. 四色 Boolean support decks 全相等

固定 `s\in S`。因为 `E_s` 是 perfect matching，取 `E_s` 的无序两边等价于任取两个不同 left vertices；其两个 right endpoints 也遍历任意两个不同 right vertices。

### 4.1 Left side

对 `x\ne x'`，由 (3.1)：
\[
U_x\cap U_{x'}=C_L,
\tag{4.1}
\]
\[
U_x\triangle U_{x'}=\{\ell_x,\ell_{x'}\},
\tag{4.2}
\]
\[
U_x\cup U_{x'}=C_L\cup\{\ell_x,\ell_{x'}\}.
\tag{4.3}
\]
所以对每个颜色 `s`：
\[
\mathcal B^{L,\cap}_s=\{C_L\},
\tag{4.4}
\]
\[
\mathcal B^{L,\triangle}_s
 =\{\{\ell_x,\ell_{x'}\}:x\ne x'\},
\tag{4.5}
\]
\[
\mathcal B^{L,\cup}_s
 =\{C_L\cup\{\ell_x,\ell_{x'}\}:x\ne x'\}.
\tag{4.6}
\]
右端完全不含 `s`。因 `|H|=12`，(4.5)--(4.6) 各有
\[
\binom{12}{2}=66
\]
个 supports，intersection family大小为 `1`。

### 4.2 Right side

同理，对 `y\ne y'`：
\[
V_y\cap V_{y'}=C_R,
\quad
V_y\triangle V_{y'}=\{r_y,r_{y'}\},
\quad
V_y\cup V_{y'}=C_R\cup\{r_y,r_{y'}\}.
\]
由于右乘 `s` 是 bijection，`\{xs,x's\}` 仍遍历全部无序二元组。因此
\[
\mathcal B^{R,\circ}_{s_0}
=\mathcal B^{R,\circ}_{s_1}
=\mathcal B^{R,\circ}_{s_2}
=\mathcal B^{R,\circ}_{s_3}
\qquad
(\circ=\cup,\cap,\triangle).
\tag{4.7}
\]
结合左侧：
\[
\boxed{
\mathcal B^{a,\circ}_{s_0}
=\mathcal B^{a,\circ}_{s_1}
=\mathcal B^{a,\circ}_{s_2}
=\mathcal B^{a,\circ}_{s_3}
\quad(a=L,R;\ \circ=\cup,\cap,\triangle).
}
\tag{4.8}
\]
这正是所求 set-system collision。

### 4.3 若 two-edge 要求相邻

若“two-edge”只允许共享 left 或 right endpoint的两条同色边，则每个 `E_s` 是 matching，根本不存在这样的 pair。因此所有相邻 two-edge Boolean packets都是空集：
\[
\mathcal B^{\mathrm{adj},\circ}_{s}=\varnothing
\quad\forall s,\circ.
\tag{4.9}
\]
Biregular只要求共同正度，不要求度至少 `2`；所以任何调用相邻 pair 的路线都必须额外加入 `d_L\ge2` 或 `d_R\ge2`，而这不在 coherent residual 的现有规格中。

---

## 5. Occurrence multiplicity 与 support-only sets

对 operation `\circ` 和 output support `T`，定义 occurrence multiplicity
\[
m^{L,\circ}_s(T)
:=|\{\{e,e'\}\in\tbinom{E_s}{2}:
       \operatorname{supp}_L(e)\circ
       \operatorname{supp}_L(e')=T\}|.
\tag{5.1}
\]
ordinary support family只记录
\[
T\in\mathcal B^{L,\circ}_s
\iff m^{L,\circ}_s(T)>0.
\tag{5.2}
\]
它不记录 `m`。

在本例中：

- union 与 symmetric difference 的每个 output恰有一次 occurrence，故所有非零 `m` 为 `1`；
- intersection 的 `66` 个 unordered edge pairs 全部压到同一个 `C_L`，故
  \[
  m^{L,\cap}_s(C_L)=66,
  \]
  但 support family仍只是 singleton `\{C_L\}`；右侧同理。

所以即使在这个高度整齐的模型中，set cardinality也已经与 representation count不同：
\[
|\mathcal B^{L,\cap}_s|=1
\ne66
=\sum_Tm^{L,\cap}_s(T).
\]
更关键的是，本例四种颜色连 multiplicity histogram也相同；颜色存放在**左 occurrence与右 occurrence的 correlation**，不在任一 marginal support或 marginal multiplicity中。

ordinary set union不能从
\[
\forall T\quad m_s(T)>0
\]
反推哪个 left occurrence应与哪个 right occurrence配对。把 construction history中的共同 pair继续使用，就是保留 relational packet，不是从 support-only family解码。

---

## 6. 颜色究竟存在哪里

对 `s\in S` 定义 induced unordered-pair relation
\[
\mathcal R_s
:=\left\{
\bigl(\{x,x'\},\{xs,x's\}\bigr):x\ne x'
\right\}
\subseteq\binom H2\times\binom H2.
\tag{6.1}
\]
这是右乘 `s` 在 2-subsets 上诱导的 permutation graph。每个 `\mathcal R_s` 有 `66` 个 occurrences，且四个 relations 两两不同。计算脚本逐字验证
\[
|\{\mathcal R_s:s\in S\}|=4.
\tag{6.2}
\]

因此：

- 投影 `\mathcal R_s` 到左坐标，四色都得到完整 `\binom H2`；
- 投影到右坐标，四色也都得到完整 `\binom H2`；
- 忘掉左右 pairing 后，所有 Boolean marginal decks相等；
- 保留 paired relation时，四色仍 distinct 并由 `A4` natural 置换。

这正是 occurrence 与 support-only 的本质区别。颜色不是“被 Boolean identities 消灭”；它被 marginalization/ordinary-set flattening 删除。

---

## 7. 对更强 joint packet 的边界

敌意反例不否定下列更强策略：对同一 two-edge occurrence同时保留左右 outputs，并用一个 literal compiler把 ordered side pair内禀编码为单个 strict-`W` cell。例如若 two banks已由 protected header恢复，可尝试
\[
(A_L,A_R)\longmapsto(A_L\cup A_R,p).
\tag{7.1}
\]
在本例的 disjoint banks中，(7.1) 确实保留两侧数据，因而可以看见 `\mathcal R_s`。

但这需要额外证明，而不是 support-family equality自动提供：

1. **same-occurrence gate：** 两个 outputs确实来自同一无序 edge pair；不能把独立 marginal saturations任意拼接；
2. **side/header gate：** 从 bare union恢复 left/right namespaces；disjointness在已知 banks后给投影，不负责先证明 banks被稳定；
3. **pair-reflection gate：** Boolean output恢复原 unordered endpoint pair，或所有 collisions恰落在目标允许的等价中；一般 union/intersection/Δ 单独都不具有该性质；
4. **multiplicity gate：** multiple occurrences flatten到同一 cell时不能用普通集合假装保存次数；
5. **rank gate：** 编译后的 support必须 nonempty、避开 root，并落在 standing isolation控制的 nonmiddle rank；
6. **full-saturation gate：** 在完整 `G`-saturation后仍无 cross-root、cross-pair、cross-operation splicing；
7. **stabilizer reflection：** 稳定 final unary packet的 `f\in F` 必须稳定 decoded `\mathcal R_s`，而不是重组不同 occurrence factorizations。

如果这些 gates全部成立，所得对象是一个真正的 **relational-to-unary compiler**，它可能推进主证明；但其承重内容正是当前 coherent residual 所缺的 incidence decoder。不能把它归功于“取两个 edges做 Boolean 运算”本身。

还应避免另一种过报：若对每个 occurrence把 union、intersection、symmetric difference **作为一个带共同 occurrence id 的三元组**保存，这比三个普通 support families强得多。三个 families分别相等不推出三元组 occurrence families相等；反之，使用三元组时必须 literalize该共同 id。

---

## 8. 为什么 actual sizes / `U\sqcup V` 不排除碰撞

一种可能的挽救设想是：固定
\[
|U|=h_1,
\qquad |V|=h_2,
\qquad U\cap V=\varnothing
\]
也许会迫使 Boolean decks识别颜色。本例直接否定这一点：
\[
h_1=3,
\qquad h_2=4,
\qquad |U\sqcup V|=7
\]
在每条 edge 上严格成立，并且 root `p` 从未被删除。碰撞发生在 two-edge projection之后：每个 perfect matching都把左 vertex pair set和右 vertex pair set分别完整覆盖，所以 marginal decks只看见共同的 `Q_1,Q_2`，看不见 matching graph。

固定 sizes能提供的只是 Boolean rank公式：
\[
|X\cup X'|=2h-|X\cap X'|,
\qquad
|X\triangle X'|=2h-2|X\cap X'|.
\]
这些 scalar ranks由 pair intersection size决定，不记录 opposite-side correlation。本例甚至使同侧 distinct pairs的 intersection size恒定，因此所有 rank refinements也完全相等。

故
\[
\boxed{\text{actual support size + disjoint edge parent 不等于 two-edge occurrence decoder。}}
\]

---

## 9. 可安全引用的 no-go 与条件式正路

### 9.1 No-go

> **Support-only two-edge no-go.** 即使四个 edge layers 是 rooted actual-support incidence 上的 nonempty、pairwise edge-disjoint、spanning、共同双正则 `G`-relations，并由 `F/G\cong A4` natural 置换，固定 endpoint support sizes及每条 edge 的 disjoint decomposition `B=U\sqcup V` 也不保证任何单侧 unordered-pair union/intersection/symmetric-difference support family依赖颜色。存在 `|Q_1|=|Q_2|=12`、`h_1=3,h_2=4` 的显式模型，其中四层为 perfect matchings，所有六类（两侧乘三 operations）support families四色全等，而 quotient color action仍非平凡。若只取相邻 edge pairs，则所有 packets全空。

### 9.2 条件式正路

> **Paired-occurrence conditional route.** 若另有 literal、equivariant、collision-reflecting compiler，把同一 unordered two-edge occurrence的左右 Boolean outputs作为一个不可拆分对象编码到 nonmiddle strict-`W` carrier，并在 full saturation后从 final cell恢复其 side pair与共同 occurrence relation，则四个 paired relations可继续保持 natural color action；此时 nonconstant packet可触发 isolation。该结论依赖 compiler/decoder，不由 biregularity、support sizes或 disjoint parents推出。

---

## 10. Proof-status ledger

| 命题 | 状态 |
|---|---|
| 四层 edge-disjoint、spanning、共同 biregular | **EXPLICITLY REALIZED** |
| `F/G\cong A4` natural 非平凡置换颜色 | **EXPLICITLY REALIZED** |
| literal root preserved | **YES** |
| fixed support sizes `h_1=3,h_2=4` | **YES** |
| 每条 parent 为 actual disjoint `U\sqcup V` | **YES** |
| 单侧 pair-union decks四色相等 | **YES, 66 supports/side/color** |
| 单侧 pair-Δ decks四色相等 | **YES, 66 supports/side/color** |
| 单侧 pair-intersection decks四色相等 | **YES, one core support/side/color** |
| adjacent-two-edge decks | **ALL EMPTY** |
| support-only set保留 occurrence multiplicity | **NO** |
| marginal multiplicity足以恢复颜色 | **NO IN THIS MODEL** |
| paired left/right occurrence relation保留颜色 | **YES, four distinct 66-edge relations** |
| paired relation自动是 unary strict-`W` packet | **NO; EXTRA COMPILER REQUIRED** |
| support-only two-edge route closes coherent residual | **REFUTED** |
| full normal-`A4` endpoint被本例反驳 | **NOT CLAIMED** |

---

## 11. 机器复核

脚本：

```text
/home/azureuser/verify_A4_two_edge_boolean_packet.py
```

运行：

```bash
python3 /home/azureuser/verify_A4_two_edge_boolean_packet.py
```

本机实际输出：

```text
A4_ORDER 12
COLOUR_CLASS_SIZE 4
VERTICES_PER_SIDE 12
EDGES_PER_COLOUR [12, 12, 12, 12]
COLOURED_DEGREES_LEFT_RIGHT (1, 1)
SUPPORT_SIZES_LEFT_RIGHT (3, 4)
BOOLEAN_DECK_SIZES_PER_SIDE {'union': 66, 'intersection': 1, 'symdiff': 66}
ALL_FOUR_SUPPORT_ONLY_DECKS_EQUAL True
ADJACENT_TWO_EDGE_DECKS_EMPTY True
DISTINCT_OCCURRENCE_PAIR_RELATIONS 4
A4_TWO_EDGE_BOOLEAN_PACKET_HOSTILE_AUDIT_PASS
```

脚本还逐项断言：四层边不交；每层两侧度均为 `1`；diagonal left `A4` 逐色固定；diagonal right `A4` 按共轭 natural 置换四种颜色；所有 parents跨 sides disjoint；六类 support-only decks四色相等；pair-occurrence relations恰有四个。

---

## 12. 最短最终判决

\[
\boxed{
\begin{array}{c}
\texttt{TWO-EDGE BOOLEAN SUPPORT-ONLY PACKET: INVALID;}\\
\texttt{ACTUAL SIZES AND }U\sqcup V\texttt{ DO NOT REPAIR MARGINALIZATION;}\\
\texttt{THE COLOUR SURVIVES ONLY IN THE JOINT OCCURRENCE RELATION.}
\end{array}}
\]

四个 perfect-matching layers 已给最小机制：每种颜色的 left/right unordered support pairs各自都遍历同一全集，所以 union/intersection/Δ 的普通 support families完全相同；`A4` color action只存在于“哪个 left pair与哪个 right pair配对”的 relation 中。ordinary sets 与 occurrence multiplicities不可互换。若要继续主证明，必须明确构造并验证 paired-occurrence relational-to-unary compiler；不能再用 support-only Boolean decks声称 degree-free closure。
