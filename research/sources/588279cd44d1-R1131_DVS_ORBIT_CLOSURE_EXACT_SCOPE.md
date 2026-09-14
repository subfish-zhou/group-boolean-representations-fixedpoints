# R1131：DVS 分类与 orbit closure 的精确逻辑范围

**日期：** 2026-09-02  
**任务：** 核对 Dalla Volta–Siemons（DVS）刊本与 R1013 source ledger，澄清被分类对象、十项表的真实性质、R1130“十项均非 orbit closed”的准确性，以及项目内 `Representable → EndCl(G)=G` 后的 primitive 路由。  
**主来源：** F. Dalla Volta and J. Siemons, *Orbit equivalence and permutation groups defined by unordered relations*, *J. Algebraic Combin.* **35** (2012), 547–564, DOI `10.1007/s10801-011-0313-5`。

---

## 0. 冻结裁决

1. **DVS 并没有一条“十个 orbit closures 的分类定理”。** 三个不同层次必须分开：
   - **Theorem 2.6（刊本 p.552）** 分类 primitive proper orbit-equivalent pairs `G<H`（除 natural `Alt(Ω)<Sym(Ω)` pair）；
   - **Theorem 4.2（p.555）** 分类 primitive、`Alt(Ω)≰H` 的 **relation groups**：`H` 是 relation group 当且仅当其具体 permutation action 不在 `L=L_ST∪L_OE`；
   - **Corollary 4.3（p.555）** 才把 primitive 范围内的两个概念合并：`orbit closed ⇔ relation group`。
2. **十项表不是“十个 orbit-equivalent pairs”。** `L_ST` 的四项是 proper set-transitive groups；`L_OE` 的六项才是 non-set-transitive proper orbit-equivalent pair 的 lower members。
3. **R1130 的“DVS 十项均非 orbit closed”是准确的，但必须把推理链写全。** `L_ST` 四项与 `S_n` 在所有 subset ranks 上同轨道；`L_OE` 六项按定义有 proper orbit-equivalent overgroup。或者统一由 Theorem 4.2（十项非 relation）加 Corollary 4.3（primitive 时 orbit closed iff relation）推出。不能把这句话误写成“十项都是 `L_OE`”。
4. **DVS 的 subset orbit closure `G*` 与项目的 Boolean-endomap closure `EndCl(G)` 不同。** `G*` 只看 `G` 在 `P(Ω)` 上的 source orbits；`EndCl(G)` 同时检测每个 source stabilizer 对 targets 的允许选择。十项均有 `G*>G`，但这不推出 `EndCl(G)>G`。
5. 若项目的 `Representable(G)` 指存在 exact Boolean endomap `f:P(Ω)→P(Ω)` 且 `Sym(f)=G`，则纯定义即给
   \[
   \boxed{Representable(G)\Longrightarrow EndCl(G)=G.}
   \]
   因而任何已单独证明 `EndCl(G)>G` 的 action 都被自动排除为不可 representable。
6. 在 primitive route 中，这自动排除：
   - natural `A_n`（在适用次数下，本地已证 `EndCl(A_n)=S_n`）；
   - DVS 十项中的三项 `PGL(2,5)@6`、`PSL(2,8)@9`、`PGL(2,9)@10`，因为本地分别有真 overgroup `S_6`、`PΓL(2,8)`、`PΓL(2,9)` 包含于 `EndCl`。
7. **其余七个 DVS rows 不能由“非 orbit closed”排除。** 它们虽全部 `G*>G`，但项目已有 source-sensitive exact endomap；ordinary subset-orbit invisibility不等于 endomap invisibility。
8. 若最终目标不仅是 exact representability，而是 **exact fixed-point-free (FPF) endomap**，则：
   - ordinary relation branch 由项目的 relation-to-FPF compiler 关闭；
   - 三个 `EndCl>G` rows 已因 `Representable` premise 矛盾消失；
   - **七个正 rows 仍各需 project-local FPF endpoint**。`Representable` 只给某个 exact map，不保证它 FPF；DVS 也不提供这些 directed FPF maps。

---

## 1. 四个对象，四个不同命题

令 `B=P(Ω)`，ambient 为 `S_Ω=Sym(Ω)`。

### 1.1 Orbit equivalence 与 subset orbit closure（DVS §2.4，刊本 pp.551–552）

DVS 定义 `G,H≤S_Ω` **orbit equivalent**，若它们在每个 `Ω^{\{k\}}`（等价地在整个 `P(Ω)`）上有相同轨道。`G` 的 orbit closure `G*` 是与 `G` orbit equivalent 的最大 permutation group；`G` orbit closed 指 `G=G*`。

这是 unordered-subset action closure，不是 Wielandt 对 ordered tuples 的 closure；DVS 在 p.551 明确排除后者。

### 1.2 Relation group（DVS §2.3，刊本 p.550）

unordered relation 是任意 family `R⊆P(Ω)`；
\[
G(R)=\{g∈Sym(Ω):R^g=R\}.
\]
若存在 `R` 使 `G=G(R)`，则 `G` 是 relation group。Proposition 2.5（p.551）给单向结论：
\[
relation\ group\Longrightarrow orbit\ closed.
\]
其逆命题对一般 action 是假的；DVS p.551 已给 natural degree-4 Klein group作为 orbit-closed but non-relation 例子。

### 1.3 Primitive group

“primitive”是 Theorem 2.6、4.2 和 Corollary 4.3 的 action-level hypothesis，不是被分类的输出标签。相同抽象群在不同 degree/action 上不能合并，例如 `L_2(5).2≅S_5` 的 degree-6 projective action不是 natural degree-5 action。

### 1.4 Boolean-endomap closure（项目定义，不在 DVS）

项目定义
\[
EndCl(G)=\bigcap_{f\in End_G(B)} Sym(f),
\]
其中 `End_G(B)` 是所有 `G`-equivariant maps `f:B→B`，且
\[
Sym(f)=\{σ∈S_Ω:f(A^σ)=f(A)^σ\ \forall A⊆Ω\}.
\]
DVS 不定义 `EndCl`，也不分类 Boolean endomap symmetry groups。

---

## 2. DVS 三条 load-bearing statements

| 来源 | 精确对象 | 假设 | 结论 | 不能外推的内容 |
|---|---|---|---|---|
| Theorem 2.6, p.552 | primitive proper orbit-equivalent pair `G<H` | 两群同底集 primitive；排除 `{Alt(Ω),Sym(Ω)}` | degree 5,6,8,9,10 的 pair/chain 清单 | 不是 relation-group iff；不是 `EndCl` |
| Theorem 4.2, p.555 | relation-group status of one actual action `H` | finite；`H` primitive；`Alt(Ω)≰H` | `H` relation group iff `H∉L_ST∪L_OE` | 不覆盖 imprimitive/intransitive；不分类 endomaps/FPF |
| Corollary 4.3, p.555 | primitive orbit-closed status | `H` primitive | `H` orbit closed iff relation group；若非 relation，则 `H=Alt(Ω)` 或 degree `≤10`；其在 orbit closure 中 index 为偶数 | 等价在非primitive范围失效 |

Theorem 4.2 的刊本文字是：

> “Let `H` be a primitive permutation group on `Ω` not containing `Alt(Ω)`. Then `H` is a relation group if and only if `H` does not belong to `L`.”

故“DVS 主分类 theorem”的最准确答案是：**Theorem 4.2 分类的是 primitive non-Alt actual permutation actions 中哪些是 relation groups；它借助 orbit-equivalence 分类，但本身不是 orbit-equivalent-pair theorem，也不是 orbit-closure-group equality theorem。**

---

## 3. 十项表逐行：它们究竟具有什么性质

DVS p.554 约定 `(n,H)` 指 degree-`n` 的具体作用。`L_ST` 在 p.554；`L_OE` 从 p.554 跨至 p.555。

### 3.1 `L_ST`：四个 set-transitive exceptions

| # | DVS literal action | 现代 crosswalk | 表中定义性质 | regular set | subset orbit closure |
|---:|---|---|---|---|---|
| 1 | `(5,F20)` | `AGL(1,5)@5` | proper set-transitive | 无 | `S_5` |
| 2 | `(6,L_2(5).2)` | projective `PGL(2,5)@6≅S_5` | proper set-transitive | 无 | `S_6` |
| 3 | `(9,L_2(8))` | `PSL(2,8)@9` | proper set-transitive | 无 | `S_9` |
| 4 | `(9,L_2(8).3)` | `PΓL(2,8)@9` | proper set-transitive | 无 | `S_9` |

理由：set-transitive 意味着在每个 rank `Ω^{\{k\}}` 上只有一个轨道，故与 `S_n` orbit equivalent。由于这四群均 proper，`G*=S_n>G`。DVS p.554 同时明确说它们不是 relation groups，且均无 regular set。

### 3.2 `L_OE`：六个 non-set-transitive proper-OE lower members

| # | DVS literal action | 现代 crosswalk | DVS Theorem 2.6 中的 proper OE overgroup | regular set（p.555） | orbit closed? |
|---:|---|---|---|---|---|
| 5 | `(5,C5)` | regular `C5@5` | `D10` | 有 | 否 |
| 6 | `(8,2^3:7)` | `AGL(1,8)@8` | `2^3:7.3`（并处于至 `2^3:L_3(2)` 的 OE chain） | 有 | 否 |
| 7 | `(8,2^3:7.3)` | `AΓL(1,8)@8` | `2^3:L_3(2)` | 无 | 否 |
| 8 | `(9,3^2:8)` | `AGL(1,9)@9` | `3^2:8.2` | 有 | 否 |
| 9 | `(9,3^2:2.L_2(3))` | `ASL(2,3)@9` | `3^2:2.L_2(3).2` | 无 | 否 |
| 10 | `(10,L_2(9).2)` | projective `PGL(2,9)@10` | `L_2(9).2.2=PΓL(2,9)` | 无 | 否 |

`L_OE` 的定义性质是：每项是一个 non-set-transitive primitive group `H_1`，存在 `H_1<H_2` 与之 orbit equivalent。故每项直接满足 `H_1*≥H_2>H_1`，并非 orbit closed。

degree-10 的现代识别不能只靠模糊的 `.2` 记号；R1013 正确使用作者 arXiv 全版 p.8 的 `PGL(2,9)<PΓL(2,9)` 明文消歧。

### 3.3 十项共同性质与不共同性质

**共同：**

- 全是 primitive actual actions；
- 全部不包含同底集 `Alt(Ω)`；
- 全部不是 relation groups（Theorem 4.2）；
- 全部不是 subset-orbit closed（直接由各表定义，或由 Corollary 4.3）；
- orbit-closure index 都被 2 整除（Corollary 4.3）。

**不共同：**

- 只有四项属于 `L_ST`，只有六项属于 `L_OE`；
- 不是十项都“无 regular set”：`C5`、`2^3:7`、`3^2:8` 有 regular sets，其余七项无；
- 不是十项都 `EndCl>G`；项目恰有七项 exact endomap-positive rows；
- 不是十项都需要或允许一个 scalar 3-colour exact partition：因 primitive `orbit closed ⇔ relation group`，十项没有任何 exact finite-colour orbit partition。

---

## 4. 对 R1130“十项均非 orbit closed”的核对

### 4.1 裁决：准确

R1130 `R1130_THREE_COLOR_CLASSIFICATION_ROUTE.md` lines 90–99、248–256 的结论是正确的：十项都不是 orbit closed，因此它们也不可能是 primitive genuine `BGR(3)\setminus BGR(2)` terminals。

### 4.2 推荐证明句

> `L_ST` 四项是 proper set-transitive groups，故与 `S_n` 在 `P(Ω)` 上 orbit equivalent；`L_OE` 六项按定义各有 proper orbit-equivalent overgroup。因此十项均非 orbit closed。等价地，Theorem 4.2 说明十项均非 relation groups，再由 primitive Corollary 4.3 得均非 orbit closed。

### 4.3 必须避免的过强改写

- 错：Theorem 4.2 本身“分类 orbit closures”。
- 错：十项全是 Theorem 2.6 的 `L_OE` lower-member list。
- 错：non-orbit-closed `⇒ EndCl>G`。
- 错：十项是“三色 exceptions”。它们在 scalar subset-colour意义下根本不 orbit closed，任何有限颜色都不能 exact。
- 错：DVS 给出项目的 `7+3` endomap split。该 split 是项目本地结果。

---

## 5. `Representable → EndCl(G)=G` 的精确证明

这里冻结 `Representable(G)` 为：存在 `G`-equivariant Boolean endomap `f:B→B`，满足 `Sym(f)=G`。

### Lemma 5.1

\[
Representable(G)\Longrightarrow EndCl(G)=G.
\]

**证明。** 对任意 `G`-equivariant `h:B→B`，每个 `g∈G` 都与 `h` 交换，所以 `G≤Sym(h)`；对所有 `h` 取交得 `G≤EndCl(G)`。若 `f` 是 exact representing map，则定义上
\[
EndCl(G)=\bigcap_{h\in End_G(B)}Sym(h)≤Sym(f)=G.
\]
两边合并即得等号。`□`

### Corollary 5.2

只要另证某个 `K>G` 满足 `K≤EndCl(G)`，便有 `¬Representable(G)`。无需知道完整等号 `EndCl(G)=K`。

这是比 R1012 的 `EndCl>G ⇒ ¬KActExact` 更直接的 representability obstruction：若当前节点已经假设 exact `Representable(G)`，closure outsider 当场矛盾，不必先转成 active-label obstruction。

---

## 6. primitive representable 路由：哪些自动排除，哪些仍需 FPF

假设 actual action `G≤S_n` primitive，并有 `Representable(G)`。

### 6.1 Alternating-containing branch

若 `A_n≤G≤S_n`，则 `G=A_n` 或 `S_n`。

- natural `A_n`：项目本地 point-cell argument 给 `S_n≤EndCl(A_n)`，故与 Lemma 5.1 矛盾，自动排除（低次数退化须沿项目既有边界单列）。
- `S_n`：不是 proper/core-free branch；若仍允许它，则它是 relation group，FPF 可走 relation compiler。

DVS Theorem 4.2 不负责此分支，因为其假设是 `Alt(Ω)≰H`。

### 6.2 Primitive non-Alt branch

DVS Theorem 4.2 给 exact dichotomy：

1. `G` 是 relation group；或
2. `G` 是十项之一。

在 (1)，项目 relation-to-FPF compiler 已从一个 exact unordered relation 构造 exact FPF endomap；无需 DVS endpoint bank。

在 (2)，结合 Lemma 5.1 与项目本地 `EndCl` inclusions：

| DVS row | project-local closure fact | representable premise 下状态 |
|---|---|---|
| `PGL(2,5)@6` | `S_6≤EndCl(G)`，且 `S_6>G` | 自动矛盾排除 |
| `PSL(2,8)@9` | `PΓL(2,8)≤EndCl(G)`，且真包含 | 自动矛盾排除；不需要证明完整 `EndCl` 等号 |
| `PGL(2,9)@10` | `PΓL(2,9)≤EndCl(G)`，且真包含 | 自动矛盾排除；不需要证明完整 `EndCl` 等号 |

剩余七项与 `Representable` 相容：

1. `C5@5`；
2. `AGL(1,5)@5`；
3. `AGL(1,8)@8`；
4. `AΓL(1,8)@8`；
5. `PΓL(2,8)@9`；
6. `AGL(1,9)@9`；
7. `ASL(2,3)@9`。

它们仍需各自的 project-local **FPF** endpoint，原因是
\[
\exists f\,[Sym(f)=G]\quad\not\Rightarrow\quad
\exists f\,[Sym(f)=G\land \forall A, f(A)\ne A].
\]
DVS 只告诉我们它们不是 ordinary relation groups；DVS 不给 source-sensitive directed map，更不保证 FPF。

当前应消费的 endpoint 类型为：`C5` singleton-successor；`AGL(1,5)` affine pair/midpoint；两项 degree-8 affine Frobenius packets；`PΓL(2,8)` projective nucleus；`AGL(1,9)` multiplier-pair；`ASL(2,3)` oriented line-plus-offpoint。其证明来源必须标作 R1013 §5 所列 **project-local proofs**，不得归因于 DVS。

### 6.3 最终路由式

在 primitive actual-action 且 exact `Representable(G)` 的前提下：

\[
\boxed{
\begin{array}{l}
A_n\text{ natural branch：由 }EndCl>A_n\text{ 排除};\\
\text{DVS relation branch：relation-to-FPF compiler 关闭};\\
\text{DVS 三个 negative rows：由 }EndCl>G\text{ 排除};\\
\text{DVS 七个 positive rows：仍调用逐项 local FPF endpoint}.
\end{array}}
\]

这比“十项均非 orbit closed，所以十项均排除”严格得多；后一句是错误的，因为 subset orbit closure 与 Boolean endomap closure 不是同一 closure。

---

## 7. 来源与证据 ledger

| Claim | 一手 locator | Evidence status |
|---|---|---|
| finite standing assumptions | publisher p.549, §2 opening | publisher full text |
| unordered relation / relation group | publisher p.550, §2.3 | publisher full text |
| orbit equivalence / `G*` / orbit closed | publisher p.551, §2.4 | publisher full text |
| relation group implies orbit closed | Proposition 2.5, p.551 | publisher full text |
| primitive proper OE-pair classification | Theorem 2.6, p.552 | publisher full text |
| `L_ST` four entries and their set-transitivity/no-regular status | p.554 | publisher page image `dvs-publisher-p554.png` |
| `L_OE` six entries | pp.554–555 | publisher pp.554–555 page images |
| `L_OE` regular-set 3+3 split | p.555, immediately before Theorem 4.2 | publisher page image `dvs-publisher-p555.png` |
| primitive non-Alt relation iff outside ten | Theorem 4.2, p.555 | publisher page image |
| primitive orbit closed iff relation group | Corollary 4.3, p.555 | publisher page image |
| degree-10 row means `PGL(2,9)@10` | author arXiv full version p.8 | author primary full version |
| degree-9 `L_2(8)` has subset-orbit closure index `6!` | publisher p.564, Closing Remarks | publisher full text |
| `Representable→EndCl=G` | §5 above | project-local definition-level proof |
| three `EndCl` overgroup inclusions and seven FPF endpoints | R1013 §§5.1–5.2 and listed local proof files | project-local, **not DVS** |

### Source provenance

- Publisher PDF: `/home/azureuser/R1013_sources/dalla-volta-siemons-2012-publisher.pdf`; 18 PDF pages; SHA-256 `99f715dd7e2d67bfcd87c97d729086197110ff1c13c5d74027e2798ae9ae5c57`.
- Author full version: `/home/azureuser/R1013_sources/dalla-volta-siemons-2010-arxiv-v1.pdf`; 16 PDF pages; SHA-256 `6eb842763bd7d8ddf55b28e31b8761fdd6b28adb64c1482d9be71fdbc7331417`.
- Publisher p.554 render SHA-256 `b701bf303f20e48983541667abda7121f9cd0bf0eda74530daf403e894e70af2`.
- Publisher p.555 render SHA-256 `c219d044b396e1d329620f7851d99d78cf10ca591fbd8d34cb475bf99cb2dc42`.

---

## 8. 可直接替换 R1130/R1012 的安全表述

> Dalla Volta–Siemons Theorem 4.2 (publisher p.555) classifies primitive non-`Alt(Ω)` actual permutation actions by ordinary unordered-relation representability: the only non-relation actions are the ten entries of `L_ST∪L_OE` listed on pp.554–555. The four `L_ST` entries are proper set-transitive groups; the six `L_OE` entries are lower members of proper non-set-transitive orbit-equivalent pairs. Hence all ten are non-orbit-closed, also equivalently by Corollary 4.3. This is a statement about subset orbit closure, not the project’s Boolean-endomap closure `EndCl`. Under exact Boolean-endomap representability, `EndCl(G)=G`; therefore only rows with a separately proved strict `EndCl` overgroup are automatically excluded. Those are the three projective negative rows (and independently the natural alternating branch). The other seven DVS rows remain representable candidates and, for an FPF conclusion, require the separately cited project-local FPF endpoints.
