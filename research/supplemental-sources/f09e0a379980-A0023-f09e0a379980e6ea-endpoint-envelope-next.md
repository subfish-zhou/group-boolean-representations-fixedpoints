# 端点包络的下一步：可恢复非 loop 骨架、正规交换商终结，以及真正的障碍

## 结论先行

这里不再把 `covers < palette` 换名包装成一个 datum。得到的是一个从原始 exact witness 出发、带完整单表构造的**新结构终结类**：

> 对端点正规化的 exact map `g`，先用没有 loop 的整块坐标占用型限制包络，再固定不能由包络局部 writer 产生的非 loop 箭头，得到本文明确定义的群 `H`。若
> \[
> [H,H]\le G=\operatorname{Sym}(g),
> \]
> 则无需分类、无需假定商上已有 regular subset、无需假定任何 FPF witness，可以直接从 `g` 构造同 ground 的 exact FPF map。

`[H,H]≤G` 自动推出 `G◁H` 且 `H/G` 交换。因此它包含真正的相对正规循环商分支，且不要求循环商只有至多两个素因子。核心不是数 covers，而是：**原 exact map 强迫一个实际的 G-源轨道载体承载忠实的交换商作用；在每个商轨道选一名代表就给出 regular subset；最后将它写回原 Boolean 表。**

还证明了两条不能跳过的边界：

1. 度四的实际 exact map 可以使三个全局 loop patches 全不 exact，且它们生成的共同包络已经是整个 `S₄`。故再找“这三张单表都必须保持”的共同内禀结构，不可能总能缩小包络。本文给出并证明最小 degree 的例子。
2. 传递 `V₄@4` 对任意 witness 都有端点包络 `E=S₄`；只要仍有 loop，端点 palette 恒为三个，而 covers 有四个。**单靠重新选择非 FPF 的原 witness，不能使端点版严格容量不等式成立。** 但某个 patch 仍可能成功，亦可显式重编三条 matching 轨道。

新正定理的代价明确：它保持所有冻结占用型上的原行及所有非局部原箭头，但允许重写余下的部分非 loop 行。它不是“永远不动任一非 loop 原行”的加强，也没有证明任意 Representable witness 都能重选到该终结类。

全文为纸面证明；无群、子集、映射、参数扫描；无 Lean 编译或 production 写入。

---

## 1. 固定记号及端点限制

取有限非空 ground `Ω`，`X=2^Ω`，`S=Sym(Ω)`，使用坐标置换的右作用。读入的 `three-patch-meet-audit.md` 已给出 unrestricted endpoint normalization；以下用其结论：

\[
G=\operatorname{Sym}(g),\qquad g(0)\ne0,\quad g(1)\ne1.
\]

记

\[
L=\{A:g(A)=A\},\quad a=g(0),\quad b=g(1),\quad
E=S_a\cap S_b.
\]

`L` 不含端点。所有保持端点行的修复表，其对称群均在 `E` 内。

`E` 为端点对 `(a_i,b_i)` 的有名颜色 cells 的 Young 子群；它允许各 cell 内独立置换，不允许交换有名 cells。

必须区别：

- 若 `G` 在 ground 上传递，则 `a,b` 只能是常量；正规化后 `a=1,b=0`，所以 **每一个 witness 的 E 都是 S**。
- 若 `G` 不传递，则端点可以是 proper 的不变集合；现有 witness 未必已经充分利用它们。不能把“存在 G-轨道并”直接当成“可以无损改写原端点并保持 exact”。
- `E=S` 时，一个 proper `A` 的 `S_A`-固定输出只有 `0,1,A,A^c`，去掉 `A` 只剩三个。若较后面的可恢复包络真正变小，才可能出现额外输出；不能提前把 `G_A`-固定输出当成全 `S` 合法 palette。

若 `L=∅`，直接使用 `g`，以下无需执行。

---

## 2. 真正可用的非 loop 原图包络

### 2.1 第一层：冻结整块没有 loop 的源占用型

定义

\[
D=E\cdot L.
\]

它是所有遇到 loop 的 `E`-源轨道之并，且不含端点。令

\[
B=\{\sigma\in E:\forall A\notin D,\quad
 g(A^\sigma)=g(A)^\sigma\}.
\]

因 `X\D` 是 `E`-不变集，`B` 是子群，且 `G≤B≤E`。

这里并没有要求单表恢复旧的 loop 集。`D` 是 `E`-轨道之并；在 Young 端点包络中，它就是一族有名 cell 占用数向量。任何已由端点限制到 `E` 的置换都自动保持 `D`，不需要从最终表重新识别旧的 `L`。

因此，任意保持 `X\D` 上原行的修复 `h` 都满足

\[
\operatorname{Sym}(h)\le B.
\]

这是比只看两个端点更实质的第一步：**一个 rank/cell-profile 源轨道完全没有 loop，则它的整张原图可免费冻结并限制所有修复的对称。** 不需要 quotient closure inheritance。

### 2.2 第二层：非局部箭头是单表可读的安全骨架

对 `A∈X` 记 `B_A` 为源固定子，定义

\[
\mathcal F_B(A)=\operatorname{Fix}_X(B_A).
\]

它包括 `0,1,A,A^c`；并满足自然性

\[
\mathcal F_B(A^\sigma)=\mathcal F_B(A)^\sigma\quad(\sigma\in B).
\]

定义原图的非局部部分

\[
T=\{(A,g(A)): A\in D,\ g(A)\notin\mathcal F_B(A)\},
\]

及最终骨架包络

\[
H=B\cap\operatorname{Stab}(T),\qquad
P=D\setminus\operatorname{dom}(T).
\]

`G≤H≤B`；`P` 是 `H`-不变源集；所有 loop 都在 `P`。`D\P` 上的每条原箭头都不是 loop，因为 `A∈F_B(A)`。

现在只允许在 `P` 写入属于 `F_B(A)` 的输出，保留其余原行。对任何此类 `h`，最终表在 `D` 上的“输出不被 `B_A` 固定”箭头集合仍恰为 `T`。所以

\[
\boxed{\operatorname{Sym}(h)\le H.}
\]

这是真正的单表 decoder：先由端点和冻结源区得到 `B`，然后读取“非局部箭头”。它不使用两个 patches 的差异，也不把旧的 `L` 当成最终表可见的标签。

### 2.3 对原 palette/cover 路线的实际增益

若仍只改 loops，并使用 `B`-等变的互异非固定 writers，则三对交或多表 pairwise meet 论证不变，而每张表已落入更小的 `H`。合法 palette 的容量由 `B_A` 决定，排除 covers 的区间则是 `[G,H]`。

但不能进一步无证明地把容量改成 `H_A` 的全部固定输出：新增输出可能不属于 `F_B(A)`，从而在旧的空白处伪造非局部骨架，破坏 `Sym(h)≤H` 的证明。**限制包络的 decoder 和新增 palette 的安全性必须同时支付，不能循环引用。**

以下正定理不靠这个容量不等式。

---

## 3. 新结构终结：从原 witness 推出正规交换商的实际 selector

### 定理

以上 `g,D,B,T,H,P` 均直接由原 exact map 定义。若

\[
[H,H]\le G,
\]

则存在 `h:X→X`，满足：

1. `h` 处处无固定点；
2. `Sym(h)=G`，在同一个全 ground 对称群中；
3. `h=g` 于 `X\D` 和 `D\P`；
4. 在 `P` 上只使用输出 `0,1`。

它不要求预给任何 quotient selector、orbit-regular datum 或 desired FPF map。

### 3.1 正规性及商作用不是额外假定

由 `[H,H]≤G≤H`，`G` 为交换商 `H/[H,H]` 中某个子群的原像，故

\[
G\triangleleft H,\qquad Q=H/G\text{ 为有限交换群}.
\]

因为 `P` 是 `H`-不变集，可以定义真实有限载体

\[
Y=G\backslash P,
\]

即原 proper Boolean 源的 `G`-轨道集合。正规性使 `H` 作用在 `Y` 上，`G` 在其中作用平凡，故得到 `Q` 的作用。

这里的 `Y` 只是选择器的索引；最终 map 仍定义在原 `X`，没有改变 ground 或引入新坐标。

### 3.2 关键生产步骤：由 exactness 推出 Q 在 Y 上忠实

设 `σ∈H` 固定每个 `G`-源轨道。证明 `σ∈G`。

- 若 `A∉D`，由 `σ∈B`，原行满足等变关系。
- 若 `A∈D\P`，`σ` 保持 `T`，原行满足等变关系。
- 若 `A∈P`，存在 `τ∈G`，使 `A^σ=A^τ`。二者在 `A` 上的差属于 `B_A`，而 `g(A)∈F_B(A)`，故
  \[
  g(A)^\sigma=g(A)^\tau=g(A^\tau)=g(A^\sigma).
  \]

因此 `σ` 在所有原行上与 `g` 交换，由 exactness 得 `σ∈Sym(g)=G`。

所以

\[
\boxed{\ker(H\curvearrowright Y)=G,\qquad Q\curvearrowright Y\text{ 忠实}.}
\]

这一步正是不能被 conditional interface 掩盖的生产内容。它保留了原 witness 的两类信息：被冻结的原箭头，以及剩余源上 `B_A`-固定的原输出。

### 3.3 有限交换群的 selector 引理及完整证明

**引理。** 有限交换群 `Q` 的任意忠实有限置换作用 `Q↷Y` 都有一个集合 `R⊆Y`，使 `Stab_Q(R)=1`。

证明：在每个 `Q`-轨道中选一个点，令 `R` 为所选点集。任意 `q` 自动保持每个 `Q`-轨道。因此它保持 `R` 当且仅当固定每个所选点。

在一个交换群的传递作用中，点固定子在同一轨道上都相同；固定一个点就固定整条轨道。故 `Stab_Q(R)` 等于整个作用的核。忠实性给出它为平凡群。

**不要求一条源轨道单独忠实或 regular。** 例如循环商的不同源轨道可以分别看见不同商因子；一轨道一代表会同时消掉所有核。这避免了“先假定存在一个普通子集有指定核”的错误。

将 `R` 拉回原源集，得到

\[
U=\bigcup_{O\in R}O\subseteq P.
\]

则 `U` 为 `G`-不变，且

\[
\operatorname{Stab}_H(U)=G.
\]

这是从原 `g` 推出的实际 Boolean **源集合之族**；下一步直接写成函数，不把它冒充 ground 的单个 subset。

### 3.4 实际 FPF 表及全对称证明

定义

\[
h(A)=
\begin{cases}
0,& A\in U,\\
1,& A\in P\setminus U,\\
g(A),& A\notin P.
\end{cases}
\]

- `P⊆D` 不含端点，故在 `P` 上输出 `0,1` 都非自身。
- `P` 包含所有 loops，故 `P` 外保留的原行也非自身。
- 各定义域为 `G`-不变，输出 `0,1` 固定，原 `g` 为 `G`-map，故 `G≤Sym(h)`。
- `X\D` 上保留原行，所以任意最终对称先在 `B` 内；`P` 上的 `0,1` 属于 `F_B(A)`，故最终非局部图仍是 `T`，于是最终对称在 `H` 内。
- 在 `H` 内，`P` 已可恢复且不变；其零输出源集恰为 `U`。因此 `Sym(h)≤Stab_H(U)=G`。

于是 `Sym(h)=G` 且 `h` FPF。完整闭合。

### 3.5 这一定理究竟解决什么

- 若 `H=G`，无须交换商步骤，普通三种 patches 全部 exact。
- 若 `G◁H` 且 `H/G` 循环，定理直接适用；不限制商的素因子数，亦不需要计算 covers。
- 更一般地，对任意交换商适用，即使它有很多不同素数阶子群，cover 容量计数失效。
- 必须仍证明具体实例的 `[H,H]≤G`；本文**没有**从 `Representable` 无条件推出这一包含。
- 重写 `P` 可能改变原非 loop 行。它是修复/重编的具体替代终结，不是冻结全部非 loop 行的无条件定理。

---

## 4. 有实际实例的新类别：七 covers 与七 palette 相等仍可结束

取三个两点 cells

\[
\Omega=C_1\sqcup C_2\sqcup C_3,\qquad C_i=\{x_i,y_i\}.
\]

端点输出设为

\[
g(0)=C_1\cup C_3,\qquad g(1)=C_2\cup C_3.
\]

这产生三个有名端点 cells，故

\[
E=\operatorname{Sym}(C_1)\times\operatorname{Sym}(C_2)\times\operatorname{Sym}(C_3)\cong C_2^3.
\]

proper 源上定义：

\[
g(A)=
\begin{cases}
A,&A\in\{\{x_1\},\{x_2\},\{x_3\},C_1\},\\
0,&A\in\{\{y_1\},\{y_2\},\{y_3\}\},\\
A^c,&\text{其余 proper 源}.
\end{cases}
\]

任何对称先在 `E` 内；在每个 `C_i` 中，交换 `x_i,y_i` 把 loop singleton 行送到零输出行，因此不允许。故 `G=1`，这是一个实际 exact witness。

其 loop 饱和集为

\[
D=\{\{x_i\},\{y_i\}:1\le i\le3\}\cup\{C_1\}.
\]

`D` 外除端点外都是 complement，端点已由 `E` 固定，所以 `B=E`。`D` 上原输出均为 identity 或 zero，都是 `B_A`-固定输出，故 `T=∅`、`H=E`。

- loop `C₁` 不切分端点 cells，`B_{C₁}=B` 有三条 ground 轨道，palette 容量为 `2³−1=7`。
- loop `{x_i}` 把一个 cell 切成两个点，其源固定子有四条 ground 轨道，容量为 `2⁴−1=15`。
- 因此最小 palette 为七。
- `C₂³` 的底部 covers 是七个不同二阶子群。

故严格条件 `covers < palette` 在这个由实际 witness 导出的 `B,H` 上失败；没有非局部骨架可以再缩小它。然而 `H` 交换，新定理直接结束。

具体可选

\[
U=\{\{x_1\},\{x_2\},\{x_3\},C_1\}.
\]

令 `U` 上输出零、`D\U` 上输出一，别处保留 `g`。每个两点 cell 内两个 singleton 行的零/一值区分其两点，所以新表全对称为平凡群且处处 FPF。

这里原来的 `{y_i}→0` 非 loop 行改成了 `{y_i}→1`。这不是隐藏成本，而是本正定理绕开纯 loop-patch cover 计数的明确动作。

此例不声称原三个 patches 都失败；它证明的是**严格容量条件和纯共同骨架缩小并非该结构类的必要终点**。

---

## 5. 最小实际坏例：同一 witness 的三张全局 patches 都失败

### 5.1 度四构造及精确群计算

取 `Ω={1,2,3,4}`。端点互换，非 singleton 的 proper 源全部取 complement。四个 singleton 上取四种不同模式：

\[
g(\{1\})=\{1\},\quad
g(\{2\})=0,\quad
g(\{3\})=1,\quad
g(\{4\})=\{4\}^c.
\]

四种模式分别为 `id,0,1,c`；对 ground 置换，这四种模式在 singleton 行上天然可区分。故 `G=Sym(g)=1`，且 `L={ {1} }`。

于是 `E=S₄`，`D` 是整个 singleton 层，`B=H=S₄`，非局部骨架为空。

全局替换唯一 loop 得到

\[
\operatorname{Sym}(h_0)=\langle(12)\rangle,\qquad
\operatorname{Sym}(h_1)=\langle(13)\rangle,\qquad
\operatorname{Sym}(h_c)=\langle(14)\rangle.
\]

证明无需枚举：每次恰有一对 singleton 的模式融合，另两个 singleton 的模式仍各自独立；其他所有行全 `S₄`-等变。故只剩该融合对的交换。

三者都严格大于 `G`，但两两交为 `G`，与已证明 meet 定理完全相容。

### 5.2 不只是“某个骨架没挑好”

这三个星形换位生成 `S₄`。因此任意子群 `J` 若同时包含这三张最终表的全对称群，就必须等于 `S₄`。

所以：

> 对这个冻结 witness 和这三张 patches，不存在任何进一步缩小的共同群包络。任何声称三张单表都能恢复、从而约束三者对称的额外内禀结构，都不能把共同包络降到 `S₄` 以下。

这给端点包络路线一个真实、最小、同 ground 的停止信号；它不是抽象上群格反例。

### 5.3 最小 degree 的证明

度一、二时群格没有三条这样的严格 pairwise-meet 分支。

度三若 `E<S₃`，端点 Young 包络至多为 `S₂`，同样不可能。若 `E=S₃` 且三个 patches 都严格，则 pairwise meet 强迫 `G=1`；非平凡真子群 `C₂,C₃` 到 `S₃` 都只有一个严格上群。

若某个 `K_i` 含三循环，它在 singleton 和 doubleton 两层上都传递。由于另外两个 `K_j` 必须严格且与它交平凡，它们提供换位；因此三张共同保持的非局部骨架在生成的 `S₃` 下不变。在一整条 `S₃`-源轨道上，不可能存在单值的 `S₃`-等变非局部箭头：代表的输出必须被 `S_A` 固定。故原 proper 行全是四种局部模式 `id,0,1,c`。

含三循环的 patch 在每个三点源层上模式恒定，因而其实全 `S₃`-等变，这会迫使另外两张 exact，矛盾。故三个严格 `K_i` 只能是三个不同的换位子群。

再次由它们生成 `S₃`，原行仍全是局部模式。把 singleton 层或 doubleton 层看作三角形，三条边分别对应三个不同换位；在第 `i` 张 patch 中，两端的原模式只有以下两种可能：本来相同，或恰为 `{id,i}`。

- 若原三个模式全不同，三条边均需含 `id`，不可能。
- 若恰有两个原模式相同，则另外两条不等边拥有相同无序模式对；但它们的 patch 标签不同，不能同时等于 `{id,i}`。

故原模式在每一层都恒定；端点也 `S₃`-等变，推出 `G=S₃`，矛盾。

因此度四确为“同一表三个全局 patches 同时失败”的最小 degree。此处是短群论与模式证明，未做扫描。

### 5.4 真正可证明的替代，以及不应夸大的结论

此例可直接重编：保留端点互换，把 `{1}` 和 `{1,2}` 送到零，把 `{3}` 送到一，其余 proper 源取 complement。最终表中 rank-one 零源唯一为 `{1}`，rank-two 零源唯一为 `{1,2}`，rank-one 一源唯一为 `{3}`；它们依次固定四个点，故全对称平凡，且 FPF。

这动用了另一个 rank 的非 loop 行，绕开了四点同层四模式压成三模式的障碍。

所以该最小例子否定的是：**固定原 witness、保留全部非 loop 行、仅靠三张全局模式及其共同包络必能完成。** 它不否定重新设计 witness 或跨 rank 重编，也不构成 Q2fpf 反例。

---

## 6. 传递端点为什么不能靠重选 witness 解决严格容量：V₄@4

令 `G` 为四点上的正规 Klein 四群。`S₄` 在三个 perfect matchings

\[
\mathcal M_1=\{12,34\},\quad
\mathcal M_2=\{13,24\},\quad
\mathcal M_3=\{14,23\}
\]

上的作用商为 `S₃`，核为 `G`。这里每个 `M_i` 是两条 rank-two 源组成的轨道。

取端点互换，并定义：

\[
g(A)=
\begin{cases}
A,&A\in\mathcal M_1,\\
0,&A\in\mathcal M_2,\\
1,&A\in\mathcal M_3,\\
A^c,&\text{其他源}.
\end{cases}
\]

三条 matching 轨道的模式不同，故全对称恰为 `G`。此 witness 有 loops。

- 由于 `G` 传递，对**任意**正规化 exact witness，`E=S₄`。
- 对任意 proper loop，端点包络 palette 恒为三个。
- `G◁S₄` 且 `S₄/G≅S₃`；因此 `[G,S₄]` 的 covers 正好是商中三个二阶子群与一个三阶子群，共四个。

故只要新 witness 仍有 loop，端点版的 `4<3` 永远不成立。选择一个已经 FPF 的 witness 当然会绕过问题，但那不能作为 FPF 生产证明的输入。

这个传递障碍的 degree 也最小：更低正 degree 的传递群只有相应全对称群，以及度三的 `C₃<S₃`；端点区间的 covers 至多一个。

本例的 `D` 为整个 rank-two 层，`B=H=S₄`，非局部骨架为空。因此第 2 节的统一骨架对该具体 witness 也不会缩小包络。

但修复并不困难：将 `M₁` 的 loops 改成 complement 后，rank-two 的三种非固定模式 `c,0,1` 仍分别命名三个 matchings，因此 `h_c` 已 exact FPF。

这里特别说明：

- covers 多于 palette **不意味着全部 patches 失败**。
- `H/G≅S₃` 非交换，本文交换商终结不适用，但这一实际三 matching 商可直接用三模式全部区分。
- 这个正构造使用 actual rank-two matching 轨道，而不是把抽象商 `S₃` 自动当作原载体已有的三点自然作用。
- `V₄@4` 不是 ordinary relation group；不能用一条未经证明的 ordinary relation 替代这里的三模式函数。

---

## 7. 对“任意 witness 重选”的最终判定

### 已证明的生产路线

对给定 exact witness：

1. 正规化端点，取 `E`。
2. 将所有有 loop 的 `E` 占用型并为 `D`；冻结其补集原图，得到 `B`。
3. 在 `D` 中读出非 `B_A`-固定的非 loop 箭头，得到 `H`。
4. 若 `H=G`，直接完成。
5. 若 `[H,H]≤G`，由原 exactness 推出 `H/G` 在 `G\P` 上忠实；用交换商一轨道一代表选择，写入零/一，完成。
6. 对明确可见的非交换商，必须使用具体 actual 轨道几何。例如 `V₄@4` 的三 matching 商有本文直接构造。

第 5 步是本报告的新结构终结，而非重复一个 producer 假设。

### 尚未证明、亦不应假装已被反例否定的命题

> 每个 Representable 群，是否存在一个可由原 witness 无循环地构造的新 witness，使上述骨架包络进入交换商终结，或者使 covers 严格小于安全 palette？

本文没有证明。度四坏例证明冻结三张表的共同包络不能总下降；传递 `V₄` 证明端点-only 容量不等式不能靠非 FPF witness 重选恢复。这两者都没有否定所有更强的跨 rank 重编策略。

如果下一步继续研究一般情形，应保留的唯一实际难点是：**在非交换 `H/G` 或非正规 `G≤H` 上，将原 map 提供的忠实源轨道信息编成少数安全模式，且不破坏骨架 confinement。** 不应重新包装成“存在一个 regular selector”的定义，更不能下降到投影或抽象商后默认其 ordinary-relation representability。

---

## 8. 范围、证据与文件记录

- 直接读取指定 `three-patch-meet-audit.md`；读取工具误判其为 binary，随后以 Python UTF-8 解码成功读取。
- 仅补读相关现有方法笔记，尤其 intransitive Young-cell/Goursat 的实际源图表障碍，以及 `V₄@4` 的 matching 直接 FPF。
- 使用工具核对固定闭式值 `2²−1, 2³−1, 2⁴−1` 及两个小商的已论证 cover 数；没有遍历组合对象。
- 本文没有调用外部分类型结果，没有假定商的一个源轨道忠实，没有宣称从原代表性自动继承到投影。
- 唯一项目写入：`/home/azureuser/q2fpf-next/endpoint-envelope-next.md`。未修改 production、Lean 文件或其他报告。
- 父会话已编译的 meet/coatom 结果只作为已给上下文；本文新结构终结和最小性证明均为纸面证明，不标成 Lean 内核认证。
