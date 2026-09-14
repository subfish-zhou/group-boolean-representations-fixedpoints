# 三种全局 loop 替换：pairwise meet、coatom 与实际端点包络推广

## 审计结论

**猜想成立，而且 coatom 情形可加强为：三张表至少两张已经 exact。**

对任意 `n>0`、任意实际映射 `f : BoolSeq n → BoolSeq n`，先做 production 的 `endpointSwapNormalize`，得到 `g`。把 `g` 的全部固定点行分别改为 `zero`、`one`、源的 `complement`，得到 `h₀,h₁,h꜀`。则：

1. 三者全是同一个 `BoolSeq n` 上的 FPF 映射。
2. 写 `G=Sym f=Sym g`、`Kᵢ=Sym hᵢ`，有 `G≤Kᵢ`。
3. 三对交均精确为 `G`：`K₀∩K₁=K₀∩K꜀=K₁∩K꜀=G`。
4. 若 `IsCoatom G` 是在 `Subgroup (Equiv.Perm (Fin n))` 中取的，则任意两张中至少一张 exact，故三张中至少两张 exact。特别地，任意正 degree 上都有 **coatom + Representable ⇒ FPFRepresentable**。
5. 若 `[G,Sₙ]` 没有三个严格上群两两交于 `G`，则三张至少一张 exact。该条件在有限群中**等价于 `G` 的极小严格上群至多两个**，不是所有子群都满足。
6. 一个更有力、可直接从原表取数据的推广：所有 `Kᵢ` 自动落在端点值包络 `E=Stab(g(0))∩Stab(g(1))` 内。因此只需检查 `[G,E]`。进一步利用 `E` 的坐标轨道可构造多于三个实际替换输出；第 7 节给出完整存在性证明及明确容量条件。

状态：**源码接口已直接读取；以下新结论是独立完整纸面证明，未新写 Lean、未编译、未宣称内核认证。** 无群/子集/候选映射扫描，无 production 写入。

---

## 1. 实际源码与量词

本次使用的 production 为：

`/home/azureuser/wt-q2fpf-integrated-r1013`

### 1.1 原始定义

直接读取 `PermGroupBoolean/Core.lean`：

- 第 51 行：`BoolSeq n := Fin n → Bool`。
- 第 58–62 行：`one`、`zero`、逐位 `complement`。
- 第 89–91 行：`A.rightAct σ` 在坐标 `i` 上等于 `A (σ i)`。
- 第 154–156 行：`IsGMap G f` 是所有 `σ∈G`、所有 `A` 上的 `f(A.rightAct σ)=(f A).rightAct σ`。
- 第 174–198 行：`Sym f` 是同一坐标对称群中的全对称子群。
- 第 207–209 行：`Representable G := ∃ f : BoolSeq n → BoolSeq n, Sym f=G`。

直接读取 `PermGroupBoolean/Q2/Q2.lean`：

- 第 38–40 行：`FixedPointFree f := ∀ A, f A≠A`。
- 第 58–60 行：`FPFRepresentable G := ∃ f : BoolSeq n → BoolSeq n, Sym f=G ∧ FixedPointFree f`。

以下记 `A^σ=A.rightAct σ`，完全沿用此约定。集合语言中的直接像论证也可改写，但本文不需要更换作用。

### 1.2 endpointSwapNormalize 的真实强度

直接读取 `PermGroupBoolean/Q2fpf/EndpointNormalization.lean`：

- 第 29–35 行定义：只把坏端点行 `f(0)=0` 改为 `1`，把 `f(1)=1` 改为 `0`；其他端点输出保留；所有 proper source 不动。
- 第 53–63 行：`endpointSwapNormalize_no_fixed_endpoints [NeZero n]` 给出 `g(0)≠0 ∧ g(1)≠1`。
- 第 135–143 行：`Sym_endpointSwapNormalize_unrestricted [NeZero n]` 给出 `Sym g=Sym f`，**没有端点输出属于 `{0,1}` 的前提**。
- 第 145–149 行有带旧端点前提的兼容版本，但证明直接调用 unrestricted 版本。不要把旧前提误认为新论证所需。

实际命名空间是 `PermGroupBoolean.Q2fpf`；`EndpointNormalization` 是模块文件名，不是该定义额外嵌套的命名空间。

特别注意：不能写成“正规化后一定 `g(0)=1,g(1)=0`”。对不传递的群，端点可以输出 proper 的群不变集合，production 恰好保留这部分信息。

按 `IsCoatom|[Cc]oatom` 对 production 的 `PermGroupBoolean/**/*.lean` 作了定向源码文字检索，无命中。这仅说明没有这一名称拼写的实现；**不证明不存在改名或经其他引理蕴含的同义结果**。本轮没有运行任何全库 build。

---

## 2. 三张实际全域表及 FPF 性

固定 `n>0`，令

\[
X=\operatorname{BoolSeq}(n),\qquad g=\operatorname{endpointSwapNormalize}(f),\qquad L=\{A\in X:g(A)=A\}.
\]

端点定理给出

\[
L\subseteq X\setminus\{0,1\}.
\]

设

\[
r_0(A)=0,\qquad r_1(A)=1,\qquad r_c(A)=A^c,
\]

并对每个 `i∈{0,1,c}` 定义

\[
h_i(A)=\begin{cases}r_i(A),&A\in L,\\g(A),&A\notin L.\end{cases}
\]

这是改写**全部** loop 源，不限单轨道、不限 rank，不增添坐标，不引入额外标签到最终映射。

### 2.1 三者 FPF

若 `A∉L`，原值 `g(A)≠A`。

若 `A∈L`，则 `A≠0,1`；因此 `r₀(A)≠A`、`r₁(A)≠A`。又因 `Fin n` 非空，任选一个坐标即可否定 `A^c=A`，所以 `r꜀(A)≠A`。

故每个 `hᵢ` 均 FPF。

### 2.2 保留原对称群

令 `G=Sym g`。对 `σ∈G`，

\[
g(A^\sigma)=g(A)^\sigma
\]

以及作用的可逆性给出 `A∈L ⇔ A^σ∈L`。三条替换规则均与**全部**坐标置换等变：两个端点固定，补运算交换于坐标置换。逐分支得到

\[
h_i(A^\sigma)=h_i(A)^\sigma,
\]

故 `G≤Kᵢ:=Sym hᵢ`。

若只预给 `IsGMap G₀ f`，这里保证的是 `G₀≤Kᵢ`；第 3 节的精确交是 `Sym f`，不是未经证明等于 `Sym f` 的较小 `G₀`。

---

## 3. Pairwise meet 的完整恢复证明

### 3.1 差异谓词正好识别原 loop

对于不同的 `i,j∈{0,1,c}`，定义

\[
D_{ij}=\{A:h_i(A)\ne h_j(A)\}.
\]

则

\[
\boxed{D_{ij}=L.}
\]

证明：`A∉L` 时两表都等于 `g(A)`；`A∈L` 时，`0,1,A^c` 两两不同。最后一句使用：`0≠1`；若 `A^c=0` 则 `A=1`；若 `A^c=1` 则 `A=0`。均与 proper 性矛盾。

### 3.2 共同对称保持差异集合

取 `σ∈Kᵢ∩Kⱼ`。有

\[
h_i(A^\sigma)=h_i(A)^\sigma,\qquad h_j(A^\sigma)=h_j(A)^\sigma.
\]

因为 `B↦B^σ` 是双射，

\[
h_i(A^\sigma)\ne h_j(A^\sigma)\iff h_i(A)\ne h_j(A).
\]

故 `σ` 保持 `Dᵢⱼ=L`。

### 3.3 从共同对称恢复原表

- 若 `A∈L`，则 `A^σ∈L`，所以 `g(A^σ)=A^σ=g(A)^σ`。
- 若 `A∉L`，则 `A^σ∉L`，所以 `g(A^σ)=hᵢ(A^σ)=hᵢ(A)^σ=g(A)^σ`。

于是 `σ∈Sym g=G`。结合 `G≤Kᵢ,Kⱼ`，得到

\[
\boxed{K_i\cap K_j=G\quad(i\ne j).}
\]

甚至有显式的二表 decoder：

\[
g(A)=\begin{cases}A,&h_i(A)\ne h_j(A),\\h_i(A),&h_i(A)=h_j(A).\end{cases}
\]

这个 decoder 对坐标置换自然。它只用于**有序二表共同稳定子**的证明，不是声称单张 `hᵢ` 已能识别 `L`。也没有把两张表偷偷编码到扩大后的 carrier。

### 3.4 空 loop 集没有例外

若 `L=∅`，三张表都等于 `g`，全部 exact FPF。上述差异谓词、交公式仍然成立。不应额外要求 `L` 非空。

---

## 4. Coatom 正定理与全 degree 量词

令 `S=Sₙ`。`IsCoatom G` 在此意为

\[
G<S,\qquad G<H\le S\Longrightarrow H=S.
\]

已知 `G≤Kᵢ≤S`，所以每个 `Kᵢ` 只能是 `G` 或 `S`。若两个不同下标的 `Kᵢ,Kⱼ` 都严格大于 `G`，则二者都是 `S`，其交也是 `S`，与 `Kᵢ∩Kⱼ=G<S` 矛盾。

因此三者至多一个不 exact，亦即至少两个 exact。特别地，可以只构造 `h₀,h₁` 就闭合 coatom 结论。

实际可陈述为：

> 对任意 `n : Nat`，若 `n>0`，对任意 `G : Subgroup (Equiv.Perm (Fin n))`，若 `Representable G` 且 `IsCoatom G`，则 `FPFRepresentable G`。

无需 `G≠⊥`、传递性、本原性、正规性、已知 ordinary relation、degree 上界、分类表或局部修复假设。

- `n=1` 时唯一子群是顶群，因此 coatom 前提无实例；任意原表经正规化后已经是唯一端点互换 FPF。
- `n=0` 时 `BoolSeq 0` 是单点，每张自映射都有固定点；一般性的 `Representable⇒FPFRepresentable` 不可在此 degree 成立。空 degree 的 coatom 命题可以因前提空而真，但不应把它混入本构造的正 degree 定理。
- 若 `G=S`，三者由包含关系直接全 exact；这不是 coatom，但同样是正分支。

---

## 5. 三严格上群条件：精确结构解释与反例边界

### 5.1 原条件确实足够

若不存在 `H₀,H₁,H₂` 满足

\[
G<H_i\le S,\qquad H_i\cap H_j=G\ (i\ne j),
\]

则三个 `Kᵢ` 不能全部严格大于 `G`，故至少一个 exact FPF。

### 5.2 有限群中的精确等价：至多两个 covers

称 `M` 为 `G` 在 `[G,S]` 内的 cover，如果 `G<M≤S`，且中间没有严格子群。

**引理。** 存在三个严格上群两两交于 `G`，当且仅当存在三个不同的 covers of `G`。

证明：

- 给定三严格上群 `Hᵢ`，有限性允许在每个 `[G,Hᵢ]` 内选 cover `Mᵢ`。由 `Mᵢ∩Mⱼ≤Hᵢ∩Hⱼ=G`，其交为 `G`，故三者不同。
- 反之，不同 covers `M,N` 的交若严格大于 `G`，cover 性强迫其等于 `M` 与 `N`，矛盾。故任意三个不同 covers 两两交于 `G`。

因此可把原条件改成具体的**极小严格上群数量 ≤2**。这里是区间的底部 atoms，不是 `S` 的极大子群数量，也不是只检查一条上升链的长度。

### 5.3 该条件并非普适，即使 G 非平凡且已 representable

取真实 `S₄` 中的

\[
G=\langle(12)\rangle,
\]

以及

\[
H_0=\langle(12),(34)\rangle,\quad H_1=\operatorname{Sym}(\{1,2,3\}),\quad H_2=\operatorname{Sym}(\{1,2,4\}).
\]

`H₁` 逐点固定 `4`，`H₂` 逐点固定 `3`。所以 `H₁∩H₂` 只可交换 `1,2`，恰为 `G`。`H₀` 中除 `G` 外的元素都移动 `3,4`，因此它与 `H₁,H₂` 的交也分别为 `G`。三者都是严格上群。

同时 `G` 已有简单实际 exact FPF：令 `u(0)={1,2}`、`u(1)={3}`，proper 源上令 `u(A)=A^c`。任何对称必须分别稳定 `{1,2}` 与 `{3}`，故恰为 `⟨(12)⟩`；反向等变显然；全表 FPF。

因此“非平凡 representable 群的上群格总满足三群排除”是假的。这个例子不声称三张特定 patch 必然同时失败，更不是 Q2fpf 反例；它精确否定的是拟议格论条件的普适性。

---

## 6. 第一层真推广：利用保留端点得到更小实际包络

令

\[
a=g(0),\quad b=g(1),\quad E=\{\sigma\in S:a^\sigma=a,\ b^\sigma=b\}.
\]

所有 patches 都不改端点。由于坐标置换固定源 `0,1`，任何 `σ∈Sym hᵢ` 必须固定输出 `a,b`，故

\[
\boxed{G\le K_i\le E\le S.}
\]

这是最终单表可读出的包络，不是构造时额外附带的标签。

于是第 4–5 节可原封不动在 `[G,E]` 内使用：

- `G=E`：三张全 exact。
- `G` 在 `E` 内极大真：三张至少两张 exact，即使 `G` 在整个 `S` 内远非 coatom。
- `[G,E]` 至多两个 covers：至少一张 exact。

`E` 本身也有显式结构：按坐标对 `(a_i,b_i)∈{0,1}²` 将 ground 分成至多四个非空 cell，`E` 正是分别在各 cell 内任意置换的 Young 子群。它是保持**有名字的两端点输出**，不是允许交换两端点值的集合稳定子。

上节的 `G=⟨(12)⟩≤S₄` 例子给出 `E=G`，所以全 `S₄` 的三群排除虽然失败，真实端点包络却立即闭合。

一个可另行使用的商群充分条件：若已证明 `G◁E` 且 `E/G` 是循环群、群阶至多含两个不同素因子，则子群对应下 covers 正好对应这些素数阶子群，故本结论适用。没有正规性时不能写 `E/G`。

---

## 7. 第二层真推广：相对包络中的多输出 palette 与 cover 容量

这一步不仅重述“没有三条坏支路”，而是给出从实际坐标结构制造更多候选表的统一证明。

### 7.1 一般 m-patch 定理

保留上述 `g,L,E`，先假设 `L≠∅`。设 `m≥2`。如果可以在 `E·L` 上选择 `m` 个 `E`-等变映射 `r₁,…,rₘ`，使每个 `A∈E·L` 都满足

\[
r_j(A)\ne A,\qquad r_i(A)\ne r_j(A)\ (i\ne j),
\]

则定义 `hⱼ=rⱼ` 于 `L`，`hⱼ=g` 于其补集。有：

- 全部 `hⱼ` 为实际同 carrier 的 FPF；
- `G≤Kⱼ:=Sym hⱼ≤E`；
- 任意不同 `i,j` 有 `Kᵢ∩Kⱼ=G`。

证明仍是第 2–3 节。这里只需 `L` 是 `G`-不变，而不要求它是 `E`-不变；writers 定义在 `E·L` 正是为了支付相对等变性。`Kⱼ≤E` 仍由保留端点直接给出。

若 `[G,E]` 的 covers 数量严格小于 `m`，则至少一个 `Kⱼ=G`。否则在各严格 `[G,Kⱼ]` 中选 cover，交公式保证这些 covers 两两不同，数量至少 `m`。

### 7.2 Writers 的实际存在性，而非把 compiler 当作假设

对 `A∈X`，记 `E_A` 为保持 `A` 的坐标子群，`o(E_A)` 为它在 `Fin n` 上的轨道数。固定于 `E_A` 的 Boolean 输出恰好是这些坐标轨道的并，因此

\[
|\operatorname{Fix}_X(E_A)|=2^{o(E_A)}.
\]

其中恰有一个输出是 `A` 本身。所以 `A` 所在 `E`-轨道上，可以构造的逐点互异、避开 identity 的 `E`-等变输出数量为

\[
2^{o(E_A)}-1.
\]

细节：在每个 `E`-轨道选代表 `A`，选出 `m` 个不同的 `E_A`-固定输出且均不等于 `A`；沿 `E` 作用运输，固定子条件确保选择良定义，双射性确保互异及非固定。不同源轨道上的选择互不冲突。作用采用 production 右作用也完全相同，轨道映射由保持点的固定子条件良定义。

因此令

\[
q(g,E)=\min_{A\in L}\bigl(2^{o(E_A)}-1\bigr).
\]

有限且 `L≠∅` 时这个最小值存在。取 `m=q(g,E)` 即得到实际的 `m` 张表。这里没有枚举要求；它是一个纸面存在性构造。

**可核验的新充分条件：**

\[
\boxed{\#\operatorname{Covers}_{[G,E]}(G)<q(g,E)\quad\Longrightarrow\quad\operatorname{FPFRepresentable}(G).}
\]

若 `L=∅` 直接使用 `g`，不对空集合取该最小值。

### 7.3 端点 Young 包络下的具体几何解释

令 `C₁,…,C_t` 为 `(a_i,b_i)` 的非空坐标 cells。由于

\[
E=\prod_s\operatorname{Sym}(C_s),
\]

`E_A` 的坐标轨道正是所有非空的

\[
C_s\cap A,\qquad C_s\setminus A.
\]

所以 `o(E_A)` 可由端点分区被 loop 源切成多少非空块直接读出，不需要分类任意有限群。

- 原始三个全 `S`-自然输出对应 proper 源的两块 `A,A^c`，容量 `2²−1=3`。
- 若每个 loop 源把端点分区细化成至少三个非空块，则容量至少 `2³−1=7`；因此 **`[G,E]` 的 covers 至多六个也足够**。
- 特别地，若端点颜色本来已有至少三个非空 cells，任意 `A` 的进一步切分仍至少有三个块，上述七候选结论自动适用。

这是实际 full-carrier 上的推广：新输出是原坐标 cells 的并，未增添坐标、未更换商 carrier、没有把多个标签放进一个输出。这里的 writers 可以非典范；存在性证明只需要选择有限多代表及其合法固定输出。

### 7.4 为什么不能在 full S 中无条件再加“第四自然模式”

对于一个 proper 源 `A`，`S_A=Sym(A)×Sym(A^c)` 在 ground 上恰有两条轨道。因此它固定的 Boolean 输出只有

\[
0,\quad 1,\quad A,\quad A^c.
\]

剔除 loop 输出 `A` 后仅剩三个。故**只依赖单个源、且对全 `Sₙ` 等变**的逐点互异非固定 writers 不可能给出第四个选项。第 7.2 节之所以能超过三种，正因为最终端点已经把所有对称限制到严格较小的 `E`，产生了更多实际可用坐标块。

如果 `E=S`（尤其传递群的端点输出仅为两个常量时），此容量论证退回三个选项；它不声称解决无端点信息的一般 residual。

---

## 8. 与既有报告的关系、误用防线及执行记录

已读取 `rank-collision-research.md` 与 `middle-rank-research.md` 的结论与接口段。那些报告排除的是某些冻结非零行、互补源对内路径或可逆邻面门的普适修复。本文采用全 loop 集上的不同表比较，不使用那些已被否定的局部终止性假设。

必须保留的防线：

1. **差异集合为 L 是二表信息。** 不说明任一单表单独识别 `L`；exactness 最后由上群格排除获得。
2. **meet 在同一个 `Subgroup (Equiv.Perm (Fin n))` 中。** 没有同构群、置换表示更换或 quotient lift。
3. **无 `G≠⊥` 前提。** 非空指的是 ground `n>0`，不是群非平凡或 loop 集非空。
4. **不能用 `IsGMap G f` 替代 `Sym f=G`。** 三张交精确恢复的是原表的全对称群。
5. **三种全局 patch 的某一张 exact 不对任意 G 自动成立。** 本文没有这样的无条件结论，也没有构造反例来否定它；这里只把其失败严格限制为实际三条 pairwise-meet 严格上群。
6. **底部 covers 数量与一般格宽/最大链高度不同。** 可用“区间宽至多二”作为更强充分条件，但本文给出的等价量是底部 covers。
7. **第 7 节容量是存在性而非生产实现。** 尚未在 Lean 中构造这些 writers 或核验其声明；不得把纸面定理标成已有 production API。

工具与文件记录：

- 只读了必要 Lean 源码、导航资料和理论报告；定向检索的是源码名称，不是组合对象扫描。
- 文本读取工具将两份中文报告误判为 binary；改用 Python 严格 UTF-8 解码读取，均无 NUL。一次 terminal 读取被运行时误判为 gateway 停止命令而阻止，改用 `execute_code` 成功完成，不影响数学核验。
- 唯一算术工具调用是计算闭式 palette 容量 `2³−1` 与 `2²−1`；没有群、子集、映射或参数扫描。
- 本轮唯一新增项目文件为本报告 `three-patch-meet-audit.md`；production、既有 Lean 和其他报告未修改。

**最终判定：pairwise meet 与 coatom 正结论均通过。最直接的下一步不是继续碰撞扫描，而是形式化二表差异 decoder + 三对交 + coatom 推论；更强结构方向是实际端点包络内的 cover 数量与固定输出容量定理。**
