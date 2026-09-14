# 互补 payload 的同秩标记碰撞：两条可闭合路径与真实的饱和障碍

## 结论与状态

本轮得到两个正引理和一个更强的负结论，均是实际 Boolean 全域映射上的纸面证明。

1. **空 identity 通道可以吸收旧 complement 行。** 不要求 rank 隔离，也不要求 companion 空闲；原图只需在接收层没有 `t(X)=X`。
2. **identity 通道已占用时，可以继续搬到空 diagonal 通道。** 原图只需在互补源对上没有 `t(X)=t(Xᶜ)`。显式状态路径是
   
   `(∅,p) → (p,X) → (X,p) → (p,p)`。
   
   最后一个状态原本空缺，故可以同时移动所有碰撞，而不丢失 exactness。
3. **“不断扩大到旧 complement/identity/diagonal 行，总能仅在这些互补源对内联合重选”是假的。** 在真实载体 `Ω={0,1,2}^10` 上，给出 ground-transitive 的 exact witness、唯一零轨道、十组互补源轨道。即使允许在全部十组内任意重选非零输出、完全不要求恢复原 payload，仍不可能保持原精确对称群。这不是抽象颜色计数：合法目标由实际点稳定子穷尽，新增对称由实际坐标交换实现。

因此：**有空终端通道时可以沿状态路径消冲突；无空终端时，联合重选也可能真的失败，不能仅凭有限路径或可搬 payload 断言必然终止。** 全域任意改写、跨其他 source orbits/其他 ranks 的一般问题仍未解决。

本报告未修改 production，未 build，未调用子集/群扫描、数值搜索、SAT 或 GAP。下文新引理未 Lean 形式化。

---

## 1. 与实际 Lean 定理的接口

已直接读取 `/home/azureuser/q2fpf-next/ComplementPayloadExchange.lean`。其中 `repair` 为

- `t(A)=∅` 时取 `t(Aᶜ)`；
- 否则若 `t(Aᶜ)=∅`，取 `Aᶜ`；
- 否则保持 `t(A)`。

其 `sym_repair_eq` 的 raw 条件是：零行都在 rank `k`、`k≠n-k`，并且在 rank `n-k` 上，非 zero-companion 行的原输出 rank 不为 `k`。`repair_nowhereZero` 还需要 `k>0`。本轮不重包装该条件。

固定有限非空 Ω，令 `n=|Ω|`，取 `0<k≤n`、`k≠n-k`，并假设

` t(X)=∅ ⇒ |X|=k. `

对每个 rank-k 集合 X，使用有方向的互补源对，记

` a_X=t(X),     b_X=t(Xᶜ). `

由于互补两层不同，`b_X≠∅`。所有零输出都出现在这些源对的第一行。

原 repair 在源对上的唯一变化为

` (∅,p) ↦ (p,X). `

注意：真正撞上这个标记的是原来的 **精确 complement 行** `b_X=X`。仅仅 `|b_X|=k` 而 `b_X≠X` 并不会触发等式标记。因此使用联合等式模式，比按输出 rank 保留 namespace 更精细。

以下所有 `Sym` 都指整个 `S_Ω` 内的精确交换群；集合采用直接像作用。换成 Lean 的 rightAct 不改变这些交换条件。

---

## 2. 正引理 A：旧 complement 行搬入空 identity 通道

### 原图条件

除了上述零层条件，假设

` (NI)   ∀X, |X|=k ⇒ t(X)≠X. `

这不禁止任何 companion 输出 rank，也不禁止 companion 的非恒定 payload。它只要求原 rank-k identity 通道为空。

### 明确构造

对每个 rank-k 的 X，同时改写源对 `(X,Xᶜ)`：

| 原条件 | 原联合输出 | 新联合输出 |
|---|---|---|
| `a_X=∅` | `(∅,b_X)` | `(b_X,X)` |
| `a_X≠∅` 且 `b_X=X` | `(a_X,X)` | `(X,a_X)` |
| 其余 | `(a_X,b_X)` | 不变 |

其他 ranks 的行全不改变，所得全域函数记为 `v_A`。每个 rank-k 源对互不相交，故定义无歧义。

### 引理

`v_A` 处处非零，而且 `Sym(v_A)=Sym(t)`。

### 证明

所有复制的原值非零；新自然标记 X 非空，故非零性成立。

构造仅使用原值是否为零、与源 X 的相等关系以及补集，故完全 ground-natural，得到 `Sym(t)≤Sym(v_A)`。

反向不能依赖旧 source classes。直接从最终源对 `(u,w)=(v_A(X),v_A(Xᶜ))` 解码：

1. 若 `w=X`，旧状态必为零支；还原为 `(∅,u)`。
2. 若 `w≠X` 且 `u=X`，旧状态必为旧 complement 支；还原为 `(w,X)`。
3. 否则保持 `(u,w)`。

核查关键排他性：旧 complement 支有 `a_X≠X`，故新第二值 `a_X` 不会伪装成第一类；原未改行因 NI 不可能有第一值 X，且既非零支又非旧 complement 支，所以第二值也不是 X。零支即使 `b_X=X`，也由第一条优先识别，不会有歧义。

这个解码只使用最终图和 full-ambient 自然谓词，所以 `Sym(v_A)≤Sym(t)`。

### 路径含义

对 `p≠X`，这是

` (∅,p) → (p,X) → (X,p) `。

第一步占用 complement 标记，第二步把原占用者推进 identity 通道；该终端由 NI 保证原本为空。`p=X` 时，零状态直接进入 `(X,X)`，原图中该状态也因 NI 不存在。

---

## 3. 正引理 B：identity 已占用，继续推进到 diagonal

### 原图条件

现在不要求 NI，而改用

` (ND)   ∀X, |X|=k ⇒ t(X)≠t(Xᶜ). `

它允许 rank-k identity 行和 rank-(n-k) complement 行同时存在，允许 companion payload 任意非零。ND 要求的是原联合图中的 diagonal 通道为空，不是 rank 隔离。

### 明确构造

对 rank-k 的每个 X，按下表同时改写两行，其他 ranks 不变：

| 支 | 原条件/状态 | 新状态 |
|---|---|---|
| Z | `a_X=∅`，即 `(∅,p)` | `(p,X)` |
| C | `a_X≠∅, b_X=X`，即 `(p,X)` | `(X,p)` |
| I | `a_X=X`，即 `(X,p)` | `(p,p)` |
| R | 其余 `(a_X,b_X)` | 不变 |

按 Z、C、I、R 顺序定义。ND 保证 C 支的 `p≠X`，也保证 I 支的 `p≠X`；因此 C、I 不会实际上重叠。记结果为 `v_B`。

### 引理

`v_B` 处处非零，而且 `Sym(v_B)=Sym(t)`。

### 全部证明

**非零性。** `b_X` 总非零；C 支 `a_X` 非零；标记 X 非空；R 支没有零行。

**正向等变。** 所有分支和赋值都是 ground-natural，故 `Sym(t)≤Sym(v_B)`。

**最终可见的四分划。** 设最终源对为 `(u,w)`，则按以下优先顺序识别并解码：

| 最终条件 | 来自原支 | 还原的原联合输出 |
|---|---|---|
| `w=X` | Z | `(∅,u)` |
| `w≠X, u=X` | C | `(w,X)` |
| `w≠X, u≠X, u=w` | I | `(X,u)` |
| 其余 | R | `(u,w)` |

逐支排除碰撞：

- Z 的第二输出就是 X，包括原 payload `p=X` 的特例。
- C 的新状态为 `(X,p)`，而 `p≠X`。
- I 的新状态为 `(p,p)`，而 `p≠X`。
- R 的原状态满足 `a_X≠∅`、`b_X≠X`、`a_X≠X`，又由 ND 满足 `a_X≠b_X`；因此不可能落入前三种最终谓词。

这些是可直接由最终函数计算的谓词，不存放 `desiredSym`，不以“目标群保持原 source classes”为隐藏输入。解码与每个 ground permutation 交换，因此 `Sym(v_B)≤Sym(t)`。

### 显式有向路径与其准确范围

对 `p≠X`，联合状态图中存在路径

` (∅,p) → (p,X) → (X,p) → (p,p). `

所有原占用者同时向前移动一格。终端 `(p,p)` 原本不存在，正是 ND；`(∅,X)` 则直接送入空缺的 `(X,X)`。

这是**同一个互补源对内的联合 payload 状态路径**，不需要在各个 source orbits 之间任意选择 transporter，也没有跨源路径合流问题。它不是关于原函数有向图 `X↦t(X)` 的路径定理；若要求后者无条件提供空终端，本报告没有证明。

### 与 A 的关系

A 与 B 的条件不同：NI 允许原 diagonal，例如 `(Ω,Ω)`；ND 允许 identity，例如 `(X,Xᶜ)`。不能把 B 宣称为 A 的逻辑推广，但 B 支付了 identity 通道被占用后的下一步。

两者都直接产生同 carrier 的 exact 非零 witness。令 `f(Y)=Y△v(Y)` 即得 `Sym(f)=Sym(t)` 且 f 无不动点；其理由与已有 common-puncture transform 相同。

---

## 4. 九点实物：裸 repair 真正失败，但三步路径成功

取 `Ω=F₃²`，令 `L₀,L₁,L₂,L₃` 为方向 `(1,0),(0,1),(1,1),(1,-1)` 的直线 parallel classes。对每个三元子集 X 定义原联合输出：

| X 所属 | `(t(X),t(Xᶜ))` |
|---|---|
| `L₀` | `(∅,Ω)` |
| `L₁` | `(X,Xᶜ)` |
| `L₂` | `(Xᶜ,X)` |
| 其余所有三元子集 | `(Ω,X)` |

不在 rank 3 或 rank 6 的所有输入都输出 Ω。由于这两个 ranks 不同，已给出无歧义全域规则。

令 `G=Sym(t)`。所有平移都保持这张图，所以 G 非平凡并且 ground-transitive；零纤维恰是 `L₀`，而平移在 `L₀` 上传递，所以它是一个 G-orbit。无需先分类 G。

**原图满足 ND。** 四行的两个输出分别不同。原图不满足 NI，因为 `L₁` 使用 identity；也严重不满足旧 Lean rank 隔离，因为 `L₂` 及其余三元子集的 companion 均输出 X。

**裸 repair 会扩大对称群。** 裸 repair 只把 `L₀` 的状态改成 `(Ω,X)`，使 `L₀` 与背景合并。矩阵

`M(x,y)=(x,-x-y)`

交换方向 `L₀,L₃`，保持 `L₁,L₂`；它把直线送到直线、保持集合大小，并与补集交换。所以 M 保持裸 repair 后的整张图；但它把原零行送到 `L₃` 的非零行，所以 `M∉G`。

**引理 B 的结果：**

| X 所属 | `(v_B(X),v_B(Xᶜ))` |
|---|---|
| `L₀` | `(Ω,X)` |
| `L₁` | `(Xᶜ,Xᶜ)` |
| `L₂` | `(X,Xᶜ)` |
| 其余三元子集 | `(X,Ω)` |

所有输出非零。最终第二值等于 X 识别 `L₀`；两个最终值相等识别 `L₁`；余下由上述统一 decoder 恢复整个原图。故 `Sym(v_B)=G`。

这给出一个真正失败于 rank 隔离、真正出现旧 complement 碰撞、还同时占用 identity 通道，但能通过联合移动修好的实例。

---

## 5. 饱和障碍：任意联合重选也不能保证在原互补源池内成功

### 5.1 所否定的自然扩展

以下断言为假：

> 只要零纤维位于非中间层，并将零源、旧 complement 标记源以及后续碰撞的互补源对都允许联合重选，就总能在这个既有源池内消除零、保持 exact symmetry；不必恢复旧 payload。

为避免含糊，下面给出一个明确的 mutable pool P。证明允许**在 P 的每一行任意选择 Boolean 非零输出**，不局限于某个公式、palette map、状态路径或 decoder。仍不可能得到同一个精确群。限制只有 `u=t` 于 P 外。

### 5.2 实际 Boolean carrier、真实全域 t

令

` Ω={0,1,2}^{10},    n=3^{10},    k=3^9. `

对坐标 `i∈{1,…,10}` 与符号 `c∈{0,1,2}`，令

` A_{i,c}={x∈Ω:x_i=c},     O_i={A_{i,c}:c∈{0,1,2}}. `

每个 A 的大小为 k，补集大小为 `2k`，不同 i 的这类集合彼此不同。令

` P=⋃_{i=1}^{10}(O_i ∪ O_i^c). `

对一个 rank-k 源 A，使用三个自然非零符号

` I(A)=A,   C(A)=Aᶜ,   T(A)=Ω. `

选十个互不相同的**有序 pair codes**：

- `q₁=(Z,T)`，其中 `Z(A)=∅`；
- `q₂,…,q₉` 取 `{I,C,T}² \ {(T,T)}` 的八个 code，各使用一次；
- `q₁₀=(T,T)`。

对 `A=A_{i,c}`，令

` (t(A),t(Aᶜ))=q_i(A). `

为确保完整精确群确为下面的 transitive group，而非仅有一个所需子群，再写入一个非零的天然固定框架：对每个点 x，令

` t({x})=N(x), `

其中 `N(x)` 是三元 Hamming 图的邻集，即与 x 恰好一个坐标不同的全部点。这个集合非空。singleton rank 与 k、2k 不同，所以不与 P 冲突。

**除此以外的所有输入都输出 Ω。** 包括两个端点。至此是 actual total Boolean map，没有额外结构字段。

### 5.3 原精确群，ground-transitivity 与唯一零轨道

记

` G₀=(S₃)^{10} `

为每个坐标独立置换三种符号的 product action 群。它保持 Hamming 邻接，保持每个 O_i，并与 I/C/T/Z 的自然规则交换，故 `G₀≤Sym(t)`。G₀ 在 ground Ω 上传递。

下面证明反向，不诉诸 Hamming 图 automorphism classification。

在 rank-k 输入上，每个 `q_i`（`i≤9`）都与 `(T,T)` 不同；其联合输出相等模式 `q_i(X)` 的纤维恰为 O_i。背景的联合输出都是 `(Ω,Ω)`，而 I/C/T 在非空真子集上互异。因此任何 `σ∈Sym(t)` 分别保持 `O₁,…,O₉`。

于是对每个 `i≤9`，存在 `π_i∈S₃` 使

` (σx)_i=π_i(x_i). `

写 `x=(a,z)`，其中 a 是前九个坐标。σ 的最后一坐标必形如

` (σ(a,z))_{10}=ψ_a(z),    ψ_a∈S₃. `

singleton 行的等变式强制 σ 是 Hamming 图的 automorphism。若 a、a′ 恰好一个坐标不同，则 `(a,z)` 与 `(a′,z)` 相邻；其像的前九个坐标已经恰好一个坐标不同，所以最后坐标必须相等：

` ψ_a(z)=ψ_{a′}(z). `

前九坐标的 Hamming 图连通，故 ψ_a 与 a 无关。因此 σ 的所有十个坐标都独立作符号置换，`σ∈G₀`。

综上

` Sym(t)=G₀. `

零纤维恰是 O₁，并且 G₀ 在 O₁ 上传递。其 companion rank 为 2k，与 k 不同，全部 companion 原输出都非零。

### 5.4 穷尽合法目标：不是仅试三个候选公式

固定 `A=A_{i,c}`。G₀ 中稳定 A 的元素允许：

- 在第 i 坐标固定 c，并交换剩余两个符号；
- 在其余坐标任意置换三种符号。

这个稳定子在 A 上传递，也在 Aᶜ 上传递，且不混合这两岸。故它在 ground 上恰有两个轨道，从而

` Fix((G₀)_A)={∅,A,Aᶜ,Ω}. `

稳定 Aᶜ 的群与稳定 A 的群相同。因此任何 G₀-equivariant、处处非零的函数 u，在源 A 和 Aᶜ 上的两个输出都只能是 `A,Aᶜ,Ω`。

G₀ 又传递地作用于同一 O_i 的三个成员。因此整组 `O_i∪O_iᶜ` 在 u 中只能携带一个统一的有序 code

` r_i∈{I,C,T}². `

### 5.5 任意重选都会释放一个真实 ground transposition

假设存在 u，满足

- `u(Y)≠∅` 对所有 Y；
- `u=t` 于 P 外；
- `Sym(u)=G₀`。

由 exactness，u 尤其 G₀-equivariant，所以存在上述十个 r_i。然而 `{I,C,T}²` 只有九个有序 code，故有 `i≠j` 使 `r_i=r_j`。

令 s 为交换第 i、j 坐标的真实 ground permutation。

- s 交换两组 `O_i∪O_iᶜ`、`O_j∪O_jᶜ`；它们使用相同 code，故 u 在这些行上与 s 交换。
- s 保持其余各 O_h，I/C/T 规则自然，故这些行也相容。
- P 外的 singleton Hamming-neighborhood 框架在任意坐标交换下不变。
- P 外的剩余行恒取 Ω，且 s 保持 P 和 singleton 层，故也相容。

所以 `s∈Sym(u)`。但 s 不是坐标内符号置换，故 `s∉G₀`，矛盾。

更直接地，原 `q_i≠q_j` 已保证 s 破坏原 t；无需只凭群阶推出它是 outsider。

### 5.6 这比 decoder/色表失败强在哪里

- 原群 G₀ 是 **ground-transitive** 的，不是依靠 intransitive ground blocks 的旧容量例子。
- 零纤维只有一个 source orbit，且是 off-middle rank。
- 所有原来的精确 complement 行 `t(Aᶜ)=A`、所有 rank-k identity 行、所有非背景自然 pair code 都在可修改的 P 内。
- 可修改池远大于单零轨道及其 companion：十组 source-orbit pairs 全部开放。
- 不要求 u 是 t 的 palette map，也不要求逐位保留旧值，不要求恢复 t；任意 Boolean 输出重选已经由真实点稳定子归约成九种可能。
- 新对称是真实的坐标交换，不是未经 actualization 的商颜色置换。

但 P 外冻结是实质条件。本例没有否定允许修改其他 source orbits 的重构。特别是原 rank-k/2k 背景中也有 `(T,T)` 行；如果允许新写那些行，容量和可见性分析就必须重新做。不能把本反例提升为 Q2fpf 反例，亦不能提升为“整个两层都开放仍不行”。

---

## 6. 对“原图联合重选”的明确回答

### 已证明可行的范围

1. 原 rank-k identity 通道为空：引理 A 同时搬走旧 complement 标记。
2. 原互补源对 diagonal 通道为空：引理 B 同时搬走 complement 与 identity 碰撞，进入可见 diagonal 终端。
3. 两者均允许 companion 非恒定、任意非零 payload；不需要输出 rank-k namespace 隔离。
4. 实际九点例子证明这不是旧 hsep 的同义改写，也不是无 collision 的特例。

### 已证明不可无条件推广的范围

仅在既有碰撞 source-orbit pairs 内不断扩大 mutable pool、并期待任意重选自然或非自然输出总能保持 exactness，是假的；§5 对一个完全指定的大 mutable pool 排除了**所有**候选 u。

### 尚未证明或否定

- 对任意原 exact witness，总能在同 carrier **全域重新选择**一个 exact nowhere-zero witness。
- 对任意 off-middle 单零层 t，若开放该层及其整个互补层，是否总可 exact 修复。
- ND 或 NI 都不成立时，能否由原图的跨-source 有向图强制得到安全路径、可见终端或一种非解码的稳定子保持重选。
- 若路径进入饱和闭环，能否通过额外 ranks、非自然稳定子固定目标或全图关联结构绕开它。
- middle-rank 互补源重叠 `k=n-k`；两条正引理都依赖两层分离，不覆盖这个情形。

**下一步若继续主攻一般结论，必须新增一种可明确核验的资源：池外 source rows、额外自然目标、或一个直接证明稳定子不增大的全域联合重选机制。不能再将“路径有限”当成“路径必有空出口”。**

---

## 7. 核验与文件记录

- 实际读取了 `ComplementPayloadExchange.lean` 的定义与定理假设；并读取两份指定 SZC 反例。
- 两份旧 Markdown 被 `read_file` 判为 binary，改用只读 Python 在忽略 NUL 的情况下解码阅读；未修改它们。
- 正引理给出所有分支、最终可见分类和逐支逆映射；负例给出实际全域 t、完整 Sym(t) 证明、实际源稳定子及 outsider。
- 所有新结论的依据是上文纸面证明；没有声称 Lean kernel replay 或独立 verifier 已通过。
- 本轮项目产物为本报告；未修改 production 或既有 Lean 文件。
