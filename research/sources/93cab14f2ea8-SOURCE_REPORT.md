# 同载体 Boolean 自映射：无不动点与完整坐标对称群的原始文献核查

## 结论（本次核查的实际产出）

**本次实际获得、定位并核读的原文中，没有一条可据以推出题设的一般结论，也没有获得原题反例。** 这只是本次有界检索的证据结论，**不是“学界开放”或“不存在该定理”的判断**。

最接近的来源分成三个互不替代的方向：

1. Bridoux–Picard Marchetto–Richard 的异步图论文，确实处理向量 Boolean 自映射，Lemma 1 的证明还保留具体超立方体等距映射；可支付“自映射与异步出边记录之间的作用模型对接”。但吸引子改造定理使用任意配置双射共轭，且保留不动点个数，不是保持实际坐标群的不动点删除。
2. Gadouleau 的 strict instability 论文，确实研究无函数不动点以及 **exact interaction graph**。但 exact 的对象是依赖有向图，不是完整坐标对称群；其最直接的 loop-full 最大不稳定度结果还要求字母表 q≥3，不能用于 Boolean q=2。
3. 网络 reduction 与 SDS cycle-equivalence 结果分别保留不动点个数、保留周期结构；前者删除坐标，后者不控制整个自映射的完整坐标群。均不是所需修补定理。

额外发现一个原源边界：Gadouleau 2019 正式版 §4.2 的“任意非无环 D 存在无不动点 exact-interaction-graph 系统”构造指向参考文献 **[2] J. Aracena and L. Salinas, Private communication**。本次未获得该构造原文，且不联系作者；因此不将它包装为本次已核原始证明。

## 1. 精确问题及验收口径

已读输入：`/home/azureuser/q2fpf-next/fpf-original-only-after-30eb7c8e/STATEMENT.md`。文件读取工具误标为 binary 后，用 UTF-8 文本解码实际读取；未修改该文件。

Ω 有限非空，Γ=Sym(Ω)，G≤Γ 是非平凡实际置换子群。已有

`f:P(Ω)→P(Ω), SymΓ(f)={σ: f(σA)=σf(A) 对全部 A}=G`。

需要同一 Ω 上另选逐行非空 h，且 `SymΓ(h)=G`；等价另选无函数不动点 `u(A)=h(A)△A`，完整坐标群仍字面等于 G。

审查不接受以下替代：标量 Boolean 函数的值不变群；某个抽象同构群；任意配置置换群；只保持 interaction graph 的图群；增加/删除坐标或改变字母表；仅保持或改变周期/吸引子。原 f 已提供 exact 旗关系，本报告没有把“多关系合成单关系”误列为题设欠缺；真正新增要求是命中每个源行。

## 2. 检索范围与限制

执行渠道：Crossref API、OpenAlex API（均仅索引定位）、arXiv API/PDF/source、Adrien Richard 作者主页及其文献链接。尝试 Google/Bing 与 Macauley 作者主页、Springer 原文端点。

主要检索词（保留引号者为实际带短语查询）：

- `Boolean networks symmetries automorphism group`；`finite dynamical systems automorphism groups fixed points`；`Boolean networks fixed point free symmetry`。
- Crossref title：`symmetries Boolean networks`、`automorphism finite dynamical systems`、`symmetry Boolean network`、`automorphisms Boolean networks`、`fixed point free Boolean networks`。
- OpenAlex：`"Boolean networks" "automorphism"`、`"Boolean networks" "isomorphism"`、`"automata networks" "symmetry"`、`"finite dynamical systems" "symmetries"`、`"Boolean" "coordinate permutations"`、`"Boolean networks" "fixed-point-free"`。
- 进一步：`"Boolean networks" "symmetry group"`、`"finite dynamical systems" "automorphism group"`、`"Boolean dynamical systems" "groups"`、`"fixed point" "symmetry preserving" Boolean`。
- arXiv：`all:"boolean networks" AND all:symmetry`；`all:"finite dynamical systems" AND all:automorphism`；`all:"Boolean networks" AND (all:symmetries OR all:automorphism OR all:equivariant)`；`all:"fixed point free" AND all:representation`；`ti:"Cycle equivalence"`。
- 取得候选后按精确题名查询 DOI，并循作者主页追踪 reduction 原文。

这不是所有数据库、语种、同义词或引文网络的穷尽检索。若索引无结果、结果偏离，不据此作数学排除。本次不重审已知 HPR 标量闭包文献及 Dalla Volta–Siemons 本原分类。

技术障碍：Google 返回 sorry；Bing 结果主要退化到 Boolean 入门页面；Crossref/OpenAlex 部分请求 429，精确 DOI 查询部分重试成功；旧 Clemson 作者网址证书验证失败，单次 `curl -k` 后只得到院系主页重定向，另一候选主机 DNS 失败；Springer 下载端点返回 HTML 而非论文 PDF。`bs4` 不存在，改用标准库提取链接/文本，没有安装依赖。初始 execute_code 包装还出现 helper 作用域和长单行截断问题，改由 terminal 标准库读取已下载 JSON，原始检索响应保留。

没有执行数值、群/源/候选枚举、计算搜索、CAS、Lean、外部推理服务、agent_send 或嵌套委派。文献作者所做的实验也没有重跑或作为原题证书。

## 3. 实际获得的全文及原始地址

|编号|文献及稳定标识|本次原始下载 URL / 本地全文|
|---|---|---|
|A|F. Bridoux, A. Picard Marchetto, A. Richard, *Asynchronous dynamics of isomorphic Boolean networks*, Theoretical Computer Science 1072 (2026), 115858. DOI `10.1016/j.tcs.2026.115858`；作者稿 arXiv:2402.03092v2|`https://arxiv.org/pdf/2402.03092` → `asynchronous-isomorphic.pdf`；`https://arxiv.org/src/2402.03092v2` → `asynchronous-isomorphic-source.response`（gzip tar），TeX 已安全抽取到 `asynchronous-tex/`|
|B|M. Gadouleau, *On the stability and instability of finite dynamical systems with prescribed interaction graphs*, EJC 26(3) (2019), #P3.32. DOI `10.37236/7296`|正式全文 `https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i3p32/pdf` → `stability-instability-journal.response`（实际为 PDF）；另 `https://arxiv.org/pdf/1709.02171` → `stability-instability.pdf`；`https://arxiv.org/src/1709.02171v1` → `stability-instability-source.response`，解压单 TeX 为 `stability-instability.tex`|
|C|M. Macauley, H. S. Mortveit, *Cycle equivalence of graph dynamical systems*, Nonlinearity 22 (2009), 421–436. DOI `10.1088/0951-7715/22/2/010`；arXiv:0802.4412v1|`https://arxiv.org/pdf/0802.4412` → `cycle-equivalence-gds.pdf`|
|D|M. Gadouleau, A. Richard, E. Fanchon, *Reduction and Fixed Points of Boolean Networks and Linear Network Coding Solvability*, IEEE TIT 62(5) (2016), 2504–2519. DOI `10.1109/TIT.2016.2544344`；arXiv:1412.5310v1|`https://arxiv.org/pdf/1412.5310` → `reduction-fixed-points.pdf`|
|E|S. Hossein, M. D. Reichl, K. E. Bassler, *Symmetry in Critical Random Boolean Network Dynamics*, Physical Review E 89 (2014), 042808. DOI `10.1103/PhysRevE.89.042808`；arXiv:1403.3651v1|`https://arxiv.org/pdf/1403.3651` → `symmetry-critical.pdf`|

作者入口：`https://www.i3s.unice.fr/~richard/`（本地 `richard-index.html`）。该页确认 A 的期刊卷及文章号，并给出 D 的 arXiv 链接。Crossref 元数据只用作书目信息，定理内容以所列全文为准。

所有 PDF 均有 `pdftotext -layout` 对应 `.txt`。下文页码是**此次所获版本的印刷页码**，不把预印本编号冒充正式版编号。A 的作者 TeX 首选路径成功；B 已核正式版，明确与作者稿编号不同。

### 全文及源包 SHA-256

```text
d91c5c64201d0ed1d97ccb78c5499b1c51ed2f23c261fb758cb4bf48e9191638  asynchronous-isomorphic.pdf
1044a2a95fecedb4074ce0bbad629923c5b1de0698ce975260d4662005b107c4  asynchronous-isomorphic-source.response
df4d6949b094bc47002d654eb215479f5ff5917665360a9d9d8919829ff2c936  stability-instability-journal.response
8ecfda49c5012eae53da27b0df14e47e5cb0d164f2e57300623fca920c69525b  stability-instability.pdf
ace5c94f5cd6b422d1cc1351b976c2669101eb02cd3d74538eae35edae726e09  stability-instability-source.response
7f2363f9ba59fbca84a05b34acac79eab9d3d7b471d1a736b3a134046799a610  cycle-equivalence-gds.pdf
180f1807a5cdf402123e39fc54ace7ddc8ae4573e507404d9268ece7ca844bea  reduction-fixed-points.pdf
bc894367e4e916ec634872a66363985be8217032c19b9384d81817e7661d2465  symmetry-critical.pdf
```

`SHA256SUMS` 另涵盖下载证据、提取文本与 TeX；不使用 hash 代替内容核验。

## 4. 精确模型表

|来源|对象与载体|实际作用/保持对象|是否任意 Boolean 向量自映射|原题缺项|
|---|---|---|---|---|
|A|f:{0,1}^n→{0,1}^n；同步图 S(f)、异步图 A(f)，均以配置为顶点|主定理的 f∼h 是 S(f) 与 S(h) 在全部配置双射下同构；Lemma 1 限制为超立方体等距映射（坐标置换加固定 XOR）|是|未要求共轭位于原 Γ 或控制 Γ 中实际群；同构不删固定点|
|B|f:[q]^n→[q]^n；D 的顶点是坐标|F[D,q] 是 essential-dependency 图字面等于 D；不稳定度 i(f)=min_x d_H(x,f(x))|q=2 是，但某些结论 q≥3 或 q→∞|D exact 不等于 SymΓ(f) exact；不在所有 G 等变表中优化|
|C|有限无向基图 Y、局部坐标更新 F_v、更新字 w，SDS map 是这些更新的顺序复合|坐标群作用见式(2.3)；Aut(Y)-invariant 是局部函数族条件；cycle-equivalence 是周期点集上的双射共轭|只研究给定局部族/更新顺序框架|改变更新次序，只得周期等价；不动点作为长度一周期被保留；没有指定自映射完整群|
|D|coding function f:A^V→A^V；无自环顶点/无环坐标子集消元|删去坐标后得到 A^(V\I) 上的 reduced function|包含 Boolean|载体改变；保持而非删除固定点；无完整坐标群结论|
|E|随机 Boolean 网络中局部标量函数 f_i:{0,1}^K→{0,1} 的类型及频率|群在局部函数集合上按 canalization 分类作用，包括旋转、输出反转、pruning|网络背景是向量模型，但所分析的群不是给定网络的坐标交换子群|作用对象错误；没有 prescribed exact coordinate group 或 FPF 编译结论|

## 5. 逐篇已核位置、精确结果与适用边界

### A. 最相关的作用模型桥，但没有不动点删除

**已核原文：** pp.1–5 的定义和 Lemma 1 全证明；pp.2–3 的 Theorems 3、5；pp.13–15 的 Theorem 7 及其构造使用处；p.15 的 Theorem 8；pp.27–28 的 Theorem 9 及共轭构造。文本定位：`asynchronous-isomorphic.txt` L139–240、L731–855、L1476–1548。另核作者 TeX `asynchronous-tex/2025-12-31_asynchronous_graphs_of_iso_BNs_R1.tex` 的 `lem:isometry`（约 L310–326）以及 derangement / 共轭约束所在段。

- **Lemma 1（pp.4–5）：** 对 f,h∈F(n)，若 A(f) 与 A(h) isometric，则 f∼h。这里 isometry 是 Q_n 的图自同构。证明先由异步出邻居恢复
  `f(x)=x+Σ_{y∈A_f(x)}(x+y)`（加法 mod 2），再写 `π(x)=σ(x)+a`，得到具体等式 `π(f(x))=h(π(x))`。
  **可付：** 对具体坐标置换（a=0），原文证明直接给出该置换与自映射对易的检验桥；原文定义也明确 f 的固定点恰为 A(f) 的出度零顶点。故“逐行命中”确实可在异步出边语言中表达。
  **不能付：** 该 lemma 是恢复/识别原有对象，不是向零出度行加边且保持 exact Γ-stabilizer 的存在定理。
- **Theorem 3（p.2）：** 若 f 有固定点，存在 h∼f，使 A(h) 恰有 fp(f) 个吸引子；若 f 无固定点，存在 h∼f，使 A(h) 有唯一吸引子且其大小≤4。
  **边界：** 无固定点是第二分支的假设，而不是对任意 f 的结论。§5.1 开头明确 `fp(f)=fp(h)`。§5.1 构造 `h=π f π⁻¹` 用的是 `{0,1}^n` 上按拓扑序/权重安排的任意置换；没有“同一实际 G”约束。这里只核陈述及该适用性门槛，不将整篇吸引子构造宣称为已独立重证。
- **Theorem 5（p.3；加强版 Theorem 9，pp.27–28）：** 若 f 是 derangement，即配置集上的无固定点**置换**，则存在 h∼f 使 A(h) 强连通；加强版给出任意 x,y 间长度≤d(x,y)+4 的路径。
  **证明关键：** 对同步周期图作 balanced H4-colouring，再用任意配置置换 π 把色类放到由前两位确定的四个柱中（p.27）。**既预设 FPF，又预设 f 可逆，而且不控制 Γ 中的完整群。** 不能把“任意 f 已 exact”换成这个假设。

### B. 真正 FPF 目标，但 exact 的是依赖图

**已核正式版：** pp.3–5 定义、Lemma 1 和 Corollary 2；p.6 Proposition 3 全证明；pp.7–8 Boolean stability 陈述；pp.17–18 FPF 定义、Proposition 20 附近来源归属及等价性文字；p.21 参考文献 [2]。相应文本 L108–220、L241–342、L772–840、L1057–1078。作者稿仅作版本/源 TeX 辅助。

- **Proposition 3（正式版 p.6；作者稿 Proposition 3.1）：** 对任意 loopless 有向图 D，令 D° 为每个顶点补自环的图，S 为 D 的 source 集，σ(D) 为文中闭入邻域两两不交选择参数，则：
  1. `s[D°,q]=n−σ(D)`，条件 q≥n−|S|（全篇同时 q≥2）；
  2. `i[D°,q]=n`，条件 q≥3。
  **证明关键：** 第二项在源点令 f_s(x)=x_s+1，其他点令 f_v(x)=x_v+1+1{其闭入邻域全零}，所有运算 mod q，因此每坐标均变化且 essential-dependency 图恰为 D°。
  **边界：** q≥3 排除了 Boolean，且 D° 不是一个给定实际坐标群；原文没有从已有 f 的完整群恢复相同群的结论。第一项是 stability 的结果，不应误读成 instability。
- **Theorem 5（正式版 p.8；作者稿 Theorem 3.3）：** 对任意 loopless D，`s[D°,2]≥n/2`。它控制每状态正确/不变坐标数的最低保证，不断言“每状态至少有一个改变坐标”，更不保证 exact 坐标群；因此不能用来支付原题 FPF 条件。
- **§4.2 来源防火墙（正式版 pp.17–18）：** 原文确实写出非无环 D 存在 F[D,q] 中 FPF 函数，并写出“D 无环 ⇔ 每个 F[D,q] 函数至少一个固定点 ⇔ 每个至多一个固定点”的文字。但 existence 构造归于 [2]，而 [2] 是 **Private communication**，不是本次可核的发表原始证明。不将此陈述升级为“本次已验构造”。即便未来取得，它仍只有依赖图约束，没有 prescribed coordinate-symmetry 约束。

### C. 周期等价不是 exact 对称保持

**已核作者稿：** pp.2–7 的模型、Definition 2.1、式(2.3)/(2.10)、Definition 3.1、Theorem 3.3 全证明及 Proposition 3.5。文本 L76–196、L230–279。

- **Theorem 3.3（p.6）：** 对任何更新字 w，给定同一局部函数族 F_Y，SDS maps `[F_Y,w]` 与循环平移更新顺序得到的 `[F_Y,σ^s(w)]` cycle equivalent。K 为任意有限状态集。
  **证明关键：** 局部更新在两个周期点集间给出交换图；绕完循环所得有限集合大小不等式全部取等，局部更新的限制于是为双射。
- **Proposition 3.5（p.7）：** K=F₂ 时，反转更新字也得到 cycle-equivalent SDS maps。
  **边界：** Definition 3.1 的结论只在周期点集上共轭。长度一周期属于被保留数据，因此不是删除固定点。完整状态空间上的实际坐标群不在结论中。基图 Aut(Y) 对局部函数族的协变条件（p.3）也不能替代某一顺序复合自映射的 `SymΓ=G`。

**另一个近题名但全文未获：** 同两作者 *Cycle Equivalence of Finite Dynamical Systems Containing Symmetries*，DOI `10.1007/978-3-319-18812-6_6`（2015）。已得 Crossref/OpenAlex 元数据；Springer 下载只得 HTML，作者主页尝试失败。它与本节 2009 论文**不是同一篇**。本报告不为 2015 篇指定定理编号，不引用其摘要作证明，也不把 2009 篇的定理自动归给它。

### D. Reduction 删除变量，不删除固定点

**已核作者稿：** pp.6–7 Definition 1/2、Theorem 1 全证明；p.15 Proposition 7 全证明及其说明。文本 L206–290、L659–690。

- **Theorem 1（p.6）：** I 是 G(f) 的无环坐标子集时，I 的任意排列都是 reduction sequence，逐个消元得到同一个 `f^(−I):A^(V\I)→A^(V\I)`。
  **证明关键：** 先证无互相依赖方向阻碍的两顶点可交换消元，再按无环支撑处理一般顺序。
- **Proposition 7（p.15，注明 See [33]，本文给出简短证明）：** f 与任一 reduced form h 有相同数量固定点；零维系统按唯一固定点计。证明对单个无自环坐标 v 使用 `x_v=f_v(x_−v)`，将原固定点方程与消元后的固定点方程一一对应。
  **可付：** 消元语义及固定点对应。
  **不能付：** 非平凡消元改变 Ω；固定点数保持，不会把有固定点系统变成 FPF；原文也未给完整坐标群保持。没有把“删除无自环顶点”和“删除函数固定点”混为一谈。

### E. “Symmetry in Boolean networks”的关键词假近邻

**已核：** pp.1–3 网络与局部函数频率模型、pp.7–8 canalization preserving group 和 Fig.8 相邻正文；文本 L65–180、L494–568。

该文 §IV 的群作用于同输入数的**局部 Boolean 函数集合**，按 canalization 参数分类，讨论的生成操作包括几何旋转、输出 0/1 反转及 pruning；p.8 还明确相同函数类型轨道并不唯一决定群。不是固定网络的 Ω 坐标置换与向量自映射对易群。此处只给原文模型排除，不把模拟/函数类型分类当作本题定理；没有执行其数值实验。

## 6. 本次能付与不能付的最终清单

|要求|本次证据状态|
|---|---|
|向量 Boolean 自映射以及同步/异步图作用准确对接|**已付模型桥**：A 的定义与 Lemma 1 具体证明|
|无固定点等价每个异步源有至少一条出边|**已核原文定义事实**：A p.2、pp.3–4|
|在指定依赖图约束下研究 FPF|**已获原文，但不同问题**：B；部分 q≥3，另一般 existence 原构造不可得|
|移除固定点而不改变固定点数/周期结构|不是这些结果的结论；A/C/D 的保持量恰阻止这种解释|
|同一 Ω、同一 Boolean 字母表、所有实际 G、任意已有 exact f → FPF exact u|**未由所核文献支付**|
|真正反例，证明所有逐行非空 G 等变表都有额外坐标对称|**未获得**|

需要的剩余文献结论必须明确控制：同一配置立方体上的新表、所有源的至少一次改变，以及在固定嵌入 Γ=Sym(Ω) 中完整交换子群恰为给定 G。此报告没有把保持图同构型、抽象群同构、G 等变性下界、或任意配置共轭，替代该三项联合要求。
