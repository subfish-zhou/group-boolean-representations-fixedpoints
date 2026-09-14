# 同一 cube 边集的指定坐标群去色：原始文献审计

状态：completed（有界原文核查完成；一般去色命题未由本次来源解决）。

## 结论先行

**本次未获得能将任意 Γ-exact 四色边表重选成同 E 单张 Γ-exact 二色边表的原始定理，也未取得本精确 E 模型的一般反例。** 找到一个可直接接入的、范围明确的正向来源：**G 在原 Ω 上已经是 relation group 时，存在所需二色边表**。Dalla Volta–Siemons 给出这项资格的若干同原作用充分条件，包括 Basic Lemma 3.1(i) 的所有指定子群，以及 Theorem 4.2 的 primitive 类。其资格不能由现有四色前提自动替换。

本次新核的 cube 边二色论文确实使用无向同宿主边集，但输出完整群为平凡群；相邻层/线图论文确实识别了与本 E 各层贴合的坐标作用，但仅计算未着色宿主群；HPR 的值集独立性确实只给共同稳定子/闭包。均不能冒充一般指定子群去色。

**不将这条更强的二色中间路线追加为原安全题必经接口；未找到适用文献不表示不存在定理，更不称学界开放。**

## 1. 冻结合同与范围纪律

- 原坐标集合 Ω 有限非空，Γ=Sym(Ω)，E={(A,i):A⊆Ω，i∉A}，σ(A,i)=(σA,σi)。环境不是 Sym(E)，不是允许平移的全 Aut(Q_n)。
- 输入 c_f(A,i)=(1_{i∈f(A)},1_{i∈f(A∪{i})}) 为单张四色表，颜色逐个固定，完整 StabΓ(c_f)=G 已给；不退化为“仅有多个对象的共同群”。
- 目标 b:E→{0,1} 可以完全重选，不限统一并色，不要求恢复 c_f。仍须完整 StabΓ(b)=字面 G。
- 允许孤立顶点；不要求定向、无汇点、强连通或 Hamilton 标记。既有 T 固定与 Q 零行填 Ω 的后端已付，不重复寻找无孤立点生产定理。
- R_FIXED_SOURCE_MARKER 输入里的 R 在本合同对应 T 翻输入位；不是规范坍缩。
- 仅原件、原站索引和原文合同核验。没有运行数学计算、数值、群/候选枚举、Lean/CAS；没有外部推理服务、联系作者、agent_send 或再委派。脚本仅网络获取、文本/原字节处理、PDF抽取与页图生成、哈希与清单。

首次三份输入均 strict UTF-8、NUL=0：

| 输入 | SHA256 |
|---|---|
| `../UNDIRECTED_EDGE_COLOUR_SOURCE_CONTRACT.md` | `25057d90c9b29187160ceb2d767940d49bfde0341e190da14087078807b32dd1` |
| `/home/azureuser/q2fpf-next/fpf-original-only-after-30eb7c8e/STATEMENT.md` | `ef2c581a0275f423aea6742808b85263589946d299b1111d2bc396c53a9194fe` |
| `/home/azureuser/q2fpf-next/fpf-full-poset-positive-exact-count/R_FIXED_SOURCE_MARKER_VERIFIED_FACTS.md` | `6e03e6e673b0aa4760a2be607252946f86e1cab6dc5b94489457c24a030bbc69` |

最后重新读取比对见 `VERIFICATION.json`。所有本次写入均在此目录，不改旧库。

## 2. 可接入正向来源：原 Ω 上的 relation groups

**来源**：F. Dalla Volta, J. Siemons, *Orbit equivalence and permutation groups defined by unordered relations*, J. Algebraic Combinatorics 35 (2012), 547–564，DOI <https://doi.org/10.1007/s10801-011-0313-5>。作者扩展版本：*On Orbit Equivalence and Permutation groups defined by unordered relations*, <https://arxiv.org/abs/1010.3536v1>，2010-10-18。

**原件**：`dvs2012-journal.pdf` 为只读复制旧原件库的18页期刊PDF；`dvs2010v1.pdf` 为本次原站下载的16页作者版本；`dvs2010v1-source.tar` 实际是 gzip 压缩单一 TeX（不是tar），原字节保留，解压在 `dvs-source/source.tex`。两版本不混用页码；下列主编号和印页采用期刊。

### 2.1 原文的实际模型

期刊 §2.3，pp550–551，`dvs2012-journal.txt:190–215`：R⊆P(Ω)，G(R) 是**原 Ω 上所有保持单一子集族 R 的坐标置换**。这是单一无色超图的完整群，不是仅抽象同构实现，不是颜色可置换的分割群。Lemma 2.3 用异集合大小分离关系，并非一般允许颜色合并。

### 2.2 本合同的明确应用及全部坐标群核验

这是对原文模型的直接接口核验，**不是将一个 cube 定理归给作者**。若 R⊆P(Ω) 且 StabΓ(R)=G，定义

> b(A,i)=1_R(A)，其中 i∉A。

逐个 σ∈Γ 核验：

1. 若 σ∈StabΓ(R)，则 b(σA,σi)=1_R(σA)=1_R(A)=b(A,i)，故 σ∈StabΓ(b)。
2. 若 σ∈StabΓ(b)，对任意 A≠Ω 取 i∉A。σi∉σA，因而 1_R(σA)=b(σA,σi)=b(A,i)=1_R(A)。
3. 唯一没有此类边地址的 A=Ω 本身被每个 σ∈Γ 固定；其 R 成员位无论为何都不增减稳定子。

因此 **StabΓ(b)=StabΓ(R)=G**，在全部 Γ 内双向成立，没有仅正规化子内结论。用的是原 E 的单张二色表，不新增坐标、不换 Ω，也不要求全 Aut(Q_n) 内稳定子相同；允许孤立点。原四色表可全部弃换。

按输入已验证后端，把 b 写成端点两位相同的 t，得到 Tt=t 且 SymΓ(t)=G，再用 Q 填零得到所需安全表并保全 G。本次不重新证明后端。

### 2.3 原文实际给出的资格范围

**A. 完整短证核读：Basic Lemma 3.1(i)**，pp552–553，`dvs2012-journal.txt:297–319`，作者 TeX `309–318`。

假设 H≤Sym(Ω) 已满足 H=G(R)，并有 H-regular set w（即 H 内 w 的集合稳定子为1），且 |w|∉ar(R)。**任意指定 G≤H** 都是原 Ω 上 relation group。原文实际输出 R∪w^G：

- G 保持两部分；
- 异秩性迫使任意保持并集的置换分别保持 R 和 w^G，因而落入 H∩Stab(w^G)；
- 若 h 在此交内，取 g∈G 使 w^h=w^g，regular 性给 hg^{-1}=1，从而 h=g∈G。

短证（i）已完整读核，所用 Lemma 2.3 也已核读，不依赖本次运行任何枚举。假设不能省：distinguishing/regular set 的存在本身并不自动给一个同 Ω 的 H=G(R)，更不能省异秩条件。Lemma 3.1(ii) 及其证明已读取，但涉及集合传递性依赖，不列为本次完全自足短证消费件。

**B. 有分类依赖的范围：Theorem 4.2 / Corollary 4.3**，p555，`dvs2012-journal.txt:386–448`。

Theorem 4.2 假设 H 在原 Ω 上 primitive 且不包含 Alt(Ω)；其结论为 H 是 relation group 当且仅当不在该文列表 L=L_ST∪L_OE 中（列表在pp554–555，例外次数至10）。因此例如原作用 primitive、不含 Alt(Ω)、|Ω|≥11 的类可接上上述 b 接口。此处没有声称输入四色存在就保证“在 P(Ω) 上 orbit closed”，更没有声称所有 actual G 都 primitive。

Corollary 4.3 陈述为 primitive 群的 orbit-closed 与 relation-group 等价。它不是任意 E-闭包命题。期刊p555明确说明依赖 Seress regular-set 分类与 GAP primitive 库约58个子群，期刊详列degree16，页脚指向 arXiv:1010.3536；作者TeX `391–479` 为扩展分支记录。本次只核读依赖范围，未运行 GAP 或逐一独立验证分类分支。

**原文文字哨兵**：p556 的 Corollary 4.3 证明中实际印有“we see that H is not a relation group”，与前面的正向陈述/调用方向不一致；`dvs2012-journal.txt:467–472`、作者TeX `388` 和 `dvs-journal-pdfpage-10.png` 均可见。这里保留原文，不以默改后文本假称完整证明通过。正向范围使用明确的 Theorem 4.2 陈述，并保留其分类依赖。

### 2.4 不把旁例当本 E 反例

期刊p552 Comments 2，`dvs2012-journal.txt:266–273`，确给自然四点 Klein 群在 **P(Ω) 的单关系表示** 中“orbit closed 但非 relation group”的旁例。已核原页。它只警告闭包到单关系不能泛化；这里没有据此声称该群在 **E** 上不存在二色表，也没有把 relation-group 资格说成二色E表示的必要条件。

## 3. 真正的无向 cube 边二色源：仍仅刚性

**来源**：A. Gorzkowska, M. H. Shekarriz, *The Cost of Edge-distinguishing of the Cartesian Product of Connected Graphs*, <https://arxiv.org/abs/1910.12101v1>，2019-10-26；原站版本页只有v1。`gs2019v1.pdf` 15页。

- 定义：`gs2019v1.txt:47–76`，distinguishing 指保持着色的自同构只有恒等。环境为宿主图完整 Aut，而非指定非平凡子群保留。
- Theorem 5.11，p12，`gs2019v1.txt:538–553`，给 n≥5 的 cube 红蓝边着色及成本上界。这里不把成本公式用作本题计算。
- 其整个短证已读取并 `gs-p12.png` 图核：从一个特定 distinguishing 顶点集出发，给各点两条关联边着红，其他边蓝；由原集合的刚性，保色 φ 最后满足 **φ=id**。它调用 Boutin 文献 [5] 的具体集合与距离性质，本次未取得并复核该外部证明，故不标“完整独立证明”。

**合同判定**：输出确是一张同宿主 cube 边集二色表；选红边子图允许孤立顶点，未要求定向。所以本次排除它**不是**因为孤立点或定向。精确缺项是任意指定非平凡 G 的保持；它没有同时提供 G-不变的关联边选择与完整残余群恰G。平凡完整群的结论限制到坐标 Γ 仍平凡，不能变成任意指定 G。没有继续机械复读旧GK强连通定向论文。

## 4. 最贴合 E 各层的原文：宿主识别不等于去色

**来源**：S. Morteza Mirafzal, *Cayley properties of the line graphs induced by consecutive layers of the hypercube*, <https://arxiv.org/abs/1711.02701v4>，2019-04-25。主消费件 `mirafzal2019v4.pdf` 19页；另保留最初下载的v2旧版。

版本纪律：文件 `mirafzal2019v2.pdf` 的文件名年份不准确，其页眉实为 arXiv:1711.02701v2，2018-09-18，17页。核原站后重取最新v4；任何此节结论均绑定v4，不用v2代替最新版本。

- 原模型 B(n,k) 是 Boolean cube 的相邻两层子图；Theorem 3.10，p7，`mirafzal2019v4.txt:306–380`，计算未着色图的全部自同构群：非中间情形是坐标置换，中间情形另有补集 involution。已读陈述、全部该定理证明，并图核p7。其证明调用 Johnson 图自同构群和本地引理，未独立复核这些外部依赖。
- p9，`mirafzal2019v4.txt:382–407`，线图顶点确为 `{A,A∪{i}}`，也就是本 E 的定秩层。这不是任意抽象换载体类比：原文给出自然坐标诱导作用。
- Theorem 3.12，p10，`mirafzal2019v4.txt:459–465`，据3.10与线图自同构转移计算整张未着色线图的群；n≥4、1≤k<n/2，非中间层为 Sym([n])，中间层增补集因子。原文的3.11转移引自参考书；本次不独立验证一般线图定理。

**合同判定**：贴合的是 **E的层与作用识别**，不是四到二色重选。原文没有以“给定层着色完整群G”为输入、也没有给出保留指定 G 的二色顶点/边集合。整张相邻层边集对所有坐标置换不变，不能仅凭此结果读取任意指定子群。中间层补集与整个cube平移都不能混入原Γ；即使只取正确Γ，去色结论仍未提供。关键判定来自原文承重定理，不以索引摘要当证明。

## 5. HPR：原文确实只给闭包，不给单对象压缩

**来源**：E. K. Horváth, R. Pöschel, S. Reichard, *Invariance groups of functions and related Galois connections*, Beiträge zur Algebra und Geometrie 62 (2021), 495–512，DOI <https://doi.org/10.1007/s13366-020-00525-4>。原件 `hpr2021.pdf` 为只读复制旧库完整期刊PDF，18页。

Theorem 3.5，pp500–501，`hpr2021.txt:299–332`，给闭群的分割类稳定子交。Proposition 3.7，p501，`hpr2021.txt:360–374`，给 |K|≥2 时 K 不影响 Galois closure。完整短证直接定义各值类指标 f_k，并使用 **σ⊢f ⇔ ∀k σ⊢f_k**。原页 `hpr-p501.png` 明确保留 G 上横线，消除文本抽取丢横线的风险。

把 B 换成正确 E 可套其一般群作用框架；然而获得的是指标函数族的共同稳定子，**没有某一张二色函数的存在量词**。输入既有单张四色 exact 见证，不能把HPR输出误说成更强的新生产者。原文闭包独立≠本题完整群不变的单对象去色。

## 6. 四层证据分报

| 来源 | 全文获得 | 关键段实际读取 | 完整短证 / 依赖核验范围 | 原页图核验 |
|---|---|---|---|---|
| DVS | 期刊PDF、arXiv PDF、作者TeX | 定义、2.3、3.1、4.2/4.3、依赖说明及旁例 | 3.1(i)与本合同R→b双向接口完整核验；primitive分类未逐案/外部依赖独审 | pp552、553、555、556 |
| GS | arXiv v1 PDF | 定义；5.9–5.11及短证 | 5.11局部短证全读；Boutin特定集合与距离依赖未重证 | p12 |
| Mirafzal | v2、v4 PDF | v4的3.10全证、线图定义、3.11/3.12 | 作用识别及依赖已核；Johnson图和一般线图外部结果未独审 | v4 p7 |
| HPR | 期刊PDF | 3.5–3.7 | 3.7完整短证及其共同群量词已核；非全论文验证 | p501 |

`source-locations.json` 将每个行域绑定具体提取文件与该文件哈希；页图也绑定源PDF、页号与哈希。全文拥有不等于全文证明已读。

## 7. 检索及阻碍

原站检索覆盖 `hypercube automorphism coloring`、`hypercube subgraph automorphism`、`Boolean lattice flags group`、`relative distinguishing subgroup`、`prescribed symmetry subgroups coloring` 和 unordered relation/group 方向，保存原HTML及抽取文本。检索发现的edge-decomposition/fundamental-set条目只作索引候选，未取得承重全文，不对其作定理级排除或应用。

Google返回反爬/JavaScript页；DuckDuckGo返回挑战页；Bing虽HTTP200，但结果明显退化到hypercube百科条目，不能作为没有数学文献的证据。转用arXiv原站获得上述原件。Crossref一次后续请求429，留下空响应文件；这不是有效JSON或全文。详见 `SEARCH_LEDGER.md`、`fetch-ledger.jsonl`。

没有把HTTP200、`.pdf`或文件名年份当成功标准：所有消费PDF检查 `%PDF-` 魔数、pdfinfo页数、正文标题/版本及SHA256。旧原件库只读复用，原TeX中的注释草稿不当已刊证明。

## 8. 最终可交付边界

- **已付**：relation-group资格下的同 E 二色 Γ-exact 桥；Basic Lemma 3.1(i) 可提供该资格，全部前提保留；primitive类可按已定位原定理及其依赖有条件引用。
- **未付**：从任意给定四色 exact G 自动获得上述资格，或直接取得本 E 上任意G的二色表示。没有转称“还需无孤立点/无汇点”。
- **未声称**：一般去色不可能、原安全题失败、学界开放、全原论文/分类独立验证、外部来源没有未发现的新结论。

文件完整性与输入未变见 `SHA256SUMS`、`VERIFICATION.json`、`VERIFICATION.md`。本目录是唯一写入位置；不修改skill或旧资料库。
