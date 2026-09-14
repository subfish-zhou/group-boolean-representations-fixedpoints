# 定向原文核查：固定超立方体、指定完整坐标子群、无汇点重选

**状态：completed — 本次有界检索未取得适用于一般非平凡 actual G 的生产定理。**

已取得三篇原论文 PDF 及全文提取文本。最接近无汇点条件的是 Gorzkowska–Kwaśny 的 **Lemma 14**：它确实同时给出强连通与完整刚性，但完整群是 `{id}`，不是可指定的非平凡 G。其 **Theorem 11** 允许某个非平凡自同构存活，却既不指定完整群，也不保证无汇点。两者不能拼成用户要求的结论。

本报告不重证已付的图模型、不提出数学枚举，不将 orientation 作为原题必要条件，也不把检索未命中推断为开放性或不可能性。最终图允许重新选择全部弧，00/01/10/11 均合法；保留这项自由不变。

## 1. 原文中真正邻近的结论及精确缺项

以下为避免同名，将论文中用 G 表示的无向图写作 X；用户的 G 始终是实际坐标子群。

### A. Gorzkowska–Kwaśny：强连通刚性、方向编码、单个对称存活

Aleksandra Gorzkowska, Jakub Kwaśny, *Arc-distinguishing of orientations of graphs*, **arXiv:2402.16169v2, 10 Sep 2026**。

稳定版本：<https://arxiv.org/abs/2402.16169v2>；所获全文：<https://arxiv.org/pdf/2402.16169v2>。
本次引用版本号很重要；PDF 标题页确实标 v2 / 10 Sep 2026。以下编号只对本次所得版本负责。

| 原文定位 | 实际假设与结论 | 对本任务的精确界限 |
|---|---|---|
| 定义，pp.1–2，提取行 28–34、46–68 | 文中图连通且不同于 K2；orientation 每条边恰选一个方向；rigid 指所有顶点置换下仅恒等自同构。 | 不是固定坐标群中的指定相对 stabilizer；两者不得混用。orientation 只是作者选择的子类。 |
| **Theorem 3 + 完整证明**，pp.3–4，行 130–163 | X 的顶点可分为 k≥1 个独立集，每个独立集被 Aut(X) 集合固定，则 `OD′+(X)=D′(X)`、`OD′−(X)=ceil(D′(X)/2)`。证明一方面由层序定向保留 Aut(X)，另一方面将一位边色编码进方向。 | 层序定向没有无汇点结论。第二部分保持的是输入边色对应的 stabilizer 条件，未供应逐顶点正出度的边色/方向选择。它没有把已有任意弧表的 exact witness 变为满足该条件的新表。本任务中坐标置换固定各秩层，不等于原文假设这些层被整个 Aut(Q) 固定；即使相对化该编码，行命中仍未付。 |
| **Theorem 10 + 完整证明**，p.8，行 354–367 | 若 X 有 Hamiltonian path，则存在 rigid orientation。按路径次序将每条边从小号顶点指向大号顶点。 | 完整群被降至 `{id}`；该具体构造的最后顶点没有出弧。不是指定非平凡 G 的无汇点结果。此处只是排除作者的操作，不排除任意重选。 |
| **Theorem 11 + 完整证明**，p.9，行 368–403 | 假设 D′(X)=2。若存在非平凡 non-twisted 自同构 φ，则 `OD′+(X)=2`；否则所有 orientation rigid。non-twisted 意为无正幂交换某条边的两端。证明从 φ 对有向边的镜像轨道对中各选一个轨道。 | 该构造保证 **φ 存活**；没有 `Aut(output)=<φ>`，没有任意指定 G 的完整相对群结论，没有出度约束。`D′=2` 的结论也不是 exact subgroup。不能用“存在非平凡残留”代替“完整残留恰为 G”。 |
| **Lemma 14 + 完整证明**，p.10，行 428–455 | X 为 Hamiltonian graph，则 X 有 strongly connected rigid orientation 当且仅当 X 不是 cycle；非 cycle 时，对每个指定 Hamiltonian cycle C 可使 C 成为唯一 directed Hamiltonian cycle。 | 这是本次所得真正同时满足连通/无汇点与精确自同构结论的源，但精确群只能是 `{id}`。**prescribed 是 cycle，不是 subgroup**。任何转回坐标环境都仍仅有恒等，故不能付非平凡 G。 |

**Lemma 14 的实际构造已读：** 把 C 定为有向圈；选择一条弦反于编号方向，其余弦顺编号；证明 C 唯一，然后排除所有非平凡圈旋转。证明目的正是消灭全部非平凡自同构，不含保留 G 的参数。已渲染并目视核验原 PDF 第 10 页，见 `gk-page10.png`；没有依赖摘要补全定理。

这里没有将“完整图自同构群”与坐标 Γ 混同：刚性结果转回任何固定坐标子群仍为平凡群，因此只是不能覆盖用户的非平凡 G，而非得到了更一般的解。Theorem 11 则连完整图群等于某个指定子群都没有声称。

### B. Meslem–Sopena：原始 orientation 参数论文

Kahina Meslem, Éric Sopena, *Distinguishing numbers and distinguishing indices of oriented graphs*, **arXiv:1910.12738v2**；题页日期 May 18, 2020，arXiv 边栏 15 May 2020。稳定版本：<https://arxiv.org/abs/1910.12738v2>；所获 PDF：<https://arxiv.org/pdf/1910.12738v2>。Gorzkowska–Kwaśny 参考文献 [10] 定位其期刊版为 *Discrete Applied Mathematics* 285 (2020), 330–342；本报告定理页码只采用已获 arXiv 版，不移植为期刊页码。

- **定义与研究域**：pp.2–4，行 93–113、168–190、197 起；distinguishing 保留的仅为恒等，orientation 无反向弧对。实际读过 pp.1–3 的说明及 p.6 的定理和证明。
- **Theorem 5，p.6，行 426–438**：path、cycle、complete graph 有 rigid orientation；证明用有向路径、传递 tournament、将有向圈的一条弧反向。**未给任意实际子群**；这些具体刚性构造也不是无汇点生产。它不能把一般 G 的任务降为 ordinary distinguishing。
- 该论文的最小/最大 orientation 参数不等价于“保指定子群且每点有出弧”。本报告未把其余表格/引用中的结论当成本任务定理，也未执行文中任何计算。

### C. Jones：确实实现任意群，但不保指定载体/作用

Gareth A. Jones, *Realisation of groups as automorphism groups in categories*, **arXiv:1807.00547v3, 15 Oct 2018**。
稳定版本：<https://arxiv.org/abs/1807.00547v3>；全文：<https://arxiv.org/pdf/1807.00547v3>。

**已读 pp.1–5，特别 Theorem 3，p.2，行 83–89；FARP 定义行 66–75；构造概述 p.3 行 115–121。** 对 hyperbolic triple `(p,q,r)`，相关 triangle groups 及（定型、定向或不定向）hypermap 类别具有 finite automorphism realisation property；任意有限抽象群可作为某个有限连通对象的自同构群，且实现不止一个。

**不匹配：** 这里是 abstract isomorphism、可选择的新对象及新 permutation representation；不是现有 Boolean cube 中的弧重选，不固定用户的 Ω / 坐标实际作用。pp.4–5 的 underlying sets 是 flags、directed edges 等。本报告只用已读定理陈述与构造域排除，不声称独立核验其全部群论证明，更不把它当作固定 host 的实现结果。

## 2. 剩下的缺项，精确到源接口

本次原文没有提供如下联合存在性输入：在固定 cube/原坐标作用内，**保持整个指定 G，同时用同一个输出排除所有 Γ\G，并让每个顶点有自己的出弧**，且只假设已经存在 exact witness。

这不是再写一个等价模型：它指出所得原文分裂在何处。A/Lemma 14 已付正出度但只付 `{id}`；A/Theorem 11 可留下非平凡元素但不付完整群和正出度；A/Theorem 3 可解释已有编码的 stabilizer，但不生产满足行约束的 exact 数据；C 可付任意抽象群但失去固定 host/实际作用。不得将这几项分别成立当作联合成立。

未要求恢复输入 f；未将增加源点、附加颜色、指定 Hamiltonian cycle、proper colouring 或“恰一方向”强加为原题条件；也未用失败的更强接口否定原题。

## 3. 有界检索范围与访问问题

- 网络检索用于定位原论文；数学结论仅取上面实际读过的全文。详见 `ARXIV_SEARCH.jsonl`（精简索引结果）及 `ARXIV_FEEDS.jsonl`（原始 Atom 响应），`OPENALEX_LOG.jsonl`、`OPENALEX_TITLE.json`、`SEARCH_LOG.jsonl`。
- arXiv API 检索包括 cube+automorphism+subgraph、sink-free+automorphism、prescribed subgroup+graph、orientation+automorphism+subgroup（math.CO）、spanning subgraph+automorphism group、symmetry-preserving+graph、sink-free+hypercube、hypercube+orientation+symmetry、subdigraph+automorphism、prescribed+automorphism+orientation（math.CO），以及 distinguishing+orientation。每次只取首批 15 条；不是文献全文全库检索，零命中只描述该索引查询。
- OpenAlex 的宽关键词结果噪音很大，不能作缺失证据。Google 浏览器遇到验证页，HTTP 文本重试得到 JavaScript challenge；DuckDuckGo 返回人机验证。Bing 页面显示与 query 无关的 MarineNet 结果，未用作证据。Crossref 定位请求一度失败为非 JSON 响应；没有据其未得正文编造定理。
- 以实际返回的 arXiv 原文为主，停止于上述三篇；没有回搜已排除的 Boolean-network / neighborhood 方向，没有联系作者、外部推理或嵌套委派。
- 工具脚本仅做网络文献索引、下载、文本提取、文档页面渲染与 hash；**未进行群/源/候选枚举、数学数值或计算搜索、CAS、Lean**。

## 4. 文件与验收

三份 PDF 均经 HTTP200、`%PDF` 魔数、`pdftotext -layout` exit 0 验证。全文保存不代表逐页全读；实际阅读范围已在各源条目单独列出。所有提取行号为 LF 计数，页面分隔符不单独加一行。`source-locations.json` 给机器可读的定位及 hash。

PDF SHA-256：

```
061b7c4bff23fa06d936865a1b049b7a52185f65768ff076fefa69191c65d1c2  gorzkowska-kwasny-2402.16169v2.pdf
c7e548a8ee0febacd030cdf5bbb4af6299a1dd78afa8d5da01cb0aa7a64cb642  meslem-sopena-1910.12738v2.pdf
8445e812be8f8dbd43a7bf14b7ac5f54b3ea493616ea247d48aa5deef51a032f  realisation-1807.00547v3.pdf
```

`SHA256SUMS` 覆盖本目录最终源文件、提取文本、报告、检索记录、脚本与图片（不递归包含它自己及后生成的 `VERIFICATION.txt`）。原生产库与原题文件只读，没有修改。
