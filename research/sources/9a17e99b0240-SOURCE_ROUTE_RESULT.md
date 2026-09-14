# 一般 Q2fpf：源定理核验结果与首个缺失依据

## 0. 结论

**本轮没有取得能够推出一般 Q2fpf 的成熟源定理；也没有取得 Cao–Hsiung 原问题所在正文。不能据此宣称命题不存在证明或今天仍开放。**

实际推进有三点：

1. 从本机旧源库恢复并通读 HPR《Invariance groups of functions and related Galois connections》完整18页，核验其一般群作用定理及完整证明，关键页另读图。其 Theorem 3.5/3.6 是轨道闭包/共同稳定子定理，Proposition 3.7 是值域改变不影响**闭包**，不是单个无色函数的压缩定理。[4]
2. Zeng–Hsiung 2023 已从“仅见题名”升级为出版社摘要核读；摘要的明确保持量是满足互素条件时的 **primary periods**，不是同底集完整坐标群。正文仍为订阅预览，不能补造其载体或保群结论。[3]
3. 将本题与一般群作用源定理的接口完整写明：actual 单张 g 已经给出同坐标群作用下的一张 exact incidence relation，故本路线缺的**不是再获得一张任意 exact relation**，而是取得一张**逐行非空、仍 exact**的 relation。这个加强没有在本轮核过的源段落中找到。下文给出所有已经成立的等价桥和精确缺失箭头，不提出新门族。

## 1. 冻结目标与原问题归属边界

### 1.1 本任务的目标（以 brief 为准）

Ω 为非空有限集，Γ=Sym(Ω)，X=P(Ω)。对单张总映射 h:X→X 定义

\[
\operatorname{Sym}(h)=\{\sigma\in\Gamma:\forall A\in X,\ h(\sigma A)=\sigma h(A)\}.
\]

给定 actual g:X→X，G=Sym(g)≠1，要求同一 Ω 上的单张总映射 u:X→X，使

\[
\forall A\in X,\quad u(A)\ne\varnothing,
\qquad \operatorname{Sym}(u)=G.
\]

这里“非空”是**每行输出非空**，不是仅有 u 非零或某一行非空；完整群相等是在原 Γ 内的字面相等，不是抽象同构。

### 1.2 本地 Q2 与 Q2fpf 不可混写为同一个已核原问题

只读 production 的 `PermGroupBoolean/Q2/Q2.lean` 第8–12、66–78行，将其所称 paper Question 2 表述为寻找一个 representable 群，同时不能 FPF-represent、也不能 no-no-represent；对应否定回答是 `Representable G → FPFRepresentable G ∨ NoNoRepresentable G`。同树 `Q2fpf/Statement.lean` 第51–58行则把去掉 no-no 析取项的非平凡群版本单列为加强目标。

这是**项目源代码实际说了什么**，不是已核 Cao–Hsiung 期刊正文的引文；本轮没有运行 Lean，也不把这些文件的旧状态注释当现有证明状态。尤其不能把原析取问题的任何解决自动提升为 Q2fpf。

Cao–Hsiung 正式落地页的摘要只说明研究置换群的 no-no-type 表示，以及交错群不可表示/最大对称构造等范围；它并未展示 Question 2 的原句或其所在页。[1] 因而本报告不提供未经核验的原问题页码、定理编号或“原文宣称一般 FPF 已证/开放”的引文。

## 2. 来源恢复与证据等级

### 2.1 原问题候选：尚未跨过全文门槛

- **Cao–Hsiung 2026**，DOI `10.1007/s10992-026-09846-6`：本题缓存与 home 中名为 `cao_hsiung_2026_fulltext.txt` 的文件均只是预览；`cao_hsiung_2026.pdf` 实际为 HTML。本轮正常请求官方 PDF URL，HTTP 200 后落到 article HTML，仍未取得 PDF。预览明示 “This is a preview of subscription content”。[1]
- **Zeng–Hsiung 2023**，*The Elimination of Direct Self-reference*，DOI `10.1007/s11225-023-10060-7`：落地页及官方 PDF URL同样只返回预览。摘要给出 m-cycle unwinding，以及 m 与所有 primary periods 互素时保持这些 periods；没有可读正文支持同 Ω、完整 Sym 两方向或一般去固定点。[3]
- 两篇 OpenAlex 记录均为 `oa_status=closed`、`oa_url=null`、`any_repository_has_fulltext=false`。这仅是本次数据库返回，不能推断任何地方都没有合法作者稿。[9][10]
- Crossref 正常返回正式元数据与出版商端点；ORCID未提供作者主页定位；两条明确 arXiv 查询未找到候选。Google/DuckDuckGo遇验证，Bing结果不相关。完整请求、真实失败类型和文件路径见 `source-retrieval-audit.md`。没有绕过访问控制或联系作者。

**Zeng 候选的准确状态：摘要已核、全文未取得；不能从题名或摘要断言其增加变量，也不能断言其保留变量，更不能断言其保持完整群。** 即便某构造保持一个已知悖论的周期，也还不等于从任意 representable g 产生 FPF exact 代表。

### 2.2 已有成熟源的实际核读范围

| 来源与本轮文件 | 实际读到的关键合同 | 本题适用性 |
|---|---|---|
| HPR 2021，`source-hpr2021.pdf/.txt`，18页，期刊495–512 | 全文通读；§3，Theorem3.5 pp500–501、Theorem3.6/Proposition3.7 p501、Theorem3.9 p502；Example5.4 pp506–507；关键页读图 | 任意有限群作用模型确可使用；不给逐行非空 exact 替换。[4] |
| DVS 2012，`source-dvs2012.pdf/.txt`，18页 | 本轮核读定义、Prop2.5及证明、BasicLemma3.1及证明、Cor4.3及相关证明；未重审全篇分类 | Cor4.3 的原句含 **primitive**，输出普通 R⊆P(Ω)，非本题一般非空向量单表。[6] |
| GK 2023，`source-gk2023.pdf/.txt`，28页 | 本轮核读摘要、§1 pp1045–1047，未重审分类全证明 | p1046 的一般“少数例外外 orbit closed⇒relation group”明确为 **Conjecture**，不是一般定理；亦为标量模型。[7] |
| GK 本地名 gk2014，`source-gk2014.pdf/.txt`，11页 | 文件实际是 arXiv:1303.1290v1；核模型、前言及Theorem3.8 p10陈述/末段证明 | Theorem3.8 假设 contained in a direct sum of regular groups；不作一般桥，不续子类。[2] |
| HMPW 本地名 hmp2015，`source-hmp2015.pdf/.txt`，21页 | 文件实际是 arXiv:1210.1015v2；本轮核pp1–5，含Fact2.2 p4 | `(k,∞)`-representability 是允许有限多色的标量输出，不能当 `(k,2)` 单关系，也不是向量协变输出。[11] |

两份本地文件名中的出版年份**不等于所持PDF为出版定稿**；本报告对它们引用实际预印本来源和预印本页码。五份全文的副本、页数及整文件SHA256均在 `source-local-provenance.json`。HPR正式PDF SHA256为 `937d77360f192a42aa240d2b2a3404aa43ffb9eb2e81a97892282e40536c3efd`；页图及其摘要见 `source-hpr2021-p*.png`、`source-page-image-hashes.json`。

## 3. 已全文核验的一般定理：HPR 的准确边界

### 3.1 假设与结论

HPR 使用一个群 Γ 在集合 B 上的右作用，函数 c:B→K 的输出值域 **不参与作用**；不变性是 c(b^σ)=c(b)。对函数族取所有函数的共同不变群，对群取所有不变函数，得到闭包 C_B(G)。非平凡值域要求 |K|≥2。[4]

在本题有限情形，Theorem3.5 与3.6给出

\[
C_B(G)=\bigcap_{O\in\operatorname{Orb}_B(G)}\operatorname{Stab}_\Gamma(O),
\qquad
C_B(G)=\bigcap_{b\in B}\Gamma_bG
\quad\text{（源文右作用约定）}.
\]

并且闭群恰是某个 B 的分割各部分的共同 setwise stabilizer。Theorem3.5 的(3.5.2)、(3.5.3)和Theorem3.6的(3.6.1)左边均为**闭包**，提取文字会丢上横线；已按PDF页6–7图像确认。[4]

证明实质已经核完：闭包元素逐点把 b 送入 G 轨道；这等价于逐轨道 setwise 稳定，也等价于逐 b 属于 Γ_bG。任意分割部分稳定子之交的轨道分割细化原分割，所以该交本身闭合。[4]

Proposition3.7 对每个 k∈K 定义 c_k(b)=1 当且仅当 c(b)=k；其完整证明使用

\[
\sigma\text{ 保持 }c
\iff
\forall k\in K,\ \sigma\text{ 保持 }c_k.
\]

所以是 `Stab(c)=⋂_k Stab(c_k)`，从而闭包独立于 |K|≥2；这里的 **∀k不能删除**。源文未证明存在一张二值 d 与 c 有相同完整稳定子。[4]

Example5.4确实给出两个 Boolean functions 共同稳定子为自然 Klein 四群，并在p507指出该闭群不是单个 Boolean function 的 invariance group。该例只否定任意作用上的无条件 family→single 推断，**不是 Q2fpf 反例**。[4]

### 3.2 应用前第一个类型检查

不能直接取 HPR 的 B=X、K=X 然后把其 c 当 g。源文条件是 `g(σA)=g(A)`，而本题是 `g(σA)=σg(A)`；第二个 σ 不能省略。正确的接口是下一节的 incidence 编码，且该编码已经是**单关系**，无须先退回命名关系族。

## 4. 从 actual g 到源模型的完整桥；尚缺何处

以下是本报告逐式展开的初等同模型推导，不是宣称 HPR 证明了 Q2fpf。

### 4.1 编码与完整群的两个方向

令

\[
Z=X\times\Omega,
\qquad \sigma\cdot(A,i)=(\sigma A,\sigma i),
\qquad R_h=\{(A,i):i\in h(A)\}\subseteq Z.
\]

这里 Z 是记录原表各输出位的**辅助索引集**；不是把目标的坐标底集从 Ω 换成 Z。所有稳定子始终取在原 Γ 中。

- 若 σ∈Sym(h)，则 i∈h(A) 当且仅当 σi∈σh(A)=h(σA)，故 σR_h=R_h。
- 若 σR_h=R_h，则对所有 A、i，有 i∈h(A) 当且仅当 σi∈h(σA)。由于 σ 是 Ω 的双射，得到 h(σA)=σh(A)，故 σ∈Sym(h)。

因此，作为原 Γ 的子群，有字面等式

\[
\operatorname{Stab}_\Gamma(R_h)=\operatorname{Sym}(h).
\tag{I}
\]

反向给任意 R⊆Z，令 h_R(A)={i∈Ω:(A,i)∈R}。这是 X→X 的**单张总映射**，满足 R_{h_R}=R；不需要另外假设每个 A 只有一个 i。向量输出的一行本来就是一个子集，允许多个输出位。因此不能把 `R⊆X×Ω` 与 `graph(h)⊆X×X` 的单值约束混淆。

由 actual g，已经有一张 R_g 满足 Stab_Γ(R_g)=G；特别 G 在 Γ↷Z 的 HPR 闭包中闭合。直接证明也很短：任何逐个稳定 G-orbit 的 σ 稳定这些轨道的任意并，尤其稳定 G-不变的 R_g，故属于 G；反向 G 自然稳定其全部轨道。

**到这里 exact single 已经存在。HPR的闭包定理不会使空行自动消失。**

### 4.2 非空行与 FPF 的完整双向桥

设每行索引纤维 F_A={A}×Ω。编码的非空性精确为

\[
\forall A,\ u(A)\ne\varnothing
\iff
\forall A,\ R_u\cap F_A\ne\varnothing.
\tag{N}
\]

若有这样的 u，定义

\[
f(A)=A\triangle u(A).
\]

非空性给 f(A)≠A。对任意 σ∈Γ，

\[
f(\sigma A)=\sigma A\triangle u(\sigma A),
\qquad
\sigma f(A)=\sigma A\triangle\sigma u(A).
\]

两式相等当且仅当 u(σA)=σu(A)，因为同时对 σA 作对称差可消去。因此

\[
\operatorname{Sym}(f)=\operatorname{Sym}(u).
\tag{D}
\]

这同时证明两个完整 Sym 方向，没有额外引入对称。反之给 FPF 的 f，令 u(A)=A△f(A)，则每行非空并有同样群等式。公式覆盖 A=∅、A=Ω 及所有其他行，不需要增大 Ω 或丢弃边界行。

### 4.3 首个缺失的数学源箭头

本轮一般源路线恰好停在

\[
\boxed{
\begin{gathered}
\Omega\ne\varnothing\text{ 有限},\quad \Gamma=\operatorname{Sym}(\Omega),\quad
Z=\mathcal P(\Omega)\times\Omega,\\
R\subseteq Z,\quad G=\operatorname{Stab}_\Gamma(R)\ne1\\
\stackrel{\text{缺已核一般源依据}}{\Longrightarrow}
\exists R'\subseteq Z:\quad
\operatorname{Stab}_\Gamma(R')=G\quad\land\quad
\forall A\subseteq\Omega,\ R'\cap(\{A\}\times\Omega)\ne\varnothing.
\end{gathered}}
\tag{M}
\]

(M) 是本任务的准确 incidence 译式，而非新充分条件、gate、算法或声称已有的定理。若取得真正证明它的源，(I)+(N)+(D)即给出完整原命题；本轮未取得该依据。

特别需要纠正一个可能把任务扩大化的接口说法：**“一般 orbit closure→单个无色关系”既不是本题已经证明的上游输入，也不是本 incidence 路线首个尚缺步骤。** 我们由 actual g 已经得到单个 R_g；真正新增要求是逐纤维非空且完整稳定子不变。普通 P(Ω) 上的关系群定理、在其他 carrier 上的 single relation、或更窄 W 上的 producer，若无另证的适用映射，都不能替代(M)；本报告不要求也不扩展这些更强路线。

## 5. 假设/结论逐项对照与停止点

| 本题合同 | 已成立的桥 | 源缺口 |
|---|---|---|
| 同 Ω、原 Γ 的字面完整群 | incidence的(I)与对称差的(D)均两方向证明 | 没有从新增变量系统降回 Ω 的源定理 |
| 单张总表 | 任意 R'⊆X×Ω 逐行读出 u，天然总定义 | HPR关系族不能当最终表；但 actual输入已单张 |
| target 为 P(Ω)且随坐标协变 | 用 Z 的对角作用准确表达 | 不能直接用源文平凡作用的 K=P(Ω) |
| 每行非空，包含空/满输入 | 等价于(N)，再由(D)给FPF | (M)中的逐纤维相交还无一般源依据 |
| 所有有限非空 Ω、所有非平凡 actual G | (I)、(N)、(D)无子类假设 | primitive/simple/regular-sum结论覆盖不足 |
| 排除额外对称 | 原 Γ 内的稳定子等式是准确目标 | 仅 G⊆Sym(u)、相同解集/周期/群同构均不足 |

**两层停止点应分开：**

- **原出处层**：Cao–Hsiung正文、原 Question 2 逐字表述及上下文未取得；项目本地的析取版本与 FPF 加强版本已区分，但不能据代码替代原文归属。
- **一般数学层**：HPR完整源证明可审定，但只到闭包；缺的是(M)的逐行非空 exact 替换，不是源定理的已有证明尚待套用。

本轮未重新引入旗秩 S4 码；brief 中 `P_k=π_(k+1)` 整族已被 actual 障碍否定的状态保持不变。也没有将该障碍误写成 Q2fpf 反例。

## 6. 可用结论与工件

可使用的结论是：**在本次列明的正文/预览核读范围内，没有得到一般 Q2fpf 的可用成熟源；已有一般源与本题之间的第一个未证箭头精确为(M)。** 不可使用“文献已证明一般Q2fpf”“原文Question2即本任务加强式”“当前仍开放”或“任意颜色压缩可直接完成”等措辞。

- 主要交付：本文件。
- 检索/访问层级：`source-retrieval-audit.md`。
- 来源全文、提取、关键页图：`source-hpr2021*`、`source-hmp2015*`、`source-dvs2012*`、`source-gk2023*`、`source-gk2014*`；均来自只读旧源库。
- 题录/预览原始响应：`source-cao-*`、`source-zeng-*`、`source-hsiung-*`。
- 原文短引文与哈希：`source-evidence-extracts.json`、`source-local-provenance.json`、`source-page-image-hashes.json`。
- 引文工具只追加/幂等更新本目录 `sources.json`，未重置；未改任何production、旧来源、其他目录或配置。

## Sources

[1] https://doi.org/10.1007/s10992-026-09846-6 — Symmetry Groups of Boolean Self-referential Systems
[2] https://arxiv.org/abs/1303.1290v1 — Symmetry groups of Boolean Functions (2013 preprint)
[3] https://link.springer.com/article/10.1007/s11225-023-10060-7 — The Elimination of Direct Self-reference
[4] https://doi.org/10.1007/s13366-020-00525-4
[6] https://doi.org/10.1007/s10801-011-0313-5
[7] https://doi.org/10.1007/s10801-022-01214-2
[9] https://api.openalex.org/works/https://doi.org/10.1007/s10992-026-09846-6
[10] https://api.openalex.org/works/https://doi.org/10.1007/s11225-023-10060-7
[11] https://arxiv.org/abs/1210.1015v2 — Invariance groups of finite functions and orbit equivalence of permutation groups (2012 preprint)
