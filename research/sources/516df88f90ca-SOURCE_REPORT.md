# 有限 Boolean 代数任意一元扩张：定向原文核查

## 结论

**本轮没有取得能将任意已给完整精确表示，转换为同一 Ω、同一完整坐标群、全行非空／无函数固定点表示的已发表定理。** 这只是本次原文核查的结论，不是开放性声明，也不是不存在此类文献的断言。

取得的真正同模型来源是 **Bezhanishvili–Bezhanishvili–de Groot (2022)**：作者明确把 Boolean 代数上的**任意**一元自映射称为 *neighborhood algebra*，并给出与 *neighborhood frame* 的对偶。其定义可以严格落实为同一 Ω 上的完整坐标群相等；但对偶只重编码原有表，不消除空行或函数固定点。该文的限制公理／子范畴定理也没有提供所需的保完整群改写生产者。

另核读三个容易误接的原文入口：

- **Hansoul (1986)** 的 “unary operator” 明确要求可加且正规，不能充任任意一元操作来源；其有限二元关系对偶不适用于原题输入。
- **Lampe–Sichler–Trnková (1993)** 真正研究扩张／约化的同时表示，但结论是在选出的新代数、新载体上实现，不是给定有限 Boolean reduct 上改写一个一元操作。文内确有 powerset/Boolean 辅助构造，仍不付同 Ω 条件。
- **Wenzel (1969)** 真正研究一元代数完整自同构群，但要求操作为某群的左平移，作用对象是该群的整个载体，不是保 Boolean 运算的坐标群。

最早直接对偶来源 **Došen (1989)** 只取得出版社预览，**全文未取得**。2022 年文给出了独立的新证明，但不能把它写成此次已核读 1989 年原文。

## 1. 任务与语义

直接读取原题 `/home/azureuser/q2fpf-next/fpf-original-only-after-30eb7c8e/STATEMENT.md`。普通 read_file 误报为 binary 后，使用 UTF-8 文件解码读取了原内容，没有更改它。

设 Ω 有限非空，Γ=Sym(Ω)，给定非平凡实际子群 G≤Γ，已有任意 f:PΩ→PΩ 满足

    SymΓ(f)={σ∈Γ : f(σA)=σf(A), 对所有 A⊆Ω}=G。

要在同 Ω 上得到 h，所有 h(A)≠∅，且 SymΓ(h)=G；可以重选所有行。等价令 u(A)=h(A)△A，要求 u(A)≠A。

本轮仅进行了来源检索、公开原文下载、文本／作者 TeX 阅读、原页图像核读及文件完整性检查。未运行任何群／函数候选枚举、数值研究、Lean、CAS、外部数学推理服务、作者联系或嵌套委派。所有新增文件限定在本目录。没有重搜网络动力学、HPR 标量闭包或 Grech–Kisielewicz 标量模型。

## 2. 核读与适用性总表

| 来源 | 实际取得／核读 | 模型与结论 | 同 Ω／完整群 | 对原题能付与缺项 |
|---|---|---|---|---|
| G. Bezhanishvili, N. Bezhanishvili, J. de Groot, 2022, DOI 10.46298/LMCS-18(3:4)2022 | 期刊完整 PDF；arXiv:2106.01628v5 作者 TeX；重点 §2.2、§3.3、§4 开头 | 任意一元 Boolean 扩张与 neighborhood frames 对偶；Thm 3.21, Cor 3.22, Ex 3.23 | 可由定义落实为同原子集上的字面完整群相等，见 §3 自推 | **付准确模型及编码；不付空行／固定点删除** |
| K. Došen, 1989, DOI 10.1007/BF02770513 | 仅出版社预览；未取得全文 | 2022 年文定位到该文 Thm 12；本轮未直接核验其编号或全文假设 | 不从预览推断 | 只作历史来源定位；不能当此次已取得原文 |
| G. Hansoul, 1986, DOI 10.21136/cmj.1986.102087 | 完整扫描 PDF 与文字；Def 1.1 原页图像确认；§2.3–2.4 核读 | 正规、可加一元算子；有限 UBA 与二元关系对偶 | 对其受限模型原子集可保留；不是任意 f | **模型不符**；正规性已使 0 为函数固定点 |
| W. A. Lampe, J. Sichler, V. Trnková, 1993, DOI 10.4064/cm-64-1-79-92 | 完整 PDF；§2、Thm 4.3/Cor 4.4、Lemma 4.1 及 Lemma 4.5 构造段核读 | universal unary variety 的扩张约化同时表示 | 全忠实表示控制新对象的全部态射；不固定输入载体或 Boolean reduct | **相对表示量词不够**；新增载体／多操作，无 FPF 删除结论 |
| G. H. Wenzel, 1969, DOI 10.4153/cjm-1969-127-2 | 完整 PDF；pp1165–1166 与 Thm 1 原页图像确认 | 左平移一元代数的完整 Aut 为余类作用的 wreath product | 固定的是某群本身的载体；不保 Boolean reduct，也无原题的 actual action | **作用对象／假设不符**；不能转接任意 f |

“完整 PDF 已取得”不等于全文每一证明已审计。以下逐条说明实际检查部分。BBG 的 39 页、Hansoul 的扫描附封面、其余 PDF 均保留原文件；哈希见 SHA256SUMS。

## 3. 真正同模型来源：BBG 2022

**书目**：Guram Bezhanishvili, Nick Bezhanishvili, Jim de Groot, *A Coalgebraic Approach to Dualities for Neighborhood Frames*, Logical Methods in Computer Science 18(3), paper 4, 2022, pp4:1–4:39。

- 期刊页面：https://lmcs.episciences.org/9870
- 期刊 PDF：https://lmcs.episciences.org/9870/pdf
- 作者版本：https://arxiv.org/abs/2106.01628v5
- 作者源：https://arxiv.org/src/2106.01628v5
- 本地：`bbg2022.pdf`, `bbg2022.txt`, `bbg2022-source.tar`, `bbg2022-tex/dualities-n-frm-LMCS-submission-final.tex`。

### 3.1 定义与原命题

1. **Def 2.1, p4:5**：neighborhood frame 是 (X,N)，其中 N:X→P(PX) 任意。文字 `bbg2022.txt:246–249`。
2. **§2.2, p4:6**：neighborhood algebra 是 (B,□)，B 是 Boolean 代数，□:B→B 为 “arbitrary (not necessarily meet-preserving) function”。态射是保 □ 的 Boolean 同态。作者提醒 Došen 将它们称为 modal algebras，而本文特意改名，避免和正规 modal algebra 混淆。作者源 **416–421**；文字 **303–307**。
3. **式 (2.1), p4:6**：frame 态射 t:(X,N)→(X′,N′) 满足

       A′∈N′(t(x)) ⇔ t⁻¹(A′)∈N(x)

   对所有 x∈X、A′⊆X′。作者源 **422–429**；文字 **308–314**。
4. **Thm 2.4, p4:6**：NA 与 descriptive neighborhood frames 对偶；CANA 与 NF 对偶。CANA 的 Boolean reduct 必须 complete atomic，态射为 complete Boolean homomorphisms 并保 □，**□ 本身并不要求 complete/normal/additive**。作者源 **431–446**。有限 PΩ 及其 Boolean 自同构符合此项。
5. **Thm 3.21, Cor 3.22, Ex 3.23, p4:16**：作者对 LAx 与 BAx 给出 Tarski functor duality，进而得到 Alg(LAx)≡op Coalg(BAx)；取 **Ax=∅**，得到 CANA≅Alg(L)≡op Coalg(B)≅NF。作者源 **1276–1340**；文字 **790–831**。本轮读了该自然性证明及其依赖的 Lemma 3.17 的文字证明，而非只拿引言中的历史归属。

一般 Thm 3.21 的前提：Ax 为 **increasing collection of one-step axioms**；一阶层公理的每个命题变元处于恰好一个 □ 的作用域内，语法为 `φ ::= □π | ⊤ | ¬φ | ⋀φ_i`，π 是命题公式；见作者源 **819–840**。Increasing 的精确定义见 **923–933**：对每个 CABA A 与赋值，令 κ=|P(LA)|；所有 Ax 中语言规模≤κ 的公理在自由扩张中的赋值等于 1 即蕴含全部 Ax 公理等于 1。本任务采用 Ax=∅，该条件为空条件，没有借一般 Ax 理论向输入 f 添加任何限制。

### 3.2 同原子集、完整坐标群桥——本报告直接推论，不是论文新定理

对任意 v:PΩ→PΩ，定义

    N_v(i)={A⊆Ω : i∈v(A)}，i∈Ω。

这就是上述 neighborhood frame，反向恢复为

    v_N(A)={i∈Ω : A∈N(i)}。

原子 i 不增加、不替换。有限 Boolean 代数 PΩ 的每个自同构唯一置换其原子 {i}，因保持有限并而在所有集合上等于该置换的直接像；反之所有坐标置换均为 Boolean 自同构。因此在这一标准识别下

    Aut(PΩ,∪,∩,补,∅,Ω,v)=SymΓ(v)。

对 σ∈Γ，BBG 式(2.1) 在自同构情形成为

    A∈N_v(σi) ⇔ σ⁻¹A∈N_v(i)，对所有 i,A。

按 N_v 的定义，它等价于

    σi∈v(A) ⇔ i∈v(σ⁻¹A)，

亦即 v(A)=σv(σ⁻¹A)。于是

    Aut_Γ(Ω,N_v)=SymΓ(v)

是同 Γ 中的**字面群相等**，而非仅抽象同构。范畴对偶在态射上使用逆像，可能产生 opposite-group 的表述；以上直接坐标核对已消除这一记号问题，不从抽象对偶偷渡实际作用。

### 3.3 非空行与 FPF 的准确翻译，以及真正未付的步骤

对 h，

    每个 h(A)≠∅ ⇔ ⋃_{i∈Ω}N_h(i)=PΩ。

注意这是整个 neighborhood family 对 **PΩ 的覆盖**，不是每个 N(i) 非空，也不是每个 neighborhood 本身非空，更不是只要求全局 incidence 关系非空。两个指标的全称／存在量词不可交换。

对 u，

    u(A)≠A 对所有 A
    ⇔ 对所有 A，存在 i，使 [A∈N_u(i)] 与 [i∈A] 的真值不同。

令 U_i={A⊆Ω:i∈A}，则 u(A)=h(A)△A 正好对应

    N_u(i)=N_h(i)△U_i。

这些都只是定义展开，**不是一个新生产者**，也不是比已有 incidence 编码更强的存在结论。

BBG §4 的首段和后续命题说的是：给满足附加公理的 algebras/frames 建立限制对偶。例如作者源 **1393–1412** 的 monotone 子类要求每个 N(i) 向上闭／□ 单调。它没有说任意给定精确 N 可在同 Ω 上改写成覆盖整个 PΩ 的 N′，同时其全部自同构仍恰为原 G。将目标条件写成一种公理／语义条件，即使可行，也不能把“受限类有对偶”换成“每个旧对象有同群受限代表”。

**仍待证明的唯一应用桥**：

    给定 (Ω,N) 且 Aut_Γ(Ω,N)=G≠1，
    构造同 Ω 上 N′，满足 ⋃_i N′(i)=PΩ 且 Aut_Γ(Ω,N′)=G。

本轮核读命题没有提供该桥。

## 4. 最早对偶来源 Došen 1989：只定位，全文未取得

Kosta Došen, *Duality between modal algebras and neighbourhood frames*, Studia Logica 48 (1989), 219–234, DOI https://doi.org/10.1007/BF02770513。

- `dosen-landing.html` 是出版社预览。
- 请求 `https://link.springer.com/content/pdf/10.1007/BF02770513.pdf` 返回的仍是预览 HTML，不是 PDF；已正确命名为 `dosen1989-pdf-attempt.html`。
- 页面明确显示 “This is a preview of subscription content”。未购买、未登录或绕过访问限制。
- 两个作者主页探测（`https://www.mi.sanu.ac.rs/~kosta/` 与其 `papers.htm`）均为 404，保留返回页面。
- BBG2022 §3 开头（`bbg2022.txt:469–471`）明确定位该离散对偶为 **[Doš89, Theorem 12]**。这是**后文给出的定位**，不是本轮直接核验 1989 原定理编号。

没有用其摘要补写全文定理。我们可以独立使用已取得的 BBG2022 证明，但不能将其 provenance 写成“Došen 原文已核读”。

## 5. Hansoul 1986：题名最像，实际假设已排除

Georges Hansoul, *Boolean algebras with a unary operator*, Czechoslovak Mathematical Journal 36(111) (1986), no.2, 232–237, DOI https://doi.org/10.21136/cmj.1986.102087。

原 PDF：https://dml.cz/bitstream/handle/10338.dmlcz/102087/CzechMathJ_36-1986-2_9.pdf 。本地 `hansoul1986.pdf`、`hansoul1986.txt`。

- **Def 1.1, p232**：UBA 的 f 明确要求 `f(a∨b)=f(a)∨f(b)` 与 `f(0)=0`。文字 **57–61**，并已原页图像核验 `hansoul-definition-page.png`。
- **Def 2.3, Recall 2.4, p235**：有限 UBA 的原子二元关系为 pRq iff p≤f(q)；反向 f(X)={p:存在 q∈X,pRq}；有限对象恢复为相互同构。文字 **182–195**。
- **Prop 1.4, p233** 比较的是满足作者条件(c)的 UBA 与其 closure 扩张的 **congruence lattices**，不是自同构群保持；不应把 Con 相等写成 Aut 相等。

即便有限对偶能保原子集，适用前提仍是正规可加算子。原题 f 无此限制。并且若要求最终 h 或 u 本身仍正规，则 h(∅)=∅、u(∅)=∅，分别直接违反全行非空／无函数固定点端点。因此不能把该受限理论当作原题一般转换定理；这不排除在该类之外另外构造 h，而是本原命题未给出这种构造。

## 6. Lampe–Sichler–Trnková 1993：真正的相对表示，仍非固定输入载体

W. A. Lampe, J. Sichler, V. Trnková, *Homomorphisms of unary algebras and of their expansions*, Colloquium Mathematicum 64 (1993), 79–92, DOI https://doi.org/10.4064/cm-64-1-79-92。

原 PDF：https://www.impan.pl/shop/publication/transaction/download/product/107923?download.pdf 。本地 `expansions1993.pdf`、`expansions1993.txt`。

### 已核读合同

- **§2, pp79–81**：strong embedding 是由某个 Set functor 携带的全忠实嵌入；“strong”**不意味着 underlying-set functor 是恒等**。同时表示要求一对 full faithful functors 使约化图表交换。文字 **32–44, 115–147**。
- **Thm 4.3, p87**：对任意 nondegenerate unary variety V 与 universal unary variety U，约化 `Inv * Alg(1,1) → Alg(1,1)` 在 `V * U → U` 有同时表示。Inv 由 δ²(x)=x 定义。文字 **348–349, 386–389**。
- **Cor 4.4, p87**：U,V 为 unary varieties，U universal、V nondegenerate；small functor Ψ:k₀→k₁ 在 `V * U → U` 有同时表示，当且仅当 Ψ regularly faithful。文字 **393–395**。Universal 指包含每个 small category 的同构全子范畴（**146–147**）；nondegenerate 指 L(V)=K(V)\Z(V)≠{1}（**244–259**）；regularly faithful 定义为 full embedding 与 small-category equalizer 的所述复合（**143–145**）。没有“给定有限 Boolean reduct”的前提或结论。
- **Lemma 4.1, pp84–85**：对 universal unary variety U 与任意无限基数 γ，得到由 `F(X)=(X×A)⊔B` 携带的 strong embedding，且 |A|,|B|≥γ。文字 **286–335**。这是实际构造层面的载体增长，不只是抽象措辞。

### 必须保留的细节：原文确有 Boolean powerset 辅助构造

**Lemma 4.5 的证明，pp87–88**（文字 **403–438**）构造 G(k)=P(F(k))，其中 F(k)=(D(k)×H)⊔E；在该 powerset 上加入两项逆像一元操作、常值 ∅、补及足够大元数的并。作者利用后面三项确保态射为 complete Boolean algebra homomorphisms，再加入 nullary 元素完成同时表示。

这比泛泛“任意群抽象实现”更强，确实控制了新对象间全部同态，且出现 Boolean reduct。然而：

1. 原子集为作者构造的 F(k)，不是题设指定的 Ω；
2. 操作签名含两项一元映射及其他指定项，不是保留原题 Boolean reduct 后仅重选一个任意 f；
3. 没有 `∀A h(A)≠∅` 或 `∀A u(A)≠A` 的完整群保持转换。

不能通过“最终 A 是 B 的扩张，所以 same carrier”跳过作者事先选择全新 B 的量词。源文同一对扩张／约化共享载体，与本题必须保留**给定** Ω 是两件事。

## 7. Wenzel 1969：完整一元自同构群，但作用对象不同

G. H. Wenzel, *Automorphism Groups of Unary Algebras on Groups*, Canadian Journal of Mathematics 21 (1969), 1165–1171, DOI https://doi.org/10.4153/cjm-1969-127-2。

原文：https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00042553 。该地址直接返回 PDF（初次按 landing 命名，检查 magic bytes 后改为 `wenzel1969.pdf`）。文字为 `unarygroups1969.txt`。

**Thm 1, p1166**：设 K 是一个群，A=(K;F) 为 unary algebra，F⊆L(K) 为左平移族。令 H 为生成这些左平移所对应群元素的子群；F 空时 H={1}。由 K 的 H-余类分解，令 α 为余类索引数，则 Aut(A) 同构于 H wr Sα，H 在自身上以右平移作用。其前置 Remark 说明 F⊆L(K) 等价于右平移族 R(K)≤Aut(A)。原文字 **51–66**，原页 `wenzel-theorem1-page.png` 已核验。

作者在此没有要求有限、Boolean reduct、保零元，也没有给定 Γ≤Sym(K) 的相对中心化问题。它保留的是自身模型的 K 载体，而不是原题指定的 Ω 原子集。若将 K 强行取为 PΩ 的对称差群，非零平移会移动 ∅，不保持 Boolean 零元，故不能作为 Boolean algebra 的自同构；添加 Boolean 基本运算会改变原文所计算的完整 Aut，原结论不直接适用。没有删除任意函数固定点的转换结论。

## 8. 检索覆盖、失败与停止界

索引只用于定位，原始 JSON／HTML／XML 均保留：

- Crossref 查询 Boolean algebras/unary operation/operators/automorphism/relative representation 等组合，定位 Hansoul、Došen、Wenzel、Lampe–Sichler–Trnková。
- OpenAlex 定向 `coalgebraic dualities neighborhood frames` 找到 BBG2022。其他混合关键词多退化为无限 Boolean algebra、operator algebra 或非本模型文章；没有把这些结果的摘要当成定理。
- Google 精确关键词请求返回 JavaScript challenge；Bing RSS 对带 Boolean 的精确组合退化为 Boolean 基础词条。各试一次后没有反复绕挑战或扩大到无关网络动力学。
- 未取得 Došen1989 原文，是本轮明确的出处边界。未因此推断其正文没有其他结果。
- 工具技术问题：execute_code 内线程函数未继承 shell_quote 名称，改用标准库 shlex.quote；系统 python 无 bs4，改用标准库读取网页定位信息。没有安装依赖或进行研究计算。

本轮停止点：获得一个**无额外代数条件、确实同模型**的现代原始证明，以及三个已核原文的适用性排除。尚未取得固定 Ω 的覆盖型 neighborhood frame 完整群保持生产定理。继续使用这条路线时应以 `neighborhood algebra / arbitrary Boolean expansion / covering neighborhood family` 及给定原子集的实际群为门槛，不应再次将正常 modal algebra 的关系对偶或 strong embedding 的新载体实现当成已闭桥。

## 9. 交付与复核

- `README.md`：范围与完成状态。
- `SOURCE_REPORT.md`：本报告。
- 四篇完整 PDF、一份作者 TeX 压缩包与解包源、对应抽取文字、两张实际核读原页。
- `source-locations.json`：下载地址、文件与检查级别。
- 索引响应和失败访问页面：保留检索边界证据，不进入定理依据。
- `SHA256SUMS`：本目录除清单自身外的所有交付文件的 SHA-256；生成后执行 `sha256sum -c SHA256SUMS` 核验。
