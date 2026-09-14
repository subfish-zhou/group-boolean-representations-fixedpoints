# 全局邻域覆盖与同世界集完整自同构群：定向原源核查

状态：completed — 有界原源审查完成，**未取得适用的同Ω完整群保持覆盖转换**。原数学问题未解决；本报告不声称反例、学界开放或一般不可能性。

## 1. 结论先行

1. 找到真正把**任意、非单调 classical neighborhood 语义**与**全局存在模态 E**放在同一语言中的原文：van Benthem–Bezhanishvili–Enqvist–Yu (2017), §7.6，期刊 p141。不是从题名或对偶猜测。Pacuit 作者书稿 §3.1，p99，也逐条给出精确成员语义 □ 与全局 [A]。
2. 因此“对每个赋值 p，都有某世界满足 □p”可以严格读成扩展语言中的 frame validity `F ⊨ E□p`。这是依据原文语义的**本次直接释义**，不是作者命名的 coverage 公理，也不是新的覆盖生产步骤，更不是强完备性/同群表示定理。
3. 真正取得的同世界集变换是 van Benthem–Pacuit (2011) 的 evidence addition/removal。但其 evidence 模型要求每世界 `∅∉E(w)`；许可的添加也要求所添真值集非空。它们保留 W，却不能在原有受限模型内覆盖包含 ∅ 的整个 P(W)，原文亦没有支付完整 AutΓ 的逆包含。
4. HKP2009 的 ultrafilter extension 确有任意 neighborhood frame 的具体定义及态射运输证明。**不能粗略写成“有限情形也必增世界”**：在有限 Ω 经主超滤子识别后，它恢复原结构，而不是补覆盖。这一点是定义的直接有限特化，非原文新增覆盖结论。
5. 没有在已核读的高相关段落中找到直接研究 `∀A⊆Ω ∃i∈Ω:A∈N(i)` 的表示/转换定理，也没有找到以实际输入群 G 为目标、同 Ω 且完整环境 Γ 逆包含已付的构造。不得将上面语义表达改名为下一条“待证明覆盖化路线”充作成果。

## 2. 审查合同与继承边界

原题实际读取：`/home/azureuser/q2fpf-next/fpf-original-only-after-30eb7c8e/STATEMENT.md`。Ω 有限非空，Γ=Sym(Ω)，G≤Γ 非平凡；已有任意单个 f:PΩ→PΩ，完整 SymΓ(f)=G；可自由弃换所有行，求同 Ω、每行非空且完整群字面 G 的 h。

继承已付接口：`N_f(i)={A:i∈f(A)}`，AutΓ(Ω,N_f)=SymΓ(f)，全行非空恰为 `⋃_i N_h(i)=PΩ`。本报告不重证这份索引转置，不把它记作新的存在性进展。

起点原源 BBG2022：DOI https://doi.org/10.46298/LMCS-18(3:4)2022 ，原文 https://lmcs.episciences.org/9870/pdf ，作者源 https://arxiv.org/src/2106.01628v5 。既有文件位于只读 sibling `boolean-algebra-operators/`。此次直接重读作者 TeX `dualities-n-frm-LMCS-submission-final.tex` 400–442 行（尤其416–439）以及原文 bibliography 文本1940–2059行，只作入口/引用链，不复核或宣称新证明其对偶。

所有新增材料在当前目录；旧库未改。仅联网取源、源文本提取/检索、原页图像与hash。没有数值、群/候选枚举、数学计算搜索、Lean/CAS、外部推理服务、作者联系或嵌套委派。

## 3. 核读原源及完整适用合同

### A. Pacuit：明确区分任意 □ 与全局模态，而后续完备性切换到受限类

- Eric Pacuit, *Neighborhood Semantics for Modal Logic*，出版书 DOI https://doi.org/10.1007/978-3-319-67149-9 。
- 作者入口 https://pacuit.org/modal/neighborhoods/ 明确链接 Preliminary Version： https://pacuit.org/files/nbhd-v6-PENULTIMATE.pdf 。
- 本地 `pacuit2017-penultimate.pdf`，174 PDF页；题页写 **Draft, March 21, 2017**。以下页号均是该作者稿印刷页号，不冒称终版分页。
- SHA256 `b791d9e4513772d029c59ebb3bd9a4b41ce4f026efca8520cb2f96d40c19fb0e`。
- 实读：题页/目录；§3.1–§3.1.1，印刷pp98–103，提取文本4893–5134行；§3.5.2的 addition/removal pp136–138，6884–6988行。原页图核 p99（PDF102），`pacuit-p99.png`。未通读全书，未独立验证全部完备性证明。

**原文定义。** 对任意 neighborhood model `(W,N,V)`（W非空），p99逐条给出：

`M,w ⊨ [A]φ iff ∀v∈W, M,v⊨φ`；
`M,w ⊨ □φ iff [[φ]]_M∈N(w)`。

语言可以有 nominals，但去掉 nominals 的片段已含 □、[A]；不需要给世界加名字。p99定义存在对偶 `⟨A⟩φ=¬[A]¬φ`。

**直接释义（自推，不归给作者的新定理）。** 令 E=⟨A⟩，按 frame validity 对任意赋值量化；因为命题变元 p 可取任意子集 A⊆W，

`F⊨E□p ⇔ ∀A⊆W ∃i∈W: A∈N(i)`。

这里只增加一个语言表达。外层 `∀V` 不能删去或换成某个选定赋值；内层存在世界不能换成每世界存在邻域。□必须是精确成员语义，不能替成后文“有子邻域支持”的单调模态。

**限制。** §3.1.1随即明确改为 monotonic neighborhoods，语义为 `∃X∈N(w):X⊆[[φ]]`。公理表含 Cons（排除空证据）和 AN；p101列出的模型类同时要求 `∅∉N(w)`、`W∈N(w)`，canonical carrier 是最大一致集的 RA-等价类（文本5030–5050），不是给定Ω。p103 Theorem3.5在稿中表述为 EMA 对 consistent, monotonic frames sound/strongly complete；本报告不把这句话扩张成任意覆盖类定理，也不据此尝试解除该节明写的额外模型条件。该节不存在输入f、同Ω重选以及完整AutΓ结论。

**可付/缺项。** 可付精确的全局模态解释和后继原源导航；同Ω受约束代表及完整群保持均未付。

### B. Instantial Neighbourhood Logic：原始论文中的非单调+全局 E 段落

- Johan van Benthem, Nick Bezhanishvili, Sebastian Enqvist, Junhua Yu, *Instantial neighbourhood logic*, Review of Symbolic Logic 10(1) (2017), 116–144.
- DOI https://doi.org/10.1017/S1755020316000447 。
- 成功原文 https://pure.uva.nl/ws/files/16432369/instantial_neighbourhood_logic.pdf ；本地 `instantial2017.pdf`，30 PDF页（含仓储封面）。封面标 Final published version，内页为期刊排版；OpenAlex标 submittedVersion 不优先于实物。
- SHA256 `56aec8f75e3879220196e5a3a08fe5e4e29f94600469413102563b9fff0e6f46`。
- 实读：期刊p124全局模态语义及 Proposition3.7/相邻论证（文本468–491）；**§7.6，p141，文本1402–1417**；该页已图核，`instantial-p141.png`。未独立复核全文INL完备性、复杂度或其全部翻译。

**原文合同。** §7.6明确讨论“usual neighborhood semantics for weaker classical modal logics, where monotonicity is not built in”。其备选 instantial 语义要求某 `Z∈N(w)` 满足 **Z=V(φ)**，并且每个 `V(ψ_i)∩Z≠∅`。原文随后给出到非单调基本模态语言加全局存在模态的翻译：

`□(ψ₁,…,ψₙ;φ) ≡ □φ ∧ E(ψ₁∧φ) ∧ … ∧ E(ψₙ∧φ)`。

若再假设**每个世界都以整个domain为邻域**，才可反向定义 `Eφ` 为该instantial语言的 `□(φ;⊤)`。全部这些语义/翻译均在所给模型上解释，不是重造模型。

**不可混淆。** 额外假设是 `∀w:W∈N(w)`，只规定同一个输入W的一列世界，不是 `∀A∃w:A∈N(w)`。p124 Proposition3.7说全局模态不能由该文主要INL语言定义；那是该语言的表达力结论，并不是§7.6已经显式加入E的语言不能表达本目标。反之§7.6的翻译也不声称构造任何满足E□p的frame，更不声称保持完整自同构群。

**可付/缺项。** 取得真正同精确成员语义且显式讨论全局E的研究原文；未找到同一全局覆盖条件的命名/表示定理，未付任何覆盖生产或AutΓ转换。

### C. van Benthem–Pacuit：实际同 W 的添加/删除，但模型端点冲突及完整群缺口仍在

- Johan van Benthem and Eric Pacuit, *Dynamic Logics of Evidence-Based Beliefs*, Studia Logica 99 (2011), 61–92.
- DOI https://doi.org/10.1007/s11225-011-9347-x 。
- 作者原文 https://pacuit.org/api/files/pubs/journal/dynevbel.pdf ，本地 `dynamic2011.pdf`，32 PDF页，期刊排版。
- SHA256 `b5166093c4c0b091c800bdf40d30a39eb7b31f5b821094aa7c1b82c1667d0865`。
- 实读：§2 pp62–64，文本65–159；Definition4.3及其执行前提 pp70–71，415–434；Definition4.9 pp77，663–679。原页图核 Definition2.1/Cons/Triv p63（`dynamic-p63.png`）。没有独立核验全篇动态逻辑完备性。

**全部有关模型假设。** §2说明主要取有限、单agent模型；Definition2.1载体W非空，E⊆W×P(W)，另有valuation V。紧接定义明确要求 `(Cons) ∀w ∅∉E(w)`、`(Triv) ∀w W∈E(w)`；E(w)不必向上封闭。文章主要研究uniform models，但Definition4.3/4.9本身写作一般evidence model。

**原文变换。** 对L₁中的公式φ，Definition4.3：

`W⁺=W, V⁺=V, E⁺(w)=E(w)∪{[[φ]]_M}`。

执行前提为 `Eφ`，即 `[[φ]]_M≠∅`（p71）；这使添加仍合法。Definition4.9：

`W⁻=W, V⁻=V, E⁻(w)=E(w)\{X:X⊆[[φ]]_M}`，

执行前提 `¬Aφ`，即真值集不是全W。

**适用审计。** 同W这一个条件原文明付。但合法输出仍排除∅为邻域，因此在原有evidence模型类中不能支付本目标的A=∅行。文章的evidence模态是 `∃X∈E(w):X⊆[[φ]]`，不是任意精确成员□；也不能从该模态的逻辑等价恢复原E。

**完整群方向（条件性自推，不归给原文）。** 若把添加公式的真值集直接记作X，并额外已知每个g∈G都满足gX=X，则由g运输集合成员可推出 `G≤AutΓ(E⁺)`。这只是一边包含。框架的AutΓ(E)不含对V的保持要求，因此不能仅因X由含原子赋值的公式定义就自动认定它G不变。所核定义及相邻逻辑论证没有给出 `AutΓ(E⁺)≤G`，亦没有选择X以实现完整群的定理。删除同理不能凭“自然”写成完整群相等。

**可付/缺项。** 真实同载体操作已定位；全覆盖在其模型类内端点冲突；完整Γ逆包含未付。此排除只针对这些原源操作/受限类，不排除原题允许的任意重选全部行。

### D. HKP2009：精确frame morphisms与ultrafilter extension；有限情形不是覆盖化

- Helle Hvid Hansen, Clemens Kupke, Eric Pacuit, *Neighbourhood Structures: Bisimilarity and Basic Model Theory*, LMCS 5(2:2) (2009), 1–38.
- DOI https://doi.org/10.2168/LMCS-5(2:2)2009 ，全文 https://lmcs.episciences.org/1167/pdf ，arXiv https://arxiv.org/abs/0901.4430 。
- 本地 `hkp2009.pdf`，38 PDF页；SHA256 `87feb9680648b02f1de455c1e92910e421b2970684939297c817e7d49dd2f480`。
- 实读 Definition2.4/2.5及Lemma2.6，文本227–261；Definition4.19/4.20、Remark4.21、Lemma4.22及其证明、Proposition4.23/Lemma4.24、后继饱和性段落，pp24–27，1260–1408行。图核p25（`hkp-p25.png`）。Lemma4.22的证明片段实际读到；未宣称全部模型论主定理已独立验证。

**原文合同。** `(S,ν)`任意neighborhood frame；精确模态成员语义；frame bounded morphism `t:S₁→S₂` 要求所有s,X满足 `t⁻¹[X]∈ν₁(s) ⇔ X∈ν₂(t(s))`。若谈models再加valuation保持，不能与未着色frame的完整Aut混用。

Definition4.20 给出 `Mᵘ=(Uf(S),μ,Vᵘ)`，

`Û={u:U∈u}`, `b(U)={s:U∈ν(s)}`, `μ(u)={Û:U⊆S,b(U)∈u}`。

Lemma4.22：任意两个neighborhood models之间的bounded morphism f，诱导 `fᵘ=Uf(f)`，仍为它们ultrafilter extensions之间的bounded morphism。无额外单调假设。这证明态射运输，不是任意新结构与旧结构在同Γ中完整Aut相等。

**有限特化（直接自推，仅作排除修正）。** S有限非空时，每个超滤子唯一为主超滤子 `u_s`。证明只用有限交：若没有singleton属于u，则所有singleton补集在u，其有限交为空，违反超滤子公理；有singleton则u就是相应主超滤子。故 `j:s↦u_s` 为双射、`Û=j[U]`，并且

`Û∈μ(u_s) ⇔ b(U)∈u_s ⇔ s∈b(U) ⇔ U∈ν(s)`。

因此沿j把extension拉回**给定S**，每个ν(s)原样恢复。它确实不会改变完整Aut，但也不会把未覆盖的原输入变成覆盖输入。不能说有限情形也必真增世界；准确缺口是没有产生新覆盖。一般无限情形载体是Uf(S)，也未给定原题要求的同Ω转换。

**可付/缺项。** 精确原源术语及extension的实际合同已核；作为覆盖生产者不适用。原源的modal saturation/behavioural equivalence也不替代实际完整自同构群。

### E. 下载但只作导航的来源

Helle Hvid Hansen, *Monotonic Modal Logics*, 2003 thesis；BBG直接给的稳定原文 https://eprints.illc.uva.nl/id/eprint/108/2/PP-2003-24.text.pdf 。本地 `hansen2003.pdf`，115 PDF页；SHA256 `4ff94ba3308db0eb017a8c12a04b68d3e9d41b01c3d147fef99e4243693828f7`。只实读§10 simulation导言（文本4507–4571，印刷pp92–93附近），确定该段谈逻辑模拟/向normal模型翻译而非所需全局覆盖。没有核读其Propositions10.19/10.32/10.33，不对这些定理作已验证的载体或群结论。

HKP作者源压缩包 `hkp2009-source.tar` 来自 https://arxiv.org/src/0901.4430 ，SHA256 `c81034a6ded2c8987ef665ece23f9981cd25b97648d471795a0fe36bf1b4a290`。取得未解包/未读；所有HKP定位来自期刊PDF的实际提取文本，不能说已核作者TeX。

## 4. 搜索范围与没有取得的东西

详见 `SEARCH_LEDGER.md`，保留每组搜索原始HTML/XML/JSON、作者入口及每次主要下载的 `.fetch.json`。Google返回JS/跳转壳，Bing RSS多为无关结果；改用OpenAlex短页结果及作者引用链。无用搜索结果不算“未有文献”的证据；数据库结果也不是数学原源。

此次可靠引用链：BBG bibliography → Pacuit作者书稿/作者论文列表 → arbitrary semantics + universal modality / dynamic evidence；精确全局E检索 → INL期刊§7.6；Pacuit → HKP具体extension原文。不是穷尽BBG所有forward citations，也不是完整全文语料检索。

没有取得：以 `∀A∃i` 为明确目标的same-carrier coverage表示定理；给定actual G的relative representation定理；覆盖转换后所有σ∈Γ的逆包含证明。不得据此推出学界开放。未重搜Boolean网络周期/消元、HPR标量闭包；未将Kripke seriality、每世界N(i)非空、∅排除、supplementation、对偶、变载体cover或full-faithful embedding顶替目标。

## 5. 交付与核验分层

- 主报告：本文件；检索边界：`SEARCH_LEDGER.md`。
- 原文PDF、提取txt、作者页面、检索原始响应、下载metadata与四张已核读页图在本目录。
- `source-locations.json`：具体页/行/图证与只读继承源hash，区分取得、局部阅读和图核。
- `SHA256SUMS`：所有当前证据文件（不含清单自身及其验证日志）hash；完成时实际运行 `sha256sum -c SHA256SUMS`，记录在 `VERIFICATION.txt`。

**最终支付状态：仅更准确的原源定位和适用性边界。没有新的存在性生产步骤，没有证明或反例，没有形式化变更。**
