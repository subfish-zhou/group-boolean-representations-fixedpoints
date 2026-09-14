# Q2 接班研究全文：内容选择与主题索引

> 本页是首轮242原件的来源账。后续找回的三份参考、补充原文及紧凑历史恢复见 [HISTORY_SUPPLEMENT.md](HISTORY_SUPPLEMENT.md)；旧“未定位／未迁”说明按这一后续账更新，不倒改原始文稿。

**这是选择性全文保全，不是新数学验收，也不是旧资料删除许可。** 原Q2的另一析取与纯Q2fpf加强式分开：一般安全exact单表在所引审计中仍未闭，没有已成立的原题全安全域反例。

## 阅读与证据规则

- 每份原文按内容SHA-256保全；`CLOSED/PASS/FINAL/active`保留为历史文字，不能当当前结论、执行授权或新数学PASS。
- `paper reviewed`只指有原字节SHA定位的历史审查文本（可能接受、限定或拒绝）；须读其判词。`unreviewed`表示这里不授予完整数学审定；`failed template`只否定所列模板，绝非原题反例。所有文件本轮均未重证。
- 原稿中的绝对路径、源码引用和历史命令未改数学原文；清单记录`historical_path`。它们不是当前构建依赖，不应照旧命令执行。用本索引/JSON按原始ID、路径、citation查找新相对位置。
- `research/sources/`中的历史Lean仅为条件接口、未完成skeleton等对照原件，不加入生产构建。JSON里的degree6和FBGE是科学记录，不是本轮运行结果。
- 不迁整套25册、1709全文库或CAS；也没有任意文件数上限。只选人工锚点、最强正向原证明、必要审定对照和明确模板反例。

## 实际交付与锚点对账

- 原件共 **242** 种内容、**2,275,531** 字节：新复制 **219** 份／**1,977,167** 字节；另复用既有 **23** 份 `notes/A01..A23.md`，未改写、未重复复制。
- 另有1份明确非原样的[E1540保全说明](sources/E1540-PRESERVATION.md)，4,696字节；`sources/`合计 **220** 文件／**1,981,863** 字节。
- **28路线、11补充主题**均有逐条处置；人工引用总计 **164次／139个不同路径**，不是164篇证明。
- 路线116次：112次指向完整原件；1个目录锚点展开为五份完整定向报告；3次旧状态/EXIT明确不迁。
- 补充48次：46次指向完整原件；E0248运行输出不迁；E1540仅身份/失败机理说明，不迁生成式证明全文。**不能把11主题有账说成每个锚点都已全文迁入。**
- 选中的原件恢复缺失0、散列不符0、配置的凭据模式命中0。扫描不是对未知秘密格式的绝对保证。未运行构建、数学计算/枚举或Git/GitHub；未删除旧件。
- 逐项title/status/source_sha/target_sha/原样标记/理由/来源读取等级见 [SOURCE_SELECTION.json](SOURCE_SELECTION.json)。输入实际位于旧 `audits/papers/PAPER_NOTES_INDEX.json`，不是不存在的 `papers/PAPER_NOTES_INDEX.json`。

## 必读主干（不要再从过弱摘要重启）

- [QT普通源四色的完整证明；不是实际根旗/边四色已降二色](sources/b59e3485955a-INCIDENCE_INPUT.md)
- [旧强输入遗漏与scope修正](sources/680801df7c89-COVERAGE_REVIEW.md)
- [同Ω安全exact二闭包的原构造](sources/7921e1df8ed2-ACTUAL_EXISTENCE_AFTER_SIX_MERGERS.md)
- [安全C内exact到另一Γ-exact表的存在桥](sources/6decf5ecda36-CLOSED_AMBIENT_PROJECTION.md)
- [C=G²与全部非传递/传递非本原G<C剩余](sources/ca6a94edba6f-NONPRIMITIVE_REMAINDER_INPUT.md)
- [非互素有限阿贝尔仿射相对三色：完整纸面稿](notes/A06.md)
- [同SHA父纸面审查；不是新Lean或任意Boolean实际化](sources/82c43e5bf408-PARENT_REVIEW.md)
- [ReverseTail/reduced-list与strict-W更强出口的区别](sources/e495bb2e6d52-Q2fpf_post_Clmap_reduced_list_global_proof_tree_zh.md)
- [exact-W master的首缺仅在该子目标内](sources/eec3fa2210fa-q2fpf_exactW_current_master_audit_zh.md)
- [Scott whole-strip局部full base的准确范围](sources/6c67b484eb3b-q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_audit_zh.md)
- [frame的A5² top/base模板反例](sources/fdeb52276511-q2fpf_Scott_frame_compiler_adversarial_audit_zh.md)
- [actual quotient、outer frame和共同transporter的缺口](sources/d8e7a7e10c60-q2fpf_joint_outer_frame_absorption_audit_zh.md)
- [SZC八点局部补零明确反例全文](sources/ab47bd8c188d-szc-theory.md)
- [原Q2另一析取：保留文献与分类依赖，不偷换FPF](sources/26e18fe9427d-LITERATURE_BRIDGE_REVIEW.md)

## 主题入口

- [R01 位移等价、端点与全固定源规范化](#r01)
- [R02 单零轨道、互补负载路径与冻结池反例](#r02)
- [R03 边界层、九轨道库存、folded中层及全层组装](#r03)
- [R04 三表／六种规范合并与coatom抽取](#r04)
- [R05 实际包络、正规化子三色与逃逸](#r05)
- [R06 相对着色、正规core压缩与阿贝尔仿射终点](#r06)
- [R07 本原终点与分类来源边界](#r07)
- [R08 二闭构造、最小安全群及相对→全环境投影](#r08)
- [R09 四色规范关联QT、R固定及连通边工具](#r09)
- [R10 互补覆盖、双掩码、星交换及可逆位重编](#r10)
- [R11 逐行自然重编码、秩掩码、zeta及统一编译器](#r11)
- [R12 功能图、全固定循环、迭代幂与安全复合](#r12)
- [R13 源搬迁、路径包、局部轨道手术与标记运输](#r13)
- [R14 完整安全乘积、枚举公式与Möbius正性](#r14)
- [R15 概率预算、循环损失与联合模](#r15)
- [R16 Boolean环、安全消失理想与分离多项式](#r16)
- [R17 实值循环流、平均边界、支撑极小与符号舍入](#r17)
- [R18 全位证书、森林翻色与安全子句](#r18)
- [R19 Boolean子代数、正规轨道并域和固定源面替换](#r19)
- [R20 坐标依赖图与简单Boolean扩张](#r20)
- [R21 完整非传递：切片相对独立、子直积与跨轨道耦合](#r21)
- [R22 完整传递非本原：块运输、核像及删点带根族](#r22)
- [R23 辅助关系、响应图、末端选择及典范压缩](#r23)
- [R24 全安全最小群、交换净损与共轭重选](#r24)
- [R25 实际反例方向与双五点重复校准](#r25)
- [R26 原Q2另一析取：可移动函数不动点](#r26)
- [R27 文献桥、源规格与closure不等于单表](#r27)
- [R28 运行失败、恢复稿、无实质回稿与停止状态](#r28)
- [X01 exact-W 与 complement-minus：完整语义桥，不是一般 producer](#x01)
- [X02 reduced-list / ReverseTail 与 strict-W 过强出口分离](#x02)
- [X03 Scott whole-strip / almost-simple abstract twist bank](#x03)
- [X04 normalizer quotient / FOMC 的实际商载体与共同 transporter](#x04)
- [X05 RPP / HET / W-NEST：条件修补与循环出口](#x05)
- [X06 QCert API 与 RC/RD/REL/PRE/ASM action-family 分账](#x06)
- [X07 Q2B2 早期no-no链：有用实现与隐藏witness边界](#x07)
- [X08 巨大n=5任意子群分类尝试：真漏原件，非成功Lean](#x08)
- [X09 degree6完整FPF有限证据与strict-pointed边界](#x09)
- [X10 natural-four/C5 incidence、trade 与 DP Hall 子机制](#x10)
- [X11 论文版本缺口：Q2fpf final→FINAL2 与G1/Q3草稿](#x11)

## 原23份纸面稿与少量父核对照

- **A22** · [幂零三色递归与真实 D-refined FPF 扩域：独立纸面审定](notes/A22.md) — unreviewed；原路径 `q2fpf-next/nilpotent-three-paper-audit.md`。
- **A06** · [非互素阿贝尔仿射相对三色：移除互素性的完整纸面证明](notes/A06.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/noncoprime-affine-three/PAPER_RESULT.md`。
- **82c43e5bf408** · [非互素阿贝尔仿射相对三色：父会话纸面复核](sources/82c43e5bf408-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/noncoprime-affine-three/PARENT_REVIEW.md`。
- **A23** · [次正规—正规化子幂零商扩域：独立纸面审定](notes/A23.md) — unreviewed；原路径 `q2fpf-next/normalizer-extension-paper-audit.md`。
- **A07** · [标准超可解作用的相对三色：结构归约与边界](notes/A07.md) — unreviewed；原路径 `q2fpf-next/relative-supersolvable-three/PAPER_RESULT.md`。
- **A17** · [有限超可解置换作用的普通三色刚性：独立结构审定](notes/A17.md) — unreviewed；原路径 `q2fpf-next/supersolvable-three/PAPER_AUDIT.md`。
- **A14** · [一般 Q2fpf：不交陪集到完整 Boolean 损失的算子连接](notes/A14.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-coset-budget/PAPER_RESULT.md`。
- **cfa0e3b21ce4** · [陪集算子稿：父审定](sources/cfa0e3b21ce4-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-coset-budget/PARENT_REVIEW.md`。
- **A15** · [一般 Q2fpf：临界交换平台的直接审查](notes/A15.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-critical-exchange/PAPER_RESULT.md`。
- **A04** · [一般 Q2fpf：真实立方体上的反向弧联动审计](notes/A04.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-cube-arcs/PAPER_RESULT.md`。
- **A03** · [一般 Q2fpf 直接预算：候选比例界的实际 Boolean 反例](notes/A03.md) — paper reviewed（历史限定）；failed template；原路径 `q2fpf-next/unrestricted-fpf-direct-budget/PAPER_RESULT.md`。
- **0cb415b9f521** · [直接预算稿：父审定与候选撤回](sources/0cb415b9f521-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-direct-budget/PARENT_REVIEW.md`。
- **A08** · [完整 exact 常数项正性：一次直接构造尝试及其实际阻断](notes/A08.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-exact-enumerator/PAPER_RESULT.md`。
- **c8b4ffd3571c** · [exact枚举任务回稿：父审及范围纠偏](sources/c8b4ffd3571c-PARENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-exact-enumerator/PARENT_REVIEW.md`。
- **A10** · [一般 Q2fpf：非局部交换与全新对称控制](notes/A10.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-exchange/PAPER_RESULT.md`。
- **A02** · [完整合法空间内的一般 Q2fpf 合成尝试](notes/A02.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-global-synthesis/PAPER_RESULT.md`。
- **ef238649fd7b** · [全空间证书稿：父审与新增锚引理](sources/ef238649fd7b-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-global-synthesis/PARENT_REVIEW.md`。
- **A05** · [一般 Q2fpf：本轮最小反例尝试（未闭合）](notes/A05.md) — unreviewed；failed template；原路径 `q2fpf-next/unrestricted-fpf-global-truth/PAPER_RESULT.md`。
- **A18** · [一般 Q2fpf：真实补集伙伴与同步功能图手术](notes/A18.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-orbit-surgery/PAPER_RESULT.md`。
- **A11** · [一般 Q2fpf：完整群星门与低秩细化的独立核验、达成问题](notes/A11.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-packed-star/PAPER_RESULT.md`。
- **A20** · [完整奇偶半部的相对 exact–FPF 替换：直接攻关记录](notes/A20.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-parity-replacement/PAPER_RESULT.md`。
- **A12** · [一般 Q2fpf：被动赋值的直接尝试与未闭合点](notes/A12.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-passive-conditioning/PAPER_RESULT.md`。
- **503c50bbd7b8** · [被动条件化稿：父审定](sources/503c50bbd7b8-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-passive-conditioning/PARENT_REVIEW.md`。
- **A21** · [一般 Q2fpf：逐位副本的实际准备审计](notes/A21.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-pointed-controller/PAPER_RESULT.md`。
- **A09** · [一般 Q2fpf：完整旗关联的全局推进记录](notes/A09.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-rank-profile-noncover/PAPER_RESULT.md`。
- **ce81375898d2** · [完整旗损失稿：父审定](sources/ce81375898d2-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-rank-profile-noncover/PARENT_REVIEW.md`。
- **A01** · [一般 Q2fpf：全表上下文控制的可逆重编码](notes/A01.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-reversible-recoding/PAPER_RESULT.md`。
- **A13** · [安全零纤维标记合并：本轮证明记录](notes/A13.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-safe-fibre-code/PAPER_RESULT.md`。
- **A19** · [从安全锚出发的同步证书增广：批量依赖的直接尝试](notes/A19.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-fpf-witness-augmentation/PAPER_RESULT.md`。
- **d678255879f2** · [同步证书增广稿：父审](sources/d678255879f2-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-fpf-witness-augmentation/PARENT_REVIEW.md`。
- **A16** · [实际内部层 locality 障碍与同载体非局部链：独立核验](notes/A16.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-locality-boundary/PAPER_RESULT.md`。

<a id="r01"></a>
## R01　位移等价、端点与全固定源规范化

**历史范围：** 已证工具；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 位移双向保完整对称群，u逐行非空等价h无不动点；固定源链的准确一般式是Sym(N_Gq)=Sym(q)∩K₀，而非对任意G等变q保原群；已有exactG输入时K₀包含G，故保群。
**首缺/边界：** 规范化不消除全部移动源上的零／loop；不能由固定源完成推断全表FPF。

- **522e01eb1de0** · [Q2fpf 继续研究：单零轨道反例与互补负载搬运](sources/522e01eb1de0-RESULTS.md) — unreviewed；failed template；原路径 `q2fpf-next/RESULTS.md`。
- **27c1fa86f379** · [一般Q2fpf第一轮：父会话纸面验收与后继](sources/27c1fa86f379-UNRESTRICTED_FIRST_ROUND_REVIEW.md) — unreviewed；原路径 `q2fpf-next/UNRESTRICTED_FIRST_ROUND_REVIEW.md`。
- **680801df7c89** · [Q2fpf有限正向输入覆盖审查（冻结报告）](sources/680801df7c89-COVERAGE_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T222221Z/coverage/COVERAGE_REVIEW.md`。

<a id="r02"></a>
## R02　单零轨道、互补负载路径与冻结池反例

**历史范围：** 模板失效＋条件已证；非原题反例
**已存局部结论（转述旧审计，非本轮验收）：** SZC一般为假：实际全域表的每种合法单轨道补值都引入额外坐标对称。互补搬运在非中层和明确隔离条件下给实际exact FPF；PairPaths两个条件正引理已据历史验收接通。固定互补池即使联合重选也可饱和失败。
**首缺/边界：** 原表示性不保证标记隔离、路径有空出口；自互补中层不能伪造第二独立槽。负例只否定冻结池／局部模板。

- **522e01eb1de0** · [Q2fpf 继续研究：单零轨道反例与互补负载搬运](sources/522e01eb1de0-RESULTS.md) — unreviewed；failed template；原路径 `q2fpf-next/RESULTS.md`。
- **05b2e92063f1** · [第二批独立验收与续推](sources/05b2e92063f1-SECOND_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/SECOND_BATCH_AUDIT.md`。
- **1e16a898f052** · [单零轨道补值猜想 SZC 的九点仿射平面反例](sources/1e16a898f052-SZC_AFFINE9.md) — unreviewed；failed template；原路径 `q2fpf-next/SZC_AFFINE9.md`。
- **37bd9710ca9a** · [第三批父会话验收](sources/37bd9710ca9a-THIRD_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/THIRD_BATCH_AUDIT.md`。
- **ca1720bcfff9** · [SZC 九点反例独立敌对审计](sources/ca1720bcfff9-affine9-audit.md) — unreviewed；failed template；原路径 `q2fpf-next/affine9-audit.md`。
- **ceb634b597a9** · [互补 payload 的同秩标记碰撞：两条可闭合路径与真实的饱和障碍](sources/ceb634b597a9-rank-collision-research.md) — unreviewed；原路径 `q2fpf-next/rank-collision-research.md`。
- **c5d84e4103cb** · [SZC 的实际反例：三维二进制立方体上的单零轨道](sources/c5d84e4103cb-szc-adversarial.md) — unreviewed；failed template；原路径 `q2fpf-next/szc-adversarial.md`。
- **ab47bd8c188d** · [SZC 的严格 Boolean 反例：八点仿射超平面三种补值全坏](sources/ab47bd8c188d-szc-theory.md) — unreviewed；failed template；原路径 `q2fpf-next/szc-theory.md`。

<a id="r03"></a>
## R03　边界层、九轨道库存、folded中层及全层组装

**历史范围：** 条件已证＋模板失效；无界一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** singleton/co-singleton清零及四边界层规范化；九源轨道双层修复；folded三槽中层修复；n≤5真实FPF终点；AllLayer存在性在全部内部非中层源商≤9、中层folded源商≤3下成立。
**首缺/边界：** 一般群未必满足库存界。rank-two稿的六点结论只针对零行限二元源的修复，不是完整degree-six定理；可逆邻面门的非空性被实际十六点模板否定。

- **63e304c3bb9a** · [第八批父会话验收：全层组装与D-refined交换商](sources/63e304c3bb9a-EIGHTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/EIGHTH_BATCH_AUDIT.md`。
- **cc3fe6ad279b** · [第四批验收与无条件边界层正规化](sources/cc3fe6ad279b-FOURTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/FOURTH_BATCH_AUDIT.md`。
- **791b2970601e** · [第七批：中层完整修复、四点终点与统一低次数结论](sources/791b2970601e-SEVENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/SEVENTH_BATCH_AUDIT.md`。
- **3a68d6c0e21f** · [第六批验收：完整双层修复与五点 Q2fpf](sources/3a68d6c0e21f-SIXTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/SIXTH_BATCH_AUDIT.md`。
- **82d545ad153c** · [自互补零轨道的跨秩修复：实际邻面空间与可逆局部门障碍](sources/82d545ad153c-middle-rank-research.md) — unreviewed；原路径 `q2fpf-next/middle-rank-research.md`。
- **86177ab31655** · [rank-two 全层开放修复：九源轨道定理、五/六点全解与真正的计数边界](sources/86177ab31655-rank-two-full-layer.md) — unreviewed；原路径 `q2fpf-next/rank-two-full-layer.md`。
- **786a14f7dfb5** · [singleton 零层的全层开放修复：总可行，而且只须修改零行](sources/786a14f7dfb5-singleton-full-layer.md) — unreviewed；原路径 `q2fpf-next/singleton-full-layer.md`。

<a id="r04"></a>
## R04　三表／六种规范合并与coatom抽取

**历史范围：** 条件已证；固定模板失效；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 三表任意两张共同群G；六候选任意两群交G；coatom或适当覆盖数界可抽取exact单表；相关阶乘积与六群和界成立。
**首缺/边界：** 两两交G不推出某张群G；固定六选一普遍成功已被八点平移表否定，但同表有QT安全出口。极小零域中的严格六群尚未被排除。

- **5b582c09087c** · [极大真子群的直接 FPF 定理](sources/5b582c09087c-COATOM_RESULT.md) — unreviewed；原路径 `q2fpf-next/COATOM_RESULT.md`。
- **71cac3efe802** · [固定代数链后的三值缩并：实际范围校准](sources/71cac3efe802-ROW_MERGE_FACTS.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/ROW_MERGE_FACTS.md`。
- **0de40cdbc2c6** · [六种规范合并：已验基线与局部极值范围](sources/0de40cdbc2c6-CANONICAL_MERGE_VERIFIED_BASELINE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CANONICAL_MERGE_VERIFIED_BASELINE.md`。
- **ca6ba3becaf6** · [三种全局 loop 替换：pairwise meet、coatom 与实际端点包络推广](sources/ca6ba3becaf6-three-patch-meet-audit.md) — unreviewed；原路径 `q2fpf-next/three-patch-meet-audit.md`。
- **2268cb9f6aa0** · [原一般同载体问题：已验正向核心](sources/2268cb9f6aa0-POST_DEPENDENCY_FULL_GENERAL_POSITIVE_CORE.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/POST_DEPENDENCY_FULL_GENERAL_POSITIVE_CORE.md`。

<a id="r05"></a>
## R05　实际包络、正规化子三色与逃逸

**历史范围：** 结构定理已证；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 交换商、正规幂零商、次正规＋正规化子商幂零，再到标准超可解商的真实FPF入口已有历史Lean验收；H幂零可用正规化子条件，不额外要求G正规；普通超可解忠实作用存在一个刚性三色。
**首缺/边界：** 任意Representable尚未给这些结构资格。仅交正规化子为G不能排除非次正规自正规化扩群。

- **d771da7b6116** · [第十一批验收：标准超可解群性质、普通三色与实际FPF接入探针](sources/d771da7b6116-ELEVENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/ELEVENTH_BATCH_AUDIT.md`。
- **47d2b6f290d1** · [第十批验收：正规化子着色与次正规逃逸](sources/47d2b6f290d1-TENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/TENTH_BATCH_AUDIT.md`。
- **1c597b396fc0** · [第十二批：超可解正规化子商完整FPF入口终验](sources/1c597b396fc0-TWELFTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/TWELFTH_BATCH_AUDIT.md`。
- **61b4d38c3cc0** · [已付代数范围：三色生产与正规化子逃逸](sources/61b4d38c3cc0-ALGEBRAIC_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T220841Z/ALGEBRAIC_INPUT.md`。
- **78346d582685** · [限制像资格与正规化子停滞：父核](sources/78346d582685-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T225456Z/PARENT_REVIEW.md`。
- **A23** · [次正规—正规化子幂零商扩域：独立纸面审定](notes/A23.md) — unreviewed；原路径 `q2fpf-next/normalizer-extension-paper-audit.md`。

<a id="r06"></a>
## R06　相对着色、正规core压缩与阿贝尔仿射终点

**历史范围：** 分域已证；去互素纸面已闭；一般相对命题未闭
**已存局部结论（转述旧审计，非本轮验收）：** 相对阿贝尔二色；超可解本原相对三色；互素有限阿贝尔V⋊A的相对三色及actual写回、正规正则图表和逐轨道/core入口已有历史Lean验收。非互素有限阿贝尔V,A全域相对三色已有完整纸面稿及父核接受，不能仍列为未解互素余项。
**首缺/边界：** 一般标准超可解相对三色仍卡在core-free、传递非本原厚薄块的全局同步，普通三色不能替代；任意原表不自动有阿贝尔仿射源作用。

- **ba63d4e29786** · [第十五批：逐实际环境轨道与canonical core压缩的FPF验收](sources/ba63d4e29786-FIFTEENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/FIFTEENTH_BATCH_AUDIT.md`。
- **b56add73c55e** · [第十四批：真实仿射对应与内在正规正则结构FPF终验](sources/b56add73c55e-FOURTEENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/FOURTEENTH_BATCH_AUDIT.md`。
- **cb7d7bd65607** · [第十三批：相对着色核心与互素阿贝尔仿射三色终验](sources/cb7d7bd65607-THIRTEENTH_BATCH_AUDIT.md) — unreviewed；原路径 `q2fpf-next/THIRTEENTH_BATCH_AUDIT.md`。
- **A06** · [非互素阿贝尔仿射相对三色：移除互素性的完整纸面证明](notes/A06.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/noncoprime-affine-three/PAPER_RESULT.md`。
- **82c43e5bf408** · [非互素阿贝尔仿射相对三色：父会话纸面复核](sources/82c43e5bf408-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/noncoprime-affine-three/PARENT_REVIEW.md`。
- **A07** · [标准超可解作用的相对三色：结构归约与边界](notes/A07.md) — unreviewed；原路径 `q2fpf-next/relative-supersolvable-three/PAPER_RESULT.md`。

<a id="r07"></a>
## R07　本原终点与分类来源边界

**历史范围：** 已被既有结果覆盖
**已存局部结论（转述旧审计，非本轮验收）：** 现行正向核心列本原Representable→FPF为已付。DVS十项是四个set-transitive加六个proper orbit-equivalent lower actions；七项本地FPF，三项EndCl真扩群排资格；十四项旧分类错位不能当现时缺口。
**首缺/边界：** 本原分支不是当前首缺；缺在非传递G<C及传递非本原G<C。本次仅核状态和来源，不重验Lean分类实现。

- **588279cd44d1** · [R1131：DVS 分类与 orbit closure 的精确逻辑范围](sources/588279cd44d1-R1131_DVS_ORBIT_CLOSURE_EXACT_SCOPE.md) — unreviewed；原路径 `/home/azureuser/R1131_DVS_ORBIT_CLOSURE_EXACT_SCOPE.md`。
- **ca6a94edba6f** · [二闭背景下的完整非本原剩余题面](sources/ca6a94edba6f-NONPRIMITIVE_REMAINDER_INPUT.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/NONPRIMITIVE_REMAINDER_INPUT.md`。

<a id="r08"></a>
## R08　二闭构造、最小安全群及相对→全环境投影

**历史范围：** 已证归约；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 同Ω安全exact G²无需原exact输入；每个全安全最小群夹在G和G²之间。对安全q与二闭C，B=SymΓ(q)∩C≠1可由另一安全q′作为完整Γ群实现；所以安全C-exactG存在与安全Γ-exactG存在等价。
**首缺/边界：** 投影不给原q自动Γ-exact；仍未排除G<L≤G²。C保地面轨道和G二元关系，但不一定正规化G或作用G源轨道商。

- **26e18fe9427d** · [Cameron–Cara 文献桥独立终审](sources/26e18fe9427d-LITERATURE_BRIDGE_REVIEW.md) — unreviewed；原路径 `q2fpf-next/clean-room-rank-redundancy/LITERATURE_BRIDGE_REVIEW.md`。
- **7921e1df8ed2** · [六合并之后：原全域非空 exact 存在性](sources/7921e1df8ed2-ACTUAL_EXISTENCE_AFTER_SIX_MERGERS.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/ACTUAL_EXISTENCE_AFTER_SIX_MERGERS.md`。
- **840e59a0ab05** · [二闭包构造与最小群刚性：已独审正向工具](sources/840e59a0ab05-ORBITAL_CLOSURE_VERIFIED_FACTS.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/ORBITAL_CLOSURE_VERIFIED_FACTS.md`。
- **e9c3b3c745db** · [根子轨道正规形与最小群低旗刚性：独立审查](sources/e9c3b3c745db-ORBITAL_NORMAL_FORM_AND_FIRST_LOSS_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/ORBITAL_NORMAL_FORM_AND_FIRST_LOSS_REVIEW.md`。
- **9dbe700a16f2** · [未用半层的双控制器插入：已独审父核](sources/9dbe700a16f2-UNUSED_HALF_DOUBLE_CONTROLLER_FACTS.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/UNUSED_HALF_DOUBLE_CONTROLLER_FACTS.md`。
- **6decf5ecda36** · [二闭环境下的安全表示投影：结构重启](sources/6decf5ecda36-CLOSED_AMBIENT_PROJECTION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/CLOSED_AMBIENT_PROJECTION.md`。
- **179cba68c297** · [二闭环境安全表示投影：专项独审](sources/179cba68c297-CLOSED_AMBIENT_PROJECTION_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/CLOSED_AMBIENT_PROJECTION_REVIEW.md`。

<a id="r09"></a>
## R09　四色规范关联QT、R固定及连通边工具

**历史范围：** 强正向工具已证；多次重发现已覆盖
**已存局部结论（转述旧审计，非本轮验收）：** T为Γ自然对合。全规范四值f经QT安全保完整Γ群，故普通源四色／两个标量二着色共同群已经单表可编码。逐部分规范、逐层单侧共享、单秩/无差二信息秩、R固定及连通边条件有已付出口。
**首缺/边界：** 普通源四色已闭不等于任意根旗／实际边四色可降二色。一般f未被证明能进入这些条件域；固定非规范域加第二安全表仍只是交群。

- **4bec9060e404** · [已核条件工具：连通的不变边奇偶约束](sources/4bec9060e404-CONNECTIVITY_INPUT.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T204707Z/CONNECTIVITY_INPUT.md`。
- **b59e3485955a** · [原一般证明的精简正向补充：关联位换位](sources/b59e3485955a-INCIDENCE_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T222221Z/INCIDENCE_INPUT.md`。
- **680801df7c89** · [Q2fpf有限正向输入覆盖审查（冻结报告）](sources/680801df7c89-COVERAGE_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T222221Z/coverage/COVERAGE_REVIEW.md`。
- **6e03e6e673b0** · [R固定底表加源标记：已独审单表工具](sources/6e03e6e673b0-R_FIXED_SOURCE_MARKER_VERIFIED_FACTS.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/R_FIXED_SOURCE_MARKER_VERIFIED_FACTS.md`。
- **00a9161fb7db** · [完整群区间安全域：父核正向范围](sources/00a9161fb7db-SAFE_SUBGROUP_INTERVAL_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/SAFE_SUBGROUP_INTERVAL_VERIFIED_SCOPE.md`。

<a id="r10"></a>
## R10　互补覆盖、双掩码、星交换及可逆位重编

**历史范围：** 条件已证；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 已有互补覆盖及J⁺条件安全保群；SR的安全逆像、双向安全底表和全部原表双掩码坐标可精确记录原完整群；极端行、满源星交换等有独审／父核限定工具。
**首缺/边界：** 两掩码不能无证合成一份安全标记。四态/九态编码精确不等于单表安全；各逆像或交换域仅是充分子域，非一般正则形。

- **680801df7c89** · [Q2fpf有限正向输入覆盖审查（冻结报告）](sources/680801df7c89-COVERAGE_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T222221Z/coverage/COVERAGE_REVIEW.md`。
- **4077ea5c2cf8** · [互补覆盖填空、扩大域与根定向实现：独立审查](sources/4077ea5c2cf8-COMPLEMENT_COVER_FILL_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/COMPLEMENT_COVER_FILL_REVIEW.md`。
- **e6f7973350e0** · [actual Boolean 全结构的一般安全 exactG 重启](sources/e6f7973350e0-GENERAL_ACTUAL_BOOLEAN_AFTER_COUNTING_RESTART.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/GENERAL_ACTUAL_BOOLEAN_AFTER_COUNTING_RESTART.md`。
- **27bcf470c948** · [联合载荷与双侧根邻资料：九态记录、单终端回流与永久共同位保护](sources/27bcf470c948-GENERAL_JOINT_PAYLOAD_AFTER_SIDE_CONJUGATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/GENERAL_JOINT_PAYLOAD_AFTER_SIDE_CONJUGATION.md`。
- **9f18991bf3a3** · [九态、单终端循环与共同位跨根邻保护：独立审查](sources/9f18991bf3a3-NINE_STATE_COMMON_BIT_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/NINE_STATE_COMMON_BIT_INDEPENDENT_REVIEW.md`。
- **bbf77afd56d0** · [九态记录与阶段性共同位保护（父核，待独审）](sources/bbf77afd56d0-NINE_STATE_COMMON_BIT_VERIFIED_SCOPE.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/NINE_STATE_COMMON_BIT_VERIFIED_SCOPE.md`。
- **7c9398c77eec** · [SR 动力学、安全逆像与全表双掩码坐标独审](sources/7c9398c77eec-SAFE_SR_INVERSE_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/SAFE_SR_INVERSE_INDEPENDENT_REVIEW.md`。
- **f05f738b2345** · [SR安全逆像与完整双掩码坐标（父核，待独审）](sources/f05f738b2345-SAFE_SR_INVERSE_VERIFIED_SCOPE.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/SAFE_SR_INVERSE_VERIFIED_SCOPE.md`。

<a id="r11"></a>
## R11　逐行自然重编码、秩掩码、zeta及统一编译器

**历史范围：** 模板失效；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 固定环境自然双射保完整群；已存实际同输入饱和反例否定若干普遍安全门族；固定Γ自然逐行安全规则对n≥3不能对所有合法输入保exact。
**首缺/边界：** 可逆性付exact不付安全；Q付安全不付逆包含。固定模板失败不否定全表自适应或按G直接存在性。

- **f637eaf74a23** · [通用仿射模板与实际反例筛选：父核](sources/f637eaf74a23-PARENT_REVIEW.md) — unreviewed；failed template；原路径 `q2fpf-next/direct-20260913T182959Z/PARENT_REVIEW.md`。
- **11e591c2a30d** · [同载体原 Γ-exact 反例探索](sources/11e591c2a30d-RESULT.md) — paper reviewed（历史限定）；failed template；原路径 `q2fpf-next/direct-20260913T182959Z/counterexample/RESULT.md`。
- **1e914bea536b** · [原一般 Q2fpf 正向自由存在性探索](sources/1e914bea536b-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T182959Z/existence/RESULT.md`。
- **e13a7b21d7cb** · [输出置换及安全后合成：父核](sources/e13a7b21d7cb-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T191222Z/PARENT_REVIEW.md`。
- **12ab5fec71a5** · [Q2fpf：全输出联合重选的直接尝试](sources/12ab5fec71a5-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T191222Z/RESULT.md`。
- **c0b9aa0c3427** · [保安全边界的下集异或：父核](sources/c0b9aa0c3427-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T194009Z/PARENT_REVIEW.md`。
- **56ebeb3eb66a** · [同Ω安全exact存在性：本轮实质主攻](sources/56ebeb3eb66a-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T194009Z/RESULT.md`。
- **47a298973ab7** · [全群格计数稿父审与两项边界补核](sources/47a298973ab7-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/PARENT_REVIEW.md`。
- **42a37539b3d4** · [实际全群格严格正性：本轮理论审计](sources/42a37539b3d4-RESULT.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/RESULT.md`。

<a id="r12"></a>
## R12　功能图、全固定循环、迭代幂与安全复合

**历史范围：** 条件工具＋模板失效；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 全固定源链／循环的交群公式可复用；有限幂可到周期部分，完整群只保证包含；双射输入合并两个环境固定值有特定保群引理；安全复合有准确像上取消条件。
**首缺/边界：** 迭代丢前驱信息；安全因子各自exact不付复合exact；小表安全见证未必单位，跨切片选择未付；主问题不要求最终表双射。

- **27c1fa86f379** · [一般Q2fpf第一轮：父会话纸面验收与后继](sources/27c1fa86f379-UNRESTRICTED_FIRST_ROUND_REVIEW.md) — unreviewed；原路径 `q2fpf-next/UNRESTRICTED_FIRST_ROUND_REVIEW.md`。
- **49551537fd99** · [完整非传递／原一般安全存在性主攻](sources/49551537fd99-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T165146Z/LEAF_GENERAL.md`。
- **2c82aeb92d54** · [父级补充：安全复合的实际信息域](sources/2c82aeb92d54-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T165146Z/PARENT_DERIVATION.md`。
- **842f03854a3e** · [本轮父核：安全复合主攻未闭，冻结后查明旧机制](sources/842f03854a3e-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T165146Z/PARENT_REVIEW.md`。
- **7351fc6cb982** · [整表迭代安全化：父核](sources/7351fc6cb982-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T201938Z/PARENT_REVIEW.md`。
- **2f3fbabddb9b** · [同一载体安全精确表示：本轮推导](sources/2f3fbabddb9b-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T201938Z/RESULT.md`。
- **9c1d8cb67871** · [Boolean载体双射与三角复合：父核](sources/9c1d8cb67871-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T234155Z/PARENT_REVIEW.md`。
- **a47ff455a80a** · [原一般同 Ω 安全 exact：本叶推导](sources/a47ff455a80a-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T234155Z/RESULT.md`。
- **5da34b1d43e1** · [双射填零的符号短证与受控剪切：父核](sources/5da34b1d43e1-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T020453Z/PARENT_REVIEW.md`。
- **10d8e723743c** · [同Ω安全 exact：本轮实质推导](sources/10d8e723743c-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260914T020453Z/RESULT.md`。

<a id="r13"></a>
## R13　源搬迁、路径包、局部轨道手术与标记运输

**历史范围：** 局部已证；一般触发未闭
**已存局部结论（转述旧审计，非本轮验收）：** 指定不交性、稳定子递增和终点可恢复条件下可得同表安全及完整Γ逆包含；可读旗胞腔工具可单表实现L∩Stab(Q)，L=H且Q有损失时真实严格降群。
**首缺/边界：** 一般未证存在合资格可删有损失胞腔或路径包；旧群损失不抵新增群；标记恢复不能由辅助表或外给decoder代付。

- **1e302f51b343** · [移动源路径条件构造父核](sources/1e302f51b343-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T170850Z/PARENT_REVIEW.md`。
- **ad19e7133807** · [原一般 Q2fpf：同地面安全单表主攻](sources/ad19e7133807-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T170850Z/RESULT.md`。
- **1974fea7159b** · [可读旗胞腔替换：已独审正向工具](sources/1974fea7159b-READABLE_FLAG_CELL_VERIFIED_FACTS.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/READABLE_FLAG_CELL_VERIFIED_FACTS.md`。
- **76cbe7e3abbd** · [全安全域运输与阶数账本：已有能力及首断点](sources/76cbe7e3abbd-FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md`。
- **7e5ebfc775b5** · [可读行型下降、极小域及实际输出细分](sources/7e5ebfc775b5-READABLE_ROW_TYPE_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/READABLE_ROW_TYPE_VERIFIED_SCOPE.md`。

<a id="r14"></a>
## R14　完整安全乘积、枚举公式与Möbius正性

**历史范围：** 一般未闭；大量日志为同机制重发现
**已存局部结论（转述旧审计，非本轮验收）：** 完整候选参数化和Q(K)/Q(G)事件概率精确；原exact见证给全值域的同时避群点；所有安全表共同群G及两事件非覆盖已付。
**首缺/边界：** 未证明完整安全候选坏事件之并为真子集／exact常数项正。局部事件小、逐个可避、有限和公式和原全值exact均不付安全联合非覆盖。

- **f50f0b680e3a** · [原题隔离批次父核：两项均为已知范围的重新发现](sources/f50f0b680e3a-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T160046Z/PARENT_REVIEW.md`。
- **e3b13e7d7585** · [实际反例方向：资格优先的纸面检验](sources/e3b13e7d7585-RESULT.md) — paper reviewed（历史限定）；failed template；原路径 `q2fpf-next/direct-20260913T160046Z/counterexample/RESULT.md`。
- **0bc962fbe898** · [Q2fpf 原题隔离正向推导](sources/0bc962fbe898-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T160046Z/original-existence/RESULT.md`。
- **47a298973ab7** · [全群格计数稿父审与两项边界补核](sources/47a298973ab7-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/PARENT_REVIEW.md`。
- **42a37539b3d4** · [实际全群格严格正性：本轮理论审计](sources/42a37539b3d4-RESULT.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/RESULT.md`。
- **76cbe7e3abbd** · [全安全域运输与阶数账本：已有能力及首断点](sources/76cbe7e3abbd-FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md`。
- **c718452bd1e4** · [原一般题：二闭包内的完整安全乘积](sources/c718452bd1e4-CLOSED_AMBIENT_FULL_PRODUCT_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/CLOSED_AMBIENT_FULL_PRODUCT_INPUT.md`。

<a id="r15"></a>
## R15　概率预算、循环损失与联合模

**历史范围：** 已证估计；一般非覆盖未闭；多次重发现被旧强界覆盖
**已存局部结论（转述旧审计，非本轮验收）：** 既有完整概率界36^(−d)9^(−c)≤Q(K)/Q(G)≤12^(−d)4^(−c)，以及实际join模恒等式和二闭区间低阶损失消失；首次秩粗界弱于该基线。
**首缺/边界：** 一般上群数／联合并预算未付；局部概率反向不推出整个事件反向，边际比较不推出并事件比较；导数或消失阶不付安全边界正质量。

- **bd0268e77b00** · [原一般 Q2fpf：本轮纯理论主攻](sources/bd0268e77b00-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260913T030711Z/LEAF_GENERAL.md`。
- **c7071e0addd5** · [父级续推：零局部损失的actual资格](sources/c7071e0addd5-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260913T030711Z/PARENT_DERIVATION.md`。
- **c477133066ce** · [本轮父核：完整原一般安全表示](sources/c477133066ce-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260913T030711Z/PARENT_REVIEW.md`。
- **47a298973ab7** · [全群格计数稿父审与两项边界补核](sources/47a298973ab7-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/PARENT_REVIEW.md`。
- **42a37539b3d4** · [实际全群格严格正性：本轮理论审计](sources/42a37539b3d4-RESULT.md) — unreviewed；原路径 `q2fpf-next/fpf-full-poset-positive-exact-count/RESULT.md`。
- **c19a9b8c3fe3** · [随机安全表：既有强界、首次分离秩与联合量词](sources/c19a9b8c3fe3-RANDOM_FLAG_BOUND_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/RANDOM_FLAG_BOUND_VERIFIED_SCOPE.md`。
- **c718452bd1e4** · [原一般题：二闭包内的完整安全乘积](sources/c718452bd1e4-CLOSED_AMBIENT_FULL_PRODUCT_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/CLOSED_AMBIENT_FULL_PRODUCT_INPUT.md`。

<a id="r16"></a>
## R16　Boolean环、安全消失理想与分离多项式

**历史范围：** 一般未闭；部分固定投影模板失效
**已存局部结论（转述旧审计，非本轮验收）：** 已得全表exact的分离多项式、安全消失理想与适用的逐行次数限制同构；实际全位多项式可忠实编码原exact条件。
**首缺/边界：** 有非零多项式或域外exact点不保证在安全域非零；投影降次／改域／高系数支撑均未提供目标非消失。

- **b1150bc2ef3b** · [Q2fpf：函数动力学自由重建直攻](sources/b1150bc2ef3b-LEAF_DYNAMICS.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T044539Z/LEAF_DYNAMICS.md`。
- **da3bf534cf57** · [父级独立推导：安全域消失理想与实际轨道次数](sources/da3bf534cf57-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T044539Z/PARENT_DERIVATION.md`。
- **0b8448d0ca7a** · [本轮父核：动力学自由重建与完整安全代数](sources/0b8448d0ca7a-PARENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T044539Z/PARENT_REVIEW.md`。
- **33b8a1772980** · [本轮完整一般终点尝试](sources/33b8a1772980-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T234654Z/LEAF_GENERAL.md`。
- **a30e71be37ad** · [父级本轮推导（进行中）](sources/a30e71be37ad-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T234654Z/PARENT_DERIVATION.md`。
- **bc568992448b** · [本轮父核：辅助射影点未能下降；恒值柱面证书并的实际失效](sources/bc568992448b-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T234654Z/PARENT_REVIEW.md`。
- **b5df5302dd41** · [原一般 Q2fpf：严格纯理论主攻](sources/b5df5302dd41-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260913T020102Z/LEAF_GENERAL.md`。
- **d5c301124649** · [本轮父核：原一般同地面安全表示](sources/d5c301124649-PARENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260913T020102Z/PARENT_REVIEW.md`。
- **cc489b00f372** · [去自环改写与安全消失理想：父核](sources/cc489b00f372-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T022143Z/PARENT_REVIEW.md`。
- **71459cf7502b** · [原一般 Q2fpf：同 Ω 安全 exact 自由存在性](sources/71459cf7502b-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260914T022143Z/RESULT.md`。

<a id="r17"></a>
## R17　实值循环流、平均边界、支撑极小与符号舍入

**历史范围：** 局部真实进展已证；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 可造实值exact流及安全符号起点；在该起点用单一活动层G边轨道标记有一次真正完整群下降；支撑极值边界保向、余维一及实际G商圈结构有父核限定证明。
**首缺/边界：** 四色边界共同群G不付一个二值标记；全部同支撑实值重选也归约到该选择缺口；一次下降缺闭包不能迭代成终点。

- **a99ebda9051a** · [全安全域实际完整群阶：非局部重建研究](sources/a99ebda9051a-LEAF_GROUP_ORDER.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T072331Z/LEAF_GROUP_ORDER.md`。
- **d40f966543ce** · [父级独立推导：安全多面体与实际群阶的分离](sources/d40f966543ce-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T072331Z/PARENT_DERIVATION.md`。
- **df3bf3705f9d** · [本轮父核：整表上包络与实际完整群阶](sources/df3bf3705f9d-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T072331Z/PARENT_REVIEW.md`。
- **a4d5b893b171** · [平均流边界：循环可行的一次下降与后继资格](sources/a4d5b893b171-AVERAGED_CIRCULATION_BOUNDARY_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/AVERAGED_CIRCULATION_BOUNDARY_VERIFIED_SCOPE.md`。
- **5f5f5464f178** · [循环符号起点的一次严格下降：已核且不得误报迭代](sources/5f5f5464f178-CIRCULATION_ZERO_MARKER_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CIRCULATION_ZERO_MARKER_VERIFIED_SCOPE.md`。
- **5a610232cdeb** · [实流—标记支撑极值：完整四色关系与实值重选范围](sources/5a610232cdeb-SUPPORT_MINIMUM_FOUR_COLOUR_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/SUPPORT_MINIMUM_FOUR_COLOUR_VERIFIED_SCOPE.md`。

<a id="r18"></a>
## R18　全位证书、森林翻色与安全子句

**历史范围：** 已证证书工具；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 每一翻色赋值仍exactG；森林化保持分量与可翻色域；零行柱及交计数精确；极小覆盖核心有单秩、四规范行、混合内外圈及Hall缺陷等已核必要结构。
**首缺/边界：** 该exact子族是否有安全点未证；一棵森林全失败不排全自由域。消去次序、局部私有赋值或宽度条件不保证最终安全赋值。

- **76711cb8d66a** · [完整传递非本原一般主攻](sources/76711cb8d66a-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T152837Z/LEAF_GENERAL.md`。
- **e074a255935c** · [父级独立推导：完整非传递的跨轨道信息能否直接重建](sources/e074a255935c-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T152837Z/PARENT_DERIVATION.md`。
- **b0320b098394** · [本轮父核：完整运输的逻辑消元尝试未闭](sources/b0320b098394-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T152837Z/PARENT_REVIEW.md`。
- **651f28d75a4f** · [全位见证森林：直接消费的已核基线](sources/651f28d75a4f-CERTIFICATE_COUNTING_VERIFIED_BASELINE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CERTIFICATE_COUNTING_VERIFIED_BASELINE.md`。
- **105687d89d89** · [证书族内无新增空行消去：专项独立审查](sources/105687d89d89-CERTIFICATE_MONOTONE_ELIMINATION_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CERTIFICATE_MONOTONE_ELIMINATION_INDEPENDENT_REVIEW.md`。
- **d58584bad74c** · [证书族内无新增空行消去（父核，待专项独审）](sources/d58584bad74c-CERTIFICATE_MONOTONE_ELIMINATION_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CERTIFICATE_MONOTONE_ELIMINATION_SCOPE.md`。
- **702aa99de92b** · [实际 Boolean 全表自由度与同表排外](sources/702aa99de92b-GENERAL_BOOLEAN_AFTER_WHOLE_TABLE_SELECTOR.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/GENERAL_BOOLEAN_AFTER_WHOLE_TABLE_SELECTOR.md`。

<a id="r19"></a>
## R19　Boolean子代数、正规轨道并域和固定源面替换

**历史范围：** 条件归约已证；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 在较小载体原一般归纳下，相应同完整群安全替换精确删掉指定域零；极小零源的G轨道生成全Boolean-f代数，core_G(G_A)=1；无共同G不动点；零源在每地面轨道混合；块内／补块源域可清。
**首缺/边界：** 不保证有可用proper闭域覆盖全部零；core-free不等于源稳定子平凡；块条件只给A及补各碰至少两块，不是每块都混合。

- **07350a42c2e4** · [原一般同载体问题：已验正向核心](sources/07350a42c2e4-POSITIVE_CORE.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T180211Z/POSITIVE_CORE.md`。
- **ef36b3f055c0** · [固定外源面局部替换：独立审查](sources/ef36b3f055c0-FIXED_OUTSIDE_SOURCE_FACE_REPLACEMENT_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/FIXED_OUTSIDE_SOURCE_FACE_REPLACEMENT_INDEPENDENT_REVIEW.md`。
- **9b6df4f891fd** · [固定外源面的完整C同群清零](sources/9b6df4f891fd-FIXED_OUTSIDE_SOURCE_FACE_REPLACEMENT_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/FIXED_OUTSIDE_SOURCE_FACE_REPLACEMENT_PARENT.md`。
- **bbbf297001f5** · [不变Boolean子代数替换：独立审查](sources/bbbf297001f5-INVARIANT_BOOLEAN_SUBALGEBRA_REPLACEMENT_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/INVARIANT_BOOLEAN_SUBALGEBRA_REPLACEMENT_INDEPENDENT_REVIEW.md`。
- **873f1b0e4772** · [不变Boolean子代数上的同群局部安全替换](sources/873f1b0e4772-INVARIANT_BOOLEAN_SUBALGEBRA_REPLACEMENT_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/INVARIANT_BOOLEAN_SUBALGEBRA_REPLACEMENT_PARENT.md`。
- **14d5e05e7c52** · [正规轨道饱和源域的同群安全替换](sources/14d5e05e7c52-NORMAL_ORBIT_SATURATED_DOMAIN_REPLACEMENT_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/NORMAL_ORBIT_SATURATED_DOMAIN_REPLACEMENT_PARENT.md`。
- **2268cb9f6aa0** · [原一般同载体问题：已验正向核心](sources/2268cb9f6aa0-POST_DEPENDENCY_FULL_GENERAL_POSITIVE_CORE.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/POST_DEPENDENCY_FULL_GENERAL_POSITIVE_CORE.md`。
- **ea34c2f19b2e** · [传递块系内源域同步替换：独立审查](sources/ea34c2f19b2e-TRANSITIVE_BLOCK_CONTAINED_SOURCE_REPLACEMENT_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/TRANSITIVE_BLOCK_CONTAINED_SOURCE_REPLACEMENT_INDEPENDENT_REVIEW.md`。

<a id="r20"></a>
## R20　坐标依赖图与简单Boolean扩张

**历史范围：** 强正向归约已证；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 非强连通D_f在较小载体归纳下可整表安全C-exact；最小载体反例的全部C-exact输入均强连通。再取最大反例群后每张C-exact输入实际Γ-exact。简单代数二份满投影只有直积或自同构图；有限多份及生成元组插值有完整父核正向输入。
**首缺/边界：** 强连通本身不矛盾；多元生成元组插值不是一元原表。G_A core-free不足以等变选有序生成元组；一般一元等变函数未必为项。

- **403f73f7b350** · [简单 Boolean 扩张及合法极值环境：父核正向输入](sources/403f73f7b350-SIMPLE_BOOLEAN_EXPANSION_POSITIVE_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/after-d175646f/SIMPLE_BOOLEAN_EXPANSION_POSITIVE_INPUT.md`。
- **07350a42c2e4** · [原一般同载体问题：已验正向核心](sources/07350a42c2e4-POSITIVE_CORE.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T180211Z/POSITIVE_CORE.md`。
- **50223f447a68** · [坐标依赖约化正式限定接收及一般回稿核对](sources/50223f447a68-COORDINATE_DEPENDENCY_ACCEPTANCE_AND_RETURN_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/COORDINATE_DEPENDENCY_ACCEPTANCE_AND_RETURN_REVIEW.md`。
- **e9199fd12898** · [坐标依赖图非强连通整表安全化：独立审查](sources/e9199fd12898-COORDINATE_DEPENDENCY_REDUCTION_INDEPENDENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/COORDINATE_DEPENDENCY_REDUCTION_INDEPENDENT_REVIEW.md`。
- **65eacb1f50e7** · [实际坐标依赖图的可约情形](sources/65eacb1f50e7-COORDINATE_DEPENDENCY_REDUCTION_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/COORDINATE_DEPENDENCY_REDUCTION_PARENT.md`。

<a id="r21"></a>
## R21　完整非传递：切片相对独立、子直积与跨轨道耦合

**历史范围：** 局部工具已证；完整分支未闭
**已存局部结论（转述旧审计，非本轮验收）：** 指定切片替换保局部实际完整群；若参数源留在同限制像轨道，可恢复相应运输。子直积资格给J_X=J_Y=1、I_X∩I_Y=1及G_(I_XI_Y)内源轨道相同的相对出口。
**首缺/边界：** 局部同群不保跨参数同构型及整表耦合；不能把完整exact资格下推成限制像Representable。联合安全小表族／相对GN₀群不足全部C逆包含。

- **69abc73f6d08** · [全域小表替换回稿父核](sources/69abc73f6d08-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T184327Z/PARENT_REVIEW.md`。
- **61c6adba7244** · [固定任意合资格 G：全域重选的直接尝试](sources/61c6adba7244-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T184327Z/RESULT.md`。
- **61b4d38c3cc0** · [已付代数范围：三色生产与正规化子逃逸](sources/61b4d38c3cc0-ALGEBRAIC_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T220841Z/ALGEBRAIC_INPUT.md`。
- **09fc664a994d** · [重启后研究批次父核](sources/09fc664a994d-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T070020Z/PARENT_REVIEW.md`。
- **92509738d146** · [全矩阵仿射单位下的共同偶关系核](sources/92509738d146-FULL_MODULE_RELATION_INVARIANT_AFTER_HOM.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/FULL_MODULE_RELATION_INVARIANT_AFTER_HOM.md`。
- **387362a01b0f** · [相对二闭完整 Boolean 模：一般联合避零研究](sources/387362a01b0f-GENERAL_SAFE_RELATIVE_MODULE_AFTER_SOURCE_AUDIT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/GENERAL_SAFE_RELATIVE_MODULE_AFTER_SOURCE_AUDIT.md`。
- **b3361fd875ae** · [非传递相对独立与实际交压缩：专项独审](sources/b3361fd875ae-INTRANSITIVE_RELATIVE_COMPRESSION_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/INTRANSITIVE_RELATIVE_COMPRESSION_INDEPENDENT_REVIEW.md`。
- **a6681e975472** · [非传递背景的相对交压缩：父级候选证明](sources/a6681e975472-INTRANSITIVE_RELATIVE_COMPRESSION_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/INTRANSITIVE_RELATIVE_COMPRESSION_PARENT.md`。
- **0baa0ede90f2** · [相对 Hom 与共同偶关系核独立复核](sources/0baa0ede90f2-RELATIVE_HOM_AND_JOINT_KERNEL_INDEPENDENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/RELATIVE_HOM_AND_JOINT_KERNEL_INDEPENDENT_REVIEW.md`。
- **d668fe5cc90c** · [相对二闭环境全模入口：已知保群工具与未付的避零](sources/d668fe5cc90c-RELATIVE_TWO_CLOSURE_MODULE_INPUT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/RELATIVE_TWO_CLOSURE_MODULE_INPUT.md`。

<a id="r22"></a>
## R22　完整传递非本原：块运输、核像及删点带根族

**历史范围：** 条件工具；完整分支未闭
**已存局部结论（转述旧审计，非本轮验收）：** C与G有相同不变等价关系，故保同一块系；合资格块内源域可清；真实带根安全删点族可保持完整坐标群。
**首缺/边界：** 根索引额外地址、逐块安全见证或正确核像仍不是PΩ→PΩ单张表；跨块运输与全C逆包含未支付。

- **b45485e1e4f3** · [直接委派首批父核：两个完整分支均未关闭](sources/b45485e1e4f3-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T142349Z/PARENT_REVIEW.md`。
- **f393769e3883** · [完整传递非本原剩余：直接纸面推导](sources/f393769e3883-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T142349Z/imprimitive/RESULT.md`。
- **bbdf22f9885f** · [完整非传递剩余：直接理论推导](sources/bbdf22f9885f-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T142349Z/intransitive/RESULT.md`。
- **c527080ba6d4** · [分块传播、块奇偶投影与内部资格：父核](sources/c527080ba6d4-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T231150Z/PARENT_REVIEW.md`。
- **52124af52a12** · [Q2fpf：完整传递非本原剩余的直接推导](sources/52124af52a12-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T231150Z/RESULT.md`。
- **09fc664a994d** · [重启后研究批次父核](sources/09fc664a994d-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T070020Z/PARENT_REVIEW.md`。
- **ca6a94edba6f** · [二闭背景下的完整非本原剩余题面](sources/ca6a94edba6f-NONPRIMITIVE_REMAINDER_INPUT.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/NONPRIMITIVE_REMAINDER_INPUT.md`。
- **dbc93d399218** · [传递块系内源域的完整C同群清零](sources/dbc93d399218-TRANSITIVE_BLOCK_CONTAINED_SOURCE_REPLACEMENT_PARENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/two-closure-structural-restart/TRANSITIVE_BLOCK_CONTAINED_SOURCE_REPLACEMENT_PARENT.md`。

<a id="r23"></a>
## R23　辅助关系、响应图、末端选择及典范压缩

**历史范围：** 模板失效＋一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 若保留全部关联位，任意表与关系R⊆PΩ×Ω完整群等价；多种辅助资料可保exact，个别选择规则自动安全G等变。
**首缺/边界：** 终端／取并／首点／原子选择抹掉区分信息；完整辅助群不能倒推最终输出群。具体模板否证不否全部全局方法。

- **dda33b5647b2** · [隔离中文一般主攻：全源响应有向图的安全终端输出（未闭实质稿）](sources/dda33b5647b2-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T132558Z/LEAF_GENERAL.md`。
- **bbb5e1615ba4** · [本轮父级推导：独立生成区](sources/bbb5e1615ba4-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T132558Z/PARENT_DERIVATION.md`。
- **bd76acb8b462** · [本轮父核：响应终端表的实际C内失效与范围回退](sources/bd76acb8b462-PARENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T132558Z/PARENT_REVIEW.md`。
- **01e2d6bd960b** · [原一般存在性：本轮隔离理论推导](sources/01e2d6bd960b-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T174547Z/LEAF_GENERAL.md`。
- **9c4ab97011f6** · [父级数学核算：逐行正价关系与真正未付的逆包含](sources/9c4ab97011f6-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T174547Z/PARENT_DERIVATION.md`。
- **43eaf025d942** · [本轮父核：关系代数原子构造安全，但未支付单表完整逆包含](sources/43eaf025d942-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T174547Z/PARENT_REVIEW.md`。
- **883f890d0bd1** · [同地面全非空表：本轮一般主攻](sources/883f890d0bd1-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T220245Z/LEAF_GENERAL.md`。
- **25243c883b6c** · [父级冻结推导：本轮先定根再极小整表规则的完整失败核](sources/25243c883b6c-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T220245Z/PARENT_DERIVATION.md`。
- **d9a53caee1e1** · [本轮父核：局部饱和回退与全表典范首点候选](sources/d9a53caee1e1-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T220245Z/PARENT_REVIEW.md`。
- **6911e79c5700** · [隔离一般主攻：全域候选及承重检验](sources/6911e79c5700-LEAF_GENERAL.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T233048Z/LEAF_GENERAL.md`。
- **8085c22773ae** · [父级推导：响应迹候选的两输出全域压缩](sources/8085c22773ae-PARENT_DERIVATION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T233048Z/PARENT_DERIVATION.md`。
- **23b7bfcdd5cc** · [本轮父核：响应迹族的最大打散坐标与两输出坍缩](sources/23b7bfcdd5cc-PARENT_REVIEW.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/continuous-after-4fca6288/runs/20260912T233048Z/PARENT_REVIEW.md`。
- **1e9c56000846** · [源路线父审：关键合同与原目标边界](sources/1e9c56000846-SOURCE_PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-main-literature/SOURCE_PARENT_REVIEW.md`。

<a id="r24"></a>
## R24　全安全最小群、交换净损与共轭重选

**历史范围：** 已证身份式与条件下降；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 完整阶差等于新增元素数减损失元素数；全域差表参数化准确；任意填空r满足Stab_Sym(r)(Z)=G；原exact的可运输差在G固定域恰正规化子轨道。
**首缺/边界：** 没有一般保证新增对称少于破坏的旧对称；交群严格小不付群阶下降；循环更新和记录史没有已证全域无环性。

- **27c1fa86f379** · [一般Q2fpf第一轮：父会话纸面验收与后继](sources/27c1fa86f379-UNRESTRICTED_FIRST_ROUND_REVIEW.md) — unreviewed；原路径 `q2fpf-next/UNRESTRICTED_FIRST_ROUND_REVIEW.md`。
- **c456b94c4ad8** · [Q2fpf 原一般同表安全 exact：本轮推导](sources/c456b94c4ad8-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T225456Z/RESULT.md`。
- **e9fe7b91c108** · [正向恢复回稿父核：整表更新仍未给下降](sources/e9fe7b91c108-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-recover-after-036d9627/PARENT_REVIEW.md`。
- **76cbe7e3abbd** · [全安全域运输与阶数账本：已有能力及首断点](sources/76cbe7e3abbd-FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md) — unreviewed；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/FULL_DOMAIN_TRANSPORT_VERIFIED_SCOPE.md`。

<a id="r25"></a>
## R25　实际反例方向与双五点重复校准

**历史范围：** 已被旧结果覆盖／资格失败；无原题反例
**已存局部结论（转述旧审计，非本轮验收）：** 已得多种模板反例和资格反例，但有些全域排外同时排除原exact；另一些群已有普通四色、二闭、缺值或单秩安全出口。双五点对角A₅有安全exact，而单份限制像A₅不Representable，准确否定限制像归纳资格。
**首缺/边界：** 没有存活的原题全安全域反例。20260914T070020Z双五点构造重现20260913T225456Z §2，冗余端点和匹配不构成新机制或新覆盖。

- **9966ad844b27** · [第二批直接父核：原一般及真实反例均未获得](sources/9966ad844b27-PARENT_REVIEW.md) — unreviewed；failed template；原路径 `q2fpf-next/direct-20260913T143810Z/PARENT_REVIEW.md`。
- **ea819d535d8f** · [Q2fpf实际反例主攻稿](sources/ea819d535d8f-RESULT.md) — paper reviewed（历史限定）；failed template；原路径 `q2fpf-next/direct-20260913T143810Z/counterexample/RESULT.md`。
- **154a19b72af9** · [原一般 Q2fpf 正向存在性直接推导](sources/154a19b72af9-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T143810Z/existence/RESULT.md`。
- **78346d582685** · [限制像资格与正规化子停滞：父核](sources/78346d582685-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260913T225456Z/PARENT_REVIEW.md`。
- **c456b94c4ad8** · [Q2fpf 原一般同表安全 exact：本轮推导](sources/c456b94c4ad8-RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/direct-20260913T225456Z/RESULT.md`。
- **8589ee86a12a** · [原题隔离与实际反例候选：父核](sources/8589ee86a12a-PARENT_REVIEW.md) — unreviewed；failed template；原路径 `q2fpf-next/direct-20260914T013448Z/PARENT_REVIEW.md`。
- **09fc664a994d** · [重启后研究批次父核](sources/09fc664a994d-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T070020Z/PARENT_REVIEW.md`。

<a id="r26"></a>
## R26　原Q2另一析取：可移动函数不动点

**历史范围：** 已证另一结论；不抵扣FPF首缺
**已存局部结论（转述旧审计，非本轮验收）：** 文献依赖下，对非平凡可表示群有同载体h，至少一个函数不动点，且每个函数不动点都可被某个g移动。不是无不动点结论。
**首缺/边界：** 此另一析取的纸面文献链已闭；未把它升级成FPF。Q2总体和形式化状态交父级与独立Lean审计合并。

- **26e18fe9427d** · [Cameron–Cara 文献桥独立终审](sources/26e18fe9427d-LITERATURE_BRIDGE_REVIEW.md) — unreviewed；原路径 `q2fpf-next/clean-room-rank-redundancy/LITERATURE_BRIDGE_REVIEW.md`。
- **d10cb1de2583** · [自然源大小层冗余：本轮结论与确切缺口](sources/d10cb1de2583-RESULT.md) — unreviewed；原路径 `q2fpf-next/clean-room-rank-redundancy/RESULT.md`。
- **1e9c56000846** · [源路线父审：关键合同与原目标边界](sources/1e9c56000846-SOURCE_PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-main-literature/SOURCE_PARENT_REVIEW.md`。

<a id="r27"></a>
## R27　文献桥、源规格与closure不等于单表

**历史范围：** 文献范围核清；一般未闭
**已存局部结论（转述旧审计，非本轮验收）：** 原表确已是一张exact关联关系；任何R⊆PΩ×Ω可直接读出总向量表，逐纤维非空恰安全。HPR所核结论为closure等式／全特征函数族，不给一张所需安全表。
**首缺/边界：** 本地审查未找到支付一般安全替换的文献源；不据此断言学界开放或不存在证明。

- **516df88f90ca** · [有限 Boolean 代数任意一元扩张：定向原文核查](sources/516df88f90ca-SOURCE_REPORT.md) — unreviewed；原路径 `q2fpf-next/primary-literature-after-architecture-20260911/boolean-algebra-operators/SOURCE_REPORT.md`。
- **4c54a644e9f4** · [定向原文核查：固定超立方体、指定完整坐标子群、无汇点重选](sources/4c54a644e9f4-SOURCE_REPORT.md) — unreviewed；原路径 `q2fpf-next/primary-literature-after-architecture-20260911/cube-sinkfree-symmetry/SOURCE_REPORT.md`。
- **7d42e441a232** · [全局邻域覆盖与同世界集完整自同构群：定向原源核查](sources/7d42e441a232-SOURCE_REPORT.md) — unreviewed；原路径 `q2fpf-next/primary-literature-after-architecture-20260911/neighborhood-global-coverage/SOURCE_REPORT.md`。
- **93cab14f2ea8** · [同载体 Boolean 自映射：无不动点与完整坐标对称群的原始文献核查](sources/93cab14f2ea8-SOURCE_REPORT.md) — unreviewed；原路径 `q2fpf-next/primary-literature-after-architecture-20260911/network-symmetry/SOURCE_REPORT.md`。
- **bf6b60b4b352** · [同一 cube 边集的指定坐标群去色：原始文献审计](sources/bf6b60b4b352-SOURCE_REPORT.md) — unreviewed；原路径 `q2fpf-next/primary-literature-after-architecture-20260911/undirected-edge-colour-reduction/SOURCE_REPORT.md`。
- **1e9c56000846** · [源路线父审：关键合同与原目标边界](sources/1e9c56000846-SOURCE_PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/unrestricted-main-literature/SOURCE_PARENT_REVIEW.md`。
- **9a17e99b0240** · [一般 Q2fpf：源定理核验结果与首个缺失依据](sources/9a17e99b0240-SOURCE_ROUTE_RESULT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/unrestricted-main-literature/SOURCE_ROUTE_RESULT.md`。

<a id="r28"></a>
## R28　运行失败、恢复稿、无实质回稿与停止状态

**历史范围：** 运行时失败／无实质交付／已停止研究
**已存局部结论（转述旧审计，非本轮验收）：** 最新STATE顶栏为stopped_research_closeout_active；旧active/在途/下一轮均是历史。最近双CLI退出码1且无RESULT/DONE；此前900秒/三次重试、403和外部500并非数学反例。
**首缺/边界：** 没有结果的叶不作数学审定；恢复执行成功亦不证明一般目标成功。停止授权覆盖旧长期研究。

- **4b317f7d2807** · [Q2 全项目收尾交付合同](sources/4b317f7d2807-SCOPE.md) — unreviewed；原路径 `/home/azureuser/q2-closeout-20260914/SCOPE.md`。
- **09fc664a994d** · [重启后研究批次父核](sources/09fc664a994d-PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/direct-20260914T070020Z/PARENT_REVIEW.md`。
- **不迁** `continuous-after-4fca6288/STATE.md:1-23`：旧机读退出/累计运行状态默认不迁；停止和执行失败由R28完整父核与原收尾SCOPE保全。非数学原文缺失。
- **不迁** `cli-astra-20260914T075041Z/intransitive/EXIT.json`：旧机读退出/累计运行状态默认不迁；停止和执行失败由R28完整父核与原收尾SCOPE保全。非数学原文缺失。
- **不迁** `cli-astra-20260914T075041Z/imprimitive/EXIT.json`：旧机读退出/累计运行状态默认不迁；停止和执行失败由R28完整父核与原收尾SCOPE保全。非数学原文缺失。

<a id="x01"></a>
## X01　exact-W 与 complement-minus：完整语义桥，不是一般 producer

**历史范围：** 纸面桥有正文与既有审计接受；Lean 未完成；本次不新签数学PASS
**已存局部结论（转述旧审计，非本轮验收）：** E0041:61–68、117–278 给可逆恢复式 Z_A=Aᶜ\f_Z(A)、完整 Sym(f_Z)=Stab(Z) 和 FPF。E0245 对这个条件桥有明确既有接受。
**首缺/边界：** 从 W-orbit-closed / 表示性生产单个 exact Z 仍未闭。不能把空 fibre 不合法作为此路线的缺口。唯一散落 Lean skeleton 的对称等价两方向仍有 sorry（E0128:130,137）。

关联：R09/R23/R27 的重要补充来源；不是新增原题全解。此更强 W 出口不能被写成一般 Q2fpf 唯一必要入口，见 X02。

- **E0245** · [exact-`W` 当前主证明树 clean-room 审计：去旧语义、依赖重建与唯一首残差](sources/eec3fa2210fa-q2fpf_exactW_current_master_audit_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_exactW_current_master_audit_zh.md`。
- **E0128** · [q2fpf_exact_W_to_FPF_complement_minus_skeleton.lean](sources/970c4cffbcd5-q2fpf_exact_W_to_FPF_complement_minus_skeleton.lean) — unreviewed；原路径 `/home/azureuser/q2fpf_exact_W_to_FPF_complement_minus_skeleton.lean`。
- **E0041** · [Global exact `W` relation 用 complement-minus 直接编译为 `00`](sources/a39409ab7fb3-q2fpf_exact_W_to_FPF_complement_minus_theorem_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_exact_W_to_FPF_complement_minus_theorem_zh.md`。

<a id="x02"></a>
## X02　reduced-list / ReverseTail 与 strict-W 过强出口分离

**历史范围：** 读取目标与首缺段；不宣告 reduced-list 全称成立
**已存局部结论（转述旧审计，非本轮验收）：** E0038:146–182 明确 exact map 自动给 OutsideExactIn；186–240 列 ReverseTail 条件消费链。strict-W binary compression 只是另一个充分出口。
**首缺/边界：** 实际 reduced-list product 的所有 minimal-overgroup bad sets 的共同避让/packing；逐 outsider escape 不等于共同 assignment。E0245 的“唯一首残差 U”仅针对其 exact-W 子目标，不应取代一般原题首缺。

关联：R13/R18/R24 的旧史与逻辑强弱补充；与现行28机制共同赋值问题重合，不另计一轮研究。

- **E0038** · [`Cl_map` / reduced-list 之后的 Q2fpf 全局证明树重算](sources/e495bb2e6d52-Q2fpf_post_Clmap_reduced_list_global_proof_tree_zh.md) — unreviewed；原路径 `/home/azureuser/Q2fpf_post_Clmap_reduced_list_global_proof_tree_zh.md`。
- **E0238** · [Boolean-representable 是否蕴含 strict-pointed representable？](sources/4fcff43394e0-boolean_to_strict_pointed_verdict_zh.md) — unreviewed；原路径 `/home/azureuser/boolean_to_strict_pointed_verdict_zh.md`。

<a id="x03"></a>
## X03　Scott whole-strip / almost-simple abstract twist bank

**历史范围：** 局部正向正文＋历史接受/计算证据；全称frame/组装不随之接受
**已存局部结论（转述旧审计，非本轮验收）：** E0280 接受 regular seed 的 full-base 内核与 natural whole-strip matching，明确旧 moving-spectator 升格撤回。E0243 给14行/19 double-coset classes/5非点实现类的局部 FBGE bank；M12 point-pair 失败后改 4-subset/marker。原JSON实际14行19类，与log末尾PASS计数一致。
**首缺/边界：** 这些只是各自 local full base 的 packet。regular frame 等变选择、copy-moving top、全地面 outsiders、无色合并的完整合同另算。E0243中22/23/24三行实际为 symbolic skipped-construction，不是动态大群重算；本次未重放GAP。

关联：R22/R23/R27 未展开的 Scott/outer-twist 技术子账；正向局部成果应加入报告，不能把有限bank或旧FINAL称general FPF闭合。

- **E0211** · [Scott maximal strips 的 copy-moving frame quotient compiler](sources/54cab479ff23-q2fpf_Scott_copy_moving_frame_quotient_compiler_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_Scott_copy_moving_frame_quotient_compiler_zh.md`。
- **E0162** · [frame-equivariant Scott compiler：终审敌对审计与四模式首残差](sources/fdeb52276511-q2fpf_Scott_frame_compiler_adversarial_audit_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/q2fpf_Scott_frame_compiler_adversarial_audit_zh.md`。
- **E0216** · [`GENERIC-SCOTT-FRAME`：frame-equivariant Scott 单 relation 编译器](sources/c22261fc43f0-q2fpf_Scott_frame_equivariant_compiler_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_Scott_frame_equivariant_compiler_zh.md`。
- **E0245** · [exact-`W` 当前主证明树 clean-room 审计：去旧语义、依赖重建与唯一首残差](sources/eec3fa2210fa-q2fpf_exactW_current_master_audit_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_exactW_current_master_audit_zh.md`。
- **E0307** · [q2fpf_full_almost_simple_strip_FBGE_totality.json](sources/2c0e7e82e6ac-q2fpf_full_almost_simple_strip_FBGE_totality.json) — unreviewed；原路径 `/home/azureuser/q2fpf_full_almost_simple_strip_FBGE_totality.json`。
- **E0243** · [所有 abstract outer twists 下的 full almost-simple strip graph-exact packet](sources/0349c7e4c8f3-q2fpf_full_almost_simple_strip_FBGE_totality_FINAL_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_full_almost_simple_strip_FBGE_totality_FINAL_zh.md`。
- **E0280** · [`GENERIC-NONABELIAN-SCOTT-W`（FINAL）敌对验收与 RPP/四模式状态](sources/6c67b484eb3b-q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_audit_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_audit_zh.md`。
- **E0089** · [`GENERIC-NONABELIAN-SCOTT-W`（FINAL）：full-`T^I` 版本](sources/9cb0c2f0a8a7-q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_generic_nonabelian_Scott_W_terminal_FINAL_zh.md`。
- **E0277** · [solvable outer-frame chief-layer compiler：量词与作用域反方验收](sources/d8e7a7e10c60-q2fpf_joint_outer_frame_absorption_audit_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/q2fpf_joint_outer_frame_absorption_audit_zh.md`。
- **不迁** `末尾 ROWS=14 DOUBLE_COSET_CLASSES=19 NON_POINT_REALIZED=5 ALL_PASS=true`：运行输出不替代证明；同主题完整paper与科学JSON保留bank，旧日志待删除前审查。

<a id="x04"></a>
## X04　normalizer quotient / FOMC 的实际商载体与共同 transporter

**历史范围：** FOMC历史拒绝已全文读；主证明与pin字节未全部追尽，保留待核
**已存局部结论（转述旧审计，非本轮验收）：** E0123 保留 maximal-strip simultaneous orbit carrier，单strip商嵌入 Out(T)×S_J（需faithful/centralizer gates）；core-before-chief及相对quotient closure可作条件工具。
**首缺/边界：** FOMC projection child X_v=N_v\Y_v 未给属于下一层 Fr(L′,X′,J_v) 的显式等变同构、全fibre及一个共同lift。三态标签、按操作“封闭定义”不自动保持terminal接口。

关联：R19/R21/R22/R23 的具体失败链补全；禁止把一般orbit quotient说成原标准W或逐copy独立字母乘积。

- **E0211** · [Scott maximal strips 的 copy-moving frame quotient compiler](sources/54cab479ff23-q2fpf_Scott_copy_moving_frame_quotient_compiler_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_Scott_copy_moving_frame_quotient_compiler_zh.md`。
- **E0043** · [MAXIMAL DIAGONAL-STRIP QUOTIENT CARRIER 与 \(\operatorname{Out}(T)\times S_J\) 结构](sources/65eccfd6bb36-q2fpf_diagonal_strip_quotient_carrier_theorem_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_diagonal_strip_quotient_carrier_theorem_zh.md`。
- **E0268** · [GLOBAL-TO-QUOTIENT-FIDELITY：RPP quotient 节点的 compatible-lift / orbit-reflection 统一引理](sources/a0700e196531-q2fpf_global_to_quotient_fidelity_theorem_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_global_to_quotient_fidelity_theorem_zh.md`。
- **E0277** · [solvable outer-frame chief-layer compiler：量词与作用域反方验收](sources/d8e7a7e10c60-q2fpf_joint_outer_frame_absorption_audit_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/q2fpf_joint_outer_frame_absorption_audit_zh.md`。
- **E0302** · [normalizer-quotient replacement 接入 HET 的安全接口](sources/3d47ee5516fd-q2fpf_normalizer_replacement_to_HET_interface_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_normalizer_replacement_to_HET_interface_zh.md`。
- **E0123** · [FOMC 修复后 Scott / normalizer 与四模式主链终审](sources/1256d2354de1-q2fpf_post_FOMC_master_audit_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_post_FOMC_master_audit_zh.md`。

<a id="x05"></a>
## X05　RPP / HET / W-NEST：条件修补与循环出口

**历史范围：** 原稿曾写CLOSED，后续实读master仍OPEN；按精确接口而非文件名裁决
**已存局部结论（转述旧审计，非本轮验收）：** 有ordered-component/block header、true smaller-degree padding及conditional mechanism-minor lift；RPP应core-before-chief，并允许任意单群T^I而非only A6。
**首缺/边界：** dispatcher枚举不是producer完备性；同次数whole-target replacement重述原selector目标；Kraft<1只充分。E0245把未闭outside-top共同cut统一回actual-W fixed-subspace noncover；一般equality graph无免费Cartesian/W-NEST chart。

关联：R15/R21/R22/R23/R24 的更细历史账，已付的局部header不能被全归为失败；结构路由闭合与无色生产者闭合必须分开。

- **E0196** · [`RPP-DISPATCHER-COMPLETENESS`：候选穷尽定理、良基性证明与失败封闭](sources/45c6c3a3d2cb-q2fpf_RPP_dispatcher_completeness_theorem_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_RPP_dispatcher_completeness_theorem_zh.md`。
- **E0182** · [`RPP-SOURCE-EXTRACTION`（FINAL）：generic Scott 修复与 source-dispatcher completeness](sources/64d7ce0c8f3f-q2fpf_RPP_source_extraction_FINAL_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_RPP_source_extraction_FINAL_zh.md`。
- **E0044** · [heterogeneous Kraft-exception 的 mechanism-minor lifting 定理](sources/3d5f04c91792-q2fpf_W_NEST_mechanism_minor_lifting_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_W_NEST_mechanism_minor_lifting_zh.md`。
- **E0245** · [exact-`W` 当前主证明树 clean-room 审计：去旧语义、依赖重建与唯一首残差](sources/eec3fa2210fa-q2fpf_exactW_current_master_audit_zh.md) — unreviewed；原路径 `/home/azureuser/q2fpf_exactW_current_master_audit_zh.md`。

<a id="x06"></a>
## X06　QCert API 与 RC/RD/REL/PRE/ASM action-family 分账

**历史范围：** 源级/历史证据；不继承旧“尚无实现”为当前事实
**已存局部结论（转述旧审计，非本轮验收）：** E0299 展示 tensorDiagonal 与 recoverable 的包装等价。E0121 first-match分域有价值；E0014明确block-diagonal disjoint action不同于Cartesian regular product。
**首缺/边界：** 一般 KActExact→Recoverable producer未证；旧R1282/R1291的canonical/actual transport缺口不可冻结为现时缺口，因为已有审计和统一源码已有 arbitraryRegular、ActualTwoBlockProductTransport。也不能由FPF出口自动声称QCert active recoverability已缩域。

关联：R07/R21/R26/R27 边界修订；族层知识补充，不计为新一般成果。

- **E0105** · [Q2fpf `QCert` 外部公理有效性审计](sources/79f7b10b9b37-Q2fpf_QCert_external_axiom_invalid_audit_zh.md) — unreviewed；原路径 `/home/azureuser/Q2fpf_QCert_external_axiom_invalid_audit_zh.md`。
- **E0299** · [QCert 无公理五分支穷尽证明树审计（2026-08-13）](sources/d39a7dd6ad64-QCert_axiom_free_branch_exhaustion_proof_tree_zh.md) — unreviewed；原路径 `/home/azureuser/QCert_axiom_free_branch_exhaustion_proof_tree_zh.md`。
- **E0121** · [R1282：QCert 分类路线账本（互斥、量词正确版）](sources/8b3e891b0988-R1282_QCERT_CLASSIFICATION_ROUTE_LEDGER.md) — unreviewed；原路径 `/home/azureuser/R1282_QCERT_CLASSIFICATION_ROUTE_LEDGER.md`。
- **E0014** · [R1291：下一条 QCert 无界族选择](sources/89c22e7dc1f6-R1291_NEXT_QCERT_FAMILY.md) — unreviewed；原路径 `/home/azureuser/R1291_NEXT_QCERT_FAMILY.md`。
- **E0330** · [actual-blockdiag-product-q2 report](sources/181de5d39e7a-actual-blockdiag-product-q2-REPORT.md) — unreviewed；原路径 `/home/azureuser/actual-blockdiag-product-q2-REPORT.md`。

<a id="x07"></a>
## X07　Q2B2 早期no-no链：有用实现与隐藏witness边界

**历史范围：** 条件构造有源码；新字节不等于新数学；父核身份/本轮编译未验
**已存局部结论（转述旧审计，非本轮验收）：** A46从injective三方向族及closed:∀q i,∃j,q•M_i=M_j构造真实ψ3 MonoidHom，map_one/map_mul有正文。
**首缺/边界：** A10:45–64直接投影beta_cutsToG；四个T15 branches同为目标存在式，dispatcher没有造cut。E1832的历史自审也承认witness存在性未证；不是亲读父核PASS。

关联：R26和Lean历史条件区的来源补充。A46在当前统一源码两命名布局均已有同一证明体；不是漏整合新定理。

- **E1736** · [Q2B2.A10_MultiAtom — T14 / T15 (paper sub-10 / sub-10.1).](sources/82939dd5d4ab-2026-06-30-yachiyo-q2b2-M13-A10_MultiAtom.lean) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-06-30-yachiyo-q2b2-M13-A10_MultiAtom.lean`。
- **E1832** · [Q2B2 no-no 定理 — 穷尽审计（2026-07-01，逐层 tool-verified）](sources/938d49009a48-2026-07-01-yachiyo-Q2B2-honest-audit.md) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-07-01-yachiyo-Q2B2-honest-audit.md`。
- **E1651** · [Q2B2.A46_ResidualPsi3Construction — residual→ψ3 construction lift (八千代 build)](sources/bdcc36c49f7d-2026-07-01-yachiyo-q2b2-A46_ResidualPsi3Construction.lean) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-07-01-yachiyo-q2b2-A46_ResidualPsi3Construction.lean`。
- **E0450** · [Q2 B2 stronger no-no theorem — Lean formalization (M2 surface complete)](sources/7719727c9397-Q2B2.lean) — unreviewed；原路径 `/home/azureuser/.openclaw/_trash/2026-06-29-treeunimodal-q2b2-removal/Q2B2.lean`。

<a id="x08"></a>
## X08　巨大n=5任意子群分类尝试：真漏原件，非成功Lean

**历史范围：** 唯一值得升级提醒的大型旧尝试；不是新增已验成功Lean
**已存局部结论（转述旧审计，非本轮验收）：** E1540保存94117行处全称endpoint及12824行起巨大s5_subgroup_classification证明尝试；与现统一n5模块的witness+surjectivity接口确实不同，应保留完整原件。
**首缺/边界：** 同任务bg.log末尾明确“too slow…stopping…regenerate”；done.json只有status done，无exit/成功build，不能标已编译成功。没有读到绑定该字节的父核接受。

关联：对应Lean有限n5整合的工程历史，而非28机制的新数学路线。全称n5目标可已被Danus总体定理覆盖，不说明这份certificate被kernel接受。

- [E1540保全说明](sources/E1540-PRESERVATION.md)：明确不含完整生成稿；旧原件仍须保留。
- **不迁** `s5_subgroup_classification:12824起；Q2NonoConjecture_at_n_eq_5_full:94117起`：仅迁失败机理、身份与标明的片段，不迁94434行生成尝试；无绑定成功回执；独有原件不能因此删除。

<a id="x09"></a>
## X09　degree6完整FPF有限证据与strict-pointed边界

**历史范围：** 已存有限证据与源hash对应；未数学复验
**已存局部结论（转述旧审计，非本轮验收）：** E0102报告56个共轭类、46个Representable且46个FPF，列1455实际子群计数和64项witness；原结果JSON与报告列SHA一致。E0238明确full-edge四着色不自带额外局部一致性。
**首缺/边界：** 本次不重跑SAT或逐置换验证，不把报告里的finite success升级成新Lean n=6定理；全次数共同selector仍未解。

关联：R03/R14/R25的实质有限证据补充，papers先前只单提degree7 strict报告，不能混淆为同一普查。

- **E0238** · [Boolean-representable 是否蕴含 strict-pointed representable？](sources/4fcff43394e0-boolean_to_strict_pointed_verdict_zh.md) — unreviewed；原路径 `/home/azureuser/boolean_to_strict_pointed_verdict_zh.md`。
- **E0035** · [degree6_boolean_SHA256SUMS](sources/5305cbb97381-degree6_boolean_SHA256SUMS) — unreviewed；原路径 `/home/azureuser/degree6_boolean_SHA256SUMS`。
- **E0102** · [degree 6：Representable ⇒ FPF 的完整有限验证](sources/48695c94f11a-degree6_boolean_report_zh.md) — unreviewed；原路径 `/home/azureuser/degree6_boolean_report_zh.md`。
- **E0077** · [degree6_boolean_results.json](sources/777ec3fcab92-degree6_boolean_results.json) — unreviewed；原路径 `/home/azureuser/degree6_boolean_results.json`。
- **E0203** · [degree6_boolean_verify.json](sources/714142fa8ed7-degree6_boolean_verify.json) — unreviewed；原路径 `/home/azureuser/degree6_boolean_verify.json`。

<a id="x10"></a>
## X10　natural-four/C5 incidence、trade 与 DP Hall 子机制

**历史范围：** 待逐稿父核；候选技术子账而非数学PASS
**已存局部结论（转述旧审计，非本轮验收）：** 现存稿有middle harmonic residual、Čech全face局部lift反例、natural-four/two-edge反审、GDP cycle top/non-top与clique删点CSP归约。
**首缺/边界：** 共同transporter/actual full carrier/whole-owner replay不能由抽象同调或单edge DP无解代替。E0034普通odd binary terminal仍需actual稳定子核；E0096剩unary full-slab/whole-owner门。

关联：R15/R18/R22/R23/R24中未列细节的历史专门子机制。这里只读目标/结尾摘要，全文已保全；不宣告各作者PROVED已获父核。

- **E0115** · [用 two-edge Boolean packets 攻击 rooted four-layer bipartite coherent terminal](sources/8065fa23ab90-A4_bipartite_two_edge_boolean_packet_attack_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/A4_bipartite_two_edge_boolean_packet_attack_zh.md`。
- **E0228** · [normal-`A4` two-edge Boolean packet 敌意反审计](sources/5c9da6088cc0-A4_two_edge_boolean_packet_hostile_audit_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/A4_two_edge_boolean_packet_hostile_audit_zh.md`。
- **E0189** · [R1194 — Boolean colorful-base Hall 定理：精确形式、可证部分与剩余障碍](sources/ed7a54f61b8d-R1194_BOOLEAN_COLORFUL_BASE_HALL.md) — unreviewed；原路径 `/home/azureuser/R1194_BOOLEAN_COLORFUL_BASE_HALL.md`。
- **E0096** · [R1265：Boolean clique blocks 的 actual correspondence closure](sources/cca496677830-R1265_BOOLEAN_DP_CLIQUE_BLOCKS.md) — unreviewed；原路径 `/home/azureuser/R1265_BOOLEAN_DP_CLIQUE_BLOCKS.md`。
- **E0034** · [R1265：Boolean ground-DP cycle blocks 的闭合](sources/74047fe25876-R1265_BOOLEAN_DP_CYCLE_BLOCKS.md) — unreviewed；原路径 `/home/azureuser/R1265_BOOLEAN_DP_CYCLE_BLOCKS.md`。
- **E0226** · [R1275 — actual Boolean component multiplicity bound：反例](sources/5df3793fbdb7-R1275_BOOLEAN_COMPONENT_MULTIPLICITY.md) — unreviewed；failed template；原路径 `/home/azureuser/R1275_BOOLEAN_COMPONENT_MULTIPLICITY.md`。
- **E0024** · [actual orbit Čech 同步不能排除唯一 `C5` component：`q=5` 反审计](sources/33c07103ff78-actual_C5_boolean_cech_synchronization_counteraudit_zh.md) — unreviewed；failed template；原路径 `/home/azureuser/actual_C5_boolean_cech_synchronization_counteraudit_zh.md`。
- **E0025** · [Boolean Hodge / up–down 对“孤立 `C5` edge 表示”的精确裁决](sources/0f73368347c8-boolean_hodge_isolated_C5_edge_residual_zh.md) — unreviewed；原路径 `/home/azureuser/boolean_hodge_isolated_C5_edge_residual_zh.md`。
- **E0112** · [source-empty natural-four 的全 Boolean incidence 归约](sources/31504b31e962-source_empty_natural_four_boolean_incidence_terminal_zh.md) — unreviewed；原路径 `/home/azureuser/source_empty_natural_four_boolean_incidence_terminal_zh.md`。

<a id="x11"></a>
## X11　论文版本缺口：Q2fpf final→FINAL2 与G1/Q3草稿

**历史范围：** 11新TeX/8新PDF内容版本；非新全称FPF或新peer-review接受
**已存局部结论（转述旧审计，非本轮验收）：** P1前身/双语、四模式科普、两版Q2fpf专稿、Q2nono骨架、Cover-2 Step2、Q3/MFP条件稿均为实际完整文本/可读PDF。
**首缺/边界：** final专稿无条件headline依赖未闭聚合；FINAL2摘要降为条件但正文474起仍留“本节证明分类”旧文，不能作为干净全接受版。G1:158–164明确gap；nono骨架TODO非完成论文；Q3只条件全局定理。

关联：补充已有P1/P2/P3/P4/P5版本链及R26/R27相关尝试；新增字节版本不等于11篇独立论文。

- **E1537** · [PROOF-yachiyo-step2.tex](sources/ea0164c6721c-PROOF-yachiyo-step2.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/_tasks/G1-reserve-cover1/PROOF-yachiyo-step2.tex`。
- **E1507** · [q2-strengthened-paper-v5.tex](sources/67a08337f011-q2-strengthened-paper-v5.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/_tasks/q2-strengthened-paper-v5.tex`。
- **E1526** · [q2nono-paper-skeleton.tex](sources/2b52b4888a1f-q2nono-paper-skeleton.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/_tasks/q2nono-paper-2026-07-15/q2nono-paper-skeleton.tex`。
- **E1590** · [q2-lemma-a-zh-v3.tex](sources/73af3cdc9c37-q2-lemma-a-zh-v3.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/inbox/q2-lemma-a-zh-v3.tex`。
- **E1614** · [2026-07-03-yachiyo-q2fpf-paper-FINAL2.tex](sources/9cf9ddabd3f0-2026-07-03-yachiyo-q2fpf-paper-FINAL2.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-07-03-yachiyo-q2fpf-paper-FINAL2.tex`。
- **E1659** · [2026-07-03-yachiyo-q2fpf-paper-final.tex](sources/602e6994a94e-2026-07-03-yachiyo-q2fpf-paper-final.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-07-03-yachiyo-q2fpf-paper-final.tex`。
- **E1740** · [2026-07-05-yachiyo-q3-v12d-paper.tex](sources/fa77de74f917-2026-07-05-yachiyo-q3-v12d-paper.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/comms/outbox/2026-07-05-yachiyo-q3-v12d-paper.tex`。
- **E1589** · [four-patterns-explainer.tex](sources/2dafa7c8559a-four-patterns-explainer.tex) — unreviewed；原路径 `/home/azureuser/.hermes/workspace/exports/four-patterns-explainer.tex`。

## 作用域修正及其他承重对照全文

- **8e2a03a94e15** · [单最大链候选的全链否证及拼接范围](sources/8e2a03a94e15-CHAIN_CANDIDATE_SCOPE_CORRECTION.md) — unreviewed；failed template；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CHAIN_CANDIDATE_SCOPE_CORRECTION.md`。
- **f3286d3f086d** · [联合凸放宽：范围与构造级查重](sources/f3286d3f086d-CONVEX_UNION_SCOPE_CORRECTION.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/CONVEX_UNION_SCOPE_CORRECTION.md`。
- **ef2c581a0275** · [原题：同一有限地面上的非空精确表示](sources/ef2c581a0275-STATEMENT.md) — paper reviewed（历史限定）；原路径 `q2fpf-next/fpf-original-only-after-30eb7c8e/STATEMENT.md`。
- **8e54143c26df** · [连续重发现架构审查：父验收](sources/8e54143c26df-GENERAL_PROOF_ARCHITECTURE_AFTER_REDISCOVERIES_PARENT_REVIEW.md) — unreviewed；原路径 `q2fpf-next/two-closure-structural-restart/GENERAL_PROOF_ARCHITECTURE_AFTER_REDISCOVERIES_PARENT_REVIEW.md`。

## 删除旧资料前，父级仍必须审查

1. 后续尝试库尚有 **1519** 种SHA内容未选；extra的997种对象中尚有 **947** 种未选。两集合可交叠，**不能相加**。未选不是没价值、不是重复，更不是可删除。
2. E1540的7,061,332字节独有生成尝试及三份任务旁证未全文迁入；本文保全说明不能替代旧原件。删除旧根前须另行冷存档或取得明确逐项处置决定。
3. X11只选8个命名TeX锚点；额外11TeX/8PDF全部版本、早期papers、插图/参考文献及版本对应仍须由父级论文迁移账对齐。未检查TeX/PDF版面一致。
4. 被选审查明确引用的 `nonlinear-full-row-fill.md`、`natural-layer-redundancy-relative-generation.md`、`fixed-boolean-algebra-atom-chain.md` 未在本轮允许的索引/归档定位到对应原件；没有越界去读live技能目录。选中稿内展开的证明不等于历史上游全依赖闭合。
5. 其余旧日志、机读状态、额外Lean变体、CAS、引用文献和Git历史由父级独立作保全/删除决定。本任务没有给予任何删除授权。
6. 原文保全与数学成立、历史审核与当前形式验收、索引链接闭合与构建闭合分开。接班者不得把只读保全升级成重新攻证、计算或旧任务恢复授权。
