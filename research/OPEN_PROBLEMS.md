# 开放边界：不是自动研究计划

此页记录项目收尾时真正未闭的命题，不声明已证明其在整个学界开放。继续攻证必须另获授权。已证前驱、反例和完整来源分别见 [THEOREM_MAP.md](THEOREM_MAP.md)、[FAILED_APPROACHES.md](FAILED_APPROACHES.md)、[SOURCES.md](SOURCES.md)。

## 1. 一般同地面 Q2fpf

Ω 有限非空，Γ=Sym(Ω)，1≠G≤Γ，已有 actual exact f:PΩ→PΩ。目标是同 Ω 上存在 h，SymΓ(h)=G 且 h(A)≠A 对所有 A 成立。

等价目标：存在 u:PΩ→PΩ，每行非空且 SymΓ(u)=G；变换 h(A)=A△u(A) 双向保完整群。允许全部旧行和值重选，不要求冻结原 nonloop、双射、固定模板、额外根或 decoder。

已有正确纸面本原与二闭桥（文献依赖保留）后，完整剩余是：

- 所有非传递 G<C=G²；
- 所有传递非本原 G<C=G²。

这里 C 是有序地面点对二闭包，不是子集轨道闭包或 EndCl。C 与 G 有相同轨道和不变块关系，但 C 未必正规化 G，未必作用于 G 源轨道商。安全 C-exact G 经已证存在性桥可换成另一张 Γ-exact G；不能对同一表免费推出逆包含。

**真正反例须同时满足**：同作用有 exact 输入；并排尽所有非空 G_A 不变输出的共同选择。现有局部/模板反例没有做到这一点。

## 2. 直接等价的共同选择问题

对各 G 源轨道代表 A，安全值恰是 G_A 地面轨道的非空并，按 G 运输。取所有这样的独立选择，得完整安全候选域。对 G<K≤C，坏事件 E_K 是“整张表仍 K 等变”。一般所需是全部极小真扩群坏事件的并不覆盖该域，或完整 exact 计数严格为正。

已付完整候选参数化、事件概率、真实 join 交事件公式、损失模恒等式和局部界；未付全族联合预算/非覆盖。逐 outsider 可避、所有安全表共同群为 G、两两交 G、实值分离或存在域外 exact 点，均不能代替某一张安全 exact 表。

## 3. 路线特有的剩余，不是原题唯一义务

| 路线 | 已有前驱 | 真正未证的此路线步骤 |
|---|---|---|
| QCert | Representable→KActExact；可复原有效基→FPF | 从共同有效标签生产无颜色、源不冲突、完整稳定子为 G 的残余单图；非有限余项仍未闭 |
| reduced-list / ReverseTail | exact map 给 OutsideExactIn；ReverseTail+XOR 条件消费者 | 同一 reduced-list assignment 同时 one-avoiding 并避所有 minimal-overgroup bad sets |
| exact-W | 给定普通无色 exact Z⊆W(M) 的 complement-minus 桥；空 source fibre 合法 | 生产 global exact Z；master 的 U 只属于这个更强充分出口，**不是一般 Q2fpf 唯一必要首缺** |
| 全安全最小群/交换 | 一次完整群下降、真实新旧对称账已有特定结果 | 每一步竞争者留在所用极值域，且一般保证完整新群阶严格下降；不得由交群下降替代 |
| 森林证书/实流/多项式 | exact 子族、真实损失、实值分离与安全消失理想 | exact 子族有安全点、二值标记共同恢复、或安全域非消失；辅助域非零不够 |
| 非传递切片/子直积 | 真正小表群的局部替换和条件运输 | 保全部跨参数同构型、跨地面轨道耦合与全 C 逆包含；限制像 Representable 不自动成立 |
| 非本原块/带根删点族 | 真实共同块系、条件核像与带根安全族 | 消去额外地址，写回同 Ω 单张表，保跨块运输和全 C 逆包含 |
| 简单 Boolean 扩张 | 有归纳前提的强连通与生成元组插值 | 一元安全表；core_G(G_A)=1 不给 G_A=1 或等变有序生成元组 |
| Scott/frame/FOMC/RPP | local full-base、实际 quotient、header 与条件 lift | 共同 frame、copy-moving top/full-ground outsider、actual carrier 同型与共同 transporter、无色全局 producer |

这些行是不同充分路径或等价表示的账，不要求后来证明逐一完成它们；某条更强接口被否定也不否定原题。

## 4. 一般标准超可解相对三色

H≤Sym(Y) 是有限标准超可解实际作用，G≤H 为相对轨道闭子群（逐个保持 G 点轨道的 H 元素恰为 G）。是否总有固定标签三色 c，使 Stab_H(c)=G？

已有核/core 压缩、不传递局部闭包、本原终点及阿贝尔仿射终点；一般 core-free 传递非本原的厚薄块同步仍未闭。普通刚性三色只处理目标子群为 1，不能替代相对命题。

**不要再列作数学缺口**：非互素有限阿贝尔 V、A 自然仿射域的相对三色已纸面完成，见 [A06](notes/A06.md)。仍未完成的是其新证明的 Lean 化，以及将其用于任意 Boolean 表时所需的实际仿射作用资格；不能直接删除旧互素 Lean 的前件。

## 5. 非数学 pending

迁移清洁 clone、锁定依赖准备、完整冷重建资源实测、GitHub 远端读回是工程验收，不是数学缺口。degree6/degree7 旧有限证据、Scott bank 旧计算记录未在本次重放；巨型 n=5 旧生成证明没有成功编译回执。它们均不能抵扣一般未证步骤，也不能由工具失败推出数学反例。
