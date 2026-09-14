# 失败、受限反例与禁止的推断

**这里没有一般 Q2fpf 的反例。** 失败可能是一个假模板、一个缺失的全称 producer、一条条件路线，或一次执行中断；必须分开。完整机制史见 [HISTORY.md](HISTORY.md)，长来源见 [SOURCES.md](SOURCES.md)。

## 已反驳的接口与局部模板

| 对象 | 真正被否定的命题 | 不能据此推出 |
|---|---|---|
| 旧 `PrimitiveDVSClassificationHypothesis` | 自然 C3 不属于 relation、n≥4 alternating 或给定 DVS 行，故该全称分类为假 | 正确纸面本原 FPF 链为假；单个 typed outcome 消费者为假 |
| 自然 S3 的自由 Boolean marker | `MarkerEndpointFPFDatum` 强前件无实例 | S3 无 FPF，或一般表示性自动给 marker |
| SZC8 单零轨道 | 八点 actual exact 表不能在冻结全部原非零行时清空零轨道并保群 | 允许改全部行的原题失败 |
| refined locality | 所述实际内部域/冻结表中仅 local 输出不能修复 | 同冻结域不可能；[A16](notes/A16.md) 同例有非局部链，甚至只改唯一 loop 的出口 |
| 固定互补池与库存 | 特定池可饱和；自互补中层没有第二独立槽 | 已证库存条件修复失效，或已排全部安全域 |
| 固定六规范候选 | 八点平移表使六候选均非 exact | 普通源四色未解；同表已有 QT 出口 |
| 可逆门/zeta/秩掩码 | 可逆不保证安全；有实际同输入门族阻断，包括特定十六点与四十八点例 | 全表自适应或按 G 的所有存在性构造失败 |
| 逐值安全解码/仿射压缩 | [A13](notes/A13.md) 否定全值域逐值编码及特定仿射混合 | 相关输入的所有非线性合并均不可能 |
| 概率—陪集比例界 | [A03](notes/A03.md) 实际偶翻块反例否定候选比例；同例有 FPF | 一般全安全非覆盖为假；不同多项式可无证共享此反例 |
| fixed-XOR clone 容量 | 同 source 两枚 active labels 的 exact irredundant meet 可只有一条 fixed-XOR 槽 | 任意 FPF writer 不存在，或带重数 Hall 条件已自动成立 |
| 双五点对角 A₅ | 全局有安全 exact，单份限制像 A₅ 却无 Representable 资格 | 原题有反例，或可以对每个地面限制像直接套原题归纳 |

Lean 反例包括 `ClassifierBoundary.not_PrimitiveDVSClassificationHypothesis`、`audit_S3_no_marker_datum`、`SZCEight.exact_counterexample`；源码导航见 [THEOREM_MAP.md](THEOREM_MAP.md)。

## 曾被误当作终点的跳步

### 交群不是一张表

多张安全表两两共同群为 G、全部标签共同群为 G，不保证其中一张群恰为 G。coatom/覆盖数条件有真实消费者，但一般群不自带这些条件。丢颜色、取并、末端选择、首点或响应图压缩会丢区分信息。旧 P3/P4 将 QCert 聚合当 proposition 所得一般 FPF/四模式不能继承。

### 旧群损失不是完整群下降

破坏一个旧对称不保证群阶下降，新对称可能同时出现。交换仅使交群变小不足以排除不可比增群。反过来，实流符号起点和活动层标记确有一次真实完整群下降，不能抹成“从未下降”；未付的是下一步仍在相同极值域、保旧标记并继续下降。一次成功不是无环迭代。

### 逐个逃逸不是共同赋值

逐 outsider 可逃逸、各 face 有 lift、森林每次翻色 exact、交事件计数正确，均不等于同一个安全赋值。被动固定值可使幸存事件条件概率不减；边际比较不控制全族并。扣交项须用交概率下界，事件不独立。

### 商载体与实际作用不能偷换

- C=G² 不自动正规化 G；只有合资格的正规化子才作用于 G 源轨道商。
- L∩N_H(G)=G 不单独给 L=G；需次正规逃逸或实际幂零包络条件。
- 小表完整群不等于预想限制像；切片同群不保跨参数运输，块核与顶群不自动构成直积或完整 wreath。
- FOMC projection child 还缺 framed carrier 的显式等变同型、全 fibre 和**一个共同** lift。一般 orbit quotient 不是标准 W/逐 copy 字母乘积；逐端 lift 不是共同 transporter。
- Scott local full independent base 内恢复 diagonal，不处理全部 copy-moving top、full-ground outsiders、共同 frame 与最终无色合并。较小共同重标号包络的证明不能升格为 full base。

### closure、辅助资料和量词不能代付

HPR closure 等式或全特征函数族不给一张安全表。exact incidence 资料不自动压成 strict-W。exact-W complement-minus 消费者允许空 source fibre，缺的是 global exact Z 生产；U 只是该更强子目标首缺，不是原题唯一必要入口。

RPP/HET/W-NEST 的类型分派、header 和真正较小次数 padding 可复用，但 dispatcher 完备不等于 terminal producer total；同次数 whole-target replacement 可循环重述 selector，条件 Kraft<1 不是已证全称 noncover。简单 Boolean 扩张的多元插值、core-free 稳定子不能替代原一元表或自由源。

## 论文与形式化时间错位

- P2 曾有链差无证再减二、二次退化仅删一根、七串只写三串、有限前沿仅列库名、表外锚“编码”等缺口。P5 已用真实预算、完整前沿与空源可达锚替换；不能照抄旧 standalone 证明。
- 独立 Q2fpf `final` 强 headline 不受证明支持；`FINAL2` 摘要虽条件化，正文仍有旧分类段。G1/Cover-2 明示 gap、NONO skeleton 有 TODO、Q3/MFP 全局结论有条件，均非清洁完成稿。
- A10/T15 的目标字段投影不生产 witness；A46 三方向 ψ3 确有构造且已接统一库，不能当补审新增定理。
- QCert 无参公理壳与旧 NONO 孔洞壳已隔离为文本。改为参数是诚实接口修复，不是证明参数；标准公理锥不能洗掉空前件或隐藏目标。

## 计算和执行失败不是数学结论

巨型 n=5 子群分类尝试的 `done` 不能覆盖真实日志“过慢停止”；无绑定该字节的 build PASS，不推荐替换当前有限入口。degree6 旧 SAT/独立计数与 degree7 Boolean/strict-pointed 普查是不同证据，收尾未重放必要证书全集，不能合称一般 FPF 或新 Lean n=6 终点。Scott finite bank 有 symbolic skipped-construction 行，不是全部动态重算。

超时、网络错误、退出 1、Broken pipe、无 RESULT 或后台终止只说明执行/交付状态。历史“下一轮”“active”不得用于恢复已停止研究；本文件不固定旧 PID、挂载或本机进程事实。
