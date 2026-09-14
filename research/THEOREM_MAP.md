# 定理、完整证明与 Lean 入口

本表是导航，不以短标题替代全部类型。默认前提是 Ω 有限非空、G 为原坐标作用中的实际子群；每条仍须展开源码的 section 参数。`standard-only` 仅指已审选定声明的证明值公理锥，不抹去 binder，也不覆盖全库。

## 原 Q2 与局部正规形

完整纸面证明： [papers/core/](../papers/core/) 中 P1；总报告“同一坐标集上的精确表示”与相对正规形章。

| 精确声明 | 含义与前提 | 源码 |
|---|---|---|
| `BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable` | 正次数，Representable G ⇒ FPF∨NONO；不要求 G≠1；baseline standard-only | [TailFSurgeryAssemble](../Lean/PermGroupBoolean/Q2/TailFSurgeryAssemble.lean) |
| `BooleanQ2.TailFSurgery.exists_relative_tail_surgery_normal_form_for` | 每个 f₀ 有同 Sym 的 f；F_G 外完全保留、内部没有不动点，且 FPF∨NONO | [TailFSurgeryNormalForm](../Lean/PermGroupBoolean/Q2/TailFSurgeryNormalForm.lean) |
| `BooleanQ2.thirdType_iff_exists_fullyFixed_fixed` | ThirdType 恰是存在一个内部函数不动点 | [Q2](../Lean/PermGroupBoolean/Q2/Q2.lean) |
| `BooleanQ2.TailFSurgery.exists_relative_rooted_tail_normal_form` | 给定精确 f₀，只改 F_G，恰留一个内部根；不限制原外部不动点 | [FixedPointSymmetrySquare](../Lean/PermGroupBoolean/Q2/FixedPointSymmetrySquare.lean) |
| `PermGroupBoolean.Mode00ToMode10Bridge.mode00_to_mode10` | 给定 exact FPF 才产生同群、唯一不动点为 one 的代表 | [Lean 主库](../Lean/PermGroupBoolean/) |

P1 证明顺序：像与补集不变性 → 二环加尾/二点边界 → 拼接 → 对外部置换按逐点固定、仅集合保持、移出 F_G 分三类排除 → 相对正规形。它不靠分类表或未知 FPF producer。

## 完整 NONO 和四模式

完整纸面证明： [papers/core/](../papers/core/) 中 P5b。先读本原关系/十例与交错边界，再读二点块、三点块、大块矩与完整有限前沿、非传递 2E 供给与累积锚、最终组装。有限前沿必须保留逐值预算、重复秩/末秩充电、特殊格及低端根表，不能缩成库名列表。

- 主入口 [DanusQ2NonoConditional](../Lean/PermGroupBoolean/Q2nono/DanusQ2NonoConditional.lean)：
  `BooleanQ2.DanusQ2NonoConditional.q2nono_of_literatureInputs`
  接收 `HB : HelfgottBabaiSymmetricChainBound` 与 `dvs : DallaVoltaSiemonsInput`，得到 `PermGroupBoolean.Q2nono.Q2NonoConjecture`。结果包含正次数、G≠⊥、Representable；primitive、全部 imprimitive 与 intransitive 已实际组装。不是旧四 producer 接口。
- `BooleanQ2.DanusTransitive.imprimitive_d3_noNo_of_representable` 是全部块数的三点块分支；`imprimitive_noNo_of_representable` 是 d=2、3、≥4 dispatcher，均显式 HB，见 [DanusTransitive](../Lean/PermGroupBoolean/Q2nono/DanusTransitive/)。
- [PublishedLiterature](../Lean/PermGroupBoolean/Q2nono/PublishedLiterature.lean) 的 `BooleanQ2.PublishedLiterature.q2nono_theorem_final` 用两条独立文献公理实例化上述入口；它是 opt-in，不是标准锥无外部输入证明。
- [FixedPointSymmetrySquare](../Lean/PermGroupBoolean/Q2/FixedPointSymmetrySquare.lean) 中：
  - `BooleanQ2.fixedPointSymmetry_four_patterns`：单个函数的四模式逻辑穷尽。
  - `BooleanQ2.fixedPointSymmetry_breaking_and_mixed_realizations_of_literatureInputs`：HB+DVS ⇒ 每个非平凡可表示群的 01 与 11。
  - `BooleanQ2.fixedPointSymmetry_four_realizations_of_explicit_inputs`：HB+DVS+`QCertRecoverabilityHypothesis` ⇒ 四张代表。

新入口增加参数，不能当旧无参名的同类型替换。局部有根尾保持外部不动点集，所以不能凭 01→11 得到一般 00。

## 一般 FPF：两端已证，中间仍为输入

[Q2fpfMain](../Lean/PermGroupBoolean/Q2fpf/Q2fpfMain.lean) 的 namespace 为 `PermGroupBoolean.Q2fpf`：

| 入口/接口 | 准确身份 |
|---|---|
| `Q2FpfConjecture` | 原非平凡、同载体 FPF 目标的命题定义，不是证明 |
| `q2fpf_conditional` | `QCertRecoverabilityHypothesis → Q2FpfConjecture`，已证消费者；QCert producer 未闭 |
| `q2fpf_mixed` | 消费 `Q2fpfMixedRoutingHypothesis`；实际审计 `audit_mixedRouting_iff_target` 表明与原目标等强 |
| `Representable → KActExact` | 全部有效标签共同恢复 G，不保证选成一张图 |
| 可复原有效基 → FPF | 无色、源不冲突、完整残余稳定子的证书消费者 |

P5b 的 `R`/QCert 明确要求生产可复原有效基，历史 KnownFinite 是十四个**具名实际嵌入**，不自动按抽象同构/共轭闭包。已经新增 FPF 家族，不等于 production QCert 的量词域已被改写或 recoverability 自动缩域。

## 已验 FPF 子类与真实结构条件

以下是代表入口；不是所有模块的逐一证明审查。

| 声明 | 范围 |
|---|---|
| `PermGroupBoolean.Q2fpf.arbitraryRegularSubgroup_fpfRepresentable` | 原实际正则子群，非平凡/regular 条件；不是任意抽象同构作用 |
| `PermGroupBoolean.Q2fpf.fullWreathDirect_fpfRepresentable` | 正次数标准完整 wreath；不覆盖其全部真子群 |
| `PermGroupBoolean.Q2fpf.q2fpf_cyclic`、`q2fpf_relation` | 实际循环群/普通 Boolean relation group |
| `PermGroupBoolean.Q2fpf.allGroundOrbitRegular_fpfRepresentable` | 每个实际地面轨道限制均 regular |
| `PermGroupBoolean.Q2fpf.allGroundOrbitMarker_fpfRepresentable` | 每个限制都有 `MarkerEndpointFPFDatum`；不是一般表示性自动给出 |
| `LowDegreeFPF.q2fpf_of_degree_le_five` | n≤5、非平凡且 Representable 的全称终点 |
| `LowDegreeFPF.fpfRepresentable_of_degree_le_four` | 正次数 n≤4，不需非平凡性 |
| `AllLayer.fpfRepresentable_of_orbit_bounds` | 每个内部非中层实际源轨道≤9；中层 folded 互补源轨道≤3 |
| `SupersolvableNormalizerFPF.fpfRepresentable_of_normalized_subnormal` | 在 `endpointSwapNormalize f` 的实际对象上，ActualSubgroup 次正规且 NormalizerQuotient 标准超可解 |
| `RegularNormalActual.normalized_fpfRepresentable` | 实际 imageH 中正规正则阿贝尔 R、阿贝尔商和互素阶 |
| `OrbitwiseActual.normalized_fpfRepresentable` | 各实际环境轨道限制满足其 Structure，保原全局耦合 |
| `OrbitwiseCoreActual.normalized_fpfRepresentable` | 实际 normalCore 轨道商各限制满足正规正则阿贝尔/阿贝尔商/互素阶结构 |

源码按 [Q2fpf](../Lean/PermGroupBoolean/Q2fpf/) 与 [Next](../Lean/PermGroupBoolean/Next/) 定位；重点文件为 [LowDegreeFPF](../Lean/PermGroupBoolean/Next/LowDegreeFPF.lean)、[AllLayerFPF](../Lean/PermGroupBoolean/Next/AllLayerFPF.lean)、[SupersolvableNormalizerFPF](../Lean/PermGroupBoolean/Next/SupersolvableNormalizerFPF.lean)、[RegularNormalActual](../Lean/PermGroupBoolean/Next/RegularNormalActual.lean)、[OrbitwiseCoreActual](../Lean/PermGroupBoolean/Next/OrbitwiseCoreActual.lean)。不能只抄 `normalized_fpfRepresentable` 的短 header 而漏掉 section 中结构参数。

## 本原分类：三个不同层级

1. **正确纸面本原完成**：低次数 → 自然交错资格排除 → DVS relation-or-ten → 普通关系 FPF 与项目本地七正三负。DVS 十项是四个 set-transitive 加六个 proper orbit-equivalent lower actions，不是十个 EndCl 负例；七正端点归项目。来源见 [SOURCES.md](SOURCES.md) 的本原/DVS 主题。
2. **有效 Lean 消费者**：[PrimitiveConditionalDispatcher](../Lean/PermGroupBoolean/Q2fpf/PrimitiveConditionalDispatcher.lean) 定义 `PrimitiveDVSClassificationOutcome G`，分 relation、n≥4 naturalAlternating、degree-aligned same-carrier DVS exception；`PrimitiveDVSClassificationOutcome.toFPFRepresentable` 还接收实际 primitive 与 Representable。给定一个 outcome 不等于已对所有本原群生产 outcome。
3. **失效旧全称 producer**：[Legacy/PrimitiveClassification](../Lean/PermGroupBoolean/Legacy/PrimitiveClassification.lean) 的 `PrimitiveDVSClassificationHypothesis` 为假；[ClassifierBoundary](../Lean/PermGroupBoolean/Legacy/ClassifierBoundary.lean) 的 `ClassifierBoundary.not_PrimitiveDVSClassificationHypothesis` 用自然 C3 证明。其消费者属于空前件，不是未证但可随便填的输入。

## 纸面后续终点：不得遗漏，也不冒称全部机器完成

| 成果 | 精确边界与完整入口 |
|---|---|
| 普通源四色 QT | f(A)∈{∅,A,A补,Ω} ⇒ QTf 每行非空且同 Sym；T 为根邻位对合，Q 填空。普通源四色已付，根旗/实际边四色不是同一规格。见 [研究报告](../papers/report/) 的普通源四色节与 [SOURCES](SOURCES.md) |
| 二闭 G² 与相对投影 | 安全 q、二闭 C、B=SymΓ(q)∩C≠1 ⇒ **另有**安全 q′，SymΓ(q′)=B；保留 n−2 压缩及 Whiston/Cameron–Cara、CFSG、小次数依赖。不是 q 本身逆包含 |
| 非互素阿贝尔仿射相对三色 | 有限阿贝尔 V、A≤Aut(V) 阿贝尔、H=V⋊A 自然作用；轨道闭 G≤H ⇒ Stab_H(c)=G，无需互素、无需 H 超可解。完整 [A06](notes/A06.md) |
| 普通超可解、幂零与实际正规化子三色链 | [A17](notes/A17.md)、[A22](notes/A22.md)、[A23](notes/A23.md) 为完整论证；已有相应 Lean baseline，不沿用旧“未编译”状态否定较晚整合 |
| 强连通/简单 Boolean 扩张 | 较小载体一般命题作为归纳前提；最小反例的每张 C-exact 输入强连通。多元生成元组插值不等于一元安全表 |

核验范围与迁移 pending 见 [STATUS.md](STATUS.md)；数学剩余见 [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md)。
