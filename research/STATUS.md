# 当前状态与信任边界

本页是收尾 baseline 的接班摘要，不是新数学审定或迁移成功声明。完整证明入口为 [核心论文](../papers/core/)、[研究报告](../papers/report/) 与 [研究锚点](SOURCES.md)；实际声明见 [定理地图](THEOREM_MAP.md)。

## 数学状态

| 对象 | 当前结论 | 必须保留的限定 |
|---|---|---|
| 原 Q2 | 已证，Lean 选定入口 standard-only | 正次数，原作用、同 Fin n；FPF∨NONO；不排除平凡群 |
| 给定代表的相对正规形 | 已证 | 保完整 Sym；F_G 外逐点不变；F_G 内清除不动点 |
| 完整 NONO | 完整 HB+DVS 两参数 Lean 入口已验 | 非平凡且 Representable；三类作用构造已组装，不再留四个 producer 参数 |
| Published NONO | opt-in 文献公理实例化 | 标准三公理之外另有 HB、DVS 两公理；不是无外部输入证明 |
| 有根尾与 00→10 | 已证 | 局部切换内部不动点，保持外部不动点；不生产一般 FPF |
| 01/11 实现 | HB+DVS 显式参数版已验 | 非平凡可表示群 |
| 四模式实现 | HB+DVS+QCert 参数版已验 | QCert 尚未内部产生；四模式逻辑穷尽不等于四种实现 |
| 一般 Q2fpf | **未闭** | 没有一般证明，也没有原题全安全域反例 |
| FPF 已证子类 | 多个真实 Lean 家族入口已验 | 实际正则/完整花环/关系/循环、低次数、库存界及实际包络结构条件不可删除 |
| 本原 FPF | 正确纸面分类链已付 | 文献依赖、低次数、同载体分类与项目七正三负保留；不等于旧全称 Lean classifier 已成立 |
| 二闭 G² 与相对→全环境存在性桥 | 纸面已付 | 投影产生另一张表；非平凡交群，n−2 文献压缩依赖；非整套 Lean 化声明 |
| 普通源四色 QT | 纸面已付 | 规范输出 ∅、A、A补、Ω；不是任意根旗/实际边四色降二色 |
| 非互素阿贝尔仿射相对三色 | 纸面完成并有既有父核 | 有限阿贝尔 V 与 A≤Aut(V)，自然仿射作用、相对轨道闭性；旧 Lean 链仍保互素 |
| 一般标准超可解相对三色 | 未闭 | core-free、传递非本原厚薄块同步；普通刚性三色不能替代 |

## Lean baseline 实际覆盖

- 固定工具链 `leanprover/lean4:v4.28.0`；mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`。以 [Lean/](../Lean/) 内锁定文件为准。
- 既有整合构建退出 0；默认根 `PermGroupBoolean` 及四个指定审计目标的并集为 1187 个项目模块，默认根传递闭包为 1181 个。
- 最终源码敏感公开审计退出 0，45 个选定公开声明的 `#check @…` 与 `#print axioms` 集合一致，公理锥均为 `{propext, Classical.choice, Quot.sound}` 的子集；隔离检查通过。
- 所选目标含 `PermGroupBoolean.CloseoutAxiomCheck`、`PermGroupBoolean.PublishedAxiomCheck`、`PermGroupBoolean.Legacy.ClassifierBoundary`、`PermGroupBoolean.TopLevelAxiomCheck`。不是“每份保留源码都单独通过”。
- 源基线记录 1265 个 Lean 源模块/脚本路径，其中其余 78 条不属于已测试目标闭包；部分是 opt-in、额外检查或历史辅助路径。
- 构建复用了依赖 seed 与部分项目对象；当时分段日志有 1111 个默认模块出现 `Built`，其余 70 个复用有效对象。不能称整轮从零编译全部 Mathlib 或独立 `leanchecker` 递归重放；后者未执行。

### 公理分账

默认活动闭包无项目 `axiom` / `sorry` / `admit`，活动源码的 `sorry` / `admit` 为零，但整个环境不只标准三公理：历史有限证明存在 `native_decide`，顶层检查实际列出 `Lean.ofReduceBool` / `Lean.trustCompiler`。

独立 [PublishedLiterature](../Lean/PermGroupBoolean/Q2nono/PublishedLiterature.lean) 的 `q2nono_theorem_final` 另依赖：

- `BooleanQ2.PublishedLiterature.dallaVoltaSiemons_published`
- `BooleanQ2.PublishedLiterature.helfgottBabaiSymmetricChainBound_published`

本次收尾未重新核阅两篇文献全文。六条旧聚合公理隔离在 `Legacy.Externals`；历史 QCert 无参壳、NONO 孔洞壳及相关包装留作 `Archive/Legacy` 文本，不参加默认编译。

## 状态冲突如何读

- 旧小稿“未形式化”可能已被较晚整合覆盖，如幂零/普通超可解三色、正规化子与互素实际仿射链。非互素仿射新证明显然不能由旧普通三色文件代替。
- 原导出账中 `breaking_mixed`、`four_conditional` 曾混有先前 Published 形式的 header/category。本仓库的精简基线索引不再携带这些旧字段；当前实际入口是 HB+DVS 与 HB+DVS+QCert 显式参数，见 [FixedPointSymmetrySquare](../Lean/PermGroupBoolean/Q2/FixedPointSymmetrySquare.lean)。历史原稿不据此改写，当前状态按真实类型记账。
- 纸面正确本原链与 `Legacy` 中已反驳的 `PrimitiveDVSClassificationHypothesis` 是不同对象。

## 迁移验收矩阵

- 旧统一工程与公开审计：baseline PASS。
- 源码发布、独立clone与源码tar恢复：已核对精确提交及文件哈希。
- GitHub独立报告构建与解压版报告构建：PASS。
- Lean独立冷构建：PASS；[运行34846808565](https://github.com/subfish-zhou/q2-research/actions/runs/34846808565)的构建与直接公开审计均退出0。测试提交为8e70728，后续交接补充未改整个Lean目录；完整来源与范围见[迁移验收](../verification/MIGRATION_ACCEPTANCE.json)。未额外执行全库leanchecker。
- 后续分拣与补充原件：[HISTORY_SUPPLEMENT.md](HISTORY_SUPPLEMENT.md)；其中历史脚本、蓝图和旧Lean不是新增验收成果。
- 旧数据删除：未授权、未执行；源码发布不等于整根可删。

命令重跑失败时，即使目录还留着旧PASS或PDF，也不能当本次成功。完整冷重建的资源事实须从该次实测获得，不从旧缓存构建外推。
