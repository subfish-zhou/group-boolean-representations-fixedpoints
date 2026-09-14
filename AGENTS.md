# 接班 AI 工作约束

## 授权与所有权

- 先读 [START_HERE.md](START_HERE.md) 和 [research/STATUS.md](research/STATUS.md)。默认任务是保存、理解、核对；开放问题清单不是攻证指令。
- 未经用户明确授权，不开展新数学、枚举/SAT/GAP 研究、文献攻关或无限后台任务；不恢复历史“继续下一轮”调度。历史运行记录不代表当前机器状态。
- 写操作严格遵守当次 allowlist；不因打包或复现任务顺带修改数学源码、旧原件、依赖锁或论文主张。不得删除未授权材料。
- Lean 代码编辑与构建必须有唯一 owner。其他 worker 只做有界只读审查或独占文档工作；不并发冷重建，不争用同一 checkout，不以增大资源参数掩盖失败。
- Git/GitHub、发布、分支改写、远端可见性变更和运行清理均须有对应授权；本地准备成功不等于远端发布成功。

## 不得改变的数学规格

1. 保留原 Ω、原 G≤Sym(Ω)、原坐标作用和同一张最终单值表。不得换成抽象同构群的正则作用、额外坐标/顶点、带颜色族或辅助图的自同构群来宣布原题成立。
2. `G≤Sym(f)` 与 `Sym(f)=G` 分开证明；反向包含须从最终表自身恢复，不由旧表、外给 decoder 或群交免费获得。
3. 展开实际定义和全部 section 参数。函数不动点与群完全固定层、普通与相对颜色、二闭包与子集闭包/EndCl 不得混用。
4. 不新增假公理、`sorry`、`admit` 或隐藏目标字段填补项目未解义务。条件定理可以诚实存在，但不得报告其参数已证明；不可满足前件的消费者不是无条件结果。
5. `QCertRecoverabilityHypothesis` 是项目未解输入，不是许可文献公理。HB、DVS 的 Published opt-in 公理须显式披露；若要核外部来源，另行核准确原文、特化和对象运输。
6. C3 反驳旧全称 primitive 分类，不反驳正确纸面本原结果；S3 marker、SZC8、locality、固定模板反例不自动反驳一般 FPF。
7. 原 Q2 析取、NONO 单分支、FPF 单分支、单函数四模式穷尽、同群四种实现分别记账。NONO 必须含不动点存在性。

## 证据与执行

- 只以实际命令、退出码、精确目标和对应源码身份报告构建；超时、中断、无结果、`done` 标签不等于 PASS。
- 45 个选定声明的标准三公理锥不代表整个库没有 `native_decide` 信任，也不证明显式 binder。`PublishedLiterature` 不属于 standard-only 声明。
- `Archive/Legacy` 文本保存失效壳，不参与编译；不得为“兼容”把它重新导入默认根。`Legacy.Externals` 的历史聚合公理不是本轮核准文献边界。
- 复现入口是 `python3 Lean/scripts/verify_closeout.py`。运行前确认依赖安装与锁文件、Linux 工具和可用资源；脚本会真实构建并写本地日志。完整冷重建资源和迁移 PASS 必须有新回执，不继承旧机器缓存结果。
- 修改声明后同步 [research/THEOREM_MAP.md](research/THEOREM_MAP.md) 与状态；最终验收同时核实际类型、公理锥、import 隔离和目标覆盖。不得把没有核验的额外文件并入通过范围。
- 引用用仓库相对路径。完整论证从 [research/SOURCES.md](research/SOURCES.md)、[papers/core/](papers/core/)、[papers/report/](papers/report/) 找，不要求访问旧聊天或旧绝对路径。
- 发现来源冲突，保留版本与证据层级，优先当前实际类型/证明体及绑定该对象的验收。文件名 `FINAL`、较晚时间、哈希匹配本身不裁定数学真伪。

交付只报告实际改动、核验范围和剩余边界。历史成功称 baseline；清洁 clone、冷重建及远端发布在取得新证据前保持 pending。
