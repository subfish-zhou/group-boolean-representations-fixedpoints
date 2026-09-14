# Q2：接班入口

**原 Q2 已证；完整 NONO 已有 HB+DVS 两参数 Lean 入口；一般 Q2fpf 未闭。** 本仓库用于保存源码、完整核心证明和精炼研究史。它不是继续研究的自动授权，也不依赖旧机器、旧工作树或聊天记录才能理解。

## 先固定问题，不要由名字猜结论

设 Ω 为有限非空地面，Γ=Sym(Ω)，X=P(Ω)。采用右作用 A^σ=σ⁻¹(A)。总映射 f:X→X 的精确坐标群为

> Sym(f)={σ∈Γ : 对所有 A，f(A^σ)=f(A)^σ}。

`Representable G` 指同一个实际子群 G≤Γ 存在这样的精确代表；G≤Sym(f) 仅为等变，不是 exact。令 F_G 为被每个 g∈G 固定的子集集合（地面 G 轨道的所有并）。函数不动点 Fix(f) 与 F_G 不同：

- **FPF / 00**：Fix(f) 为空。
- **NONO / 01**：Fix(f) 非空，且与 F_G 不交。量词是每个不动点各有某个群元移动它，不要求同一个群元移动全部不动点。
- **10 / 11**：分别只有内部不动点，或内外不动点都有。两位依次记录内部、外部不动点的存在性。
- `ThirdType` 指有内部不动点，不是“该群没有 FPF/NONO 代表”。

原 Q2 是正次数下 `Representable G → FPFRepresentable G ∨ NoNoRepresentable G`，不排除平凡群。它不是两个分支同时可实现。一般单分支 NONO、Q2fpf 入口另有非平凡性前提。

## 独立重建理解的阅读顺序

1. [研究状态](research/STATUS.md)：分清纸面、Lean 条件参数、外部公理和迁移验收。
2. [定理地图](research/THEOREM_MAP.md)：由精确声明回到实际源码。先看原 Q2 相对正规形，再看 NONO 完整组装，最后看 QCert 条件入口。
3. [完整核心论文](papers/core/)：P1 是原 Q2 的独立完整证明；P5b 是 NONO、四模式结构及条件 FPF 的完整扩展稿。论文中的历史形式化段不能覆盖当前接口。
4. [研究总报告](papers/report/)：先读“同一坐标集上的精确表示”“一般无不动点表示”“后续正向证明”，再读机制史与最终边界。
5. [精炼历史](research/HISTORY.md)、[失败机制](research/FAILED_APPROACHES.md)、[开放边界](research/OPEN_PROBLEMS.md)。28 个机制合并补审的 11 个主题，不是 39 个新定理。
6. 要恢复一条长证明或反例，按 [完整研究锚点主题索引](research/SOURCES.md) 找正文；早期完整小稿为 [research/notes/](research/notes/)，A01–A23 的用途见历史索引。摘要不能替代这些正文。

## 最重要的已付与未付

已付的不止原 Q2：实际正则、完整花环、普通关系、低次数及真实结构条件家族已有 Lean baseline；普通源四色 QT、二闭 G² 存在性桥、非互素阿贝尔仿射相对三色也已在纸面完成，不应重列为未解。后三项不能一并冒称已 Lean 化。

尚未付的是一般同地面单张安全 exact 表。对位移表 u，h(A)=A△u(A) 保持完整 Sym，且 h 无不动点当且仅当 u 每行非空。这里允许改写全部旧行、全部旧值；冻结非零行、固定调色板、额外 decoder、strict-W 都不是原题要求。

在已知纸面本原与二闭结果、并保留其文献依赖的意义下，剩余是非传递 G<G² 和传递非本原 G<G²。旧 `PrimitiveDVSClassificationHypothesis` 已被 C3 反驳，不可拿来证明本原全称 Lean 结果。

## 迁移后的验证入口

遵守 [AGENTS.md](AGENTS.md)，指定唯一构建 owner。依赖与工具链安装准备好后，在仓库根运行：

```sh
python3 Lean/scripts/verify_closeout.py
```

脚本按自身位置定位 Lean 根；会构建指定目标、重新 elaboration 公开审计、核选定公理锥与隔离检查，不只是读一个旧 PASS。它使用 Linux 的 `taskset` 和 Python CPU affinity 接口；工具链与依赖锁定见 [Lean/](Lean/)，不要用 `lake update` 代替复现。

既有机器成功仅为 **baseline**。源码已经发布并独立clone／解压核对；GitHub独立报告构建及解压版报告构建通过。Lean冷构建的最终结果须单独核对 [Full verification 运行](https://github.com/subfish-zhou/q2-research/actions/runs/34846808565)，不从其他检查推断成功。新增历史材料见 [补充说明](research/HISTORY_SUPPLEMENT.md)。重跑时同时核本次命令退出、对应日志与提交，不凭残留PASS文件验收；不要同时启动第二份昂贵构建。
