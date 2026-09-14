# 信任边界

这是研究交接快照，不是“一般Q2fpf已经解决”的发布。

- 默认 `Lean/PermGroupBoolean.lean` 导出已证明的结果与明确条件接口。原接受基线的默认闭包1181模块；指定检查并集1187模块；未单独构建的历史辅助文件不自动加入通过范围。
- `Lean/PermGroupBoolean/CloseoutAxiomCheck.lean` 枚举45个选定公开声明。原基线实际审计全部是 `{propext, Classical.choice, Quot.sound}` 的子集，新环境由随仓库验证器重新检查。
- 这个集合不消除 theorem binders，也不意味着整个环境没有 `native_decide`。历史有限证明中可出现 `Lean.ofReduceBool`、`Lean.trustCompiler`，不能把它们藏在“standard-only全库”说法后。
- 完整NONO的默认入口显式HB+DVS；独立 `Q2nono.PublishedLiterature` 的终点另依赖两条已列名的文献公理。文献原文与特化的重新核查不属于这次搬家。
- 一般FPF的QCert非有限余项是项目开放输入，不是允许塞进默认环境的已发表定理。
- `Archive/Legacy` 的 `.lean.txt` 保存旧QCert facade、NONO孔洞及其派生包装，不参与编译。`Legacy.PrimitiveClassification` 保存已被C3否定的旧全称分类，否定诊断单独构建；单个typed outcome的有效消费仍在可信库。
- `Legacy.Externals.*` 是历史聚合公理的显式opt-in，不是默认入口，也不是本次核准的外部来源。
- 纸面已审结果、未审草稿、实际计算证据、Lean内核证明、文献依赖与纯机制反例分别标记，参见 [STATUS](../research/STATUS.md)。

原回执在 [verification/baseline](../verification/baseline/)；新clone的实际记录由验证器与GitHub工作流生成。没有运行过的 `leanchecker` 重放不写成通过。源码哈希相同、作者写着FINAL或worker退出0都不能单独证明数学闭合。
