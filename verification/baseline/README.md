# 原统一基线验收

此目录是**迁移前接受的Lean基线**的精选证据，不是新GitHub clone的冷重建结果。

- [VERIFIED.json](VERIFIED.json)：原实际配置目标构建与直接公开审计成功摘要。
- [FinalPublicAudit.log](FinalPublicAudit.log)：45个选定公开声明的实际完整类型、公理锥和隔离负向检查。
- [EXPORTS.verified.json](EXPORTS.verified.json)：精简声明/范围/公理索引。
- [SEPARATE_AXIOMS.json](SEPARATE_AXIOMS.json)：独立Published NONO的两条文献公理及C3分类否定诊断。
- [source-pins.json](source-pins.json)：迁移起点的全部Lean源码路径/哈希；路径已改为仓库相对位置，没有保留旧机器构建依赖。

基线没有执行额外的完整 `leanchecker` 重放。一般FPF仍未闭，条件接口参数不由公理锥检查消失。

迁移内容检查可运行 `python3 scripts/validate_repository.py --baseline`；今后授权修改数学源码后，旧pin只表示历史基线，不应修改旧证据冒称它验证了新内容。新构建运行 `python3 Lean/scripts/verify_closeout.py`，其精确commit、源码pin和返回码在本地 `.lake/build/closeout-verification/`，GitHub完整验证工作流会上传相应证据。
