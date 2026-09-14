# 统一 Lean 工程

默认数学入口：`import PermGroupBoolean`。工具链固定为 `leanprover/lean4:v4.28.0`，依赖以本目录 `lake-manifest.json` 的精确版本为准。

## 从新 clone 重建

在已安装 elan 的 Linux 环境：

```sh
cd Lean
lake exe cache get
cd ..
python3 Lean/scripts/verify_closeout.py --threads 1
```

脚本自定位项目目录，实际构建默认入口及指定检查，再直接编译公开审计并核对名字集合、公理锥和隔离检查。`--threads` 可选1至4，默认1。需要 `taskset`。不在构建中提高 heartbeat/recursion 限额。

不需要旧机器的 `.lake` 符号链接、旧项目对象或私人目录；新环境从锁文件取得公共依赖，并拥有自己的可写输出。不要运行 `lake update` 或擅自升级工具链。公共 mathlib cache 可重新获取，不纳入本仓库。

## 范围与信任

原统一基线实际通过的默认传递闭包为1181个项目模块；指定检查目标并集1187个。45个选定公开声明的类型及公理审计通过，均为标准三公理的子集；不意味着整个库没有 `native_decide` 的编译器信任，也不消除 theorem 参数。

- 原Q2析取、相对正规形、00→10与有根尾保留。
- 完整NONO的 canonical 入口为 `BooleanQ2.DanusQ2NonoConditional.q2nono_of_literatureInputs`，显式HB+DVS。
- 一般FPF只保留诚实条件归约；实际家族和 `Next.*` 后续模块不自动消掉一般余项。
- `PublishedLiterature` 独立入口含明确文献公理。
- `Legacy.*` 为显式历史 opt-in；`Archive/*.lean.txt` 为不编译的历史文本。不得将旧总壳重新导入默认根。

完整目录中另有历史辅助检查路径，不能把默认构建通过说成每个额外文件分别构建过。当前结果地图见 [THEOREM_MAP](../research/THEOREM_MAP.md)，实际信任记录见 [TRUST_BOUNDARY](../provenance/TRUST_BOUNDARY.md)。

`Q2CloseoutPSL28Internal` 是 r1013 复制辅助层的独立 namespace；原重命名分支 namespace 仍保留。XOR 与全局 `Subgroup.blockDiag` 的共享声明各只有一个 owner。数学源码在这次迁移中逐字保持原验收基线，原来整合阶段的兼容调整已包含在基线中。

验证输出在 `.lake/build/closeout-verification/`，是本次真实运行生成的本地制品，不入 Git。原机器接受回执在 [verification/baseline](../verification/baseline/)；新 clone 的结果必须另行实测。
