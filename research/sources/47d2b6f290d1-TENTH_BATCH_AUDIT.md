# 第十批验收：正规化子着色与次正规逃逸

## 已完成的父会话验证

父会话全文核读 `normalizer-extension-paper-audit.md`：文件完整，含全部证明和最终判定。回调中的单次patch失败警告不等于最终工件缺失；实际读取已确认落盘。

已审读 `normalizer-extension/` 全部8个Lean文件，尤其实际正规化子、源商作用、核、次正规拉回/逃逸及最终四类入口。`verify_tenth_batch.py` 把新源码复制到独占 `tenth-batch-verification/replay-src/`，使用Lean 4.28.0、独立输出及此前父验收的第九批依赖；核对旧底层散列及新增源文件前后散列。

8模块的源码重编译与逐模块leanchecker全部exit 0；重放输出逐个精确匹配模块名。联合探针同时导入 `NormalizerCompatibility`、`LowDegreeFPF`、`AllLayerFPF`，再次编译/重放通过。探针显式实例化无G正规/次正规参数的幂零包络入口。

首次联合探针省略存在量词的函数类型，触发 `_root_.Sym` 与 `PermGroupBoolean.Sym` 名字歧义；补充 `h : BoolSeq n → BoolSeq n` 后全套复跑通过。不是生产证明失败，也未修改worker源码。

`Checks`的48项非空公理打印及联合探针的4项均仅标准三项。三轮依赖遍历通过，禁止新结果调用旧RefinedNilpotentFPF终点绕过新证明。新源码census：axiom/opaque/sorry/admit/native_decide/fin_cases/interval_cases全部零。继承闭包含核心Lean.opaqueId与String.Internal.append，不能声称整个闭包无opaque；它们不是本项目新增公理或新增opaque。

证据：`tenth-batch-verification/results.json`、逐模块日志、source-census.json、联合探针。

## 实际数学终点

对同一原g定义G=Sym g、H=envelope g，K=H⊓G.normalizer。K/G中的G是实际subgroupOf K，不是把不正规的H/G当群商。

1. G在H内次正规，且K/G幂零：`NormalizerTernary.exists_exact_fpf_preserving_of_subnormal`。
2. H幂零，无需额外G正规或次正规：`NormalizerTernary.exists_exact_fpf_preserving_of_nilpotent_envelope`。
3. 两类均有正规化入口：`exists_exact_fpf_preserving_of_normalized_subnormal`、`exists_exact_fpf_preserving_of_normalized_nilpotent_envelope`。

每类都提供实际map、Sym精确等式、FPF、P/D外冻结、三通道范围与decodedSkeleton恢复。direct保留g(0)≠0、g(1)≠1；normalized要求正次数，结构条件及冻结都针对endpointSwapNormalize f。

新硬点由内部证明完成：K在实际P/G上作用，核恰G；内部三色产生h；L=Sym h满足G≤L≤H及L∩K=G；次正规限制/正规化子逃逸或L的幂零正规化子条件推出L=G。全H在P/G上作用从未被假定。

原正规终点通过实际K=H、商乘法等价、作用相容以及新终点适配，未直接调用旧FPF终点偷渡。

## 范围

这是已独立形式化验收的结构域推广。没有证明任意Representable的见证都满足次正规性、正规化子商幂零或包络幂零；也没有据此展示新旧实际输入域严格包含。一般Q2fpf尚未闭合。production未修改，qcertRecoverability_axiom未移除。
