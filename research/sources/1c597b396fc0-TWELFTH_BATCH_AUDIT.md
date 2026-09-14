# 第十二批：超可解正规化子商完整FPF入口终验

## 父会话验收

已全文审读 `supersolvable-fpf-formal/` 五个新增Lean文件。`verify_twelfth_batch.py` 将其复制到父会话独占 `twelfth-batch-verification/replay-src/`，依赖第十一批父验收产物，以匹配Lean4.28.0执行逐源码重编译和独立leanchecker。五模块及联合入口探针全部exit 0；checker逐个实际重放目标。未原地重编、未改冻结source/olean。

- 47项公开数学声明公理打印仅标准三项。
- 八条终点逐类型和值依赖遍历，全部实际包含新SupersolvableThreeColors生产；未走旧幂零着色或旧FPF终点。
- 72个冻结文件散列前后不变，新增源码与交付散列一致。
- 新源码axiom/opaque/sorry/admit/native_decide/fin_cases/interval_cases均零。
- 完整依赖继承13个已冻结primitive：Lean.opaqueId、String.Internal.append及Mathlib Real/Filter生成wrapped声明；它们不是新增opaque或非标准公理。未宣称完整闭包opaque-free。
- 联合探针同时导入新兼容入口、LowDegreeFPF、AllLayerFPF，实际实例化正规化次正规入口、无G正规性假设的幂零H入口、正规H/G超可解入口。

证据：`twelfth-batch-verification/results.json`、逐模块日志、source-census.json、CheckUnifiedSupersolvableFPF.lean。

## 完整公开链

`SupersolvableNormalizerFPF` namespace：

实际NormalizerQuotient → range超可解 → 新普通三色 → selectedColour → 原ternaryWrite → 真实正规化子交等式 → 次正规逃逸。

主要入口：
- `compiledMap_spec_of_subnormal`
- `exists_exact_fpf_preserving_of_subnormal`
- `normalizedCompiledMap_spec_of_subnormal`
- `exists_exact_fpf_preserving_of_normalized_subnormal`
- 对应FPFRepresentable入口。

direct条件为原g端点非不动点、G=Sym g在实际H内次正规、实际N_H(G)/G标准超可解。normalized条件在endpointSwapNormalize f上重新求值，保留正次数；冻结相对于该正规化函数。

所有规格都有同载体实际总映射、精确Sym、FPF、P/D外冻结、三通道范围及decodedSkeleton。最终无外供颜色、刚性、递归或块结构参数。

三类兼容也各有direct/normalized实际构造：幂零NormalizerQuotient（经of_nilpotent）、G正规H且H/G超可解（经真实商等价）、H幂零（经商兼容与L的正规化子条件，不额外要求G次正规）。它们全部走新颜色生产，不用旧终点替代。

## 范围与下一结构问题

本批完整入口已终验，不再只是第十一批存在性探针。一般Q2fpf仍开放；没有证明任意Representable满足这些结构条件。production未改，qcertRecoverability_axiom未移除。

已实际派发 `deleg_b0ebe422`，研究有限超可解ambient内轨道闭子群是否总有G不变相对三色，尝试真正移除次正规性。该命题尚未判定；不能从普通D(H)≤3或L∩N_HG=G直接推断成立。任务与边界见`relative-supersolvable-three/BRIEF.md`。
