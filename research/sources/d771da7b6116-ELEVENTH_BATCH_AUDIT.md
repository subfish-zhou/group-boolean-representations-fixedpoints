# 第十一批验收：标准超可解群性质、普通三色与实际FPF接入探针

## 实际执行

父会话审读了群性质与着色两路全部14个Lean文件。`verify_eleventh_batch.py` 将新源码复制到独占 `eleventh-batch-verification/replay-src/`，按真实import拓扑重编译并逐模块独立leanchecker。Lean4.28.0匹配bin置PATH首位；从stage导入新源码重编译产物，旧依赖使用第九/十批已验收目录。

结果：14模块及`CheckUnifiedSupersolvable`全部源码compile/checker exit 0，checker逐个输出确切replaying模块名。群性质CORE_READY中的冻结源码/olean散列在验证前后全部匹配；两路源码前后均无改动，未覆盖共享产物。

公理打印：群性质审计18项、着色审计54项、联合探针4项，均仅标准三公理的子集。源census：axiom/opaque/sorry/admit/native_decide/interval_cases零；6处fin_cases全部在SupersolvableThreeTemplates，逐处核对仅固定Fin3标签恒等式或三种特定颜色的构造，不是群、Boolean状态或参数实例扫描。

证据：`eleventh-batch-verification/results.json`、source-census.json及各模块compile/checker日志。

## 群性质语义

`FiniteSupersolvable.IsSupersolvable A` 仅封装标准全局正规循环列存在性：底到顶、相邻递增、每项正规整个A、相邻实际商循环。`isSupersolvable_iff_finite_series` 双向连接至Fin(m+1)上的有限单调全局正规列。基础表示虽然使用Nat索引，有限列反向由截断尾部构造，未偷换成次正规列或循环目标字段。

子群/满射/range/同构闭包、首个非平凡循环正规项及有限幂零兼容全部内部证明。循环因子由实际商单射/满射搬运；有限幂零兼容对实际群阶归纳，中心循环子群商严格下降。

## 三色主定理

`SupersolvableThreeColors.exists_distinguishing_perm`：任意有限X及标准超可解K≤Perm(X)，存在一个c:X→Fin3，K内保色稳定子为1。无外供着色、半正则性、块塔或归纳成功参数。

载体强归纳内部完成限制像、循环正规项、子群特征和半正则性、实际轨道像、缺色、特殊块两个标点消除共轭作用以及空/单块边界。只主张一个刚性色；并未沿用对S3错误的“三个不等价刚性色”加强命题。

## 实际FPF探针已接通

父会话`CheckUnifiedSupersolvable.lean`同时导入SupersolvableThreeColors、NormalizerCompatibility、LowDegreeFPF及AllLayerFPF，并证明命名定理：

`ParentSupersolvableAudit.actual_fpf_join`

假设同一原g端点非不动点、G=Sym g在实际H中次正规、实际NormalizerQuotient g标准超可解，结论为

`∃ h : BoolSeq n → BoolSeq n, Sym h = Sym g ∧ FixedPointFree h`。

证明实际通过range超可解→新三色→原ternaryWrite→真实交等式→次正规逃逸，没有把颜色/刚性留给caller。该探针公理锥为标准三项，且另有有限幂零输入经新类走新三色的编译例子。

## 仍在途与全题边界

`deleg_059a7835`已交付完整命名映射、preserving规格、正规化及兼容入口，并由父会话独立重编译/checker验收；详见`TWELFTH_BATCH_AUDIT.md`及`twelfth-batch-verification/results.json`。因此本批存在性探针之后的正式接入也已完成。

结构条件仍为G在实际H内次正规和实际N_H(G)/G超可解；不能以H超可解或原G超可解替代。一般Representable尚未推出这些条件。production未改，qcertRecoverability_axiom未移除，一般Q2fpf仍开放。
