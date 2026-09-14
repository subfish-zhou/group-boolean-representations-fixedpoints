# 第十四批：真实仿射对应与内在正规正则结构FPF终验

## 实际验收

父会话全文审读affine-fpf-formal下8模块；verify_fourteenth_batch.py在独占fourteenth-batch-verification/replay-src复制原源码，使用Lean4.28.0与第十三批父验收依赖，全部以-DautoImplicit=false重编译并逐个独立leanchecker。8模块及CheckUnifiedRegularNormal均exit0、零警告；checker日志逐目标确认replaying。78冻结文件散列前后核验一致，新源码与交付hash一致，没有修改生产或旧source/olean。

75个声明全类型/公理锥检查通过，只有标准三公理。16个终点共32个依赖对确实包含CoprimeAffine.exists_three及RelativeColouring.Actual.writeback_of_exactColouring。type/value/构造子遍历拒绝旧nilpotent/supersolvable终点、normalizer逃逸、不安全机制和非标准公理；没有新增opaque，继承Lean.opaqueId/String.Internal.append不冒称不存在。源码census全部禁用项及fin_cases/interval_cases为0。

证据：fourteenth-batch-verification/results.json、source-census.json、各compile/checker日志和联合入口。

## A：载体共轭的真实FPF接通

AffineConjugacy显式给e:X≃V诱导的置换群共轭、子群对应、OrbitClosed和ExactColouring双向转移。AffineActual仅要求同一e把actual imageH恰好送到Gamma φ；imageG对应和轨道闭性全部内部导出。主链真实调用新仿射生产并拉回原P，经SourceOrbit集合商和原ternaryWrite直解码；不以抽象群同构替代作用相容。

A提供direct/normalized compiledMap、完整Spec、存在性及FPFRepresentable。

## B：图表从内在条件构造，不再是caller义务

设X有限、K≤Perm X，R : Subgroup K。条件严格为：
- R正规在K中；
- R阿贝尔且在X上正则：∀x y∃!r:R，r·x=y；
- K/R阿贝尔；
- Nat.card R与Nat.card(K/R)互素。

RegularNormal.exists_three对任意轨道闭G≤K内部生产精确相对三色。非空X选择x0，r↦r·x0给真实坐标；点稳定子A=K_x0经共轭忠实作用R；商映射限制给A≃*K/R，从而得到A阿贝尔及互素。显式h=r a分解证明整个K的共轭像恰为Gamma，不仅仅是包含。空X单独处理，没有强行构造空集到非空群的等价。

RegularNormalActual把K取为原g在writable源P上的实际作用像imageH g；G像轨道闭由原kernel内部导出。因此最终actual入口不再接收色、图表、G像对应或轨道闭证明，不要求原G正规/次正规，也不要求K超可解。

入口：RegularNormalActual.{compiledMap,compiledMap_spec,exists_exact_fpf_preserving,fpfRepresentable,normalizedCompiledMap,normalizedCompiledMap_spec,exists_normalized_exact_fpf_preserving,normalized_fpfRepresentable}。

同载体总映射的精确Sym和FPF、P/D外冻结、端点保持、三通道palette及decodedSkeleton完整。direct保留端点安全；normalized保留正次数，并在endpointSwapNormalize f上重新计算结构，冻结也相对该函数。

## 仍有范围限制与后续

本批A/B均完成；已不再只是仿射producer与实际consumer分离。但仍须上述真实结构条件，未从任意Representable推出。全称超可解相对三色与一般Q2fpf仍开放，production qcertRecoverability_axiom未移除。

为放宽全P作用须具有正则子群（非空时传递）的限制，已派deleg_a2e3906e实现逐真实K轨道的局部结构生产/拼接，并在canonical core的实际轨道商上提供更深入口。必须对局部G限制像取轨道闭包，不能假定它自动轨道闭。任务见orbitwise-affine-fpf-formal/BRIEF.md；当前未计为完成。
