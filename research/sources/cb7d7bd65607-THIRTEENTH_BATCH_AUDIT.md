# 第十三批：相对着色核心与互素阿贝尔仿射三色终验

## 实际父验收

已读两路数学源码及审计模块共19文件，并在父会话独占thirteenth-batch-verification/replay-src中按依赖重编译、逐模块独立leanchecker。verify_thirteenth_batch.py实际exit 0，19模块及CheckUnifiedCoprimeAffine均编译/checker exit 0，日志确认逐个replaying目标。新源码hash与交付一致，发布olean前后未变；未原地重编冻结产物、未改production。

数学模块全部-DautoImplicit=false。RelativeColouringAudit中的两个定义核对example隐式声明universe u，按发布选项默认autoImplicit编译；RelativeColouringEnvironmentAudit亦用默认选项。未修改冻结源码。这是审计文件选项差异，不是数学证明未完成。

新源码census：axiom、opaque、sorry、admit、native_decide、fin_cases、interval_cases均0。主定理及实际打印的数学声明公理锥仅标准propext/Classical.choice/Quot.sound。相对核心的type/value/构造子依赖遍历拒绝不安全机制、项目自有公理、正规商sourceAction和normalizer escape；实际通过。仿射主定理的12个必需生产依赖全部存在，包括cocycle_fixed_point、exists_split_translate、markedColour_captures、away_orbit_closed、阿贝尔二色及colour_inverse_translate。

EnvironmentAudit中的全环境公理清单不是主定理公理锥；不能将已导入但未被证明使用的Lean.ofReduceBool/sorryAx等列成目标依赖。继承primitive也不等于新增opaque。

证据：results.json、source-census.json及各compile/checker日志均位于thirteenth-batch-verification/。

## 已完成数学及精确范围

1. RelativeColouring.normal_compression_perm：对正规N≤G的所有调色板数k给原作用与真实N轨道作用像之间的精确着色等价，核仅≤G，未冒称核=N。可用来整体压缩core。
2. RelativeColouring.exists_two_of_abelian：内部选择代表并构造相对二色，覆盖空载体。
3. RelativeColouring.Actual.image_orbitClosed：在actual writable域P上由原orbit_kernel内部推出实际G像轨道闭，不假定原H在P上忠实。
4. RelativeColouring.Actual.writeback_of_exactColouring：在原P上直解码原ternaryWrite，不经需要正规性的SourceOrbit作用或正规化子逃逸。同载体精确Sym、FPF、P/D外冻结、端点、palette、decodedSkeleton均已证明。但此定理仍是接收ExactColouring的消费者。
5. CoprimeAffine.exists_three：任意有限阿贝尔V、A，忠实φ:A→MulAut V、阶互素、G≤真实Gamma φ且轨道闭，得到公共ExactColouring 3 Gamma G。没有G正规/次正规/split/共同不动点额外条件；无需H超可解，也没有把V缩为素域向量空间。

完整仿射链使用B=真实斜率像在V/U上的cocycle平均（不是平均G），平移共轭整个G使它split，标记完整U捕获M=集合稳定子，只在M中取V/U实际像，阿贝尔二色后逆共轭回原G。所有步骤已内部证明。

## 不可越过的边界

联合探针同时实例化泛型仿射生产和actual消费者，并与LowDegreeFPF/AllLayerFPF联合导入；它没有把两端通过尚缺的仿射作用等价直接接起来，因此本批不能宣称完整actual仿射FPF入口已完成。

已派deleg_ff903984在affine-fpf-formal/接入：先严格载体共轭下imageH=Gamma φ，再由actual imageH的正规正则阿贝尔R及阿贝尔互素H/R内部构造坐标/点稳定子图表，最终消除caller着色与caller图表。两层完成状态须分别验收。

一般超可解相对三色仍开放。本原及不传递最小反例归约目前仍是纸面层，不由本批自动宣称已Lean化。production外部qcertRecoverability_axiom未移除，没有从任意Representable推出新的仿射结构条件。
