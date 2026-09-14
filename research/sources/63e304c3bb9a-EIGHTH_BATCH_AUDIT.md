# 第八批父会话验收：全层组装与D-refined交换商

## 实际验证

`verify_eighth_batch.py` 对7个新模块逐源码重编译、逐模块独立 leanchecker：全部 exit 0，日志均出现相应 replaying 目标。每个源码在重编译前后的SHA256一致，完整散列见 `eighth-batch-verification/results.json`。

实际源码盘点：7文件，sorry/admit/axiom/opaque/native_decide/fin_cases/interval_cases均为0。CheckAllLayerFPF实际打印17条非空公理锥，AuditRefined打印83条非空公理锥，均仅标准三公理的子集。方法审读覆盖五个生产模块：全层证明中的Finset.univ用于符号化定义全域零源集合，不是执行Boolean状态枚举。

另建 `eighth-batch-verification/CheckUnifiedEndpoints.lean` 同时导入 LowDegreeFPF、AllLayerFPF、RefinedCoabelianFPF；三个真实目标example及五个主终点公理检查通过，独立checker exit 0。此为scratch合并验收，不是production integration。

## 1. 全层任意次数充分条件

`AllLayer.exists_exact_fpf` 对任意n>0、任意实际原f，仅要求：
- 所有非中层的内部秩k（2≤k，2≤n-k）的实际G源商大小≤9；
- 内部中层n=2m、m≥2的实际folded源商大小≤3。

输出实际h，Sym h=Sym f，FixedPointFree h。

内部已完成边界cleanup、common-puncture转位移、全域零源集合严格下降、强归纳及反转位移；轨道界因Sym始终相等而沿全部迭代保留。没有隐藏的零支持、修复器、selector或下降假设。

这是真正无次数上界的条件性生产定理；两个轨道计数前提仍保留，不是任意群原题。

## 2. 真正D-refined交换商生产

`RefinedCoabelianFPF.exists_exact_fpf_preserving` 的实际定义链：

- E固定g的两个端点值；
- D为原loop源的E饱和；
- B≤E逐行保持D外全部原数据；
- T为D中B_A-nonlocal原箭头；
- H=B∩Stab(T)，P为D中B_A-local源。

在端点非不动及[H,H]≤Sym g下，内部生产selector并写回同载体h，证明Sym h=Sym g、FixedPointFree h，且P外/D外全部原行不变。

逆向exactness顺序已经核对：端点→E；D稳定且外行未改→B；从新输出的B_A-locality恢复T→H；解码P内零纤维→G。差元确为sigma*tau^{-1}。源轨道kernel从原g证明，没有外传faithfulness字段。

归一化wrapper作用于endpointSwapNormalize f，所冻结的是正规化后的行，不应宣称原f的端点也逐点不变。

注意：B≤E不自动给新旧最终H的包含关系，因为改变局部稳定子会改变T与P。不能未经证明把本定理说成旧E-local条件的逻辑超集。与旧版本是不同实际构造。

## 当前边界与下一真实扩域

一般 q2fpf_theorem 的外部公理并未因此移除；production未修改。

已实际派发 `deleg_dcb845f4`：
1. 独立审定有限幂零置换群三个不等价刚性三着色的中心循环递归；
2. Copilot完成此纯群论引理的无外部公理Lean证明；
3. Copilot完成实际P/G商作用、忠实性、zero/one/complement三色写回与该引理的接入。

目标是在同一个D-refined包络上，把交换商充分条件放宽为正规且幂零商；这一扩域尚未验收或闭合。证明方案与精确范围见 `NILPOTENT_THREE_PLAN.md`。它不借用未证的全局BGR三色压缩猜想：着色载体是实际P/G，在实际H/G内要求稳定子1。
