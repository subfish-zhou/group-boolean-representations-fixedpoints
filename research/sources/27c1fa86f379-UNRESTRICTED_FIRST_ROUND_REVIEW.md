# 一般Q2fpf第一轮：父会话纸面验收与后继

已全文审阅两份最终报告，接受其已证明部分为纸面结果，不是Lean验收。

- unrestricted-locality-boundary/PAPER_RESULT.md：SHA256 89fe73ba7ddef3e86b06a3b4f8cc415d40ba6eac545a1618efab4acbe7a4f815。
- unrestricted-fpf-exchange/PAPER_RESULT.md：SHA256 77909a3a31153cb558b108f4cd746fd749673f432cc94d29ab4db5bde43026d1。

第一稿列举了另一个checkout的production路径；父会话另查真正production `/home/azureuser/wt-q2fpf-integrated-r1013/PermGroupBoolean/Core.lean`第175–176、208–209行，以及Q2/Q2.lean第39–40行，所用Sym、Representable、FixedPointFree语义与本次论证一致。未改生产文件。

## 已核清的结果

1. 内部层反控实际具有非平凡地面G，只有其可写源像为1。k≥2的族在boundary cleanup后原样不变，真实B源稳定子有四个非空地面轨道，完整local fibre为16，FPF删去统一模板后只余15。源上同模板换位保整张冻结表，确实排除所有local修补。无界指n与k无界，源数16和补集大小17固定。
2. 非局部链的decoder只需要D受端点envelope保护，并只在D内使用唯一前驱；不要求链在全功能图中孤立。单loop改写版本靠唯一非E-local行恢复原源，论证成立。本族不是Q2fpf反例，更不是任意冻结修补反例。
3. 对一般G，F=Fix_X(G)上构造从∅可达的单环，任意新对称都逐点固定整个F。因G等变保证旧f(F)⊆F，被擦除的旧行在新群内自动可恢复；F外保持不变。因此精确式Sym(C_G(f))=Sym(f)∩Y成立。非空地面保证环长至少2。
4. 所述两源轨道交换来自同一qb，G等变、单值和FPF均自动保持；两条σ见证源都写回才确保σ被杀。它没有自动排除新对称。
5. 对K=Sym(h)、L=Sym(h+Δ)，J=K∩L确等于Stab_K(Δ)。L≤Y由保留F环保证；L·h全部在以h+Δ为中心、半径m的球内，故两两源Hamming距离≤2m。轨道稳定子公式给指数比界。该证明包含全部新对称，不依赖L≤K。
6. q0/q1特殊差为Ω乘剩余loop集指标；在K内保持完整差支撑等价于同时保持q1，故该全支撑稳定子为G。只能据此得真实旧群损失指数，不能推出新群净下降。

## 对一般目标的一个直接推论

固定这同一个F环不损失一般存在性：若某h在任意允许改写下已是精确G的FPF表示，则C_G(h)仍是FPF，且Sym(C_G(h))=G，因为G≤Y。这只是允许把一般搜索域限制到同环FPF表的严格归约，不是先假设搜索域里已有exact解。该域非空可由对全局补集map施行同一环交换得到。

## 未完成及后继

一般Q2fpf未闭合，新的交换判据q>ω未从任意原表示推出；不能将它包装成最终假设。本轮不启动反控族形式化或任何子类扩展。

deleg_201e13ee已接续实际非单点源轨道的临界交换平台：允许多轨道改写和旧非loop/skeleton改变，目标一般逃逸/最小反例矛盾。旧deleg_20bd85fa本回调仅补齐交接，不重复派发已经完成的两路。
