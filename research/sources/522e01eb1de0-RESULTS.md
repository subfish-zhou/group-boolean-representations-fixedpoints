# Q2fpf 继续研究：单零轨道反例与互补负载搬运

## 本轮实质结论

1. **SZC 已被结构性纸面反例否定。** 两个独立审读都找到了八点立方体例子；其中 `/home/azureuser/q2fpf-next/szc-adversarial.md` 的三坐标划分版本最简。
2. 父会话另给九点仿射平面反例：`SZC_AFFINE9.md`；独立审计 `affine9-audit.md` 逐项确认，并证明该模板内任意非空互补负载都能搬运保存。
3. **已完成一条真正的 Lean 构造定理，而不是携带结论的 record：** `ComplementPayloadExchange.exact_fpf`。

八点和九点反例都是全幂集上明确的 total map，证明控制全环境置换。没有群扫描、状态扫描、SAT 或数值搜索。只作了几个指定线性变换的小算术校验。反例整体的 Lean 形式化尚未完成；不能将纸面证明混报为 kernel 证书。

## 1. 为什么上一轮候选必须放弃

八点版本：Ω=F₂³，O_i 是第 i 个坐标的两个半空间组成的互补对。令 t 在 O₁ 为零，在 O₂ 为 identity，在 O₃ 为 complement，其余为 full。

这三个内禀可辨的无序二分划分使 Sym(t) 恰为平移群 C₂³；零纤维仅 O₁ 一个轨道。代表 A 的稳定子在 A 与 Aᶜ 各传递，合法非零目标只有 A、Aᶜ、Ω。三种补值分别放出坐标交换 (1 2)、坐标交换 (1 3)、剪切 x₁←x₁+x₂。全部都是实际 ground permutations，不是抽象商反例。

因此，冻结所有原非零行的策略不成立。这个例子还满足 O₁=O₁ᶜ；在同一轨道内部不能假装有第二条独立互补槽。

九点版本的零轨道与互补轨道不同，说明单轨道策略在非中间层也会失败。但那里的两轨道联合搬运能修好。

## 2. 新 Lean 定理的精确范围

文件：`ComplementPayloadExchange.lean`。

给定任意实际 t : BoolSeq n → BoolSeq n，设所有零输入的支集大小都为 k，且 k>0、k≠n−k。定义同载体 u：

```
u(A) = t(Aᶜ)    若 t(A)=0；
       Aᶜ       若 t(A)≠0 且 t(Aᶜ)=0；
       t(A)     其余。
```

这会把互补轨道的旧负载搬到原零行保存，而不是要求它原先空闲。

需要一个明确、只涉及原 t 的隔离条件：

> 对每个大小 n−k 的输入 A，若 t(Aᶜ)≠0，则 t(A)≠Aᶜ。

这是进一步削弱后的条件：允许未修改行的输出大小恰为 k，只排除真正与新标记相同的 complement 输出。

在这个条件下，Lean 已证明：

- u 处处非零；
- `t(Aᶜ)=0 ↔ |A|=n−k ∧ u(A)=Aᶜ`，所以互补域从最终无色函数中内禀可读；
- `Sym u = Sym t`；
- 实际 total map `h(A)=A△u(A)` 满足 `Sym h = Sym t` 与 `FixedPointFree h`。

**该定理允许多个零 source-orbits，允许任意非零互补负载；不要求 regularity、primitivity、已给 marker 或已给 decoder。** 但隔离条件没有从一般 Representable 前提导出，k=n−k 的中间层也未覆盖，不能宣称主定理闭合。

实际验证：

```
'ComplementPayloadExchange.exact_fpf' depends on axioms:
[propext, Classical.choice, Quot.sound]
leanchecker exit 0
```

当前源文件无编译 warning；未捕获异常为零；UTF-8 严格解码通过、无 NUL。日志为 `exchange-compile.log`、`exchange-checker.log`。证明未接入 production facade，也未改动原 QCert 公理。

## 3. 已续派的真正剩余工作

后续批次 `deleg_6baa8e7c` 已实际派出：

- 通过 Copilot CLI `gpt-6-astra` 将最简八点反例做成 Lean 证书；
- 研究互补搬运的最终标记与未修改行碰撞时，能否从原图导出联合搬运；
- 研究自互补中间层如何跨秩搬运，严格保留邻层已有负载。

不继续攻击已反驳的 SZC，不重做已有 regular producer，也不把“companion 非恒定”当成未解障碍。真正剩下的是标记可见性/碰撞与自互补源重合。
