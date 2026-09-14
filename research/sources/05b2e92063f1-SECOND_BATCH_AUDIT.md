# 第二批独立验收与续推

## 八点反例：已完成父会话内核验收

实际读取 `szc8-formal/SZCEight.lean` 全部源码；SHA256 与交付一致：
`f3c04cb30c6696c4f6594eb2f83393f7692a65c436caa7ce4c5ca9c8196c8b86`。

父会话重新生成 SZCEight.olean 后运行匹配 Lean 4.28.0 的 `leanchecker --verbose SZCEight`：编译 exit 0、checker exit 0，完整 checker 日志为 `replaying SZCEight`，没有异常。定理 `SZCEight.exact_counterexample` 的锥为 `[propext, Classical.choice, Quot.sound]`。

真实定理量词：具体 `t : BoolSeq 8 → BoolSeq 8` 的 `Sym t` 非平凡；零纤维恰为 O1 且恰为 A1 的一个 Sym(t)-轨道；不存在处处非零、在 t 的非零行全部等于 t、且对称群仍为 Sym(t) 的 q。

它没有假设期望的精确群相等，不携带外部 datum。Lean 中无需进一步分类 Sym(t) 为平移群；这项具体群识别目前属于纸面证明，不冒充此 Lean 定理的结论。

方法：固定六个八点置换的逐坐标核验；固定行之间的分离；一般固定目标 y 从两次平移不变性推导为两岸常值，再分两个 Bool 值的四种组合。任意 Boolean 输入 x、任意候选函数 q 和对称性证明均为结构推导。没有枚举 256 个 Boolean 状态或全部置换/群。

## 两条新正引理：纸面核验通过，尚待 Lean

读取 rank-collision-research.md 全文。固定 k>0、k≠n−k，零输入仅位于 rank k，令每个 rank-k X 的联合输出为 `(a,b)=(t(X),t(Xᶜ))`，则 b 非零。

A：若所有这些源满足 a≠X，则同时移动 `(0,p)→(p,X)`、原 `(p,X)→(X,p)`，其余不变。由最终第二输出等于 X 或最终第一输出等于 X 的优先分类解码，无碰撞。

B：若所有这些源满足 a≠b，则再移动原 `(X,p)→(p,p)`，剩余状态不变。最终依次按 `第二=X`、`第一=X`、`两输出相同` 解码，四支互斥。p=X 的零支专门进入 `(X,X)`，不会与其他支重叠。两条条件互不包含，不能将 B 描述为 A 的逻辑推广。

这两条都是根据原图可读条件产生新的 actual total map，不是假设 decoder/exactness 的接口。它们仍不证明原图总有空终端。

报告引用本地 ComplementPayloadExchange 旧 rank 排除条件；父会话已把它削弱为真实 complement 等式排除。新引理 A/B 仍进一步覆盖原 complement 行真正碰撞的情形，因此不是重复旧叶模块。

## 新负结果的严格边界

1. 三元十坐标例：纸面论证有效。九个非背景 pair code 分别固定前九坐标划分；singleton Hamming 邻集让剩余坐标重标记不能依赖前九坐标，故完整 Sym(t) 是坐标内符号置换群。真实源稳定子在 A/Aᶜ 两岸传递，允许十个指定互补源对轨道任意非零重选时仅有九种 code，碰撞释放真实坐标交换。
   **必须保留固定 mutable pool P 的限制。** 默认 (T,T) 背景中的其他源并未开放；这不是整个两层均开放的反例，也不是证明某个将所有 diagonal 行纳入的闭包算法必败。
2. 十六点邻面门例：纸面论证有效。邻面位匹配是实际无冲突配对，不增加位容量。balanced 两位门引理在十二个实际 profile 上强制保留中秩输出位，故不能减少零行。窗口外 exact header 已独立压到正则平移群，所以不可逆地重写整个窗口反而能成功。
   **仅否定统一可逆两位门。** 不否定任意三秩重写，不否定允许丢弃对称性冗余数据，不否定 Q2fpf。

因此后续不继续扩大这两种已失败的 compiler 声称一般性；正向推进是落地 A/B，并攻整个两层开放的存在性，而不是只在原有限源池内打转。
