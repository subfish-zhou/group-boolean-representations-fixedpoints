# 第七批：中层完整修复、四点终点与统一低次数结论

## 1. 父会话验收结果

已核读 middle-repair-formal 的全部13个生产模块，并执行14个模块（含 CheckMiddleRepair）的逐源码重编译、独立 leanchecker。全部退出0；重放日志均实际出现相应目标，无异常。编译前后源码哈希均与 manager 交付快照一致。

证据：`seventh-batch-verification/results.json`、逐模块 compile/checker 日志；执行脚本 `verify_seventh_batch.py`。源码盘点14文件零 sorry/admit/new axiom/opaque/native_decide/fin_cases/interval_cases。CheckMiddleRepair 输出中98条非空公理锥均只含标准三公理；无公理声明亦无需增加信任。

文件规模为14模块、1431源码行，最大模块是231行的检查入口。它们按作用、库存、源商、计数、交换、回填、归纳、端点分层，不是逐参数复制模板。

## 2. 已验证的数学范围

`MiddleThree.exists_middleOrbitRepair`：任意 n=2m>0、任意实际 t，若其实际无序互补源对的 Sym(t)-轨道商基数≤3，则生产实际 u，Sym(u)=Sym(t)，中层全部非零，中层外逐点不变。

完整核验链包括：
- Sn×C2 的真实右作用，C2 同时补根并交换输出；
- 完整 signed 稳定子与三个安全目标环境轨道的分离；
- 实际图只需 G×C2 等变，没有假设其在整个环境群下不变；
- 四点注入 folded 源商的鸽巢证明，实际产生未占用安全轨道；
- 保根、环境等变的 orbitSwap 对合；
- κ兼容保证中层第二输出恰是补源第一输出，因此回填单值；
- 正反 exactness 与严格坏根递减，强归纳结束。

`MiddleThree.degreeFourFPF_spec` 对任意 BoolSeq 4 上的函数 f 给出 actual degreeFourFPF f，证明其 Sym 等于 Sym f 且 FixedPointFree；不要求非平凡性。无序源商≤3通过“朝坐标0定向→删除该坐标→剩余singleton计数”在Lean证明，未列举六个源或S4子群。

## 3. 实现较纸面方案的合理简化

MiddlePaletteSplit 不再按一个/两个区域 split 分别做大小计算。它复用 nine-palette 的 splitPair，证明 flip 对槽的作用必为 (i,j)↦(flipIndex j,flipIndex i)，其中0固定、1与2交换；再取三个不被该翻转相连的槽 (0,1)、(0,2)、(1,1)。这仍证明完整 signed 稳定子，且局部引理加强到任意 proper 根；balanced 假设只在中层回填时使用。

方法说明：有固定三个编码槽及翻转位上的有限分支，用于证明编码恒等式；没有坐标置换、子群或 Boolean 源状态的穷举。不能将“无禁用枚举”夸张成“没有任何有限分支”。

## 4. 父会话统一的低次数真实终点

新文件 `LowDegreeFPF.lean` 已实际编译并独立 checker 通过：

```lean
LowDegreeFPF.q2fpf_of_degree_le_five :
  ∀ {n : ℕ}, n ≤ 5 →
    ∀ G : Subgroup (Equiv.Perm (Fin n)),
      G ≠ ⊥ → Representable G → FPFRepresentable G
```

只有原问题的非平凡性、可表示性和明确次数上界；没有附加 orbit/codec/classifier 假设。正次数≤4的版本不要求G非平凡；n=0在统一主定理中由G非平凡排除。另有 actual-function 存在版本，终点是实际 `Sym h = Sym f ∧ FixedPointFree h`。

LowDegreeFPF源码SHA256：`c391f20add51cab4138fafe84544ce46c019ea950da28dd4fe91b2082a1e07b3`。
三个公开终点公理锥均仅 `[propext, Classical.choice, Quot.sound]`。

## 5. 下一步回到无界次数

已实际派发 `deleg_5ca89f66` 两路Copilot：
- 统一任意次数的全层9/3轨道条件，内部完成边界正规化与全零源严格下降，不将每层修复器作为额外参数；
- 将E-local交换商生产链升级为真实D-refinement：原loop的E饱和D、冻结D外行得到B、以B_A定义非局部箭头和最终包络。

这两项仍在途，不能预先列为已证明。当前全部工件仍在production外；未改变一般 q2fpf_theorem 的外部公理依赖。低次数≤5闭合不是无界结论，n≥6的一般问题仍开放。
