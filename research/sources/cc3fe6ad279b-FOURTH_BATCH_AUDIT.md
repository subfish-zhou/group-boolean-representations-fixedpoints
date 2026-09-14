# 第四批验收与无条件边界层正规化

## 1. SingletonRepair：完整实际端点已独立验收

源码：`singleton-formal/SingletonRepair.lean`。
SHA256：`0eae29f80dbca4616172019eced793953c2703cffa021ae1bc25264a8b6e594b`。
父会话读取完整源码，重编译 exit 0；全部公开端点的公理锥为 `[propext, Classical.choice, Quot.sound]`。

独立 checker 首次发生**模块定位错误**：`Could not find any oleans for: SingletonRepair`。已确认 olean 存在；将相互嵌套的 LEAN_PATH 根改为子目录在前、父目录在后，重放 exit 0，日志为 `replaying SingletonRepair`。失败和成功日志分别保留在 `logs/parent-checker.log`、`logs/parent-checker-inner-root-first.log`，没有把第一次失败写作成功。

真实生产内容：
- `exists_singleton_cleanup` 对任意 t 精确保群，当前层非零，层外及所有旧非零行保持原值。
- `exists_coSingleton_cleanup` 经源补集共轭提供对称结果。
- `twoLayerCleanup_spec` 无维数限制或层不交条件，顺次复合依赖非零行保持性质。
- `exists_exact_fixedPointFree` 在“全部零行位于 singleton/co-singleton 并集”这一原题设下返回实际 h，满足 Sym h=Sym t 与 FixedPointFree h。没有 caller-supplied marker。

## 2. 父会话新完成：任意正次数 witness 的四边界层正规化

源码：`BoundaryLoopCleanup.lean`；普通编译与独立 checker 均 exit 0，公开端点公理锥标准三项。

对**任意** n>0 和 f:BoolSeq n→BoolSeq n，定义实际总映射 cleanup f：

1. 对 f 运行现有精确端点正规化，得到 g；
2. t(A)=A△g(A)；
3. 对 t 做已验证的 singleton/co-singleton 零输出清理；
4. 再作一次 A△u(A)，得到 cleanup f。

已证明：

```
Sym(cleanup f)=Sym(f)
f(A)≠A → cleanup f(A)=f(A)
非边界源 A → cleanup f(A)=f(A)
cleanup f(A)=A ↔ f(A)=A ∧ 2≤|A| ∧ 2≤|Aᶜ|
```

边界源精确定义为 0、1、singleton、co-singleton；代码另证与两侧支集基数的关系。因而这个构造无条件地清除四个边界层上的全部不动点，同时不改变任何原非不动点行。它不是带未知标签/decoder存在性前件的接口。

推论：
- `exact_fpf_of_boundary_loops`：若原不动点全在这四层，得到完整 exact FPF。
- `fpfRepresentable_of_degree_le_three`：n>0、n≤3 的任意 Representable G 均 FPFRepresentable；不需要非平凡性，不枚举群或Boolean状态。

**真实一般剩余范围**仍是两边都至少两个点的内部源；这条正规化不消除内部不动点，不等于一般 Q2fpf 已闭合。

两个新文件的注释剔除源码盘点：axiom/opaque/sorry/admit/native_decide/fin_cases/interval_cases 均为零。盘点仅作辅助，结论依据真实类型、正文、编译、公理锥与重放。

## 3. rank-two 报告：已审读，但还是纸面结果

`rank-two-full-layer.md` 的稳定子型须在固定根稳定子内共轭，不能只取整个S_n中的共轭。按根内/外颜色块数、等大块交换除数给出的容量公式经父会话算术复核，得到9、20、40、34、68，与表一致；这项算术复核不冒充Lean计数证明。

实际旧rooted类型数由G-源轨道数控制；同稳定子型间可选择根保持的S_n等变双射，目标不同类型不撞，逆映射域S_n不变，因此反向exactness不循环。故报告的九源轨道充分定理成立。五点、六点结论只是在其**零行局限二元源**的修复问题中成立，报告本身不是一般degree-six Q2fpf证明。

父会话另给不需精确容量除法的九槽构造：对任意proper根A和任意b，在split区域给b真块颜色11、假块给00/01/10之一，unsplit区域取对应常色；若两区域皆unsplit则用A/Aᶜ/1的九个有序组合。每槽双输出非零，根稳定子恰为Stab(A,b)，两个区域中的非11颜色分别恢复槽指标，故九个rooted ambient orbit确实不同。这个结构性容量引理已交下一批Copilot形式化。

## 4. 交换商报告：生产步骤成立，结构假设保留

`endpoint-envelope-next.md` 的关键点已独立核验：固定所有实际G-源轨道的σ∈H，在局部行上可选择τ∈G使A^σ=A^τ；按生产rightAct约定，στ⁻¹固定A，因此也固定g(A)，推出该行等变；其他行由冻结原图给出等变。原exactness遂将作用核压到G。

交换商的一轨道一代表选择，确实在每条轨道上消去全核，而非假定某单轨道单独忠实。拉回源族后以零/一写入，非局部骨架仍可由最终单表恢复，且proper源上零/一均不是源自身。

仍须明确保留 `[H,H]≤G`，未证明每个原witness都能满足。报告的六点容量相等例之G为平凡群，不能单用该例声称已经展示了主问题非平凡残差中的新覆盖。

下一批Copilot先形式化稍弱但完整的版本：直接以端点E定义局部箭头，并在全部proper局部源上重编；不假称已实现纸面中的D占用型精炼。目标仍必须从原g生产选择器及实际FPF，不能止于selector参数的consumer。

## 5. 实际后续任务

`deleg_bdf1eec4` 已派发：局部骨架交换商的完整FPF形式化、九槽稳定子容量形式化、两者及off-middle推广的独立理论审读。

全部本轮新工件仍在production之外；没有据此修改或宣布移除一般QCert外部边界。
