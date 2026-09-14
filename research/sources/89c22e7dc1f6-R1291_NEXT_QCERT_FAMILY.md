# R1291：下一条 QCert 无界族选择

## 0. 裁决

**下一条应选 (d)：现有已闭合叶子的有限 intransitive block-diagonal product closure。**

精确地，不声称“任意非传递群”已闭合；选择的是如下可内部化无界族：

\[
\mathcal P(\mathcal B)=
\left\{
G_1\boxplus\cdots\boxplus G_t\leq
\operatorname{Sym}(\Omega_1\sqcup\cdots\sqcup\Omega_t):
 t\geq 2,\ G_i\in\mathcal B
\right\},
\]

其中 `\boxplus` 是 **literal block-diagonal direct product action**，而 `\mathcal B` 是已经带有 same-carrier exact FPF map 的叶子库：regular cyclic、regular dihedral、已完成的 regular elementary-Abelian canonical endpoints，以及任意给出 literal relation witness 的 relation group。

选择 (d) 的理由不是它的潜在分类口号最大，而是它同时满足：

1. 有现成的内部 Lean compiler；
2. 不需要 Babai、DVS 或 regular-Abelian 分类作证明输入；
3. 立即生成一个按 component 数、component 次数和 component 类型都无界的 action family；
4. 它真实命中 QCert first-match 路由中的 `¬Transitive` 分支，而不是只给一个“若存在 DRR/分类证书则……”的条件式 consumer。

**次选是 (b) 的 DRR-data property family。** 它是下一条 transitive/regular 主干的正确长期目标，但当前 `DirectedCayleyLiteralData` 已经完成 consumer；若不把 Babai 的存在定理当内部证明，则“任意 regular group / 任意 direct product 有 DRR”尚无内部 producer，不能把它记成新的 group-theoretic QCert 覆盖。

---

## 1. 四个候选的同一尺度比较

比较必须分开三件事：

- **uniform consumer**：给定结构证书后能否构造 FPF map；
- **family producer**：能否从群论谓词内部地产生该证书；
- **actual-action transport**：能否在 literal `Fin n` carrier 上得到目标 subgroup equality。

| 候选 | 可内部 uniform 构造 | 尚缺的 producer | 不借外部分类时的真实新增覆盖 | 裁决 |
|---|---|---|---|---|
| **(a) 任意 regular abelian、非 elementary-2** | cyclic、部分 elementary-2 与具体 dihedral式构造可复用；但没有一个现成 theorem 从任意有限 Abelian 分解直接给 exact same-ground map | invariant-factor 分解的作用级 transport；Cartesian regular product 的反 splice；重复同型因子与 inversion/coordinate permutation 的消除 | 目前只能重新包装已闭合 cyclic 子族，不能诚实声称全体 non-2-elementary Abelian | **暂缓** |
| **(b) direct products / generic regular DRR** | `DirectedCayleyLiteralData.toFPFRepresentable` 已把 exact directed neighborhood table 编译成 literal FPF map | 对目标 family 内部构造 `S` 并证明 full `Aut(Cay)=R_reg`；一般 DRR 存在与五例外若靠 Babai，仍是外部输入 | 对“携带 actual DRR witness 的 regular actions”已是内部 property family；但若没有新 `S` producer，group-theoretic 路由域没有新增缩小 | **第二优先级** |
| **(c) primitive relation classification** | relation witness → `relationDirectFPF` 已内部闭合；typed primitive outcome consumer 也已存在 | DVS exhaustive classifier、十项 action identification及 same-carrier conjugacy；这些正是外部分类内容 | 只内部化“给定 relation witness”的 primitive 群；这已被一般 relation-group branch 包含，分类本身没有内部化 | **不选** |
| **(d) intransitive product closure** | `ProductDirectFPF.lean` 已给二块、endpoint-swap 二块和有限迭代 exact compiler | 只需把现有叶子统一打包成 endpoint-swap datum，并为 actual invariant blocks做 same-carrier chart | 立刻加入所有已闭合叶子的任意有限 literal block-diagonal sums；参数与次数无界 | **选择** |

### 1.1 为什么不是按“名字更大”选择 (a)

“finite regular Abelian、非 elementary-2”是一个宽 taxonomy label，但当前没有一个统一、内部、same-carrier producer。特别是：

- cyclic factor的 exact map不自动变成 Cartesian product regular action上的 exact map；
- `ProductDirectFPF` 处理的是 **disjoint union / block diagonal**，不是 `A×B` 在自身上的 transitive regular action；
- 对 `A×B` 的 fibre construction必须消除 fibrewise translations、factor swaps、重复同型坐标和 inversion；不能把 abstract invariant-factor decomposition 当成 literal action equality；
- 即使文献说某类 Abelian 群有 DRR，也仍需把 existence、canonical choice、actual regular chart 和 Boolean compiler四层分开。

所以 (a) 当前是一个研究目标，不是下一条可立即发布的内部 family。

### 1.2 为什么 (b) 暂列第二

现有 `DirectedCayleyLiteralCompiler.lean` 已证明：给定

```lean
DirectedCayleyLiteralData G
```

即给定 equivariant neighborhood、非退化/active 门及

```lean
graphStabIn ⊤ directedSingletonNeighborhoodGraph = G,
```

则 singleton-neighborhood / complement map满足

```lean
FixedPointFree F
Sym F = G
FPFRepresentable G.
```

这已经是正确的 DRR uniform consumer。现在再声明“generic DRR family”不会增加 theorem 内容；真正缺的是

```text
目标 regular group family
  ⇒ explicit connection set S
  ⇒ full digraph automorphism equality
  ⇒ actual regular action conjugacy.
```

若第一箭头只引用 Babai，就违反本轮“文献外部定理不当内部证明”的证据政策。故 (b) 应作为下一轮 **transitive producer**，而不是本轮最宽的已可内部化 family。

### 1.3 为什么不是 (c)

`PrimitiveDVSClassificationOutcome` 与其 consumer已经把接口写对：relation、natural alternating negative terminal、DVS exception三路分离。但

```lean
PrimitiveDVSClassificationHypothesis
```

仍是显式 producer hypothesis。把该 hypothesis改名成 theorem并不构成内部证明。并且 primitive relation leaf一旦真的给出 `R`，早已由一般

```lean
IsBooleanRelationGroup G → FPFRepresentable G
```

消费，所以本轮重新包装 primitive relation不会新增 family。

---

## 2. 选择族的具体构造

## 2.1 两块 literal compiler

设

\[
f_G:2^{\Omega_G}\to2^{\Omega_G},\qquad
f_H:2^{\Omega_H}\to2^{\Omega_H}
\]

均为 exact FPF map。把

\[
2^{\Omega_G\sqcup\Omega_H}\cong
2^{\Omega_G}\times2^{\Omega_H}
\]

中的元素写成 `(x_L,x_R)`。现有 `productDirectFPF` 采用以下可恢复 header：

1. `x=0` 时输出左块 indicator；
2. 只有左块 active时，在左块运行 `f_G`，右块输出 `1`；
3. 只有右块 active时，左块输出 `0`，右块运行 `f_H`；
4. 两块均 active时，左块运行 `f_G`，右块取 complement。

左块 indicator 是 final map内禀可读的：任意 final symmetry必须固定它，因此必须保存两块，先压入 block-diagonal ambient。随后在 one-active-block rows上分别读回 `Sym f_G` 与 `Sym f_H`。于是，在两个 leaf symmetry均传递时，现有 theorem已经给出

```lean
Sym (productDirectFPF fG fH)
  = (Sym fG).blockDiag (Sym fH).
```

FPF由右块的 `one` guard、leaf FPF和 complement fallback逐分支证明。

## 2.2 Endpoint-swap 版本与任意有限迭代

为了在第一次 product 后继续迭代，不能再依赖总群在整个并集上传递。现有 endpoint-swap 版本固定

\[
F(0)=1,\qquad F(1)=0,
\]

其余 rows调用二块 compiler。它证明：只要两个 leaf datum都满足

```lean
EndpointSwap f := f 0 = 1 ∧ f 1 = 0,
```

则 product仍满足 EndpointSwap、FPF和 exact block-diagonal symmetry，无需 product action本身传递。

仓库现有结构

```lean
IteratedProductDirectFPFDatum
```

已经记录：

```lean
arity
map
endpointSwap
fixedPointFree
symGroup
sym_eq : Sym map = symGroup
```

并已有

```lean
IteratedProductDirectFPFDatum.prod
iteratedProductDirectFPFList
iteratedProductDirectFPFList_toFPFRepresentable.
```

因此数学核心不是待发明的；R1291 的实际工程是把已闭合 leaf endpoints接入这个 datum，并在 QCert 路由层定义该 family。

## 2.3 推荐的 family predicate

不要定义成含糊的 `IsIntransitiveProduct G`。应让 predicate携带全部 producer数据：

```lean
structure ClosedLeafProductActionData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  blocks : List Nat
  blocks_nonempty : blocks ≠ []
  each_positive : ∀ m ∈ blocks, 0 < m
  leaf : ∀ i, ClosedQCertLeaf (blocks.get i)
  canonicalDatum : IteratedProductDirectFPFDatum
  canonical_arity : canonicalDatum.arity = n
  canonical_group_eq :
    canonicalDatum.symGroup = iteratedBlockDiag leaf
  actual_conjugacy :
    SameCarrierConjugacy G
      (canonical_arity ▸ canonicalDatum.symGroup)
```

其中 `ClosedQCertLeaf` 是**证书和 action 的 dependent package**，不能只是群名：

```lean
structure ClosedQCertLeaf (m : Nat) where
  group : Subgroup (Equiv.Perm (Fin m))
  map : BoolSeq m → BoolSeq m
  endpointSwap : EndpointSwap map
  fpf : FixedPointFree map
  exact : Sym map = group
  route : LeafRouteTag
```

最终 theorem形状应是

```lean
theorem closedLeafProduct_fpfRepresentable
    (d : ClosedLeafProductActionData G) :
    FPFRepresentable G :=
  d.actual_conjugacy.fpf_actual
    d.canonicalDatum.toFPFRepresentable
```

这条 theorem完全不需要 external classification。

---

## 3. 预计 Lean 关键 lemmas

按最短实现路径排序。

### A. 现有 leaves 的 endpoint-swap adapters

1. `DirectedCayleyLiteralData.endpointSwap`
   ```lean
   EndpointSwap d.directedCayleyLiteralMap
   ```
   因为 `0`、`1` 都不是 singleton（正次数边界单独处理），故二者走 complement fallback。

2. `relationDirectFPF_endpointSwap`
   ```lean
   EndpointSwap (relationDirectFPF R)
   ```
   `0`由专门分支送到 `1`，`1`不在 `relationInterior R` 中并走 complement。

3. `MatchingLaneData.endpointSwap_matchingLaneMap`
   ```lean
   EndpointSwap (matchingLaneMap D)
   ```
   elementary-Abelian multilane map的 `0/1`不属于 rank-two lanes，故走 complement。

4. cyclic与dihedral canonical maps到统一 package：
   ```lean
   regularCyclic_iteratedProductDatum
   canonicalRegularDihedral_iteratedProductDatum
   ```

5. relation witness到统一 package：
   ```lean
   relationWitness_iteratedProductDatum
   ```

这些 adapters只展开现有定义；不应重新证明 full symmetry equality。

### B. Dependent list 的 block-diagonal bookkeeping

6. `iteratedBlockDiag_arity`：list carrier总长度与嵌套 `Fin (m+n)` 一致。

7. `iteratedProductDatum_symGroup_eq_iteratedBlockDiag`：把每一步 `prod_symGroup`组合成一个 list-level equality。

8. `iteratedProductDatum_leaf_exact`：leaf的 `Sym map = group` 经 `prod` 后逐层重写。

9. `closedLeafProduct_canonical_fpfRepresentable`：直接调用现有 `toFPFRepresentable`。

这里应复用 `IteratedProductDirectFPFDatum.prod`，不要重写 product compiler。

### C. Actual action normal form与 transport

10. `orderedBlockSumEquiv`：从一列 pairwise-disjoint、覆盖 `Fin n` 的 actual blocks构造
    \[
    Fin\ n\simeq Fin(m_1+\cdots+m_t).
    \]

11. `actual_blockDiagonal_eq_relabel`：需要的是 literal subgroup equality，而非抽象
    `G ≅ ∏G_i`。

12. `closedLeafProduct_sameCarrierConjugacy`：把上一步包装为仓库已有 `SameCarrierConjugacy`。

13. `closedLeafProduct_fpfRepresentable`：canonical endpoint沿 conjugacy运回 actual `G`。

### D. QCert first-match dispatcher

14. 定义
    ```lean
    ClosedLeafProductCase G := Nonempty (ClosedLeafProductActionData G)
    ```

15. 将外部边界精确改成
    ```text
    ... → ¬KnownFinite... → ¬ClosedLeafProductCase G → Recoverable...
    ```

16. 在调用 `QCertRecoverabilityHypothesis` 前先 split该 case并调用内部 theorem。

如果公开目标当前要的是 `RecoverableActiveBaseSelection` 而 leaf product只先给
`FPFRepresentable`，必须调用项目中已存在且适用的 `FPFRepresentable → recoverable` 接口；若没有这条无条件桥，则应把本轮 headline写成 **Q2fpf/FPF internalization**，不能谎称已缩小 QCert recoverability hypothesis。这个接口检查应放在实现首步，而不是最后。

---

## 4. 真实 classification 收益

## 4.1 可立即声明的收益

在 canonical/literal action层，加入：

> 任取有限多个已闭合 endpoint-swap leaves，其 disjoint-carrier block-diagonal direct product具有一个显式 total FPF Boolean endomap，且 full ground symmetry精确等于该 block-diagonal product。

这给出真正无界族：

- component 数 `t` 无界；
- cyclic、dihedral component的次数无界；
- 可以混合不同 leaf 类型；
- relation leaf只需提供 literal relation witness，不需分类其来源；
- product map和 exact symmetry证明全部内部，不调用有限群分类。

例如下面每一类都由同一 compiler消费：

\[
C_{a_1}\boxplus\cdots\boxplus C_{a_r},
\]

\[
D_{2m_1}\boxplus\cdots\boxplus D_{2m_s},
\]

以及 cyclic、dihedral、已认证 elementary-Abelian、relation leaves的任意有限混合。这里 `\boxplus` 始终表示不交载体上的 block-diagonal action，不是 abstract direct product的任意置换表示。

## 4.2 对 external QCert 边界的精确缩小

只有在补齐 §3D 的 recoverability bridge和 actual block chart后，才能把外部量词域从

```text
¬ KnownFiniteRecoverabilityConjugacyCase G
```

进一步缩为

```text
¬ KnownFiniteRecoverabilityConjugacyCase G
∧ ¬ ClosedLeafProductCase G.
```

这是删除一个实际 action family，不是“ASM 分支全部关闭”。它至少消费 first-match 表中以下子族：

```text
¬Transitive
∧ literal finite block partition supplied
∧ G equals the full block-diagonal product of certified leaf groups.
```

## 4.3 明确不获得的覆盖

本选择**不**覆盖：

1. 任意 intransitive subgroup `G < G_1\boxplus\cdots\boxplus G_t`；
2. diagonal 或 proper-subdirect coupling；
3. 同型 components之间的 permutation/wreath top；
4. 没有 final-visible ordered block header的分解；
5. transitive imprimitive actions；
6. regular Cartesian product action `A×B` 在自身上的 transitive action；
7. “所有 intransitive KActExact groups”的 exhaustive producer。

因此正确状态标签是

```text
INTERNAL CLOSED-LEAF BLOCK-DIAGONAL PRODUCT FAMILY,
NOT GENERAL INTRANSITIVE ASSEMBLY.
```

---

## 5. 后续顺序

1. **现在做 (d)：** endpoint-swap leaf adapters、dependent finite product package、actual ordered-block conjugacy、QCert dispatcher。
2. **随后做 (b)：** 不再重复 singleton compiler，而是选择一个真正新的 explicit regular DRR producer；最合适的是一个可证明反 splice的 Cartesian product DRR子族。
3. **再评估 (a)：** 若 (b) 的 Cartesian product theorem能消费 cyclic primary factors，则 regular Abelian non-elementary-2可成为 corollary；在此之前不要把 invariant-factor taxonomy当 theorem。
4. **(c) 保持条件式：** primitive DVS classifier继续作为外部 producer hypothesis；内部只消费 typed outcome，不伪装文献分类已经形式化。

---

## 6. 证据边界

本裁决直接依据当前 workspace 中以下 Lean artifacts：

- `PermGroupBoolean/Q2fpf/ProductDirectFPF.lean`
  - `Sym_productDirectFPF_eq_blockDiag`
  - `Sym_productDirectFPFEndpointSwap_eq_blockDiag`
  - `IteratedProductDirectFPFDatum.prod`
  - `iteratedProductDirectFPFList_toFPFRepresentable`
- `PermGroupBoolean/Q2fpf/DirectedCayleyLiteralCompiler.lean`
  - `DirectedCayleyLiteralData.toFPFRepresentable`
- `PermGroupBoolean/Q2fpf/OrdinaryRelationFPFRouter.lean`
  - `booleanRelationGroup_fpfRepresentable`
- `PermGroupBoolean/Q2fpf/PrimitiveConditionalDispatcher.lean`
  - `PrimitiveDVSClassificationHypothesis` 仍明确是 hypothesis
- `PermGroupBoolean/Q2fpf/LiteralConjugacyTransport.lean`
  - `SameCarrierConjugacy.fpf_actual`

本文没有把 Babai DRR、DVS primitive classification、regular Abelian relation/DRR classification当作内部证明；它们只用于说明候选 (a)--(c) 为什么尚不能获得无条件的 family producer。

## 最终一句话

**R1291 选择 (d)：先把已闭合 cyclic、dihedral、elementary-Abelian与literal relation leaves封装成任意有限 block-diagonal product；这是当前覆盖最宽、证明链最短、且完全不依赖外部分类的真实无界 QCert family。**
