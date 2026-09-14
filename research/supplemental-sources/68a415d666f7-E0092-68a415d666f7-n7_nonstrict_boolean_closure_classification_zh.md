# degree 7 non-strict 候选与 Boolean 四颜色闭包分类

## 结论

在 GAP 4.12.1 给出的 `S_7` 的全部 96 个 subgroup conjugacy classes（按本次 concrete export 的编号）上做 exact census：

- 79 类在 strict pointed carrier
  \[
  W^{str}_7=\{(A,i):\varnothing\ne A\subsetneq[7],\ i\notin A\}
  \]
  上有 stabilizer 恰为 `G` 的二着色；
- 17 类没有这种二着色；
- 这 17 类全部满足
  \[
  G<\operatorname{Cl}_{W^{str}}(G),
  \]
  因而没有一类是 closure-closed-but-no-regular-subset 的 residual；
- 对每一类，full Boolean-cube edge carrier 上的四着色同样不能 distinguish `G`。因此 degree 7 没有 Boolean-representable 但 non-strict 的反例。

有限结论为
\[
\boxed{n=7:\quad \text{Boolean-representable}\Longrightarrow
\text{strict-pointed representable}.}
\]
结合已有 `n\le6` census，有限边界推进到 `n\le7`；这不替代任意 degree 的证明。

## 一般 closure 等式（不限 degree）

令
\[
E_n=\{(A,i):A\subseteq[n]\setminus\{i\}\}
=W^{str}_n\sqcup B,
\qquad B=\{(\varnothing,i):i\in[n]\}.
\]
则对任意 `G\le S_n`，
\[
\boxed{\operatorname{Cl}_{E_n}(G)=\operatorname{Cl}_{W^{str}_n}(G).}
\]

证明：`E_n` 包含 `W^{str}_n`，所以 `Cl_E(G)\le Cl_W(G)`。反过来，strict carrier 的 top marker
\[
t_i=([n]\setminus\{i\},i)
\]
与 bottom edge `b_i=(\varnothing,i)` 都按同一自然点作用变换。若 `\sigma\in Cl_W(G)`，则它逐个保持 `G` 在 top markers 上的轨道，故逐个保持相应 bottom edges 上的 `G`-轨道；它已保持所有 strict orbits，遂保持全部 `E_n`-orbits。因此 `\sigma\in Cl_E(G)`。

Boolean map `h:\mathcal P([n])\to\mathcal P([n])` 等价于 `E_n` 上的任意四着色
\[
c_h(A,i)=\bigl(1_{i\in h(A)},1_{i\in h(A\cup\{i\})}\bigr).
\]
任意 palette 至少有两色时，所有 `G`-invariant colorings 的共同稳定子就是 carrier orbit closure（若 outsider 移动一个 `G`-orbit，只把该 orbit 着成 1 即可检测）。故
\[
\boxed{
\operatorname{Cl}_{Boolean}(G)
=\operatorname{Cl}_{E_n}(G)
=\operatorname{Cl}_{W^{str}_n}(G).}
\]
特别地，一旦 `G<Cl_W(G)`，则每张 `G`-equivariant Boolean map、等价地每个 `G`-invariant full-edge 四着色，都还被某个 outsider 保持。

## 17 个 non-strict classes

`orbit sizes` 是 ground-point orbit sizes。`outsider` 是本次 concrete embedding 中一个显式属于 closure 但不属于 `G` 的置换。

| class | `G` | orbit sizes | `Cl_W(G)` | index | normal? | outsider |
|---:|---|---|---|---:|:---:|---|
| 36 | `A4` | `4+1+1+1` | `S4` (class 57) | 2 | yes | `(4 6)` |
| 50 | `(C3×C3):C2` | `3+3+1` | `S3×S3` (72) | 2 | yes | `(5 7)` |
| 62 | `C2×A4` | `4+2+1` | `C2×S4` (77) | 2 | yes | `(4 6)` |
| 63 | `S4` | `6+1` | `C2×S4` (78) | 2 | yes | `(5 6)` |
| 68 | `S4` | `4+2+1` | `C2×S4` (77) | 2 | yes | `(5 7)` |
| 69 | `D24` | `4+3` | `D8×S3` (79) | 2 | yes | `(4 7)` |
| 71 | `C3×A4` | `4+3` | `C3×S4` (84) | 2 | yes | `(3 6)` |
| 73 | `(C3×C3):C4` | `6+1` | `(S3×S3):C2` (85) | 2 | yes | `(5 7)` |
| 74 | `S3×S3` | `6+1` | `(S3×S3):C2` (85) | 2 | yes | `(5 7)` |
| 80 | `A5` | `5+1+1` | `S5` (86) | 2 | yes | `(5 7)` |
| 82 | `A4×S3` | `4+3` | `S3×S4` (90) | 2 | yes | `(3 6)` |
| 83 | `(C3×A4):C2` | `4+3` | `S3×S4` (90) | 2 | yes | `(5 7)` |
| 87 | `S5` | `5+2` | `C2×S5` (92) | 2 | yes | `(5 7)` |
| 88 | `C2×A5` | `5+2` | `C2×S5` (92) | 2 | yes | `(5 7)` |
| 89 | `S5` (exceptional degree-6 action) | `6+1` | `S6` (94) | 6 | no | `(6 7)` |
| 93 | `A6` | `6+1` | `S6` (94) | 2 | yes | `(6 7)` |
| 95 | `A7` | `7` | `S7` (96) | 2 | yes | `(6 7)` |

结构上可分为：

1. **局部 alternating-to-symmetric / product completion**：36, 62, 68, 71, 80, 82, 87, 88, 93, 95；
2. **多 orbit correlation / wreath completion**：50, 69, 73, 74, 83；
3. **degree-6 非自然或 exceptional closure**：63 以及非正规 exceptional `S5<S6` 的 89。

所有 17 行都有显式 closure outsider；因此它们的 `fullEdge4=false` 不是 SAT 未找到 witness，而是一般 closure obstruction 的严格结论。

## 计算与验证边界

- scope：仅 `S_7` 的 96 个共轭类；class ID 只对应本次 concrete GAP export，未与其它 table-of-marks 编号混用。
- strict-positive 行：固定种子的 orbit-color search 找到二着色后，逐个重放全部 5040 个 `S_7` 元素并验证 stabilizer 恰为 `G`。
- strict-negative 行：逐个检查全部 5040 个置换，计算保持每个 `G`-orbit 的 closure；每行都找到 strict overgroup。
- 对 17 行另在 full-edge carrier `E_7` 上独立计算 closure，并断言它与 strict closure 是同一个 concrete permutation group。
- closure 的结构、共轭类、指数、正规性由 GAP 独立重放。
- 没有把有限 census 外推成无界 theorem；无界部分只有上面的 closure 等式。

## 文件

- `export_s7_subgroups.g`, `subgroup_reps_n7.txt`
- `census_n7_boolean_vs_strict.py`
- `census_n7_boolean_vs_strict.json`, `census_n7_boolean_vs_strict.log`
- `classify_n7_closures.g`, `classify_n7_closures.log`

终止标记：

```text
N7_BOOLEAN_VS_STRICT_CENSUS_DONE
CLOSURE_CLASSIFICATION_DONE
```
