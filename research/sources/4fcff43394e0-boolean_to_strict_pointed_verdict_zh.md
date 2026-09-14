# Boolean-representable 是否蕴含 strict-pointed representable？

## 裁决

在 same ground `M`、full ambient `Sym(M)` 下，当前可严格支持的裁决是：

\[
\boxed{\text{尚未证明；也尚未发现反例。}}
\]

更强的有限结论是：对 `|M|≤6` 的每个 `Sym(M)`-共轭类，穷举均验证

\[
\text{Boolean-representable}\Longrightarrow\text{strict-pointed representable}.
\]

因此目前不能给出“第一个 actual Boolean-representable 但无 strict-pointed regular bit”的反例；若有反例，其 degree 至少为 `7`。

反方向是直接成立的：strict-pointed witness `Z` 可定义
\[
h_Z(A)=\{i\notin A:(A,i)\in Z\}
\]
（端点按同一公式处理），于是 `Sym(h_Z)=Stab(Z)`。真正开放的是 Boolean map 到单个 strict bit 的压缩。

## 1. Boolean map 等价于 full cube-edge 上的四着色

令
\[
E(M)=\{(A,i):A\subseteq M\setminus\{i\}\}
\]
为 Boolean cube 的无向边，以不含 `i` 的端点定向。对任意 Boolean map
`h:P(M)→P(M)`，定义
\[
c_h(A,i)=\bigl(1_{i\in h(A)},\;1_{i\in h(A\cup\{i\})}\bigr)\in\{0,1\}^2.
\]

这是 `Sym(M)`-等变双射：给定任意四着色 `c:E(M)→{0,1}²`，每个输出 bit
`1_{i∈h(B)}` 恰由唯一 `i`-edge恢复：若 `i∉B` 读第一位，若 `i∈B` 读
`(B\setminus{i},i)` 的第二位。因此
\[
Sym(h)=Stab_{Sym(M)}(c_h).
\]

这给出关键否定信息：**“输入是函数图”不会对每条 cube edge 的两位标签施加额外局部一致性约束。** 两位标签逐边完全任意。故不能靠“函数而非一般 relation”直接证明二值压缩。

项目的 strict carrier 是
\[
W^{str}(M)=\{(A,i):\varnothing\ne A\subsetneq M,\ i\notin A\}
=E(M)\setminus\{(\varnothing,i):i\in M\}.
\]
所以目标恰是一个特殊作用下的定理：凡由 full-edge 四着色定义的 subgroup，是否都可由删去 bottom star 后的 edge 二着色定义？这不是一般 Galois/orbit-closure 的形式推论。

## 2. difference tensor 为何不足

在 edge `e=(A,i)` 上写
\[
a_e=1_{i\in h(A)},\qquad b_e=1_{i\in h(A\cup\{i\})}.
\]

- directed difference tensor只保留 `a_e⊕b_e`；`00/11` 与 `01/10` 分别碰撞；
- 把 outside-addition 与 inside-deletion 折到同一 strict cell 后只保留
  `a_e∨¬b_e`，其中三种状态碰撞；
- complement-row 搬运只是把第二类 incidence 搬到同一物理 fibre，若没有可恢复 role/channel，不能恢复有序对 `(a_e,b_e)`。

因此从原 `h` 逐 cell 做 XOR、OR 或 complement-fold 都不能给出 stabilizer reflection。必须另证一个**全局** two-colour compression theorem，或利用另选代表 `h'` 的自由度；当前两者都没有一般证明。

## 3. 精确有限审计（degree ≤ 6）

对每个 `G≤S_n` 的共轭类做两个 exact SAT 判定。

### strict-pointed 判定

每个 `G`-orbit `O⊂W^{str}` 设一位 `z_O`。对每个 `σ∈S_n\setminus G` 加子句
\[
\bigvee_{w\in W^{str}} z_{[w]_G}\ne z_{[σw]_G}.
\]
可满足当且仅当某个 `G`-orbit union 的 full `S_n`-stabilizer恰为 `G`。

### Boolean 判定

对每个 input orbit 取代表 `x`。一个 `G`-equivariant map 在该 orbit 上的选择恰为
\[
y_x\in Fix(G_x).
\]
对每个 `G`-coset representative `σ∉G` 加“至少一个 input 违反 `σ`-equivariance”的子句。可满足当且仅当存在 `h` 满足 `Sym(h)=G`。

结果：

| degree | subgroup conjugacy classes | non-strict classes | 其中 Boolean-representable |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 2 | 0 | 0 |
| 3 | 4 | 0 | 0 |
| 4 | 11 | 1 | 0 |
| 5 | 19 | 2 | 0 |
| 6 | 56 | 10 | 0 |

所以 degree `≤6` 无反例。注意这是真正的 same-ground/full-ambient 检查，不是 abstract-group 同构检查，也没有把相对 stabilizer 冒充 absolute stabilizer。

可复核文件：

- `/home/azureuser/check_br_strict.g`：GAP 生成 subgroup 共轭类代表；
- `/home/azureuser/subgroup_reps_n6.txt`：代表生成元；
- `/home/azureuser/census_boolean_vs_strict.py`：两个 exact 判定器；
- `/home/azureuser/verify_boolean_implies_strict_through_n6.py`：只对 non-strict classes 运行 Boolean 判定的 implication verifier；
- `/home/azureuser/verify_boolean_implies_strict_through_n6.log`：通过日志。

校验摘要：

```text
BOOLEAN_IMPLIES_STRICT_POINTED_PASS_THROUGH_DEGREE_6
```

SHA-256：

```text
7818585e572d94e227cf18c0b3bc9f0e51a229cda2b6d1fd8bb5f2edf54e33ec  verify_boolean_implies_strict_through_n6.py
6eca8af4174d1700d2de146de91be30af1edaa70b91c6bff8c425c0fb7fe4659  verify_boolean_implies_strict_through_n6.log
```

## 4. 可以安全使用的最终表述

目前应写成：

> Boolean representability is equivalent to four-colour representability on the full Boolean-cube edge action. Strict-pointed representability is a single-bit witness problem on the same action with the bottom star removed. The desired four-to-two colour compression is verified for all permutation groups of degree at most six, but is not presently established in general. The function-graph hypothesis supplies no further local edge consistency, and naive difference/complement folding loses one bit through complement-row collisions.

不能写成：

> orbit-closed automatically implies one strict-pointed relation；

也不能把 degree `≤6` 的 census 当作一般证明。下一条真正需要的 lemma 是 custom action `S_n↷E(M)` 的“full-edge 4-colour stabilizer ⇒ strict-edge 2-colour stabilizer”定理；若该 lemma 为假，反例必须从 `n≥7` 开始。
