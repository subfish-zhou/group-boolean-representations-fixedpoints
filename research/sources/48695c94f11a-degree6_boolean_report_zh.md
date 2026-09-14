# degree 6：Representable ⇒ FPF 的完整有限验证

## 结论

对 GAP 4.12.1 给出的 `S_6` **全部 56 个子群共轭类**（不是预估的约 145 类）逐类建立并求解两个独立 SAT：

1. 任意 exact Boolean set-map `f:P([6])->P([6])` 是否存在（Representable）；
2. exact 且 `g(A) != A` 对所有 `A` 成立的 map 是否存在（FPF exact）。

结果：

- Representable：46 / 56 类；
- FPF exact：46 / 56 类；
- `Representable=true, FPF=false`：**0 类**；
- 因而 degree 6 没有 Boolean 禁对角引理反例，完整有限结论为
  `Representable => FPF`。

## SAT 编码（没有用 pointed closure 代替 representability）

对每个 `H`：

- 取所有 source `H`-orbit representatives `A_Q`；
- row `Q` 的标签恰为 `Fix(H_{A_Q})` 中的所有子集，即 `H_{A_Q}` 点轨道的任意并；
- 每 row 恰选一个标签，得到全部且仅有 `H`-equivariant maps；
- 对每个 `sigma in S_6\H`，加入一个 exactness 子句，要求某个 `(A,p)` 上
  `1_{p in f(A^sigma)} != 1_{sigma^-1(p) in f(A)}`；异或用辅助变量作双向 CNF 编码；
- FPF 实例不是 closure 近似，而是逐 row 直接删除唯一对角标签 `B=A_Q`。

两个实例合计实际建立了 76,330 个逐 `sigma` exactness 顶层子句和
103,988,563 个 CNF 子句。主求解器为 PySAT Glucose4。

## pointed-closed、rho 与 rank

这里
`rho(H)=|P([6]) x [6] / H|=sum_Q |[6]/H_{A_Q}|`。

- pointed-closed：46 / 56；恰好与此次 SAT 得到的 46 个 Representable 类一致；
- 但这是运行后的交叉观察，SAT 判定始终来自完整标签/exactness 编码；
- `rho` 范围为 12 到 384；因此若“rank>=6”指总 pointed-rank `rho`，degree 6 的 56 类全部满足，最小值已是 12；
- 若“rank”指单 row rank `r_Q=|[6]/H_{A_Q}|`，则首次可能值 6，56 类中有 29 类达到 6：
  `1-14,16-24,26-28,31,33,36`（编号为 GAP 导出顺序）；
- 单 row 最大 rank 的分布：rank 2/3/4/5/6 分别为 3/3/15/6/29 类。

10 个非 Representable 类（也都非 pointed-closed）为：

| class | order | structure | rho | pointed closure order |
|---:|---:|---|---:|---:|
| 30 | 12 | A4 | 72 | 24 |
| 35 | 18 | (C3 x C3) : C2 | 48 | 36 |
| 40 | 24 | C2 x A4 | 44 | 48 |
| 41 | 24 | S4 | 44 | 48 |
| 43 | 24 | S4 | 24 | 48 |
| 46 | 36 | S3 x S3 | 24 | 72 |
| 47 | 36 | (C3 x C3) : C4 | 24 | 72 |
| 50 | 60 | A5 | 32 | 120 |
| 54 | 120 | S5 | 12 | 720 |
| 55 | 360 | A6 | 12 | 720 |

## 完整证书与独立验证

JSON 对每一类保存：两次 SAT 布尔结果、变量/子句计数、`rho`、row rank、
pointed closure order、两个 exact-map 总数，以及正例的完整 64 项函数表（hex）。

独立验证器不导入 SAT 构造代码，而是：

1. 从 56 个代表的全部 `S_6` 共轭生成 1,455 个实际子群；
2. 对每个实际子群独立计算 row ranks；
3. 用下降 zeta subtraction 计算
   `e(H)=2^rho-sum_{K>H}e(K)` 与
   `e_FPF(H)=prod_Q(2^{r_Q}-1)-sum_{K>H}e_FPF(K)`；
4. 将两个 exact count 的正性与全部 SAT 结果逐类比较；
5. 对每个 SAT 正例暴力遍历 720 个置换，核实 stabilizer 恰为 `H`；FPF witness 另逐点核实无对角；
6. 独立重算 pointed closure 与 `rho`。

独立验证输出：56/56 全通过、1,455 个实际子群、无 failure，且确认
`representable_implies_fpf=true`。

## 主要文件

- `degree6_export.g`：GAP 共轭类导出；
- `degree6_subgroups.tsv`：56 个代表及其全部元素；
- `degree6_boolean_test.py`：完整双 SAT、计数与 witness 生成；
- `degree6_boolean_run.log`：主运行日志；
- `degree6_boolean_results.json`：逐类完整证书；
- `verify_degree6_boolean.py`：独立计数与暴力 witness verifier；
- `degree6_boolean_verify.json` / `.log`：独立验证结果；
- `degree6_boolean_SHA256SUMS`：制品哈希。

关键证书哈希：
`degree6_boolean_results.json = 777ec3fcab92cfc99a4c23c78b7a5131c4e2184dc4e7e87ec8f8c86deefc5994`。
