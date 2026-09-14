# degree 21 Boolean-simplex bi-extreme 反审计

## 裁决

取三点坐标 `X={0,1,2}`，删去二元子集 `D={0,1}`，在七个三点块上放置

\[
\mathcal F=\mathcal P(X)\setminus\{D\}
 =\{\varnothing,\{0\},\{1\},\{2\},\{0,2\},\{1,2\},X\}.
\]

把 marker 放在 trace `A_*={2}` 的块内点 `p=0`。这是候选方案中杀掉 missing-pair reflection 的规范位置。

结论分三层：

1. **rank/strict marker 合法。** 总 source rank 是
   \[
   0+1+1+1+2+2+3=10=(21-1)/2,
   \]
   且 `p=0 notin A_*`。
2. **共同 local frame 中确实 bi-extreme。** 若七块只能由同一个 `sigma in S3` 同时重标，则保持 missing pair、marked singleton 和 marker 的 `sigma` 只有 `1`。对共同的 `S3` section quotient，marked oriented singleton 也把 quotient stabilizer image 降为 `1`。
3. **但在 actual full wreath ambient 中失败。** 独立 local permutations 可以补偿 block relabeling。候选 row 的 top image不是 `1`，而是
   \[
   S_2\times S_2,
   \]
   分别交换另外两个 singleton blocks 与两个 doubleton blocks。完整 pointed stabilizer 阶为 `2304`。此外高维 ternary base quotient中 empty/full 两个 blocks 留下二维 stabilizer。因此此 row不足以把高维 seam 两端都降为 `1`，不能应用 `1\backslash Q/1` 公式。

所以该 Boolean-simplex row只证明了**diagonal/common-frame**版本，不是 unrestricted actual bi-extreme compiler；degree `21`, `7 x 3` 高维 release 仍未由它关闭。

---

## 1. source rank 与 strict pointed 合法性

删去一个二元子集后，七个 traces 的大小分布是

\[
0^1,\quad 1^3,\quad 2^2,\quad 3^1.
\]

故总和为 `10`。全局 source 非空且非全体；marker 位于 singleton block 的另一个点，所以不属于 source。该 state 是合法的 middle strict-pointed state。

marker 不能放在 full block。若放在 empty block，它不能杀 missing-pair reflection；若放在 doubleton block的唯一外点，它也不能杀 doubleton内部 reflection。放在 complement singleton `{2}` 的 missing-pair点 `0` 才使共同-frame automorphism trivial。

---

## 2. 共同 frame 的确被杀，但这不是 full wreath

若只有一个共同 `sigma in S3` 作用在所有 local coordinates，那么保持被删集合 `D={0,1}` 的群是 `S_2=< (0 1) >`。该 reflection固定 marked block `{2}`，但移动 marker `0`，故 pointed family automorphism group在共同 frame 中为 `1`。

这个计算本身正确；错误发生在把“一个共同 `sigma`”提升成一般 `S3 wr S7` ground stabilizer。

### full `S3 wr S7` stabilizer

在 full wreath 中，每个 block可选独立 local permutation。于是任何两个同 occupancy、同 pointed-status 的 blocks都可交换，并由各自 local charts补偿：

- empty 与 full blocks各自唯一；
- marked singleton block唯一且被固定；
- 其余两个 singleton blocks可交换；
- 两个 doubleton blocks可交换。

故 top image恰为

\[
Y=S_2\times S_2.
\]

完整 stabilizer分解为

\[
S_3\times S_3\times(S_2\wr S_2)\times(S_2\wr S_2),
\]

其中 marked singleton block 的 local pointed stabilizer为 `1`。所以

\[
|\operatorname{Stab}_{S_3\wr S_7}(\mathcal F,p)|
=6^2\cdot 8^2=2304.
\]

### 任意 transitive top `T<=S7`

实际 top image精确为

\[
T\cap Y^g,
\]

其中 `g` 记录七块的命名。它可能为 `1`，例如某些 regular `C7` frame；但不能对任意 transitive `T` 宣称为 `1`：

- `T=S7` 时交为整个 `Y`；
- `T=A7` 时至少保留同时交换两对的偶置换 `C2`。

因此“对任意 transitive top 均杀掉”是假命题；仅凭 row combinatorics无法消去 top gate。

---

## 3. `S3` sections 的 quotient-image intersection

必须计算 local state 的 `N`-orbit stabilizer image，而不是字面 stabilizers之交。对每个 section `P/N`，正确对象是

\[
\operatorname{Stab}_{P/N}(N\cdot(A,p))
=NH_{(A,p)}/N.
\]

按 block顺序

\[
\varnothing,\{0\},\{1\},\{2\}_p,\{0,2\},\{1,2\},X
\]

精确枚举得到各 block quotient-image大小及七者交：

| section | 七个 image sizes | intersection size |
|---|---|---:|
| `1` | `1,1,1,1,1,1,1` | 1 |
| faithful `C2` | `2,1,1,1,1,1,2` | 1 |
| faithful `C3` | `3,1,1,1,1,1,3` | 1 |
| faithful `S3` | `6,2,2,1,2,2,6` | 1 |
| sign `S3/A3=C2` | `2,2,2,1,2,2,2` | 1 |

关键是 marked state `({2},0)` 是一个 oriented ordered pair：

- faithful `S3` 中其 stabilizer为 `1`；
- `A3` 在六个 ordered distinct pairs上有两个轨，odd permutation交换两轨，所以在 `S3/A3` 中 image仍为 `1`；
- faithful `C2,C3` 也不能非平凡地固定该 ordered pair。

因此，对于**同一个 diagonal quotient label必须经过 marked coordinate**的 `1,C2,C3,S3` section，独立 kernel lifts并不造成新的 survivor：marked coordinate自身的 quotient image已经为 `1`。局部有限-section gate是通过的。

不可越过的门是：高维 quotient元素不必是同一个 diagonal label。它可以在 marked coordinate为零，而在别的 coordinates非零。上述五行 finite section表不覆盖这种 vector-valued quotient。

---

## 4. 高维 `Q=F3^d semidirect T` 的实际 obstruction

考虑最直接的 ternary permutation quotient

\[
V=\mathbf F_3^7/\langle\mathbf1\rangle.
\]

对五个 proper nonempty traces，local `C3` stabilizer为 `1`；但 empty/full traces被整个 local `C3` 固定。一个 quotient class稳定相应 product of kernel-orbits，当且仅当其五个 proper-block coordinates相等。减去共同 constant后，可规范化为

\[
(a,b)\ \text{仅支撑在 empty/full 两个 coordinates上}.
\]

故 row stabilizer在 `V` 中含有

\[
E\cong\mathbf F_3^2,
\qquad |E|=9.
\]

marker位于 proper singleton block，不影响这两个 extreme coordinates。对一般 `V_0<=V`，精确残余是 `V_0 cap E`；它可能为零，也可能非零，不能由 Boolean-simplex语义统一判定。

同时 semidirect top侧还可能保留 `T cap Y^g`。所以高维 row 的 actual stabilizer至多被压到类似

\[
(V_0\cap E)\rtimes(T\cap Y^g),
\]

而不是自动为 `1`。

换言之，候选 bi-extreme实际杀掉的是：

1. 一个**共同 diagonal local `S3` frame**的 automorphism；
2. 一个**必须在全部 coordinates共享同一 quotient label**的 local section image。

它没有杀掉：

1. full wreath中的 independently charted top relabelings；
2. 在 marked coordinate为零的高维 base directions；
3. heterogeneous/subdirect quotient中不经过 marked coordinate的独立 channels。

---

## 5. `1\Q/1` arithmetic 与适用性

若另有独立论证真正给出两端 stabilizers `U=J=1`，对 `1<L normal Q` 的 release

\[
1\backslash Q/1\longrightarrow L\backslash Q/1
\]

loss为

\[
|Q|-[Q:L]=[Q:L](|L|-1).
\]

该值等于 `1` 当且仅当 `|L|=2` 且 `[Q:L]=1`，即

\[
Q=L=C2.
\]

这段 arithmetic正确，但本 row没有建立其前件。高维 case必须保留 actual formula

\[
U\backslash Q/J\longrightarrow UL\backslash Q/J
\]

并逐个计算 `U,J`；不能把它替换成 `1\Q/1`。

---

## 6. 可复核产物

脚本：`/home/azureuser/verify_degree21_boolean_simplex_biextreme.py`。

它精确验证：

- source rank `10` 与 strict marker；
- common-frame automorphism order `1`；
- full wreath stabilizer order `2304`、top image order `4`；
- 五类 `1,C2,C3,S3` section quotient-image intersections；
- `F3^7/<1>` 中 `9` 个 surviving base stabilizer classes。

运行终标：`BOOLEAN_SIMPLEX_AUDIT_OK`。
