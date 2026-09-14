# frame-safe saturation 反方验收：实际 union-enlargement 反例

## 0. 判决

\[
\boxed{\textbf{REJECT：当前所谓 stabilizer-induced tagged bundle 不是已证明的 safe saturation。}}
\]

更强地，存在字面的 Scott packet，使每个 translate 单独仍在 full base 中 exact，而无色 frame-union 的稳定子严格大于各稳定子的交：

\[
\operatorname{Stab}_B(P)=\operatorname{Stab}_B(P^f)=D,
\qquad
\operatorname{Stab}_B(P\cup P^f)>D.
\]

本报告给出两个实际枚举反例：

1. natural `A5` 两 copy：`|Stab_B(P)|=60`，但 `|Stab_B(P\cup P^f)|=3600=|A_5^2|`；
2. `PSL(2,8)` degree-9 两 copy、field-outer frame：`|Stab_B(P)|=504`，但三重 saturation 的稳定子为 `254016=|G^2|`。

`A5` 三 copy、`C3` copy-top 的正向 control 确实 exact：一个 15-atom literal relation 的稳定子阶为 `60·3=180`。这只验证了 **copy-moving、top-atom stabilizer trivial** 的特殊情形；它不处理固定所有 copy indices 而移动 packet template 的 frame kernel，恰好也不触及本次反例。

因此：

```text
same-sector frame translates can be base-mixed       YES (A5, PSL(2,8))
union stabilizer = intersection                      FALSE
occupancy tag realizes arbitrary K/L right action    FALSE
cocycle/base correction can change such a tag        FALSE for claimed B-invariant cardinality tags
copy-top C3 relation exact                            TRUE in the tested A5^3 control
copy-top exactness sees index-trivial frame kernel    FALSE
generic Scott frame compiler                         OPEN / REJECT as proved
RPP producer contract and downstream 00/10 closure   NOT DISCHARGED
```

---

## 1. 被审计的精确步骤

拟议修复固定 coarse top atom `a0`，置

\[
K=(F_0)_{a_0},\qquad L=\{k\in K:P^{u(k)}=P\},
\]

再声明可给每个 `Lk∈L\K` 分配不同的 intrinsic occupancy subtag `θ_{Lk}`，并令

\[
\widetilde P=\bigcup_{Lk\in L\backslash K}
 \operatorname{Tag}_{\theta_{Lk}}(P^{u(k)}).
\tag{1.1}
\]

其证明需要同时成立：

1. 每个 tag-sector 对 `B` setwise invariant，防止 base 跨 sector 混合；
2. `u(r)` 按 `θ_{Lk}↦θ_{Lkr}` 实现 `K` 在 `L\K` 上的右正则作用；
3. `Tag` 只改 marker/whole-copy padding，不改 payload；
4. 所有对象仍是一个 literal one-marker atom，而不是两个独立字段；
5. strict smaller copy-index theorem确实适用于这个带 template-state/符号作用的 top carrier。

第 1 与第 2 项在 index-trivial frame kernel 上直接冲突。

若 `k` 固定全部 copy indices，而 `u(k)=c_k\widehat k` 只在 copies 内作用，则：

- marker 所在 copy不变；
- 每个 `|A∩Ω_i|` 不变；
- whole/empty/proper-copy profile不变；
- cocycle correction `c_k∈B` 同样保持上述数据。

所以任何只由 marker copy、whole-copy occupancy、逐 copy source cardinality构成且逐个 `B`-invariant 的 tag，都满足

\[
\theta^{u(k)}=\theta,
\]

不可能实现非平凡的 `θ_{Lh}↦θ_{Lhk}`。若改用 copy 内几何来让 `u(k)` 移动 tag，该 sector就不再对 full independent base `B` invariant，证明 `Stab_B(union)=intersection` 的关键一步随即失效。这是一个真实二择一，不是缺少措辞。

---

## 2. 最小实际反例：natural `A5` 两 copy

### 2.1 作用与 packet

令

\[
X_0=X_1=[5],\quad B=A_5(X_0)\times A_5(X_1),\quad
D=\operatorname{diag}(A_5).
\]

取任意 odd `τ∈S_5\setminus A_5`，令 index-trivial outer frame

\[
f=(τ,τ).
\]

它规范化 `D`，固定两个 copy indices，并保持每个 marker/occupancy sector。

在 `W(X_0\sqcup X_1)` 中取

\[
w_0=(\{0,1\}_{X_0}\cup\{0,1\}_{X_1},\;2_{X_0}).
\]

其 profile 为

\[
(|A∩X_0|,|A∩X_1|;\operatorname{copy}(z))=(2,2;0).
\]

令 `O=w0^B`。精确枚举得到 `|O|=300`。把 `O` 分成 `D`-orbits；共有 6 条。`f` 固定其中 4 条，并交换剩余 2 条。令 `P` 为四条 fixed orbits 与交换对中的一条之并。脚本中的 deterministic lexicographic choice唯一确定该条。

于是

\[
|P|=240,
\qquad P\cup P^f=O.
\]

### 2.2 稳定子重放

穷举 `B` 的全部 3600 个元素得到

```text
B_orbit_size=300
D_orbits=6
paired_orbits=1
P_size=240
Stab_B(P)=60
Stab_B(P union P^f)=3600
union_equals_B_orbit=True
```

并找到显式 outsider

\[
b=(1,(2\ 3\ 4))\in A_5^2\setminus D
\]

稳定 `P∪P^f`。因此

\[
\operatorname{Stab}_B(P)=D,
\quad
\operatorname{Stab}_B(P^f)=D,
\quad
\operatorname{Stab}_B(P)\cap\operatorname{Stab}_B(P^f)=D,
\]

但

\[
\boxed{\operatorname{Stab}_B(P\cup P^f)=B>D.}
\tag{2.1}
\]

这不是抽象彩色对象：`P⊂W(10)`，每个 atom都有一个 source和一个 source外 marker；所有 atoms都处于同一个 `(2,2;0)` intrinsic sector。

### 2.3 对 tagged repair 的直接含义

这里 coarse top data 与全部 cardinality tags都被 `f` 固定，而 `P^f≠P`。故 `K/L` 非平凡，但 claimed occupancy channel上的 `K`-作用平凡。

- 若给 `P` 与 `P^f` 不同的、逐 `B`-invariant occupancy tags，`f` 不交换 tags，故 tagged union不被目标 frame稳定；
- 若把二者放回同一 tag以恢复 `f`-不变性，则 (2.1) 立即恢复整个 base ghost；
- 若用 copy 内几何作可移动 tag，则它不再逐 `B`-invariant，不能推出逐 sector相交稳定子。

所以这个反例同时否定“same marker sector不能被 base混合”和“tagging自动修复 saturation”两种说法。

---

## 3. `A5` 三 copy、`C3` top：正向 control 及其边界

令 `B=A5^3`，`D=diag(A5)`，copy top 为

\[
C_3=\langle(0\ 1\ 2)\rangle<S_3.
\]

在 copy-index `W(3)` 上取 oriented selector

\[
Q=\{(\{i\},i+1):i\in\mathbf Z/3\mathbf Z\}.
\]

直接检查 `S3` 的 6 个元素得

\[
|\operatorname{Stab}_{S_3}(Q)|=3,
\qquad \operatorname{Stab}_{S_3}(Q)=C_3.
\]

再在 literal `W(15)` 中取 matching-edge lift

\[
R=\{(\{a_i\},a_{i+1}):i\in\mathbf Z/3\mathbf Z,
\ a\in[5]\}.
\tag{3.1}
\]

枚举 ambient `A5^3⋊S3` 的全部 `60^3·6=1296000` 个元素得到

```text
|Q|=3
Stab_S3(Q)=3
|R|=15
Stab_{A5^3 semidirect S3}(R)=180
quotient image order=3
```

即

\[
\operatorname{Stab}(R)=D\rtimes C_3.
\tag{3.2}
\]

这是 copy-top exactness 的真实正例，也说明 literal 多 copy payload并非原则上不可能。但是在 `Q` 的这个 `C3`-orbit中，每个 top atom的 stabilizer `K` 是平凡群；§1 的 `K/L` tag permutation根本没有被测试。外 automorphism固定 copy indices时，copy-top relation只看到 identity，(3.2) 无法排除 §2 的失败。

还有一个重要区别：成功的 (3.1) 使用 singleton matching payload，而不是“whole-copy top occupancy再叠加独立 base packet”。因此它不能补证 whole-copy/payload 双字段的通用 normal form。

---

## 4. finite row：`PSL(2,8)` degree 9

### 4.1 实际群与 actual frame

取 manifest row `(9,8)`：

\[
G=\operatorname{PSL}(2,8),\quad |G|=504,
\]

以其 degree-9 primitive action作用。GAP 得到

\[
|N_{S_9}(G)|=1512,
\]

并取一个 order-3 field automorphism `f∈N_{S9}(G)\setminus G`。在两 copies上取

\[
B=G^2,\qquad D=\operatorname{diag}(G),\qquad f_{18}=(f,f).
\]

`f18` 同样固定 copy indices与所有 cardinality/marker-copy tags。

### 4.2 literal packet 与 saturation

在 `W(18)` 中取 seed

\[
w_0=(\{1,2\}_{X_0}\cup\{1,2\}_{X_1},\;3_{X_0}).
\]

其 `B`-orbit `O` 有 9072 个 atoms。分解为 20 条 `D`-orbits；field frame在这些 orbit上有 2 个不动点和 6 个 3-cycles。令 `P` 包含 2 条 fixed orbits，并从每个 3-cycle按 deterministic first representative取一条。精确 GAP set-stabilizer计算给出

```text
G_ORDER=504 N_ORDER=1512 OUTER_ORDER=3
B_ORDER=254016 D_ORDER=504
O_SIZE=9072 D_ORBITS=20 FIXED=2 THREE_CYCLES=6
P_SIZE=3528 STAB_P=504
U_SIZE=9072 U_EQUALS_B_ORBIT=true STAB_U=254016
PSL28_UNION_ENLARGEMENT=PASS
```

其中

\[
U=P\cup P^{f_{18}}\cup P^{f_{18}^2}=O.
\]

所以

\[
\boxed{
\operatorname{Stab}_{G^2}(P)=D,
\qquad
\operatorname{Stab}_{G^2}(U)=G^2>D.
}
\tag{4.1}
\]

这说明 A5 反例不是 natural-alternating parity偶然性；manifest中的实际 finite simple row也发生同样的 union-enlargement，而且 frame order为 3。

---

## 5. cocycle 与 framed alphabet 的额外类型错误

### 5.1 Cocycle 不会免费移动 occupancy tag

沿 actual lift `u(k)=c_k\widehat k` transport payload是必要的，但它不证明 tag协变。若 `k` 固定 indices，则 `\widehat k` 与 `c_k∈B` 都逐 copy保持 source cardinality和 marker copy。因此 cocycle只能改变 copy内几何，不能把一个 cardinality tag改成另一 tag。

故等式

\[
\theta_{Lh}^{u(k)}=\theta_{Lhk}
\]

不是由 cocycle relation `u(h)u(k)∈Su(hk)` 推出的；它需要一个独立、实际可实现的 `K`-set embedding。A5 的 `K/L=C2` 与 PSL(2,8) 的 `K/L=C3` 已给出不能由 index/cardinality channel实现的实例。

### 5.2 “framed atom alphabet”不是普通 copy permutation action

拟议证明把 packet-template state `vartheta` 加入 top alphabet，并称 strict smaller copy-index q-word theorem仍可调用，因为 positions仍只有 `|I|` 个。可是普通 q-word theorem处理的是 group对 positions的置换；index-trivial outer automorphism在 copy positions上是 identity，却在 `vartheta` 上非平凡。

这实际是带 **symbol permutation / wreath alphabet action** 的 carrier，而不是原来的固定 alphabet Hamming action。除非另证一个允许 kernel作用在每个位置的 all-alphabet theorem及其 literal `W(M)` lift，否则不能用 copy-index degree induction。A5/PSL 两个反例正位于这个被遗漏的 kernel中。

---

## 6. finite producer 与 generic Scott/RPP 状态

`q2fpf_Scott_frame_finite_producer_totality.g` 实际只核验：

- 43 个 primitive manifest rows；
- 其中 14 个 nonabelian-simple rows；
- source sizes `1,2,3` 非空，故 derived alphabet lower bound至少 3。

它没有为 14 个 simple rows及其 twist-graph types输出 literal FBGE packets，也没有重放 `Stab_B(P)=D`。因此该文件自己的日志不能支持“finite source bank interface closed”。本报告为 `(9,8)` 构造并验证了一个 actual packet，但 (4.1) 反而表明统一 frame saturation仍不安全；它也不补齐其余 action/twist inventory。

下游逻辑不能绕过此点：

\[
\text{FBGE source packets}
\not\Rightarrow
\text{safe uncoloured frame union}
\]

已经被 (2.1)、(4.1) 字面反驳。故当前状态应恢复为

```text
regular/natural base packet lemmas              RETAIN in their stated base scope
A5^3 C3 copy-top special relation               VERIFIED POSITIVE CONTROL
index-trivial outer/template frame              FAILED
stabilizer-induced occupancy tagged bundle      REJECT
finite no-regular graph bank totality            OPEN
GENERIC-SCOTT-FRAME-EQUIVARIANT-PRODUCER         OPEN
RPP producer contract                            NOT DISCHARGED
HET lifting                                      CONDITIONAL ONLY
single exact Z subset W                          OPEN
four modes 00/10                                 OPEN / CONDITIONAL
```

---

## 7. 修复若要重新验收，至少需要什么

不能再只写“给 cosets分配互异 intrinsic tags”。需要提交一个真正的 literal lemma，量词为：对每个 actual `K`-set `L\K`（包括 index-trivial outer kernel与 cocycle），在同一 `W(M)` carrier中构造 sectors `Σ_x`，同时满足

\[
Σ_x^B=Σ_x,
\qquad
Σ_x^{u(k)}=Σ_{xk},
\qquad
Σ_x\cap Σ_y=\varnothing,
\]

并证明：

1. sector tag与 payload在一个 source/一个 marker中兼容；
2. tag embedding不是把 copy内 geometry假装成 `B`-invariant；
3. framed-symbol action的归纳定理确实覆盖 symbol-permuting kernel；
4. 对任意 FBGE packet—not only a preferred orbit seed—union stabilizer仍为 intersection；
5. 必须显式通过本文的 `A5` packet与 `PSL(2,8)` packet，或解释 compiler如何对它们选择完全不同且可验证的 safe encoding；
6. finite bank输出 actual packets、twist types和完整 stabilizer证书，而非仅 manifest/alphabet计数。

在这些 gate 完成前，不能把 generic Scott、RPP producer或 `00/10` 标为 unconditional closed。

---

## 8. 可复现 artifacts

- `/home/azureuser/q2fpf_Scott_frame_safe_saturation_audit.py`
- `/home/azureuser/q2fpf_Scott_frame_safe_saturation_audit.out`
- `/home/azureuser/q2fpf_Scott_frame_safe_saturation_PSL28.g`
- `/home/azureuser/q2fpf_Scott_frame_safe_saturation_PSL28.out`

运行：

```bash
python3 /home/azureuser/q2fpf_Scott_frame_safe_saturation_audit.py

gap -q /home/azureuser/q2fpf_Scott_frame_safe_saturation_PSL28.g
```

Python 枚举包括：A5 两 copy 全部 5110 个 `W(10)` atoms 的 `D`-orbit representatives、全部 3600 个 base elements，以及 `A5^3⋊S3` 的 1296000 个元素。GAP 对 PSL row 使用 actual `PrimitiveGroup(9,8)`、其 `S9` normalizer、literal `W(18)` atoms与 exact set stabilizers。
