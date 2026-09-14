# FOMC 修复后 Scott / normalizer 与四模式主链终审

## 0. 最终判决

\[
\boxed{\mathbf{REJECT}}
\]

本轮按 fail-closed 顺序先审计最新
`framed_one_marker_compression_simultaneous_theorem_zh.md`。该 FOMC 尚未通过 transporter-safe / carrier-closure 门，因此**停止下游接线**：不把它接到 diagonal copy-top、full normalizer、generic Scott、RPP/HET、exact `W` 或四模式 headline，也不把条件链画成“已闭合 DAG”。

首个承重残差不是 finite census，也不是 Scott 的 all-copy/maximal-strip 选择，而是 FOMC §6 的 projection-child 类型断言：

\[
X_v=N_v\backslash Y_v
\quad\text{被直接宣称属于某个}\quad
\mathsf{Fr}(L',X',J_v),
\]

却没有给出 \(L',X'\)、实际作用或一个保持 common transporter 的显式等变同构。

审计对象 SHA-256：

```text
a1853dabf530bc1e2f0b5f57234735a3da416c269e0973372f6f0739dd15391a  framed_one_marker_compression_simultaneous_theorem_zh.md
```

---

## 1. 首残差：projection quotient 没有证明仍是 FOMC 的字面 carrier

### 1.1 被调用 statement 的精确类型

FOMC §1.1 的基础对象是

\[
Y_{L,X}(J)=L\backslash W(X\times J),
\]

其中同一个 diagonal \(L\) 同时运输所有 copy profiles，且 \(S_J\) 与该作用交换。一个 quotient point 的语义是

\[
\exists \ell\in L\;\forall j\in J,
\]

而不是逐 copy 的 \(\forall j\exists\ell_j\)。这正是 transporter-safe 所需的量词。

FOMC §6 在 projection node 取

\[
N_v\triangleleft K_v,
\qquad X_v=N_v\backslash Y_v,
\qquad L_v=K_v/N_v,
\]

随后引理 6.1 直接断言 \(X_v\) 属于某个
\(\mathsf{Fr}(L',X',J_v)\)，并据此在 \(|J_v|<|J|\) 时调用 simultaneous IH。

### 1.2 现有“证明”不足以建立该类型

引理 6.1 只说：child local state 是 parent 的完整 component/block fibre连同 frozen boundary profile；empty、singleton-orbit、full 三态沿 kernel fibres取像；opposite components成为 frozen fields。即使这些陈述全部成立，它们至多给出：

1. 一个带若干内禀 profile labels 的有限 \(S_{J_v}\)-set；
2. 若干完整 \(N_v\)-orbit fibres；
3. 三个候选 local states 与一个 marked state。

它们**不推出**存在有限集 \(X'\) 与统一 diagonal frame \(L'\le\operatorname{Sym}(X')\)，使

\[
N_v\backslash Y_v
\cong
L'\backslash W(X'\times J_v;\mathcal F_v)
\tag{1.1}
\]

成为 \(S_{J_v}\)-等变同构。特别缺少：

- child restriction 的 actual image，而非一个名称相同的完整 framed carrier；
- marker-in / marker-out sorts 与 opposite-end boundary torsor；
- deleted coordinates 留下的 stabilizer/double-coset fibre；
- 一个共同 \(L'\)-transporter 对全部 ports 同时工作的元素级合同；
- induced quotient ambient 与 full \(S_{J_v}\) 地址作用交换的证明。

三种 occupancy/profile states 的存在不能代替 (1.1)。旧 FOMC 反方审计已经给出最小 `diagonal C2 on {0,1}^2` 哨兵：逐坐标 orbit profile 把 equal/unequal contexts合并，而真实 simultaneous quotient保留二者。新文稿没有在 projection node 构造保留该 relative phase 的字面同构。

### 1.3 “按定义闭包”不能补证明

FOMC §1.3 把“对 normal kernel 取完整 orbit 商”“冻结 projection children”列入 \(\mathsf{Fr}\) 的封闭约定。但这不能同时充当：

- actual quotient 属于该类的证明；以及
- 后续 primitive/Seress/Scott packet 可在该 quotient 上按基础 diagonal-carrier语义运输的证明。

若 \(\mathsf{Fr}\) 仅按操作闭包抽象定义，则定理必须对这个更大的抽象 carrier family重新证明 terminal 的等变嵌入、no-mixing 与 common-lift合同；当前 §5--§9 仍使用基础 three-profile/diagonal-word语义。若 \(\mathsf{Fr}\) 仍要求形如 (1.1)，则 §6 必须实际给出 (1.1)。两种读法下都有缺口。

此外，“若三态在商中合并就与 parent cardinality/occupancy 分离矛盾”也没有证明：需要先证明 \(N_v\) 保持这些具体字段及完整 fibres；一般 quotient 本身可以忘掉 parent 的 relative phase，不能从 parent 可分辨性直接推出 child 可分辨性。

### 1.4 为什么这是 transporter-safe 的直接失败

下游 copy-top/Scott pullback需要的不是“每个局部 packet各自有某个 lift”，而是

\[
\exists h\;\forall\text{ports/contexts}
\]

的共同实际 lift。没有 (1.1) 及其 fibre theorem，FOMC-IH 返回的 \(Q\subseteq X_v\) 只在一个未经识别的抽象 child set 上 exact；无法推出 parent fibres中存在一个共同 transporter，更无法合法作一次 literal pullback。

故 projection recursion 的调用前件未建立，FOMC 强归纳在第一次一般 projection child 处中断。

---

## 2. finite census 不修复该残差

`framed_one_marker_compression_census_zh.md` 报告的有限结果为：

- 142/142 个列明 cases 有 single-orbit selector；
- 13 个 rows 明确重放 independent-local-orbit header 丢失 common transporter；
- 报告自身明确不声称 all-degree/general FOMC。

因此 census 与本判决一致：它支持 actual diagonal quotient 上的有限正例，同时反证逐 local profile 替代 simultaneous carrier；它没有提供 §6 所缺的全称 projection-carrier同构。

---

## 3. 下游 normalizer / Scott 核对：本轮只记录接口，不予接线

由于 FOMC 已拒绝，以下仅记录重新验收时必须使用的正确接口，**不构成下游 PASS**。

### 3.1 all-copy theorem 不能作为 actual carrier 的最终替代

`q2fpf_all_copy_normalizer_quotient_theorem_zh.md` 在全部 simple coordinate copies \(I\) 上定义 top，正确地把 intra-strip copy permutations移出旧 maximal-strip kernel，并在额外 Gates B--C 下得到逐-copy kernel的 outer embedding。然而它的 top compiler直接调用“完整 \(I\) 上的 RPP/\(W\)-relation recursion”。这没有字面识别 actual

\[
Y=S\backslash W(\Omega)
\]

上的 simultaneous diagonal-orbit sectors。

因此最终主链不应以该 all-copy `generic W(I)` 调用替代 actual quotient carrier。应采用
`q2fpf_diagonal_strip_quotient_carrier_theorem_zh.md` 的 maximal-strip 分解：

\[
S\backslash W(\Omega)
\cong
\bigsqcup_{C_0\in\Pi}
\left(\Delta_{C_0}\times\prod_{C\ne C_0}\Lambda_C\right)
\setminus\mathscr Z,
\]

其中每条 maximal strip 内保留一个共同 \(T_C\)-transporter。单 strip normalizer quotient的正确结构是

\[
N_C/D_C\hookrightarrow \operatorname{Out}(T_C)\times S_{J_C},
\]

不是 \(\operatorname{Out}(T_C)^{J_C}\)，也不是 copywise orbit alphabet。

### 3.2 正确的 kernel/top 分账

对 maximal-strip版本，固定 copy addresses 后的 uniform outer kernel嵌入

\[
O\hookrightarrow\prod_C\operatorname{Out}(T_C),
\]

故由 Schreier 可解；但 selector仍须通过 actual quotient carrier上的任意素数 Abelian chief/core fibre cuts产生。\(S_{J_C}\) 是真正 copy top，不能留在 kernel，也不能逐 strip独立拼接。跨 strips相关的目标必须使用一个 joint top call、同一个 actual lift，并保留 non-split factor-set。

旧 `q2fpf_full_normalizer_quotient_replacement_theorem_zh.md` 以 maximal strips \(\Pi\) 定义 kernel时，无 centralizer gate 便会漏掉 intra-strip copy permutations；其 §3--§4 的无条件 outer embedding不能继续引用。若重建，应以 corrected maximal-diagonal-strip结构替换该段，而不是直接沿用旧 full-normalizer theorem。

### 3.3 copy-top 调用新 FOMC 时必须 carrier 字面一致

合法调用不能写成 canonical \(W(J_C)\) 或 product alphabet；必须逐字使用：

\[
\mathrm{DO}_0(T_C,X_C;J_C),\quad
\mathrm{DO}_\bullet(T_C,X_C;J_C),\quad
\mathrm{DOM}(T_C,X_C;J_C),
\]

连同 outside-source empty/nonempty、marker-strip及 frozen opposite contexts 的完整 intrinsic sectors。只有在新 FOMC 对这些 actual sectors给出显式等变识别、完整 fibres及 common-transporter theorem 后，才可写

\[
\text{diagonal copy-top}\longrightarrow \mathrm{FOMC}_{J_C}.
\]

当前 FOMC §6 正缺这一字面 carrier gate，所以此边不能画入已证 DAG。

---

## 4. fail-closed 后的主链状态

```text
RELATIVE SEAM / header repairs                 conditional local results retained
TRANSPORTER-SAFE FOMC                          REJECT
  first residual                               projection child carrier/isomorphism
DIAGONAL COPY-TOP -> NEW FOMC                   STOPPED
MAXIMAL-STRIP NORMALIZER REPLACEMENT            STOPPED
GENERIC SCOTT TOTALITY                          STOPPED
RPP / HET                                       STOPPED
EXACT W PRODUCER                                NOT ESTABLISHED
W -> FPF complement-minus compiler              CLOSED AS CONDITIONAL LEMMA
MODE 01 / 11                                    CLOSED (previous branch)
MODE 00 / 10                                    OPEN / conditional on exact W
FULL FOUR-MODE UNCONDITIONAL                     REJECT
```

不存在可验收的完整

```text
relative seam -> FOMC -> diagonal copy-top
-> full normalizer -> generic Scott -> RPP/HET -> exactW
```

DAG，因为第二节点的输入闭包已经失败。把后续 conditional theorem排列成图不会修复这个缺叶。

---

## 5. 最小修复义务

要重新发起终审，FOMC 至少必须在每个 projection child 明确提交：

1. actual child carrier \(X_v=N_v\backslash Y_v\) 的完整定义；
2. 显式 \(S_{J_v}\)-等变同构到声明中的 framed family，或把 theorem statement改为直接量化该 actual quotient family；
3. marker-in/out、boundary torsor、完整 fibres及 action kernel；
4. `stable aggregate => exists one lift working for all ports` 的元素级证明；
5. 证明三种 canonical profiles在该 actual quotient中确实不塌缩；
6. Scott 第二 frame / singleton-strip dispatcher不会重建同一个未消费 queue 的逐边 measure证明。

完成这些后，才应继续核对 maximal-strip normalizer的 uniform outer kernel、joint copy top及一次 literal pullback，再重建四模式 DAG。当前最先需要修的不是增加 finite rows，也不是改 all-copy计数，而是 FOMC projection carrier 的 transporter-safe 同型定理。
