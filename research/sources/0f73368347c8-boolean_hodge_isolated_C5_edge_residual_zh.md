# Boolean Hodge / up–down 对“孤立 `C5` edge 表示”的精确裁决

## 0. 结论

令 `N` 是 Boolean carrier 的点数，并把 rank-`k` 有向 cover 写成
\[
(A,i),\qquad |A|=k,\quad i\notin A,
\]
表示边 `A -> A∪{i}`。记其有理 edge module 为 `E_k`。假设 `G◁H`，`Q=H/G`，所有 vertex-rank orbit modules 上的 `Q`-作用都平凡，而某个 `E_k^G` 含一个非平凡有理 `C5` 型
\[
\rho_5=\operatorname{Aug}(\mathbf Q[C_5])
\]
（维数 `4`；一个 natural/regular five-orbit恰贡献一份）。

Boolean up/down 算子给出：

1. 若这份 `rho_5` 在相邻 edge ranks `E_{k-1}^G,E_{k+1}^G` 中都不出现，则必有
   \[
   N-1-2k=0.
   \]
   因而 `N=2k+1`，孤立只能发生在唯一 middle edge rank。
2. 在该 middle rank，endpoint incidence 再把可能的孤立部分精确压到
   \[
   \boxed{(S^{(k,k,1)})^G.}
   \]
3. 因此得到的是**精确 residual theorem**，不是无条件消除：
   \[
   \boxed{
   \text{isolated }\rho_5
   \Longrightarrow
   \operatorname{Hom}_{Q}
   \bigl(\rho_5,(S^{(k,k,1)})^G\bigr)\ne0.}
   \]
   若右端为零，孤立 `C5` edge summand 被排除；若不为零，它就是唯一剩余的 middle harmonic trade。

纯 Boolean Hodge 不能继续杀掉该 residual。最小 `N=5,k=2` 时，
\[
\operatorname{Res}^{S_5}_{C_5}S^{(2,2,1)}\cong\mathbf Q[C_5]
=\mathbf1\oplus\rho_5,
\]
所以一份 `rho_5` 在抽象 harmonic residual 中确实允许。要彻底排除，必须再输入实际 `G`-fixed residual exclusion 或 orbit-specific face/escape 引理。

---

## 1. Edge up/down 的 `sl_2` 恒等式

定义
\[
U_k(A,i)=\sum_{b\notin A\cup\{i\}}(A\cup\{b\},i),
\qquad
D_k(A,i)=\sum_{a\in A}(A\setminus\{a\},i).
\]
固定 distinguished direction `i` 后，这是 `N-1` 点 Boolean lattice 的普通 up/down。因此在 `E_k` 上
\[
D_{k+1}U_k-U_{k-1}D_k=(N-1-2k)I. \tag{1}
\]
这些算子与 `S_N`、从而与 `Q` 的作用交换。

设 `W⊂E_k^G` 是一份 `rho_5`，且相邻 ranks 无 `rho_5`。由半单性与等变性，
\[
U_k|_W=0,\qquad D_k|_W=0.
\]
把 (1) 限制到 `W`，得到
\[
(N-1-2k)I_W=0.
\]
因 `W≠0`，只能 `N=2k+1`。这也给出 multiplicity 版本：每个不可约 `Q`-型沿 edge ranks 分解为对称的 `sl_2` strings；非 middle rank 的一次出现必须沿至少一个相邻 rank 延续。真正的单点 string 只能是 middle primitive harmonic。

注意若把每个 marker fibre 的大小记作 `n=N-1`，(1) 正是常见写法
\[
DU-UD=(n-2k)I.
\]

---

## 2. Endpoint incidence 与 cycle/trade kernel

令 `M_r=Q[binom([N],r)]`。edge 的两个 endpoint maps 为
\[
p_0:E_k\to M_k,\quad p_0(A,i)=A,
\qquad
p_1:E_k\to M_{k+1},\quad p_1(A,i)=A\cup\{i\}.
\]
有向 boundary 是
\[
\partial_k=(-p_0,p_1):E_k\to M_k\oplus M_{k+1}. \tag{2}
\]
若 vertex modules 上 `Q` 只有 trivial type，则任意非平凡 `W≅rho_5` 满足
\[
\partial_k(W)=0.
\]
故它必在 rank-`k` incidence graph 的 cycle/trade space中。

作为 `S_N`-模，Young/Pieri 分解或二部 incidence graph 的 rank 计算给出精确公式
\[
\boxed{
\ker\partial_k
\cong
\bigoplus_{j=1}^{\min(k,N-k-1)}S^{(N-j-1,j,1)}.} \tag{3}
\]
每个三行 summand 的 multiplicity 都是 `1`。这说明 endpoint-trivial 并不等于 edge-trivial；endpoint map看不见的恰是三行 trade modules。

---

## 3. Middle rank 的精确交核

现在 `N=2k+1`。固定 marker `i` 后，`E_k` 的 fibre 是 `2k` 点 Boolean middle layer。其上下共同核是 top harmonic `S^{(k,k)}`。对 marker 作诱导并用 branching rule：
\[
\ker D_k\cap\ker U_k
\cong
\operatorname{Ind}_{S_{2k}}^{S_{2k+1}}S^{(k,k)}
\cong S^{(k+1,k)}\oplus S^{(k,k,1)}. \tag{4}
\]
而 `M_k,M_{k+1}` 只含二行 Specht modules，所以三行块被 (2) 杀死。另一方面，`S^{(k+1,k)}` 在 (4) 中只有一份，且 endpoint map在它上面非零，故在该 irreducible 上单射。于是
\[
\boxed{
\ker D_k\cap\ker U_k\cap\ker\partial_k
\cong S^{(k,k,1)}.} \tag{5}
\]
在特征零中取 `G`-fixed 是 exact 的，并且所有算子与 `G` 交换，因此
\[
\ker D^G\cap\ker U^G\cap\ker\partial^G
=\bigl(S^{(k,k,1)}\bigr)^G. \tag{6}
\]
这就是 isolated middle edge representation 唯一可能栖身的 harmonic trade residual。

---

## 4. `C5` multiplicity 的结论

记 `m_r(rho_5)` 为 `rho_5` 在 `E_r^G` 中的 multiplicity。`sl_2` 分解说明这些 multiplicities 是若干区间 strings 的叠加，且每条 string 关于 edge-rank middle 对称。因此：

- `m_k(rho_5)>0` 且 `m_{k-1}=m_{k+1}=0` 强迫 `N=2k+1`；
- isolated multiplicity 完全来自 primitive middle space；
- 再用 vertex triviality，isolated multiplicity满足
  \[
  m_k^{\mathrm{iso}}(rho_5)
  \le
  \dim_{\operatorname{End}_Q(\rho_5)}
  \operatorname{Hom}_Q
  \left(\rho_5,(S^{(k,k,1)})^G\right). \tag{7}
  \]

特别地，若题设说“恰一份 natural/regular `C5` summand”，则 Hodge 结论不是强迫第二份，而是把这一份压成 (6) 中 multiplicity-one 的 `rho_5` residual。`C5` 的有理非平凡型本身没有额外奇偶障碍；其四个复特征只要求 Galois-conjugate multiplicities相等，而一份有理 `rho_5` 已满足此条件。

---

## 5. 2-face boundary 为什么不自动消除 residual

Boolean square `F=(C;i,j)` 的有向边界为
\[
\partial_2F
=(C,i)+(C\cup\{i\},j)
 -(C,j)-(C\cup\{j\},i), \tag{8}
\]
它同时落在两个相邻 edge ranks。全 Boolean cube 可缩，所以全 cycle space由 square boundaries生成；但这只说明 (5) 中的向量是 `2`-face trades，不说明其在相邻 edge rank 必有非零 `rho_5` 投影。

确切地说，一个 `rho_5`-等变的 `2`-face 线性组合可以让 (8) 的一个 edge-rank分量相消，而在 middle `E_k` 留下非零 harmonic trade。故
\[
\text{“cycle是2-face boundary”}
\not\Rightarrow
\text{“相邻edge rank也出现同一表示”}.
\]
要用 2-faces 真正关闭 (6)，还需额外证明下列之一：

1. relevant `rho_5` face-isotypic 的某个 adjacent-rank projection必非零；
2. middle-only face projection在实际 `G`-orbit quotient上无核；
3. orbit-specific off-diagonal face map把 residual送到另一个非平凡 edge/orbit component。

这些都是额外的 transporter/incidence fidelity 命题，不由 `sl_2` 恒等式本身推出。

---

## 6. 最小校准与最终可引用形式

当 `N=5,k=2`，residual 为五维 `S^{(2,2,1)}`。其在恒等元和非平凡五循环上的 character 分别为 `5,0`，恰等于 `C5` regular character，故
\[
\operatorname{Res}^{S_5}_{C_5}S^{(2,2,1)}
\cong\mathbf Q[C_5].
\]
因此纯表示论不能把 multiplicity-one `rho_5` 从 residual 中删除。

可安全引用的最终命题是：

> **Boolean edge-Hodge residual theorem.** 若 vertex ranks 只有 trivial `Q`-action，而一个非平凡 `C5` 型在某一 edge rank出现、在两个相邻 edge ranks均不出现，则 carrier size必为奇数，且该 rank是 middle edge rank。该型进一步嵌入 `(S^{(k,k,1)})^G`。因此 `Hom_Q(rho_5,(S^{(k,k,1)})^G)=0` 时孤立 summand 不可能；一般情形下唯一剩余障碍是 middle harmonic three-row trade，Boolean up/down 与普通 2-face exactness本身不能消除它。

正规性边界：若 `G` 不正规，则不能写 `Q=H/G` 或使用 `Q`-表示。此时 (1)--(5) 仍是 ambient linear algebra，但结论须改写为 actual orbit-fusion relation/relative fixed-space statement。