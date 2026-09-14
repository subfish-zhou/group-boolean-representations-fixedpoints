# 反审计：same-dark exact-factorization的abstract child不能直接接Boolean strict descent

## 0. 撤回项

报告

`/home/azureuser/rpoc_same_dark_fibre_exact_factorization_zh.md`

中以下promotion不能采用：

> `core_J(H)≠1` 的商child，或 `H<⟨H^J⟩<J` 的subgroup child，自动成为保持ordinary OE、actual strict-`W` regular component与outer coherence的“full-visible Boolean child”，可直接接既有strict descent。

现有证明只保留了abstract exact product及local coset-fibre labels；没有证明这些children仍是原ground `M` 上的Boolean endpoint，或在新ground上拥有对应powerset/strict-`W` carrier。因此它们是**group/coset-geometric reductions**，不是已actualize的Boolean递归节点。

---

## 1. Core quotient child的carrier错位

记

\[
H=G_B<J=G_Q\triangleleft X=F_Q,
\qquad C=\operatorname{core}_J(H)\le H.
\]

商去`C`确实保留abstract equations

\[
\bar X=\bar J\bar L,
\qquad \bar J\cap\bar L=\bar H,
\qquad \bar L/\bar H\cong A_4,
\qquad \bar K/\bar H\cong V_4.
\]

但`X/C`一般不是原ground `M`上的置换子群：`C`可能在`M`上非平凡作用。它自然忠实作用的是block fibre/coset set

\[
H\backslash J,
\]

而不是`M`。从而尚未定义：

- `\mathcal P(M')`中的ordinary subsets；
- `W(M')`中的actual pointed states；
- `\bar J,\bar X`的ordinary subset-OE；
- 唯一regular strict-`W` component；
- pointed complement与petal/shell actualization。

local role labels或coset-graph ports不能冒充这些Boolean carriers。

因此

\[
C\ne1
\]

只给**faithful coset quotient reduction**，不自动给Boolean strict descent。

---

## 2. Normal-closure subgroup child也缺OE继承

令

\[
D=\langle H^J\rangle,
\qquad H<D<J,
\qquad X_D=DL<X.
\]

`D◁DL`与

\[
DL/D\cong A_4,
\qquad DK/D\cong V_4
\]

在abstract群论上正确；`D,DL`也确实仍作为原ground `M`上的permutation subgroups作用。

但从

\[
G,F\text{ ordinary subset-OE}
\]

不能推出

\[
D,DL\text{ ordinary subset-OE}.
\]

同样，`H\backslash D`上的local regular four只说明block-fibre/coset incidence；它不证明`D`的actual `G`-cells或`W(M)`-orbits中有唯一regular component。也未证明：

- `D` normal child的global pointed ledger；
- `N,F` pointed-OE在child中的对应版本；
- source/parent maps与actual transporters仍来自同一Boolean ground；
- outer `C3`作用不仅保留formal labels，而且保留global cell量词。

所以`H<D<J`也是**local subgroup geometry**，不能未经Boolean inheritance gate路由到主strict descent。

---

## 3. 可安全保留的结论

以下群论仍有效：

1. exact products
   \[
   F_Q=G_QF_B,
   \qquad G_Q\cap F_B=G_B;
   \]
2. same-dark fibre
   \[
   \Phi^{-1}(Q)\cong H\backslash J;
   \]
3. `core_J(H)`与`⟨H^J⟩`均被`F_Q`正规化；
4. abstract quotient/subgroup exact data保留local `V4/A4` labels；
5. `C3`不可约性排除local label module中的半可见`C2`；
6. 若无proper abstract reduction，得到core-free locally-`A4` coset geometry。

正确的三分应写成：

\[
\boxed{
\begin{array}{l}
\text{abstract core quotient geometry，}\textbf{需Boolean quotient actualization；}\\
\text{abstract normal-closure subgroup geometry，}\textbf{需OE/pointed-ledger inheritance；}\\
\text{core-free locally-}A_4\text{ coset geometry。}
\end{array}}
\]

三支目前都仍需Boolean bridge；前两支不能标为主证明树中的CLOSED strict descent。

---

## 4. 所需actualization gates

### Quotient-child gate

需构造一个actual finite ground `M_C` 与faithful action

\[
\bar J\triangleleft\bar X\le\operatorname{Sym}(M_C)
\]

并证明ordinary OE、strict-`W` component、outer `C3`、source maps全部继承。仅用coset vertices作`M_C`时，必须重新验证其powerset轨道；不能由local四价图推出。

### Subgroup-child gate

需在原ground `M`上证明

\[
D,DL\text{ ordinary subset-OE}
\]

及对应的actual pointed component ledger。一个足够条件是所有global `G`-corrections可选在`D`，但standing hypotheses没有给出这一点。

### Local-to-Boolean visibility gate

若上述继承失败，需要证明失败本身产生ordinary leakage、第二actual component或更小source seam；否则只能记录为inheritance failure，不能宣布下降。

---

## 5. 状态

\[
\boxed{
\begin{array}{l}
\text{same-dark exact factorization：CLOSED；}\\
\text{core/normal-closure abstract reductions：CLOSED as group theory；}\\
\text{promotion to Boolean strict descent：REOPENED；}\\
\text{core-free locally-}A_4\text{ terminal：OPEN；}\\
\text{Boolean child actualization/inheritance gate：OPEN。}
\end{array}}
}
\]
