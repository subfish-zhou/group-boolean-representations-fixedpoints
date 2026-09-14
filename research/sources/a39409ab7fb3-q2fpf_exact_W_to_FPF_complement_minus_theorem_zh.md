# Global exact `W` relation 用 complement-minus 直接编译为 `00`

## 1. 定理

设 `M` 是非空有限集，

\[
W(M):=\{(A,i):\varnothing\ne A\subsetneq M,\ i\notin A\}.
\]

给定 `Z\subseteq W(M)`。对每个 `A\subseteq M` 定义其 row

\[
Z_A:=\{i\in M:i\notin A\text{ 且 }(A,i)\in Z\}.
\]

定义 Boolean self-map `f_Z:2^M→2^M`：

\[
f_Z(\varnothing)=M,
\qquad
f_Z(A)=A^c\setminus Z_A\quad(A\ne\varnothing).                 \tag{1}
\]

由于 `Z⊆W(M)`，边界 rows 自动为空：

\[
Z_\varnothing=Z_M=\varnothing.                                  \tag{2}
\]

所以 (1) 实际上可统一写成

\[
\boxed{f_Z(A)=A^c\setminus Z_A\quad\text{对所有 }A\subseteq M.} \tag{3}
\]

这里 `A=∅` 时右边为 `M\setminus∅=M`；`A=M` 时右边为
`∅\setminus∅=∅`。

令 `S_M` 按仓库约定右作用：

\[
i\in A^\sigma\iff \sigma i\in A,
\qquad (A^\sigma)(i)=A(\sigma i).                               \tag{4}
\]

定义

\[
\begin{aligned}
\sigma\in\operatorname{Sym}(f_Z)
&\iff \forall A,\ f_Z(A^\sigma)=f_Z(A)^\sigma,\\
\sigma\in\operatorname{Stab}_{S_M}(Z)
&\iff \forall A,i,\ (A^\sigma,i)\in Z\iff(A,\sigma i)\in Z.
                                                                    \tag{5}
\end{aligned}
\]

则：

> **Complement-minus exact-`W` 编译定理。** 若 `M≠∅`，则
> 1. 对每个 `A⊆M`，`f_Z(A)≠A`；
> 2. `Sym(f_Z)=Stab_{S_M}(Z)`。
>
> 因而若 global exactness 给出 `Stab_{S_M}(Z)=G`，则
> `Sym(f_Z)=G`，且 `f_Z` fixed-point-free；这就是一个 `00` 代表。
> 整个构造不使用 `RecoverableActiveBaseSelection`、active label、
> `fullyFixed/outsideStab`、reservoir 或 header。

---

## 2. Fixed-point-free：逐边界证明

### 2.1 `A=∅`

由定义，`f_Z(∅)=M`。因为 `M≠∅`，所以

\[
f_Z(\varnothing)=M\ne\varnothing.
\]

### 2.2 `∅≠A⊊M`

由 (1)，

\[
f_Z(A)=A^c\setminus Z_A\subseteq A^c.
\]

任取 `a∈A`。则 `a∉A^c`，从而 `a∉f_Z(A)`；但 `a∈A`。故

\[
f_Z(A)\ne A.
\]

注意这里不要求 `Z_A` 非空。即使 `Z_A=∅`，输出也是 `A^c`，仍与非空
`A` 不同，因为输出与 `A` 不交。

### 2.3 `A=M`

由 (2)，`Z_M=∅`，并且 `M^c=∅`，所以

\[
f_Z(M)=M^c\setminus Z_M=\varnothing\ne M,
\]

最后一步仍使用 `M≠∅`。

三种情形穷尽所有 `A⊆M`，故

\[
\boxed{\forall A\subseteq M,\quad f_Z(A)\ne A.}                 \tag{6}
\]

---

## 3. 无损恢复公式

`Z_A⊆A^c`，故由集合差的基本恒等式

\[
X\setminus(X\setminus Y)=Y\quad(Y\subseteq X)
\]

以及 (3)，对每个 `A` 有

\[
\begin{aligned}
A^c\setminus f_Z(A)
 &=A^c\setminus(A^c\setminus Z_A)\\
 &=Z_A.
\end{aligned}
\]

因此

\[
\boxed{Z_A=A^c\setminus f_Z(A).}                                \tag{7}
\]

这也逐边界成立：

- `A=∅`：`M\setminus f_Z(∅)=M\setminus M=∅=Z_∅`；
- `A=M`：`∅\setminus f_Z(M)=∅=Z_M`。

再由 `Z⊆W(M)`，`(A,i)∈Z` 已自动蕴含 `i∉A`，故

\[
(A,i)\in Z
\iff i\in Z_A
\iff i\in A^c\setminus f_Z(A).                                 \tag{8}
\]

所以 `f_Z` 完整恢复 relation，而不只是恢复某个 selected graph。

---

## 4. 右作用的三个逐点恒等式

仓库右作用 (4) 给出：

\[
\begin{aligned}
i\in(A^\sigma)^c
&\iff i\notin A^\sigma
 \iff \sigma i\notin A
 \iff i\in(A^c)^\sigma,                                         \tag{9}\\
i\in(X\setminus Y)^\sigma
&\iff \sigma i\in X\setminus Y\\
&\iff \sigma i\in X\land \sigma i\notin Y\\
&\iff i\in X^\sigma\setminus Y^\sigma.                         \tag{10}
\end{aligned}
\]

即

\[
(A^\sigma)^c=(A^c)^\sigma,
\qquad
(X\setminus Y)^\sigma=X^\sigma\setminus Y^\sigma.              \tag{11}
\]

特别地，正确的 marker 方向是 `σ i`：

\[
(A^\sigma,i)\in Z\iff(A,\sigma i)\in Z.                         \tag{12}
\]

不是 `(A,σ^{-1}i)`。逆元只会在把右作用写成直接像/原像时出现；按坐标定义
`(A^σ)(i)=A(σi)` 计算，(12) 没有歧义。

---

## 5. `Stab(Z) ⊆ Sym(f_Z)`：逐式证明

设 `σ∈Stab_{S_M}(Z)`。先证明 row 等变。对任意 `A,i`，

\[
\begin{aligned}
i\in Z_{A^\sigma}
&\iff i\notin A^\sigma\ \land\ (A^\sigma,i)\in Z\\
&\iff \sigma i\notin A\ \land\ (A,\sigma i)\in Z
       &\qquad\text{由 (4)、(12)}\\
&\iff \sigma i\in Z_A\\
&\iff i\in (Z_A)^\sigma.
\end{aligned}
\]

故

\[
Z_{A^\sigma}=(Z_A)^\sigma.                                      \tag{13}
\]

于是利用统一公式 (3) 和 (11)：

\[
\begin{aligned}
f_Z(A^\sigma)
 &=(A^\sigma)^c\setminus Z_{A^\sigma}\\
 &=(A^c)^\sigma\setminus(Z_A)^\sigma\\
 &=(A^c\setminus Z_A)^\sigma\\
 &=f_Z(A)^\sigma.
\end{aligned}
\]

所以 `σ∈Sym(f_Z)`。边界不需另补漏洞：`∅^σ=∅`、`M^σ=M`，并且统一公式
已经覆盖二者。于是

\[
\operatorname{Stab}_{S_M}(Z)\subseteq\operatorname{Sym}(f_Z).   \tag{14}
\]

---

## 6. `Sym(f_Z) ⊆ Stab(Z)`：由恢复公式逐式证明

设 `σ∈Sym(f_Z)`，即

\[
f_Z(A^\sigma)=f_Z(A)^\sigma                                    \tag{15}
\]

对所有 `A` 成立。用 (7)、(9)--(11) 计算：

\[
\begin{aligned}
Z_{A^\sigma}
  &=(A^\sigma)^c\setminus f_Z(A^\sigma)\\
  &=(A^c)^\sigma\setminus f_Z(A)^\sigma &\qquad\text{由 (15)}\\
  &=(A^c\setminus f_Z(A))^\sigma\\
  &=(Z_A)^\sigma.                                                \tag{16}
\end{aligned}
\]

再逐点读取 (16)：

\[
\begin{aligned}
(A^\sigma,i)\in Z
&\iff i\in Z_{A^\sigma}                    &\qquad\text{由 (8)}\\
&\iff i\in(Z_A)^\sigma                     &\qquad\text{由 (16)}\\
&\iff \sigma i\in Z_A                       &\qquad\text{由右作用定义}\\
&\iff(A,\sigma i)\in Z.                     &\qquad\text{由 (8)}
\end{aligned}
\]

这正是 `σ∈Stab_{S_M}(Z)`。同样，`A=∅,M` 时两端都为假；(7)--(8) 已把
这些边界纳入统一推导，无需 properness 的隐藏前提。因此

\[
\operatorname{Sym}(f_Z)\subseteq\operatorname{Stab}_{S_M}(Z).   \tag{17}
\]

由 (14)、(17)：

\[
\boxed{\operatorname{Sym}(f_Z)=\operatorname{Stab}_{S_M}(Z).}   \tag{18}
\]

若 global exact `W` relation 的合同是

\[
\operatorname{Stab}_{S_M}(Z)=G,
\]

则立刻得到 `Sym(f_Z)=G`；结合 (6)，`f_Z` 是 exact fixed-point-free
Boolean map，即 `00` 代表。

---

## 7. 为什么这里绝对不需要 header

header 只在 **relative outside-`W` exactness** 中有用：若 `Z` 只能排除
`outsideStab(G)` 内的额外置换，就必须另用 header 排除门外置换。此处假设的是
**global exactness**：`Stab_{S_M}(Z)=G` 已在整个 `S_M` 中精确排除 outsiders。
而恢复式 (7) 又证明 `f_Z` 与 `Z` 携带完全相同的对称信息。因此加入
`ReservoirHeader` 不仅多余，还会遮蔽最短证明。

主链就是

```text
global exact W relation Z
  → f_Z(A) = Aᶜ \ Z_A
  → Z_A = Aᶜ \ f_Z(A)
  → Sym(f_Z) = Stab(Z) = G
  → FPFRepresentable G.
```

Lean skeleton 另见：
`/home/azureuser/q2fpf_exact_W_to_FPF_complement_minus_skeleton.lean`。
