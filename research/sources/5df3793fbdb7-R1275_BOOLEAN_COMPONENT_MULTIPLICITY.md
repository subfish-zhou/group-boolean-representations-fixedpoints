# R1275 — actual Boolean component multiplicity bound：反例

## 0. 裁决

命题
\[
t_C\le [V:D(O)]
\]
即使在 **actual Boolean carrier**、`outsideStab` 为 ground-orbit Young subgroup、labels 全部 active 且 FPF、并且整族 graph stabilizers 的 meet **恰为** \(G\) 且 inclusion-irredundant 时，仍然是假的。

下面给出一个 \(n=8\) 的反例；两枚 labels 使用完全相同的 source orbit，故位于同一个 fixed-XOR component，但该 component 只有一个 slot：
\[
t_C=2>1=[V:D(O)].
\]

---

## 1. Ground、群与 source

把八个 ground points 记为
\[
\Omega=\mathbb F_2^3=\{0,a,b,a+b,c,a+c,b+c,a+b+c\},
\]
并按此顺序编号为 \(1,\dots,8\)。令
\[
G=T:=\{\tau_v:x\mapsto x+v\mid v\in\mathbb F_2^3\}\cong C_2^3.
\]
在 \(S_8\) 中可明确写为
\[
\begin{aligned}
\tau_a&=(1\ 2)(3\ 4)(5\ 6)(7\ 8),\\
\tau_b&=(1\ 3)(2\ 4)(5\ 7)(6\ 8),\\
\tau_c&=(1\ 5)(2\ 6)(3\ 7)(4\ 8),
\end{aligned}
\qquad
G=\langle\tau_a,\tau_b,\tau_c\rangle .
\tag{1.1}
\]
该作用在 ground 上 regular，特别地 transitive。因此
\[
U=\operatorname{outsideStab}(G)=\operatorname{Sym}(\Omega)=S_8,
\qquad
V=(2^\Omega)^G=\{\varnothing,\Omega\}\cong C_2.
\tag{1.2}
\]

取
\[
A:=\{0,a,b,c\}=\{1,2,3,5\},
\qquad O:=G\cdot A=\{A+v:v\in\mathbb F_2^3\}.
\tag{1.3}
\]
若 \(A+v=A\)，因 \(0\in A\) 必有 \(v\in A\)。直接检查 \(v=a,b,c\) 时分别会产生不属于 \(A\) 的两点和，故只有 \(v=0\)。所以
\[
H=G_A=1,
\qquad |O|=8.
\tag{1.4}
\]
置 \(d=a+b+c\)。由于
\[
A+d=\{d,b+c,a+c,a+b\}=\Omega\setminus A,
\tag{1.5}
\]
有 \(O\triangle\Omega=O\)。当然 \(O\triangle\varnothing=O\)，故
\[
D(O)=V,
\qquad [V:D(O)]=1.
\tag{1.6}
\]

---

## 2. 两枚 actual Boolean active FPF labels

因为 \(H=1\)，每个 Boolean target 都是 \(H\)-fixed。取
\[
y_1:=\{0\}=\{1\},
\qquad
y_2:=\{a,a+b\}=\{2,4\}.
\tag{2.1}
\]
两者既不是 \(G\)-fully-fixed sets \(\varnothing,\Omega\)，也不等于 \(A\)。定义
\[
\alpha_i(A+v):=y_i+v\qquad(v\in\mathbb F_2^3),
\tag{2.2}
\]
以及
\[
\Gamma_i:=\{(A+v,y_i+v):v\in\mathbb F_2^3\}.
\tag{2.3}
\]
这是字面的 \(G\)-equivariant Boolean orbit map。并且对所有 \(v\)，
\[
\alpha_i(A+v)=A+v
\iff y_i=A,
\]
故两枚 labels 都 fixed-point-free。它们的 source 都是同一个 \(O\)，所以同属一个 fixed-XOR component \(C\)，且
\[
t_C=2.
\tag{2.4}
\]

记其 relative graph stabilizers 为
\[
K_i:=\operatorname{Stab}_{S_8}(\Gamma_i).
\tag{2.5}
\]
下面完全计算 \(K_1,K_2\)。

---

## 3. 第一枚 stabilizer：cube automorphisms

对 \(y_1=\{0\}\)，
\[
\Gamma_1=\{(A+v,\{v\}):v\in\mathbb F_2^3\}.
\]
因此 \(p\in S_8\) 保持 \(\Gamma_1\) 当且仅当
\[
p(A+v)=A+p(v)\qquad(\forall v).
\tag{3.1}
\]
而
\[
A+v=\{v,v+a,v+b,v+c\}
\]
正是三维 cube graph \(Q_3\) 中 \(v\) 的 closed neighbourhood。故 \(K_1=\operatorname{Aut}(Q_3)\)。平移给出 regular subgroup \(T\)；固定 \(0\) 的 cube automorphism可以且只能任意置换三个 neighbours \(a,b,c\)，之后由距离与共同邻点唯一决定。因此
\[
K_1=T\rtimes S_{\{a,b,c\}},
\qquad |K_1|=8\cdot6=48.
\tag{3.2}
\]
例如可取
\[
K_1=\langle G,
(2\ 3)(6\ 7),
(3\ 5)(4\ 6)
\rangle,
\tag{3.3}
\]
其中后两项分别交换坐标 \(a,b\) 与 \(b,c\)。

---

## 4. 第二枚 stabilizer：一个 shear extension

令线性 involution \(\ell\in S_8\) 为
\[
\ell(a)=a+b,
\qquad \ell(b)=b,
\qquad \ell(c)=b+c.
\tag{4.1}
\]
按编号写为
\[
\ell=(2\ 4)(5\ 7).
\tag{4.2}
\]
它满足
\[
\ell(A)=A+b,
\qquad \ell(y_2)=y_2=y_2+b.
\tag{4.3}
\]
所以它把第 \(v\) 行送到第 \(b+\ell(v)\) 行：
\[
(A+v,y_2+v)^\ell
 =(A+b+\ell(v),y_2+\ell(v))
 =(A+v',y_2+v'),
\quad v'=b+\ell(v).
\tag{4.4}
\]
故 \(G\rtimes\langle\ell\rangle\le K_2\)。

反向取 \(p\in K_2\)。先左复合一个平移，可设 \(p(0)=0\)。targets \(y_2+v\) 恰是四条平行于 \(b\) 的无向 edges，每条出现两次。唯一含 \(0\) 的 target edge 是 \(\{0,b\}\)，故 \(p(b)=b\)。对应这个 target 的两行是 \(v=a,a+b\)：
\[
\begin{aligned}
S_a:=A+a&=\{0,a,a+b,a+c\},\\
S_{a+b}:=A+a+b&=\{b,a,a+b,a+b+c\}.
\end{aligned}
\tag{4.5}
\]
其中只有 \(S_a\) 含 \(0\)，故 \(p\) 分别固定这两个 source sets。于是它固定
\[
S_a\cap S_{a+b}=\{a,a+b\},
\]
并由两个差集及 \(p(0)=0,p(b)=b\) 得到
\[
p(a+c)=a+c,
\qquad p(a+b+c)=a+b+c.
\tag{4.6}
\]
因此只剩两种情形。

1. 若 \(p\) 分别固定 \(a,a+b\)，考察 target 为 \(\{a,a+b\}\) 的第 \(0\) 行与第 \(b\) 行，即可知 \(p(A)\) 必为 \(A\) 或 \(A+b\)。前述固定点迫使 \(p(c)=c\)，继而所有点固定，所以 \(p=1\)。
2. 若 \(p\) 交换 \(a,a+b\)，同一行检查迫使 \(p(c)=b+c\)，于是 \(p=\ell\)。

所以 \((K_2)_0=\{1,\ell\}\)。恢复最初复合掉的平移后得到
\[
K_2=T\rtimes\langle\ell\rangle,
\qquad |K_2|=8\cdot2=16,
\tag{4.7}
\]
即
\[
K_2=\langle G,(2\ 4)(5\ 7)\rangle.
\tag{4.8}
\]

---

## 5. Exact meet、irredundancy 与容量违反

由 (3.2)，\(K_1/T\) 的固定原点部分是坐标置换群 \(S_{\{a,b,c\}}\)。由 (4.1)，\(\ell\) 不是坐标置换。因此
\[
S_{\{a,b,c\}}\cap\langle\ell\rangle=1,
\]
而 affine decomposition 中平移部分唯一，故
\[
K_1\cap K_2=T=G.
\tag{5.1}
\]
这不只是任意 meet，而是目标群 \(G\) 的 **exact meet**。

两项都严格大于 \(G\)。更明确地，
\[
\ell=(2\ 4)(5\ 7)\in K_2\setminus K_1,
\]
而坐标交换
\[
s_{bc}=(3\ 5)(4\ 6)\in K_1\setminus K_2.
\tag{5.2}
\]
所以删去 \(K_1\) 后 meet 从 \(G\) 增为 \(K_2\)，删去 \(K_2\) 后 meet 从 \(G\) 增为 \(K_1\)。族 \(\{K_1,K_2\}\) inclusion-irredundant，并且两枚 labels 分别有 private outsiders \(\ell,s_{bc}\)。

结合 (1.6) 与 (2.4)：
\[
\boxed{
 t_C=2>1=[V:D(O)].
}
\tag{5.3}
\]
因此 actual Boolean 结构与 Young ambient 并不能从 meet-irredundancy 推出 fixed-XOR component capacity bound。

---

## 6. 结论与精确边界

> **R1275 counterexample theorem.** 在 \(n=8\)、regular translation group \(G=C_2^3\le S_8\)、source \(A=\{0,a,b,c\}\) 上，targets \(y_1=\{0\}\)、\(y_2=\{a,a+b\}\) 给出两枚 actual Boolean active FPF labels。其 graph stabilizers 分别为
> \[
> K_1=G\rtimes S_3,
> \qquad K_2=G\rtimes C_2,
> \qquad K_1\cap K_2=G,
> \]
> 故二项 family exact 且 inclusion-irredundant。另一方面 \(A+(a+b+c)=A^c\)，所以 \(D(O)=V\) 且 fixed-XOR component 只有一个 slot。于是 \(t_C=2>[V:D(O)]=1\)。

反例利用了题设允许的普通 \(H\)-fixed target：这里 \(H=1\)，而 \(y_2\) 自身在 \(G\) 中有非平凡 stabilizer \(\langle\tau_b\rangle\)。若额外要求 \(G_{y_i}=H\)、target orbit map injective，或加入更强的 source-target type 条件，则那是一个严格更强的新命题；本反例只裁决当前所述的 actual Boolean carrier 命题。
