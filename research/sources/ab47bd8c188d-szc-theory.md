# SZC 的严格 Boolean 反例：八点仿射超平面三种补值全坏

## 结论与验证级别

**单零 source-orbit 完成猜想 SZC 为假。**

下面给出同一实际 Boolean 载体上的总映射
\[
 t:\mathcal P(\Omega)\longrightarrow\mathcal P(\Omega),
 \qquad \Omega=\mathbf F_2^3,
\]
其字面对称群恰为非平凡平移群 \(G\cong C_2^3\)。它只有一个零 source-orbit \(O=G\cdot A\)。全部合法非零补值恰为 \(A,A^c,\Omega\)，而三种补值均产生一个显式的额外 ground permutation。

这是完整纸面反证，不是假设 exactness 的接口，不依赖数值搜索，也不只是抽象商作用。以下证明直接控制整个 \(S_\Omega\)，并为每个补值给出整个 \(\mathcal P(\Omega)\) 上的新增等变性。未声称 Lean 形式化。仅用一次无文件的精确符号代换核对所列三个线性对合；未枚举 ground points、Boolean 子集、群元素或映射，没有运行扫描、SAT、GAP 或数值实验，没有修改或 build 生产仓库。

**该反例只否定“唯一零轨道补非零、其余所有行冻结”的 SZC，不否定原 Q2fpf。**

## 1. 载体、作用与总映射

以 \((u,v,w)\) 表示 \(\Omega=\mathbf F_2^3\) 的点，令
\[
 x(u,v,w)=u,\qquad y(u,v,w)=v,\qquad z(u,v,w)=w.
\]
对非零线性形式 \(\ell\) 和 \(\varepsilon\in\mathbf F_2\)，记
\[
 H_\ell^\varepsilon=\{q\in\Omega:\ell(q)=\varepsilon\}.
\]
采用直接像作用 \(S^\sigma=\sigma[S]\)，并定义
\[
 \operatorname{Sym}(t)=\{\sigma\in S_\Omega:
 t(S^\sigma)=t(S)^\sigma\text{ 对所有 }S\subseteq\Omega\}.
\]

七个非零线性方向分为
\[
 P_0=\{x\},\qquad
 P_I=\{y,z\},\qquad
 P_C=\{x+y,y+z\},\qquad
 P_T=\{x+z,x+y+z\}.
\]
定义 **所有** Boolean 行的输出：
\[
 t(S)=
 \begin{cases}
 \varnothing,&S=H_x^\varepsilon\text{，某个 }\varepsilon;\\
 S,&S=H_\ell^\varepsilon\text{，}\ell\in P_I;\\
 \Omega\setminus S,&S=H_\ell^\varepsilon\text{，}\ell\in P_C;\\
 \Omega,&\text{其余所有 }S.
 \end{cases} \tag{1}
\]
不同非零线性方向的超平面不能相等，因此分支无冲突。最后一支包括 \(P_T\) 方向的超平面、全部非超平面、\(\varnothing\) 和 \(\Omega\)。特别地
\[
 t(\varnothing)=t(\Omega)=\Omega.
\]

令
\[
 G=\{\tau_a:q\mapsto q+a\mid a\in\mathbf F_2^3\}.
\]
这是同一八点载体上的非平凡正则平移群，不是另换表示后的群。

## 2. 原映射的完整 exactness：\(\operatorname{Sym}(t)=G\)

### 2.1 平移都是对称

对每个平移有
\[
 \tau_a(H_\ell^\varepsilon)=H_\ell^{\varepsilon+\ell(a)}.
\]
它保持方向、保持超平面性，也交换补集并固定 \(\varnothing,\Omega\)。因而保持 (1) 的每个分支及输出规则，所以
\[
 G\leq\operatorname{Sym}(t).
\]

### 2.2 任意 ground symmetry 都只能是平移

取任意 \(\pi\in\operatorname{Sym}(t)\)，**不预先假设它是仿射置换**。

零纤维是
\[
 \mathcal Z=\{H_x^0,H_x^1\}.
\]
所以 \(\pi\) 保持这个二分割；等价地，存在 \(a\in\mathbf F_2\) 使
\[
 x\circ\pi=x+a. \tag{2}
\]

在大小为四的子集层上，满足 \(t(S)=S\) 的行恰为
\[
 \mathcal I=\{H_y^0,H_y^1,H_z^0,H_z^1\}.
\]
这一性质由 \(\pi\) 保持。\(\mathcal I\) 中的补集配对恰为两个方向各自的两条平面；ground permutations 保持补集。因此 \(\pi\) 或保持 \(y,z\) 两个方向，或交换它们。存在 \(b,c\in\mathbf F_2\)，使
\[
 (y\circ\pi,z\circ\pi)
 = (y+b,z+c)
 \quad\text{或}\quad
 (z+b,y+c). \tag{3}
\]
这已经从完整 Boolean 图的可识别行证明 \(\pi\) 是仿射置换，其线性部分至多交换 \(y,z\)。

同样，在大小为四的子集层上，满足 \(t(S)=S^c\) 的行恰为
\[
 \mathcal C=\{H_{x+y}^0,H_{x+y}^1,H_{y+z}^0,H_{y+z}^1\}.
\]
故 \(\pi\) 必须保持这个族。如果 (3) 的交换情形成立，则
\[
 (x+y)\circ\pi=x+z+a+b.
\]
于是 \(\pi^{-1}(H_{x+y}^0)\) 是方向 \(x+z\) 的平面，不在 \(\mathcal C\)，矛盾。

只能有 (3) 的不交换情形，连同 (2) 得
\[
 \pi(u,v,w)=(u+a,v+b,w+c).
\]
因此 \(\pi\in G\)，完成
\[
 \boxed{\operatorname{Sym}(t)=G.} \tag{4}
\]

此论证没有遗漏非仿射环境置换：仿射性由 (2)–(3) 推出，而非作为前件。

## 3. 唯一零轨道及全部合法补值

取
\[
 A=H_x^0,\qquad A^c=H_x^1.
\]
平移群交换这两个平面，所以
\[
 O=G\cdot A=\{A,A^c\}=t^{-1}(\varnothing).
\]

集合稳定子为
\[
 G_A=\{\tau_a:x(a)=0\}.
\]
它在 ground set \(\Omega\) 上恰有两个轨道 \(A,A^c\)，并在每个轨道上传递：同一 \(x\)-值的两点之差位于 \(\ker x\)。所以一个子集被 \(G_A\) 固定，当且仅当它是这两个轨道的并。于是
\[
 \operatorname{Fix}_{\mathcal P(\Omega)}(G_A)
 =\{\varnothing,A,A^c,\Omega\}. \tag{5}
\]
全部合法非零补值因此 **恰好** 为
\[
 \boxed{B\in\{A,A^c,\Omega\}.} \tag{6}
\]

依 SZC 的定义在 \(O\) 上作等变补值，在 \(O\) 外完全保留 (1)。三种完成分别为：

- \(t_A(S)=S\)，当 \(S\in O\)；
- \(t_{A^c}(S)=S^c\)，当 \(S\in O\)；
- \(t_\Omega(S)=\Omega\)，当 \(S\in O\)。

这里第二项确实满足 \(t_{A^c}(A^c)=A\)：一个交换 \(A,A^c\) 的平移也交换输出。三者均为合法、总的、\(G\)-等变、处处非零的映射。

## 4. 每个合法补值的显式新增对称

定义三个实际 ground permutations：
\[
 \begin{aligned}
 \sigma_A(u,v,w)&=(w,v,u),\\
 \sigma_{A^c}(u,v,w)&=(u+v,v,w),\\
 \sigma_\Omega(u,v,w)&=(u+v+w,w,v).
 \end{aligned} \tag{7}
\]
它们都是非恒等线性对合，固定原点，故不在平移群 \(G\) 中。

因为它们是对合，超平面的直接像方向就是对线性形式的下表代换 \(\ell\mapsto\ell\circ\sigma\)：

| 方向 | \(\sigma_A\) | \(\sigma_{A^c}\) | \(\sigma_\Omega\) |
|---|---|---|---|
| \(x\) | \(z\) | \(x+y\) | \(x+y+z\) |
| \(y\) | \(y\) | \(y\) | \(z\) |
| \(z\) | \(x\) | \(z\) | \(y\) |
| \(x+y\) | \(y+z\) | \(x\) | \(x+y\) |
| \(y+z\) | \(x+y\) | \(y+z\) | \(y+z\) |
| \(x+z\) | \(x+z\) | \(x+y+z\) | \(x+z\) |
| \(x+y+z\) | \(x+y+z\) | \(x+z\) | \(x\) |

表的每项只是 \(\mathbf F_2\) 线性恒等式；例如第三列的
\((x+y)\circ\sigma_\Omega=(x+y+z)+z=x+y\)。

### 4.1 补 \(B=A\)

\(t_A\) 的超平面输出模式按方向分为
\[
 I:\{x,y,z\},\qquad
 C:\{x+y,y+z\},\qquad
 T:\{x+z,x+y+z\},
\]
其中 \(I(S)=S\)、\(C(S)=S^c\)、\(T(S)=\Omega\)。

\(\sigma_A\) 交换 \(x,z\)，并交换 \(x+y,y+z\)，保持三个模式类。因此它在超平面行上与 \(t_A\) 交换。它是可逆线性置换，保持超平面与非超平面两类；所有非超平面行输出 \(\Omega\)，也与它交换。所以
\[
 \sigma_A\in\operatorname{Sym}(t_A)\setminus G.
\]

### 4.2 补 \(B=A^c\)

\(t_{A^c}\) 的方向模式为
\[
 I:\{y,z\},\qquad
 C:\{x,x+y,y+z\},\qquad
 T:\{x+z,x+y+z\}.
\]
\(\sigma_{A^c}\) 交换 \(x,x+y\)，交换 \(x+z,x+y+z\)，保持其余所需方向，因此保持这三个模式类。对非超平面仍使用常值 \(\Omega\) 分支，得到
\[
 \sigma_{A^c}\in\operatorname{Sym}(t_{A^c})\setminus G.
\]

### 4.3 补 \(B=\Omega\)

\(t_\Omega\) 的方向模式为
\[
 I:\{y,z\},\qquad
 C:\{x+y,y+z\},\qquad
 T:\{x,x+z,x+y+z\}.
\]
\(\sigma_\Omega\) 交换 \(y,z\)，逐个固定 \(x+y,y+z\)，并交换 \(x,x+y+z\)、固定 \(x+z\)。故保持这三个模式类及所有非超平面行，得到
\[
 \sigma_\Omega\in\operatorname{Sym}(t_\Omega)\setminus G.
\]

结合 (6)，不存在任何合法非零 \(B\) 使 \(\operatorname{Sym}(t_B)=G\)。这就是 SZC 的完整反例。

## 5. 多个坏置换的合成为何不强迫矛盾

反例直接实现了问题所要求审查的“同一张原始非零表上的多坏置换兼容性”。三个坏置换均正规化平移群，并分别将原零方向 \(x\) 移到不同已有模式：
\[
 x\xrightarrow{\sigma_A}z\quad(I),\qquad
 x\xrightarrow{\sigma_{A^c}}x+y\quad(C),\qquad
 x\xrightarrow{\sigma_\Omega}x+y+z\quad(T).
\]
所以“每个坏严格上群至多钉住一个补值”仍然完全成立；三个不同的坏上群恰能分别钉住全部三个合法值。

更具体地，取原来的非零 source
\[
 S=H_z^0.
\]
有实际的路径
\[
 H_z^0\xrightarrow{\sigma_A}H_x^0=A
 \xrightarrow{\sigma_{A^c}}H_{x+y}^0.
\]
首尾都在 \(O\) 外，但中间行正好是被删除／补写的零行。令
\(\rho=\sigma_{A^c}\circ\sigma_A\)，则
\[
 t(S)=S,\qquad
 t(S^\rho)=(S^\rho)^c\ne S^\rho=t(S)^\rho.
\]
因此两个坏置换的合成确实在 **原来未修改的行之间** 制造了不等变性；这没有矛盾，因为它们分别是两个不同完成映射的对称，而不是同一个映射的对称。在中间 source \(A\)，前者需要输出 \(A\)，后者需要输出 \(A^c\)，不能把两份等变等式当成同一份输出数据直接拼接。

这给出具体障碍机制：首尾冻结并不足以保证合成传递约束；穿过零 source 的中间步骤可以切换输出模式。这里不是抽象“也许有 holonomy”，而是三条显式矩阵和一条显式 Boolean source 路径。

## 6. 与原 Q2fpf 的边界

本反例没有否定原 Q2fpf，也没有否定同一 \(G\) 存在别的 exact nowhere-zero witness。它证明的是：**这张 exact \(t\) 的全部其他行冻结时，单独补唯一零 orbit 不可能保持 exactness。**

因此可以作出的策略结论只有：一般局部冻结路线已被严格反驳；下一轮若仍从这类输入出发，必须允许修改某些原非零行、搬移 payload，或整体重选 witness。不能继续把 SZC 当作可望无条件成立的单轨道步骤，也不能给它增添前件后声称原 SZC 获证。

此外，本例的 \(G\) 是正则平移群，属于既有 regular 正向端点所覆盖的家族。这与本例完全相容：存在某个好的全局 witness，不蕴涵每张 exact witness 都能通过冻结其他行的单零补值改好。

## 7. 核验清单

- \(n>0\)：实际载体 \(\mathbf F_2^3\)。
- \(G\ne1\)：实际 ground translations，非平凡。
- \(t\) 总定义：式 (1) 覆盖整个幂集，包括两个端点。
- \(\operatorname{Sym}(t)=G\)：第 2 节从任意 \(S_\Omega\) 置换出发证明，无 affine-containment 前件。
- 唯一零轨道：第 3 节证明 \(t^{-1}(\varnothing)=\{A,A^c\}=G\cdot A\)。
- 全部合法非零值：第 3 节由 \(G_A\) 的实际两个 ground orbits 推出 (6)。
- 每一补值均坏：第 4 节给出实际坐标置换，并验证全体 Boolean 行。
- 多坏合成：第 5 节显式给出经零 source 的冻结行间冲突。
- 计算边界：只做三个已指定线性式的精确符号代换；没有搜索、扫描或数值实验。
- 工程边界：没有读写生产源码、没有 build；数学交付为本报告，并把反例方法记入当前 profile 的群作用审计技能参考。
