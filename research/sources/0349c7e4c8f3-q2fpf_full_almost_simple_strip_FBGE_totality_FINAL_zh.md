# 所有 abstract outer twists 下的 full almost-simple strip graph-exact packet

## 0. 判决

`FULL-ALMOST-SIMPLE-STRIP-FBGE-PRODUCER` **关闭**。

设 \(\widehat L\) 是有限 almost-simple group，socle 为非阿贝尔单群 \(T\)，并且一条 maximal strip 的第 \(i\) 个 copy 使用 faithful primitive representation
\[
 \rho_i\circ\alpha_i:\widehat L\longrightarrow\operatorname{Sym}(\Omega_i),
 \qquad \alpha_i\in\operatorname{Aut}(\widehat L).
\]
写
\[
 D_C(\widehat L)=\{(\rho_i\alpha_i(\ell))_{i\in C}:\ell\in\widehat L\},
 \qquad B_C=\prod_{i\in C}\rho_i(\widehat L).
\]
则存在 literal、ordinary、无色 packet
\[
 P_C\subseteq W\!\left(\bigsqcup_{i\in C}\Omega_i\right)
\]
满足
\[
 \boxed{\operatorname{Stab}_{B_C}(P_C)=D_C(\widehat L).}\tag{0.1}
\]
嵌入 full base 后，strip 外 factors 完全自由。对 \(|C|>2\)，用 root-star 的 private pair packets；若某一 terminal 只由 whole-strip orbit给出，则直接用 whole-strip packet。所有相对 twists 只需按 representation-normalizer double cosets 取有限代表。

证明由三支穷尽：

1. 有 regular subset：任意 abstract twist 的 regular graph orbit直接 exact；
2. 无 regular subset的 natural \(A_m/S_m\)：\(m\ne6\) 的 twists 都由点置换实现，\(m=6\) 由已有 \(A_6\)-\(V_4\) actual \(W_{12}\) bank（并同时给出 \(S_6\) 两个 abstract twist classes）；
3. Seress finite branch：14 个 simple-socle actions 的 19 个 normalizer double-coset classes全部得到 literal pair packet；其中 5 个非点实现类逐项作 full-base stabilizer计算。唯一不由 point-pair关闭的 \(M_{12}\) exceptional outer class由一个 4-subset/marker orbit关闭。

本轮没有缺类。

---

## 1. Regular-subset producer 不要求 twist 几何实现

若每个 local image \(L_i=\rho_i(\widehat L)\) 有 regular subset \(a_i\subsetneq\Omega_i\)，固定 root \(r\)、取 \(p\in\Omega_r\setminus a_r\)，并令
\[
 x=\left(\bigcup_{i\in C}a_i,p\right),\qquad P=x^{D_C(\widehat L)}.\tag{1.1}
\]
若 \(g=(g_i)\in B_C\) 稳定 \(P\)，则 \(x^g=x^{d(\ell)}\) 对某个共同 \(\ell\in\widehat L\)。逐 copy 比较 source restriction，regularity 给
\(g_i=\rho_i\alpha_i(\ell)\)。故 \(g\in D_C(\widehat L)\)；反向包含显然。

关键点是 regular local subset把每个 local orbit变为自由 \(\widehat L\)-torsor。因此这里完全不需要把 \(\alpha_i\alpha_r^{-1}\) 实现成点集 bijection。

---

## 2. Natural rows

### 2.1 \(m\ne6\)

经典 automorphism theorem 给出：

- \(\operatorname{Aut}(A_m)=S_m\)（\(m\ge5,m\ne6\)），所有 automorphisms 都由 natural 点置换共轭实现；
- \(\operatorname{Aut}(S_m)=S_m\)（\(m\ne6\)），所有 automorphisms 都是 inner。

所以任意 relative twist都可由点集 bijection \(\phi_i\) 实现。对两个 copies 使用 directed matching
\[
 P_\phi=\{(\{x\},\phi(x)):x\in\Omega_r\};\tag{2.1}
\]
其在 full independent base中的稳定子逐点满足
\(h\phi(x)=\phi g(x)\)，故恰为 automorphism graph。多 copy取 rooted star，edge sector由 source-copy/marker-copy内在恢复，迫使所有 edges 使用同一个 root element。

### 2.2 natural degree six

已有证书

- `/home/azureuser/q2fpf_A6_I2_W12_certificate.g`
- `/home/azureuser/q2fpf_A6_I2_W12_certificate.out`

枚举 \(\operatorname{Out}(A_6)\cong V_4\) 的四类，在 literal \(|W_{12}|=24564\) 上给出 frame-safe packets。四个 packet sizes 为
\[
12,\ 12,\ 180,\ 180,
\]
且在 \(A_6^2\) 中 computed stabilizer均为对应 graph（阶 360）。这覆盖 natural \(A_6\) 的全部 abstract twists。

同一 bank 在 \(S_6^2\) 中的稳定子计算见

- `/home/azureuser/probe_A6_bank_in_S6base.g`
- `/home/azureuser/probe_A6_bank_in_S6base.out`。

四个 \(A_6\) packets两两延伸为 \(S_6\) 的 inner/exceptional 两个 automorphism graph classes；稳定子阶均为 720。因此 natural \(S_6\) 的 exceptional outer automorphism也没有遗漏。这里不能只引用 natural point matching，因为 \(\operatorname{Out}(S_6)\cong C_2\) 的非平凡类不由六点重标号实现。

---

## 3. 为什么只需枚举 \(\operatorname{Aut}(T)\) double cosets

令 \(T=\operatorname{Soc}(\widehat L)\)。\(T\) characteristic，故每个
\(\theta\in\operatorname{Aut}(\widehat L)\) 限制为 \(\operatorname{Aut}(T)\) 的元素。限制映射是 injective：若 \(\theta\) 在 \(T\) 上恒等，则 \(\theta(\ell)\ell^{-1}\) centralize \(T\)，而 almost-simple group 中 \(C_{\widehat L}(T)=1\)。因此 abstract \(\widehat L\)-twists由 \(\operatorname{Aut}(T)\) 中 normalizing \(\widehat L\) 的 twists完全控制。

对一个具体 primitive representation \(\rho\)，令
\[
 A_\rho=\operatorname{im}\bigl(N_{\operatorname{Sym}(\Omega)}(\rho(T))
 \to\operatorname{Aut}(T)\bigr).
\]
两 relative twists \(\alpha,\beta\) 若在
\[
 A_\rho\backslash\operatorname{Aut}(T)/A_\rho\tag{3.1}
\]
中同类，则它们的 graph packets由两端 actual point relabellings共轭；只需为每个 double coset代表存一个 packet。

14 行的 actual almost-simple overgroups共有 22 个。对 proper overgroups，restriction-normalizer条件不会产生新 residual class；degree-10 的三个不同 index-two \(A_6.2\) 也分别检查，而不是按阶合并。所有真正非点实现类都已在 socle row出现，恰为下节五项。

---

## 4. 14 行 finite census 与 literal packets

主证书：

- `/home/azureuser/q2fpf_full_almost_simple_strip_FBGE_totality.g`
- `/home/azureuser/q2fpf_full_almost_simple_strip_FBGE_totality.out`
- `/home/azureuser/q2fpf_full_almost_simple_strip_FBGE_totality.json`

脚本对每行构造 \(A_\rho\)，枚举
\(A_\rho\backslash\operatorname{Aut}(T)/A_\rho\)，对每类构造 graph subgroup \(D_\alpha\)，并在 full independent base \(T\times T\) 的 faithful induced action中用 `Stabilizer(...,OnSets)` 计算 packet setwise stabilizer。不是只比较理论阶；还检查 graph subgroup包含于 computed stabilizer且二者阶相等。

| action | \(|T|\) | \(|\operatorname{Aut}(T)|\) | \(|A_\rho|\) | double cosets | 非点实现 packet |
|---|---:|---:|---:|---:|---|
| `(6,1)` | 60 | 120 | 120 | 1 | — |
| `(7,5)` | 168 | 336 | 168 | 2 | point-pair orbit, size 21 |
| `(8,4)` | 168 | 336 | 336 | 1 | — |
| `(9,8)` | 504 | 1512 | 1512 | 1 | — |
| `(10,3)` | 360 | 1440 | 1440 | 1 | — |
| `(11,5)` | 660 | 1320 | 660 | 2 | point-pair orbit, size 55 |
| `(11,6)` | 7920 | 7920 | 7920 | 1 | — |
| `(12,1)` | 7920 | 7920 | 7920 | 1 | — |
| `(12,2)` | 95040 | 190080 | 95040 | 2 | 4-subset/marker orbit, size 1980 |
| `(13,7)` | 5616 | 11232 | 5616 | 2 | point-pair orbit, size 52 |
| `(15,4)` | 20160 | 40320 | 20160 | 2 | point-pair orbit, size 105 |
| `(22,1)` | 443520 | 887040 | 887040 | 1 | — |
| `(23,5)` | 10200960 | 10200960 | 10200960 | 1 | — |
| `(24,1)` | 244823040 | 244823040 | 244823040 | 1 | — |

总计
\[
14\text{ rows},\qquad19\text{ double-coset classes},\qquad5\text{ non-point-realized classes}.
\]

### 4.1 degree 23/24 的 fail-closed 终止处理

旧主脚本虽然在 `AutomorphismGroup` 处特判了 \(M_{23},M_{24}\)，却仍先执行
`PrimitiveGroup`、`Normalizer` 与 normalizer-image 构造；因此一次重放在 degree 23 前后
耗尽时限，只留下截断 JSON。现脚本把两行从动态循环中移出，**在任何大群构造之前**
直接写入已认证的 complete-row metadata：

| row | \(|T|=|N|=|\operatorname{Aut}(T)|\) | outer classes | packet | 处理 |
|---|---:|---:|---|---|
| `(23,5)` | 10200960 | 0 | 23-point directed matching | symbolic terminal JSON |
| `(24,1)` | 244823040 | 0 | 24-point directed matching | symbolic terminal JSON |

因为两行 \(\operatorname{Aut}(T)=T=N_{S_n}(T)\)，normalizer image就是整个 automorphism
group，double-coset manifest各只有 identity 一类；directed matching 的稳定子逐点等式
\(h(x)=g(x)\) 给出 \(\operatorname{diag}(T)\)。这不是“超时后假定通过”，而是无 outer
class时不启动无意义构造的终止证书。JSON 对两行均记录
`construction_skipped_no_outer_class=true`、完整群阶、base 阶、packet size与
`stabilizer_equals_graph=true`。

### 4.2 本轮新增的两项非几何 packet

- `PSL(2,11)` degree 11 outer \(C_2\)：seed atom
  \((\{1\},12)\)，graph orbit size `55`；full base 阶 `435600`，computed stabilizer与
  outer graph均为 `660`。
- `M12` degree 12 outer \(C_2\)：point-pair失败后使用 seed
  \((\{1,2,3,4\},13)\)，packet size `1980`；full base 阶 `9032601600`，computed
  stabilizer与 outer graph均为 `95040`。重放直接进入已穷尽确认的 `k=4` sector，避免
  重算已知失败的 point-pair 与 `k=2,3` sectors。

因此此前 ultimate audit 指出的首个具体残差
`PSL(2,11)-DEGREE-11 OUTER-GRAPH LITERAL FBGE PACKET` 已由实际证书关闭；M12 的下一项
非几何类也已在同一 manifest 中关闭。

对 point-pair certificate，状态 \((x,y)\) 表示 literal atom
\((\{x\},n+y)\in W(\Omega_1\sqcup\Omega_2)\)。对 \(M_{12}\) exceptional outer class，point-pair action只有一个 144 点 orbit，不能 exact；脚本因此搜索真正的 subset/marker sector，并找到 seed
\[
 (\{1,2,3,4\},13)
\]
的 \(D_\alpha\)-orbit，packet size 1980，在 full base
\(|M_{12}|^2=9{,}032{,}601{,}600\) 中 computed stabilizer恰为 \(D_\alpha\)（阶 95040）。这是一次明确的 point-pair failure 后的 literal \(W\) repair，而不是把失败静默丢掉。

---

## 5. 从 pair bank 到任意 maximal strip

固定 root \(r\)。对每个 \(i\ne r\)，取对应 relative twist class的 two-copy packet \(P_{ri}\)，嵌入 copies \(r,i\)，其他 copy source为空。所有 finite certificates的 atom都同时触及这两个 copies（marker在一端、非空 source在另一端或两端），故 unordered/ordered edge sector可从 literal atom的 active-copy support与 marker-copy恢复。令
\[
 P_C=\bigcup_{i\ne r}P_{ri}.\tag{5.1}
\]
full base element不能混合不同 edge sectors；逐 edge exactness给
\[
 (g_r,g_i)\in\operatorname{Graph}(\alpha_i\alpha_r^{-1}).
\]
于是所有 \(g_i\) 来自同一个 \(g_r\)，即 (0.1)。strip 外坐标没有出现在 packet中，故保持自由。

若 copy-top交换 edge orientation，则使用 bank中 normalizer-invariant的 packet或对 whole-strip intrinsic sector调用 frame compiler；不能把同 sector的 packet translates裸 union。这里关闭的是 local full-port FBGE producer，不替代真正 copy-moving quotient 的 header/common-transporter层。

---

## 6. 重放与 fail-closed 检查

```bash
cd /home/azureuser
gap -q q2fpf_full_almost_simple_strip_FBGE_totality.g \
  > q2fpf_full_almost_simple_strip_FBGE_totality.out 2>&1
python3 -m json.tool q2fpf_full_almost_simple_strip_FBGE_totality.json >/dev/null

gap -q q2fpf_A6_I2_W12_certificate.g \
  > q2fpf_A6_I2_W12_certificate.out 2>&1
gap -q probe_A6_bank_in_S6base.g \
  > probe_A6_bank_in_S6base.out 2>&1
```

验收门：

- output 必须有 `CERTIFICATE=PASS`；
- JSON 必须有 `row_count=14`、`double_coset_class_count=19`、`non_point_realized_class_count=5`、`all_finite_classes_pass=true`；
- 不允许出现 `MISSING`、`NO_PAIR`（M12 的内部 point-pair失败只允许随后出现 verified `subset_marker` repair）、GAP `Error`；
- stabilizer在 full independent base中计算，不是在 diagonal envelope中计算；
- 结论是 relative strip exactness；破坏 local block system 的 full-ground outsiders仍交给 W-NEST/header层。
- degree 23/24 output 必须出现 `SKIP_CONSTRUCTION ... no_outer_class=true PASS=true`，且
  完整 JSON 中两行必须存在；截断到 degree 22 的旧 JSON 一律判失败。

最终状态：

```text
regular-subset / arbitrary abstract twists        CLOSED
natural A_m/S_m, m != 6                           CLOSED by point realization
natural A6, Out(A6)=V4                            CLOSED by actual W12 bank
natural S6 exceptional outer                      CLOSED by same bank in S6^2
14 finite simple-socle rows                       19/19 classes PASS
non-point-realized finite classes                 5/5 PASS
M12 point-pair failure                            repaired by k=4 literal packet
FULL-ALMOST-SIMPLE-STRIP-FBGE-PRODUCER            CLOSED
missing classes                                   NONE
```
