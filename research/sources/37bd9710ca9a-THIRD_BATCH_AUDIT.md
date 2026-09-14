# 第三批父会话验收

## PairPaths：两条联合搬运正引理已独立通过

读取 `pair-paths-formal/PairPaths.lean`，固定 SHA256：
`b46835b75bc7a307d0173d48461e12110d5310d982398a58be44e0f924909c32`。
父会话用匹配 Lean 4.28.0 重新生成 olean，然后独立 `leanchecker --verbose PairPaths`，两步 exit 0；分别见 `parent-compile.log`、`parent-checker.log`。两个端点公理锥均为标准三项。

真实共同前提：所有零行的源大小为 k，k>0，k≠n−k。
- `exact_fpf_A` 额外要求：每个大小 k 的 X 都满足 t(X)≠X。
- `exact_fpf_B` 额外要求：每个大小 k 的 X 都满足 t(X)≠t(Xᶜ)。

代码分别定义实际优先分支 pathA/pathB、全域 liftPair、自然 decoder，然后经 `commonPunctureTransform` 得到实际 hA/hB。两个结论都是 `Sym h=Sym t ∧ FixedPointFree h`。不宣称两个附加条件必有一个满足，不覆盖中秩，也不是 unrestricted Q2fpf。

## singleton 层：完整纸面结果与已验证计数核心

独立审读 `singleton-full-layer.md`：轨道前缀并集的计数证明成立；singleton 源轨道数等于 ground 轨道数，至少一个零轨道使旧非零输出基数少占一个位置。

父会话找到更直接的形式化路线并完成 `FreshCardinality.lean`：对于任意有限类型 α 和 c:α→ℕ，若 c 有零值，则存在 d>0，使

```
|{i : c(i)<d}|=d，且 ∀i,c(i)≠d。
```

证明选取基数最大的集合 S，要求每个 i∈S 满足 c(i)<|S|。零点给出可行单点集合；插入任意满足 c(i)≤|S| 的外部点会与最大性矛盾。因此 d=|S| 从整个 c 的像中缺失，且 S 恰为严格下水平集。关键计数全部在 Lean 内证明，未运行实例扫描。

对 c(i)=|t({i})|，该下水平集是非空 G-不变标记；其输出基数不与任何原 singleton 输出碰撞。仅替换 singleton 零行后，可通过“singleton 源且新输出基数为 d”恢复零行。它不要求其他层避开 d。

`FreshCardinality.lean` 重编译和独立 leanchecker 均 exit 0，公理锥标准三项。完整 singleton/co-singleton 修复代码已交下一批 Copilot worker；此处不把计数引理冒充完整修复端点。

## 三 patch 与端点包络

独立审读 `three-patch-meet-audit.md`：零、一、源补集三种 loop 替换在端点正规化后均 FPF，任意两张的 Sym 交为 G。极大真子群情况下至少两张 exact。三严格上群两两交于 G 的障碍确实可出现，不能当作一般不可能。

父会话在 `CoatomDirectFPF.lean` 增加并验证 `fpfRepresentable_of_endpoint_weakCover`：令 g 为原 f 的端点正规化，E 为 g(0)、g(1) 的共同稳定子；若 Sym f 在 E 中是弱覆盖（相等，或其间无严格中间子群），则实际构造 FPF witness。两个 patch 的对称群上界 E 由其保留端点值直接证明，不是调用者提供的 cutsToG 字段。编译及 leanchecker exit 0，公理锥标准三项。

仍然保留并明示该结构性前提；未证明任意可表示群能选择这样的端点包络。

## 方法与整合边界

对 PairPaths、FreshCardinality、CoatomDirectFPF 运行剔除注释的源码盘点：axiom/opaque/sorry/admit/native_decide/fin_cases/interval_cases 均为零。结合实际证明正文、公理锥和重放验收，不以扫描单独代替证明验证。

本轮工件仍在 production 外。没有改写 QCert 主链；一般 `q2fpf_theorem` 仍未去除外部边界。下一批 `deleg_37126e93` 已实际派出：singleton 双层形式化、rank-two 全层问题、端点包络结构研究。
