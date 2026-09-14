# 极大真子群的直接 FPF 定理

文件：`/home/azureuser/q2fpf-next/CoatomDirectFPF.lean`。

## 已核验的真实定理

```
fpfRepresentable_of_isCoatom {n : ℕ} [NeZero n]
  {G : Subgroup (Equiv.Perm (Fin n))}
  (hG : IsCoatom G) (hRep : Representable G) : FPFRepresentable G
```

`IsCoatom G` 是 Mathlib 的极大真子群条件：G≠⊤，且 G≤H 时 H=G 或 H=⊤。不是 primitive 条件，也不是需要提供 FPF witness 的结构。

在完整同载体上成立。没有外部分类型假设，没有 regular/marker/recoverability 前件；原可表示性 hRep 是主问题本来的合法输入。

## 证明

从原 witness f 出发，先调用现有 endpointSwapNormalize，仅修复两个端点上的不动点，精确保持 Sym(f)。记结果 g。

将 g 的全部剩余不动点分别改为常值零、常值一，得到 h₀、h₁。端点已处理，故这两张实际 Boolean total map 都无不动点。

关键全域恒等式是：

```
h₀(A)=h₁(A)  ↔  g(A)≠A.
```

任意同时保持 h₀ 与 h₁ 的 ground permutation 保持这个可见的相等谓词，因而保持 g 的不动点集合。在该集合上 g 是 identity，在外面 g=h₀。因此它也保持 g。反向包含由两种修补的自然性得到：

```
Sym h₀ ⊓ Sym h₁ = Sym g = G.
```

如果 G 是极大真子群，则 Sym h₀ 只有 G 或 ⊤ 两种可能。前者直接完成；后者结合交等式强制 Sym h₁=G。因此有一个具体 h 是所需 FPF witness。

## 相对端点包络的推广

同文件的 `fpfRepresentable_of_endpoint_weakCover` 只要求 `Sym f` 到实际端点包络的区间为弱覆盖：令 g 为 f 的端点正规化，E 为 g(0)、g(1) 的共同稳定子，要求 G=E 或 G<E 且无严格中间子群。由于两个 patch 保留 g 的端点值，它们的对称群都包含于 E；同一个交论证给出实际 FPF witness。这不要求 G 在整个 S_n 中极大，但也没有证明任意 G 都能满足该前提。

## 已核验与边界

父会话自己编写证明，实际编译 exit 0；匹配 Lean 4.28.0 的独立 `leanchecker --verbose CoatomDirectFPF` exit 0，日志 `replaying CoatomDirectFPF`。三条公开结论的公理锥均为 `[propext, Classical.choice, Quot.sound]`。源码无状态/群枚举，证明只用函数等式、布尔分支与格关系。日志 `coatom-compile.log`、`coatom-checker.log`。

构造的双映射交定理 `exists_two_fpf_meet` 对所有 n>0 的 Representable G 成立，不要求极大性；但是**两个 FPF 对称群的交等于 G，不等于单个 FPF witness 已存在**。极大性正是这里新增并完全支付的结构性终结步骤。

当前属于独立研究叶模块，未接入 production facade、未改 QCert 主链。任意 G 的一般结论仍未解决。
