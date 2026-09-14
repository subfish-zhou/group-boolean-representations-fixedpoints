# R1282：QCert 分类路线账本（互斥、量词正确版）

**任务。** 重整 `KActExact` 群的 QCert 路由，把 regular cyclic、regular DRR、relation group、primitive regular-set exception、tensor/intransitive assembly 放进一张不重叠的路线表；同时核算把 regular cyclic 内部化以后，外部 `QCertRecoverabilityHypothesis` 的边界究竟缩小多少。

**冻结结论。** 可立即内部化的是 canonical regular cyclic action
\[
C_n=\langle\operatorname{finRotate}(n)\rangle\le S_n,\qquad n\ge3,
\]
因为 `FiniteCerts/RegularCyclic.lean` 已经无枚举地证明
`regularCyclic_recoverable (h3 : 3 ≤ n)`。这会从外部 QCert 量词域中删去一个**无穷 canonical action family**。但它不会自动删去任意同构副本，甚至不会自动删去同底集共轭副本；后者仍需 `RecoverableActiveBaseSelection` 的 same-carrier conjugacy transport。

有限扫描只作路线校准：它们说明低次数 representative 落在哪些叶子，不证明一般群都被这五类的现有 producer 消费。尤其，degree-9 账本只扫描 34 个传递 representative，不包括另外 520 个非传递 subgroup classes。

---

## 1. 当前形式接口与真正外部边界

当前 `QCert.lean` 的公开 theorem 形状是

```lean
FPFActiveQCert
  (hQCert : QCertRecoverabilityHypothesis)
  (G : Subgroup (Equiv.Perm (Fin n)))
  (hG_nontrivial : G ≠ ⊥) :
  KActExact G → RecoverableActiveBaseSelection G
```

其中

```lean
QCertRecoverabilityHypothesis :=
  ∀ {n} [NeZero n] (G ≤ Sym(Fin n)),
    G ≠ ⊥ → KActExact G →
    ¬ KnownFiniteRecoverabilityCase G →
    RecoverableActiveBaseSelection G
```

`KnownFiniteRecoverabilityCase` 是 **14 个 exact canonical model**：

- regular cyclic：`C4,C5,C6,C7`；
- regular noncyclic：`C2^3,C2^4,C3^2,Q8,V4`；
- 其它小 action：`D4,D5,D6,S3,S4`。

这里的 predicate 不覆盖共轭或仅抽象同构的 action。故“有限证书有 14 行”不能改写成“这 14 个抽象群的所有作用均已内部化”。

现有 `QCertBranch` 的五个 constructor 是**证书类型**（`relationDomain/homPair/regularDRR/finiteStab/tensorDiagonal`），不是下文的五个互斥群论分类类。一个 regular cyclic witness 的 Lean 证书类型实际上是 `HomPairCert`；不要据此把群论路线重新算作 `homPair` 第六类。

---

## 2. 互斥路线：判定顺序就是定义的一部分

令 `Ω=Fin n`，`G≤Sym(Ω)`，并冻结前件

\[
n>0,\qquad G\ne1,\qquad KActExact(G).
\tag{2.1}
\]

采用下列**首次命中（first-match）**顺序。每一行都显式否定前面各行，所以不会重复计数。

| 叶子 | 精确量词谓词（均在 (2.1) 下） | 正确 producer / consumer | 当前一般状态 |
|---|---|---|---|
| **RC — regular cyclic** | `Transitive(G,Ω) ∧ Regular(G,Ω) ∧ Cyclic(G)` | 先用 actual regular action 的 basepoint chart 把作用同底集共轭到 `regularCyclic n`，再用 `regularCyclic_recoverable`，最后 transport 回来 | **canonical action 已 Lean CLOSED；任意 actual regular-cyclic action 缺 same-carrier transport/normal-form producer** |
| **RD — regular DRR** | `Transitive ∧ Regular ∧ ¬Cyclic` | Babai DRR：非例外 regular group给 Cayley DRR→`HomPairCert`；五个 DRR 例外走 finite certificate bank | **分类/DRR 产生器仍在外部；已具若干 canonical finite endpoints** |
| **REL — relation group** | `Transitive ∧ ¬Regular ∧ RelationGroup(G,Ω)` | relation `D⊆P(Ω)` → complement-domain `RelationDomainCert` → recoverable；等价地用已审计的 relation-to-FPF direct compiler（若最终只需 FPF） | **consumer 已内部；一般 relation witness/classifier producer在文献边界** |
| **PRE — primitive regular-set exception** | `Transitive ∧ ¬Regular ∧ ¬RelationGroup ∧ Primitive` | DVS literal primitive exception classifier；在 `KActExact` 前件下，3 个 `EndCl`-negative action被矛盾排除，剩余 positive literal rows需 same-carrier exact label endpoint | **typed exhaustive producer与若干 actual-action adapters仍缺；不能用有限 scan 代替** |
| **ASM — tensor / imprimitive / intransitive assembly** | `¬Transitive`，或 `Transitive ∧ ¬Regular ∧ ¬RelationGroup ∧ ¬Primitive` | ground-orbit/block-system 分解，component certificates，tensor/diagonal/subdirect glue，最后 no-splicing 与 ambient seal | **`TensorDiagonalAssemblyCert → recoverable` 只是 unwrap；一般 assembly producer仍是外部边界** |

### 2.1 为什么这张表在逻辑上互斥且穷尽

对任意 `G`，先按 `Transitive/¬Transitive` 分裂；传递时按 `Regular/¬Regular`；regular 时按 `Cyclic/¬Cyclic`；非 regular 时按 `RelationGroup/¬RelationGroup`；最后按 `Primitive/¬Primitive`。这是经典逻辑上的穷尽 partition。

但是，**partition 穷尽不等于 producer 穷尽**。当前尚没有一个 Lean theorem 同时证明：

```text
任意 actual G satisfying (2.1)
  => RC canonical chart
   ∨ RD DRR/finite-exception package
   ∨ REL literal relation witness
   ∨ PRE typed DVS row + same-carrier adapter
   ∨ ASM fully assembled tensor/intransitive certificate.
```

最早缺口就是这条 actual-action classifier/assembler implication。`QCertRecoverabilityHypothesis` 当前正诚实地承载它；不得把下面有限表的 `PASS` 冒充该 implication。

### 2.2 PRE 行内的正确子分割

DVS primitive non-relation 十个 literal actions先受上表 first-match 规则过滤：regular `C5@5` 已归 RC，不在 PRE 重复出现。余下九项中：

- `PGL(2,5)@6`、`PSL(2,8)@9`、`PGL(2,9)@10` 有严格 `EndCl` outsider，故推出 `¬KActExact`；在 (2.1) 下是**负 terminal**；
- `AGL(1,5)@5`、`AGL(1,8)@8`、`AΓL(1,8)@8`、`PΓL(2,8)@9`、`AGL(1,9)@9`、`ASL(2,3)@9` 是六个 positive source-sensitive endpoint。

这不是说六项全已在当前主树中具备 actual-action Lean adapter。canonical endpoint、同底集共轭 producer与 transport theorem必须逐层区分。

### 2.3 RD 行内的 Babai 例外

regular noncyclic 不应再拆成与 RD 并列、从而重叠的“finite exception”大类。它在 RD 内部按

```text
DRR exists
∨ literal action is one of Q8, C2^2, C2^3, C2^4, C3^2
```

分流。五例外只否定普通 DRR producer，不否定 QCert recoverability；现有 finite certs正是其专门 endpoint。这里同样需要 actual regular action到 canonical model的同底集识别，不能只比较群阶或抽象同构。

---

## 3. finite certificate ledger 的无重叠归档

按 §2 first-match 归档当前 14 个 exact constructors：

| 路线 | exact constructors | 数量 | 备注 |
|---|---|---:|---|
| RC | `C4,C5,C6,C7` | 4 | generic `RegularCyclic` 已覆盖同一数学 family；但逐个 subgroup equality bridge尚应显式证明 |
| RD | `C2^3,C2^4,C3^2,Q8,V4` | 5 | regular action的 Babai-exception bank |
| REL | `D4,D5,D6,S3,S4` | 5 | 当前文件给的是 direct `HomPairCert`；归为 REL 需要相应 literal relation witness，故在代码层仍应保留“finite endpoint”，不要伪称已经走 `RelationDomainCert` |
| PRE | 无 | 0 | finite aggregate 当前没有把 DVS positive rows作为 typed classifier constructors接入 |
| ASM | 无 | 0 | `TensorDiagonalAssemblyCert` 没有具体 constructor被此 aggregate列出 |
| **合计** |  | **14** | exact models，不是 abstract action classes |

最后五行的“REL”是群论推荐路线，而不是对现有 Lean 证书类型的改名。若不另证 relation witness，则它们在实现账本中应标成 `FINITE-ENDPOINT / relation-route expected`。

---

## 4. 低次数 scan 只作校准

### 4.1 degree 7–8 transitive ledger

`r1195_transitive_n7_n8_recoverability.json` 完整调度 `7T1..7T7` 与 `8T1..8T50`：57 行全部完成，49 行 `KActExact`，49 行均找到 recoverable witness。

对 proper `KActExact` 行：

- degree 7：5 行，其中 regular 只有 `7T1=C7`，归 RC；
- degree 8：42 行，其中 5 个 regular actions为
  `C8, C4×C2, C2^3, D8, Q8`；`C8` 归 RC，其余四项归 RD；
- 因而 degree 7–8 proper `KActExact` 共 47 行，RC 命中 2 行，即 `2/47 ≈ 4.255%`。

其余行即使 scan 找到单-label witness，也不能仅凭这点决定其**一般理论 producer**属于 REL、PRE 还是 ASM；必须检查 transitivity/regularity/primitivity/relation witness等结构字段。尤其该 JSON没有保存可直接承担完整五路 classifier的 relation/primitive proof ledger。

### 4.2 degree 9 transitive ledger

`r1276_n9_two_label_search/results.json` 覆盖 `TransitiveGroup(9,1..34)`：

- 34/34 complete；
- 27 个 `KActExact`（含 ambient endpoint `S9`）；
- 26 个 proper `KActExact` 全部有一枚 literal exact active label；
- 7 行有严格 orbit-closure outsider而 `KActExact` 失败；
- scoped 三-label candidate 为 0。

regular proper rows恰为：

| ID | action | 路线 |
|---|---|---|
| `9T1` | `C9` | RC |
| `9T2` | `C3×C3` | RD（Babai exception） |

所以 internal regular cyclic 对该 finite transitive ledger 的数值影响是：从 26 个 proper `KActExact` rows 中内部消费 1 个，即 `1/26 ≈ 3.846%`。这只是 degree-9 transitive calibration；报告已明确没有扫描 520 个 nontransitive subgroup classes。

### 4.3 合并的可比较窗口

仅合并上述同语义的 degree 7–9 transitive proper rows：

- proper `KActExact`：`47+26=73`；
- RC：`C7,C8,C9` 共 3；
- finite-window 命中率：`3/73 ≈ 4.110%`。

这三个百分比都**不是一般覆盖率**，更不是对外部 theorem quantifier的“95.89%仍开放”之类概率解释。

---

## 5. 内部化 regular cyclic 后，外部边界缩小多少

### 5.1 量词层面的精确答案

建议先定义 canonical predicate：

```lean
CanonicalRegularCyclicCase (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ h3 : 3 ≤ n, G = FiniteCerts.regularCyclic n
```

然后把外部边界改为

```lean
∀ {n} [NeZero n] (G ≤ Sym(Fin n)),
  G ≠ ⊥ → KActExact G →
  ¬ KnownFiniteRecoverabilityCase G →
  ¬ CanonicalRegularCyclicCase G →
  RecoverableActiveBaseSelection G
```

并在 `FPFActiveQCert` 中于调用外部 hypothesis 前增加 canonical-RC case split，调用 `regularCyclic_recoverable`。

因此边界的精确缩小是：

1. **按 action family：** 删除所有 `n≥3` 的 canonical `regularCyclic n`，是一个无穷 family；
2. **按五路路线种类：** RC 从外部移到内部，外部仍需 RD/REL/PRE/ASM，名义上从 5 类降到 4 类，即路线种类减少 1/5 = 20%；这个 20% 只是分类栏数，不是群的密度；
3. **按现有 14-row exact finite predicate：** 外部 antecedent本来已由 `¬KnownFiniteRecoverabilityCase` 排除 `C4,C5,C6,C7`，所以在当前 exact-model量词域上，这四行带来的**新增缩小为 0**；真正新增的是此前未列入 finite predicate的 canonical `C3` 以及所有 canonical `C_n (n≥8)`；
4. **若重构 finite aggregate：** 在先证明 `C4..C7 = regularCyclic 4..7` 的 literal equality后，可删除四个冗余 constructor，把 exact finite list从 14 行压到 10 行。没有这些 equality theorem前，不应只凭群名删除文件或 constructor；
5. **按 degree 7–9 transitive calibration：** 73 个 proper `KActExact` representative里命中 3 个（约 4.110%），但该数字不得外推。

### 5.2 若目标是“所有 actual regular cyclic actions”

canonical predicate仍太窄。要真正从外部边界删去

\[
\forall G\le S_n,
\quad (G\text{ regular cyclic on }Fin\ n)\Rightarrow Recoverable(G),
\]

还需两个 producer：

1. 从 actual regular cyclic action与所选 basepoint构造 `e : Fin n ≃ Fin n`，证明
   `G = (regularCyclic n)^e`（同底集共轭，不是 abstract isomorphism）；
2. 证明 `RecoverableActiveBaseSelection` 在该 relabel 下双向 transport，连同
   `outsideStab`、active、source disjointness及 residual graph exact stabilizer一起搬运。

完成后，外部 predicate可否定 `RegularCyclicAction G` 而不只是 `CanonicalRegularCyclicCase G`。在这两个 theorem落地以前，最诚实状态是：

```text
CANONICAL RC CLOSED / ACTUAL-ACTION NORMAL-FORM + TRANSPORT NEEDED.
```

---

## 6. 推荐实现顺序

1. 把 `FiniteCerts.RegularCyclic` import进 aggregate/QCert consumer。
2. 定义 `CanonicalRegularCyclicCase`，增加 dispatcher theorem；先不动旧 14-row predicate。
3. 为 `C4..C7` 分别证明 literal subgroup equality；随后再把四个旧 finite constructors标为冗余，避免删除依据只是名字。
4. 实现 `RecoverableActiveBaseSelection` 的 same-carrier conjugacy transport。
5. 实现 actual regular-cyclic action的 canonical chart；把 canonical predicate升级成 action-level predicate。
6. 外部 classifier只保留 RD/REL/PRE/ASM。PRE必须返回 literal DVS row与same-carrier adapter；ASM必须返回已付清 no-splicing/ambient seal 的真实 assembly cert，而非空壳 `TensorDiagonalAssemblyCert` hypothesis。
7. 把 bounded scans留在 regression tests；任何一般 theorem release都必须指向 §2.1 的 actual endpoint-to-route exhaustive implication。

---

## 7. 证据、来源与非声称

### 已直接读取的 authority artifacts

- `FiniteCerts/Recoverability.lean`，SHA-256  
  `eb9e767558e145cccaee2b5fceff2c450b3de8b9207d76ecaa9632379c057a96`
- `FiniteCerts/RegularCyclic.lean`，SHA-256  
  `0c07552d7565cbd592a7ee56d47b0768a423b3b433e3279c111b694686c09a51`
- `r1195_transitive_n7_n8_recoverability.json`，SHA-256  
  `b6ae83e20ca764e721a28dc0e045f548d6b050810f82bc1713a12d1b0a4bfb08`
- `r1276_n9_two_label_search/results.json`，SHA-256  
  `f9e9a02a2c898d7c436b9817a1a25bc4d9ea31f649e07631770d867a07f0342d`
- `r1276_n9_two_label_search/verification.json`，SHA-256  
  `25eec7f85d7d23f4eb2f98dac2665849ab34a39bfb1bf8998f391d5bbeff99de`

### 证据层级

| 断言 | 层级 |
|---|---|
| canonical `regularCyclic n`, `n≥3`, recoverable | Lean theorem，generic structural proof，无逐次数枚举 |
| 14 个 `KnownFiniteRecoverabilityCase` exact models | Lean constructor ledger；仅 exact canonical models |
| degree 7–8 / degree 9 数量 | 有限 JSON producer + verifier evidence；限对应 transitive inventories |
| DVS primitive relation/exception exhaustiveness | published classification input；本文未重新形式化 |
| Babai generic DRR与五例外 | published classification input + local finite endpoints；actual-action接线仍需证明 |
| 任意 imprimitive/intransitive action进入 complete ASM cert | **仍是外部/开放 producer** |

### 明确不声称

- 不以 degree 7–9 的 91 个传递 representatives证明任意次数覆盖。
- 不以 `minimum label count = 1` 推断该行属于 relation group。
- 不以 group name/order把 actual action transport到 canonical endpoint。
- 不把 `TensorDiagonalAssemblyCert → recoverable` 的三行 unwrap当成 assembly existence theorem。
- 不把 primitive no-regular-set exception与 ordinary non-relation exception、DRR exception混成同一 bank。
- 不把 finite-window `3/73` 当成外部 QCert 边界的群论比例；外部边界是全称量词域，正确缩小单位是一个无穷 canonical family（或在补齐 transport后，一个无穷 actual-action family）。

---

## 8. 最终路线图

```text
G ≤ Sym(Fin n), G ≠ 1, KActExact G
|
|-- not transitive --------------------------------> ASM
|
`-- transitive
    |
    |-- regular
    |   |-- cyclic --------------------------------> RC  (canonical Lean closed)
    |   `-- noncyclic -----------------------------> RD  (DRR | five finite exceptions)
    |
    `-- nonregular
        |-- relation group ------------------------> REL
        `-- non-relation
            |-- primitive -------------------------> PRE
            |    |-- 3 EndCl-negative rows contradict KActExact
            |    `-- 6 positive literal endpoints after RC precedence
            `-- imprimitive -----------------------> ASM
```

**发布裁决：** 现在可以把 **canonical regular cyclic** 从 `QCertRecoverabilityHypothesis` 中真实剥离；不能据此宣布 QCert 分类已一般关闭。下一条最小、可组合的工程目标是 same-carrier recoverability transport，加上 actual regular-cyclic canonical chart。只有完成这两条，RC 才从“canonical family内部化”升级为“群论路线整支内部化”。
