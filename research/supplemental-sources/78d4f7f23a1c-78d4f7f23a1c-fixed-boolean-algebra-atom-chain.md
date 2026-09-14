# Whole fixed-Boolean-algebra normalization

## Proven scope

A same-carrier, noninvertible normalization preserving the complete symmetry group. It eliminates zero outputs on all globally G-fixed sources and gives an equivalent residual problem. It does **not** prove general fixed-point-free exact representability. The proof is elementary and does not use group-intersection compression or classification. It works for any subgroup G, including the trivial subgroup.

Use difference coordinates h(A)=u(A)△A on X=P(Ω), Ω finite nonempty, Γ=Sym(Ω). This is a Γ-natural involution on table space, so Sym(h)=Sym(u), and u has no function fixed point iff h is everywhere nonempty. Nonempty h must not itself be called fixed-point-free.

## Construction

Let C₁,…,C_r be an arbitrary ordering of the nonempty ground G-orbits. Put

- B=Fix_X(G), the full Boolean algebra of unions of the C_i;
- P=Sym(C₁)×⋯×Sym(C_r), with each ground orbit preserved individually;
- X*=X\B.

Given an exact G table h, retain h on X*. On B prescribe

    w(∅)=C₁,
    w(C_i)=C_{i+1}       (1≤i<r),
    w(C_r)=Ω,
    w(A)=Ω              (remaining A∈B).

The C_i are distinct and nonempty, so the rules are compatible. If r=1, they mean w(∅)=w(Ω)=Ω. All replacement outputs are nonempty. The ordering need not be ambient-natural: the reverse-inclusion proof below controls every new symmetry directly.

## Exactness proof

G fixes each source and output in B and preserves X*, so G≤Sym(w).

For σ∈Sym(w), the empty-source equation gives σC₁=C₁. Successively applying the equation at C_i gives σC_{i+1}=C_{i+1}, hence σ∈P. Thus σ fixes B pointwise and preserves X*. On X*, w=h, so σ commutes with h there. For A∈B, G-equivariance of the old table gives h(A)∈B. Therefore σ fixes both A and h(A) and commutes with h there as well. Hence σ∈Sym(h)=G.

The entire old table on B may be forgotten: its constraints follow from fixing the ground atoms. No recovery of those values or separate encoding of each overwritten row is required.

## Exact equivalence for unrestricted safe existence

If an everywhere-nonempty exact table already exists, the replacement leaves X* nonempty and makes B nonempty, while preserving its full group. Therefore safe exact existence is equivalent to safe exact existence with this particular B-chain. This is a justified without-loss normalization, not an assumption that a chosen architecture must solve the original problem.

More generally, for any G-equivariant table q:X*→X, extend it by the chain to w_q. The same anchor proof and pointwise action on B give

    Sym(w_q) = {σ∈P : ∀A∈X*, q(σA)=σq(A)}.

If q is nonempty everywhere, so is w_q. Consequently the original safe-exact problem is equivalent to finding an everywhere-nonempty q with the displayed relative symmetry group exactly G. Each moving source still allows **all** nonempty members of Fix_X(G_A), including nonempty globally invariant outputs from B.

## Moving-source fixed-value omission

A parent-checked direct corollary handles an exact table f whenever some S∈B is omitted by f(X*), even if fixed-source rows use S. On X* write q(A)=f(A)△S, and install the nonempty atom chain on B. The outside rows are nonempty by omission. Any new full-Γ symmetry is forced into P by the chain, hence fixes S and B; cancel S on X* to recover f there, while f(B)⊆B makes the old fixed-source constraints automatic. Thus the same final safe table has complete group G. This includes S=∅ and does not require a missing value on the **entire** original table, a globally invertible recoding, or a special functional-graph orbit.

Do not confuse this zero-output criterion with a fixed-point-removal criterion on another map obtained by XOR with the source: that change can alter the moving-source value set. Compare the actual input map before claiming identical applicability. If the proposed successor is merely to reselect an exact f satisfying this omission condition, it is equivalent to original safe existence: an already-safe exact map satisfies it with S=∅. The lemma is useful on a given input, but this existential restatement is not a newly reduced obligation.

## General intersection formula and already-covered groups

For an arbitrary full G-equivariant table q, not necessarily exact G or safe, the same replacement T satisfies

    SymΓ(Tq)=SymΓ(q)∩P.

Indeed the new chain forces P; every element of P fixes all old B-values because q(A)∈B for each A∈B, and the outside rows are unchanged. Conversely an element of Sym(q)∩P preserves both pieces. Exactness is therefore preserved when Sym(q)=G, but not necessarily for an arbitrary larger original group. Nonemptiness is preserved whenever q was nonempty outside B.

If G=P, taking all outside outputs to be Ω already solves safe exact existence. Thus every full product of symmetric groups on its ground orbits is covered, including pointwise stabilizers of specified points with unrestricted permutations on the remaining block. Do not relaunch such examples as new counterexample families. In an authorized positive-baseline briefing, include both this whole-family consequence and the precise intersection formula; the parent knowing the lemma is not the same as the worker being allowed to read it.

## 相对群结论经规范化的保留与升级（父直接推论）

对任何安全G等变q，链规范化N满足Sym(Nq)=P∩Sym(q)，不要求q为全域最小者。若任意子群M≤Γ已有Sym(q)∩M=G∩M，则规范化后同一交群等式仍成立，因为G≤P。若进一步P≤M且Sym(q)∩M=G，便有Sym(Nq)=G。

特别，对G不变地面子集S，P≤Γ_S。切片组装若已经给出安全G表并保住Γ_(Ω\S)中的核，安装全固定源链会保住此核，同时排掉全部搬动S的对称；若组装已在Γ_S内exact，规范化立刻给完整Γ的exact。不能把S可读性再列为独立未付桥。即使链覆盖了原切片保留的端点或根值，也应先用完整交群公式恢复旧候选等变性，而非声称这些位字面未变。

该结论不令任意非G不变块或传递作用的块系自动可读；也不消除跨切片同构类混淆。多个较小表各自exact及同类内transporters相同仍不保证全表exact。

## Direct consequences for invariant zero families and a local endpoint alternative

The chain also clears any P-invariant family U of zero sources outside B: first perform T, then fill U with Ω. The chain is untouched, so every new symmetry lies in P and preserves U; restoring zero on U recovers T(f), whose full group is G. No original nonempty row becomes empty. Thus any union of P-source orbits entirely zero outside B can be filled simultaneously. This is a direct parent-checked corollary of the retained-chain proof, not a new general existence theorem.

A more local alternative preserves endpoint information without writing the entire fixed algebra. For an exact f put b=f(∅), c=f(Ω), and b⁺=b if nonempty, otherwise Ω (likewise c⁺). Suppose S≠∅ is G-fixed and F is a nonempty family of proper zero sources invariant under K=StabΓ(S). Write v(∅)=S, v(Ω)=b⁺, v(D)=c⁺ for D∈F, and keep other rows. Any new σ first fixes S, hence F; top row fixes b, and one row of the nonempty invariant F fixes c. Restore both old endpoints and zero on F to prove SymΓ(v)=G. All new values are nonempty.

For a G-fixed proper zero source A choose S=A,F={A}; this removes it with the two endpoints linked. Iteration clears all fixed sources; one-zero exact representatives and bijective exact representatives therefore give safe exact tables. These existence ranges were already covered by the whole-B chain, though the changed-row footprint is smaller.

The entire single-S family condition is also covered above: P fixes every G-fixed S, so P≤K, and U=F\B is P-invariant. The chain clears F∩B and filling U clears the rest. Do not market the endpoint alternative as extending the general input range, nor infer every moving zero orbit is K-invariant. For transitive G, P=Γ and the only nonempty G-fixed S is Ω; this method alone cannot identify a partial source layer.

## Private-table splicing is not a full-cover test

A concrete scope check uses Ω={a,b,x,y}, G=⟨(x y)⟩. Let h_a have root output {a} and Ω elsewhere; define h_b similarly. Their full groups are Γ_a and Γ_b, their intersection is G, and each table is private relative to this pair of overgroups. These are actual minimal strict overgroups of G: inside Γ_a any element outside G moves b, and conjugating (x y) supplies a second transposition generating the symmetric group on {b,x,y}; similarly for Γ_b.

Nevertheless every sourcewise choice between h_a and h_b is just one of those two tables, since only the root differs. No such splice is exact G. The full candidate space has an exact safe table with root {a}, top {b}, and Ω elsewhere, so the two overgroups do **not** cover all candidates.

This proves that privacy, minimal-overgroup exactness and common group do not alone guarantee sourcewise splicing. It does not refute an exchange theorem that genuinely uses an additional **full candidate coverage** hypothesis. In audits, mark where that hypothesis is consumed; a counterexample lacking it cannot be charged against the stronger conditional claim. The positive table is already covered by G=P above, not new representability growth.

## 任意原exact表的边界源秩消空行

这是在上述链基线下已独立纸面审查并父核的统一部分构造，不是一般全行存在性。可使全部固定源及源秩0、1、2、n−2、n−1、n非空，保完整Γ群G，且不将原非空行变空。

先区分链的持续控制和规范化当时的exact性：任何整表只要保留∅→C₁→…→C_r→Ω的锚定行，任意完整对称从空源起逐级固定C_i，便属于逐个保块的P；F外输出可以任意改变，无需先假设它们或F被保持。独审的条件性依赖正是这一持续控制，不能仅引用一次性的Sym(Tf)=G代替。

**基数判据。** 若零源轨道GA位于秩k，G_A在Ω有r个点轨道，而k层有a个G源轨道，r≥a时可填该轨道并保群。点轨道非空前缀并给r个不同正输出基数，其他非零源至多占a−1种，选未出现者，按G运输填入。新完整对称从秩和输出大小识别GA，置回空恢复旧表。每次重新选当前空缺大小，可反复执行。端点和单点/余单点总满足此判据。

**二点细型。** 保链后环境为P。一个P源轨道S内若有m个G轨道，只需对零A提供m个合法非空输出细型θ_A(Y)=((|A∩C_i∩Y|,|(C_i\A)∩Y|))_i。其他源至多占m−1个非零类型，未用类型可在S内恢复GA，全Γ先由链落P再解码。

同块A={a,b}⊆C_i，令s为G_A在C_i\A的点轨道数。每个G二点轨道有含a的代表；每个余点G_A轨道O至多贡献两类G{a,x}、G{b,x}，因为y=gx时G{a,y}=G{g⁻¹a,x}且g⁻¹a∈{a,b}。所以S内m≤2s+1。余点轨道前缀P₀=空,…,P_s给P₁,…,P_s及A∪P₀,…,A∪P_s，恰2s+1个非空不同细型。s=0时只剩A，且该源已属固定代数，无零待填。

跨块A={a,b}、a∈C_i,b∈C_j时，S≅C_i×C_j，其G轨道与G_a在C_j的轨道一一对应；G_A逐点固定a,b，故细化G_a轨道。其在C_j的非空轨道前缀有至少m个不同总大小，因此不同细型。无需等块大或独立块作用。

余二点用源补集运输：G_A=G_(Aᶜ)，细型内外交换，合法输出Y本身不取补，故非空保持。F对补封闭；只填实际当前零轨道，重叠秩不重复处理。链只在F可能改原非空值，仍不增加零行。

若q在全部exactG表中零行数最少，它即使没有链，也在F及上述秩无零行：先链规范化不增零，F外原零保持，再填则严格下降。但是q本身不因此自带P控制器；后续需要时必须实际规范化并保链。剩余内部秩没有被此论证处理，不能以扩下一个固定秩阈值替代一般证明。

## Verification boundaries

- Source Ω lies in B; the definition covers it, including r=1.
- P is the individually block-preserving Young subgroup, not the group allowed to permute equal-sized C_i.
- Membership in P fixes all Boolean unions, not just the listed atoms.
- The complement X* is invariant under both G and P, legitimizing restriction equations.
- Do not repeat this chain independently in all local Fix_X(G_A) algebras. Their sources overlap, and their outputs must satisfy gE=E′ whenever gD=D′. A movable root A also lacks the initial Γ-fixed empty-source argument. These are limits of this proven normalization, not a proposed unresolved repair workflow.
- An equivalent residual problem is not an existence proof. Report the normalization separately from the still-unproved simultaneous avoidance of every external symmetry.
- Test degeneration in the hard regime before treating this as a reduction in difficulty. For transitive G, r=1, B={∅,Ω}, and P=Γ: only the two endpoints are normalized. The entire moving-source exactness problem remains. Do not report this case as substantially reduced or automatically turn local-atom-chain compatibility into the next standing obligation.

## Proof and implementation scope

The complete paper proof is given above and its two symmetry inclusions have been checked against the actual Boolean domain. This reference asserts neither a corresponding Lean implementation nor production integration. It preserves the proved normalization and its exact limitations, not unsuccessful exploratory routes.
