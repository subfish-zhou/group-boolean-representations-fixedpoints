# Representation Theory of Groups via Boolean Systems

**December 15, 2026** · *Lean 4 formalization*

## Abstract

The representation theory of permutation groups by Boolean functions asks which subgroups of a symmetric group arise as the full invariance groups of functions on a Boolean cube. We investigate the corresponding problem for **Boolean systems**, whose transition functions map a Boolean cube to itself and whose symmetries permute input and output coordinates simultaneously.

The main representation theorem gives a necessary and sufficient condition for an arbitrary finite permutation group to admit an exact Boolean representation: the only coordinate permutations preserving every orbit of the group on pointed subsets must be members of the group itself. Equivalently, it must be the intersection of the symmetry groups of a family of Boolean systems. Every such group admits a fixed-point-free representation on the original coordinate set, and at least $`3^{n-1}`$ pairwise nonisomorphic representations of this kind exist in degree $n$. The bound is sharp.

We also study the fixed-point structure of exact representations. Every nontrivial representable group admits a representation with a nonempty fixed-point set containing no globally invariant state. The minimum possible size of this set is the size of a shortest nontrivial orbit of the group on the Boolean cube. More generally, one entire Hamming rank can be reserved for an arbitrary equivariant rule without losing the ability to realize the group exactly.

These results address the two questions posed by Cao and Hsiung (2026). As an application to the logic of self-reference, the algebraic criterion determines which permutation groups can occur as the symmetry groups of Boolean paradoxes and no-no type paradoxes.

## 1. Introduction

### 1.1. Symmetry groups of Boolean functions

Let $V$ be a finite coordinate set and let $`S_V`$ be its symmetric group. The classical representation problem considers scalar-valued Boolean functions

```math
b:\{0,1\}^V\longrightarrow\{0,1\}.
```

Identifying Boolean vectors with subsets of $V$, their invariance groups are

```math
\operatorname{Inv}(b)=\{\sigma\in S_V:\forall A\subseteq V,\ b(\sigma A)=b(A)\}.
```

Equivalently, these are the automorphism groups of families of subsets of $V$, also called unordered relations. A permutation group admitting such a representation is called a *relation group*.

Clote and Kranakis (1991) studied invariance groups of Boolean functions and the associated orbit conditions. Allowing a finite range of arbitrary size leads to a representation criterion in terms of the orbits on subsets. The more restrictive question of representation by a two-valued function is different: Kisielewicz (1998) exhibited a three-valued representable group that has no two-valued representation. Subsequent work investigated regular permutation groups, primitive groups, and the behavior of representability under group-theoretic constructions.

### 1.2. From Boolean functions to Boolean systems

A Boolean system consists of $n$ Boolean coordinate functions. Its transition function is a vector-valued Boolean map

```math
f:\{0,1\}^V\longrightarrow\{0,1\}^V.
```

Unlike the scalar-valued setting, the output coordinates are permuted as well as the input coordinates. Consequently, the appropriate symmetry condition is equivariance rather than invariance of a scalar value.

Cao and Hsiung (2026), in [*Symmetry Groups of Boolean Self-referential Systems*](https://doi.org/10.1007/s10992-026-09846-6), studied this representation problem in connection with self-referential systems. They introduced the invariance preorder on Boolean states, established the nonrepresentability of the natural alternating group $`A_n`$ for $`n\geq4`$, and characterized maximally symmetric paradoxical systems.

Their concluding section (p. 660) asks for a necessary and sufficient algebraic condition for Boolean-system representability (Question 1), and for a comparison between ordinary representability and representability by the two types of paradoxical systems (Question 2).

The present work treats these questions as problems in the representation theory of concrete finite permutation groups. Its primary objects are Boolean maps, orbit closures, colorings, and fixed-point sets. The interpretation in terms of semantic paradoxes is an application of the mathematical results.

## 2. Boolean Systems and Pointed-Subset Closure

### 2.1. Exact representation

Let $V$ be nonempty and finite, $`\lvert V\rvert=n`$, and put $`X=\mathcal P(V)`$. We use the direct-image action of $`S_V`$ on $X$. For a Boolean system with transition function $`f:X\to X`$, define

```math
\operatorname{Sym}(f)
=\{\sigma\in S_V:\forall A\in X,\ f(\sigma A)=\sigma f(A)\}.
```

For a subgroup $`G\leq S_V`$, write $`\operatorname{Rep}(G)`$ if there exists a total map $`f:X\to X`$ with $`\operatorname{Sym}(f)=G`$.

The equality is an equality of actual coordinate subgroups, not merely abstract group isomorphism. Neither additional coordinates nor a change of the given permutation action is allowed. No invertibility, monotonicity, or bound on the syntactic complexity of the coordinate functions is assumed.

### 2.2. Table positions and closure

The values of $f$ are determined by the bits

```math
b_f(A,x)=\mathbf{1}_{x\in f(A)},\qquad (A,x)\in X\times V.
```

A coordinate permutation is a symmetry of $f$ precisely when it preserves this bit function under its simultaneous action on $A$ and $x$.

Define the closure of $G$ on table positions by

```math
\begin{aligned}
\widehat{G}=\bigl\{\sigma\in S_V:\;&\forall A\subseteq V\ \forall x\in V\ \exists g\in G,\\
& (\sigma A,\sigma x)=(gA,gx)\bigr\}.
\end{aligned}
```

Thus $`\widehat G`$ is the subgroup preserving every individual $G$-orbit on table positions. The element $g$ may depend on the entire position $(A,x)$. Call $G$ *closed on table positions* if $`\widehat G=G`$.

Equivalently, it suffices to consider the pointed subsets

```math
E(V)=\{(x,D):x\in V,\ D\subseteq V\setminus\{x\}\}.
```

The two kinds of positions, those with $`x\notin A`$ and those with $`x\in A`$, are each equivariantly identifiable with $E(V)$.

### 2.3. Relation to the classical problem

| | Scalar Boolean function | Boolean system |
|---|---|---|
| Map | $`\mathcal P(V)\to\{0,1\}`$ | $`\mathcal P(V)\to\mathcal P(V)`$ |
| Symmetry | $`b(\sigma A)=b(A)`$ | $`f(\sigma A)=\sigma f(A)`$ |
| Relevant positions | Subsets | Pointed subsets |
| Orbit closure | Preserves each subset orbit | Preserves each pointed-subset orbit |
| Fixed-point questions | Not intrinsic to the representation | Part of the representation theory |

Every relation group is Boolean-system representable: for a scalar function $b$, set $f(A)=V$ when $b(A)=1$, and $`f(A)=\varnothing`$ otherwise. Then $`\operatorname{Sym}(f)=\operatorname{Inv}(b)`$.

The converse fails already in degree three. Pointing a subset retains information about the relative position of a distinguished coordinate that the subset alone cannot express.

## 3. Main Representation Theorems

### 3.1. An exact algebraic criterion

**Theorem (Boolean Representation and Fixed-Point-Free Representation).** For every permutation group $`G\leq S_V`$ on a nonempty finite coordinate set, the following conditions are equivalent:

1. $`\widehat G=G`$.
2. $G$ is the intersection of the full symmetry groups of a family of Boolean systems on $V$.
3. $G$ is the full symmetry group of a single Boolean system on $V$.
4. There exists a total Boolean map $`h:X\to X`$ such that

```math
\operatorname{Sym}(h)=G,\qquad h(A)\neq A\quad\text{for every }A\subseteq V.
```

In particular, the paper theorem gives the uniform criterion

```math
\boxed{\operatorname{Rep}(G)\ \Longleftrightarrow\ \widehat G=G\ \Longleftrightarrow\ \operatorname{FPF}(G).}
```

Here $`\operatorname{FPF}(G)`$ denotes exact representability by a fixed-point-free map. The criterion applies to all finite permutation actions, including nontransitive and imprimitive ones. It is a necessary-and-sufficient test, not an enumeration of abstract group isomorphism types or a claim that every action is representable.

For any explicitly given finite action, the criterion can be checked by computing its orbits on $E(V)$ and their common setwise stabilizer in $`S_V`$. This avoids searching over all $`2^{n2^n}`$ Boolean tables; it does not imply a polynomial-time decision procedure.

### 3.2. The Three-Color Theorem

**Theorem (Three Colors).** Every group $`G\leq S_V`$ closed on table positions is the full color-preserving group of at least $`3^n`$ pairwise nonisomorphic colorings

```math
c:E(V)\longrightarrow\{0,1,2\}.
```

A color-preserving permutation satisfies $`c(\sigma x,\sigma D)=c(x,D)`$ for every pointed subset. Isomorphisms relabel coordinates; they do not relabel the colors.

This is the main existence theorem of the first paper. It converts the potentially large family of orbit conditions into a single coloring with just three available labels.

### 3.3. A sharp counting theorem

**Corollary.** Every representable group of degree $n$ has at least

```math
3^{n-1}
```

pairwise nonisomorphic exact fixed-point-free Boolean representations. The lower bound is attained by $`S_V`$.

For the full symmetric group, the endpoint states $`\varnothing`$ and $V$ must be exchanged. For a nonempty proper subset $A$, equivariance permits four possible outputs, $`\varnothing`$, $V$, $A$, and $`A^c`$. Excluding $A$ leaves three choices, independently for each of the $n-1$ internal ranks. Thus the number of exact FPF representations of $`S_V`$ is exactly $`3^{n-1}`$.

## 4. Examples and Nonexamples

### 4.1. Cyclic groups and the extra expressive power of Boolean systems

Let $`r=(1\ 2\ \cdots\ n)`$ and $`n\geq2`$. Define

```math
h(A)=\begin{cases}
\{r(i)\},&A=\{i\},\\
V\setminus A,&\lvert A\rvert\neq1.
\end{cases}
```

The map has no fixed points. A permutation commutes with $h$ exactly when it commutes with $r$ on singletons, since the complement rule commutes with every coordinate permutation. The centralizer of an $n$-cycle in $`S_n`$ is the cyclic group it generates. Hence

```math
\operatorname{Sym}(h)=\langle r\rangle=C_n.
```

In particular, $`C_3=A_3`$ is Boolean-system representable, although $`C_3`$ and $`S_3`$ have identical orbits on all subsets of three points. No scalar-valued function on those subsets, even with an arbitrary finite range, distinguishes the two groups.

### 4.2. Symmetric and alternating groups

For the natural action of $`S_n`$, the complement map $`h(A)=A^c`$ gives a fixed-point-free exact representation.

For the natural action of $`A_n`$ with $`n\geq4`$, any table position has a stabilizer in $`S_n`$ containing an odd permutation: after marking one coordinate, at least two of the remaining $n-1$ coordinates have the same Boolean value. Transposing them fixes the position. Consequently $`A_n`$ and $`S_n`$ have the same orbits on table positions, and

```math
\widehat{A_n}=S_n\neq A_n\qquad(n\geq4).
```

Thus $`A_n`$ is not representable in its natural degree-$n$ action. This recovers the main nonrepresentability result of Cao and Hsiung from the closure viewpoint. The case $`A_3=C_3`$ is genuinely different.

### 4.3. Relation groups, regular actions, and concrete versus abstract groups

Every relation group is representable, including the dihedral group of a polygon in its action on the vertices: the polygon's edge family is an unordered relation with precisely that automorphism group.

Every finite **regular** permutation group is also closed on table positions. Indeed, preserving the orbits of positions of the form $`(\{a\},b)`$ entails preserving all orbits on ordered pairs. Identify a regular action with left multiplication on a finite group $H$. If $`\sigma`$ preserves these orbits, then for each $`b\in H`$ the pair $`(\sigma(e),\sigma(b))`$ is a left translate of $(e,b)$; hence $`\sigma(b)=\sigma(e)b`$. Thus $`\sigma`$ itself is a left translation. The representation criterion now applies.

In particular, the regular actions of $`C_3,C_4,C_5`$ and the Klein four group $`C_2\times C_2`$ are all Boolean-system representable, despite being the four exceptions to scalar Boolean-function representability among regular permutation groups (Grech 2010).

Every finite abstract group therefore admits a Boolean-system representation in its regular action. This does not contradict the negative result for alternating groups in their natural actions: for example, the natural four-point action of $`A_4`$ is not representable, whereas its regular twelve-point action is representable by the criterion.

### 4.4. Further examples from the finite certificates

The first paper includes the following more specialized examples in the indicated actions. The positive cases have certificates from a single orbit of pointed subsets. The negative cases have a proper overgroup with the same pointed-subset orbits.

| Group | Degree | Boolean-system representable? |
|---|---:|---|
| $`\mathrm{AGL}(1,5)`$ | 5 | Yes |
| $`\mathrm{AGL}(1,8)`$ | 8 | Yes |
| $`\mathrm{A}\Gamma\mathrm{L}(1,8)`$ | 8 | Yes |
| $`\mathrm{AGL}(1,9)`$ | 9 | Yes |
| $`\mathrm{ASL}(2,3)`$ | 9 | Yes |
| $`\mathrm{P}\Gamma\mathrm{L}(2,8)`$ | 9 | Yes |
| $`\mathrm{PGL}(2,5)`$ | 6 | No; same position orbits as $`S_6`$ |
| $`\mathrm{PSL}(2,8)`$ | 9 | No; same position orbits as $`\mathrm{P}\Gamma\mathrm{L}(2,8)`$ |
| $`\mathrm{PGL}(2,9)`$ | 10 | No; same position orbits as $`\mathrm{P}\Gamma\mathrm{L}(2,9)`$ |

See [FPF/Certificates.lean](FPF/Certificates.lean) and the appendix of the [FPF manuscript](FPF/strong-fpf-en.pdf) for the coordinate conventions and finite tests. These entries report the manuscript's certificates rather than a new independent kernel verification.

## 5. Fixed-Point Structure of Exact Boolean Representations

### 5.1. The direct symmetry-breaking criterion

For an exact representative $f$ of $G$, put

```math
\operatorname{Fix}(f)=\{A\subseteq V:f(A)=A\},
\qquad X^G=\{A\subseteq V:\forall g\in G,\ gA=A\}.
```

Call such a map symmetry-breaking if $`\operatorname{Fix}(f)`$ is nonempty and disjoint from $`X^G`$. This is the condition called NONO in the companion manuscript and the Lean development.

**Theorem (Direct Criterion).** On the same coordinate set,

```math
\operatorname{NONO}(G)\ \Longleftrightarrow\ G\neq1\ \land\ \operatorname{Rep}(G).
```

The direct proof is independent of the Three-Color Theorem and uses elementary finite group theory. Combined with the algebraic representation theorem, it gives

```math
\operatorname{NONO}(G)\ \Longleftrightarrow\ G\neq1\ \land\ \widehat G=G.
```

### 5.2. Prescribed orbits and the sharp minimum

For a state $`a\in X`$, let $`G_a=\{g\in G:ga=a\}`$ denote its setwise stabilizer. If an exact FPF representation exists and $`G_a`$ is maximal by inclusion among proper state stabilizers, there is an exact map $h$ with

```math
\operatorname{Fix}(h)=G\cdot a.
```

For a nontrivial representable group the minimum number of fixed points of a symmetry-breaking representation is therefore

```math
\min_{\substack{\operatorname{Sym}(h)=G\\h\text{ of type NONO}}}\lvert \operatorname{Fix}(h)\rvert
=\min_{a\notin X^G}\lvert G\cdot a\rvert.
```

The minimizing fixed-point sets are exactly the shortest nontrivial orbits on the Boolean cube. Every fixed-point set is a union of $G$-orbits by equivariance, giving the lower bound. The prescribed-orbit theorem gives the matching upper bound using a state with a largest proper state stabilizer.

For $`S_n`$ with $`n\geq2`$, the minimum is $n$. For the natural cyclic action of $`C_n`$ with $`n\geq2`$, it is the smallest prime divisor of $n$: orbit sizes divide $n$, and a coset of a subgroup of prime index has that index as its orbit size.

### 5.3. Extension on any one Hamming rank

Write

```math
X_k=\{A\subseteq V:\lvert A\rvert=k\},\qquad 0\leq k\leq n.
```

**Theorem (One-Rank Extension).** Suppose $`\widehat G=G`$. For any rank $k$, one can choose a fixed-point-free rule $w$ on $`X\setminus X_k`$ such that for **every** map $`t:X_k\to X`$, the combined table

```math
h(A)=\begin{cases}t(A),&A\in X_k,\\w(A),&A\notin X_k\end{cases}
```

satisfies

```math
\boxed{\operatorname{Sym}(h)=G\cap\operatorname{Sym}(t).}
```

Here $`\operatorname{Sym}(t)`$ tests equivariance on rank $k$ alone. The rule $w$ is chosen independently of $t$. Thus any $G$-equivariant rule on that rank extends to an exact representative of $G$. Conversely, the property for even one rank implies closure on table positions.

In particular, a family $`\mathcal F\subseteq X_k`$ occurs as the entire fixed-point set of an exact representative of a closed group if and only if $`\mathcal F`$ is a union of $G$-orbits. Use the identity on $`\mathcal F`$ and complementation on the remaining states of that rank.

### 5.4. Example: $`C_4`$ and a limit of the extension theorem

For $`G=\langle(1234)\rangle`$, the rank-two states consist of two orbits:

```math
\begin{aligned}
O_1&=\{\{1,3\},\{2,4\}\},\\
O_2&=\{\{1,2\},\{2,3\},\{3,4\},\{1,4\}\}.
\end{aligned}
```

The singleton successor rule from §4.1 retains the exact cyclic group. We may fix just the diagonals, just the edges, or both orbits, complementing the remaining nonsingleton states. The resulting exact representations have respectively $2$, $4$, and $6$ fixed points. The minimum is $2$.

The arbitrary-rank theorem cannot simply be extended to two arbitrary ranks simultaneously. On three points, if every singleton and every pair is fixed and the transition function is $`C_3`$-equivariant, the two endpoint states can only map to endpoint states. Every coordinate permutation then commutes with the entire table, so its full symmetry group is $`S_3`$, not $`C_3`$.

## 6. Application to Self-Reference and Semantic Paradoxes

A finite Boolean self-referential system has equations of the form

```math
\delta_i\equiv F_i(T\ulcorner\delta_1\urcorner,\ldots,T\ulcorner\delta_n\urcorner),\qquad 1\leq i\leq n,
```

where each $`F_i`$ is a Boolean formula. Its transition function is the vector of the coordinate functions $`F_i`$. A consistent classical truth assignment corresponds to a fixed point of this transition function. Conversely, a Boolean table can be expressed by Boolean coordinate formulas and realized as a self-referential system using diagonalization (Cao–Hsiung 2026, §§2–3).

A **Boolean paradox** has no fixed point. Therefore the FPF criterion answers the Boolean-paradox part of Question 2: every representable finite permutation group has a Boolean-paradox representative on its original coordinates.

The **no-no type paradox** of Cao–Hsiung (Definition 8 and Proposition 6) uses the stronger quantifier order

```math
\begin{gathered}
\operatorname{Fix}(f)\neq\varnothing,\\
\exists\sigma\in\operatorname{Sym}(f)\setminus\{1\}\ \forall A\in\operatorname{Fix}(f),\\
\sigma A\neq A.
\end{gathered}
```

The manuscript's NONO condition only requires that each fixed point be moved by some group element, which may depend on that point. These conditions are not identical. Nevertheless, the original existence question follows from the paper results:

Choose a nontrivial orbit $`O=G\cdot a`$ with maximal proper state stabilizer, and apply the FPF and prescribed-orbit theorems to obtain $`\operatorname{Fix}(h)=O`$ and $`\operatorname{Sym}(h)=G`$. By the orbit-counting lemma,

```math
\frac{1}{\lvert G\rvert}\sum_{g\in G}\lvert \operatorname{Fix}_O(g)\rvert=1.
```

Since the identity fixes all $`\lvert O\rvert>1`$ points, some $`g\in G`$ fixes no point of $O$. This single element moves every fixed point of $h$, as required by the original definition.

Thus the consequences for Cao–Hsiung's two questions, at the level of the paper proofs, are

| Representation type | Necessary and sufficient condition |
|---|---|
| Boolean system | $`\widehat G=G`$ |
| Boolean paradox | $`\widehat G=G`$ |
| No-no type paradox (original definition) | $`\widehat G=G`$ and $`G\neq1`$ |

The trivial group is representable but cannot be a no-no type paradox symmetry group, since it has no nonidentity element. The stronger no-no conclusion above is a mathematical corollary; it is not identified with the weaker Lean definition or claimed as a separately formalized endpoint.

## 7. Proof Strategy

### 7.1. From orbit closure to a single coloring

The bit representation gives the identity

```math
\widehat G=\bigcap_{f:\,G\leq\operatorname{Sym}(f)}\operatorname{Sym}(f).
```

Each orbit indicator defines a Boolean table, proving one direction; equivariance makes every table bit constant on the appropriate orbit, proving the other. The remaining step is to realize the intersection as the symmetry group of a single table.

The Three-Color Theorem uses induction on the degree. In the nontransitive and imprimitive cases, smaller tables are associated with slices determined by the coordinates outside a block. Their isomorphism types encode the required external parameter information. The proof bounds the number of such types using subgroup intersection estimates, subgroup chain lengths, and the structure of subdirect products with nonabelian simple factors. Primitive actions are treated using relation-group results and finite exceptional cases.

The argument invokes the results of Whiston, Cameron–Solomon–Turull, and Dalla Volta–Siemons; the dependencies of the latter classification results on the classification of finite simple groups are retained. It is not an elementary classification-free proof of the general coloring theorem.

### 7.2. From three colors to fixed-point-free maps

Use the three labels $10$, $01$, and $11$ to encode two output-membership bits associated with complementary input rows. This gives a table $u$ with exact group $G$ and

```math
u(A)\cup u(A^c)=V.
```

Empty outputs can be repaired in complementary pairs in a way that allows the original internal rows to be recovered from the modified table $v$. The repair preserves the exact symmetry group. Finally,

```math
h(A)=A\triangle v(A)
```

is fixed-point-free because every $v(A)$ is nonempty. Symmetric difference commutes with coordinate permutations and is reversible, so $`\operatorname{Sym}(h)=G`$.

The only ambiguity relevant to counting is an endpoint tag with at most three possible original values. This yields the sharp lower bound from the Three-Color Theorem.

### 7.3. A direct construction for symmetry-breaking fixed points

Starting with an exact representative, the fully invariant states $`X^G`$ are arranged into a cycle recoverable from the orbit of $`\varnothing`$. This eliminates fixed points from $`X^G`$ while preserving the group.

If there are no remaining fixed points, a maximal proper state stabilizer $K$ is chosen. Its fixed states decompose as

```math
X^K=X^G\ \dot\cup\ \{A:G_A=K\}.
```

A cyclic normalizer quotient and equivariant cycle on the second component allow fixed points to be installed on a nontrivial orbit. Replacing the installed fixed-point arrows by complement arrows reconstructs the relevant cycles from the final table itself. This recoverability is used to show that no extra coordinate symmetries have been introduced.

The argument does not require the general FPF existence theorem. The prescribed-orbit variant starts from an exact FPF map and gives additional control over the choice of orbit.

### 7.4. Reserving an entire rank

The arbitrary-rank extension uses a second induction with a reserved rank in every relevant slice. The goal is a witness whose values on that rank are empty and whose remaining internal rows encode the group with nonempty values. Repairing empty endpoint values outside the reserved rank and applying symmetric-difference encoding then give an exact off-rank rule. The same rule works for every later choice of the reserved-rank values.

The mathematical existence induction relies on group-theoretic inputs from the first paper. The Lean development proves the extension from a witness and constructs witnesses in additional cases, but does not yet formalize general witness existence.

## 8. Lean 4 Formalization

### 8.1. Main endpoints

The direct symmetry-breaking criterion is proved in [NONO/Main.lean](NONO/Main.lean):

```lean
BooleanFixedPointSymmetry.nono_iff
```

It states that `SymmetryBreakingFixedPointRepresentable G` is equivalent to `G ≠ ⊥ ∧ Representable G`, with positive degree and no additional coloring or fixed-point-free representation input.

The closure criterion and the conversion from three colors to fixed-point-free representations are established separately:

```lean
FPF.closed_iff_intersection
FPF.ternary_to_fpf
```

The combined theorem in [NONO/Equivalence.lean](NONO/Equivalence.lean) is

```lean
theorem criteria_of_coloring (pack : Closed G → Ternary G) :
    (Representable G ↔ Closed G) ∧
    (FixedPointFreeRepresentable G ↔ Closed G) ∧
    (SymmetryBreakingFixedPointRepresentable G ↔ G ≠ ⊥ ∧ Closed G)
```

The explicit parameter `pack` is the mathematical existence assertion of the Three-Color Theorem for the given group. Its general proof is supplied in the manuscript, not yet in Lean. Consequently this is a conditional formalization of the combined representation criterion.

For the prescribed-orbit construction and minimum, see `fpf_to_prescribed_nono`, `shortest_nono`, and `nono_lower_bound` in [NONO/Minimum.lean](NONO/Minimum.lean). The upper bound takes exact FPF representability as input.

For the one-rank extension, the principal endpoint is `FPF.freeRank_of_witness`. The general existence of its `RankWitness` hypothesis is not yet formalized. Theorems `FPF.freeRank_of_binary` and `FPF.freeRank_of_family` establish the extension for binary pointed colorings and ordinary families of subsets, respectively.

### 8.2. Principal files

| File | Contents |
|---|---|
| [FPF/Closure.lean](FPF/Closure.lean) | Closure on positions; intersection criterion |
| [FPF/Ternary.lean](FPF/Ternary.lean) | Encoding, complementary-row repair, exact FPF conversion |
| [FPF/Counting.lean](FPF/Counting.lean) | Conversion of coloring counts to table counts |
| [FPF/Checks.lean](FPF/Checks.lean) | Slice transport, binary quotient coloring, local comparison and packing lemmas |
| [FPF/Certificates.lean](FPF/Certificates.lean) | Executable finite exceptional-group calculations |
| [NONO/Boolean.lean](NONO/Boolean.lean) | Boolean states and exact coordinate symmetry |
| [NONO/BooleanModel.lean](NONO/BooleanModel.lean) | Boolean-vector and subset models |
| [NONO/Basic.lean](NONO/Basic.lean) | Normalization and recoverable cycles on globally invariant states |
| [NONO/Stabilizers.lean](NONO/Stabilizers.lean) | Maximal proper state stabilizers and normalizers |
| [NONO/OrbitCycle.lean](NONO/OrbitCycle.lean) | Equivariant cycle construction |
| [NONO/Detector.lean](NONO/Detector.lean), [NONO/Exact.lean](NONO/Exact.lean) | Recoverability and exactness |
| [NONO/Main.lean](NONO/Main.lean) | Direct symmetry-breaking criterion |
| [NONO/Minimum.lean](NONO/Minimum.lean) | Prescribed orbits and sharp minimum |
| [NONO/FreeRank.lean](NONO/FreeRank.lean) | Witness-based extension and specified fixed families |
| [NONO/Equivalence.lean](NONO/Equivalence.lean) | Combined criteria with explicit coloring input |

### 8.3. Dependencies and reproduction

The repository configuration specifies Lean 4.34.1 and pins Mathlib to commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

With the specified toolchain available, the commands given in [lakefile.lean](lakefile.lean) are:

```bash
lake +leanprover/lean4:v4.34.1 build
lake +leanprover/lean4:v4.34.1 env leanchecker -v NONO FPF
```

The TeX sources can be built with two XeLaTeX passes in their respective directories. These are the repository's reproduction instructions; a clean build and an independent axiom audit of the current archive are not asserted here.

### 8.4. Outstanding formalization work

The main mathematical work remaining for end-to-end machine verification is the general Three-Color Theorem, including the induction on degree, the group-theoretic parameter-coloring recursion, and the cited finite-group inputs. The general reserved-rank existence induction is a separate additional task. The finite computations in the current archive are not integrated into the final proof terms.

## 9. Scope and Historical Context

The subject is exact representation of finite permutation actions by total Boolean maps, not the usual linear representation of an abstract group over a field. The classification concerns the given action, and does not assume an efficient circuit presentation or a bound on the number of fixed points beyond those explicitly proved. The one-rank extension does not assert arbitrary simultaneous prescriptions across several ranks. Infinite coordinate sets are not addressed.

| Year | Development |
|---|---|
| 1991 | Clote and Kranakis study invariance groups of Boolean functions and orbit-based representability. |
| 1998 | Kisielewicz investigates finite-valued Boolean representations and distinguishes two- and three-valued representability. |
| 2010 | Grech characterizes scalar Boolean-function representability for regular permutation groups. |
| 2012 | Dalla Volta and Siemons investigate relation groups and orbit equivalence. |
| 2017 | Hsiung studies Boolean paradoxes via transition functions and revision periods. |
| 2021 | Hsiung studies the symmetry of no-no type paradoxes. |
| 2024/6 | Cao and Hsiung establish the alternating-group limitation and pose the two general representation questions. |
| December 2026 | The present manuscripts give the pointed-subset closure criterion, the three-color and FPF results, and exact fixed-point prescriptions; the Lean development formalizes the components indicated above. |

## References

- Clote, P., and Kranakis, E. (1991). [Boolean functions, invariance groups, and parallel complexity](https://doi.org/10.1137/0220036). *SIAM Journal on Computing*, 20(3), 553–590.
- Kisielewicz, A. (1998). [Symmetry groups of Boolean functions and constructions of permutation groups](https://doi.org/10.1006/jabr.1997.7198). *Journal of Algebra*, 199(2), 379–403.
- Grech, M. (2010). [Regular symmetric groups of Boolean functions](https://www.sciencedirect.com/science/article/pii/S0012365X10002505). *Discrete Mathematics*, 310, 2877–2882.
- Dalla Volta, F., and Siemons, J. (2012). [Orbit equivalence and permutation groups defined by unordered relations](https://doi.org/10.1007/s10801-011-0313-5). *Journal of Algebraic Combinatorics*, 35, 547–564.
- Cameron, P. J., Solomon, R., and Turull, A. (1989). [Chains of subgroups in symmetric groups](https://doi.org/10.1016/0021-8693(89)90256-1). *Journal of Algebra*, 127, 340–352.
- Whiston, J. (2000). [Maximal independent generating sets of the symmetric group](https://doi.org/10.1006/jabr.2000.8399). *Journal of Algebra*, 232, 255–268.
- Hsiung, M. (2017). Boolean paradoxes and revision periods. *Studia Logica*, 105, 881–914.
- Hsiung, M. (2021). In what sense is the no-no paradox a paradox? *Philosophical Studies*, 179, 1915–1937 (journal issue 2022).
- Cao, H., and Hsiung, M. (2026). [Symmetry groups of Boolean self-referential systems](https://doi.org/10.1007/s10992-026-09846-6). *Journal of Philosophical Logic*, 55, 637–661.

## Acknowledgments and provenance

The original Q2 task is attributed in the repository to Ziyu Zhou. Building on the prior work of Cao and Hsiung, Qianli Zeng invited Ziyu Zhou to undertake this task.
