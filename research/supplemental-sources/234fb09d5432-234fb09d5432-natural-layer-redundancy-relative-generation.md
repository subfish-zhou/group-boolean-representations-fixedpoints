# Natural layer redundancy and relative generation

## Trigger and proved scope

Use when a finite representation is defined on ambient-invariant source layers and replacing one whole layer by an ambient-natural function would achieve the target. This bypasses source-owner encoding.

For every nonempty finite Ω and nontrivial G≤Sym(Ω) represented by one Boolean set-valued function, the argument below gives a same-carrier function with full group exactly G, at least one function fixed point, and every function fixed point moved by some element of G. It does **not** prove fixed-point-free representability. This is a literature-dependent mathematical proof, not a Lean implementation or a claim about a production axiom cone.

## Authoritative inputs and provenance

P. J. Cameron and P. Cara, *Independent generating sets and geometries for symmetric groups*, Journal of Algebra 258 (2002), 641–650.
Author-hosted full text: https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/igsgsn.pdf

Read §1 definitions and §2 statements/proofs:

- (s_i) is independent relative to B if s_i∉⟨B,s_j:j≠i⟩.
- μ(S_n,B) requires the family together with B to generate S_n; μ′ does not.
- The start of §2 quotes Whiston: independent subsets of S_n have at most n−1 members; a subset attaining that bound generates S_n.
- Corollary 2.4: “For n ≥ 7, if B ≤ S_n and μ(S_n, B) = n − 1, then B = 1.”

Whiston's original paper is *Maximal Independent Generating Sets of the Symmetric Group*, J. Algebra 232 (2000), 255–268, DOI https://doi.org/10.1006/jabr.2000.8399 . Reading Cameron–Cara's precise quotation is not an independent replay of Whiston's entire proof.

For n≥7, a relative independent family of length n−1 is ordinarily independent, hence generates S_n by Whiston. It therefore forces μ(S_n,B)=n−1, so B=1.

**Dependency disclosure:** Cameron–Cara explicitly state that their use of Whiston rests on the Classification of Finite Simple Groups. Their Remark after Corollary 2.4 supplies the small-degree classification using hand and GAP calculations. Below we use that published classification and give hand proofs for each resulting type; we do not reconstruct its computational exhaustiveness. If computationally unaided foundations are required, that classification must be replaced or independently proved, not silently treated as hand-only.

## Completing the relative obstruction at small degrees

The needed statement for all n≥2 is:

> A family of n−1 permutations independent relative to B≤S_n forces B=1.

Whiston first makes such a family an ordinary generating set. The author's Remark classifies the maximum-length sets: the two tree types from Theorem 2.1 apply except for degrees four and six; degree six additionally permits outer-automorphism images, and degree four adds {(12),(13),(14)(23)}.

### Elementary two-block overgroup lemma

For Ω=U⊔V with both blocks nonempty, put D=Sym(U)×Sym(V). Any proper overgroup L of D preserves the unordered partition {U,V}. Otherwise conjugating a within-block transposition produces a cross-block transposition; together with within-block transpositions these generate S_n. Thus if the block sizes differ D is maximal. If the sizes agree, a subgroup B of a proper overgroup which fixes a common point cannot swap the blocks and must lie in D.

For a relative independent generating set S=(s_i), put D_i=⟨s_j:j≠i⟩. Relative independence gives ⟨B,D_i⟩<S_n. In particular B≤D_i whenever D_i is maximal.

### Tree-edge transpositions, n≥3

Deleting edge i of a spanning tree gives D_i=Sym(U_i)×Sym(V_i). A leaf edge gives unequal blocks of sizes one and n−1, hence a point fixed by all B. The two-block lemma then forces B≤D_i for every edge, including a balanced cut. All tree cuts together separate every pair of vertices, so ⋂D_i=1 and B=1.

### Tree with a distinguished edge, n≥3

The second type is {s}∪{(st)^{ε(t)}:t≠s}, where s,t are tree-edge transpositions and ε(t)=±1.

Deleting the generator corresponding to t≠s yields the Young subgroup of the cut at t: s remains, allowing recovery of all other tree edges. Deleting s yields exactly A_n, not merely a subgroup of A_n. Indeed the remaining elements supply su and us for each u≠s; every pair of tree-edge transpositions satisfies tu=(ts)(su), and even-length tree-edge words generate A_n.

Hence B≤A_n. There is a leaf edge different from s; its deleted subgroup forces a common fixed point of B. The two-block lemma gives B≤D_i for all non-distinguished edges. Their common refinement has only the two endpoints of s left together, so their intersection is ⟨s⟩. Intersecting with A_n gives B=1.

### Exceptional and endpoint degrees

- n=1: no nontrivial G exists; do not state a negative-sized subfamily bound.
- n=2: nontrivial B=S_2 admits no relative independent element. For the subgroup compression result below, the empty subfamily is allowed and has intersection S_2.
- n=3,5: the two tree arguments apply by the cited classification.
- n=6: if S=α(S_0) for an outer automorphism α, transport B simultaneously to α⁻¹(B). Relative independence is preserved as an abstract group statement. Apply the tree result and transport triviality back. Do not assume α preserves point stabilizers or natural subset ranks.
- n=4 exceptional set: let a=(12), b=(13), c=(14)(23). D_a=⟨b,c⟩ is the full stabilizer of the pairing 13|24, since b, cbc=(24), and c supply both within-block swaps and block exchange. D_b=⟨a,c⟩ similarly stabilizes 12|34. D_c=⟨a,b⟩ fixes point 4. The pairing stabilizers are maximal of prime index three and the point stabilizer is maximal, so B lies in their common intersection. An element in that intersection fixes 4; preserving 13|24 then fixes 2, and preserving 12|34 fixes 3; it also fixes 1. Thus B=1. Only this total intersection is needed: the exceptional generating set is **not** strongly independent, as the authors explicitly note.

This establishes the relative obstruction at every required degree under the stated literature inputs.

## Nontransitive relative compression in the actual ambient

The following direct-product lift has a complete parent proof and an independent paper audit. It consumes the all-degree relative obstruction above, including the same CFSG and published small-degree classification dependencies; the lift adds no classification or computation. It is not a safe-table existence theorem.

Let P=∏ᵢ Sym(Ωᵢ), with finite nonempty factors, and d=Σᵢ(|Ωᵢ|−1). Ordinary independent subsets of P have size at most d. Induct on the factors: choose an inclusion-minimal subset I of the original independent family S whose projection generates the projected group. Its projected family is independent, so |I|≤|Ω_last|−1. For t∉I choose w_t∈〈I〉 with the same projection and put r_t=t w_t⁻¹. These r_t lie in the other factors and remain ordinarily independent: a relation for r_t among the other r_u would put t in 〈S\{t}〉. Apply induction. Empty products and singleton factors are trivial cases.

For 1≠B≤C≤P and a family S⊆C independent relative to B, choose a factor j with nontrivial projection ρ(B). Choose inclusion-minimal I⊆S such that 〈ρ(B),ρ(I)〉=〈ρ(B),ρ(S)〉. The images of I are independent relative to ρ(B), hence |I|≤|Ω_j|−2. Lift each remaining projected element using a word w_t in **〈B,I〉**, and set r_t=t w_t⁻¹. The r_t are ordinarily independent in the remaining product: a relation would put t in 〈B,S\{t}〉. Therefore |S|≤d−1. No normality of B, full projection, splitting, or Boolean representability of a projection is used.

Consequently any finite family of actual C subgroups with nontrivial total intersection B has a preserving subfamily of at most d−1 terms. An inclusion-minimal preserving family supplies indispensable witnesses a_i in all other subgroups but outside the ith; these are independent relative to B. Empty intersections mean **C**, not the full symmetric group. If d=1, the nontrivial hypothesis forces B=C=P and zero terms suffice. If d=0 there is no nontrivial instance.

For the s ground orbits of G≠1 on n points and C=G², this gives **n−s−1** rather than the generic n−2. The same bound applies when the actual intersection is H≥G. For Γ-subgroups K_i, first take C∩K_i: only the intersections **within C** are preserved. An unselected C-invariant source domain may be set to Ω to remove its C constraint and make its outputs nonempty; selected domains may still have empty outputs. The bound does not count data volume, prove placement capacity, guarantee a specified unused layer, or eliminate all bad rows. Constant Ω concerns nonempty difference outputs; it is not itself a function-fixed-point-free map.

## Direct Boolean proof: no compression packaging necessary

Let Γ=Sym(Ω), n=|Ω|, and Sym(f)=G≠1. For 0≤k≤n define

H_k={σ∈Γ : f(σA)=σf(A) for all |A|=k}.

Γ preserves cardinality, so each H_k is a subgroup and ⋂H_k=G.

If every internal layer k=1,…,n−1 were essential, choose

t_k∈(⋂_{j≠k}H_j)\H_k.

G and all t_j with j≠k lie in H_k, so t_k∉⟨G,t_j:j≠k⟩. These are n−1 elements independent relative to nontrivial G, a contradiction. Thus some internal k satisfies ⋂_{j≠k}H_j=G.

Replace that entire source layer by the identity and leave f elsewhere. Its full symmetry is exactly ⋂_{j≠k}H_j=G; no output provenance decoder is needed because the layers were ambient-natural already.

Choose g∈G with b=g(a)≠a. An internal k-subset A containing a but not b exists. It is now a function fixed point, while b∈gA\A proves gA≠A.

Finally use `global-fixed-point-elimination.md` to remove all function fixed points fixed by the whole group without altering any movable fixed point or the full symmetry. This proves the stated representation type for every nontrivial representable G.

## Reusable subgroup consequence

For n≥2, any finite family of S_n subgroups with nontrivial total intersection B has a subfamily of at most n−2 members with the same intersection. Take an inclusion-minimal preserving subfamily; each indispensable member supplies a witness lying in all others but outside it. If there were at least n−1 members, retaining n−1 witnesses would give a relative independent family over B, contradicting the proved obstruction. Empty intersections mean S_n.

In function applications, this permits retaining at most n−2 whole source layers and replacing the other layers by ambient-natural functions. It does **not** prove the retained layers are fixed-point-free or that spare layers automatically have adequate encoding capacity. Use the direct essential-layer argument if that alone suffices.

## Explicit rank-sparse exact normal form with safe endpoints

Under the same sourced subgroup theorem, every original instance with G≠1 admits the following normal form. This is a proved reduction of the input, not a general fixed-point-free construction.

Choose an inclusion-minimal I⊆{0,…,n} with ⋂_{k∈I}H_k=G. The relative independence argument above gives |I|≤n−2. Define

p(A)=f(A) if |A|∈I, and p(A)=Aᶜ otherwise.

Since Γ preserves every cardinality layer and the complement map is Γ-equivariant, Sym(p)=⋂_{k∈I}H_k=G in the full original Γ. No recovery of overwritten data is needed.

Both endpoints are function-nonfixed. If 0∉I, then p(∅)=Ω. If 0∈I, inclusion-minimality forces H₀≠Γ; hence f(∅) is a nonempty proper subset, so p(∅)≠∅. Similarly, if n∉I then p(Ω)=∅; if n∈I, H_n≠Γ forces f(Ω) to be nonempty proper, so p(Ω)≠Ω. At least one internal layer is outside I and is therefore already the complement map. For G=Γ choose I empty; in particular the nontrivial degree-two case is handled this way. Degree one has no instance under G≠1.

The word **sparse** refers only to the number of source-cardinality layers carrying symmetry constraints. It is not a bound on source orbits, payload bits, or storage demand. All retained layers may contain arbitrary output data. This establishes a start available for every original instance, not that unused layers suffice to encode the rest or remove all fixed points. Subsequent unrestricted constructions remain free to change every layer and output, discard the normal form, and forget symmetry-redundant data. Preserve the CFSG and published low-degree classification dependencies above; no new axiom or Lean implementation is asserted.

## Regression: a palette obstruction is not a cross-layer necessity theorem

This is a proved scope test, not an algorithm for unrestricted fixed-point-free representation.

Let Ω={a,b,c,d,e}, G=⟨(a b)⟩. Define p on singleton inputs by

- p({a})={a}, p({b})={b};
- p({c})=∅, p({d})=Ω, p({e})=Ω\{e};
- p(A)=Ω\A on every nonsingleton input.

Its four natural singleton-output classes are {a,b}, {c}, {d}, {e}, so Sym(p)=G. Its only function fixed points are {a},{b}, both movable by G. Only one source cardinality layer imposes any restriction.

If all nonsingleton rows remain complement and singleton outputs are restricted to ∅, Ω, or the input complement, any exact-G candidate would require a G-invariant three-colouring of these four G-orbits. Two orbits must receive the same colour. Swapping a point from each preserves that colour class but is not in G. Thus this restricted family has no exact candidate, even allowing arbitrary new colour assignments rather than a fixed palette merger.

Nevertheless the **same singleton layer** supports an exact fixed-point-free replacement:

- u({a})=u({b})=Ω;
- u({c})=∅;
- u({d})={c};
- u({e})={d};
- u(A)=Ω\A on every nonsingleton input.

Every row differs from its input. For the full-group upper bound, any coordinate symmetry preserves singleton inputs. The unique singleton with empty output forces c fixed; then the unique singleton with output {c} forces d fixed; the unique singleton with output {d} forces e fixed. Only a,b can be interchanged. Conversely their interchange preserves every row, so Sym(u)=G.

The successful witness changes the allowed output shapes, not the carrier or source ranks. It is therefore incorrect to report the palette failure as proving that extra layers, preservation of the old fixed-point set, or a new provenance mechanism are necessary. Restore the freedoms in the original existence problem before selecting a successor obligation. Preserve the negative and positive witnesses together when using this as a regression test; neither settles the unrestricted general theorem.

## Verification and workflow gates

1. Derive and freeze the mathematical requirement before consulting old project methods when the user asks for independent exploration. Once a candidate bridge is explicit, seek its exact classical source rather than repeatedly delegating equivalent conditional obligations.
2. Upgrade μ′ to μ using Whiston's equality case, never by notation alone.
3. Do not add a common nonidentity element to an independent set and assume ordinary independence survives. Nor does failure of a shorter-sequence replacement rule refute the critical relative theorem.
4. Preserve small-degree provenance. Extending a theorem's range requires actual exceptional-case deductions; a cited author's computer-assisted classification is different from executing a new verification.
5. Keep deep dependencies visible. A short Boolean argument using CFSG-dependent group theory is not an elementary proof of the whole theorem.
6. Distinguish mathematical acceptance, formal implementation, and production replacement. An independent review is useful only after the parent checks its actual proof and incorporates the necessary boundary arguments into the deliverable.
7. State the result with natural mathematical names: a function has fixed points, each moved by some group element (∀A∃g). This does not mean one g moves them all, nor does it imply the separate fixed-point-free representation or a four-way classification.
