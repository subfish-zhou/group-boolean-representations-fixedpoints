/-
# FixedPointFree/Cert.lean — Layer 2 certificate structures (first slice: HomPairCert)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 (W3 landing, after noi audit approving narrow first slice)
Trigger: Noi 2026-07-02 audit (`2026-07-02-noi-audit-yachiyo-fixedPointFree-layer1-complete.md`)
locked Layer 2 split = 5 certificate types by cert type (not classification case).
Narrow first slice per noi §7: real `RecoverableActiveBaseSelection` structure
(Definitions.lean) + **HomPairCert only** (this file) + conversion axiom
(Routing.lean) + `QCertBranch` inductive with `homPair` only (Routing.lean).

## What this file provides

- `orbitPairGraph G A B` : the ordered orbital graph
  `{ (A^g, B^g) | g ∈ G } ⊆ BoolSeq n × BoolSeq n`
- `preservesPairwise Γ σ` : σ maps every pair `(p.1, p.2) ∈ Γ` to `(p.1^σ, p.2^σ) ∈ Γ`
- `graphStabIn U Γ` : the subgroup of `U` bijectively preserving `Γ` under pairwise action
- `HomPairCert G` : Noi §5.2 spec — ordered Boolean pair `(A, B)` with exact
  stabilizer `G` and FixedPointFree/active conditions on the orbital graph

Follows noi §5.2 field list exactly. Rejects field aliasing / relaxed
signatures for clean Layer 2 reference.

## Not in this file

- `homPair_to_recoverable` conversion → `Routing.lean`
- other cert types (RelationDomain, RegularDRR, FiniteStabilizer,
  TensorDiagonalAssembly) → future slices per noi §5.1 / §5.3 / §5.4 / §5.5
-/

import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Section G — orbit pair graph (reuses `preservesPairwise` / `graphStabIn` from Definitions.lean) -/

/-- Ordered orbital graph `Γ_{A,B}^G = { (A^g, B^g) | g ∈ G }`. -/
def orbitPairGraph (G : Subgroup (Equiv.Perm (Fin n))) (A B : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  { p | ∃ g : G, p = (A.rightAct (g : Equiv.Perm (Fin n)),
                       B.rightAct (g : Equiv.Perm (Fin n))) }

/-! ## Section H — `HomPairCert` structure (Noi §5.2) -/

/-- **`HomPairCert G`** (Noi §5.2) — an ordered Boolean pair `(A, B)` whose
`G`-orbital pair graph has exact stabilizer `G` inside the outside part, plus
FixedPointFree/active conditions.

Field-for-field per noi §5.2 spec:

| Field | Meaning |
|---|---|
| `A B` | the two Boolean subsets |
| `wellDefined` | equal source translates imply equal target translates (label is a function) |
| `fixedPointFree` | `A^g ≠ B^g` for every `g ∈ G` (no fixed point in the pair label) |
| `active` | target orbit is outside `F_G` |
| `graphStab_exact` | exact stabilizer condition: `graphStabIn (outsideStab G) (orbitPairGraph G A B) = G` |

**Layer 2 status**: field list is minimal for reference. Downstream axiom
`homPair_to_recoverable` (Routing.lean) uses these fields to produce a
`RecoverableActiveBaseSelection G` witness. Layer 3 refinement will discharge
`graphStab_exact` from a compact upper-bound certificate for concrete cases
(`C₅, PSL(2,8), Q₈, C₂³, C₃², C₂⁴, V₄` per Noi handoff §4). -/
structure HomPairCert (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- Source Boolean subset (encoded as a `BoolSeq n`). -/
  A : BoolSeq n
  /-- Target Boolean subset (encoded as a `BoolSeq n`). -/
  B : BoolSeq n
  /-- **Well-defined**: equal source translates ⇒ equal target translates. -/
  wellDefined : ∀ g h : G, A.rightAct (g : Equiv.Perm (Fin n))
                         = A.rightAct (h : Equiv.Perm (Fin n))
                       → B.rightAct (g : Equiv.Perm (Fin n))
                       = B.rightAct (h : Equiv.Perm (Fin n))
  /-- **FixedPointFree**: `A^g ≠ B^g` for every `g ∈ G`. -/
  fixedPointFree : ∀ g : G, A.rightAct (g : Equiv.Perm (Fin n))
              ≠ B.rightAct (g : Equiv.Perm (Fin n))
  /-- **Active**: `B^g ∉ F_G` for every `g ∈ G`. Since `B^g` ranges over one
  `G`-orbit and `F_G` is `G`-invariant, this `∀`-form is equivalent to
  Noi §1.2 `∃`-form under `G`-equivariance + orbit transitivity, and gives
  simpler downstream discharge (no propagation lemma needed). -/
  active : ∀ g : G, B.rightAct (g : Equiv.Perm (Fin n)) ∉ fullyFixed G
  /-- **Exact stabilizer**: the graph stabilizer of the ordered orbital pair
  graph, taken inside `outsideStab G`, is exactly `G`. This is the key
  recoverability content. -/
  graphStab_exact : graphStabIn (outsideStab G) (orbitPairGraph G A B) = G

/-! ## Section RD — `RelationDomainCert` (Noi §5.1)

Complement-domain certificate: a `G`-invariant Boolean relation `D ⊆ P(Ω)`
avoiding trivial fixed points, whose complement-based label
`x ↦ x.complement` (on `D`) has exact stabilizer `G`.

Follows noi §5.1 field spec with `D_invariant` included per noi's
recommendation ("cheap and semantically correct"). -/

/-- The graph of the complement label on domain `D ⊆ BoolSeq n`:
`{ (x, x.complement) | x ∈ D }`. -/
def complementDomainGraph (D : Set (BoolSeq n)) :
    Set (BoolSeq n × BoolSeq n) :=
  { p | p.1 ∈ D ∧ p.2 = p.1.complement }

/-- **`RelationDomainCert G`** (Noi §5.1 W4 + §6 W9 label-cover augmentation)
— Boolean relation domain with complement-label exact stabilizer condition,
plus explicit finite label cover (W9) so Layer 3 discharge can proceed
without proving finite orbit decomposition of arbitrary `D`.

Field list per noi §5.1 (raw domain) + noi §6.1 (label cover):

| Field | Meaning |
|---|---|
| `D` | Boolean relation domain (Set (BoolSeq n)) |
| `D_invariant` | D is G-invariant under rightAct |
| `D_outside` | D avoids F_G |
| `complement_fixedPointFree` | x ≠ x.complement on D (automatic under NeZero n) |
| `complement_outside` | x.complement ∉ F_G on D |
| `labels` (W9) | finite label cover of the complement graph |
| `labels_nonempty` (W9) | labels ≠ [] |
| `labels_disjoint` (W9) | sourcePairwiseDisjoint labels |
| `selected_eq_complementDomain` (W9) | selectedGraph labels = complementDomainGraph D |
| `graphStab_exact` | complement graph stabilizer inside outsideStab G = G |

Note: raw fields `D_invariant / D_outside / complement_fixedPointFree / complement_outside`
are kept for mathematical documentation and future derivation of `labels`
from `D` (finite orbit decomposition), but are not consumed by the Layer 3
conversion theorem `relationDomain_to_recoverable_from_cert`. -/
structure RelationDomainCert (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- The Boolean relation domain. -/
  D : Set (BoolSeq n)
  /-- `D` is `G`-invariant under `rightAct`. -/
  D_invariant : ∀ g : G, ∀ x, x ∈ D ↔ x.rightAct (g : Equiv.Perm (Fin n)) ∈ D
  /-- `D` avoids the trivially fixed reservoir `F_G`. -/
  D_outside : ∀ x, x ∈ D → x ∉ fullyFixed G
  /-- Complement label is FixedPointFree on `D`. -/
  complement_fixedPointFree : ∀ x, x ∈ D → x.complement ≠ x
  /-- Complement label targets avoid `F_G` on `D`. -/
  complement_outside : ∀ x, x ∈ D → x.complement ∉ fullyFixed G
  /-- **W9 label cover**: finite family of `ActiveFixedPointFreeLabel G` covering the
  complement graph. -/
  labels : List (ActiveFixedPointFreeLabel G)
  /-- W9: labels are non-empty. -/
  labels_nonempty : labels ≠ []
  /-- W9: label sources are pairwise disjoint. -/
  labels_disjoint : sourcePairwiseDisjoint labels
  /-- W9: selected graph equals the complement domain graph. -/
  selected_eq_complementDomain :
    selectedGraph labels = complementDomainGraph D
  /-- Exact stabilizer of the complement-domain graph inside `outsideStab G`. -/
  graphStab_exact :
    graphStabIn (outsideStab G) (complementDomainGraph D) = G

/-! ## Section RG — `RegularDRRCert` (Noi §5.3, Lean-light wrapper) -/

/-- **`RegularDRRCert G`** (Noi §5.3, Lean-light) — wraps `HomPairCert`.

The mathematical DRR-to-Hom conversion is `A = {base}, B = {base} ∪ S`
where `Cay(H, S)` is a DRR. Rather than encoding `Cay`/`IsRegularAction`
directly in Lean, we take a `HomPairCert` field and let the caller supply
the reduction externally per Noi §5.3 recommendation ("Do not introduce
`IsRegularAction` yet unless already convenient").

Later `RegularDRRCert` can be expanded into explicit Cayley data
(`isRegular : IsRegularAction G`, `cayleyData`, `drrCitation`) and a
theorem producing `HomPairCert`; for W4 the wrapper is enough. -/
structure RegularDRRCert (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- The `HomPairCert` obtained by DRR-to-Hom reduction. -/
  homPair : HomPairCert G

/-! ## Section OP-multi — orbital union graph over multiple pairs -/

/-- The `G`-orbit of the source component of a source-target pair. -/
def sourceOrbitOfPair (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) : Set (BoolSeq n) :=
  { x | ∃ g : G, x = p.1.rightAct (g : Equiv.Perm (Fin n)) }

/-- **Concrete pairwise-disjoint sources predicate** for pair-based finite
certificates (Noi §4 W4 audit + §6.1 W7 audit): every pair of distinct
pairs has disjoint source `G`-orbits.

Concrete replacement for `FiniteStabilizerCert.sourcePairwiseDisjoint_pairs`
(which was abstract `Prop` at W4). Pinned at W8 per noi §6.1 direction. -/
def pairSourcesDisjoint (G : Subgroup (Equiv.Perm (Fin n)))
    (pairs : List (BoolSeq n × BoolSeq n)) : Prop :=
  ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    Disjoint (sourceOrbitOfPair G p) (sourceOrbitOfPair G q)

/-! ## Section FS — `FiniteStabilizerCert` (Noi §5.4, multi-pair from start) -/

/-- The orbital union graph induced by a list of source-target pairs:

```
⋃ (A, B) ∈ pairs, orbitPairGraph G A B
```

Used by `FiniteStabilizerCert.graphStab_exact`. -/
def orbitalUnionGraph (G : Subgroup (Equiv.Perm (Fin n)))
    (pairs : List (BoolSeq n × BoolSeq n)) :
    Set (BoolSeq n × BoolSeq n) :=
  { p | ∃ q ∈ pairs, p ∈ orbitPairGraph G q.1 q.2 }

/-- **`FiniteStabilizerCert G`** (Noi §5.4, W8 concrete disjoint pin) —
multi-pair finite orbital certificate. Covers `C₂³` (2-pair repair)
plus 1-pair certs `C₅, PSL(2,8), Q₈, C₃², C₂⁴, V₄` via singleton `pairs`
list.

**W8 change**: `sourcePairwiseDisjoint_pairs` pinned from abstract `Prop`
to concrete `pairSourcesDisjoint G pairs` per noi §6.1. -/
structure FiniteStabilizerCert (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- Source-target pairs list. -/
  pairs : List (BoolSeq n × BoolSeq n)
  /-- Non-empty family. -/
  nonempty_pairs : pairs ≠ []
  /-- Each pair `(A, B)` is well-defined as a `G`-label. -/
  pair_wellDefined :
    ∀ q ∈ pairs, ∀ g h : G,
      q.1.rightAct (g : Equiv.Perm (Fin n)) = q.1.rightAct (h : Equiv.Perm (Fin n))
    → q.2.rightAct (g : Equiv.Perm (Fin n)) = q.2.rightAct (h : Equiv.Perm (Fin n))
  /-- Each pair is FixedPointFree along its orbit. -/
  pair_fixedPointFree : ∀ q ∈ pairs, ∀ g : G,
    q.1.rightAct (g : Equiv.Perm (Fin n))
    ≠ q.2.rightAct (g : Equiv.Perm (Fin n))
  /-- Each pair is active (target avoids `F_G` along its orbit). -/
  pair_active : ∀ q ∈ pairs, ∀ g : G,
    q.2.rightAct (g : Equiv.Perm (Fin n)) ∉ fullyFixed G
  /-- Source `G`-orbits are pairwise disjoint (W8 concrete pin per noi §6.1). -/
  sourcePairwiseDisjoint_pairs : pairSourcesDisjoint G pairs
  /-- Exact stabilizer of the orbital union graph inside `outsideStab G`. -/
  graphStab_exact :
    graphStabIn (outsideStab G) (orbitalUnionGraph G pairs) = G

/-! ## Section TD — `TensorDiagonalAssemblyCert` (Noi §5.5, coarse pre-assembled) -/

/-- **`TensorDiagonalAssemblyCert G`** (Noi §5.5, coarse) — pre-assembled
Tensor / Diagonal package output as a ready `List (ActiveFixedPointFreeLabel G)` with
disjoint sources and exact residual-graph stabilizer.

Later expansion may expose component groups / coupling maps
(`components, componentSelections, assemblyData`), but W4 packages the
B2 Tensor/Diagonal result as already-assembled label family per Noi §7. -/
structure TensorDiagonalAssemblyCert (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- Pre-assembled label family. -/
  assembledLabels : List (ActiveFixedPointFreeLabel G)
  /-- Non-empty family. -/
  nonempty_labels : assembledLabels ≠ []
  /-- Pairwise disjoint source domains. -/
  assembled_disjoint : sourcePairwiseDisjoint assembledLabels
  /-- Exact residual-graph stabilizer inside `outsideStab G`. -/
  assembled_exact :
    graphStabIn (outsideStab G) (residualGraphOf assembledLabels) = G

end PermGroupBoolean.FixedPointFree
