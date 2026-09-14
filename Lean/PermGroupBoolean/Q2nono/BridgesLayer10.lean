/-
# Q2nono/BridgesLayer10.lean — round 4 named paper obligation Prop packets

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:15
Trigger: codex round 4 三 workers 全 complete, wire the round-4 named
paper obligations as Lean Prop packets.

## Codex round 4 named obligations

From round 4a (NaturalOrGK):
- NaturalOrGK_BooleanFlagEmbedding
- GK_ConcreteCarrierOrCertificate
- NaturalOrGK_LabelEncoding

From round 4b (3 non-MT branches):
- AffineException_ExactCertificate
- CayleyKlein_HyperplaneRigidity
- BabaiDRR_Input
- ProductDiagonal_StructuralData

From round 4c (NF1-5):
- GlobalNormalFormProducer (raw representability → normal form)
- MultiAtomClassification (sub-2.1 scope: graph-cell/MT/hypergraph)
- BranchCutLayer2 (A14/A15 packaging → full derivations)

Each is exposed as an opaque `Prop` at the Lean level.

## Scope of this file

Layer 10 is a **naming layer only**: it declares the 10 additional paper
Prop obligations from codex round 4 as opaque predicates. The actual
mathematical content (~12K words) is in the round 4a/4b/4c output files.

Consumers can:
- Take these Props as hypotheses in their own theorems
- Axiomatize them for terminal closure (Layer 8-style)
- Prove them from finer paper data

The heavy branch-witness structures (`NaturalOrGKBranch`, `AffineExceptionBranch`,
etc.) are not re-derived here — they require concrete `HomLabel` + `route/kind`
+ `cert : Nonempty ExactSubsetOrbitCertificate` fields which are the actual
paper-side data these obligations encode.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.Q2nono.Q2B2.Basic
import PermGroupBoolean.Q2nono.BridgesLayer1
import PermGroupBoolean.Q2nono.BridgesLayer2
import PermGroupBoolean.Q2nono.BridgesLayer6

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open Q2B2 (BoolAction LocalData)

/-! ### Bundle D: NaturalOrGK branch obligations (round 4a) -/

/-- **[triangle paper]** For each NaturalOrGK subcase, expose a faithful
finite quotient carrier `P` and an injective equivariant embedding of the
initial-segment Boolean flag into the first faithful layer `Ω_0`.

Codex round 4a Section 4 states this obligation with concrete counterexample:
non-faithful CK carrier leaves kernel elements in `LD.H ∩ LabelStab(β)`. -/
opaque NaturalOrGK_BooleanFlagEmbedding
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** For every Cayley-Klein/GK exceptional reduction,
either supply the carrier `K ≤ Sym(Z)` with kernel exactly `LD.G` and the
flag cells above, or supply an equivalent finite Hom-pair /
finite-stabilizer certificate whose stabilizer calculation is exactly `LD.G`.

Codex round 4a Section 4 states this. Non-injective flag embedding is a
concrete counterexample: unresolved flag permutations survive. -/
opaque GK_ConcreteCarrierOrCertificate
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** The branch uses the existing cell-layer subset label
`β = L.labelOfSubset(S)`. If different HomLabel encoding is used, prove the
same stabilizer reduction for that encoding. -/
opaque NaturalOrGK_LabelEncoding
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle D aggregation: NaturalOrGK branch derived witness. -/
structure BundleD_NaturalOrGK {BA : BoolAction} (LD : LocalData BA) : Prop where
  embedding : NaturalOrGK_BooleanFlagEmbedding LD
  gkCarrier : GK_ConcreteCarrierOrCertificate LD
  encoding : NaturalOrGK_LabelEncoding LD

/-! ### Bundle E: 3 non-MT branch obligations (round 4b) -/

/-- **[triangle paper]** For each A.6/A.7 affine-exception local factor,
the branch supplies either the midpoint difference set Δ in the
one-dimensional case, or the affine / Cayley-Klein hyperplane pattern P
in the higher-dimensional case, with full Boolean orbit automorphism group
exactly `LD.G`.

Codex round 4b §1.1: midpoint labels `β_mid = ({-1,1} → {0})` for AGL(1,p).
The concrete stabilizer calculation `σ((a+b)/2) = (σa+σb)/2` forces σ
affine. -/
opaque AffineException_ExactCertificate
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** In the A.7 Cayley-Klein sub-branch, the orbit of
the chosen geometric hyperplane is rigid under incidence: preserving
incidence forces preservation of the geometry, hence `Aut = LD.G`. -/
opaque CayleyKlein_HyperplaneRigidity
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** For every finite regular group outside Q8, C2^2,
C2^3, C2^4, and C3^2, there is a directed Cayley connection set S whose
automorphism group is the right regular group. The listed exceptions
require explicit finite Hom-certificates.

Codex round 4b §2.2: DRR `β = ({1} → {1}∪S)` whose Hom-orbit equals directed
Cayley graph with right-regular automorphism group (Babai-Godsil-Hetyei
theorem). -/
opaque BabaiDRR_Input
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** The ProductOrDiagonal classifier supplies the actual
factor witnesses β_i in the tensor case, and the smaller factor witness β_0
plus faithful diagonal embedding data in the diagonal case.

Codex round 4b §3: tensor factors box product `(X_1 → Y_1) ⊠ (X_2 → Y_2)`,
diagonal factors via projection label. -/
opaque ProductDiagonal_StructuralData
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle E aggregation: 3 non-MT branches derived witnesses. -/
structure BundleE_ThreeBranches {BA : BoolAction} (LD : LocalData BA) : Prop where
  affineCert : AffineException_ExactCertificate LD
  ckRigidity : CayleyKlein_HyperplaneRigidity LD
  babaiDRR : BabaiDRR_Input LD
  productDiag : ProductDiagonal_StructuralData LD

/-! ### Bundle F: NF1-5 external construction seams (round 4c) -/

/-- **[triangle paper]** Raw B2 residual component automatically admits the
normal form given standard local Boolean-Hom hypotheses + reserve
normalization. -/
opaque GlobalNormalFormProducer
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** The unrestricted VisibleMinimalInvolutionsLemma
needs atom-action classification: graph-cell, matching-triangle, or
hypergraph reduction (sub-2.1 scope). -/
opaque MultiAtomClassification
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** Product/Diagonal (A14) and MatchingTriangle (A15)
branch cuts are full Layer-1 derivations, not merely named-hypothesis
packaging. -/
opaque BranchCutLayer2
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle F aggregation: 3 NF external seams. -/
structure BundleF_NFExternalSeams {BA : BoolAction} (LD : LocalData BA) : Prop where
  globalProducer : GlobalNormalFormProducer LD
  multiAtom : MultiAtomClassification LD
  branchCut : BranchCutLayer2 LD

/-! ### Layer 10 grand aggregation -/

/-- **All-branch packet**: bundles D, E, F together as the full "round 4
paper obligations" aggregate. -/
structure AllBranchPacket {BA : BoolAction} (LD : LocalData BA) : Prop where
  bundleD : BundleD_NaturalOrGK LD
  bundleE : BundleE_ThreeBranches LD
  bundleF : BundleF_NFExternalSeams LD

end PermGroupBoolean.Q2nono
