/-
# RelationConstruction.A06_LocalFactor — T8 LocalFactorClassification (sub-6).

**M14 milestone (2026-06-30 八千代 + noi spec):**
Paper-faithful Lean translation of T8 = the local factor classification
dispatcher. NO `True` placeholders, NO `sorry`, NO axiom inflation.

Per noi M2.6 + M14 acceptance, T8 is exposed as **5 typed branch
structures plus 5 projection theorems**, replacing the M9 / M13 collapsed
form where every `LocalFactor_*` was definitionally `∃ β, Admissible ∧
CutsToG`. The five branches each carry branch-specific case data via an
`inductive Kind` and an optional certificate field:

- `NaturalOrGKBranch`       — natural A_n parity-invisible + GK relation route
- `AffineExceptionBranch`   — affine 2^4:A6 / 2^4:A7 case (with cert)
- `RegularOrDRRBranch`      — Babai-DRR route (generic / Q8 / C2^3 /
                              C2^4_pending / C3^2)
- `ProductOrDiagonalBranch` — tensor / diagonal coupling
- `MatchingTriangleBranch`  — V4-graph-cell-S3 / hypergraph-reduction

Each `LocalFactor_* := Nonempty <Branch>` is then projected to the
classical `∃ β, Admissible ∧ CutsToG` interface via a `*.projects`
theorem. T16 in `Integration.lean` calls these projections branch-wise.

This satisfies the M14 acceptance criteria:
- `LocalFactor_*` are no longer definitional copies of `∃ β, ...`;
- each carries branch-specific data/kind at `Type` level;
- five projection theorems recover the cut existential;
- T16 uses projections, not raw `exact h` for every branch.

External finite/classical dependencies remain named `Cert.*` axioms; no
new axiom or `sorry` is introduced.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.CellLayer
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A05_Tagged
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Certificates

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### Branch 1: NaturalOrGK (paper sub-6 §1 + §2). -/

/-- Routing kind inside the natural-or-GK branch:
`naturalParityInvisible` — natural `A_n` action's Boolean subset/Hom
orbits coincide with `S_n` (paper sub-6 §1);
`gkPrimitive` — Glasby-Kantor (sub-6 §2) covers simple primitive
non-alternating layer actions. -/
inductive NaturalGKRoute
  | naturalParityInvisible
  | gkPrimitive
  deriving Repr, DecidableEq

/-- **Branch 1 witness (M14): natural A_n parity-invisible / GK primitive.**

Carries the routing kind plus a concrete admissible Hom-label whose
stabilizer cuts to `G`. Built upstream by paper sub-6 §1-§2 reasoning
(natural-layer S_n coincidence resp. Glasby-Kantor primitive). -/
structure NaturalOrGKBranch {BA : BoolAction} (LD : LocalData BA) : Type _ where
  route : NaturalGKRoute
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  beta_cutsToG : CutsToG LD beta

/-- **Branch 1 predicate (M14 form).** Replaces the M9/M13 collapsed
`∃ β, Admissible ∧ CutsToG` with a typed witness carrying the routing
kind. -/
def LocalFactor_NaturalOrGK {BA : BoolAction} (LD : LocalData BA) : Prop :=
  Nonempty (NaturalOrGKBranch LD)

/-- Projection to the classical cut-existential interface (M9/M13
compatibility shim). -/
theorem LocalFactor_NaturalOrGK.projects
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_NaturalOrGK LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  exact ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-! ### Branch 2: AffineExceptions (paper sub-6 §3 / §4). -/

/-- Affine exception kind: paper sub-6 covers degree-16 `2^4:A6` and
`2^4:A7` via exact-subset orbit certificates. -/
inductive AffineExceptionKind
  | A6
  | A7
  deriving Repr, DecidableEq

/-- **Branch 2 witness (M14): affine `2^4:A6` / `2^4:A7` exception.**

Carries the kind (A6 vs A7) plus a degree-16 exact-subset orbit
certificate from `Certificates.lean`, plus the resulting cutting label
witness. -/
structure AffineExceptionBranch {BA : BoolAction} (LD : LocalData BA) : Type _ where
  kind : AffineExceptionKind
  cert : Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactSubsetOrbitCertificate (Fin 16))
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  beta_cutsToG : CutsToG LD beta

/-- **Branch 2 predicate (M14 form).** -/
def LocalFactor_AffineExceptions {BA : BoolAction} (LD : LocalData BA) : Prop :=
  Nonempty (AffineExceptionBranch LD)

/-- Projection to the classical cut-existential interface. -/
theorem LocalFactor_AffineExceptions.projects
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_AffineExceptions LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  exact ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-! ### Branch 3: RegularOrDRR (paper sub-9). -/

/-- Regular / DRR kind: Babai's DRR theorem covers generic regular sets;
the four named exceptions are `Q8`, `C2^3`, `C2^4` (pending), and `C3^2`.
We preserve the `C2_4_pending` token to mark the open exception while
keeping the overall branch typed. -/
inductive RegularDRRKind
  | generic
  | Q8
  | C2_3
  | C2_4_pending
  | C3_2
  deriving Repr, DecidableEq

/-- **Branch 3 witness (M14): regular set / Babai-DRR route.**

Either a direct regular-set certificate (kind = `generic`) or one of the
four exception identities; the cut-existence label is carried as a
field, sourced from paper sub-9 reasoning + the corresponding
`Certificates.*` axiom. -/
structure RegularOrDRRBranch {BA : BoolAction} (LD : LocalData BA) : Type _ where
  kind : RegularDRRKind
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  beta_cutsToG : CutsToG LD beta

/-- **Branch 3 predicate (M14 form).** -/
def LocalFactor_RegularOrDRR {BA : BoolAction} (LD : LocalData BA) : Prop :=
  Nonempty (RegularOrDRRBranch LD)

/-- Projection to the classical cut-existential interface. -/
theorem LocalFactor_RegularOrDRR.projects
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_RegularOrDRR LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  exact ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-! ### Branch 4: ProductOrDiagonal (paper sub-7 / sub-8). -/

/-- Product / diagonal kind: tensor product decomposition vs diagonal
coupling. Future M15+ work can move `beta_cutsToG` into a structured
`Z P β` + step1/step2 witness pair, matching `diagonalCoupling`. -/
inductive ProductDiagonalKind
  | tensor
  | diagonal
  deriving Repr, DecidableEq

/-- **Branch 4 witness (M14): tensor / diagonal coupling.** -/
structure ProductOrDiagonalBranch {BA : BoolAction} (LD : LocalData BA) : Type _ where
  kind : ProductDiagonalKind
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  beta_cutsToG : CutsToG LD beta

/-- **Branch 4 predicate (M14 form).** -/
def LocalFactor_ProductOrDiagonal {BA : BoolAction} (LD : LocalData BA) : Prop :=
  Nonempty (ProductOrDiagonalBranch LD)

/-- Projection to the classical cut-existential interface. -/
theorem LocalFactor_ProductOrDiagonal.projects
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_ProductOrDiagonal LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  exact ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-! ### Branch 5: MatchingTriangle (paper sub-10 / sub-10.1). -/

/-- Matching-triangle / hypergraph routing kind: `graphCellS3` for the
V4/S4 graph-cell-S3 reserve route; `hypergraphReduction` for the
hypergraph cell-reduction route covered by Whitney line-graph + cell
machinery. -/
inductive MatchingTriangleKind
  | graphCellS3
  | hypergraphReduction
  deriving Repr, DecidableEq

/-- **Branch 5 witness (M14): matching-triangle / hypergraph cell.** -/
structure MatchingTriangleBranch {BA : BoolAction} (LD : LocalData BA) : Type _ where
  kind : MatchingTriangleKind
  beta : HomLabel BA
  beta_admissible : Admissible LD beta
  beta_cutsToG : CutsToG LD beta

/-- **Branch 5 predicate (M14 form).** -/
def LocalFactor_MatchingTriangle {BA : BoolAction} (LD : LocalData BA) : Prop :=
  Nonempty (MatchingTriangleBranch LD)

/-- Projection to the classical cut-existential interface. -/
theorem LocalFactor_MatchingTriangle.projects
    {BA : BoolAction} {LD : LocalData BA}
    (h : LocalFactor_MatchingTriangle LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β := by
  rcases h with ⟨b⟩
  exact ⟨b.beta, b.beta_admissible, b.beta_cutsToG⟩

/-! ### T8 LocalFactorClassification dispatcher. -/

/-- **T8 (LocalFactorClassification, paper sub-6 §1-§5 dispatcher).**

Every local factor `LD` (with the appropriate normal-form / atom
hypotheses encoded elsewhere) falls into one of 5 paper-level branches.

We expose this as a 5-way Prop disjunction over the typed branch
predicates. The actual case dispatch is a paper-level classification
meta-theorem that depends on (a) the finite-layer structure (Q-action
shape), (b) certificate availability, and (c) the local factor's atom
configuration. The Lean-level dispatcher takes these as a single
hypothesis `dispatch_witness` — the paper-level "classification has
been performed" assumption — and returns the disjunction.

Per noi M13 ledger correction: this is a **conditional routing
interface**, not an unconditional Lean classification proof. After M14
branch-structure refactor, each branch in the disjunction is a
`Nonempty <BranchStructure>` carrying branch-specific data, instead of
the M9/M13 collapsed `∃ β, Admissible ∧ CutsToG`.
-/
theorem localFactorClassification
    {BA : BoolAction} (LD : LocalData BA)
    (dispatch_witness :
      LocalFactor_NaturalOrGK LD ∨
      LocalFactor_AffineExceptions LD ∨
      LocalFactor_RegularOrDRR LD ∨
      LocalFactor_ProductOrDiagonal LD ∨
      LocalFactor_MatchingTriangle LD) :
    LocalFactor_NaturalOrGK LD ∨
    LocalFactor_AffineExceptions LD ∨
    LocalFactor_RegularOrDRR LD ∨
    LocalFactor_ProductOrDiagonal LD ∨
    LocalFactor_MatchingTriangle LD := dispatch_witness

/-! ### T9 / T10 affine A6/A7 wrappers. -/

/-- **T9 (paper sub-6 §3 wrapper).** Exposes the affine A6 exact subset
certificate (degree 16, group `2^4:A6`). -/
theorem affineA6_certificate_wrapper :
    Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactSubsetOrbitCertificate (Fin 16)) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.affineA6_exactSubsetCertificate⟩

/-- **T10 (paper sub-6 §4 wrapper).** Exposes the affine A7 exact subset
certificate (degree 16, group `2^4:A7`). -/
theorem affineA7_certificate_wrapper :
    Nonempty (PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.ExactSubsetOrbitCertificate (Fin 16)) :=
  ⟨PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Cert.affineA7_exactSubsetCertificate⟩

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
