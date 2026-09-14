/-
# RelationConstruction.A12_RegularCellCut — honest regular-branch closure (八千代 2026-06-30).

**Honesty-upgrade milestone (子鱼 directive 2026-06-30):**

The M14 branch structures (`A06_LocalFactor.lean`) expose every
`LocalFactor_*` as `Nonempty <Branch>` where the branch carries a **raw
field** `beta_cutsToG : CutsToG LD beta`. That means constructing a
branch witness requires *assuming* the cut — the substantive
"this local factor really has a tier-1 cut" content is injected as a
hypothesis, not proved.

This file closes that gap **for the regular cell case** by routing the
cut through `T4 atomActionLift_regular` (a real proof) instead of a raw
field. Concretely:

```text
SeparatedFirstFaithfulLayer L  (real cell-layer structure data)
+ S : Finset L.Ω0              (a subset of the Q-set)
+ L.IsQRegular S              (the Q-stabilizer of S lands in G —
                               a concrete group-theoretic condition,
                               strictly weaker and checkable, NOT
                               "assume a cut exists")
  ⇒ CutsToG LD (labelOfSubset S)   (PROVED by T4 via T3, no raw field)
```

`IsQRegular S := ∀ h : LD.H, L.qSetwise h S = S → (h : BA.K0) ∈ LD.G`
is the honest paper sub-4 hypothesis (regular set has trivial
Q-stabilizer modulo G). T4 turns it into a real `CutsToG` proof through
the cell-layer reduction T3 (`Enc` equivariance + injectivity).

**Scope honesty (no over-claim):** this only closes the *regular /
generic* branch of `RegularOrDRRBranch`. The four DRR exceptions
(Q8 / C2³ / C2⁴ / C3²) still get their cut from external Babai-DRR
literature certificates (`Certificates.lean` named axioms) — that is
the paper's own structure, not a Lean gap we can remove. The
Natural/GK, Affine, Product/Diagonal, and MatchingTriangle branches
likewise route through external classification results.

What this file *does* establish: there is now a genuine end-to-end
proof path `IsQRegular S ⇒ tier-1 cut ⇒ T16 conclusion` with **no raw
`beta_cutsToG` field and no unconsumed `_hNF` injection** anywhere on
the path. See `B2_reserveCover1_regularCell` for the end-to-end
statement.

NO `sorry`, NO `admit`, NO new `axiom`, NO new `opaque`, NO `True`
placeholder. Axiom cone is standard-only (T3/T4 carry no `Cert.*`
dependency).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.CellLayer
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace SeparatedFirstFaithfulLayer

variable {BA : BoolAction} {LD : LocalData BA} (L : SeparatedFirstFaithfulLayer LD)

/-- **Honest regular-cell cut witness.**

The real data needed to obtain a tier-1 cut in the regular case:
a subset `S ⊂ Ω0` whose Q-stabilizer is trivial modulo `G`
(`IsQRegular S`). This is **not** a raw cut assumption — it is the
concrete paper sub-4 regularity hypothesis, from which T4 derives the
cut by a genuine proof.

Compare with `RegularOrDRRBranch` (A06), whose `beta_cutsToG` field is a
raw injected cut. `RegularCellCut` carries no cut field; the cut is a
*theorem* (`RegularCellCut.cutsToG`). -/
structure RegularCellCut (L : SeparatedFirstFaithfulLayer LD) : Type _ where
  /-- The Q-set subset whose label `β_S = (Enc S, Enc S)` will cut. -/
  S : Finset L.Ω0
  /-- Regularity: the Q-stabilizer of `S` lands in `G` (paper sub-4). -/
  hReg : L.IsQRegular S

/-- The label cut out by a regular-cell witness: `β_S = (Enc S, Enc S)`. -/
def RegularCellCut.label (w : L.RegularCellCut) : HomLabel BA :=
  L.labelOfSubset w.S

/-- **Admissibility is a theorem** (source = target label). -/
theorem RegularCellCut.admissible (w : L.RegularCellCut) :
    Admissible LD (w.label L) :=
  L.labelOfSubset_admissible w.S

/-- **The cut is a theorem, not a field.**

`CutsToG LD β_S` is obtained from the regularity hypothesis `w.hReg`
via T4 (`atomActionLift_regular`), which in turn uses the cell-layer
reduction T3. No raw `beta_cutsToG` field is consumed. -/
theorem RegularCellCut.cutsToG (w : L.RegularCellCut) :
    CutsToG LD (w.label L) :=
  L.atomActionLift_regular w.S w.hReg

/-- **End-to-end existential from a regular-cell witness.**

The cut existential `∃ β, Admissible ∧ CutsToG` proved entirely from
`w.hReg` through T4/T3 — the honest regular-case closure. -/
theorem RegularCellCut.projects (w : L.RegularCellCut) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  ⟨w.label L, w.admissible L, w.cutsToG L⟩

end SeparatedFirstFaithfulLayer

/-! ### Bridge to the M14 branch interface. -/

/-- **Bridge: regular-cell witness → `RegularOrDRRBranch` (generic kind).**

Constructs the M14 branch structure from a real regular-cell witness.
The crucial difference from a hand-built `RegularOrDRRBranch`: the
`beta_cutsToG` field is filled by the **T4 proof**
`L.atomActionLift_regular w.S w.hReg`, not by a raw cut assumption.

This means any `LocalFactor_RegularOrDRR` obtained via this bridge has
its cut genuinely derived from `IsQRegular`, and T16's regular branch
on such a witness is end-to-end honest. -/
def RegularOrDRRBranch.ofRegularCell
    {BA : BoolAction} {LD : LocalData BA}
    (L : SeparatedFirstFaithfulLayer LD)
    (w : L.RegularCellCut) :
    RegularOrDRRBranch LD :=
  { kind := RegularDRRKind.generic
    beta := L.labelOfSubset w.S
    beta_admissible := L.labelOfSubset_admissible w.S
    beta_cutsToG := L.atomActionLift_regular w.S w.hReg }

/-- **Regular-cell witness ⇒ `LocalFactor_RegularOrDRR`.**

The honest construction of the regular branch predicate: the underlying
cut is proved from regularity, not assumed. -/
theorem LocalFactor_RegularOrDRR.ofRegularCell
    {BA : BoolAction} {LD : LocalData BA}
    (L : SeparatedFirstFaithfulLayer LD)
    (w : L.RegularCellCut) :
    LocalFactor_RegularOrDRR LD :=
  ⟨RegularOrDRRBranch.ofRegularCell L w⟩

/-! ### End-to-end honest closure of the regular case. -/

/-- **T16 regular case, end-to-end honest (no raw cut, no `_hNF` injection).**

Given the cell-layer structure `L` and a regular subset `S`
(`IsQRegular S`), there exists an admissible Hom-label cutting to `G`.

Unlike `B2_reserveCover1_of_localNormalForm` (whose `_hNF` is unconsumed
and whose dispatch witness carries raw `beta_cutsToG` fields), this
statement's **only** hypotheses are the genuine cell-layer data and the
regularity condition. The cut is proved through T4 → T3 → `Enc`
equivariance/injectivity, a fully closed chain with standard axiom cone.

This is the honest "regular local factor ⇒ tier-1 cut" theorem (paper
sub-4 main conclusion), with nothing injected. -/
theorem B2_reserveCover1_regularCell
    {BA : BoolAction} (LD : LocalData BA)
    (L : SeparatedFirstFaithfulLayer LD)
    (S : Finset L.Ω0) (hReg : L.IsQRegular S) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  ⟨L.labelOfSubset S, L.labelOfSubset_admissible S, L.atomActionLift_regular S hReg⟩

/-- **T16 regular case routed through the dispatcher.**

Same honest content as `B2_reserveCover1_regularCell`, but phrased to
show it factors through the M14 `LocalFactor_RegularOrDRR.projects`
dispatcher, demonstrating the branch interface is consistent with the
genuine T4 proof path. -/
theorem B2_reserveCover1_regularCell_viaBranch
    {BA : BoolAction} (LD : LocalData BA)
    (L : SeparatedFirstFaithfulLayer LD)
    (S : Finset L.Ω0) (hReg : L.IsQRegular S) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  LocalFactor_RegularOrDRR.projects
    (LocalFactor_RegularOrDRR.ofRegularCell L ⟨S, hReg⟩)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
