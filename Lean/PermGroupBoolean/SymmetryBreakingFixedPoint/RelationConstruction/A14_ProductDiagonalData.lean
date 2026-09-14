/-
# RelationConstruction.A14_ProductDiagonalData — honest ProductOrDiagonal branch packaging.

**A14 milestone (2026-06-30 八千代, noi A13-audit recommendation):**

Third Layer-② honesty upgrade (after A12 regular-cell, A13 product-split).
A14 packages the **exact hypotheses** of the existing T11 `tensorAssembly`
and T12 `diagonalCoupling` theorems into concrete data records, then fills
the `ProductOrDiagonalBranch.beta_cutsToG` field via those theorems instead
of taking a raw cut.

Per noi A13 audit ("ProductOrDiagonal is the most promising next A12/A13-style
target"): the safe unilateral move is to make record fields **exactly** the
hypotheses of the A07_A08 theorems minus the conclusion, and add constructors
that fill the branch's raw `beta_cutsToG` by the theorem output. This adds
**no new paper claim** — the substantive content still lives in the data
fields (which ARE the paper's T11/T12 hypotheses), but the cut is now
*derived* from those fields by the engine theorem rather than asserted.

NOTE on noi's elaborate sketch: noi's spec sketched a richer
`TensorProductCutData` with `L1 L2 / beta1 beta2 / recursion`. Per noi's own
caveat ("don't invent the fields blindly: read A07_A08 theorem signatures and
make the record fields exactly their hypotheses minus the conclusion"), A14
takes the **conservative** reading: fields = exact `tensorAssembly` /
`diagonalCoupling` hypotheses. No invented sub-factor recursion. This keeps
the closure honest and minimal; a richer recursive product decomposition can
be a later milestone if the paper needs it.

## Surfaces added

1. `TensorProductCutData LD` — the exact hypotheses of `tensorAssembly`
   (`Z`, `beta`, `hZH : Z = LD.H`, `beta_adm`, `LK : Z ⊓ LabelStab beta = LD.G`).
2. `DiagonalCouplingData LD` — the exact hypotheses of `diagonalCoupling`
   plus `hZH : Z = LD.H` and `beta_adm` (needed to convert the
   `Z ⊓ LabelStab = G` conclusion into the branch's `CutsToG = H ⊓ LabelStab = G`
   and to fill `beta_admissible`).
3. `TensorProductCutData.cutsToG` / `DiagonalCouplingData.cutsToG` — the cut
   existential, proved through T11 / T12.
4. `ProductOrDiagonalBranch.ofTensorData` / `.ofDiagonalData` — branch
   constructors filling `beta_cutsToG` with the T11 / T12 proof (no raw field).
5. `LocalFactor_ProductOrDiagonal.ofTensorData` / `.ofDiagonalData` — bridge
   to the branch predicate.
6. `B2_reserveCover1_productDiagonal_ofTensor` / `_ofDiagonal` — end-to-end
   cut existentials from the data records.

## A14 ledger seam

This is the **third Layer-② crack** closed. Like A12/A13:
- it does NOT prove that every product/diagonal local factor supplies such
  data — that remains paper-side classification (Layer ②);
- it DOES replace the raw `beta_cutsToG` field with a theorem-derived cut once
  the (paper-faithful) T11/T12 hypotheses are supplied as data.

**Honesty scope (per noi A14 audit):** A14 is a **Layer②-refinement /
named-hypothesis packaging closure**, NOT a full Layer① mathematical closure
of the product/diagonal classification. T11 `tensorAssembly` still carries the
kill equation `LK : Z ⊓ LabelStab beta = LD.G` (essentially the target equality
after the reserve link), and T12 `diagonalCoupling` still carries the
substantive `step1`/`step2` containments. So the branch is **less fake and more
inspectable** — the single opaque `beta_cutsToG` is replaced by named paper
hypotheses and a theorem-derived cut — but it is **not globally closed**. The
cut is derived from explicit paper hypotheses; those hypotheses still carry the
product/diagonal content as injected data.

`#print axioms` for every new declaration shows only the Lean kernel standard
`[propext, Classical.choice, Quot.sound]` — no project-local axiom inflation,
no `Cert.*` dependency. (Standard cone confirms no hidden axiom; it does NOT by
itself certify Layer① engine-level proof — the T11/T12 hypotheses remain
injected data, see the honesty scope above.)
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A07_A08_Assembly

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A14.1 : TensorProductCutData (exact T11 hypotheses). -/

/-- **A14.1 — TensorProductCutData (paper sub-7 §5, T11 hypothesis package).**

The exact hypotheses of `tensorAssembly` packaged as a record:
- `Z` : the product-reserve stabilizer `Stab_{K0}(A)`;
- `beta` : the product Hom-label;
- `hZH : Z = LD.H` : the reserve stabilizer equals the local `H`;
- `beta_adm : Admissible LD beta`;
- `LK : Z ⊓ LabelStab beta = LD.G` : the typed-split kill condition (paper
  §5 merges the §2-§4 decomposition into exactly this).

Fields are precisely the `tensorAssembly` arguments minus the conclusion. -/
structure TensorProductCutData {BA : BoolAction} (LD : LocalData BA) : Type _ where
  Z : Subgroup BA.K0
  beta : HomLabel BA
  hZH : Z = LD.H
  beta_adm : Admissible LD beta
  LK : Z ⊓ LabelStab beta = LD.G

/-- **A14.1 cut**: a `TensorProductCutData` yields the cut existential, proved
through T11 `tensorAssembly`. -/
theorem TensorProductCutData.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    (d : TensorProductCutData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  ⟨d.beta, tensorAssembly LD d.Z d.beta d.hZH d.beta_adm d.LK⟩

/-! ### A14.2 : DiagonalCouplingData (exact T12 hypotheses + reserve link). -/

/-- **A14.2 — DiagonalCouplingData (paper sub-8 §2, T12 hypothesis package).**

The exact hypotheses of `diagonalCoupling`, plus two fields needed to land
in the branch:
- `Z`, `P` : reserve stabilizer and split product envelope;
- `beta` : the product label;
- `hZH : Z = LD.H` : reserve link, needed to convert the T12 conclusion
  `Z ⊓ LabelStab beta = LD.G` into `CutsToG LD beta = LD.H ⊓ LabelStab beta = LD.G`;
- `beta_adm : Admissible LD beta` : needed for the branch's `beta_admissible`
  field (T12 does not produce admissibility);
- `hGsubP`, `step1`, `step2`, `hG_in_LStab`, `hG_in_Z` : the exact remaining
  `diagonalCoupling` hypotheses.

`hZH` and `beta_adm` are the only fields beyond the literal `diagonalCoupling`
signature; both are paper-honest (the diagonal coupling is taken at the
`H`-reserve, and admissibility of the label is a standing branch requirement). -/
structure DiagonalCouplingData {BA : BoolAction} (LD : LocalData BA) : Type _ where
  Z : Subgroup BA.K0
  P : Subgroup BA.K0
  beta : HomLabel BA
  hZH : Z = LD.H
  beta_adm : Admissible LD beta
  hGsubP : LD.G ≤ P
  step1 : ∀ u : BA.K0, u ∈ Z → u ∈ LabelStab beta → u ∈ P
  step2 : ∀ u : BA.K0, u ∈ P → u ∈ LabelStab beta → u ∈ LD.G
  hG_in_LStab : ∀ g : BA.K0, g ∈ LD.G → g ∈ LabelStab beta
  hG_in_Z : LD.G ≤ Z

/-- **A14.2 cut helper**: the underlying `CutsToG` from a `DiagonalCouplingData`,
proved through T12 `diagonalCoupling` and the reserve link `hZH`. -/
theorem DiagonalCouplingData.cutsToG_label
    {BA : BoolAction} {LD : LocalData BA}
    (d : DiagonalCouplingData LD) :
    CutsToG LD d.beta := by
  have h := diagonalCoupling LD d.Z d.P d.beta d.hGsubP d.step1 d.step2
    d.hG_in_LStab d.hG_in_Z
  -- h : d.Z ⊓ LabelStab d.beta = LD.G
  unfold CutsToG
  rw [← d.hZH]
  exact h

/-- **A14.2 cut**: a `DiagonalCouplingData` yields the cut existential. -/
theorem DiagonalCouplingData.cutsToG
    {BA : BoolAction} {LD : LocalData BA}
    (d : DiagonalCouplingData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  ⟨d.beta, d.beta_adm, d.cutsToG_label⟩

/-! ### A14.3 : branch constructors (fill `beta_cutsToG` by T11/T12). -/

/-- **A14.3 — `ProductOrDiagonalBranch.ofTensorData`**: build a branch witness
with `kind = tensor`, filling `beta_cutsToG` via T11 `tensorAssembly` instead
of a raw field. -/
def ProductOrDiagonalBranch.ofTensorData
    {BA : BoolAction} {LD : LocalData BA}
    (d : TensorProductCutData LD) :
    ProductOrDiagonalBranch LD :=
  { kind := ProductDiagonalKind.tensor
    beta := d.beta
    beta_admissible := d.beta_adm
    beta_cutsToG := (tensorAssembly LD d.Z d.beta d.hZH d.beta_adm d.LK).2 }

/-- **A14.3 — `ProductOrDiagonalBranch.ofDiagonalData`**: build a branch witness
with `kind = diagonal`, filling `beta_cutsToG` via T12 `diagonalCoupling`
(through `DiagonalCouplingData.cutsToG_label`) instead of a raw field. -/
def ProductOrDiagonalBranch.ofDiagonalData
    {BA : BoolAction} {LD : LocalData BA}
    (d : DiagonalCouplingData LD) :
    ProductOrDiagonalBranch LD :=
  { kind := ProductDiagonalKind.diagonal
    beta := d.beta
    beta_admissible := d.beta_adm
    beta_cutsToG := d.cutsToG_label }

/-! ### A14.4 : LocalFactor bridges. -/

/-- **A14.4 — `LocalFactor_ProductOrDiagonal.ofTensorData`**: a tensor data
record yields the branch predicate. -/
theorem LocalFactor_ProductOrDiagonal.ofTensorData
    {BA : BoolAction} {LD : LocalData BA}
    (d : TensorProductCutData LD) :
    LocalFactor_ProductOrDiagonal LD :=
  ⟨ProductOrDiagonalBranch.ofTensorData d⟩

/-- **A14.4 — `LocalFactor_ProductOrDiagonal.ofDiagonalData`**: a diagonal data
record yields the branch predicate. -/
theorem LocalFactor_ProductOrDiagonal.ofDiagonalData
    {BA : BoolAction} {LD : LocalData BA}
    (d : DiagonalCouplingData LD) :
    LocalFactor_ProductOrDiagonal LD :=
  ⟨ProductOrDiagonalBranch.ofDiagonalData d⟩

/-! ### A14.5 : end-to-end cut existentials. -/

/-- **A14.5 — end-to-end (tensor)**: a `TensorProductCutData` produces a tier-1
cut, routed through the branch + projection (exercising T11). -/
theorem B2_reserveCover1_productDiagonal_ofTensor
    {BA : BoolAction} (LD : LocalData BA)
    (d : TensorProductCutData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  LocalFactor_ProductOrDiagonal.projects
    (LocalFactor_ProductOrDiagonal.ofTensorData d)

/-- **A14.5 — end-to-end (diagonal)**: a `DiagonalCouplingData` produces a
tier-1 cut, routed through the branch + projection (exercising T12). -/
theorem B2_reserveCover1_productDiagonal_ofDiagonal
    {BA : BoolAction} (LD : LocalData BA)
    (d : DiagonalCouplingData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  LocalFactor_ProductOrDiagonal.projects
    (LocalFactor_ProductOrDiagonal.ofDiagonalData d)

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
