/-
# RelationConstruction.A47_V4MatchingBlockWitness — MultiAtomTier2GraphCellWitness existence lift (八千代 build)

Lifts Noi's 2026-07-01 paper note `2026-07-01-noi-to-yachiyo-multiatom-witness-existence-proof`
into Lean. This reduces A10's `MultiAtomTier2GraphCellWitness` — the K3/matching-triangle
cut witness that has been `[△ existing TheoremC witness]` since A41 — to a set of
**named V4-matching-block subgroup identifications** plus a real Lean derivation of the
final `CutsToG` projection. Exactly analogous to A46 (which reduced A44's `ψ3` black-box
to a single transport-closure primitive).

## What Noi's note supplies (and this file formalizes)

Per note Q1/FixedPointNormalization + §"Paper proof of beta_cutsToG": for a V4 active block
`B={1,2,3,4}, V={1,(12)(34),(13)(24),(14)(23)}` with passive fiber `P`, choose the
middle reserve `M12` and the mismatched singleton-phase label `β13 : {1}×P ↦ {3}×P`
(direction `13 ≠ 12`). Then the cut `CutsToG LD β13` (i.e. `LD.H ⊓ LabelStab β13 = LD.G`)
is the fiber-product lift of Theorem C's active-block calculation:

```text
LD.H = Stab(M12×P) = D12×K_P          (reserve choice)
LabelStab β13      = D13×K_P          (active-block calc, Γ13 = graph of q13)
(D12×K_P) ⊓ (D13×K_P) = (D12⊓D13)×K_P = V×K_P = LD.G   (D12⊓D13=V is Theorem C)
```

Noi FixedPointNormalization: **kernel proof, NO 19th Cert axiom.** The cut is a finite S4/V4 subgroup
calculation (`theoremC-v4-passive-extension-proof-2026-06-28`); we expose the subgroup
equalities as named fields and DERIVE `beta_cutsToG` by rewrite — we do NOT axiomatize
the whole `beta_cutsToG`.

## Honest ledger (matches note §Ledger)

- `Hblock_eq` (LD.H = D12×K_P, reserve choice)         : **[△ paper primitive, named]**.
- `labelStab_eq` (LabelStab β = D13×K_P, active calc)  : **[△ paper primitive, named]**.
- `theoremC_inter` (D12×K_P ⊓ D13×K_P = LD.G, i.e. D12⊓D13=V lifted) : **[△ paper primitive,
  named; the active core `D12⊓D13=V` is `theoremC-v4`]**.
- `beta_admissible`                                    : **[△ paper primitive, named]**.
- `toWitness` / `beta_cutsToG` derivation              : **[✓ Lean]**, proved by rewrite.
- cut : UNCHANGED downstream — this SUPPLIES the A10 witness that A41 consumes, it does
  not touch A41/A15/T14 routing.
- Whitney / Cert : **[✗ gated]**, NOT imported. NO 19th Cert axiom.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`. Expected `#print axioms` cone: standard-only `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A10_MultiAtom

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A47.1 : the named V4 matching-block data. -/

/-- **A47.1 — `V4MatchingBlockData`** (Noi note §FixedPointNormalization recommended surface): the named
active/passive subgroup identifications for the K3/matching-triangle witness. In the
paper `Hblock = D12×K_P` (middle reserve `M12` stabilizer), `Lblock = D13×K_P`
(the `β13` label stabilizer = `Stab(Γ13×P)`), and `theoremC_inter` is the fiber-product
lift `(D12⊓D13)×K_P = V×K_P = LD.G` of Theorem C's active-block calculation `D12⊓D13=V`.

Every field is a NAMED honest primitive; the final cut is DERIVED from them (`toWitness`
below), not carried. This reduces the previously black-box `MultiAtomTier2GraphCellWitness`
exactly as A46 reduced A44's `ψ3`. -/
structure V4MatchingBlockData {BA : BoolAction} (LD : LocalData BA) where
  /-- The mismatched singleton-phase Hom-label `β13 : {1}×P ↦ {3}×P` (paper Q1). -/
  beta : HomLabel BA
  /-- `β13` admissibility (paper: `q13∈V≤G` conjugates `{1}×P` to `{3}×P`, and the
  active set-stabilizers of `{1}`,`{3}` inside `V` are equal, so `Stab_G X ≤ Stab_G Y`). -/
  beta_admissible : Admissible LD beta
  /-- The middle-reserve block `D12×K_P` (identifies `LD.H = Stab(M12×P)`). -/
  Hblock : Subgroup BA.K0
  /-- The label block `D13×K_P` (identifies `LabelStab β13 = Stab(Γ13×P)`). -/
  Lblock : Subgroup BA.K0
  /-- **[△ paper, reserve choice]**: `LD.H = D12×K_P`. -/
  Hblock_eq : LD.H = Hblock
  /-- **[△ paper, active-block calc]**: `LabelStab β13 = D13×K_P`. -/
  labelStab_eq : LabelStab beta = Lblock
  /-- **[△ paper, Theorem C lift]**: `(D12×K_P) ⊓ (D13×K_P) = LD.G` — the fiber-product
  lift of `theoremC-v4`'s active-block equality `D12⊓D13=V` (passive factor `K_P`
  unchanged and already inside `G`). -/
  theoremC_inter : Hblock ⊓ Lblock = LD.G

namespace V4MatchingBlockData

variable {BA : BoolAction} {LD : LocalData BA} (d : V4MatchingBlockData LD)

/-! ### A47.2 : the derived cut. -/

/-- **A47.2 — the cut is DERIVED** (Noi note §"Paper proof of beta_cutsToG"): the
project cut `CutsToG LD d.beta` (i.e. `LD.H ⊓ LabelStab d.beta = LD.G`) follows from the
three named subgroup identities by rewrite — NOT axiomatized. -/
theorem cutsToG : CutsToG LD d.beta := by
  show LD.H ⊓ LabelStab d.beta = LD.G
  rw [d.Hblock_eq, d.labelStab_eq, d.theoremC_inter]

/-! ### A47.3 : the constructed witness (A10 black-box eliminated). -/

/-- **A47.3 — `toWitness`** (Noi note §"Minimal theorem statement", the point of the
file): from the named V4-matching-block data, CONSTRUCT A10's
`MultiAtomTier2GraphCellWitness`. Its `beta_cutsToG` field is supplied by the DERIVED
`cutsToG` (a real rewrite from named primitives), not a carried black-box field.

This is the cut-side analogue of A46's `toMatchingModel`: A41's `[△ existing TheoremC
witness]` is now `[△ named V4-block primitives] + [✓ Lean derivation]`. -/
noncomputable def toWitness : MultiAtomTier2GraphCellWitness LD where
  beta := d.beta
  beta_admissible := d.beta_admissible
  beta_cutsToG := d.cutsToG

/-! ### A47.4 : end-to-end — the block data yields the tier-1 cut existential. -/

/-- **A47.4 — end-to-end**: named V4-matching-block data yields the tier-1 cut
existential, routed through A10's T14 `multiAtomIsS3Triangle_graphCell_yields_cut`. This
exhibits the full "block data ⇒ MatchingTriangle tier-1 cut" honest reduction. -/
theorem yields_cut (d : V4MatchingBlockData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  multiAtomIsS3Triangle_graphCell_yields_cut (toWitness d)

end V4MatchingBlockData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
