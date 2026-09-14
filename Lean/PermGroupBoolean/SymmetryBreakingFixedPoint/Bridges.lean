/-
# SymmetryBreakingFixedPoint/Bridges.lean — the two Lean-side bridges connecting SymmetryBreakingFixedPoint top to RelationConstruction layer

Author: 八千代 (Yachiyo)
Date: 2026-07-02 (refactor 2026-07-02 UTC 16:30: added hypothesis-parameterized
form so bridge proofs are hypothesis-in / conclusion-out, not opaque `sorry`)
Trigger: 子鱼 2026-07-02 "全做完了" — after PermGroupBoolean consolidation, land
skeleton signatures for the two Lean bridges that SymmetryBreakingFixedPoint `∀`-form closure needs.

## The two bridges (STATUS: [✗ OPEN] on unconditional form; [✓] on
hypothesis-parameterized form)

`SymmetryBreakingFixedPoint.symmetryBreakingFixedPoint_theorem : UniversalSymmetryBreakingFixedPointRepresentability` depends on 4 blockers listed in
`SymmetryBreakingFixedPointMain.lean` docstring. This file records the shape of the two Lean-side
blockers (bridges B-1 and B-2). Their proofs are `sorry` until landed.

**2026-07-02 refactor**: instead of one opaque `sorry` per bridge, this file
now exposes each bridge in two forms:

* an **unconditional form** (`representable_gives_localData_and_dispatch`,
  `symmetryBreakingFixedPointRepresentable_of_cutsToG_setup`) that still has `sorry` bodies and
  depends on paper-side packets not yet formalized;
* a **hypothesis-parameterized form** (`representable_gives_localData_and_dispatch_of_packets`,
  `symmetryBreakingFixedPointRepresentable_of_cutsToG_setup_of_marker`) that takes the missing
  paper packet as an explicit `Prop`-typed hypothesis and closes cleanly.

The hypothesis-parameterized forms let downstream `symmetryBreakingFixedPoint_theorem` reduce
`UniversalSymmetryBreakingFixedPointRepresentability` to a small collection of named `Prop` obligations
(`BridgeB1Packet`, `BridgeB2Packet`), which are themselves the paper-side
lemmas that must be closed.

### Bridge B-1: `Representable G → LocalData BA` downshift

Constructs the abstract `SymmetryBreakingFixedPoint.RelationConstruction` setup from a group-level `Representable G`
hypothesis. The construction:

1. From `Representable G` extract the witness `f : BoolSeq n → BoolSeq n` with
   `Sym f = G`.
2. Set `Ω := BoolSeq n`, `K0 := Equiv.Perm (Fin n)`, define
   `BA : BoolAction` from the natural right-action of `S_n` on `Bⁿ`.
3. Set `LD : LocalData BA` with `LD.G := G.image (K0-natural)`, `LD.H := Z(A)`
   for suitable reserve `A` (paper §5.2 tier-2 reserve choice).
4. Prove `LocalFactorNormalForm LD` — this uses noi sub-1/sub-2/sub-3 packets
   (`ZeroPromotionTransport`, `VisibleMinimalInvolutionsLemma`, `CellLayer
   ReductionLemma`), each currently `[△ paper conditional]`.
5. Prove `Classif5Way LD` — this is the paper's 5-way local factor
   classification `sub-6 ∨ sub-9 ∨ sub-7 ∨ sub-8 ∨ sub-10`. It uses the
   Cert.* axiom family already declared in `RelationConstruction.Certificates`.

### Bridge B-2: `∃ β, CutsToG LD β → SymmetryBreakingFixedPointRepresentable G` upshift

Given a tier-1 cut existential (RelationConstruction's `T16` conclusion), package the cutting
label `β` as a reserve-as-marker `(A, α)` pair and apply
`FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker` to produce a symmetry-breaking fixed-point type `f`.

### SymmetryBreakingFixedPoint top theorem via bridges (hypothesis-parameterized)

Once B-1 and B-2 land (with real proof bodies), or once the two `Packet`
hypotheses are supplied, the SymmetryBreakingFixedPoint top theorem factors as:

```lean
theorem symmetryBreakingFixedPoint_theorem : UniversalSymmetryBreakingFixedPointRepresentability := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨BA, LD, hNF, hClass⟩ :=
    representable_gives_localData_and_dispatch G hG_nontrivial hRep
  have h_cut := RelationConstruction.B2_reserveCover1_of_localNormalForm hNF hClass  -- T16
  exact symmetryBreakingFixedPointRepresentable_of_cutsToG_setup hG_nontrivial hRep BA LD
    /- h_ground -/ h_cut
```

or, in the hypothesis-parameterized form:

```lean
theorem symmetryBreakingFixedPoint_of_packets
    (hB1 : BridgeB1Packet) (hB2 : BridgeB2Packet) : UniversalSymmetryBreakingFixedPointRepresentability :=
  fun n _ G hG hRep => by
    obtain ⟨BA, LD, hNF, hClass⟩ :=
      representable_gives_localData_and_dispatch_of_packets hB1 G hG hRep
    have h_cut := SymmetryBreakingFixedPoint.RelationConstruction.B2_reserveCover1_of_localNormalForm hNF hClass
    exact symmetryBreakingFixedPointRepresentable_of_cutsToG_setup_of_marker hB2 hG hRep BA LD
      trivial h_cut
```

This factors into 3 named pieces: `BridgeB1Packet`, T16 (already CLOSED at
abstract layer), `BridgeB2Packet`.

## Status of this file

**Unconditional bridges are `sorry`.** **Hypothesis-parameterized bridges close
cleanly** (they simply consume the hypothesis, so the `Prop`-typed hypothesis
is the actual open obligation).

NO new `axiom` in this file (only `sorry` bodies in the unconditional variants,
tracked as `sorryAx` in the axiom cone of `symmetryBreakingFixedPoint_theorem` via
`SymmetryBreakingFixedPointMain.lean`).

**Current real proof-body sorry count in `PermGroupBoolean`:**
- `SymmetryBreakingFixedPoint/SymmetryBreakingFixedPointMain.lean` — `symmetryBreakingFixedPoint_theorem` (backward-compatible open marker)
- `SymmetryBreakingFixedPoint/Bridges.lean` — 2 unconditional bridge `sorry` bodies (B-1 and B-2)

Hypothesis-parameterized variants have **0 `sorry`**; they consume the
`Prop`-typed packet and close cleanly.

All are **documented open markers**, not hidden proof debt.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.Statement
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
import PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open BooleanFixedPointSymmetry

universe u

/-! ### Bridge B-1 : `Representable G → LocalData BA` downshift -/

/-- The paper-side packet needed to close bridge B-1 unconditionally.

The packet is exactly the statement that, for every representable nontrivial
`G ≤ S_n`, one can construct a `BoolAction`+`LocalData` pair with normal form
and 5-way classification. This is a `Prop` because the existential is over
`RelationConstruction.BoolAction` and `RelationConstruction.LocalData`, both of which live in `Type u`.

Splitting the bridge into this named `Prop` packet lets us reduce
`symmetryBreakingFixedPoint_theorem` to a small collection of named paper obligations, rather than
hiding the debt inside a single opaque `sorry`. -/
def BridgeB1Packet : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∃ (BA : SymmetryBreakingFixedPoint.RelationConstruction.BoolAction.{0}) (LD : SymmetryBreakingFixedPoint.RelationConstruction.LocalData BA),
      SymmetryBreakingFixedPoint.RelationConstruction.LocalFactorNormalForm LD ∧
      (SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_NaturalOrGK LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_AffineExceptions LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_RegularOrDRR LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_ProductOrDiagonal LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_MatchingTriangle LD)

/-- **Bridge B-1 (hypothesis-parameterized).** Given `BridgeB1Packet`, the
bridge closes cleanly. This is the version consumers should call from
`symmetryBreakingFixedPoint_theorem` once `BridgeB1Packet` is separately established.

Uses of this form appear in the hypothesis-parameterized recipe at the bottom
of this file. -/
theorem representable_gives_localData_and_dispatch_of_packet
    (hB1 : BridgeB1Packet)
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    (hG_nontrivial : G ≠ ⊥) (hRep : Representable G) :
    ∃ (BA : SymmetryBreakingFixedPoint.RelationConstruction.BoolAction.{0}) (LD : SymmetryBreakingFixedPoint.RelationConstruction.LocalData BA),
      SymmetryBreakingFixedPoint.RelationConstruction.LocalFactorNormalForm LD ∧
      (SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_NaturalOrGK LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_AffineExceptions LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_RegularOrDRR LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_ProductOrDiagonal LD ∨
       SymmetryBreakingFixedPoint.RelationConstruction.LocalFactor_MatchingTriangle LD) :=
  hB1 G hG_nontrivial hRep

/- Unproved historical bridge isolated in Archive/Legacy. -/

/-! ### Bridge B-2 : `∃ β, CutsToG LD β → SymmetryBreakingFixedPointRepresentable G` upshift -/

/-- The paper-side packet needed to close bridge B-2 unconditionally.

Given the abstract RelationConstruction setup `(BA, LD)` produced by B-1 and a tier-1 cut
witness `β`, this packet asserts that we can produce a `SymmetryBreakingFixedPointRepresentable`
witness for the group `G` in disguise. -/
def BridgeB2Packet : Prop :=
  ∀ {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))},
    G ≠ ⊥ → Representable G →
    ∀ (BA : SymmetryBreakingFixedPoint.RelationConstruction.BoolAction.{0}) (LD : SymmetryBreakingFixedPoint.RelationConstruction.LocalData BA),
      (∃ β : SymmetryBreakingFixedPoint.RelationConstruction.HomLabel BA,
          SymmetryBreakingFixedPoint.RelationConstruction.Admissible LD β ∧ SymmetryBreakingFixedPoint.RelationConstruction.CutsToG LD β) →
      SymmetryBreakingFixedPointRepresentable G

/-- **Bridge B-2 (hypothesis-parameterized).** Given `BridgeB2Packet`, the
bridge closes cleanly. -/
theorem symmetryBreakingFixedPointRepresentable_of_cutsToG_setup_of_packet
    (hB2 : BridgeB2Packet)
    {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hG_nontrivial : G ≠ ⊥) (hRep : Representable G)
    (BA : SymmetryBreakingFixedPoint.RelationConstruction.BoolAction.{0}) (LD : SymmetryBreakingFixedPoint.RelationConstruction.LocalData BA)
    (h_cut : ∃ β : SymmetryBreakingFixedPoint.RelationConstruction.HomLabel BA,
        SymmetryBreakingFixedPoint.RelationConstruction.Admissible LD β ∧ SymmetryBreakingFixedPoint.RelationConstruction.CutsToG LD β) :
    SymmetryBreakingFixedPointRepresentable G :=
  hB2 hG_nontrivial hRep BA LD h_cut

/- Unproved historical bridge isolated in Archive/Legacy. -/

/-! ### Hypothesis-parameterized `symmetryBreakingFixedPoint_theorem` via bridges

The version below closes `UniversalSymmetryBreakingFixedPointRepresentability` assuming both `BridgeB1Packet` and
`BridgeB2Packet`. This reduces the top-level `symmetryBreakingFixedPoint_theorem` proof debt to
those two named packets, exposing exactly what paper-side work is still open.

The `T16` piece (`RelationConstruction.B2_reserveCover1_of_localNormalForm`) is already
`[✓ Lean-closed]` at the abstract layer, so it drops into the recipe without
new obligations. -/

/-- **Hypothesis-parameterized SymmetryBreakingFixedPoint top theorem.** Given both bridge packets
(the `Prop`-typed obligations that state, respectively, the B-1 construction
and the B-2 lift), `UniversalSymmetryBreakingFixedPointRepresentability` closes cleanly. -/
theorem symmetryBreakingFixedPoint_of_packets
    (hB1 : BridgeB1Packet) (hB2 : BridgeB2Packet) :
    UniversalSymmetryBreakingFixedPointRepresentability := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨BA, LD, hNF, hClass⟩ :=
    representable_gives_localData_and_dispatch_of_packet hB1 G hG_nontrivial hRep
  -- T16: `B2_reserveCover1_of_localNormalForm` produces a tier-1 cut.
  -- This is `[✓ Lean-closed]` at the abstract layer. Signature is
  -- `(LD)(hNF)(dispatch_witness)`.
  have h_cut := SymmetryBreakingFixedPoint.RelationConstruction.B2_reserveCover1_of_localNormalForm LD hNF hClass
  exact symmetryBreakingFixedPointRepresentable_of_cutsToG_setup_of_packet hB2 hG_nontrivial hRep BA LD h_cut

end PermGroupBoolean.SymmetryBreakingFixedPoint
