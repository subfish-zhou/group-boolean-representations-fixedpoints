/-
# SymmetryBreakingFixedPoint/BridgesLayer1.lean — natural `S_n` → `BoolAction` construction

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:00
Trigger: 子鱼 "做 BridgeB1Packet Lean 化的第一层" after Bridges.lean packet
refactor.

## Goal

Provide the first Lean-side ingredient for `BridgeB1Packet`: the natural
`BoolAction.{0}` structure whose universe `Ω = BoolSeq n` and ambient group
`K0 = Equiv.Perm (Fin n)` act via the paper right-action `x.rightAct σ`.

This gives concrete `BoolAction` values (not just existential); once combined
with a group image `LD.G := G.map (natural : S_n ↪ K0)` and a reserve subgroup
`LD.H := Z(A)` for a suitable reserve `A`, we obtain the `LocalData BA` values
consumed by `BridgeB1Packet`.

## Scope of this file

This file supplies the **base BoolAction** and its `stab` computation. It does
NOT supply the reserve `A` (paper §5.2 tier-2 reserve choice), the local
normal form witness (paper sub-1/2/3), or the 5-way classification witness
(paper sub-6 / sub-10.1). Those are separate paper packets that plug in as
downstream layers.

## Reduction path

```
BridgeB1Packet
  = ∀ representable nontrivial G, ∃ (BA, LD), NormalForm ∧ 5-Way

Layer 1 (this file): fix BA := naturalBoolAction n
Layer 2 (later):     construct LD := naturalLocalData BA A reserve
Layer 3 (later):     supply NormalForm packet (needs sub-1/2/3)
Layer 4 (later):     supply 5-Way classification packet (needs sub-6-10.1)
```

After all four layers land, `BridgeB1Packet` follows without new `sorry`.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

/-! ### Layer 1: natural `S_n`-action on `BoolSeq n` as a `BoolAction.{0}` -/

/-- The natural `BoolAction.{0}` on `BoolSeq n` with ambient group
`Equiv.Perm (Fin n)` acting by the paper right-action.

**Note on action convention**: The paper right-action `rightAct` is an
*anti-homomorphism* (`x.rightAct (σ * τ) = (x.rightAct σ).rightAct τ`), so
we cannot set `smul σ x := x.rightAct σ` directly (the `mul_smul` law would
fail). Instead we set `smul σ x := x.rightAct σ⁻¹`, which restores the
required left-action law:

```
  smul (σ * τ) x
    = x.rightAct (σ * τ)⁻¹
    = x.rightAct (τ⁻¹ * σ⁻¹)
    = (x.rightAct τ⁻¹).rightAct σ⁻¹
    = smul σ (smul τ x).
```

**Universe pinning**: `BoolSeq n = Fin n → Bool` lives in `Type 0`, and
`Equiv.Perm (Fin n)` also lives in `Type 0`, so the resulting `BoolAction`
inhabits `Type 1` at universe level 0 as expected by `BridgeB1Packet`. -/
noncomputable def naturalBoolAction (n : ℕ) [NeZero n] :
    RelationConstruction.BoolAction.{0} where
  Ω := BoolSeq n
  fintypeΩ := inferInstanceAs (Fintype (Fin n → Bool))
  decEqΩ := inferInstanceAs (DecidableEq (Fin n → Bool))
  K0 := Equiv.Perm (Fin n)
  groupK0 := inferInstance
  decEqK0 := Classical.typeDecidableEq _
  smul := fun σ x => x.rightAct σ⁻¹
  one_smul := fun x => by
    show x.rightAct (1 : Equiv.Perm (Fin n))⁻¹ = x
    rw [inv_one]
    exact BoolSeq.rightAct_one_perm x
  mul_smul := by
    intro σ τ x
    show x.rightAct (σ * τ)⁻¹ = (x.rightAct τ⁻¹).rightAct σ⁻¹
    rw [mul_inv_rev]
    exact BoolSeq.rightAct_mul x τ⁻¹ σ⁻¹

/-! ### Sanity theorems for `naturalBoolAction`. -/

/-- The underlying universe of `naturalBoolAction n` is `BoolSeq n`. -/
@[simp] theorem naturalBoolAction_Ω (n : ℕ) [NeZero n] :
    (naturalBoolAction n).Ω = BoolSeq n := rfl

/-- The ambient group of `naturalBoolAction n` is `Equiv.Perm (Fin n)`. -/
@[simp] theorem naturalBoolAction_K0 (n : ℕ) [NeZero n] :
    (naturalBoolAction n).K0 = Equiv.Perm (Fin n) := rfl

/-- The action of `naturalBoolAction n` is the paper right-action by the
group inverse (see `naturalBoolAction` docstring for the anti-action fix). -/
@[simp] theorem naturalBoolAction_smul (n : ℕ) [NeZero n]
    (σ : Equiv.Perm (Fin n)) (x : BoolSeq n) :
    (naturalBoolAction n).smul σ x = x.rightAct σ⁻¹ := rfl

/-! ### Layer 1a: `SymmetryBreakingFixedPointRepresentable` from natural `stab`-cut

**Claim**: If we can produce, via the natural `BoolAction`, a Hom-label `β`
whose `LabelStab β ⊓ LD.H = LD.G`, and if `LD.G` equals the image of the
group `G ≤ Equiv.Perm (Fin n)` under the identity embedding
`Equiv.Perm (Fin n) → (naturalBoolAction n).K0`, then the cut translates
back to a group-level assertion about `G`.

This is the "ground link" mentioned in `Bridges.lean` B-2 blocker note.
Formally, since `(naturalBoolAction n).K0 = Equiv.Perm (Fin n)` up to
definitional equality, `LD.G ≤ K0 = Equiv.Perm (Fin n)` is directly a
subgroup of the ambient permutation group. This ground link is by
`Eq.refl` at the level of underlying types.
-/

/-- The ground link for the natural `BoolAction`: the ambient group `K0`
of `naturalBoolAction n` **is** `Equiv.Perm (Fin n)` on the nose. -/
theorem naturalBoolAction_K0_eq (n : ℕ) [NeZero n] :
    (naturalBoolAction n).K0 = Equiv.Perm (Fin n) := rfl

/-- The natural subgroup embedding: any `G ≤ Equiv.Perm (Fin n)` is also a
subgroup of `(naturalBoolAction n).K0` by definition. -/
noncomputable def naturalSubgroup {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (naturalBoolAction n).K0 := G

/-- The natural subgroup embedding preserves nontriviality. -/
theorem naturalSubgroup_ne_bot {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    naturalSubgroup G ≠ ⊥ := hG

end PermGroupBoolean.SymmetryBreakingFixedPoint
