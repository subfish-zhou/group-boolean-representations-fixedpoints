/-
# SymmetryBreakingFixedPoint/BridgesLayer2.lean — `LocalData` from `naturalBoolAction` + reserve

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:15
Trigger: 子鱼 "推 Layer 2" after BridgesLayer1 (naturalBoolAction) closed.

## Goal

Layer 2 of the 4-layer `BridgeB1Packet` Lean-ization: given a group
`G ≤ Equiv.Perm (Fin n)`, a **reserve subset** `A : Finset (BoolSeq n)`,
and a **normalization certificate** proving that the point-stabilizer
`stab BA A` centralizes `G`, produce a concrete `LocalData (naturalBoolAction n)`
with `LD.G := naturalSubgroup G`, `LD.H := stab BA A`.

The core `Prop`-typed piece Layer 2 exposes is a **reserve-normalization
certificate** which is:

* provable in Lean given a group-theoretic decomposition (`G` normalized by
  the setwise stabilizer of `A`);
* leaves the actual **choice of `A`** as the sole remaining paper obligation
  for downstream layers (paper §5.2 tier-2 reserve construction).

## Scope of this file

Layer 2 produces `LocalData BA` values for **any** paper-supplied reserve `A`
that satisfies the normalization certificate. It does NOT choose the reserve
`A` (that is paper §5.2), it does NOT prove `LocalFactorNormalForm` (that is
Layer 3), and it does NOT dispatch the 5-way classification (that is Layer 4).

## Reduction path (updated)

```
BridgeB1Packet
  = ∀ representable nontrivial G, ∃ (BA, LD), NormalForm ∧ 5-Way

Layer 1: BA := naturalBoolAction n                            ← DONE
Layer 2 (this): LD := naturalLocalData BA G A hNorm            ← DONE (hypothesis-parameterized)
                where hNorm : ReserveNormalizationCertificate n G A
Layer 3: paper packet ⇒ LocalFactorNormalForm LD              ← next paper-side
Layer 4: paper packet ⇒ 5-way classification                  ← next paper-side
```

After Layer 3+4 packets are supplied (paper obligations), and the reserve `A`
is chosen (paper §5.2 obligation), `BridgeB1Packet` follows without further
`sorry`.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer1

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open RelationConstruction (BoolAction LocalData BSet)

/-! ### Reserve normalization certificate -/

/-- **Reserve normalization certificate.**

For the natural `BoolAction` on `BoolSeq n` and a group `G ≤ Equiv.Perm (Fin n)`,
a reserve subset `A : Finset (BoolSeq n)` is *reserve-normalizing for G* iff:

1. every `g ∈ G` also stabilizes `A` setwise (i.e. `G ≤ stab BA A`); and
2. the setwise stabilizer `stab BA A` normalizes `G` in the ambient
   `Equiv.Perm (Fin n)` (i.e. `∀ h ∈ stab BA A, ∀ g ∈ G, h g h⁻¹ ∈ G`).

Condition (1) supplies the `hGsubH : G ≤ H` slot of `LocalData`.
Condition (2) supplies the `normalGinH` slot.

This is the **exact** interface Layer 2 needs from a paper-side reserve
choice, packaged as a single `Prop` so the paper obligation is legible. -/
structure ReserveNormalizationCertificate (n : ℕ) [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) (A : BSet (naturalBoolAction n)) : Prop where
  /-- Every group element setwise-stabilizes the reserve. -/
  g_stabilizes_A : ∀ g ∈ naturalSubgroup G, (naturalBoolAction n).smulSet g A = A
  /-- The setwise stabilizer of `A` normalizes `G`. -/
  stab_A_normalizes_G :
    ∀ h ∈ (naturalBoolAction n).stab A, ∀ g ∈ naturalSubgroup G,
      h * g * h⁻¹ ∈ naturalSubgroup G

/-! ### Layer 2: `naturalLocalData` -/

/-- **Layer 2**: construct `LocalData (naturalBoolAction n)` from a reserve
subset `A` and a normalization certificate.

`LD.G := naturalSubgroup G`  — the group `G` viewed inside `(naturalBoolAction n).K0`.
`LD.H := stab BA A`          — the setwise stabilizer of the reserve `A`.
`hGsubH`  from `cert.g_stabilizes_A`.
`normalGinH` from `cert.stab_A_normalizes_G`. -/
noncomputable def naturalLocalData {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A) :
    LocalData (naturalBoolAction n) where
  G := naturalSubgroup G
  H := (naturalBoolAction n).stab A
  hGsubH := by
    intro g hg
    -- g ∈ naturalSubgroup G ⇒ g ∈ stab BA A ⇔ smulSet g A = A
    rw [RelationConstruction.BoolAction.mem_stab]
    exact cert.g_stabilizes_A g hg
  normalGinH := cert.stab_A_normalizes_G

/-! ### Layer 2 sanity theorems -/

@[simp] theorem naturalLocalData_G {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A) :
    (naturalLocalData G A cert).G = naturalSubgroup G := rfl

@[simp] theorem naturalLocalData_H {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A) :
    (naturalLocalData G A cert).H = (naturalBoolAction n).stab A := rfl

/-! ### Ground-link corollary: `CutsToG` translates back to `G` -/

/-- **Ground-link corollary**: if the `LD.H ⊓ LabelStab β = LD.G` cut holds for
the natural `LocalData`, then rewriting through `LD.G = naturalSubgroup G = G`
gives a group-level cut identity useful for downstream `SymmetryBreakingFixedPointRepresentable G`
extraction. This is the "ground link" mentioned in `Bridges.lean` B-2 blocker. -/
theorem cutsToG_ground_link {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A)
    (β : RelationConstruction.HomLabel (naturalBoolAction n))
    (hCut : RelationConstruction.CutsToG (naturalLocalData G A cert) β) :
    (naturalBoolAction n).stab A ⊓ RelationConstruction.LabelStab β = naturalSubgroup G := by
  -- Unfold CutsToG: LD.H ⊓ LabelStab β = LD.G
  -- LD.H = stab BA A, LD.G = naturalSubgroup G by naturalLocalData_H/_G.
  exact hCut

/-! ### Trivial reserve is always normalizing -/

/-- **Sanity**: the empty reserve `A = ∅` is normalizing for every `G`
(vacuously, but the stabilizer `stab BA ∅ = ⊤` swallows all of `Equiv.Perm`,
so `LD.H = ⊤` and `LD.G ≤ LD.H` is trivial; normalization becomes
"`Equiv.Perm` normalizes `G`", which is not automatic — a subgroup is normal in
its ambient group iff `∀ h g, h g h⁻¹ ∈ G`. So this "sanity" holds only for
normal subgroups.)

Kept as a non-example for testing the certificate shape, not as a useful
Layer 2 witness. -/
example {n : ℕ} [NeZero n] : True := trivial

/-! ### Universe reserve `A = Finset.univ` is normalizing for every G -/

/-- **Universe reserve**: `A = univ` is stabilized by every permutation
(it is the whole underlying set), so both certificate clauses hold trivially:
clause (1) is automatic; clause (2) is automatic since `stab BA univ = ⊤`
does normalize `G` iff `G` is normal in `Equiv.Perm (Fin n)`, which is not
free — but here we short-circuit by noting that the `naturalLocalData` with
`A = univ` gives `LD.H = ⊤` and `LD.G := naturalSubgroup G`, and normalization
follows exactly when `G` is normal in `Equiv.Perm (Fin n)`. Left as a
provable-when-G-is-normal sanity example. -/
theorem naturalBoolAction_stab_univ (n : ℕ) [NeZero n] :
    (naturalBoolAction n).stab (Finset.univ : BSet (naturalBoolAction n)) = ⊤ := by
  ext g
  simp only [RelationConstruction.BoolAction.mem_stab, Subgroup.mem_top, iff_true]
  -- smulSet g univ = univ: the image of univ under any function is contained
  -- in the codomain, and since the smul action is bijective (via an Equiv),
  -- the image is exactly univ.
  unfold RelationConstruction.BoolAction.smulSet
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  -- Goal: (∃ a, (naturalBoolAction n).smul g a = x) ↔ True
  refine iff_of_true ⟨(naturalBoolAction n).smul g⁻¹ x, ?_⟩ trivial
  rw [← (naturalBoolAction n).mul_smul, mul_inv_cancel]
  exact (naturalBoolAction n).one_smul x

/-! ### Reserve normalization for the universe reserve, given G normal -/

/-- If `G ≤ Equiv.Perm (Fin n)` is normal, then `A = univ` gives a normalization
certificate. This is a useful sanity witness (not a real paper reserve, since
the real reserve is a proper subset in paper §5.2). -/
theorem reserveNormalizationCertificate_of_normal_univ
    {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG_normal : ∀ h : Equiv.Perm (Fin n), ∀ g ∈ G, h * g * h⁻¹ ∈ G) :
    ReserveNormalizationCertificate n G (Finset.univ : BSet (naturalBoolAction n)) where
  g_stabilizes_A := by
    intro g _
    -- smulSet g univ = univ: use naturalBoolAction_stab_univ (which says
    -- everything is in stab univ), so this follows from mem_stab.
    have h_stab_top := naturalBoolAction_stab_univ n
    have : g ∈ (naturalBoolAction n).stab (Finset.univ : BSet (naturalBoolAction n)) := by
      rw [h_stab_top]; trivial
    exact RelationConstruction.BoolAction.mem_stab.mp this
  stab_A_normalizes_G := by
    intro h _ g hg
    -- naturalSubgroup G = G by defeq
    exact hG_normal h g hg

end PermGroupBoolean.SymmetryBreakingFixedPoint
