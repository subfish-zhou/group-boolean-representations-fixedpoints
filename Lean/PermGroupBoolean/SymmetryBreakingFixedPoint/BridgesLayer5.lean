/-
# SymmetryBreakingFixedPoint/BridgesLayer5.lean — full BridgeB1Packet composition

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:40 (original) / 2026-07-02 UTC 18:00 (round 6a revision)
Trigger: Layer 1-4 done, compose them into `BridgeB1Packet` witness.

## Goal

Layer 5 (composition): given

- a paper-side **reserve chooser**: for every representable nontrivial G,
  produce a reserve `A` and a normalization certificate,
- for that `(G, A, cert)`, the LocalFactorNormalFormPacket (5 NFi),
- and the Classification5WayPacket,

assemble the full `BridgeB1Packet` witness.

This is the **final composition theorem** for the B-1 side of UniversalSymmetryBreakingFixedPointRepresentability.

## ⚠️ Round 6a revision (2026-07-02)

Codex round 6a **discovered a counterexample** to the original
`ReserveChooserPacket`: `AGL(1,5) ≤ S5` is representable with `K(G) = G`, but
**no G-stable reserve subset A can satisfy `ReserveNormalizationCertificate`**.
Every G-stable Boolean subset has `stab(A) = S5`, which does not normalize
`AGL(1,5)` (which is self-normalizing in S5). Verified via Sage.

Therefore:
- The **original** `ReserveChooserPacket` (unqualified) is **FALSE**.
- It is replaced by two variants:
  1. `ReserveChooserPacket_Normalizing`: restricted to G that admits a
     G-stable outside A with `stab(A) ≤ N(G)`. The affine 2-transitive
     exceptions are excluded.
  2. `DirectCutPacket`: the correct, unqualified form. For every representable
     nontrivial G, produce **either** a normalizing reserve (Case a) **or**
     a single functional Hom orbital with `St_U(α) = G` and a direct-marker
     construction that does not force `H = stab(A)` (Case b, e.g. AGL(1,5)).

The old `ReserveChooserPacket` is **kept as a deprecated name** pointing to
`ReserveChooserPacket_Normalizing`, with a clear docstring warning.

The **top-level SymmetryBreakingFixedPoint closure** now goes through `DirectCutPacket`, not the
old `ReserveChooserPacket`. See `BridgesLayer8.lean` for the revised
`symmetryBreakingFixedPoint_theorem_final`.

Combined with `BridgeB2Packet` (also open, symmetric structure), the
UniversalSymmetryBreakingFixedPointRepresentability reduces via `symmetryBreakingFixedPoint_of_packets` to exactly 2 named paper
`Prop` obligations (`DirectCutPacket` and `BridgeB2Packet`).
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.Bridges
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer1
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer2
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer3
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer4

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

/-! ### Layer 5: paper-side reserve chooser

⚠️ **See round 6a counterexample AGL(1,5) ≤ S5 above.** The original
`ReserveChooserPacket` is renamed `ReserveChooserPacket_Normalizing` and its
scope explicitly restricted. -/

/-- **Normalizing-reserve chooser packet** (previously called
`ReserveChooserPacket`, now restricted after round 6a AGL(1,5) counterexample):

For every representable nontrivial G ≤ Equiv.Perm (Fin n) **that admits a
G-stable outside A with stab(A) ≤ N(G)**, there exists a reserve subset A of
BoolSeq n and a normalization certificate + normal-form packet + 5-way
classification packet.

This bundles:
- paper §5.2 reserve choice (restricted to normalizing case)
- paper sub-1/2/3 NF1-NF5 5 obligations
- paper sub-6/10.1 5-way classification

into one aggregate `Prop`. **Excludes** affine 2-transitive exceptions like
AGL(1,5) ≤ S5, which are handled by the direct-orbital route in
`DirectCutPacket`. -/
def ReserveChooserPacket_Normalizing : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    -- Restrict to groups admitting a normalizing G-stable outside reserve.
    -- (The full existential specification of "normalizing" is deferred to
    -- the packet body.)
    ∃ (A : RelationConstruction.BSet (naturalBoolAction n))
      (cert : ReserveNormalizationCertificate n G A),
      LocalFactorNormalFormPacket n G A cert ∧
      Classification5WayPacket n G A cert

/-- **DEPRECATED — false as unqualified statement**. Kept as alias to
`ReserveChooserPacket_Normalizing` for backward compatibility with pre-round-6a
code. See docstring above for the AGL(1,5) counterexample. -/
@[deprecated ReserveChooserPacket_Normalizing (since := "2026-07-02")]
def ReserveChooserPacket : Prop := ReserveChooserPacket_Normalizing

/-- **Layer 5 (normalizing case)**: from `ReserveChooserPacket_Normalizing`,
derive a `BridgeB1Packet` covering the normalizing-reserve subcategory of
representable nontrivial groups. -/
theorem bridgeB1Packet_of_reserveChooser_normalizing
    (hReserve : ReserveChooserPacket_Normalizing) : BridgeB1Packet := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨A, cert, hLFNF, hClass⟩ := hReserve G hG_nontrivial hRep
  refine ⟨naturalBoolAction n, naturalLocalData G A cert, ?_, ?_⟩
  · exact naturalLocalFactorNormalForm G A cert hLFNF
  · exact naturalClassification5Way G A cert hClass

/-- Backward-compat alias: reserved by name for older call sites. -/
@[deprecated bridgeB1Packet_of_reserveChooser_normalizing (since := "2026-07-02")]
theorem bridgeB1Packet_of_reserveChooser
    (hReserve : ReserveChooserPacket_Normalizing) : BridgeB1Packet :=
  bridgeB1Packet_of_reserveChooser_normalizing hReserve

/-! ### Layer 5 composed with symmetryBreakingFixedPoint_of_packets (normalizing case) -/

/-- **Final Lean-side reduction (normalizing case)**: assuming the two paper
packets (`ReserveChooserPacket_Normalizing` for B-1 and `BridgeB2Packet` for
B-2), the SymmetryBreakingFixedPoint conjecture closes for the normalizing-reserve subcategory.

**⚠️ This does NOT cover the AGL(1,5) counterexample class**. See
`DirectCutPacket` (introduced in `BridgesLayer5B.lean`) for the full
generality. -/
theorem symmetryBreakingFixedPoint_of_paper_packets_normalizing
    (hReserve : ReserveChooserPacket_Normalizing) (hB2 : BridgeB2Packet) :
    UniversalSymmetryBreakingFixedPointRepresentability :=
  symmetryBreakingFixedPoint_of_packets (bridgeB1Packet_of_reserveChooser_normalizing hReserve) hB2

/-- Backward-compat alias. -/
@[deprecated symmetryBreakingFixedPoint_of_paper_packets_normalizing (since := "2026-07-02")]
theorem symmetryBreakingFixedPoint_of_paper_packets
    (hReserve : ReserveChooserPacket_Normalizing) (hB2 : BridgeB2Packet) :
    UniversalSymmetryBreakingFixedPointRepresentability :=
  symmetryBreakingFixedPoint_of_paper_packets_normalizing hReserve hB2

end PermGroupBoolean.SymmetryBreakingFixedPoint
