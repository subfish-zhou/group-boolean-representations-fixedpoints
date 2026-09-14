/-
# Q2nono/BridgesLayer7E_LargeAtomReduction.lean

Large-residual-atom reductions for `ReserveMarkerSemantics`.

Round 11c target: reduce `ReserveMarkerSemanticsLargeAtomPacket` to a more
mechanical form without adding paper axioms.

The current `Q2B2.LocalData` API exposes the residual atoms only as the finite
type `Q2B2.ResidualAtom LD`.  It does not yet expose:

* an action of the concrete ambient `G ≤ Equiv.Perm (Fin n)` on those atoms;
* orbit-closure / same-orbit predicates on atoms;
* a map from atom data into the concrete reserve-marker fields
  `U F C A R α f`.

Consequently the fully geometric §5.2/§6 construction cannot be derived from
`5 ≤ |Λ|` alone in this file.  What Lean can close here is the finite
bookkeeping:

1. replace the arbitrary `m` and `ResidualAtomCount LD m` witness by the
   canonical `Fintype.card (Q2B2.ResidualAtom LD)`;
2. expose the mechanically available distinct atom pair when the canonical
   count is at least five;
3. name the pair-indexed constructor packet that would close the large case.

No `sorry`, no new `axiom`, no `opaque`, no vacuous `True` packet.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ### Canonical residual-atom count -/

/-- Any explicit `ResidualAtomCount LD m` agrees with the canonical finite
cardinality of `Q2B2.ResidualAtom LD`.

`ResidualAtomCount` intentionally quantifies over a `Fintype` instance.  This
lemma removes that noncanonical bookkeeping by comparing the witness instance
with the canonical instance from `Q2B2.ResidualAtom.instFintype`. -/
theorem residualAtomCount_eq_canonical_card
    {BA : Q2B2.BoolAction} (LD : Q2B2.LocalData BA) (m : ℕ)
    (hCount : ResidualAtomCount LD m) :
    Fintype.card (Q2B2.ResidualAtom LD) = m := by
  rcases hCount with ⟨inst, hinst⟩
  have hcard :
      @Fintype.card (Q2B2.ResidualAtom LD)
          (Q2B2.ResidualAtom.instFintype LD) =
        @Fintype.card (Q2B2.ResidualAtom LD) inst := by
    exact @Fintype.card_congr
      (Q2B2.ResidualAtom LD) (Q2B2.ResidualAtom LD)
      (Q2B2.ResidualAtom.instFintype LD) inst
      (Equiv.refl (Q2B2.ResidualAtom LD))
  exact hcard.trans hinst

/-- Canonical-card form of the large-atom semantic packet.

This is the same mathematical obligation as
`ReserveMarkerSemanticsLargeAtomPacket`, but the arbitrary `m` and
`ResidualAtomCount` witness have been eliminated.  The only size hypothesis is
the canonical finite cardinality of the residual atom type. -/
def ReserveMarkerSemanticsCanonicalLargeAtomPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
      (β : Q2B2.HomLabel BA),
      5 ≤ Fintype.card (Q2B2.ResidualAtom LD) →
      Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsNoNoMove S

/-- The canonical-card packet implies the original `m`-indexed large packet. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_canonical
    (h : ReserveMarkerSemanticsCanonicalLargeAtomPacket) :
    ReserveMarkerSemanticsLargeAtomPacket := by
  intro n _ G hG_nontrivial hRep BA LD β m hCount hLarge hAdm hCut
  have hcard_eq :
      Fintype.card (Q2B2.ResidualAtom LD) = m :=
    residualAtomCount_eq_canonical_card LD m hCount
  have hLarge_card : 5 ≤ Fintype.card (Q2B2.ResidualAtom LD) := by
    rwa [hcard_eq]
  exact h G hG_nontrivial hRep BA LD β hLarge_card hAdm hCut

/-- The original large packet implies the canonical-card packet by using the
canonical residual-atom count. -/
theorem reserveMarkerSemanticsCanonicalLargeAtomPacket_of_large
    (h : ReserveMarkerSemanticsLargeAtomPacket) :
    ReserveMarkerSemanticsCanonicalLargeAtomPacket := by
  intro n _ G hG_nontrivial hRep BA LD β hLarge hAdm hCut
  exact h G hG_nontrivial hRep BA LD β
    (Fintype.card (Q2B2.ResidualAtom LD))
    (residualAtomCount_card LD) hLarge hAdm hCut

/-- `ReserveMarkerSemanticsLargeAtomPacket` is equivalent to the canonical-card
large packet.  This is the main bookkeeping reduction in this file. -/
theorem reserveMarkerSemanticsCanonicalLargeAtomPacket_iff :
    ReserveMarkerSemanticsCanonicalLargeAtomPacket ↔
      ReserveMarkerSemanticsLargeAtomPacket :=
  ⟨reserveMarkerSemanticsLargeAtomPacket_of_canonical,
    reserveMarkerSemanticsCanonicalLargeAtomPacket_of_large⟩

/-! ### Mechanically available atom pairs for Strategy A -/

/-- A distinguished pair of residual atoms.  The current API has no orbit data,
so this is only the finite atom-pair skeleton needed by the intended
pigeonhole/orbit-closure strategy. -/
structure ResidualAtomPair {BA : Q2B2.BoolAction}
    (LD : Q2B2.LocalData BA) : Type where
  left : Q2B2.ResidualAtom LD
  right : Q2B2.ResidualAtom LD
  distinct : left ≠ right

/-- If the canonical residual-atom count is at least five, then a distinct
residual-atom pair exists. -/
theorem exists_residualAtomPair_of_five_le_card
    {BA : Q2B2.BoolAction} (LD : Q2B2.LocalData BA)
    (hLarge : 5 ≤ Fintype.card (Q2B2.ResidualAtom LD)) :
    Nonempty (ResidualAtomPair LD) := by
  obtain ⟨A, B, hAB⟩ :=
    Fintype.exists_pair_of_one_lt_card
      (α := Q2B2.ResidualAtom LD)
      (lt_of_lt_of_le (by decide : 1 < 5) hLarge)
  exact ⟨{ left := A, right := B, distinct := hAB }⟩

/-- The same pair-existence fact, starting from an arbitrary
`ResidualAtomCount LD m` witness. -/
theorem exists_residualAtomPair_of_residualAtomCount
    {BA : Q2B2.BoolAction} (LD : Q2B2.LocalData BA) (m : ℕ)
    (hCount : ResidualAtomCount LD m) (hLarge : 5 ≤ m) :
    Nonempty (ResidualAtomPair LD) := by
  have hcard_eq :
      Fintype.card (Q2B2.ResidualAtom LD) = m :=
    residualAtomCount_eq_canonical_card LD m hCount
  exact exists_residualAtomPair_of_five_le_card LD (by rwa [hcard_eq])

/-- A finite-indexed residual atom pair.  This is the Strategy-B friendly
version: the atoms are selected by indices in
`Fin (Fintype.card (Q2B2.ResidualAtom LD))`, and can be transported to actual
atoms through `Fintype.equivFin`. -/
structure ResidualAtomFinPair {BA : Q2B2.BoolAction}
    (LD : Q2B2.LocalData BA) : Type where
  leftIndex : Fin (Fintype.card (Q2B2.ResidualAtom LD))
  rightIndex : Fin (Fintype.card (Q2B2.ResidualAtom LD))
  distinctIndex : leftIndex ≠ rightIndex

namespace ResidualAtomFinPair

variable {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}

/-- The atom selected by the left finite index. -/
noncomputable def leftAtom (p : ResidualAtomFinPair LD) :
    Q2B2.ResidualAtom LD :=
  (Fintype.equivFin (Q2B2.ResidualAtom LD)).symm p.leftIndex

/-- The atom selected by the right finite index. -/
noncomputable def rightAtom (p : ResidualAtomFinPair LD) :
    Q2B2.ResidualAtom LD :=
  (Fintype.equivFin (Q2B2.ResidualAtom LD)).symm p.rightIndex

/-- Distinct indices select distinct residual atoms. -/
theorem leftAtom_ne_rightAtom (p : ResidualAtomFinPair LD) :
    p.leftAtom ≠ p.rightAtom := by
  intro hAtoms
  apply p.distinctIndex
  have h := congrArg (Fintype.equivFin (Q2B2.ResidualAtom LD)) hAtoms
  simpa [leftAtom, rightAtom] using h

/-- Turn a finite-index pair into an actual residual-atom pair. -/
noncomputable def toResidualAtomPair
    (p : ResidualAtomFinPair LD) : ResidualAtomPair LD where
  left := p.leftAtom
  right := p.rightAtom
  distinct := p.leftAtom_ne_rightAtom

end ResidualAtomFinPair

/-- The canonical first two residual indices, available whenever there are at
least five residual atoms.  This is a completely finite choice; it does not
use any paper geometry. -/
noncomputable def residualAtomFinPair_zero_one
    {BA : Q2B2.BoolAction} (LD : Q2B2.LocalData BA)
    (hLarge : 5 ≤ Fintype.card (Q2B2.ResidualAtom LD)) :
    ResidualAtomFinPair LD where
  leftIndex :=
    ⟨0, lt_of_lt_of_le (by decide : 0 < 5) hLarge⟩
  rightIndex :=
    ⟨1, lt_of_lt_of_le (by decide : 1 < 5) hLarge⟩
  distinctIndex := by
    intro h01
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega

/-! ### Pair-constructor sufficient packet -/

/-- Pair-indexed large-atom constructor packet.

This is the smallest current Lean-facing target for Strategy A/B: after Lean
has reduced `m ≥ 5` to a finite residual-atom pair, the remaining paper work is
to use such a pair to build the full `ReserveMarkerSemantics` record and the
NoNo movement clause.

The packet intentionally does **not** assert any orbit-closure condition,
because no such relation is currently present in the `Q2B2.ResidualAtom` API.
When the orbit action is added, this packet should be refined by adding the
same-orbit/closure predicate to the `pair` input. -/
def ReserveMarkerSemanticsAtomPairConstructorPacket : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
      (β : Q2B2.HomLabel BA),
      ResidualAtomFinPair LD →
      Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
      ∃ S : ReserveMarkerSemantics G LD β,
        ReserveMarkerSemanticsNoNoMove S

/-- Task-facing alias for the smaller large-atom obligation.

The name is intentionally generic: downstream rounds can refine the underlying
packet by replacing `ReserveMarkerSemanticsAtomPairConstructorPacket` with a
same-orbit-pair or orbit-closure-pair constructor without changing callers that
consume `SmallerLargeReduction`. -/
abbrev SmallerLargeReduction : Prop :=
  ReserveMarkerSemanticsAtomPairConstructorPacket

/-- A pair-indexed constructor closes the canonical-card large packet. -/
theorem reserveMarkerSemanticsCanonicalLargeAtomPacket_of_atomPairConstructor
    (h : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    ReserveMarkerSemanticsCanonicalLargeAtomPacket := by
  intro n _ G hG_nontrivial hRep BA LD β hLarge hAdm hCut
  exact h G hG_nontrivial hRep BA LD β
    (residualAtomFinPair_zero_one LD hLarge) hAdm hCut

/-- A pair-indexed constructor closes the original large-atom packet. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor
    (h : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    ReserveMarkerSemanticsLargeAtomPacket :=
  reserveMarkerSemanticsLargeAtomPacket_of_canonical
    (reserveMarkerSemanticsCanonicalLargeAtomPacket_of_atomPairConstructor h)

/-- Named consumer for the task-facing `SmallerLargeReduction` alias. -/
theorem reserveMarkerSemanticsLargeAtomPacket_of_smallerLargeReduction
    (h : SmallerLargeReduction) :
    ReserveMarkerSemanticsLargeAtomPacket :=
  reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor h

#print axioms residualAtomCount_eq_canonical_card
#print axioms reserveMarkerSemanticsCanonicalLargeAtomPacket_iff
#print axioms exists_residualAtomPair_of_five_le_card
#print axioms reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor
#print axioms reserveMarkerSemanticsLargeAtomPacket_of_smallerLargeReduction

end PermGroupBoolean.Q2nono
