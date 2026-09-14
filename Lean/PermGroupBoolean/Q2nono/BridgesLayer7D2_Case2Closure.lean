/-
# Q2nono/BridgesLayer7D2_Case2Closure.lean

Layer 7D2: honest reduction for the `m = 2` reserve-marker semantics case.

The current Q2B2 API exposes residual atoms as the finite type
`Q2B2.ResidualAtom LD`.  It does not expose enough concrete reserve geometry
to build `ReserveMarkerSemantics` directly from two abstract atoms.  This file
therefore closes the finite bookkeeping:

* `ResidualAtomCount LD 2` is equivalent to a pair of distinct atoms which
  exhausts all residual atoms.
* distinct atoms have distinct witnessing Hom-labels, by `ResidualAtom.ext_beta`;
* the two-atom semantic case is reduced to an explicit pair-constructor packet;
* the pair-constructor packet is further split into the two paper-facing
  alternatives `A₁.K = A₂.K` and `A₁.K ≠ A₂.K`.

No `sorry`, no new `axiom`, and no vacuous semantic closure.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7
import Mathlib.Data.Fintype.EquivFin

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ### Two residual atoms -/

/-- If the encoded residual-atom count is two, then there are exactly two
residual atoms.

As in the singleton extractor, the proof works under the `Fintype` instance
carried by `ResidualAtomCount`.  The equivalence with `Fin 2` supplies the two
atoms, and the `Fin.val < 2` bound supplies exhaustiveness. -/
theorem residualAtomCount_two_exists_pair
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 2) :
    ∃ A₁ A₂ : Q2B2.ResidualAtom LD, A₁ ≠ A₂ ∧
      ∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂ := by
  classical
  rcases hCount with ⟨inst, hcard⟩
  letI : Fintype (Q2B2.ResidualAtom LD) := inst
  let e : Q2B2.ResidualAtom LD ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm 0, e.symm 1, ?_, ?_⟩
  · intro hEq
    exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective hEq)
  · intro A
    have hval : (e A).val = 0 ∨ (e A).val = 1 := by
      have hlt : (e A).val < 2 := (e A).isLt
      omega
    rcases hval with h0 | h1
    · left
      have hIdx : e A = (0 : Fin 2) := Fin.ext h0
      exact e.injective (by simpa using hIdx)
    · right
      have hIdx : e A = (1 : Fin 2) := Fin.ext h1
      exact e.injective (by simpa using hIdx)

/-- Conversely, a distinct exhaustive residual-atom pair gives residual-atom
count two, using the canonical finite instance. -/
theorem residualAtomCount_two_of_exists_pair
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hPair : ∃ A₁ A₂ : Q2B2.ResidualAtom LD, A₁ ≠ A₂ ∧
      ∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂) :
    ResidualAtomCount LD 2 := by
  classical
  rcases hPair with ⟨A₁, A₂, hne, hall⟩
  refine ⟨inferInstance, ?_⟩
  have huniv : (Finset.univ : Finset (Q2B2.ResidualAtom LD)) = {A₁, A₂} := by
    ext A
    constructor
    · intro _
      simpa using hall A
    · intro _
      simp
  rw [← Finset.card_univ, huniv]
  simp [hne]

/-- Two residual atoms in cardinality form are equivalent to a distinct
exhaustive pair of atoms. -/
theorem residualAtomCount_two_iff_exists_pair
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA} :
    ResidualAtomCount LD 2 ↔
      ∃ A₁ A₂ : Q2B2.ResidualAtom LD, A₁ ≠ A₂ ∧
        ∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂ := by
  constructor
  · exact residualAtomCount_two_exists_pair
  · exact residualAtomCount_two_of_exists_pair

/-! ### Two-atom label and visible-subgroup split -/

/-- Distinct residual atoms have distinct witnessing Hom-labels.

This is the only label-level separation available from the current atom API:
`ResidualAtom.ext_beta` says the witnessing label determines the whole atom. -/
theorem residualAtom_beta_ne_of_ne
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    {A B : Q2B2.ResidualAtom LD} (h : A ≠ B) :
    A.β ≠ B.β := by
  intro hβ
  exact h (Q2B2.ResidualAtom.ext_beta hβ)

/-- Atom inequality is equivalent to inequality of the witnessing Hom-labels. -/
theorem residualAtom_ne_iff_beta_ne
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    {A B : Q2B2.ResidualAtom LD} :
    A ≠ B ↔ A.β ≠ B.β := by
  constructor
  · exact residualAtom_beta_ne_of_ne
  · intro hβ hAB
    exact hβ (congrArg Q2B2.ResidualAtom.β hAB)

/-- The visible residual subgroups of a two-atom pair split propositionally into
the two intended paper subcases: same `K` or different `K`. -/
theorem residualAtom_pair_K_eq_or_ne
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (A₁ A₂ : Q2B2.ResidualAtom LD) :
    A₁.K = A₂.K ∨ A₁.K ≠ A₂.K := by
  classical
  exact em (A₁.K = A₂.K)

/-! ### Pair-atom semantic reduction -/

/-- The exact pair-atom paper-side bridge needed to close case 2.

Compared with `ReserveMarkerSemanticsCase2Packet`, this packet is handed the
two residual atoms explicitly, together with the proof that they are distinct
and exhaustive.  A proof of this packet would still have to construct the
concrete `BoolSeq n` reserve-marker data and the no-no movement clause from the
two abstract atoms and the caller's cutting label. -/
structure ReserveMarkerSemanticsCase2PairAtomPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ : Q2B2.ResidualAtom LD) →
        A₁ ≠ A₂ →
        (∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂) →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- A pair-atom semantic bridge closes the `m = 2` reserve-marker semantics
packet. -/
theorem reserveMarkerSemanticsCase2Packet_of_pairAtomPacket
    (h : ReserveMarkerSemanticsCase2PairAtomPacket) :
    ReserveMarkerSemanticsCase2Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  rcases residualAtomCount_two_exists_pair (LD := LD) hCount with
    ⟨A₁, A₂, hne, hall⟩
  exact h.construct G hG_nontrivial hRep BA LD β A₁ A₂ hne hall hAdm hCut

/-- The original case-2 packet implies the pair-atom packet by rebuilding the
cardinality-two hypothesis from the supplied pair.  This is useful as a sanity
check that the pair packet is exactly a bookkeeping refinement, not a stronger
semantic claim. -/
theorem pairAtomPacket_of_reserveMarkerSemanticsCase2Packet
    (h : ReserveMarkerSemanticsCase2Packet) :
    ReserveMarkerSemanticsCase2PairAtomPacket := by
  refine ⟨?_⟩
  intro n _ G hG_nontrivial hRep BA LD β A₁ A₂ hne hall hAdm hCut
  exact h G hG_nontrivial hRep BA LD β
    (residualAtomCount_two_of_exists_pair
      (LD := LD) ⟨A₁, A₂, hne, hall⟩)
    hAdm hCut

/-- Case 2 is equivalent to the explicit pair-atom constructor packet.  The
forward direction is the intended reduction; the reverse direction records
that no semantic content was lost in the finite bookkeeping. -/
theorem reserveMarkerSemanticsCase2Packet_iff_pairAtomPacket :
    ReserveMarkerSemanticsCase2Packet ↔
      ReserveMarkerSemanticsCase2PairAtomPacket := by
  constructor
  · exact pairAtomPacket_of_reserveMarkerSemanticsCase2Packet
  · exact reserveMarkerSemanticsCase2Packet_of_pairAtomPacket

/-! ### Same-K and distinct-K subcase packets -/

/-- Case-2 constructor packet for the subcase where the two residual atoms have
the same visible residual subgroup.  Since the atoms are still distinct,
`residualAtom_beta_ne_of_ne` supplies different witnessing Hom-labels. -/
structure ReserveMarkerSemanticsCase2SameKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ : Q2B2.ResidualAtom LD) →
        A₁ ≠ A₂ →
        (∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂) →
        A₁.K = A₂.K →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Case-2 constructor packet for the subcase where the two residual atoms have
different visible residual subgroups. -/
structure ReserveMarkerSemanticsCase2DistinctKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ : Q2B2.ResidualAtom LD) →
        A₁ ≠ A₂ →
        (∀ A : Q2B2.ResidualAtom LD, A = A₁ ∨ A = A₂) →
        A₁.K ≠ A₂.K →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Bundled same-`K`/different-`K` case-2 constructor obligations. -/
def ReserveMarkerSemanticsCase2KSubcasePacket : Prop :=
  ReserveMarkerSemanticsCase2SameKPacket ∧
    ReserveMarkerSemanticsCase2DistinctKPacket

/-- The two `K` subcase packets compose to the pair-atom packet by classical
case splitting on `A₁.K = A₂.K`. -/
theorem reserveMarkerSemanticsCase2PairAtomPacket_of_KSubcasePackets
    (hSame : ReserveMarkerSemanticsCase2SameKPacket)
    (hDistinct : ReserveMarkerSemanticsCase2DistinctKPacket) :
    ReserveMarkerSemanticsCase2PairAtomPacket := by
  refine ⟨?_⟩
  intro n _ G hG_nontrivial hRep BA LD β A₁ A₂ hne hall hAdm hCut
  classical
  rcases em (A₁.K = A₂.K) with hK | hK
  · exact hSame.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ hne hall hK hAdm hCut
  · exact hDistinct.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ hne hall hK hAdm hCut

/-- The bundled same-`K`/different-`K` subcase packet closes the original
atom-count case-2 packet. -/
theorem reserveMarkerSemanticsCase2Packet_of_KSubcasePacket
    (h : ReserveMarkerSemanticsCase2KSubcasePacket) :
    ReserveMarkerSemanticsCase2Packet :=
  reserveMarkerSemanticsCase2Packet_of_pairAtomPacket
    (reserveMarkerSemanticsCase2PairAtomPacket_of_KSubcasePackets h.1 h.2)

#print axioms residualAtomCount_two_exists_pair
#print axioms residualAtomCount_two_iff_exists_pair
#print axioms residualAtom_ne_iff_beta_ne
#print axioms reserveMarkerSemanticsCase2Packet_iff_pairAtomPacket
#print axioms reserveMarkerSemanticsCase2Packet_of_KSubcasePacket

end PermGroupBoolean.Q2nono
