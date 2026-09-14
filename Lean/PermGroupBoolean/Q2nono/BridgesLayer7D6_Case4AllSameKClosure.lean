/-
# Q2nono/BridgesLayer7D6_Case4AllSameKClosure.lean

Round 18a: close the case-4 all-same-`K` packet by reduction to the existing
residual-atom pair orbit interface.

The direct contradiction route does not close in the current encoding:
round 17c already showed that count four plus a cut produces the four-element
source/target complement orbit, and that orbit has constant visible subgroup
`K`.  Thus the all-same-`K` shape is the forced residual-atom shape, not an
inconsistent one.

What Lean can close is the remaining packet boundary.  The all-same-`K`
quadruple packet is handed four explicit residual atoms with a pairwise
distinctness proof.  In particular it contains a distinct pair.  The large
atom pair-orbit interface from round 12c is stated for any explicit finite
residual-atom pair, not only for `m ≥ 5`, and round 18b closes the same-orbit
branch as contradictory.  Therefore the all-same-`K` case reduces to the
different-orbit pair packet already present in the top-level hypothesis list.

No `sorry`, no new `axiom`, no vacuous semantic construction.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7D5_Case3Case4Closure
import PermGroupBoolean.Q2nono.BridgesLayer7E3_SameOrbitClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace ResidualAtomFinPair

variable {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}

/-- Build a finite-index residual-atom pair from two explicit distinct
residual atoms.  The index representation is the one expected by the
round-12c orbit-split packet. -/
noncomputable def ofAtoms
    (A₁ A₂ : Q2B2.ResidualAtom LD) (hne : A₁ ≠ A₂) :
    ResidualAtomFinPair LD where
  leftIndex := Fintype.equivFin (Q2B2.ResidualAtom LD) A₁
  rightIndex := Fintype.equivFin (Q2B2.ResidualAtom LD) A₂
  distinctIndex := by
    intro hIdx
    exact hne ((Fintype.equivFin (Q2B2.ResidualAtom LD)).injective hIdx)

@[simp] theorem ofAtoms_leftAtom
    (A₁ A₂ : Q2B2.ResidualAtom LD) (hne : A₁ ≠ A₂) :
    (ofAtoms (LD := LD) A₁ A₂ hne).leftAtom = A₁ := by
  simp [ofAtoms, leftAtom]

@[simp] theorem ofAtoms_rightAtom
    (A₁ A₂ : Q2B2.ResidualAtom LD) (hne : A₁ ≠ A₂) :
    (ofAtoms (LD := LD) A₁ A₂ hne).rightAtom = A₂ := by
  simp [ofAtoms, rightAtom]

end ResidualAtomFinPair

/-! ### Case-4 all-same-`K` closure by pair-orbit reduction -/

/-- The all-same-`K` case-4 packet follows from the same/different orbit pair
constructors.  Only the first two atoms and their distinctness are needed:
the pair-orbit packet is already strong enough to build the semantic record
from any explicit distinct residual-atom pair. -/
theorem reserveMarkerSemanticsCase4AllSameKPacket_of_orbitPairPackets
    (hSame : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsCase4AllSameKPacket := by
  refine ⟨?_⟩
  intro n _ G hG_nontrivial hRep BA LD β
    A₁ A₂ _A₃ _A₄ hdistinct _hexhaustive _hK hAdm hCut
  classical
  rcases hdistinct with ⟨h12, _h13, _h14, _h23, _h24, _h34⟩
  let pair : ResidualAtomFinPair LD :=
    ResidualAtomFinPair.ofAtoms (LD := LD) A₁ A₂ h12
  rcases sameGOrbit_or_differentGOrbit pair LD.G with hOrbit | hOrbit
  · exact hSame G hG_nontrivial hRep BA LD β pair hOrbit hAdm hCut
  · exact hDifferent G hG_nontrivial hRep BA LD β pair hOrbit hAdm hCut

/-- Since the same-orbit branch is contradictory in the current residual-atom
encoding, the all-same-`K` case-4 packet reduces to the different-orbit pair
packet alone. -/
theorem reserveMarkerSemanticsCase4AllSameKPacket_of_differentOrbitPairPacket
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsCase4AllSameKPacket :=
  reserveMarkerSemanticsCase4AllSameKPacket_of_orbitPairPackets
    reserveMarkerSemanticsSameOrbitPairPacket_closed
    hDifferent

/-- Consequently the original `m = 4` atom-count case reduces to the
different-orbit pair packet alone.  The route is:
`m = 4` → forced all-same-`K` complement orbit (round 17c), then the
all-same-`K` packet above. -/
theorem reserveMarkerSemanticsCase4Packet_of_differentOrbitPairPacket
    (hDifferent : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    ReserveMarkerSemanticsCase4Packet :=
  reserveMarkerSemanticsCase4Packet_of_allSameKPacket
    (reserveMarkerSemanticsCase4AllSameKPacket_of_differentOrbitPairPacket
      hDifferent)

#print axioms ResidualAtomFinPair.ofAtoms_leftAtom
#print axioms ResidualAtomFinPair.ofAtoms_rightAtom
#print axioms reserveMarkerSemanticsCase4AllSameKPacket_of_orbitPairPackets
#print axioms reserveMarkerSemanticsCase4AllSameKPacket_of_differentOrbitPairPacket
#print axioms reserveMarkerSemanticsCase4Packet_of_differentOrbitPairPacket

end PermGroupBoolean.Q2nono
