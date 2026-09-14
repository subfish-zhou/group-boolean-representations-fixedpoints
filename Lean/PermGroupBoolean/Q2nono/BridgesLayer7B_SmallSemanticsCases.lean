/-
# Q2nono/BridgesLayer7B_SmallSemanticsCases.lean

Small-residual-atom semantic cases for `ReserveMarkerSemantics`.

This file records the honest Lean status of the five `|Λ| ≤ 4` semantic
packets introduced in `BridgesLayer7`: with the current API,
`ResidualAtomCount LD m` is only a cardinality statement about the abstract
type `Q2B2.ResidualAtom LD`. It carries no transport from those atoms to
`BoolSeq n`, no orbit partition data for the concrete `G ≤ S_n`, and no
reserve-marker fields. Consequently the uniform way to produce a semantic
marker is still the already-existing reduction
`reserveMarkerSemantics_of_noNoRepresentable`.

The theorems below therefore close all five small cases *conditional on*
the global Q2nono statement. They are intentionally not named
`..._closed`: an unconditional theorem of that form would be a proof of the
same no-no representation content that Layer 7 is still reducing to paper
reserve-marker input.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-- If the global Q2nono statement is available, then every fixed atom-count
semantic case is immediate from the canonical semantic package associated to
an existing no-no representative. The atom count, admissibility, and cut
hypotheses are unused by this transport lemma; their construction content is
exactly what the open reserve-marker bridge must eventually supply without
assuming Q2nono. -/
theorem reserveMarkerSemanticsAtomCountCasePacket_of_q2nono
    (hQ2nono : Q2NonoConjecture) (m : ℕ) :
    ReserveMarkerSemanticsAtomCountCasePacket m := by
  intro n _ G hG_nontrivial hRep BA LD β _hCount _hAdm _hCut
  exact reserveMarkerSemantics_of_noNoRepresentable
    (hQ2nono n G hG_nontrivial hRep) BA LD β

theorem reserveMarkerSemanticsCase0Packet_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsCase0Packet :=
  reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono 0

theorem reserveMarkerSemanticsCase1Packet_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsCase1Packet :=
  reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono 1

theorem reserveMarkerSemanticsCase2Packet_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsCase2Packet :=
  reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono 2

theorem reserveMarkerSemanticsCase3Packet_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsCase3Packet :=
  reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono 3

theorem reserveMarkerSemanticsCase4Packet_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsCase4Packet :=
  reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono 4

/-- Bundled conditional closure of the five explicit small cases. -/
theorem reserveMarkerSemanticsSmallCasesPacket_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsSmallCasesPacket where
  case0 := reserveMarkerSemanticsCase0Packet_of_q2nono hQ2nono
  case1 := reserveMarkerSemanticsCase1Packet_of_q2nono hQ2nono
  case2 := reserveMarkerSemanticsCase2Packet_of_q2nono hQ2nono
  case3 := reserveMarkerSemanticsCase3Packet_of_q2nono hQ2nono
  case4 := reserveMarkerSemanticsCase4Packet_of_q2nono hQ2nono

/-- Bundled conditional closure of the grouped `m ≤ 4` packet. -/
theorem reserveMarkerSemanticsSmallAtomPacket_of_q2nono
    (hQ2nono : Q2NonoConjecture) :
    ReserveMarkerSemanticsSmallAtomPacket := by
  intro m _hm
  exact reserveMarkerSemanticsAtomCountCasePacket_of_q2nono hQ2nono m

end PermGroupBoolean.Q2nono
