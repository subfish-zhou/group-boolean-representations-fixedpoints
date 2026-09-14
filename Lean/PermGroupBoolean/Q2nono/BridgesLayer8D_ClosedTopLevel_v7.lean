/-
# Q2nono/BridgesLayer8D_ClosedTopLevel_v7.lean

Round 12 refined hypothesis composition.

Round 12 established three key structural results:
- 12a (7C2): `ReserveMarkerSemanticsDegenerateHCasePacket ↔ Q2NonoConjecture`
  — the case0 obligation is exactly as strong as full Q2nono. This
  documents the honest paper-side lower bound: no more mechanical
  reduction can shrink this specific case.
- 12b (7D2): `Case2PairAtomPacket ↔ Case2Packet` (Prop-equivalent bookkeeping);
  further reduced to `Case2SameKPacket + Case2DistinctKPacket` K-subcase split.
- 12c (7E2): `AtomPairConstructorPacket ↔ SameOrbitPair + DifferentOrbitPair`
  G-orbit split.

This file composes case2 K-subcase and atom-pair orbit-split reductions
with `q2nono_conditional_v6` to obtain v7 with strictly narrower atomic
obligations for cases 2 and ≥5.

Cases 0, 1, 3, 4 remain unchanged from v6 (12a's finding shows case0 is
already Q2nono-strong; 12b/12c did not target 1/3/4).
-/

import PermGroupBoolean.Q2nono.BridgesLayer8C_ClosedTopLevel_v6
import PermGroupBoolean.Q2nono.BridgesLayer7D2_Case2Closure
import PermGroupBoolean.Q2nono.BridgesLayer7E2_AtomPairOrbitClosure

namespace PermGroupBoolean.Q2nono

/-- **Conditional Q2nono closure, v7 with case2 K-subcase and atom-pair orbit-split.**

Round 12 refinements applied:
- `hCase2` → `hCase2SameK + hCase2DistinctK` (K-subcase split)
- `hAtomPair` → `hSameOrbit + hDifferentOrbit` (G-orbit split)

Total 8 atomic paper obligations:
- `hDegenerate`   (case 0, degenerate H = G window; = Q2nono itself per 12a)
- `hSingleton`    (case 1, unique atom bridge)
- `hCase2SameK`   (case 2 subcase: two atoms with same K)
- `hCase2DistinctK` (case 2 subcase: two atoms with distinct K)
- `hCase3`        (case 3, still full)
- `hCase4`        (case 4, still full)
- `hSameOrbit`    (m ≥ 5, atom pair in same G-orbit)
- `hDifferentOrbit` (m ≥ 5, atom pair in different G-orbits)

Zero project axioms. Standard cone `[propext, Classical.choice, Quot.sound]`. -/
theorem q2nono_conditional_v7
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hSingleton : ReserveMarkerSemanticsCase1SingletonAtomPacket)
    (hCase2SameK : ReserveMarkerSemanticsCase2SameKPacket)
    (hCase2DistinctK : ReserveMarkerSemanticsCase2DistinctKPacket)
    (hCase3 : ReserveMarkerSemanticsCase3Packet)
    (hCase4 : ReserveMarkerSemanticsCase4Packet)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v6
    hDegenerate
    hSingleton
    (reserveMarkerSemanticsCase2Packet_of_KSubcasePacket
      ⟨hCase2SameK, hCase2DistinctK⟩)
    hCase3
    hCase4
    (reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
      hSameOrbit hDifferentOrbit)

#print axioms q2nono_conditional_v7

end PermGroupBoolean.Q2nono
