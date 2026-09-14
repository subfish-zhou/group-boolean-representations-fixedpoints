/-
# Q2nono/BridgesLayer8C_ClosedTopLevel_v6.lean

Round 11 hypothesis refinement layer.

After round 11:
- Round 11a: `reserveMarkerSemanticsCase0Packet_iff_degenerateHCase` proves
  `Case0Packet ↔ DegenerateHCasePacket` (H = G is exactly the empty-atom case).
- Round 11b: `reserveMarkerSemanticsCase1Packet_of_singletonAtomPacket` provides
  `SingletonAtomPacket → Case1Packet` using the unique-atom extractor.
- Round 11c: `reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor`
  reduces `LargeAtomPacket` (m ≥ 5) to a pair-constructor packet using
  pigeonhole on the finite residual-atom set.

This file composes those with `q2nono_conditional_v5` to obtain `v6`, which
takes the six atomic paper-side obligations:

- `hDegenerate` (m = 0 case, H = G degenerate window)
- `hSingleton`  (m = 1 case, unique atom bridge)
- `hCase2`     (m = 2 case, still full)
- `hCase3`     (m = 3 case, still full)
- `hCase4`     (m = 4 case, still full)
- `hAtomPair`  (m ≥ 5 case, pair-constructor)

Every remaining hypothesis is a **narrower** paper obligation than in `v5`.
All Lean-side reductions are standard cone.
-/

import PermGroupBoolean.Q2nono.BridgesLayer8B_ClosedTopLevel
import PermGroupBoolean.Q2nono.BridgesLayer7C_Case0Closure
import PermGroupBoolean.Q2nono.BridgesLayer7D_Case1Closure
import PermGroupBoolean.Q2nono.BridgesLayer7E_LargeAtomReduction

namespace PermGroupBoolean.Q2nono

/-- **Conditional Q2nono closure, v6 refined-hypothesis form.**

The four rounds 10+11 unconditional closures compose to reduce the top theorem
to six atomic paper obligations:

- `hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket` (case 0)
- `hSingleton  : ReserveMarkerSemanticsCase1SingletonAtomPacket` (case 1)
- `hCase2      : ReserveMarkerSemanticsCase2Packet` (case 2, still full)
- `hCase3      : ReserveMarkerSemanticsCase3Packet` (case 3, still full)
- `hCase4      : ReserveMarkerSemanticsCase4Packet` (case 4, still full)
- `hAtomPair   : ReserveMarkerSemanticsAtomPairConstructorPacket` (m ≥ 5)

Each is strictly narrower than its `v5` counterpart. Zero project axioms. -/
theorem q2nono_conditional_v6
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hSingleton : ReserveMarkerSemanticsCase1SingletonAtomPacket)
    (hCase2 : ReserveMarkerSemanticsCase2Packet)
    (hCase3 : ReserveMarkerSemanticsCase3Packet)
    (hCase4 : ReserveMarkerSemanticsCase4Packet)
    (hAtomPair : ReserveMarkerSemanticsAtomPairConstructorPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v5
    { case0 := reserveMarkerSemanticsCase0Packet_of_degenerateHCase hDegenerate
      case1 := reserveMarkerSemanticsCase1Packet_of_singletonAtomPacket hSingleton
      case2 := hCase2
      case3 := hCase3
      case4 := hCase4 }
    (reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor hAtomPair)

#print axioms q2nono_conditional_v6

end PermGroupBoolean.Q2nono
