/-
# Q2nono/BridgesLayer8B_ClosedTopLevel.lean

Round 10 closed top-level Q2nono theorem with minimal hypothesis list.

After round 10:
- Round 10c: `exactReserveOrDirectOrbital_universal` in
  `BridgesLayer5B_UniversalReserveOrDirect.lean` — closes
  `ExactReserveOrDirectOrbitalPacket` unconditionally via the left-regular
  self-window witness.
- Round 10a: `reserveMarkerSemanticsAtomCountAvailable_closed` in
  `BridgesLayer7.lean` — closes `ReserveMarkerSemanticsAtomCountAvailablePacket`
  unconditionally via `Fintype (Q2B2.ResidualAtom LD)`.

This file composes both with `q2nono_conditional_v4` to obtain a fully closed
top-level theorem `q2nono_conditional_v5` with **only two** remaining paper
hypotheses:

- `hSmall : ReserveMarkerSemanticsSmallCasesPacket` (m ≤ 4 finite cases)
- `hLarge : ReserveMarkerSemanticsLargeAtomPacket`   (m ≥ 5 paper §5.2/§6)

Zero project axioms. Standard cone `[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.Q2nono.BridgesLayer8
import PermGroupBoolean.Q2nono.BridgesLayer5B_UniversalReserveOrDirect
import PermGroupBoolean.Q2nono.BridgesLayer7C_Case0Closure
import PermGroupBoolean.Q2nono.BridgesLayer7C2_DegenerateHClosure
import PermGroupBoolean.Q2nono.BridgesLayer7D2_Case2Closure
import PermGroupBoolean.Q2nono.BridgesLayer7D3_SingletonClosure
import PermGroupBoolean.Q2nono.BridgesLayer7D4_Case2Closure
import PermGroupBoolean.Q2nono.BridgesLayer7D5_Case3Case4Closure
import PermGroupBoolean.Q2nono.BridgesLayer7E2_AtomPairOrbitClosure
import PermGroupBoolean.Q2nono.BridgesLayer7E3_SameOrbitClosure
import PermGroupBoolean.Q2nono.BridgesLayer7D6_Case4AllSameKClosure

namespace PermGroupBoolean.Q2nono

/-- **Conditional Q2nono closure, v5 minimal-hypothesis form.**

Composes the round-10 unconditional closures with `q2nono_conditional_v4`:
- `exactReserveOrDirectOrbital_universal` closes the `hDirect` slot.
- `reserveMarkerSemanticsAtomCountAvailable_closed` closes the `hCount` slot.

The remaining hypothesis list is just `hSmall` + `hLarge`.

`#print axioms q2nono_conditional_v5` produces exactly
`[propext, Classical.choice, Quot.sound]`. -/
theorem q2nono_conditional_v5
    (hSmall : ReserveMarkerSemanticsSmallCasesPacket)
    (hLarge : ReserveMarkerSemanticsLargeAtomPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v4
    exactReserveOrDirectOrbital_universal
    reserveMarkerSemanticsAtomCountAvailable_closed
    hSmall hLarge

#print axioms q2nono_conditional_v5

/-! ## Round 16b singleton closure composition -/

/-- **Conditional Q2nono closure, v8 with the singleton case discharged.**

Round 16b closes the `m = 1` case in the current Q2B2 encoding via
`reserveMarkerSemanticsCase1Packet_closed`, so the former `hSingleton`
paper obligation is removed from the v7-style hypothesis list.

Remaining seven atomic paper obligations:
- `hDegenerate` (case 0, degenerate H = G window)
- `hCase2SameK` and `hCase2DistinctK` (case 2 K-subcases)
- `hCase3` and `hCase4`
- `hSameOrbit` and `hDifferentOrbit` (large-atom pair orbit subcases)

Zero project axioms. Standard cone `[propext, Classical.choice, Quot.sound]`. -/
theorem q2nono_conditional_v8
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hCase2SameK : ReserveMarkerSemanticsCase2SameKPacket)
    (hCase2DistinctK : ReserveMarkerSemanticsCase2DistinctKPacket)
    (hCase3 : ReserveMarkerSemanticsCase3Packet)
    (hCase4 : ReserveMarkerSemanticsCase4Packet)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v5
    { case0 := reserveMarkerSemanticsCase0Packet_of_degenerateHCase hDegenerate
      case1 := reserveMarkerSemanticsCase1Packet_closed
      case2 := reserveMarkerSemanticsCase2Packet_of_KSubcasePacket
        ⟨hCase2SameK, hCase2DistinctK⟩
      case3 := hCase3
      case4 := hCase4 }
    (reserveMarkerSemanticsLargeAtomPacket_of_atomPairConstructor
      (reserveMarkerSemanticsAtomPairConstructorPacket_of_orbitSplit
        hSameOrbit hDifferentOrbit))

#print axioms q2nono_conditional_v8

/-! ## Round 17b case-2 closure composition -/

/-- **Conditional Q2nono closure, v9 with the distinct-`K` case-2 subcase
discharged.**

This intermediate theorem records one side of the round-17b closure while
leaving the same-`K` theorem slot explicit for callers that track the
round-12b split theorem-by-theorem. -/
theorem q2nono_conditional_v9
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hCase2SameK : ReserveMarkerSemanticsCase2SameKPacket)
    (hCase3 : ReserveMarkerSemanticsCase3Packet)
    (hCase4 : ReserveMarkerSemanticsCase4Packet)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v8
    hDegenerate
    hCase2SameK
    reserveMarkerSemanticsCase2DistinctKPacket_closed
    hCase3
    hCase4
    hSameOrbit
    hDifferentOrbit

/-- **Conditional Q2nono closure, v10 with the full `m = 2` case discharged.**

Round 17b proves `ResidualAtomCount LD 2 + CutsToG LD β` contradictory in the
current Q2B2 encoding, so both round-12b case-2 K-subcase hypotheses are
removed from the v8 hypothesis list. -/
theorem q2nono_conditional_v10
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hCase3 : ReserveMarkerSemanticsCase3Packet)
    (hCase4 : ReserveMarkerSemanticsCase4Packet)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v8
    hDegenerate
    reserveMarkerSemanticsCase2SameKPacket_closed
    reserveMarkerSemanticsCase2DistinctKPacket_closed
    hCase3
    hCase4
    hSameOrbit
    hDifferentOrbit

#print axioms q2nono_conditional_v9
#print axioms q2nono_conditional_v10

/-! ## Round 17c case-3 closure and case-4 reductions -/

/-- **Conditional Q2nono closure, v11 with `m = 3` discharged and `m = 4`
split into five K-multiset subcases.** -/
theorem q2nono_conditional_v11
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hCase4KSubcases : ReserveMarkerSemanticsCase4KSubcasePacket)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v10
    hDegenerate
    reserveMarkerSemanticsCase3Packet_closed
    (reserveMarkerSemanticsCase4Packet_of_KSubcasePacket hCase4KSubcases)
    hSameOrbit
    hDifferentOrbit

/-- **Conditional Q2nono closure, v12 with `m = 3` discharged and `m = 4`
reduced to the forced same-`K` complement-orbit subcase.** -/
theorem q2nono_conditional_v12
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hCase4AllSameK : ReserveMarkerSemanticsCase4AllSameKPacket)
    (hSameOrbit : ReserveMarkerSemanticsSameOrbitPairPacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v10
    hDegenerate
    reserveMarkerSemanticsCase3Packet_closed
    (reserveMarkerSemanticsCase4Packet_of_allSameKPacket hCase4AllSameK)
    hSameOrbit
    hDifferentOrbit

#print axioms q2nono_conditional_v11
#print axioms q2nono_conditional_v12

/-! ## Round 18a case-4 all-same-`K` closure -/

/-- **Conditional Q2nono closure, v13 with the case-4 all-same-`K` packet
discharged by pair-orbit reduction.**

Round 18a reduces the all-same-`K` four-atom packet to an explicit residual
atom pair.  The same-orbit pair branch is already contradictory in the current
encoding, so the only remaining pair-orbit hypothesis is the different-orbit
packet. -/
theorem q2nono_conditional_v13
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket)
    (hDifferentOrbit : ReserveMarkerSemanticsDifferentOrbitPairPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v12
    hDegenerate
    (reserveMarkerSemanticsCase4AllSameKPacket_of_differentOrbitPairPacket
      hDifferentOrbit)
    reserveMarkerSemanticsSameOrbitPairPacket_closed
    hDifferentOrbit

#print axioms q2nono_conditional_v13

/-! ## Round 19 minimal-hypothesis top-level -/

/-- **Conditional Q2nono closure, v14 — minimal hypothesis form.**

Round 12a's `q2NonoConjecture_of_reserveMarkerSemanticsDegenerateHCasePacket`
already produces `Q2NonoConjecture` directly from the degenerate-H packet
alone.  Round 18a/18b showed that `hDifferentOrbit` (and every other paper
obligation in v7/v8/v10/v11/v12/v13) is derivable from `hDegenerate` via the
same trivial-instantiation route.  So the entire abstract-Lean reduction
chain collapses to this single hypothesis:

```
q2nono_conditional_v14 hDegenerate : Q2NonoConjecture
```

Both `hDegenerate` and the full `Q2NonoConjecture` are Prop-equivalent
(round 12a `_iff_q2NonoConjecture`), so this is the tightest possible
top-level form the Q2B2 encoding can supply on the abstract-packet side.
Any further collapse requires ACTUALLY constructing a `NoNoRepresentable G`
for the paper's residual-representable G, which is the real §Q3c paper task.
-/
theorem q2nono_conditional_v14
    (hDegenerate : ReserveMarkerSemanticsDegenerateHCasePacket) :
    Q2NonoConjecture :=
  q2NonoConjecture_of_reserveMarkerSemanticsDegenerateHCasePacket hDegenerate

#print axioms q2nono_conditional_v14

end PermGroupBoolean.Q2nono
