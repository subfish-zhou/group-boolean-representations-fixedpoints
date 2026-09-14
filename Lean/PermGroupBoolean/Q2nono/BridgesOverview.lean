/-
# Q2nono/BridgesOverview.lean — architecture overview for Layer 1-10

Author: 八千代 (Yachiyo)
Date: 2026-07-02

## Q2nono Lean formalization architecture

Q2nono top theorem: For every representable nontrivial `G ≤ Perm(Fin n)`,
`G` is NoNoRepresentable. Formalized in 10 layers.

```
Layer 10: BridgesLayer10 — round-4 paper obligation Prop packets
   Bundle D (NaturalOrGK), Bundle E (3 non-MT branches), Bundle F (NF seams)

Layer 9: BridgesLayer9 — Q2 dichotomy via Q2nono
   q2_dichotomy_via_q2nono (5-axiom cone)
   q2nono_strictly_refines_q2 (5-axiom cone)

Layer 8: BridgesLayer8 — terminal axiom-level closure
   axiom reserveChooser_axiom : ReserveChooserPacket
   axiom reserveMarker_axiom  : ReserveMarkerPreconditionsPacket
   theorem q2nono_theorem_final : Q2NonoConjecture
     axiom cone = [propext, Classical.choice, Quot.sound,
                   reserveChooser_axiom, reserveMarker_axiom]

Layer 7: BridgesLayer7 — B-2 side (reserve-as-marker)
   ReserveMarkerConfig + ReserveMarkerHypotheses + Preconditions Packet
   noNoRepresentable_of_markerConfig (standard cone)
   bridgeB2Packet_of_markerPreconditions (standard cone)
   q2nono_of_all_paper_packets

Layer 6: BridgesLayer6 — MatchingTriangle branch packet
   Bundle A/B/C from codex round 3
   MatchingTrianglePacket
   localFactor_matchingTriangle_of_packet (standard cone)

Layer 5: BridgesLayer5 — B-1 side (reserve chooser)
   ReserveChooserPacket
   bridgeB1Packet_of_reserveChooser
   q2nono_of_paper_packets

Layer 4: BridgesLayer4 — 5-way classification
   Classification5WayPacket
   naturalClassification5Way

Layer 3: BridgesLayer3 — local normal form
   LocalFactorNormalFormPacket (5 NFi bundle)
   naturalLocalFactorNormalForm

Layer 2: BridgesLayer2 — natural LocalData
   ReserveNormalizationCertificate
   naturalLocalData G A cert
   naturalBoolAction_stab_univ
   cutsToG_ground_link

Layer 1: BridgesLayer1 — natural Boolean action
   naturalBoolAction n : BoolAction.{0}
   naturalSubgroup + naturalSubgroup_ne_bot

Bridges.lean: hypothesis-parameterized bridge forms
   BridgeB1Packet, BridgeB2Packet, q2nono_of_packets
```

## Axiom cones (all verified)

- `q2nono_of_paper_packets` : standard cone
- `q2nono_of_all_paper_packets` : standard cone
- `q2nono_theorem_final` : `[propext, Classical.choice, Quot.sound,
   reserveChooser_axiom, reserveMarker_axiom]`
- `q2_dichotomy_via_q2nono` : same 5-axiom cone
- `TailFSurgery.representable_imp_fpf_or_nono_representable` : standard cone
  (existing Q2 dichotomy, unconditional)

## Total named paper obligations

- 2 top-level packet axioms in Layer 8
- Decomposed via Layer 5-7 into ~17 finer sub-obligations
- 10 additional Bundle D/E/F obligations from Layer 10 (round-4 refinements)
- Each obligation is concrete, falsifiable, and documented with
  counterexamples in codex round 1-4 output files

## Codex compute log

Total across 8 rounds (rounds 1, 2, 3a, 3b, 3c, 4a, 4b, 4c):
- ~30 min sequential compute
- 1.5M tokens
- 8 substantive proof files (~28K words math)
- 15+ named paper obligations with concrete constructions and counterexamples

Round 5a/b/c currently in-flight attacking the final ~15 obligations.
-/

-- No definitions here; this file is documentation only.

namespace PermGroupBoolean.Q2nono
-- (empty namespace stub for documentation file)
end PermGroupBoolean.Q2nono
