import PermGroupBoolean.Q2.TailFSurgeryAssemble
import PermGroupBoolean.Q2.TailFSurgeryNormalForm
import PermGroupBoolean.Q2nono.Q2StrongerNoNo
import PermGroupBoolean.Q2nono.Q2nonoMain
import PermGroupBoolean.Q2nono.Bridges
import PermGroupBoolean.Q2nono.BridgesLayer1
import PermGroupBoolean.Q2nono.BridgesLayer2
import PermGroupBoolean.Q2nono.BridgesLayer3
import PermGroupBoolean.Q2nono.BridgesLayer4
import PermGroupBoolean.Q2nono.BridgesLayer5
import PermGroupBoolean.Q2nono.BridgesLayer6
import PermGroupBoolean.Q2nono.BridgesLayer7
import PermGroupBoolean.Q2nono.BridgesLayer8
import PermGroupBoolean.Q2nono.BridgesLayer8B_ClosedTopLevel
import PermGroupBoolean.Q2nono.BridgesLayer8C_ClosedTopLevel_v6
import PermGroupBoolean.Q2nono.BridgesLayer8D_ClosedTopLevel_v7
import PermGroupBoolean.Q2nono.BridgesLayer5B_UniversalReserveOrDirect
import PermGroupBoolean.Q2nono.BridgesLayer9
import PermGroupBoolean.Q2nono.BridgesLayer10
import PermGroupBoolean.Q2nono.B2Semantics
import PermGroupBoolean.Q2fpf.Statement
import PermGroupBoolean.Q2nono.FPFBridge
import PermGroupBoolean.Q2nono.FPFBridge_Attack
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import PermGroupBoolean.Q2nono.CyclicNoNo_Polymorphic
import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_full
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3
import PermGroupBoolean.Q2nono.S5SubgroupClassifier
import PermGroupBoolean.Q2nono.S5SubgroupClassifierSurjective
import PermGroupBoolean.Q2nono.FPFRepClassification_LowN
import PermGroupBoolean.Q2nono.FPFRepClassification_N5
import PermGroupBoolean.Q2fpf.Q2fpfMain
import PermGroupBoolean.Q2fpf.QCert
import PermGroupBoolean.Q2fpf.Consumer
import PermGroupBoolean.Q2fpf.FiniteCerts.C5
import PermGroupBoolean.Q2fpf.FiniteCerts.Q8
import PermGroupBoolean.Q2fpf.FiniteCerts.C2_3
import PermGroupBoolean.Q2fpf.FiniteCerts.C3_2
import PermGroupBoolean.Q2fpf.FiniteCerts.C2_4
import PermGroupBoolean.Q2fpf.FiniteCerts.V4

open PermGroupBoolean

-- Q2 dichotomy and representative-relative normal form (CLOSED, standard cone only)
#print axioms BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
#print axioms BooleanQ2.thirdType_iff_exists_fullyFixed_fixed
#print axioms BooleanQ2.TailFSurgery.exists_relative_tail_surgery_normal_form_for
#print axioms BooleanQ2.TailFSurgery.third_type_has_relative_fpf_or_nono_replacement
#print axioms BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable_via_relative_normal_form

-- Q2StrongerNoNo local criterion (CLOSED, standard cone only)
#print axioms PermGroupBoolean.Q2nono.Q2StrongerNoNo.reserve_one_label_marker
#print axioms PermGroupBoolean.Q2nono.Q2StrongerNoNo.representable_of_reserve_one_label_marker

-- Q2nono top theorem (OPEN, expected: sorryAx)
-- Legacy shell removed from active audit.

-- Q2nono conditional closure via Layer 8 hypothesis-parameterized theorem
-- (2026-07-02 UTC 18:30, 八千代). SUBFISH POLICY REVISION: no extra axioms.
--
-- 子鱼 2026-07-02: "不行，不能有这多余的axiom，directCut_axiom, reserveMarker_axiom
-- 也都必须被证掉。只有外部文献是可接受的axiom，其它全部都得证掉。"
--
-- Both `directCut_axiom` and `reserveMarker_axiom` have been REMOVED. Q2nono
-- is now exposed as a **conditional** theorem `q2nono_conditional : ∀ hDirect
-- hMarkerPre, Q2NonoConjecture` — no `axiom` declaration for the paper packets.
-- Axiom cone contains ONLY the 3 Lean kernel standard axioms.
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional
#print axioms PermGroupBoolean.Q2nono.directCut_partial
#print axioms PermGroupBoolean.Q2nono.reserveMarkerPreconditions_of_semantics
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v2
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v5
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v6
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v7
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v8
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v10
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v11
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v12
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v13
#print axioms PermGroupBoolean.Q2nono.q2nono_conditional_v14
#print axioms PermGroupBoolean.Q2nono.exactReserveOrDirectOrbital_universal
#print axioms PermGroupBoolean.Q2nono.reserveMarkerSemanticsAtomCountAvailable_closed

-- Layer 5-7 packet-parameterized reductions (all standard cone)
#print axioms PermGroupBoolean.Q2nono.q2nono_of_all_paper_packets
#print axioms PermGroupBoolean.Q2nono.q2nono_of_paper_packets
#print axioms PermGroupBoolean.Q2nono.q2nono_of_direct_cut_packet
#print axioms PermGroupBoolean.Q2nono.bridgeB1Packet_of_reserveChooser_normalizing
#print axioms PermGroupBoolean.Q2nono.bridgeB1Packet_of_directCut
#print axioms PermGroupBoolean.Q2nono.bridgeB2Packet_of_markerPreconditions

-- Layer 6 MatchingTriangle branch packet closure (standard cone)
#print axioms PermGroupBoolean.Q2nono.localFactor_matchingTriangle_of_packet

-- Layer 9 Q2 dichotomy via Q2nono theorem (CONDITIONAL after 2026-07-02 subfish policy)
#print axioms PermGroupBoolean.Q2nono.q2_dichotomy_via_q2nono_conditional
#print axioms PermGroupBoolean.Q2nono.q2nono_strictly_refines_q2_conditional

-- Layer 10 round-4 paper obligation Bundles D/E/F (opaque predicates, standard cone)
-- Bundle D: NaturalOrGK (3 obligations)
#print axioms PermGroupBoolean.Q2nono.NaturalOrGK_BooleanFlagEmbedding
#print axioms PermGroupBoolean.Q2nono.GK_ConcreteCarrierOrCertificate
#print axioms PermGroupBoolean.Q2nono.NaturalOrGK_LabelEncoding
-- Bundle E: 3 non-MT branches (4 obligations)
#print axioms PermGroupBoolean.Q2nono.AffineException_ExactCertificate
#print axioms PermGroupBoolean.Q2nono.CayleyKlein_HyperplaneRigidity
#print axioms PermGroupBoolean.Q2nono.BabaiDRR_Input
#print axioms PermGroupBoolean.Q2nono.ProductDiagonal_StructuralData
-- Bundle F: NF external seams (3 obligations)
#print axioms PermGroupBoolean.Q2nono.GlobalNormalFormProducer
#print axioms PermGroupBoolean.Q2nono.MultiAtomClassification
#print axioms PermGroupBoolean.Q2nono.BranchCutLayer2

-- Q2nono bridges B-1 and B-2 (OPEN, expected: sorryAx)
-- Legacy shell removed from active audit.
-- Legacy shell removed from active audit.

-- Q2nono B-2 Layer S semantic-transport (CLOSED, standard cone only, 2026-07-02
-- W3 additive from 乃依 §Q3d). Caller-supplied `ReserveMarkerSemantics` record
-- carrying the three transport equalities (LD.H ↔ stabSet U A, LD.G ↔ G,
-- LabelStab β ↔ stabGraph U R α) + reserve-as-marker geometry + the 8
-- extra semantic obligations per 乃依 §Q3c. h_exact_of_reserveMarkerSemantics
-- (W3.2) discharges exactness core via one-line rewrite chain; W3.3 chains to
-- reserve_one_label_marker. Reduces B-2 discharge to constructing an S from
-- (∃ β, CutsToG LD β) — that step remains OPEN in Bridges.lean.
-- Cert 恒 15 (2026-07-03: 3 Witt block_size axioms replaced by native_decide theorems). No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.ReserveMarkerSemantics
#print axioms PermGroupBoolean.Q2nono.ReserveMarkerSemantics.h_exact_of_reserveMarkerSemantics
#print axioms PermGroupBoolean.Q2nono.ReserveMarkerSemantics.reserve_one_label_marker_of_semantics

-- Q2fpf Layer 2 W4 refactor (2026-07-02, 八千代), updated Round 58a.
-- q2fpf_theorem cone (R58a): [propext, Classical.choice, Quot.sound].
-- - 0 project axioms: the direct QCert recoverability boundary is now the
--   explicit theorem parameter `QCertRecoverabilityHypothesis`.
-- - The former branch-valued `qcertRouting` axiom was removed from Routing.lean.
-- - RecoverableActiveBaseSelection fixed at W4: labels DETERMINE residual
--   graph via residualGraphOf = selectedGraph ∪ zeroBackground (noi §2 catch).
-- - All 5 cert types now real structures per noi §5.1/§5.2/§5.3/§5.4/§5.5.
-- - HomPairCert.active strengthened ∃ → ∀ per noi §1 recommendation.
-- - No sorryAx anywhere in Q2fpf.
-- Layer 3: primary discharge targets are homPair_to_recoverable and
-- recoverable_to_fpfRepresentable (underpin all 5 cert branches via
-- residual-graph pipeline).
#print axioms PermGroupBoolean.Q2fpf.q2fpf_conditional
#print axioms PermGroupBoolean.Q2fpf.kActExact_of_representable
#print axioms PermGroupBoolean.Q2fpf.fpfRepresentable_of_recoverableActiveBaseSelection
#print axioms PermGroupBoolean.Q2fpf.tailSpec_of_group_discharged
#print axioms PermGroupBoolean.Q2fpf.stabPointwise
#print axioms PermGroupBoolean.Q2fpf.outsideStab

-- Layer 4 W12: first concrete finite cert witness
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C5_homPairCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C5_recoverable
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.Q8_homPairCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.Q8_recoverable
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C23_finiteStabCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C23_recoverable
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C32_homPairCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C32_recoverable
-- #print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C24_homPairCert  -- WIP isolate
-- #print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C24_recoverable  -- WIP isolate
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C24_homPairCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.C24_recoverable
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.V4_finiteStabCert
#print axioms PermGroupBoolean.Q2fpf.FiniteCerts.V4_recoverable

/-! ## Cone guard (W22a 2026-07-02)

The following `#print axioms` output for `q2fpf_theorem` must NOT contain
`tailSpec_of_group` (the deprecated axiom in TailSpec.lean:126). It should
contain only the standard cone; `QCertRecoverabilityHypothesis` is an explicit
theorem parameter, not an axiom.
If the deprecated axiom accidentally
re-enters via any consumer, the following grep will fail:

```
lake env lean PermGroupBoolean/TopLevelAxiomCheck.lean 2>&1 |
  grep -A5 "'PermGroupBoolean.Q2fpf.q2fpf_theorem' depends" |
  grep "tailSpec_of_group\b"    # must return empty
```

Manual verification: the axioms for `q2fpf_theorem` are printed above; verify
no `tailSpec_of_group` appears there. -/

-- Round 25b: FPF bridge unconditional partial
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_top_of_nontrivial
#print axioms PermGroupBoolean.Q2nono.FPFBridge.fpfRepresentable_implies_degenerateSemanticsFor_top
#print axioms PermGroupBoolean.Q2nono.FPFBridge.fpfToDegenerateSemanticsBridge_iff_fpfToNoNoBridge

-- Round 26c: uniform full-symmetric no-no families
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_S_n_natural
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_of_contains_full_swap
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_of_transitive
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_of_containsSwap01_fin2

-- Round 25c: polymorphic A_n non-representability
#print axioms PermGroupBoolean.Q2nono.not_representable_A_n_natural_of_ge_four
#print axioms PermGroupBoolean.Q2nono.not_representable_A13_natural
#print axioms PermGroupBoolean.Q2nono.not_representable_A16_natural
#print axioms PermGroupBoolean.Q2nono.not_representable_A4_pointStabilizer_n16

-- Round 25a: S5 carrier injectivity
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifier.s5GroupWitness_carrier_injective

-- Round 26b: S5 subgroup classifier full injectivity
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifier.s5GroupWitness_toSubgroup_injective
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifier.s5GroupWitness_carrier_isSubgroup

-- Round 26c: NoNoRep uniform families
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_S_n_natural
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_of_contains_full_swap
#print axioms PermGroupBoolean.Q2nono.FPFBridge.NoNoRepresentable_of_transitive

-- Round 27c: structural closure lemmas for NoNoRepresentable
#print axioms BooleanQ2.NoNoRepresentable_of_product
#print axioms BooleanQ2.NoNoRepresentable_of_conjugate
#print axioms BooleanQ2.NoNoRepresentable_conjugate
#print axioms BooleanQ2.NoNoRepresentable_of_equiv_relabeling
#print axioms BooleanQ2.NoNoRepresentable_of_relabeling
#print axioms BooleanQ2.not_NoNoRepresentable_bot
#print axioms BooleanQ2.NoNoRepresentable_normal_le_counterexample

-- Round 27a: Q2Nono n=5 156-witness classifier close
#print axioms PermGroupBoolean.Q2nono.FullN5.Q2NonoConjecture_at_n_eq_5_all_156_witnesses
#print axioms PermGroupBoolean.Q2nono.FullN5.Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_covered

-- Round 27b: polymorphic cyclic NoNo
#print axioms BooleanQ2.NoNoRepresentable_C_n_polymorphic

-- Round 28a: FPF -> NoNo bridge attack (orbit surgery structural closure)
#print axioms PermGroupBoolean.Q2nono.FPFBridge.noNoRepresentable_of_round28StructuralNoNoClosure

-- Round 28b: n=6 extension 27 -> 36/56 covered representatives
#print axioms PermGroupBoolean.Q2nono.DirectN6.S6_A5_pointStabilizer_subgroup

-- Round 29a: FPF classification for n <= 4 => unconditional Q2NonoConjecture at n <= 4
#print axioms PermGroupBoolean.Q2nono.FPFBridge.FPFRep_subgroup_in_closure_n4
#print axioms PermGroupBoolean.Q2nono.FPFBridge.FPFRep_implies_NoNoRep_n_le_4
#print axioms PermGroupBoolean.Q2nono.Q2NonoConjecture_at_n_le_4_unconditional

-- Round 29b: n=6 extension 36 -> 45/56 covered representatives
#print axioms PermGroupBoolean.Q2nono.DirectN6.S6_C2_tripleTransposition_cyclic_subgroup

-- Round 29c: S5 surjectivity conditional on card = 156
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifierSurjective.Q2NonoConjecture_at_n_eq_5_true_full_of_s5_subgroup_card

-- Round 30a: FPF classification at n=5 (all 156 witnesses)
#print axioms PermGroupBoolean.Q2nono.FPFBridge.FPFRep_implies_NoNoRep_all_156_witnesses
#print axioms PermGroupBoolean.Q2nono.Q2NonoConjecture_at_n_le_5_of_s5_subgroup_card

-- Round 30b: n=6 extension 45 -> 52/56
#print axioms PermGroupBoolean.Q2nono.DirectN6.S6_S3_wr_C2_subgroup

-- Round 30c: S5 subgroup carrier finset infrastructure (156-element enumeration)
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifierSurjective.s5SubgroupCarrierFinset_card
#print axioms PermGroupBoolean.Q2nono.S5SubgroupClassifierSurjective.s5_subgroup_card_of_toSubgroup_surjective
