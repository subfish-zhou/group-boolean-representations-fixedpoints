/-
# AxiomCheck — verify the axiom cone of `LocalNormalForm` declarations.

Run via `lake env lake build PermGroupBoolean.Q2nono.Q2B2.AxiomCheck` to surface
`#print axioms` output for theorem-level and opaque-constant cones.

**Findings (post 2026-06-30 NF5 promotion, 八千代 + noi):**

NF5 (no phase-regular marker / no direct kill) was promoted from a T2
hypothesis seam to an internal field of `LocalFactorNormalForm`. T2
now consumes the no-tier1 clause through `hNF.NF5`, not through an
explicit hypothesis. The `NF5_no_phase_regular_marker` definition and
the structure field are paper-faithful Lean encodings of the K(G)=G
local-factor normal form clause.

All named theorems compile WITHOUT `sorryAx`:

- `NF1_atom_minimal_holds`
- `PrimePhaseModel.card_phase`
- `perfectHomogeneous_contradicts_NF2`
- `independent_of_disjoint_support_witness`
- `cyclicPhaseSeparable_gives_phaseRegularMarker`   (M6)
- `visibleMinimalInvolutionsLemma_uniqueDirection`  (M6: re-signed; NF5 promotion = no `no_phase_regular_marker` hyp)

3 previously-opaque constants are concretized (since M5):

- `AtomQuotientOrder := (LD.G).relIndex A.K`
- `IndependentVennFactors`  (concrete `Type`-valued structure)
- `PerfectHomogeneousPhase` (concrete def)

Only 2 opaque markers remain (`UniqueVisibleDirection`, `ProductSplitPhase`),
both used as semantic markers in T2's hypothesis chain rather than as
unfold-targets.

`PhaseRegularMarker` (M6 new) is a concrete `def`, not opaque.

**Empirically grounded conclusion**: the axiom cone of Q2B2/LocalNormalForm
is exactly `[propext, Classical.choice, Quot.sound]` for every named
mathematical theorem — no `sorryAx`, no project-local axiom inflation.
The Certificates external boundary is separately listed in `Certificates.lean`;
the formerly opaque Mathieu names and smaller-Mathieu tail membership are now
concrete theorem-level data.
-/
import PermGroupBoolean.Q2nono.Q2B2.LocalNormalForm
import PermGroupBoolean.Q2nono.Q2B2.A11_TypedDispatch
import PermGroupBoolean.Q2nono.Q2B2.A12_RegularCellCut
import PermGroupBoolean.Q2nono.Q2B2.A13_ProductSplitConcrete
import PermGroupBoolean.Q2nono.Q2B2.A14_ProductDiagonalData
import PermGroupBoolean.Q2nono.Q2B2.A15_MatchingTriangleData
import PermGroupBoolean.Q2nono.Q2B2.A16_C2_4_Certificate
import PermGroupBoolean.Q2nono.Q2B2.A17_NaturalParityInvisibleData
import PermGroupBoolean.Q2nono.Q2B2.A18_UniqueVisibleDirectionConcrete
import PermGroupBoolean.Q2nono.Q2B2.A19_ProfileReserveHallData
import PermGroupBoolean.Q2nono.Q2B2.A20_ReservoirProfileCapacityData
import PermGroupBoolean.Q2nono.Q2B2.A21_CoreProfileAbundanceData
import PermGroupBoolean.Q2nono.Q2B2.A22_ReserveBankAbundanceData
import PermGroupBoolean.Q2nono.Q2B2.A23_NaturalAnFlagInterface
import PermGroupBoolean.Q2nono.Q2B2.A24_FlagRigidity
import PermGroupBoolean.Q2nono.Q2B2.A25_ReserveBankConstruction
import PermGroupBoolean.Q2nono.Q2B2.A26_BadBoundUnion
import PermGroupBoolean.Q2nono.Q2B2.A27_ReserveSlicing
import PermGroupBoolean.Q2nono.Q2B2.A28_B2ConstructionCore
import PermGroupBoolean.Q2nono.Q2B2.A29_B2BadGeometry
import PermGroupBoolean.Q2nono.Q2B2.A30_B2ReserveCapacity
import PermGroupBoolean.Q2nono.Q2B2.A31_B2VennEmbedding
import PermGroupBoolean.Q2nono.Q2B2.A32_ConcreteIncidence
import PermGroupBoolean.Q2nono.Q2B2.A33_ConcreteReserve
import PermGroupBoolean.Q2nono.Q2B2.A34_BooleanCubeVenn
import PermGroupBoolean.Q2nono.Q2B2.A35_Classification5Way
import PermGroupBoolean.Q2nono.Q2B2.A36_NaturalAnQuotient
import PermGroupBoolean.Q2nono.Q2B2.A37_RCIncidenceMount
import PermGroupBoolean.Q2nono.Q2B2.A38_A52Placement
import PermGroupBoolean.Q2nono.Q2B2.A39_ConnectedHomogeneousShadow
import PermGroupBoolean.Q2nono.Q2B2.A40_S4V4MatchingTriangle
import PermGroupBoolean.Q2nono.Q2B2.A41_PairShadowTriangleTransport
import PermGroupBoolean.Q2nono.Q2B2.A42_ResidualSelectorStrengthening
import PermGroupBoolean.Q2nono.Q2B2.A43_ResidualK3Equivariance
import PermGroupBoolean.Q2nono.Q2B2.A44_ResidualMatchingPermutationModel
import PermGroupBoolean.Q2nono.Q2B2.A45_NonVacuityToySandbox
import PermGroupBoolean.Q2nono.Q2B2.A46_ResidualPsi3Construction
import PermGroupBoolean.Q2nono.Q2B2.A47_V4MatchingBlockWitness
import PermGroupBoolean.Q2nono.Q2B2.A48_TriangleTransportV4Wiring
import PermGroupBoolean.Q2nono.Q2B2.A49_ConcreteV4MatchingBlock
import PermGroupBoolean.Q2nono.Q2B2.A50_ConcreteS3DirectionFamily
import PermGroupBoolean.Q2nono.Q2B2.A51_ConcreteStrongerNoNo
import PermGroupBoolean.Q2nono.Q2B2.A52_IntegratedStrongerNoNo
import PermGroupBoolean.Q2nono.Q2B2.A53_AbstractIntegratedStrongerNoNo
import PermGroupBoolean.Q2nono.Q2B2.A54_K3GraphCellTransportClosure
import PermGroupBoolean.Q2nono.Q2B2.A55_ConcreteK3Transport
import PermGroupBoolean.Q2nono.Q2B2.A56_ConcreteStrongerNoNoEndToEnd
import PermGroupBoolean.Q2nono.Q2B2.A57_NodeBWrapper
import PermGroupBoolean.Q2nono.Q2B2.A58_VennFusionInterface
import PermGroupBoolean.Q2nono.Q2B2.A59_MultiTagFusionInterface
import PermGroupBoolean.Q2nono.Q2B2.A60_PairShadowObstructionInterface
import PermGroupBoolean.Q2nono.Q2B2.A61_FusionClosureInterface
import PermGroupBoolean.Q2nono.Q2B2.A62_FusionPlan
import PermGroupBoolean.Q2nono.Q2B2.A63_LeftFoldFusionSource
import PermGroupBoolean.Q2nono.Q2B2.A64_LeftFoldDichotomy
import PermGroupBoolean.Q2nono.Q2B2.A65_MinimalFamilyDispatcher
import PermGroupBoolean.Q2nono.Q2B2.A66_PairShadowRoutingInterface
import PermGroupBoolean.Q2nono.Q2B2.A67_MinimalFamilyClassificationWiring
import PermGroupBoolean.Q2nono.Q2B2.A68_RouteDataFromTransport
import PermGroupBoolean.Q2nono.Q2B2.A69_V4BlockRouteBridge
import PermGroupBoolean.Q2nono.Q2B2.A70_ConcreteTriangleShadow
import PermGroupBoolean.Q2nono.Q2B2.A71_StepOracleFromPaperData
import PermGroupBoolean.Q2nono.Q2B2.A72_LocalFactorPaperRecordBundle
import PermGroupBoolean.Q2nono.Q2B2.A73_FinalPaperRecordConstruction
import PermGroupBoolean.Q2nono.Q2B2.A74_HiddenSeamsAudit
import PermGroupBoolean.Q2nono.Q2B2.A75_V4PassiveBlockData
import PermGroupBoolean.Q2nono.Q2B2.A76_SingletonMoveLabelData
import PermGroupBoolean.Q2nono.Q2B2.A77_DetectorReindex
import PermGroupBoolean.Q2nono.Q2B2.A78_ProductSplitLabelData
import PermGroupBoolean.Q2nono.Q2B2.A79_DiagonalCouplingLabelData
import PermGroupBoolean.Q2nono.Q2B2.A80_DetectorLabelCaseData
import PermGroupBoolean.Q2nono.Q2B2.A81_DetectorMotionCoverage
import PermGroupBoolean.Q2nono.Q2B2.A82_GStableDetectorCase
import PermGroupBoolean.Q2nono.Q2B2.A83_FiniteGStableSeparator
import PermGroupBoolean.Q2nono.Q2B2.A84_EmptyOutsideGUtility
import PermGroupBoolean.Q2nono.Q2B2.A85_FintypeExtraction
import PermGroupBoolean.Q2nono.Q2B2.A86_DegenerateCombine
import PermGroupBoolean.Q2nono.Q2B2.A87_FullComposition
import PermGroupBoolean.Q2nono.Q2B2.A88_PaperSideRecordProducers
import PermGroupBoolean.Q2nono.Q2B2.A89_RawB2SetupToConcretePaperSetup
import PermGroupBoolean.Q2nono.Q2B2.A90_VennNonrecoverablePair
import PermGroupBoolean.Q2nono.Q2B2.A91_VennNonrecoverablePairProducer
import PermGroupBoolean.Q2nono.Q2B2.A92_RawB2SetupWithVennNonrec
import PermGroupBoolean.Q2nono.Q2B2.A93_StepOracleVennDispatch
import PermGroupBoolean.Q2nono.Q2B2.A94_ReserveBudgetData
import PermGroupBoolean.Q2nono.Q2B2.A95_VennCoherentSetup

open PermGroupBoolean.Q2nono.Q2B2

-- Theorem-level axiom cones (expected: standard-only for all)
#print axioms visibleMinimalInvolutionsLemma_uniqueDirection
#print axioms cyclicPhaseSeparable_gives_phaseRegularMarker
#print axioms perfectHomogeneous_contradicts_NF2
#print axioms independent_of_disjoint_support_witness
#print axioms NF1_atom_minimal_holds
#print axioms PrimePhaseModel.card_phase

-- Concretized definitions (formerly opaque; now real `def`s)
#print axioms AtomQuotientOrder
#print axioms IndependentVennFactors
#print axioms PerfectHomogeneousPhase
#print axioms BoolVennFactor
#print axioms DetectsAtom
#print axioms PhaseRegularMarker  -- M6 (concrete def)
#print axioms NF5_no_phase_regular_marker  -- NF5 (concrete def, promoted from T2 seam)

-- Remaining opaque markers (semantic boundaries used in T2 hypothesis chain)
#print axioms UniqueVisibleDirection
#print axioms ProductSplitPhase

-- M15-α typed dispatch (post-2026-06-30 八千代, noi spec)
-- Expected: standard-only [propext, Classical.choice, Quot.sound]; no
-- Cert.* dependency since these are pure typed re-arrangements of branch
-- record data.
#print axioms MatchingTriangleBranch.toGraphCellWitness
#print axioms MatchingTriangleBranch.toHypergraphDispatch
#print axioms MatchingTriangleBranch.cuts_via_T14
#print axioms MatchingTriangleBranch.cuts_via_T15
#print axioms LocalFactor_MatchingTriangle.cuts_via_T14_T15
#print axioms B2_reserveCover1_via_T14_T15_typed

-- M16.3 raw reserve-Hall data → CHAP (paper §5.2 construction interface).
-- Expected: standard-only [propext, Classical.choice, Quot.sound]. No new
-- axiom, no Cert.* dependency; `compatible` proved from
-- `realize_subset_reserve` + `reserve_disjoint_relation` via
-- `Disjoint.mono_left`. Hall lower bound is a field, not derived from NF.
#print axioms SeparatedFirstFaithfulLayer.RawReserveHallData
#print axioms SeparatedFirstFaithfulLayer.HallAllocationProblem.of_rawReserveHallData
#print axioms SeparatedFirstFaithfulLayer.CoordinatedHallAllocationProblem.of_rawReserveHallData
#print axioms SeparatedFirstFaithfulLayer.reservoirFusionHallCodes_of_rawReserveHallData
#print axioms SeparatedFirstFaithfulLayer.reservoirFusionHall_cutsToG_via_rawReserveHallData

-- A12 honest regular-cell closure (子鱼 directive 2026-06-30).
-- The cut is PROVED from IsQRegular via T4 → T3, NOT a raw beta_cutsToG
-- field. Expected: standard-only [propext, Classical.choice, Quot.sound];
-- no Cert.* dependency (T3/T4 are kernel-real proofs). The end-to-end
-- B2_reserveCover1_regularCell has NO unconsumed _hNF and NO raw cut field.
#print axioms SeparatedFirstFaithfulLayer.RegularCellCut.cutsToG
#print axioms SeparatedFirstFaithfulLayer.RegularCellCut.projects
#print axioms RegularOrDRRBranch.ofRegularCell
#print axioms LocalFactor_RegularOrDRR.ofRegularCell
#print axioms B2_reserveCover1_regularCell
#print axioms B2_reserveCover1_regularCell_viaBranch

-- A13 concrete ProductSplitPhase + NF4-derived exclusion (子鱼 honesty
-- directive 2026-06-30). The opaque ProductSplitPhase is reconstructed
-- concretely from IndependentVennFactors; T2's raw product-split exclusion
-- hypothesis is replaced by productSplit_excluded_of_NF4 (a real proof).
-- Expected: standard-only [propext, Classical.choice, Quot.sound]; NO Cert.*.
#print axioms ProductSplitPhaseConcrete
#print axioms productSplit_excluded_of_NF4
#print axioms visibleMinimalInvolutionsLemma_viaConcreteProductSplit

-- A14 ProductOrDiagonal honest packaging (noi A13-audit recommendation
-- 2026-06-30). TensorProductCutData / DiagonalCouplingData package the exact
-- T11 tensorAssembly / T12 diagonalCoupling hypotheses; branch constructors
-- fill `beta_cutsToG` via those theorems instead of a raw field.
-- A14 is a Layer②-refinement / named-hypothesis packaging closure, NOT a full
-- Layer① closure: T11's kill equation `LK` and T12's `step1`/`step2` still
-- carry the substantive product/diagonal content. The cut is DERIVED from
-- explicit paper hypotheses, but those hypotheses are still injected as data.
-- Expected cone: standard-only [propext, Classical.choice, Quot.sound]; NO Cert.*.
#print axioms TensorProductCutData
#print axioms DiagonalCouplingData
#print axioms TensorProductCutData.cutsToG
#print axioms DiagonalCouplingData.cutsToG_label
#print axioms DiagonalCouplingData.cutsToG
#print axioms ProductOrDiagonalBranch.ofTensorData
#print axioms ProductOrDiagonalBranch.ofDiagonalData
#print axioms LocalFactor_ProductOrDiagonal.ofTensorData
#print axioms LocalFactor_ProductOrDiagonal.ofDiagonalData
#print axioms B2_reserveCover1_productDiagonal_ofTensor
#print axioms B2_reserveCover1_productDiagonal_ofDiagonal

-- A15 MatchingTriangle honest packaging (noi A14-audit recommendation
-- 2026-06-30). GraphCellS3Data / HypergraphReductionData package the exact
-- T14 multiAtomIsS3Triangle_graphCell_yields_cut / T15 hypergraphCellReduction
-- hypotheses; branch constructors fill `beta_cutsToG` via those theorems.
-- A15 is a Layer②-refinement / named-hypothesis packaging closure, NOT a full
-- Layer① closure: T14 is a projection (graph-cell witness already carries the
-- raw cut), and T15's dispatch disjuncts are themselves cut-existentials. The
-- hypergraph constructor is `noncomputable` (Exists.choose). Expected cone:
-- standard-only [propext, Classical.choice, Quot.sound]; NO Cert.*.
#print axioms GraphCellS3Data
#print axioms HypergraphReductionData
#print axioms GraphCellS3Data.cutsToG
#print axioms HypergraphReductionData.cutsToG
#print axioms MatchingTriangleBranch.ofGraphCellS3Data
#print axioms MatchingTriangleBranch.ofHypergraphReductionData
#print axioms LocalFactor_MatchingTriangle.ofGraphCellS3Data
#print axioms LocalFactor_MatchingTriangle.ofHypergraphReductionData
#print axioms B2_reserveCover1_matchingTriangle_ofGraphCell
#print axioms B2_reserveCover1_matchingTriangle_ofHypergraph

-- A16 C2^4 DRR-exception Hom-orbital certificate (子鱼 directive 2026-06-30).
-- Lean KERNEL-verified admissibility (stab_V(X)={0}, stab_V(Y)={0}) by `decide`
-- over the 16 translations of V=F_2^4, replacing the Sage-asserted admissibility
-- half of the C2_4_exception_cert. Expected: standard-only cone, NO sorryAx,
-- NO project-local axiom. (The full Aut=V_R claim stays external/Sage-scoped.)
#print axioms PermGroupBoolean.Q2nono.Q2B2.C2_4_Cert.c2_4_admissible
#print axioms PermGroupBoolean.Q2nono.Q2B2.C2_4_Cert.c2_4_X_stab_trivial
#print axioms PermGroupBoolean.Q2nono.Q2B2.C2_4_Cert.c2_4_Y_stab_trivial
#print axioms PermGroupBoolean.Q2nono.Q2B2.C2_4_Cert.c2_4_card_X
#print axioms PermGroupBoolean.Q2nono.Q2B2.C2_4_Cert.c2_4_card_Y

-- ════════════════════════════════════════════════════════════════════════
-- A17-A27: three active-seam honest reduction engines (子鱼 directive
-- 2026-06-30 "要新数学" → seam (a)/(b)/(d) closure tower). All standard cone,
-- NO Cert.*, NO sorryAx, NO project-local axiom. The carried `[△ paper]`
-- fields are named §5.2/§6.1 B2-construction geometry inputs (NOT axioms):
-- the substantive content is transparent as structure fields, and every
-- pure-Finset / pure-combinatorics step is DISCHARGED in-kernel below.
-- ════════════════════════════════════════════════════════════════════════

-- A17 seam(d) Branch-1: natural A_n cut DERIVED via T4 (A12-pattern Layer①
-- crack). selector_rigid = IsQRegular, cut via atomActionLift_regular.
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalParityInvisibleData.cutsToG
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalParityInvisibleData.toNaturalOrGKBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalParityInvisibleData.localFactor_naturalOrGK

-- A18 seam(b): UniqueVisibleDirection concretized; product-split-by-direction
-- exclusion DERIVED (CLOSED).
#print axioms PermGroupBoolean.Q2nono.Q2B2.productSplitByDirection_excluded_of_uvd

-- A19-A22 seam(a) counting tower: profileHall ⇒ hallBound bridges, all proven.
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.biUnion_allowedOf_eq_filter
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.hallBound_of_profileHall
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReservoirProfileCapacityData.profileHall_of_reservoirHallBound_B2
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.CoreProfileAbundanceData.reservoirHallBound_B2_of_coreProfileAbundance
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBankAbundanceData.cap_eq_of_bank_exact
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBankAbundanceData.profileHall_of_bankAbundance

-- A23 seam(d) interface: selector_rigid_of_interface transports EMBED fields
-- (θ/kernel/equivariance/injOn) to IsQRegular; cut via T4. NO CutsToG circularity.
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalAnFlagInterface.selector_rigid_of_interface
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalAnFlagInterface.cutsToG_of_interface

-- A24 seam(d) flag rigidity: full-flag setwise stabilizer trivial — pure finite
-- combinatorics, kernel-checked (Sub-G2d [△paper]→[✓Lean]).
#print axioms PermGroupBoolean.Q2nono.Q2B2.FlagRigidity.flag_member_fixed
#print axioms PermGroupBoolean.Q2nono.Q2B2.FlagRigidity.flag_fixes_points
#print axioms PermGroupBoolean.Q2nono.Q2B2.FlagRigidity.flagMember_injective

-- A25 seam(a) §5.2 bank_abundance DERIVED from raw_supply + bad_bound + bank_def.
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBankConstruction.bank_abundance_of_construction
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBankConstruction.profileHall_of_construction

-- A26 seam(a) §5.2 bad_bound: F3 (bad_code) + master union bound DISCHARGED;
-- residue = F1/F2/F4 named geometry charging fields.
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.BadSlotDecomposition.bad_code_bound
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.BadSlotDecomposition.bad_bound

-- A27 seam(a) §5.2 raw_supply: disjoint slicing partition + cross-profile
-- disjointness PROVEN by Finset induction from `(C_o)` capacity clause alone.
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.exists_disjoint_slicing
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.raw_supply_of_capacity

-- ════════════════════════════════════════════════════════════════════════
-- A28-A31: B2 CONSTRUCTION MODEL (Sub-BC1, 子鱼 "继续做完成前不许停"). The five
-- §5.2/§6.1 atom facts (F1/F2/F4/(C_o)/Venn-embedding) are now DERIVED THEOREMS
-- about a concrete B2 construction model, NOT carried fields. The only remaining
-- carried data are the named §5.2/§6.1 incidence/collision/allocation/pattern
-- geometry inputs (transparent structure fields, NOT axioms). All standard cone.
-- ════════════════════════════════════════════════════════════════════════

-- A28 B2 core: bank_abundance + bad_bound DERIVED from raw_supply + 4 charging
-- bounds + raw_le_bank_add_bad (B2ReserveCore fields). A22's bank_abundance, A26's
-- bad_bound now theorems about the construction model.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.B2ReserveCore.bad_bound_of_components
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.B2ReserveCore.bank_abundance_of_core

-- A29 F1/F2 (charge-injection) + F4 (collision union-bound) + F3 (subset), all
-- DERIVED; bank_abundance_of_charging = full seam(a) §5.2 floor from B2 charging.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ChargeData.bound_holds
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.NoiseData.bound_holds
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.badCode_bound
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.bank_abundance_of_charging

-- A30 (C_o) reserve capacity DERIVED from honest allocation sizing (reserveSize =
-- total req + slack), no truncated-subtraction pathology.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ReserveAllocationData.reserve_capacity
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ReserveAllocationData.reserve_capacity_finset

-- A31 Venn embedding: flagEmbed_inj + flag_equivariant DERIVED from membership-
-- pattern geometry (cell_pattern/cellOf_pattern/qAct_pattern); toInterface builds
-- A23, selector_rigid_of_venn = seam(d) end-to-end from Venn model.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.NaturalVennLayer.cellOf_injective
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.NaturalVennLayer.cellOf_equivariant
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.NaturalVennLayer.selector_rigid_of_venn

-- ════════════════════════════════════════════════════════════════════════
-- A32-A34: CONCRETE CONSTRUCTION INSTANTIATION (Sub-BC3, 子鱼 GO to (I) 100%
-- end-to-end). The four transparent A28-A31 bottom fields are now DERIVED from
-- explicit finite constructions — NOT carried fields, NOT renamed wrappers:
--   A32: chargeMap_inj DERIVED from raw_disjoint (least-atom charge); F4 le_rfl.
--   A33: reserveSize_def = rfl (honest sumReq+slack), capacity arithmetic.
--   A34: NaturalVennLayer NON-VACUOUSLY instantiated (Boolean cube Ω0=Finset X,
--        pattern=cellOf=id), incl. a concrete SeparatedFirstFaithfulLayer.
-- ════════════════════════════════════════════════════════════════════════

-- A32 concrete incidence: charge injectivity from slot-realization disjointness;
-- exact-certificate noise. chargeMap_inj / clean_collision_bound DISCHARGED.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteSlotGeometry.chargeFor_injective
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteSlotGeometry.toChargeData
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteSlotGeometry.badFor_card_le
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteSlotGeometry.toNoiseDataExact

-- A33 concrete reserve: reserveSize_def = rfl, (C_o) capacity end-to-end derived.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteReserveAllocation.toReserveAllocationData
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.ConcreteReserveAllocation.reserve_capacity_concrete

-- A34 Boolean-cube Venn: a concrete SeparatedFirstFaithfulLayer + NaturalVennLayer
-- instance (cell_pattern/cellOf_pattern/qAct_pattern all rfl); seam(d) instantiated.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.cubeLayer
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.cubeVennLayer
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.cube_selector_rigid

-- ════════════════════════════════════════════════════════════════════════
-- A35-A36: TRUE MOUNT (Sub-MOUNT-1/3, 子鱼 GO "真 mount 必须诚实全做完"). The
-- main-theorem dependency is now EXPLICIT: T16 is unconditional given the named
-- `Classification5Way` Prop (paper sub-6 §1-§5, Noi's long pole), and the natural
-- branch's REAL `theta_kernel` is sourced from quotient-faithfulness, not A34's
-- toy `G=⊥` cube. NO new axiom — the classification is a HYPOTHESIS, kept visible.
-- ════════════════════════════════════════════════════════════════════════

-- A35 named classification + unconditional T16 dispatcher. Main theorem =
-- Classification5Way_of_NormalForm (paper long pole) ⇒ tier-1 cut. No axiom.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2_reserveCover1_of_classification
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2_reserveCover1_main

-- A36 natural-branch quotient id: theta_kernel from kernel_le_G (quotient
-- faithfulness §2); toInterface discharges A23 from REAL branch data + A24 rigidity.
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalAnQuotientData.theta_kernel
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalAnQuotientData.theta_kernel_exact
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalBranchVennMount.cellOf_equivariant
#print axioms PermGroupBoolean.Q2nono.Q2B2.NaturalBranchVennMount.selector_rigid_of_branch

-- A37 RC incidence bridge: RelationCarrier → A32 ConcreteSlotGeometry (honest mount,
-- NOT fake direct RC→geometry); F1/F2 bounds for RC-sourced bad slots via A32.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.RelationCarrierIncidenceMount.concreteSlotGeometryOfRC
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.RelationCarrierIncidenceMount.badRel_card_le_ofRC
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.RelationCarrierIncidenceMount.badMark_card_le_ofRC

-- A38 A.5.2 placement cert (Sub-LP3): raw_disjoint DERIVED by tag projection (LP3
-- §4 first-coordinate), toIncidenceMount fills A37, F1 end-to-end from certificate.
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.A52PlacementCertificate.raw_disjoint_proj
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.A52PlacementCertificate.toIncidenceMount
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2Construction.A52PlacementCertificate.badRel_card_le_ofCert

-- A39 LP5 canonical ConnectedHomogeneous predicate: claw exclusion by degree transport
-- (degree_constant load-bearing); shared by LP2 PS4 + LP4 §3. K3 survives (constant deg 2).
#print axioms PermGroupBoolean.Q2nono.Q2B2.not_connectedHomogeneous_claw
#print axioms PermGroupBoolean.Q2nono.Q2B2.degree_eq_of_iso
#print axioms PermGroupBoolean.Q2nono.Q2B2.claw_center_degree_three
#print axioms PermGroupBoolean.Q2nono.Q2B2.claw_leaf_degree_one
#print axioms PermGroupBoolean.Q2nono.Q2B2.triangle_degree_constant

-- A40 LP7 S4/V4 finite facts (LOCAL lemmas, not axioms): K3 three edges = three perfect
-- matchings of Fin 4; stabs order 8, two directions cut to V4, kernel = V4. All `decide`.
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.stab_Mab_card
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.stab_inter_ab_ac
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.kernel_eq_V4
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.V4_card
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.V4_eq_doubleTranspositions
#print axioms PermGroupBoolean.Q2nono.Q2B2.S4V4.V4_mul_closed

-- A41 LP7 §3 K3→MatchingTriangle bridge (noi field map 2026-07-01). The K3
-- pair-shadow exception routes to A15 MatchingTriangleBranch via a NAMED transport
-- record (PairShadowTriangleTransport), not a new raw ∃β branch. PS1-PS5 are real
-- carried fields (line graph iso / MulAction / positive-degree Prop / A39 shadow),
-- the edge↔matching dictionary is A40-backed (kernel-proven), and the cut is the
-- existing MultiAtomTier2GraphCellWitness (aliased TheoremC_S4V4MatchingTriangle).
-- NO Cert.Whitney import (gated). Expected cone: standard-only
-- [propext, Classical.choice, Quot.sound]; no project-local axiom.
#print axioms PermGroupBoolean.Q2nono.Q2B2.k3MatchingDictionary_holds
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowObstructionData.no_claw
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransport.toGraphCellS3Data
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransport.toMatchingTriangleBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.triangle_exception_to_matchingTriangle
#print axioms PermGroupBoolean.Q2nono.Q2B2.triangle_exception_cutsToG

-- A41.8 MOUNT-1 P3+P4 payload aliases (乃依 2026-07-01 命名对齐, 0 新数学):
-- pairShadow_not_claw = P3 payload target via A41 no_claw projection;
-- K3_pairShadow_to_matchingTriangleWitness = P4 payload target via
-- PairShadowTriangleTransport.theoremC_cut projection (choice (a) abbrev, NOT raw
-- H,G,ρ,P constructor). Cones: no_claw's cone (existing) + pure field projection (zero).
#print axioms PermGroupBoolean.Q2nono.Q2B2.pairShadow_not_claw
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3_pairShadow_to_matchingTriangleWitness

-- A42 PS5+ residual strengthened interface (noi A41-ack 2026-07-01). ADDS a
-- residual-action-aware stronger PS5 seam (NoResidualInvariantSingletonSelector
-- := ¬∃v,∀q, q•v=v) ALONGSIDE A41's base NoEdgeSplitAlongLine (unchanged). The
-- strengthened field lives on a NEW wrapper PairShadowTriangleTransportStrong;
-- A41's PairShadowObstructionData/PairShadowTriangleTransport are untouched. The
-- cut still routes through A41 base (the strengthening never enters the cut).
-- Whitney stays gated — NO Cert.*. Expected cone: standard-only
-- [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.noResidualInvariantSingletonSelector_iff_allOrbitsNontrivial
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrong.allOrbitsNontrivial
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrong.toMatchingTriangleBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrong.toLocalFactor
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrong.cutsToG

-- A43 residual↔K3 equivariance interface (noi A42-ack paper-side call 2026-07-01).
-- ADDS ResidualK3EquivariantData (φ : Q →* triangleGraph ≃g triangleGraph +
-- equivariance k3Iso (q•v) = φ q (k3Iso v)) attached via
-- PairShadowTriangleTransportStrongK3, NOT consumed by cut (cut delegates to A42/A41
-- base). Fixed-point language only (NoK3SideFixedPoint), NO orbit-count wording per
-- noi's correction. Optional derived: no K3-side fixed point ⇒ A42
-- NoResidualInvariantSingletonSelector. Ledger: equivariance = [△ paper seam
-- interface]; packaging/delegation/derivation = [✓ Lean]. NO Cert, NO Whitney, NO cut
-- dependency. Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.noSingletonSelector_of_equivariantData
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3.toMatchingTriangleBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3.toLocalFactor
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3.cutsToG
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3.noSingletonSelector_of_noK3Fixed

-- A44 concrete S3/matching permutation instantiation (noi A43-ack paper-side call
-- 2026-07-01, option (2) per noi preference). Core [✓ Lean]: permToAut : Perm (Fin 3)
-- →* (triangleGraph ≃g triangleGraph) MonoidHom (map_one/map_mul both rfl via
-- Iso.completeGraph). ResidualMatchingPermutationModel carries ψ3 : Q →* Perm (Fin 3)
-- + φ = permToAut.comp ψ3 as [△ paper seam] data; cheap no-fixed lemmas transport
-- ∀w ∃q ψ3 q w ≠ w ⇒ NoK3SideFixedPoint φ (pure rfl). image_contains_threeCycle is a
-- sufficient named hyp, NO subgroup classification. Attached via
-- PairShadowTriangleTransportStrongK3Model; cut delegates to base, A44 fields NOT
-- consumed. NO Cert, NO Whitney. Expected cone: standard-only
-- [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.permToAut
#print axioms PermGroupBoolean.Q2nono.Q2B2.ResidualMatchingPermutationModel.φ_apply
#print axioms PermGroupBoolean.Q2nono.Q2B2.noK3SideFixedPoint_of_model
#print axioms PermGroupBoolean.Q2nono.Q2B2.noK3SideFixedPoint_of_threeCycle
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3Model.toLocalFactor
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransportStrongK3Model.cutsToG

-- A45 non-vacuity / consistency sandbox (noi A44-ack paper-side call 2026-07-01).
-- Toy Q = Multiplicative (ZMod 3) cyclic action on Fin 3 (via finRotate 3),
-- instantiating the A44/A43 interfaces to prove they are NOT empty/overconstrained.
-- [✓ Lean toy/non-vacuity], NOT [△ paper real residual]: A45 does NOT assert a real
-- residual case instantiates the model; it exhibits a concrete finite witness. NOT
-- connected to the cut (no MatchingTriangleBranch / CutsToG / obstruction here). NO
-- ConnectedHomogeneousShadow, NO Whitney, NO Cert, NO Classification5Way. Expected
-- cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toyψ3
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toy_generator_moves_all
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toyModel
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toy_noK3SideFixedPoint
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toyEquivData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toy_noSingletonSelector
#print axioms PermGroupBoolean.Q2nono.Q2B2.ToySandbox.toy_noSingletonSelector_direct

-- A46 residual→ψ3 construction lift (noi paper note `theoremB-residual-to-psi3-
-- construction` 2026-07-01). UNFREEZE of the K3→branch tower: turns A44's abstract
-- carried `ψ3` field into a CONSTRUCTED MonoidHom derived from a SINGLE named paper
-- primitive (transport closure `DirectionFamily.closed : ∀ q i, ∃ j, q • Mᵢ = Mⱼ`),
-- with map_one/map_mul PROVED (idx_one/idx_mul). toMatchingModel supplies A44's
-- ψ3-field by construction (φ_eq := rfl); isK3Equivariant_of_match derives A43's
-- equivariance from the named k3Iso_matches field (a real lemma, not rfl in the real
-- case). The one carried primitive `closed` + `k3Iso_matches` are honest paper fields
-- per note §10; NO sorry / NO axiom / NO Cert. Classical from `.choose`, expected cone
-- standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.idx_one
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.idx_mul
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.perm
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.ψ3
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.smul_M_ψ3
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.toMatchingModel
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.isK3Equivariant_of_match
#print axioms PermGroupBoolean.Q2nono.Q2B2.DirectionFamily.toResidualK3EquivariantData

-- A47 MultiAtomTier2GraphCellWitness existence lift (noi paper note
-- `2026-07-01-noi-to-yachiyo-multiatom-witness-existence-proof`). Reduces A10's
-- previously black-box `MultiAtomTier2GraphCellWitness` (the K3/matching cut witness
-- A41 consumes) to named V4-matching-block subgroup identifications + a real Lean
-- derivation of CutsToG. beta = β13 : {1}×P ↦ {3}×P after middle reserve M12; the cut
-- LD.H ⊓ LabelStab β = LD.G is DERIVED by rewrite from Hblock_eq (D12×K_P, reserve
-- choice) + labelStab_eq (D13×K_P, active calc) + theoremC_inter (D12⊓D13=V lifted,
-- theoremC-v4). NO 19th Cert axiom (noi Q2 kernel-proof, not axiomatized). Expected
-- cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4MatchingBlockData.cutsToG
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4MatchingBlockData.toWitness
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4MatchingBlockData.yields_cut

-- A48 physical main-chain wiring: A47's derived witness now actually inhabits A41's
-- load-bearing `PairShadowTriangleTransport.theoremC_cut` field via `ofV4Block`, and the
-- A41 end-to-end cut `triangle_exception_cutsToG` for such a transport is Lean-derived
-- from the named V4-block primitives (NOT a parallel/unconnected construction).
-- `ofV4Block_theoremC_cut_eq` proves the field IS `block.toWitness` by `rfl`. Expected
-- cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowTriangleTransport.ofV4Block
#print axioms PermGroupBoolean.Q2nono.Q2B2.ofV4Block_cutsToG
#print axioms PermGroupBoolean.Q2nono.Q2B2.ofV4Block_theoremC_cut_eq

-- A49 CONCRETE instance discharging A47's 3 formerly-carried [△ paper] fields on a
-- genuine S4/V4-on-matchings BoolAction. `blockData` builds a V4MatchingBlockData with
-- Hblock_eq/labelStab_eq/theoremC_inter all proved (rfl / inf_idem), the honest
-- "intersection really is V4" content bridged to A40's decide fact stab_inter_ab_ac,
-- and V4-normality by decide. `concrete_yields_cut` runs it end-to-end to a tier-1 cut.
-- This is the cut-side analogue of A45's ψ3 non-vacuity sandbox: proves the A47
-- interface is inhabited by a concrete paper object, 0 carried field. Expected cone:
-- standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteV4MatchingBlock.concrete_inter_iff_V4
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteV4MatchingBlock.blockData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteV4MatchingBlock.concrete_cutsToG
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteV4MatchingBlock.concrete_yields_cut

-- A50 CONCRETE ψ3-side instance: the maximal S3 = Perm(Fin 3) residual acting on Fin 3.
-- Both A46 carried fields discharged — closed (q•i = q i by rfl) and k3Iso_matches
-- (Iso.refl) — and NoK3SideFixedPoint proved by decide (S3 has no common fixed vertex).
-- ψ3-side analogue of A49. Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteS3DirectionFamily.s3Family
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteS3DirectionFamily.s3_noFixed
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteS3DirectionFamily.s3EquivData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteS3DirectionFamily.s3_noSelector

-- A51 CAPSTONE: the stronger-no-no interface is JOINTLY inhabited by concrete objects —
-- cut side (A49) ∧ rigidity/no-selector side (A50) ∧ no-K3-fixed-point (A50), all with 0
-- carried seam field. Closes non-vacuity for the whole A41–A50 tower. Expected cone:
-- standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteStrongerNoNo.concrete_stronger_no_no

-- A52 INTEGRATED single-object wrapper: both stronger-no-no clauses (cut + rigidity) on
-- ONE carrier (ConcreteV4MatchingBlock.blockLocalData), the rigidity residual S3 carried
-- as a field of the same witness (additive strengthening of A51's two-object paired
-- conjunction; A51 NOT rewritten). Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.IntegratedStrongerNoNo.integrated_witness
#print axioms PermGroupBoolean.Q2nono.Q2B2.IntegratedStrongerNoNo.integrated_cut
#print axioms PermGroupBoolean.Q2nono.Q2B2.IntegratedStrongerNoNo.integrated_rigid
#print axioms PermGroupBoolean.Q2nono.Q2B2.IntegratedStrongerNoNo.integrated_stronger_no_no

-- A53 ABSTRACT-LD integrated wrapper: abstracts A52 off the concrete S3 to ANY LD with a
-- cut + paper-supplied K3-equivariant no-fixed-point residual data. rigid field DERIVED
-- from NoK3SideFixedPoint via imageAction (φ-image action on Fin 3), no sorry/placeholder.
-- recovers_A52 confirms it subsumes the concrete A52. Residual data + no-fixed remain
-- [△ paper] inputs (A53 = implication, not paper-side derivation). Expected cone:
-- standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.AbstractIntegratedStrongerNoNo.integratedWitness_of_equivariantData
#print axioms PermGroupBoolean.Q2nono.Q2B2.AbstractIntegratedStrongerNoNo.recovers_A52
#print axioms PermGroupBoolean.Q2nono.Q2B2.AbstractIntegratedStrongerNoNo.abstract_integrated_nonempty

-- A54 K3 graph-cell TRANSPORT CLOSURE: honest derivation of A46's `DirectionFamily.closed`
-- primitive for the K3 graph-cell / matching-triangle branch (Noi note 2026-07-01). The two
-- named [△ paper] fields `transportIdx` (H-stable edge permutation) + `transport` (transported
-- middle = stabilizer conjugate) REPLACE A46's single black-box `closed` existential at finer
-- grain — `closed` is now DERIVED, not carried. `toDirectionFamily` feeds A46's whole ψ3 chain;
-- `idx_eq_transportIdx` confirms A46's `.choose` index IS the paper σ. No-fixed stays a SEPARATE
-- obligation (not merged). Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3GraphCellTransport.K3GraphCellTransportData.closed
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3GraphCellTransport.K3GraphCellTransportData.toDirectionFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3GraphCellTransport.K3GraphCellTransportData.idx_eq_transportIdx
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3GraphCellTransport.K3GraphCellTransportData.ψ3
#print axioms PermGroupBoolean.Q2nono.Q2B2.K3GraphCellTransport.K3GraphCellTransportData.toResidualK3EquivariantData

-- A55 CONCRETE K3 transport witness: noi §11 transport-closure instantiated on the S4/V4
-- matching model. Residual S3 = Perm(Fin 3) acts on the three K3 edge-cells; BOTH §11 fields
-- (transportIdx := q, transport by rfl) DISCHARGED — not carried. Proven to be the SAME S3
-- object as A50's ψ3-side s3Family (toDirectionFamily_M_eq_s3Family), ψ3 = identity embedding.
-- Transport-closure analogue of A49/A50. Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteK3Transport.s3TransportData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteK3Transport.s3_closed
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteK3Transport.idx_eq_perm
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteK3Transport.ψ3_eq_id

-- A56 END-TO-END CAPSTONE: the FULL stronger-no-no on a single concrete matching-triangle
-- object, with rigidity GROUNDED in A55's transport-closure witness (noi §11), not assumed.
-- stronger_no_no_from_transport_closure = (transport closure ∧ cut ∧ no-K3-fixed ∧ no-selector),
-- all [✓ Lean] standard cone. transport_noFixed proves A55's transport-derived ψ3 = A50's
-- s3Family.ψ3, so rigidity flows from the SAME object transport closure produces. This is the
-- terminal formalization of the stronger-no-no. Expected cone: standard-only [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteStrongerNoNoEndToEnd.transport_noFixed
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteStrongerNoNoEndToEnd.transport_noSelector
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteStrongerNoNoEndToEnd.stronger_no_no_from_transport_closure

-- A57 Node B primitive classification axiom-boundary wrapper (MOUNT-1 P6, 乃依 2026-07-01).
-- Typed dispatchers over existing Certificates.lean external axioms plus explicit
-- caller-supplied literature/routing hypotheses.  Expected cones list the
-- specific external Cert declarations each dispatcher consumes (transparent axiom
-- ledger, not opaque re-wrap):
-- - primitiveNodeB_dispatch_DMH: theorem-level from explicit
--   `DMHPrimitiveTrichotomyHypothesis`;
--   `DMH_exception_list_B2_external` is theorem-level after Round 53c
-- - primitiveNodeB_dispatch_GK:   theorem-level from explicit
--   `GKPrimitiveBoolRelationDichotomyHypothesis`;
--   `GK_exception_B2_external` is theorem-level after Round 54b
-- - primitiveNodeB_dispatch_Babai: theorem-level from explicit `BabaiDRRHypothesis`
-- plus standard [propext, Classical.choice, Quot.sound] from `Or.rec`.
#print axioms PermGroupBoolean.Q2nono.Q2B2.NodeBWrapper.primitiveNodeB_dispatch_DMH
#print axioms PermGroupBoolean.Q2nono.Q2B2.NodeBWrapper.primitiveNodeB_dispatch_GK
#print axioms PermGroupBoolean.Q2nono.Q2B2.NodeBWrapper.primitiveNodeB_dispatch_Babai

-- A58 MOUNT-1 P2 VennFusion success-side interface (乃依 2026-07-01 P2 skeleton).
-- Structures live in Type (carry `HomLabel BA` field for the fused δ) so projections exist.
-- Two anti-fake-progress constraints internalized: (1) RecoverableColors is not vacuous —
-- fields directly derive admissibility + stab meet; (2) no marker existence axiom — missing
-- markers fall to obstruction, not to a global reservoir. Dichotomy theorem statement is
-- doc-only in this file (P1/P5 constructive proof pending). Expected cones: all standard
-- [propext, Classical.choice, Quot.sound]. Cert invariant: 18.
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.MarkerRegion
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.VennFusionSuccess
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.NaiveRecoverableColors
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.HasTwoPrivateMarkers
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.RecoverableColors
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.vennFusionSuccess_of_naive
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.vennFusionSuccess_of_marker
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennFusion.vennFusionSuccess_of_recoverable

-- A59 MOUNT-1 P1 multi-tag fusion / minimal detecting family interface (乃依 2026-07-01 P1
-- skeleton). Indexed `Fin r → HomLabel` throughout (avoiding Finset noise, per Noi direction).
-- Introduces HomOrbitalStab := LD.H ⊓ LabelStab (Noi P2 review), MeetStabFamily := ⨅ i,
-- HomOrbitalStab (F i), and the indexed MultiTagFusionSuccess success record. Bridge lemma
-- from A58 pair-level success and the payload-1 target dichotomy theorem are DOC-ONLY
-- (deferred, no `sorry` or `∨ True` filler). Expected cones: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.HomOrbitalStab
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.MeetStabFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.AdmissibleFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.MultiTagFusionSuccess
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.homOrbitalStab_def
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.meetStabFamily_def

-- A59 iter 2: bridge lemma from A58 pair-level success. pairFamily β γ : Fin 2 → HomLabel
-- (explicit, avoids Matrix.vecCons). meetStabFamily_pair proves MeetStabFamily over the
-- pair family = binary meet of HomOrbitalStab (Subgroup.ext + mem_iInf/mem_inf + Fin.forall_fin_two).
-- multiTagFusionSuccess_of_vennFusion is the A58→A59 Fin 2 bridge (def, not theorem, since
-- MultiTagFusionSuccess is Type-valued). Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.pairFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.pairFamily_zero
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.pairFamily_one
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.meetStabFamily_pair
#print axioms PermGroupBoolean.Q2nono.Q2B2.MultiTagFusion.multiTagFusionSuccess_of_vennFusion

-- A60 MOUNT-1 iter 3 obstruction existential surface (乃依 2026-07-01 iter 3).
-- Three interface pieces:
-- - PairShadowObstructionExists LD β γ: choice (β) explicit ∃ V _ _ Λ _, Nonempty (A41 data);
--   β/γ declarative parameters (A41 has no β/γ dependency, per Noi).
-- - no_single_of_multitag: MultiTagFusionSuccess + MeetStabFamily=G + NoSingle → False; one-line proof.
-- - not_vennFusion_pair_to_obstruction_via_dichotomy: hypothesis-carrying (Noi "结构化为 named
--   input, 不 fake"); consumes a supplied dichotomy witness, does NOT prove it. Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowObstructionInterface.PairShadowObstructionExists
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowObstructionInterface.no_single_of_multitag
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowObstructionInterface.not_vennFusion_pair_to_obstruction_via_dichotomy

-- A61 MOUNT-1 iter 4 fusion-closure interface (乃依 2026-07-01 iter 4). Five theorem-spine
-- pieces for Fin r induction technical preparation (WITHOUT P5 skeleton, WITHOUT structural
-- Fin r induction — Noi explicit direction). Two Prop defs + one hypothesis-shape def +
-- two real theorems: exists_obstruction_or_all_pairs_fuse (constructive via by_cases) and
-- minimalFamily_forces_obstruction_given_multitagClosure (closable given the fusion-closure
-- hypothesis). Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionClosureInterface.PairFusionDichotomyOnFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionClosureInterface.AllPairsFusionSuccess
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionClosureInterface.MultiTagClosureOnFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionClosureInterface.exists_obstruction_or_all_pairs_fuse
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionClosureInterface.minimalFamily_forces_obstruction_given_multitagClosure

-- A62 MOUNT-1 iter 5 explicit fusion plan / dependency tree (乃依 2026-07-01 iter 5).
-- Five sub-tasks all implemented: appendFamily + meetStabFamily_append + Plan inductive
-- + plan_stab_eq/plan_admissible (twin recursions) + multiTagFusionSuccess_of_plan +
-- MultiTagClosureSource + multiTagClosure_of_source. NOT proved: allPairsFusion_produces_plan
-- (per Noi's explicit "do not prove or assert it now unless you have the dependency-tree
-- construction"). This CLOSES fusion-closure conditionally on plan existence. Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.appendFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.appendFamily_left
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.appendFamily_right
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.meetStabFamily_append
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.Plan
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.plan_stab_eq
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.plan_admissible
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.multiTagFusionSuccess_of_plan
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.MultiTagClosureSource
#print axioms PermGroupBoolean.Q2nono.Q2B2.FusionPlan.multiTagClosure_of_source

-- A63 MOUNT-1 iter 6 canonical left-fold fusion source (乃依 2026-07-01 iter 6).
-- Corrects the iter 5 over-claim mention: AllPairsFusionSuccess → Plan is mathematically
-- too strong (leaf all-pairs doesn't imply fusion with generated labels δk). Honest fix:
-- LeftFoldFusionSource carries per-step VennFusionSuccess LD δk next along the fixed
-- left-fold order. Three declarations: LeftFoldFusionSource (inductive) + leftFold_to_plan
-- (recursion) + leftFold_to_source (Σ-wrap). Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldFusion.LeftFoldFusionSource
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldFusion.leftFold_to_plan
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldFusion.leftFold_to_source

-- A64 MOUNT-1 iter 7+8 left-fold dichotomy full API + full recursion (乃依 2026-07-01).
-- Iter 7 (API + base): StepDichotomy (per-step Prop) + Result inductive (obstruction ∃
-- or source Σ) + leftFold_search_base (r=0 always source) + obstruction_relabel
-- (β/γ-blind id helper).
-- Iter 8 (full recursion): StepOracle (Type-valued oracle enabling large elimination) +
-- stepDichotomy_of_oracle (oracle → propositional dichotomy) + append_prefix_last (local
-- Fin-cast splitting F : Fin (r+1) → prefix + last) + sourceCast (LeftFoldFusionSource
-- transport along family equality) + leftFold_search (full recursive dispatcher) +
-- exists_source_or_obstruction (propositional projection).
-- Signature (iter 8 Noi correction): `∀ i, Admissible LD (F i)` full-family hypothesis
-- (not derived from `F 0`); Type-valued oracle avoids large-elim restriction.
-- No sorry, no admit, no filler. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.StepDichotomy
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.StepOracle
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.stepDichotomy_of_oracle
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.Result
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.leftFold_search_base
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.obstruction_relabel
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.append_prefix_last
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.sourceCast
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.leftFold_search
#print axioms PermGroupBoolean.Q2nono.Q2B2.LeftFoldDichotomy.exists_source_or_obstruction

-- A65 MOUNT-1 iter 9 P5 top-level dispatcher (乃依 2026-07-01 iter 9).
-- MinimalDetectingFamily_forces_obstruction: paper-side inputs (F, hAll, hMeet,
-- hNoSingle, hStepOracle) → ∃ i j distinct with PairShadowObstructionExists.
-- Pipeline: leftFold_search dispatches; obstruction branch returns directly, source
-- branch derives (hDicho, hClosure) and delegates to A61's minimalFamily theorem.
-- Convenience variant (from_dichotomy) skips leftFold_search when caller has already
-- extracted a family-level dichotomy + closure. Both bounded by A61.5 + A64 spine.
-- No sorry, no admit. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.MinimalFamilyDispatcher.MinimalDetectingFamily_forces_obstruction
#print axioms PermGroupBoolean.Q2nono.Q2B2.MinimalFamilyDispatcher.MinimalDetectingFamily_forces_obstruction_from_dichotomy

-- A66 MOUNT-1 iter 10 P4/A41 matching-branch routing interface (乃依 2026-07-01 iter 10).
-- PairShadowObstructionRoutesToMatching (abstract routing hypothesis, Type-valued Prop→Type
-- function): (∃ β γ, PairShadowObstructionExists) → MatchingTriangleBranch.
-- minimalFamily_routes_to_matching (dispatcher): A65 inputs + abstract routing → branch.
-- PairShadowObstructionRouteData (concrete route data, per-(β,γ) constructor into A41's
-- PairShadowTriangleTransport).
-- toRoutesForAllPairs (concrete → per-(β,γ) branch via A41.toMatchingTriangleBranch).
-- toRoutesToMatching (concrete → abstract, uses Classical.choice for Exists extraction).
-- minimalFamily_routes_to_matching_concrete (composed convenience: A65 + concrete → branch).
-- Route hypotheses are NAMED paper-side inputs; no fake construction.
-- No sorry, no admit. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRoutesToMatching
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_routes_to_matching
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.toRoutesForAllPairs
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.toRoutesToMatching
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_routes_to_matching_concrete

-- A67 MOUNT-1 iter 11 downstream wiring to Classification5Way (乃依 2026-07-01 iter 11).
-- Classification5Way.ofMatchingTriangleBranch (small injection helper: 5th disjunct wrap).
-- minimalFamily_routes_to_classification5Way (main wiring: A65 + abstract route → Class5Way).
-- minimalFamily_routes_to_classification5Way_concrete (via RouteData).
-- minimalFamily_forces_tier1_cut_via_classification (tier-1 cut composition via A35's
-- B2_reserveCover1_of_classification + NF input).
-- Conditional wiring only — no claim of end-to-end classification closure.
-- All paper-side seams (hStepOracle, hRoute/hRouteData, hNF, F/hAll/hMeet/hNoSingle)
-- remain explicit named inputs. No sorry, no admit. Cone: standard.
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.Classification5Way.ofMatchingTriangleBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_routes_to_classification5Way
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_routes_to_classification5Way_concrete
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_forces_tier1_cut_via_classification
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.minimalFamily_forces_tier1_cut_via_classification_concrete

-- A68 MOUNT-1 iter 12 route-data-from-transport minimal seam contraction (乃依 2026-07-01 iter 12).
-- Paper-side pivot Lean-side preparation: shrinks hRoute seam to "provide one
-- PairShadowTriangleTransport LD Λ (or per-(β,γ) function into such)".
-- PairShadowObstructionRouteData.ofTransport (constant route from single canonical transport).
-- PairShadowObstructionRouteData.ofSigmaTransport (symmetric variant taking Σ-bundle).
-- PairShadowObstructionRouteData.toGlobalRouteOracle (projection identity to global oracle shape).
-- PairShadowObstructionRouteData.ofGlobalRouteOracle (paired constructor from oracle function).
-- All caller-supplied inputs; no auto-extraction from raw PairShadowObstructionExists.
-- No sorry, no admit. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.ofTransport
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.ofSigmaTransport
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.toGlobalRouteOracle
#print axioms PermGroupBoolean.Q2nono.Q2B2.PairShadowRoute.PairShadowObstructionRouteData.ofGlobalRouteOracle

-- A69 MOUNT-1 iter 13 V4-block → RouteData one-step bridge (sibling worker 2026-07-01).
-- transportOfV4Block (A48 alias w/ A40 constants pre-supplied) + routeDataOfV4Block
-- (one-step to RouteData via A68.ofTransport) + v4Block_routeData_yields_cut
-- (end-to-end sanity check) + matchingTriangleBranch_of_v4Block (skip Classical.choice
-- direct to MatchingTriangleBranch). All noncomputable, compose A48/A68 API cleanly.
-- Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4BlockRouteBridge.transportOfV4Block
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4BlockRouteBridge.routeDataOfV4Block
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4BlockRouteBridge.v4Block_routeData_yields_cut
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4BlockRouteBridge.matchingTriangleBranch_of_v4Block

-- A70 MOUNT-1 iter 13 concrete triangleGraph ConnectedHomogeneousShadow (sibling 2026-07-01).
-- triangleGraph_connected + triangleGraph_local_transitive (Equiv.swap witness) +
-- triangleShadow (CH1/CH3/CH4 filled via A39 triangle_degree_constant).
-- Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteTriangleShadow.triangleGraph_connected
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteTriangleShadow.triangleGraph_local_transitive
#print axioms PermGroupBoolean.Q2nono.Q2B2.ConcreteTriangleShadow.triangleShadow

-- A71 MOUNT-1 iter 14 StepOraclePaperData → hStepOracle seam interface (乃依 second-push).
-- StepOraclePaperData (per-(δ,next) NaiveRecoverable ⊕ HasTwoPrivateMarkers ⊕ PLift Obstruction) +
-- StepOraclePaperData.toStepOracle (three-case dispatch to A64.StepOracle) +
-- hStepOracle_of_paperData (convenience alias) +
-- minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block (end-to-end tier-1
-- cut consuming ONLY paper-side records: NF + LP1 family + StepOraclePaperData + V4 block).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleFromPaper.StepOraclePaperData
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleFromPaper.StepOraclePaperData.toStepOracle
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleFromPaper.hStepOracle_of_paperData
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleFromPaper.minimalFamily_forces_tier1_cut_via_paper_stepOracle_and_v4Block

-- A72 MOUNT-1 iter 15 paper record bundle wrapper (乃依 paper-record-construction / 子鱼 dispatch).
-- LocalFactorPaperRecordBundle (bundle 8 paper records: hNF + LP1 family + StepOraclePaperData
-- + PairShadowObstructionData + k3Iso + V4MatchingBlockData).
-- LocalFactorPaperRecordBundle.toTier1Cut (one-step apply to A71.4 via letI-injected instances,
-- output ∃ β, Admissible β ∧ CutsToG β).
-- Pure syntactic wrapper, no new semantics, no concrete instance construction here.
-- Cert 恒 18. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.PaperRecordBundle.LocalFactorPaperRecordBundle
#print axioms PermGroupBoolean.Q2nono.Q2B2.PaperRecordBundle.LocalFactorPaperRecordBundle.toTier1Cut

-- A73 MOUNT-1 iter 16-17 Sub-MOUNT-1 final paper setup record + closure (乃依 stronger-no-no §7 + CATCH §1).
-- iter 17 CATCH §1 change: DetectorRecord.hNoSingle REMOVED, derived from hNoTier1 via A74.1.
-- DetectorRecord (乃依 §1 no hNoSingle) + StepOracleRecord (乃依 §2, abbrev over A71) +
-- PairShadowK3V4Record (乃依 §§3-4) + B2StrongerNoNoSetup (top-level 3 sub-record bundle) +
-- finalBundle_of_setup_with_hNoSingle (assemble A72 bundle w/ externally-supplied hNoSingle) +
-- q2b2_stronger_no_no_closed (setup + hNoTier1 ⇒ tier-1 cut; derives hNoSingle via A74.1) +
-- mount1_no_counterexample (by-contradiction shape).
-- Cert 恒 18. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.DetectorRecord
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.PairShadowK3V4Record
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.B2StrongerNoNoSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.finalBundle_of_setup_with_hNoSingle
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.q2b2_stronger_no_no_closed
#print axioms PermGroupBoolean.Q2nono.Q2B2.FinalPaperRecord.mount1_no_counterexample

-- A74 MOUNT-1 iter 17 HiddenSeamsAudit (sibling worker 2026-07-01 CATCH).
-- F1: hNoSingle_of_hNoTier1 (Lean logic: hNoTier1 ⇒ hNoSingle, one-step from CutsToG =
--     HomOrbitalStab definitional equality).
-- F2: triangleResidualActionData (Perm(Fin 3) on Fin 3 concrete instance of
--     ResidualActionData triangleGraph).
-- F3: triangleLineRealization (lineGraph triangleGraph concrete instance of
--     PairShadowLineRealization triangleGraph).
-- Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.HiddenSeamsAudit.hNoSingle_of_hNoTier1
#print axioms PermGroupBoolean.Q2nono.Q2B2.HiddenSeamsAudit.triangleResidualActionData
#print axioms PermGroupBoolean.Q2nono.Q2B2.HiddenSeamsAudit.triangleLineRealization

-- A75 MOUNT-1 iter 18 §3 V4PassiveBlockData caller-packed record (乃依 CATCH 2026-07-01).
-- V4PassiveBlockData (caller-packed active × passive decomposition: K_P/D_ab/D_ac +
--   H_eq/labelStab_eq/inter_eq_G + beta/beta_admissible) +
-- V4PassiveBlockData.toV4MatchingBlockData (pure ⊓-lattice projection into A47, no new
--   theorem content — Hblock := D_ab ⊓ K_P, Lblock := D_ac ⊓ K_P) +
-- V4PassiveBlockData.yields_cut (end-to-end via A47).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4PassiveBlockData
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4PassiveBlockData.toV4MatchingBlockData
#print axioms PermGroupBoolean.Q2nono.Q2B2.V4PassiveBlockData.yields_cut

-- A76 MOUNT-1 iter 19 §2 SingletonMoveLabelData (乃依 CATCH 2026-07-01).
-- Caller-packed singleton-move label interface for hMeet Case 1 ("hG moves atom A to hA,
-- no G-element does the same move"). A05_Tagged audit: no singleton API, so small new
-- record. Fields: AtomDir/actH/actG/label/SingletonMoveStab + admissible_of_G_orbit +
-- stabilizer_eq + separates_H_move. Two small consumer theorems (NOT full hMeet
-- assembly): case1_excludes_motion (label cuts moving h), case1_detector_label
-- (packaged admissible label whose HomOrbitalStab excludes the motion).
-- LocalData unchanged. Full hMeet Case 1 finite-meet assembly + Case 2/3 records
-- (ProductSplitLabelData, DiagonalCouplingLabelData) explicitly deferred.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.SingletonMoveLabelData
#print axioms PermGroupBoolean.Q2nono.Q2B2.SingletonMoveLabelData.case1_excludes_motion
#print axioms PermGroupBoolean.Q2nono.Q2B2.SingletonMoveLabelData.case1_detector_label

-- A77 MOUNT-1 iter 20 §F4 DetectorCompletenessRecord → DetectorRecord reindex producer
-- (乃依 CATCH iter 20 narrowed direction).
-- Deliberately narrow: only closes the Fin n / Fin (r+1) shape mismatch between paper-side
-- completeness record and A73's DetectorRecord. NOT cardinal-minimal descent (F4 deferred
-- to A78).
-- DetectorCompletenessRecord (n/hn:0<n/F/hAll/hMeet) + toDetectorRecord (takes hNF, uses
-- finCongr reindex via Nat.succ_pred_eq_of_pos + Equiv.iInf_comp on MeetStabFamily).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorCompletenessRecord
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorCompletenessRecord.toDetectorRecord

-- A78 MOUNT-1 iter 21 ProductSplitLabelData (乃依 CATCH iter 21, Case 2).
-- Same style as A76 (SingletonMoveLabelData for Case 1). Caller-packed record for
-- hMeet Case 2 "product-split motion". Fields: SplitDir/label/SplitStab/ProductMotion +
-- admissible/stabilizer_eq/separates_product_motion. Two small consumers:
-- product_case_excludes_motion (existential over split index),
-- product_case_detector_label (packaged admissible label). NOT full hMeet Case 2
-- assembly. Case 3 (DiagonalCouplingLabelData) explicitly deferred.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProductSplitLabelData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProductSplitLabelData.product_case_excludes_motion
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProductSplitLabelData.product_case_detector_label

-- A79 MOUNT-1 iter 22 DiagonalCouplingLabelData (乃依 CATCH iter 22, Case 3).
-- Same style as A76 (Case 1) / A78 (Case 2). Caller-packed record for hMeet Case 3
-- "diagonal-coupling motion". Fields: DiagDir/label/DiagStab/DiagonalMotion +
-- admissible/stabilizer_eq/separates_diagonal_motion. Two small consumers:
-- diagonal_case_excludes_motion, diagonal_case_detector_label. NOT full hMeet Case 3
-- assembly. Semantics-agnostic (no NormalForm/DiagonalCoupling API imported).
-- Cases 1/2/3 now complete as small label records. Optional unified
-- DetectorLabelCaseData wrapper deferred pending reassessment.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.DiagonalCouplingLabelData
#print axioms PermGroupBoolean.Q2nono.Q2B2.DiagonalCouplingLabelData.diagonal_case_excludes_motion
#print axioms PermGroupBoolean.Q2nono.Q2B2.DiagonalCouplingLabelData.diagonal_case_detector_label

-- A80 MOUNT-1 iter 23 DetectorLabelCaseData unified wrapper (乃依 CATCH iter 23).
-- Unified case-agnostic wrapper subsuming A76/A78/A79 via three adapters. Common
-- consumer detector_label packages Motion h ⇒ ∃ β, Admissible ∧ h∉HomOrbitalStab β
-- uniformly. NO Sum₃ dispatcher, NO finite-meet/hMeet assembly, NO motion-coverage
-- record (all deferred to A81+).
-- Structure DetectorLabelCaseData (Dir/label/Stab/Motion + admissible/stabilizer_eq/
-- separates_motion). detector_label common consumer. Adapters: ofProductSplit (trivial
-- rename), ofDiagonal (trivial rename), ofSingletonMove (subtype Dir + hGorbit extra
-- hypothesis for paper Case 1 orbit-preservation-under-H-motion precondition).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorLabelCaseData
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorLabelCaseData.detector_label
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorLabelCaseData.ofProductSplit
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorLabelCaseData.ofDiagonal
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorLabelCaseData.ofSingletonMove

-- A81 MOUNT-1 iter 24 DetectorMotionCoverageData (乃依 CATCH iter 24).
-- Pointwise motion-coverage record over unified A80 cases. Fields: n/cases (Fin n →
-- DetectorLabelCaseData) + covers (every h ∉ LD.G triggers some case's Motion).
-- Consumer: exists_detector_label_of_not_mem_G (pointwise separator via A80's
-- detector_label). NOT MeetStabFamily = LD.G, NOT finite meet, NOT Fintype
-- enumeration (all deferred to A82 if flagged).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorMotionCoverageData
#print axioms PermGroupBoolean.Q2nono.Q2B2.DetectorMotionCoverageData.exists_detector_label_of_not_mem_G

-- A82 MOUNT-1 iter 25 GStableDetectorCase G-stability wrapper (乃依 CATCH iter 25 correction).
-- A81 gave only negative direction (h ∉ HomOrbitalStab β for h ∉ LD.G); MeetStabFamily
-- = LD.G assembly also needs positive direction (LD.G ≤ HomOrbitalStab β). A82 adds
-- caller-supplied G_le_stab field to unified case (+ G_le_homOrbitalStab lift +
-- detector_label_with_G_le consumer) and G-stable coverage wrapper (+
-- exists_detector_label_with_G_le_of_not_mem_G consumer). Both directions now
-- available pointwise for future finite-meet assembly.
-- NO finite-meet extraction, NO Fintype, NO MeetStabFamily = LD.G (all deferred).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.GStableDetectorLabelCaseData
#print axioms PermGroupBoolean.Q2nono.Q2B2.GStableDetectorLabelCaseData.G_le_homOrbitalStab
#print axioms PermGroupBoolean.Q2nono.Q2B2.GStableDetectorLabelCaseData.detector_label_with_G_le
#print axioms PermGroupBoolean.Q2nono.Q2B2.GStableDetectorMotionCoverageData
#print axioms PermGroupBoolean.Q2nono.Q2B2.GStableDetectorMotionCoverageData.exists_detector_label_with_G_le_of_not_mem_G

-- A83 MOUNT-1 iter 26 FiniteGStableSeparator core meet identity verifier (乃依 CATCH iter 26).
-- Given caller-packed finite family of admissible+G-stable+separating Hom labels,
-- prove MeetStabFamily LD F = LD.G. Two containments: LD.G ≤ meet via hGle +
-- Subgroup.mem_iInf; meet ≤ LD.G via project-to-LD.H (hn) + by-contradiction using
-- hSep. This is the hMeet payoff Lean lemma. Producer toDetectorCompletenessRecord
-- makes A77-compatible completeness record from the verified family.
-- NO Fintype-based extraction from A82 (that is A84).
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.FiniteGStableSeparatorFamily
#print axioms PermGroupBoolean.Q2nono.Q2B2.FiniteGStableSeparatorFamily.meet_eq_G
#print axioms PermGroupBoolean.Q2nono.Q2B2.FiniteGStableSeparatorFamily.toDetectorCompletenessRecord

-- A84 MOUNT-1 iter 27 EmptyOutsideGUtility degenerate LD.G=LD.H edge case (乃依 CATCH iter 27).
-- Handles A83's hn:0<n requirement in the degenerate case. Uses canonical empty-support
-- label emptyLabel := ⟨∅, ∅⟩ (auto admissible via admissible_source_eq; BA.stab ∅ = ⊤
-- via Finset.image_empty; HomOrbitalStab = LD.H via LD.H ⊓ ⊤ = LD.H). Assembles a
-- singleton (n=1) FiniteGStableSeparatorFamily under hGH:LD.G=LD.H with vacuous hSep,
-- chains to DetectorCompletenessRecord via A83.4 producer.
-- Self-contained: no caller-supplied base label needed.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.emptyLabel
#print axioms PermGroupBoolean.Q2nono.Q2B2.stab_empty
#print axioms PermGroupBoolean.Q2nono.Q2B2.homOrbitalStab_emptyLabel
#print axioms PermGroupBoolean.Q2nono.Q2B2.trivialSeparator_of_G_eq_H
#print axioms PermGroupBoolean.Q2nono.Q2B2.trivialDetectorCompleteness_of_G_eq_H

-- A85 MOUNT-1 iter 28 FintypeExtraction non-degenerate Fintype extraction (乃依 CATCH iter 28).
-- From A82 GStableDetectorMotionCoverageData + [Fintype outside-G subtype] + Nonempty
-- witness, produce FiniteGStableSeparatorFamily via Classical.choose per outside-G
-- element + Fintype.equivFin indexing. Non-degenerate only (LD.G ⊂ LD.H); degenerate
-- combine (by_cases + A84) deferred to iter 29.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.finiteSeparator_of_gstableCoverage_nonempty

-- A86 MOUNT-1 iter 29 DegenerateCombine unconditional DetectorCompletenessRecord producer
-- (乃依 CATCH iter 29). Combines A84 (LD.G=LD.H degenerate) + A85 (nondegenerate) via
-- by_cases on Nonempty outside-G. Uses LD.hGsubH from LocalData (no extra hypothesis).
-- Empty branch derives LD.G = LD.H by antisymm: hGsubH + reverse-by-contradiction
-- (any x ∈ LD.H \ LD.G would inhabit the outside-G subtype). Composition A86→A73
-- deferred to A87.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.detectorCompleteness_of_gstableCoverage

-- A87 MOUNT-1 iter 30 FullComposition A86→A77→A73 pure composition (乃依 CATCH iter 30).
-- Retires old DetectorRecord caller seam. 4 targets: detectorRecord_of_gstableCoverage
-- (A86.completeness→A77 chain), setup_of_gstableCoverage (assemble B2StrongerNoNoSetup),
-- q2b2_closed_of_gstableCoverage (end-to-end tier-1 cut via A73.q2b2_stronger_no_no_closed),
-- mount1_no_counterexample_of_gstableCoverage (end-to-end False via A73.mount1_no_counterexample).
-- Callers can now go directly from GStableDetectorMotionCoverageData + [Fintype outside-G]
-- + hNF + stepOracle + pairShadowK3V4 + hNoTier1 to tier-1 cut / False.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.detectorRecord_of_gstableCoverage
#print axioms PermGroupBoolean.Q2nono.Q2B2.setup_of_gstableCoverage
#print axioms PermGroupBoolean.Q2nono.Q2B2.q2b2_closed_of_gstableCoverage
#print axioms PermGroupBoolean.Q2nono.Q2B2.mount1_no_counterexample_of_gstableCoverage

-- A88 MOUNT-1 iter 31 PaperSideRecordProducers concrete paper-side setup + 5 producers
-- (乃依 2026-07-01 paper-side final record producers direction). Bundle A87's five
-- caller records + finiteness/decidability instances on BA.K0 into a single
-- B2ConcretePaperSetup record, then expose 5 pure projection producers +
-- outsideGFintype instance + 2 end-to-end composition theorems consuming ONLY
-- (S : B2ConcretePaperSetup LD) + hNoTier1. Callers can now go from a single
-- concrete paper-side record straight to tier-1 cut / False.
-- Honest note: 乃依 §0 schema names 7 unformalized paper concepts
-- (FirstFaithfulResidualAction / CleanReserveBank / ReserveHallAbundance /
--  SingletonMoveCase / ProductSplitMotionCase / DiagonalCouplingMotionCase /
--  PairShadowNonrecoverableClassifier); Lean has NONE of these — A88 bundles
-- only ALREADY-FORMALIZED A87-shape records + Mathlib finiteness classes.
-- Deeper first-faithful/motion-classifier layer remains paper-side content.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup.outsideGFintype_of_setup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup.hNF_of_setup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup.gstableCoverage_of_setup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup.stepOracle_of_setup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2ConcretePaperSetup.pairShadowK3V4_of_setup
#print axioms PermGroupBoolean.Q2nono.Q2B2.setup_of_concretePaperSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.mount1_no_counterexample_of_concretePaperSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.q2b2_closed_of_concretePaperSetup

-- A89 MOUNT-1 iter 32 RawB2SetupToConcretePaperSetup raw B2 local setup + 5 producers
-- (乃依 2026-07-01 field-producers-complete direction, 八千代 honest form).
-- Compresses A88's B2ConcretePaperSetup fields into a lower-level RawB2LocalSetup
-- record built from: finite BA.K0 + separated first-faithful layer + universal
-- G-stable detector family (Det/label/label_admissible/label_G_le/label_separates)
-- + normal form + full step-oracle 3-way dispatch (NaiveRecoverableColors ⊕
-- HasTwoPrivateMarkers ⊕ PLift PairShadowObstructionExists) + PairShadowK3V4Record.
-- Main compression (Noi §3): universalDetectorCase_of_raw uses n=1 with Motion h :=
-- (h : BA.K0) ∉ LD.G, so covers is trivial ⟨0, hnotG⟩. Producers all pure
-- projection / rfl assembly. End-to-end mount1_no_counterexample_of_raw
-- consumes only (R : RawB2LocalSetup LD) + hNoTier1.
-- Honest decisions vs Noi §0 schema: 4 unformalized-primitive fields DROPPED
-- (firstFaithful redundant; privateMarkerPair+pairShadowFromNonrecoverable use
-- nonexistent MarkerNeed/NonrecoverablePair predicates; k3v4_of_obstruction needs
-- nonexistent obstructionExists_of_raw). Full 3-way dispatch bundled as one field
-- directly; pairShadowK3V4 retained as caller-supplied A87-shape field.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.outsideGFintype_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.hNF_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.universalDetectorCase_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.gstableCoverage_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.stepOracle_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetup.pairShadowK3V4_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.toConcretePaperSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.mount1_no_counterexample_of_raw
#print axioms PermGroupBoolean.Q2nono.Q2B2.q2b2_closed_of_raw

-- A90 MOUNT-1 iter 33 VennNonrecoverablePair paper-record for local Venn-fusion
-- nonrecoverability contract (乃依 2026-07-01 Lane A A90 §1 exact schema).
-- Bundles: 2 admissibility + 2 fusion-failure (¬Nonempty NaiveRecoverableColors,
-- ¬Nonempty HasTwoPrivateMarkers) + 6 caller paper Props (noSelectorAtom,
-- noPassiveCommonCoupling, noProductSplit, noDiagonalSplit, connectedSupportTwoCore,
-- degreeTwoVennGraphClassified) + 8 output data fields aligned to A73
-- PairShadowK3V4Record (V/fintypeV/decEqV/Λ/decRel/obstruction/k3Iso/block).
-- Consumer pairShadowK3V4_of_vennNonrecoverable is pure 8-field record projection.
-- Design (乃依 §2): NOT claiming paper theorem is Lean-proved. Honest no-sorry
-- skeleton = paper-record (hypotheses + certified paper output data),
-- matching A88/A89 discipline. Split into pure hypothesis structure + separate
-- theorem when paper body proof lands.
-- Iter 33 Lane A: enables downstream A89 upgrade path (β₁,β₂ + VennNonrec →
-- PairShadowK3V4Record instead of caller field). A89 remains stable in current
-- form until raw-setup wiring is authored.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennNonrecoverablePair
#print axioms PermGroupBoolean.Q2nono.Q2B2.pairShadowK3V4_of_vennNonrecoverable

-- A91 MOUNT-1 iter 34 A90 producer skeleton (乃依 2026-07-02 A90-producer-answers
-- direction, 八千代 exact skeleton). ResidualS4V4BlockData (Layer 2 K3/S4-V4 residual
-- block, 10 fields incl K_P + edges_to_matchings + kernel_is_V4) + flattened
-- VennNonrecoverablePairHypotheses (14 fields: 2 admissible + 2 fusion failure +
-- 6 paper Props + 7 Layer-1 data + 1 residual) + minimal honest producer
-- vennNonrecoverablePair_from_hypotheses assembling A90 record by pure projection +
-- v4MatchingBlockData_of_k3 for the block field. Optional triangleTransport_of_k3Residual
-- exposes the A48-wired PairShadowTriangleTransport for downstream A41 branch assembly.
-- Q1 = W (Whitney) per 乃依 answer; Whitney Cert intentionally NOT imported here
-- (Cert count UNCHANGED at 18, W opening deferred to A91b polish). Q3 = all 6 paper
-- Props load-bearing per 乃依 table; producer accepts all 6 as caller Props.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ResidualS4V4BlockData
#print axioms PermGroupBoolean.Q2nono.Q2B2.v4MatchingBlockData_of_k3
#print axioms PermGroupBoolean.Q2nono.Q2B2.triangleTransport_of_k3Residual
#print axioms PermGroupBoolean.Q2nono.Q2B2.VennNonrecoverablePairHypotheses
#print axioms PermGroupBoolean.Q2nono.Q2B2.vennNonrecoverablePair_from_hypotheses
#print axioms PermGroupBoolean.Q2nono.Q2B2.pairShadowK3V4_from_vennNonrecoverableHypotheses

-- A92 MOUNT-1 iter 34 A89 upgrade — additive migration of pairShadowK3V4 caller
-- field to β₁ β₂ + VennNonrecoverablePairHypotheses witness (乃依 2026-07-02
-- A91-next-step-decision (a) direction, 八千代 additive form per §"Step A89.1").
-- RawB2LocalSetupWithVennNonrec (14 fields — 13 shared with A89's RawB2LocalSetup
-- + 3 new = β₁ β₂ + vennNonrec, replacing the dropped pairShadowK3V4 caller field).
-- Bridge toRawB2LocalSetup: pure record projection copying 13 fields + deriving
-- pairShadowK3V4 via A91.6 pairShadowK3V4_from_vennNonrecoverableHypotheses.
-- End-to-end mount1_no_counterexample_of_rawWithVennNonrec + q2b2_closed_of_rawWithVennNonrec
-- chain through toRawB2LocalSetup to A89.9/A89.10. A89 RawB2LocalSetup remains
-- unchanged — additive, not destructive; Step A89.2 destructive migration deferred.
-- No new mathematical content: pure caller-side record surgery + composed projection.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetupWithVennNonrec
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetupWithVennNonrec.toRawB2LocalSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetupWithVennNonrec.pairShadowK3V4_of_rawWithVennNonrec
#print axioms PermGroupBoolean.Q2nono.Q2B2.RawB2LocalSetupWithVennNonrec.toConcretePaperSetup_ofRawWithVennNonrec
#print axioms PermGroupBoolean.Q2nono.Q2B2.mount1_no_counterexample_of_rawWithVennNonrec
#print axioms PermGroupBoolean.Q2nono.Q2B2.q2b2_closed_of_rawWithVennNonrec

-- A93 MOUNT-1 iter 34 A93 (d-2a) upgraded dispatch surface with Venn obstruction
-- branch (乃依 2026-07-02 A93-pick-d2-staged (d-2a) direction, 八千代 additive
-- staged form). StepOracleVennPaperData (upgraded A71 dispatch: obstruction branch
-- carries full VennNonrecoverablePairHypotheses LD δ next payload instead of weaker
-- PLift PairShadowObstructionExists existential). pairShadowObstructionExists_of_vennHyp
-- (helper: Venn hyp record's flat V/Λ/obstruction fields ⇒ A60.1 ∃-form).
-- toStepOraclePaperData (projection: 3-way sum dispatch naive/marker/venn ⇒
-- naive/marker/PLift-obstruction, additive compat with A71/A87/A88/A89 consumers).
-- pairShadowK3V4_of_vennBranch (branch-local A91.6 alias closing d-1 semantic hole).
-- toStepOracle (convenience A71.2 composition).
-- NOT done here (per d-2b/d-2c 分阶): no A87 main closure routing, no A73
-- pairShadowK3V4 field removal, no destructive migration of A71/A87/A88/A89/A92.
-- d-2a is additive; d-2b/d-2c gated on d-2a green + A87 architecture check.
-- TERMINAL (乃依 2026-07-02 A93 pick-γ decision): d-2b routing REJECTED after
-- architecture audit. Neither α (critical-pair-assertion wrapper) nor β (6-file
-- A72/A73/A87/A88/A89/A92 deep refactor of stronger-no-no main closure) is
-- pursued; β is not paper-forced and is disproportionate to the Lean gain.
-- d-2a is the terminal honest endpoint for this producer lane:
--   [✓ Lean]     branch-local producer closed
--                (VennHyp → PairShadowObstructionExists → K3V4Record)
--   [△ arch bd]  global closure still consumes upfront K3V4Record at setup level;
--                dispatch-generated K3V4 = deferred architecture boundary.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleVennPaperData
#print axioms PermGroupBoolean.Q2nono.Q2B2.pairShadowObstructionExists_of_vennHyp
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleVennPaperData.toStepOraclePaperData
#print axioms PermGroupBoolean.Q2nono.Q2B2.pairShadowK3V4_of_vennBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.StepOracleVennPaperData.toStepOracle

-- A94 W1 kernel-proof of A22 bank_abundance (seam-(a) closure, 八千代 2026-07-02
-- W1 landing, 乃依 2026-07-02 W1/W2 review §"Review 1 — A94 bank_abundance"
-- ACCEPT). ReserveBudgetData record (bank_def + raw_supply + bad_bound) +
-- kernel proof bank_abundance_of_reserve_budget via Finset.card_le_of_subset +
-- raw_le_sdiff_add_bad additive inequality + omega. This SHRINKS seam-(a)
-- from paper geometric estimate to two concrete Nat bounds:
--   raw_supply + bad_bound + bank_def : [△ construction primitives]
--   bank_abundance_of_reserve_budget  : [✓ Lean]
--   A22 bank_abundance field          : [✓ derived via A94]
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBudgetData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBudgetData.bank_abundance_of_reserve_budget
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBudgetData.toReserveBankAbundanceData
#print axioms PermGroupBoolean.Q2nono.Q2B2.ProfileHallAudit.ReserveBudgetData.profileHall_of_reserveBudget

-- A95 W2 γ+ additive dispatch-driven K3V4 coherent setup + A95b critical-branch
-- coherence patch (八千代 2026-07-02 W2 landing + 乃依 2026-07-02 W1/W2 review
-- §"Minimal A95b fix" ACCEPTED). CriticalVennBranch (hVenn + branch_eq :
-- D.naive_or_marker_or_venn δ next = Sum.inr (Sum.inr (PLift.up hVenn))) ties
-- the Venn witness to the actual dispatch branch selected at (criticalδ,
-- criticalNext). B2VennCoherentSetup (detector + stepOracleVenn + criticalδ +
-- criticalNext + criticalBranch : CriticalVennBranch ...) with projection
-- toB2StrongerNoNoSetup deriving pairShadowK3V4 via
-- pairShadowK3V4_of_vennBranch S.criticalBranch.hVenn — K3V4 is derived from
-- the exact Venn branch selected by the upgraded dispatch at the named
-- critical pair. Closes γ+ ledger claim: 独立 K3V4-vs-VennHyp coherence +
-- stepOracle branch equality both closed at Lean type-level. Additive: 0
-- destructive edits to A72/A73/A87/A88/A89/A92; old B2StrongerNoNoSetup
-- remains as-is for legacy callers.
-- Cert 恒 18. No new axiom. Cone: standard [propext, Classical.choice, Quot.sound].
#print axioms PermGroupBoolean.Q2nono.Q2B2.CriticalVennBranch
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2VennCoherentSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2VennCoherentSetup.toB2StrongerNoNoSetup
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2VennCoherentSetup.q2b2_closed_of_vennCoherent
#print axioms PermGroupBoolean.Q2nono.Q2B2.B2VennCoherentSetup.mount1_no_counterexample_of_vennCoherent
