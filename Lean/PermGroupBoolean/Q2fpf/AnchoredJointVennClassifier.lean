import PermGroupBoolean.Q2fpf.BiXorOffsetLabelRelocation
import Mathlib.Data.Finset.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- A joint 16-cell profile records, on every ground orbit, the four Boolean
labels carried by an explicit anchor edge and a candidate edge. -/
abbrev AnchoredJointVennProfile (n : ℕ) :=
  Fin n → Bool → Bool → Bool → Bool → ℕ

/-- The joint cell in the ground orbit through `i` with prescribed anchor
source/target and candidate source/target bits. -/
noncomputable def anchoredJointGroundOrbitCellFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    (anchor candidate : BoolSeq n × BoolSeq n)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter fun j =>
    groundOrbitRel G i j ∧
      anchor.1 j = anchorSource ∧ anchor.2 j = anchorTarget ∧
      candidate.1 j = candidateSource ∧ candidate.2 j = candidateTarget

@[simp] theorem mem_anchoredJointGroundOrbitCellFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    (anchor candidate : BoolSeq n × BoolSeq n)
    (i j : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    j ∈ anchoredJointGroundOrbitCellFinset G anchor candidate i
        anchorSource anchorTarget candidateSource candidateTarget ↔
      groundOrbitRel G i j ∧
        anchor.1 j = anchorSource ∧ anchor.2 j = anchorTarget ∧
        candidate.1 j = candidateSource ∧ candidate.2 j = candidateTarget := by
  classical
  simp [anchoredJointGroundOrbitCellFinset]

/-- Cardinality of one anchored joint 16-cell in a ground orbit. -/
def anchoredJointGroundOrbitCellCount
    (G : Subgroup (Equiv.Perm (Fin n)))
    (anchor candidate : BoolSeq n × BoolSeq n)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) : ℕ :=
  (anchoredJointGroundOrbitCellFinset G anchor candidate i
    anchorSource anchorTarget candidateSource candidateTarget).card

/-- The anchored classifier assigning all 16 joint cell counts on every ground
orbit to a candidate edge. -/
def anchoredJointVennClassifier
    (G : Subgroup (Equiv.Perm (Fin n)))
    (anchor candidate : BoolSeq n × BoolSeq n) :
    AnchoredJointVennProfile n :=
  fun i anchorSource anchorTarget candidateSource candidateTarget =>
    anchoredJointGroundOrbitCellCount G anchor candidate i
      anchorSource anchorTarget candidateSource candidateTarget

theorem anchoredJointGroundOrbitCellCount_eq_of_rel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {i k : Fin n} (hik : groundOrbitRel G i k)
    (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    anchoredJointGroundOrbitCellCount G anchor candidate i
        anchorSource anchorTarget candidateSource candidateTarget =
      anchoredJointGroundOrbitCellCount G anchor candidate k
        anchorSource anchorTarget candidateSource candidateTarget := by
  classical
  have hEq :
      anchoredJointGroundOrbitCellFinset G anchor candidate i
          anchorSource anchorTarget candidateSource candidateTarget =
        anchoredJointGroundOrbitCellFinset G anchor candidate k
          anchorSource anchorTarget candidateSource candidateTarget := by
    ext j
    constructor
    · intro hj
      rcases (mem_anchoredJointGroundOrbitCellFinset
        G anchor candidate i j
        anchorSource anchorTarget candidateSource candidateTarget).1 hj with
        ⟨hij, hAS, hAT, hCS, hCT⟩
      exact (mem_anchoredJointGroundOrbitCellFinset
        G anchor candidate k j
        anchorSource anchorTarget candidateSource candidateTarget).2
        ⟨groundOrbitRel_trans (groundOrbitRel_symm hik) hij, hAS, hAT, hCS, hCT⟩
    · intro hj
      rcases (mem_anchoredJointGroundOrbitCellFinset
        G anchor candidate k j
        anchorSource anchorTarget candidateSource candidateTarget).1 hj with
        ⟨hkj, hAS, hAT, hCS, hCT⟩
      exact (mem_anchoredJointGroundOrbitCellFinset
        G anchor candidate i j
        anchorSource anchorTarget candidateSource candidateTarget).2
        ⟨groundOrbitRel_trans hik hkj, hAS, hAT, hCS, hCT⟩
  simp [anchoredJointGroundOrbitCellCount, hEq]

/-- Simultaneously acting on the anchor and candidate transports a joint cell
to the corresponding ground-orbit index. -/
theorem anchoredJointGroundOrbitCellFinset_pairRightAct_map
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    (anchoredJointGroundOrbitCellFinset G
        (pairRightAct anchor σ) (pairRightAct candidate σ) i
        anchorSource anchorTarget candidateSource candidateTarget).map σ.toEmbedding =
      anchoredJointGroundOrbitCellFinset G anchor candidate (σ i)
        anchorSource anchorTarget candidateSource candidateTarget := by
  ext k
  constructor
  · intro hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    rcases (mem_anchoredJointGroundOrbitCellFinset
      G (pairRightAct anchor σ) (pairRightAct candidate σ) i j
      anchorSource anchorTarget candidateSource candidateTarget).1 hj with
      ⟨hij, hAS, hAT, hCS, hCT⟩
    have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
    refine (mem_anchoredJointGroundOrbitCellFinset
      G anchor candidate (σ i) (σ j)
      anchorSource anchorTarget candidateSource candidateTarget).2 ?_
    refine ⟨groundOrbitRel_trans
      (groundOrbitRel_trans (groundOrbitRel_symm (hσBlocks i)) hij)
      (hσBlocks j), ?_, ?_, ?_, ?_⟩
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hAS
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hAT
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hCS
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hCT
  · intro hk
    have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
    have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    have hσinvBlocks :=
      (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ⁻¹).1 hσinvU
    rcases (mem_anchoredJointGroundOrbitCellFinset
      G anchor candidate (σ i) k
      anchorSource anchorTarget candidateSource candidateTarget).1 hk with
      ⟨hik, hAS, hAT, hCS, hCT⟩
    refine Finset.mem_map.mpr ⟨σ⁻¹ k, ?_, by simp⟩
    refine (mem_anchoredJointGroundOrbitCellFinset
      G (pairRightAct anchor σ) (pairRightAct candidate σ) i (σ⁻¹ k)
      anchorSource anchorTarget candidateSource candidateTarget).2 ?_
    refine ⟨groundOrbitRel_trans (hσBlocks i)
      (groundOrbitRel_trans hik (hσinvBlocks k)), ?_, ?_, ?_, ?_⟩
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hAS
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hAT
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hCS
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using hCT

theorem anchoredJointGroundOrbitCellCount_pairRightAct_transport
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    anchoredJointGroundOrbitCellCount G
        (pairRightAct anchor σ) (pairRightAct candidate σ) i
        anchorSource anchorTarget candidateSource candidateTarget =
      anchoredJointGroundOrbitCellCount G anchor candidate (σ i)
        anchorSource anchorTarget candidateSource candidateTarget := by
  calc
    anchoredJointGroundOrbitCellCount G
        (pairRightAct anchor σ) (pairRightAct candidate σ) i
        anchorSource anchorTarget candidateSource candidateTarget =
      ((anchoredJointGroundOrbitCellFinset G
        (pairRightAct anchor σ) (pairRightAct candidate σ) i
        anchorSource anchorTarget candidateSource candidateTarget).map
        σ.toEmbedding).card := by
          simp [anchoredJointGroundOrbitCellCount]
    _ = anchoredJointGroundOrbitCellCount G anchor candidate (σ i)
        anchorSource anchorTarget candidateSource candidateTarget := by
      simpa [anchoredJointGroundOrbitCellCount] using congrArg Finset.card
        (anchoredJointGroundOrbitCellFinset_pairRightAct_map
          (G := G) (anchor := anchor) (candidate := candidate)
          hσU i anchorSource anchorTarget candidateSource candidateTarget)

theorem anchoredJointVennClassifier_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G) :
    anchoredJointVennClassifier G
        (pairRightAct anchor σ) (pairRightAct candidate σ) =
      anchoredJointVennClassifier G anchor candidate := by
  funext i anchorSource anchorTarget candidateSource candidateTarget
  change anchoredJointGroundOrbitCellCount G
      (pairRightAct anchor σ) (pairRightAct candidate σ) i
      anchorSource anchorTarget candidateSource candidateTarget =
    anchoredJointGroundOrbitCellCount G anchor candidate i
      anchorSource anchorTarget candidateSource candidateTarget
  rw [anchoredJointGroundOrbitCellCount_pairRightAct_transport
    (G := G) (anchor := anchor) (candidate := candidate) hσU]
  exact (anchoredJointGroundOrbitCellCount_eq_of_rel
    (G := G) (anchor := anchor) (candidate := candidate)
    ((mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU i)
    anchorSource anchorTarget candidateSource candidateTarget).symm

/-- Fixed-anchor invariance requires, separately and explicitly, that the
acting permutation preserve the anchor edge. -/
theorem anchoredJointVennClassifier_candidate_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσU : σ ∈ outsideStab G)
    (hAnchor : pairRightAct anchor σ = anchor) :
    anchoredJointVennClassifier G anchor (pairRightAct candidate σ) =
      anchoredJointVennClassifier G anchor candidate := by
  simpa [hAnchor] using
    (anchoredJointVennClassifier_pairRightAct_invariant
      (G := G) (anchor := anchor) (candidate := candidate) hσU)

private theorem bool_xor_eq_iff_eq_xor (u c v : Bool) :
    Bool.xor u c = v ↔ u = Bool.xor v c := by
  cases u <;> cases c <;> cases v <;> decide

private theorem fullyFixed_eq_on_groundOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {z : BoolSeq n} (hz : z ∈ fullyFixed G)
    {i j : Fin n} (hij : groundOrbitRel G i j) :
    z j = z i := by
  rcases hij with ⟨g, rfl⟩
  have hfixed := hz g g.property
  have happly := congrFun hfixed i
  rw [BoolSeq.rightAct_apply] at happly
  exact happly

/-- Four independent fully-fixed XOR offsets relabel the actual joint cell
finset by XORing each of its four requested bits. -/
theorem anchoredJointGroundOrbitCellFinset_fourXorOffsets
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {anchorSourceOffset anchorTargetOffset
      candidateSourceOffset candidateTargetOffset : BoolSeq n}
    (hAnchorSource : anchorSourceOffset ∈ fullyFixed G)
    (hAnchorTarget : anchorTargetOffset ∈ fullyFixed G)
    (hCandidateSource : candidateSourceOffset ∈ fullyFixed G)
    (hCandidateTarget : candidateTargetOffset ∈ fullyFixed G)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    anchoredJointGroundOrbitCellFinset G
        (biXorOffsetPair anchor anchorSourceOffset anchorTargetOffset)
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) i
        anchorSource anchorTarget candidateSource candidateTarget =
      anchoredJointGroundOrbitCellFinset G anchor candidate i
        (Bool.xor anchorSource (anchorSourceOffset i))
        (Bool.xor anchorTarget (anchorTargetOffset i))
        (Bool.xor candidateSource (candidateSourceOffset i))
        (Bool.xor candidateTarget (candidateTargetOffset i)) := by
  ext j
  constructor
  · intro hj
    rcases (mem_anchoredJointGroundOrbitCellFinset
      G (biXorOffsetPair anchor anchorSourceOffset anchorTargetOffset)
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) i j
        anchorSource anchorTarget candidateSource candidateTarget).1 hj with
      ⟨hij, hAS, hAT, hCS, hCT⟩
    have hASConst := fullyFixed_eq_on_groundOrbit hAnchorSource hij
    have hATConst := fullyFixed_eq_on_groundOrbit hAnchorTarget hij
    have hCSConst := fullyFixed_eq_on_groundOrbit hCandidateSource hij
    have hCTConst := fullyFixed_eq_on_groundOrbit hCandidateTarget hij
    refine (mem_anchoredJointGroundOrbitCellFinset G anchor candidate i j
      (Bool.xor anchorSource (anchorSourceOffset i))
      (Bool.xor anchorTarget (anchorTargetOffset i))
      (Bool.xor candidateSource (candidateSourceOffset i))
      (Bool.xor candidateTarget (candidateTargetOffset i))).2
      ⟨hij, ?_, ?_, ?_, ?_⟩
    · exact (bool_xor_eq_iff_eq_xor
        (anchor.1 j) (anchorSourceOffset i) anchorSource).1
        (by simpa [biXorOffsetPair, BoolSeq.xor_apply, hASConst] using hAS)
    · exact (bool_xor_eq_iff_eq_xor
        (anchor.2 j) (anchorTargetOffset i) anchorTarget).1
        (by simpa [biXorOffsetPair, BoolSeq.xor_apply, hATConst] using hAT)
    · exact (bool_xor_eq_iff_eq_xor
        (candidate.1 j) (candidateSourceOffset i) candidateSource).1
        (by simpa [biXorOffsetPair, BoolSeq.xor_apply, hCSConst] using hCS)
    · exact (bool_xor_eq_iff_eq_xor
        (candidate.2 j) (candidateTargetOffset i) candidateTarget).1
        (by simpa [biXorOffsetPair, BoolSeq.xor_apply, hCTConst] using hCT)
  · intro hj
    rcases (mem_anchoredJointGroundOrbitCellFinset G anchor candidate i j
      (Bool.xor anchorSource (anchorSourceOffset i))
      (Bool.xor anchorTarget (anchorTargetOffset i))
      (Bool.xor candidateSource (candidateSourceOffset i))
      (Bool.xor candidateTarget (candidateTargetOffset i))).1 hj with
      ⟨hij, hAS, hAT, hCS, hCT⟩
    have hASConst := fullyFixed_eq_on_groundOrbit hAnchorSource hij
    have hATConst := fullyFixed_eq_on_groundOrbit hAnchorTarget hij
    have hCSConst := fullyFixed_eq_on_groundOrbit hCandidateSource hij
    have hCTConst := fullyFixed_eq_on_groundOrbit hCandidateTarget hij
    refine (mem_anchoredJointGroundOrbitCellFinset
      G (biXorOffsetPair anchor anchorSourceOffset anchorTargetOffset)
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) i j
        anchorSource anchorTarget candidateSource candidateTarget).2
      ⟨hij, ?_, ?_, ?_, ?_⟩
    · simpa [biXorOffsetPair, BoolSeq.xor_apply, hASConst] using
        (bool_xor_eq_iff_eq_xor
          (anchor.1 j) (anchorSourceOffset i) anchorSource).2 hAS
    · simpa [biXorOffsetPair, BoolSeq.xor_apply, hATConst] using
        (bool_xor_eq_iff_eq_xor
          (anchor.2 j) (anchorTargetOffset i) anchorTarget).2 hAT
    · simpa [biXorOffsetPair, BoolSeq.xor_apply, hCSConst] using
        (bool_xor_eq_iff_eq_xor
          (candidate.1 j) (candidateSourceOffset i) candidateSource).2 hCS
    · simpa [biXorOffsetPair, BoolSeq.xor_apply, hCTConst] using
        (bool_xor_eq_iff_eq_xor
          (candidate.2 j) (candidateTargetOffset i) candidateTarget).2 hCT

theorem anchoredJointGroundOrbitCellCount_fourXorOffsets
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {anchorSourceOffset anchorTargetOffset
      candidateSourceOffset candidateTargetOffset : BoolSeq n}
    (hAnchorSource : anchorSourceOffset ∈ fullyFixed G)
    (hAnchorTarget : anchorTargetOffset ∈ fullyFixed G)
    (hCandidateSource : candidateSourceOffset ∈ fullyFixed G)
    (hCandidateTarget : candidateTargetOffset ∈ fullyFixed G)
    (i : Fin n) (anchorSource anchorTarget candidateSource candidateTarget : Bool) :
    anchoredJointGroundOrbitCellCount G
        (biXorOffsetPair anchor anchorSourceOffset anchorTargetOffset)
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) i
        anchorSource anchorTarget candidateSource candidateTarget =
      anchoredJointGroundOrbitCellCount G anchor candidate i
        (Bool.xor anchorSource (anchorSourceOffset i))
        (Bool.xor anchorTarget (anchorTargetOffset i))
        (Bool.xor candidateSource (candidateSourceOffset i))
        (Bool.xor candidateTarget (candidateTargetOffset i)) := by
  simpa [anchoredJointGroundOrbitCellCount] using congrArg Finset.card
    (anchoredJointGroundOrbitCellFinset_fourXorOffsets
      (G := G) (anchor := anchor) (candidate := candidate)
      hAnchorSource hAnchorTarget hCandidateSource hCandidateTarget i
      anchorSource anchorTarget candidateSource candidateTarget)

theorem anchoredJointVennClassifier_fourXorOffsets
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {anchorSourceOffset anchorTargetOffset
      candidateSourceOffset candidateTargetOffset : BoolSeq n}
    (hAnchorSource : anchorSourceOffset ∈ fullyFixed G)
    (hAnchorTarget : anchorTargetOffset ∈ fullyFixed G)
    (hCandidateSource : candidateSourceOffset ∈ fullyFixed G)
    (hCandidateTarget : candidateTargetOffset ∈ fullyFixed G) :
    anchoredJointVennClassifier G
        (biXorOffsetPair anchor anchorSourceOffset anchorTargetOffset)
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) =
      fun i anchorSource anchorTarget candidateSource candidateTarget =>
        anchoredJointVennClassifier G anchor candidate i
          (Bool.xor anchorSource (anchorSourceOffset i))
          (Bool.xor anchorTarget (anchorTargetOffset i))
          (Bool.xor candidateSource (candidateSourceOffset i))
          (Bool.xor candidateTarget (candidateTargetOffset i)) := by
  funext i anchorSource anchorTarget candidateSource candidateTarget
  exact anchoredJointGroundOrbitCellCount_fourXorOffsets
    (G := G) (anchor := anchor) (candidate := candidate)
    hAnchorSource hAnchorTarget hCandidateSource hCandidateTarget i
    anchorSource anchorTarget candidateSource candidateTarget

/-- Candidate source and target offsets are independent; the anchor bits stay
fixed while the candidate bits are relabelled separately. -/
theorem anchoredJointVennClassifier_candidateBiXorOffset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {candidateSourceOffset candidateTargetOffset : BoolSeq n}
    (hCandidateSource : candidateSourceOffset ∈ fullyFixed G)
    (hCandidateTarget : candidateTargetOffset ∈ fullyFixed G) :
    anchoredJointVennClassifier G anchor
        (biXorOffsetPair candidate candidateSourceOffset candidateTargetOffset) =
      fun i anchorSource anchorTarget candidateSource candidateTarget =>
        anchoredJointVennClassifier G anchor candidate i
          anchorSource anchorTarget
          (Bool.xor candidateSource (candidateSourceOffset i))
          (Bool.xor candidateTarget (candidateTargetOffset i)) := by
  simpa [biXorOffsetPair, BoolSeq.zero] using
    (anchoredJointVennClassifier_fourXorOffsets
      (G := G) (anchor := anchor) (candidate := candidate)
      (anchorSourceOffset := BoolSeq.zero)
      (anchorTargetOffset := BoolSeq.zero)
      (candidateSourceOffset := candidateSourceOffset)
      (candidateTargetOffset := candidateTargetOffset)
      (zero_in_fullyFixed G) (zero_in_fullyFixed G)
      hCandidateSource hCandidateTarget)

theorem anchoredJointVennClassifier_candidateSourceXorOffset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {candidateSourceOffset : BoolSeq n}
    (hCandidateSource : candidateSourceOffset ∈ fullyFixed G) :
    anchoredJointVennClassifier G anchor
        (biXorOffsetSourcePair candidate candidateSourceOffset) =
      fun i anchorSource anchorTarget candidateSource candidateTarget =>
        anchoredJointVennClassifier G anchor candidate i
          anchorSource anchorTarget
          (Bool.xor candidateSource (candidateSourceOffset i)) candidateTarget := by
  simpa [biXorOffsetSourcePair, biXorOffsetPair, BoolSeq.zero] using
    (anchoredJointVennClassifier_candidateBiXorOffset
      (G := G) (anchor := anchor) (candidate := candidate)
      (candidateSourceOffset := candidateSourceOffset)
      (candidateTargetOffset := BoolSeq.zero)
      hCandidateSource (zero_in_fullyFixed G))

theorem anchoredJointVennClassifier_candidateTargetXorOffset
    {G : Subgroup (Equiv.Perm (Fin n))}
    {anchor candidate : BoolSeq n × BoolSeq n}
    {candidateTargetOffset : BoolSeq n}
    (hCandidateTarget : candidateTargetOffset ∈ fullyFixed G) :
    anchoredJointVennClassifier G anchor
        (biXorOffsetTargetPair candidate candidateTargetOffset) =
      fun i anchorSource anchorTarget candidateSource candidateTarget =>
        anchoredJointVennClassifier G anchor candidate i
          anchorSource anchorTarget candidateSource
          (Bool.xor candidateTarget (candidateTargetOffset i)) := by
  simpa [biXorOffsetTargetPair, biXorOffsetPair, BoolSeq.zero] using
    (anchoredJointVennClassifier_candidateBiXorOffset
      (G := G) (anchor := anchor) (candidate := candidate)
      (candidateSourceOffset := BoolSeq.zero)
      (candidateTargetOffset := candidateTargetOffset)
      (zero_in_fullyFixed G) hCandidateTarget)

/-- Semantic visibility condition for an anchor literal in the final selected
graph. This does not imply that any selected-graph stabilizer preserves the
anchor as an ordered pair. -/
def AnchorFinalVisible
    {G : Subgroup (Equiv.Perm (Fin n))}
    (anchor : BoolSeq n × BoolSeq n)
    (labels : List (ActiveFPFLabel G)) : Prop :=
  anchor ∈ selectedGraph labels

/-- Build a reusable classified bank from graphwise constant, pairwise
distinct anchored profiles. Since `ClassifiedLabelBank` is invariant under all
of `outsideStab G`, preservation of the explicit anchor by every such
permutation is a separate premise. -/
noncomputable def anchoredJointClassifiedLabelBankOfConstantProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (anchor : BoolSeq n × BoolSeq n)
    (labels : List (ActiveFPFLabel G))
    (profile : ActiveFPFLabel G → AnchoredJointVennProfile n)
    (hAnchorPreserved :
      ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G →
        pairRightAct anchor σ = anchor)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α,
        anchoredJointVennClassifier G anchor p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β) :
    ClassifiedLabelBank G (AnchoredJointVennProfile n) :=
  classifiedLabelBankOfConstantProfiles
    (labels := labels)
    (classifier := anchoredJointVennClassifier G anchor)
    (profile := profile)
    (hInvariant := by
      intro σ hσU p
      exact anchoredJointVennClassifier_candidate_pairRightAct_invariant
        (G := G) (anchor := anchor) (candidate := p)
        hσU (hAnchorPreserved hσU))
    hConst hDistinct

/-- Literal union separation with an explicitly final-visible anchor. Visibility
documents the intended final graph; only `hAnchorPreserved`, not visibility,
supplies the classifier invariance used in the proof. -/
theorem anchoredJointLiteralUnionSeparation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (anchor : BoolSeq n × BoolSeq n)
    (labels : List (ActiveFPFLabel G))
    (profile : ActiveFPFLabel G → AnchoredJointVennProfile n)
    (_hAnchorFinalVisible : AnchorFinalVisible anchor labels)
    (hAnchorPreserved :
      ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G →
        pairRightAct anchor σ = anchor)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α,
        anchoredJointVennClassifier G anchor p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β) :
    LiteralUnionSeparation labels := by
  exact (anchoredJointClassifiedLabelBankOfConstantProfiles
    (G := G) anchor labels profile hAnchorPreserved hConst hDistinct).literalUnionSeparation

/-- Selected-graph no-splicing interface. Anchor visibility and anchor
preservation remain distinct explicit premises. -/
theorem anchoredJointSelectedGraph_no_splicing
    {G : Subgroup (Equiv.Perm (Fin n))}
    (anchor : BoolSeq n × BoolSeq n)
    (labels : List (ActiveFPFLabel G))
    (profile : ActiveFPFLabel G → AnchoredJointVennProfile n)
    (hAnchorFinalVisible : AnchorFinalVisible anchor labels)
    (hAnchorPreserved :
      ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G →
        pairRightAct anchor σ = anchor)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α,
        anchoredJointVennClassifier G anchor p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β) :
    ∀ α ∈ labels,
      selectedGraph labels ∩
        pairSaturation (outsideStab G) (labelGraph α) = labelGraph α := by
  exact anchoredJointLiteralUnionSeparation
    (G := G) anchor labels profile hAnchorFinalVisible
    hAnchorPreserved hConst hDistinct

/-- Recoverability endpoint for an anchored profile bank. As in the underlying
`ClassifiedLabelBank` theorem, nonemptiness, source disjointness, and exact
named meet are all explicit. Final visibility does not replace the separate
anchor-preservation premise. -/
theorem recoverable_of_anchoredJointProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (anchor : BoolSeq n × BoolSeq n)
    (labels : List (ActiveFPFLabel G))
    (profile : ActiveFPFLabel G → AnchoredJointVennProfile n)
    (_hAnchorFinalVisible : AnchorFinalVisible anchor labels)
    (hAnchorPreserved :
      ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G →
        pairRightAct anchor σ = anchor)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α,
        anchoredJointVennClassifier G anchor p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β)
    (hNonempty : labels ≠ [])
    (hDisj : sourcePairwiseDisjoint labels)
    (hMeet : listNamedMeet labels = G) :
    RecoverableActiveBaseSelection G := by
  exact ClassifiedLabelBank.recoverable
    (B := anchoredJointClassifiedLabelBankOfConstantProfiles
      (G := G) anchor labels profile hAnchorPreserved hConst hDistinct)
    hNonempty hDisj hMeet

end

end PermGroupBoolean.Q2fpf
