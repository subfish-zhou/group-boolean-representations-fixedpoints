import PermGroupBoolean.Q2fpf.PairProfileSeparatedPrefixOverlay
import PermGroupBoolean.Q2fpf.PrefixXorActiveOverlay
import PermGroupBoolean.Q2fpf.Bridge2Helpers
import PermGroupBoolean.Q2fpf.XorOffsetVennClassifier
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Ground-orbit indexed 4-cell profile of an ordered Boolean pair. -/
abbrev GroundOrbitPairProfile (n : ℕ) :=
  Fin n → OrderedEdgeVennCounts

/-- For each coordinate index, count the four `(A,Y)` Venn cells inside its
ground `G`-orbit block. -/
def groundOrbitPairProfile
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A Y : BoolSeq n) : GroundOrbitPairProfile n :=
  xorOffsetVennClassifier G (A, Y)

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
  intro z w h
  funext i
  have := congrFun h (σ.symm i)
  simpa using this

theorem groundOrbitPairProfile_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A Y : BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) :
    groundOrbitPairProfile G (A.rightAct σ) (Y.rightAct σ) =
      groundOrbitPairProfile G A Y := by
  simpa [groundOrbitPairProfile, pairRightAct] using
    xorOffsetVennClassifier_pairRightAct_invariant
      (G := G) (p := (A, Y)) (σ := σ) hσU

namespace ActiveFPFLabel

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The ground-orbit-indexed ordered pair profile realized by any source point
of an active label. -/
noncomputable def canonicalGroundOrbitPairProfile
    (α : ActiveFPFLabel G) : GroundOrbitPairProfile n :=
  groundOrbitPairProfile G α.witness (α.label α.witness)

theorem canonicalGroundOrbitPairProfile_eq_of_mem_source
    (α : ActiveFPFLabel G)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    groundOrbitPairProfile G A (α.label A) = α.canonicalGroundOrbitPairProfile := by
  obtain ⟨σ, hσEq⟩ :=
    α.source_transitive α.witness α.witness_mem_source A hA
  rw [hσEq, α.equivariant σ σ.property α.witness α.witness_mem_source]
  exact groundOrbitPairProfile_pairRightAct_invariant
    (G := G) (A := α.witness) (Y := α.label α.witness)
    (hσU := le_outsideStab G σ.property)

end ActiveFPFLabel

private theorem canonicalStrictPrefixRelation_mem_fullyFixed
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    A ∈ fullyFixed G := by
  let B := canonicalOrderedPointOrbitBlocks (G := G)
  have hA' : A ∈ B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hA
  rcases hA' with ⟨k, hk1, hkLt, rfl⟩
  intro σ hσ
  have hσRelCanon : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) := by
    have hσU : σ ∈ outsideStab G := le_outsideStab G hσ
    simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hσU
  have hσRel : σ ∈ relationStabilizer B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hσRelCanon
  simpa [B] using
    B.prefixRow_rightAct_eq_self_of_mem_relationStabilizer hσRel hk1 hkLt

private theorem canonicalStrictPrefixRelation_mem_relationInterior
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    A ∈ relationInterior (canonicalStrictPrefixRelation G) := by
  let B := canonicalOrderedPointOrbitBlocks (G := G)
  have hA' : A ∈ B.strictPrefixRelation := by
    simpa [B, canonicalStrictPrefixRelation] using hA
  rcases hA' with ⟨k, hk1, hkLt, rfl⟩
  have hkPos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
  refine ⟨by simpa [B, canonicalStrictPrefixRelation], ?_, ?_⟩
  · intro hZero
    have hCard :=
      B.prefixRow_card_lt_card (k := 0) (l := k) (Nat.le_of_lt hkLt) hkPos
    rw [B.prefixRow_zero_eq_zero, hZero, BoolSeq.lambda_zero,
      Finset.card_empty] at hCard
    exact Nat.lt_irrefl _ hCard
  · intro hOne
    have hCard :=
      B.prefixRow_card_lt_card (k := k) (l := B.blockCount) le_rfl hkLt
    rw [B.prefixRow_blockCount_eq_one, hOne, BoolSeq.lambda_one,
      Finset.card_univ] at hCard
    exact Nat.lt_irrefl _ hCard

private theorem relationDirectFPF_eq_zero_of_mem_canonicalStrictPrefixRelation
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∈ canonicalStrictPrefixRelation G) :
    relationDirectFPF (canonicalStrictPrefixRelation G) A = BoolSeq.zero := by
  have hInt :
      A ∈ relationInterior (canonicalStrictPrefixRelation G) :=
    canonicalStrictPrefixRelation_mem_relationInterior hA
  simp [relationDirectFPF, hInt]

private theorem relationDirectFPF_eq_complement_of_not_mem_canonicalStrictPrefixRelation
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A : BoolSeq n}
    (hA : A ∉ canonicalStrictPrefixRelation G) :
    relationDirectFPF (canonicalStrictPrefixRelation G) A = A.complement := by
  have hInt : A ∉ relationInterior (canonicalStrictPrefixRelation G) := by
    intro hInt
    exact hA hInt.1
  by_cases hZero : A = BoolSeq.zero
  · subst hZero
    have hNotInt :
        (BoolSeq.zero : BoolSeq n) ∉
          relationInterior (canonicalStrictPrefixRelation G) := by
      intro h
      exact h.2.1 rfl
    simp [relationDirectFPF, hNotInt]
  · simp [relationDirectFPF, hInt, hZero]

/-- Automatic local input for the two-stage ground-orbit profile prefix
overlay compiler.  Only geometric/profile separation assumptions remain
explicit. -/
structure GroundOrbitProfilePrefixOverlayData
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  mask : selection.Mask
  relocated_sources_disjoint :
    selection.RelocatedSourcesPairwiseDisjoint mask
  relocated_noncomplement :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ A ∈ α.source, α.label A ≠ A.complement
  relocated_profiles_distinct :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ β ∈ selection.relocatedSelection mask,
        α ≠ β →
          α.canonicalGroundOrbitPairProfile ≠
            β.canonicalGroundOrbitPairProfile

namespace GroundOrbitProfilePrefixOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

/-- The relocated active family compiled from the finite selected data. -/
abbrev relocatedSelection
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.relocatedSelection d.mask

/-- The final map produced by the two-stage ground-orbit profile overlay. -/
abbrev compiledMap
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    BoolSeq n → BoolSeq n :=
  generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection

private theorem selected_disjoint
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    sourcePairwiseDisjoint d.relocatedSelection.toList :=
  d.selection.relocatedSelection_sourcePairwiseDisjoint
    d.mask d.relocated_sources_disjoint

private theorem compiledMap_on_label
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    d.compiledMap A = α.label A := by
  have hPacket : A ∈ generalPacketSource d.relocatedSelection := ⟨α, hα, hA⟩
  simp [compiledMap, generalFinalMap, hPacket]
  rw [generalOverlayLabel]
  split
  · next h =>
      have hc := Classical.choose_spec h
      have heq : Classical.choose h = α := by
        by_contra hne
        have hd :=
          d.selected_disjoint (Classical.choose h) (by simpa using hc.1)
            α (by simpa using hα) hne
        exact Set.disjoint_left.mp hd hc.2 hA
      simp [heq]
  · next h => exact (h ⟨α, hα, hA⟩).elim

private theorem compiledMap_off_packet
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {A : BoolSeq n}
    (hA : A ∉ generalPacketSource d.relocatedSelection) :
    d.compiledMap A =
      relationDirectFPF (canonicalStrictPrefixRelation G) A := by
  simp [compiledMap, generalFinalMap, hA]

private theorem source_not_mem_canonicalStrictPrefixRelation
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (_hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    A ∉ canonicalStrictPrefixRelation G := by
  intro hPrefix
  exact α.source_outside hA
    (canonicalStrictPrefixRelation_mem_fullyFixed hPrefix)

/-- Stage-1 packet readout predicate from final output only. -/
def packetReadout
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    (A : BoolSeq n) : Prop :=
  d.compiledMap A ≠ BoolSeq.zero ∧ d.compiledMap A ≠ A.complement

/-- Stage-1 decoder: packet union is exactly the rows whose final output is
neither `0` nor the input complement. -/
theorem packetReadout_iff_mem_packetSource
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    (A : BoolSeq n) :
    d.packetReadout A ↔ A ∈ generalPacketSource d.relocatedSelection := by
  constructor
  · intro hRead
    have hRead' := hRead
    unfold packetReadout at hRead'
    by_contra hPacket
    rw [compiledMap_off_packet d hPacket] at hRead'
    by_cases hPrefix : A ∈ canonicalStrictPrefixRelation G
    · rw [relationDirectFPF_eq_zero_of_mem_canonicalStrictPrefixRelation hPrefix] at hRead'
      exact hRead'.1 rfl
    · rw [relationDirectFPF_eq_complement_of_not_mem_canonicalStrictPrefixRelation hPrefix] at hRead'
      exact hRead'.2 rfl
  · rintro ⟨α, hα, hA⟩
    have hMap : d.compiledMap A = α.label A :=
      d.compiledMap_on_label hα hA
    refine ⟨?_, ?_⟩
    · have hOutside := activeFPFLabel_target_outside α hA
      intro hZero
      have hBase : α.label A = BoolSeq.zero := by
        simpa [hMap] using hZero
      exact hOutside (hBase ▸ zero_in_fullyFixed G)
    · intro hComp
      have hBase : α.label A = A.complement := by
        simpa [hMap] using hComp
      exact d.relocated_noncomplement α hα A hA hBase

/-- Stage-1 decoder for canonical strict-prefix relation via final rows. -/
theorem canonicalStrictPrefixRelation_readout
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    (A : BoolSeq n) :
    A ∈ canonicalStrictPrefixRelation G ↔
      d.compiledMap A = BoolSeq.zero ∧
        d.compiledMap A ≠ A.complement := by
  constructor
  · intro hPrefix
    have hNotPacket : A ∉ generalPacketSource d.relocatedSelection := by
      intro hPacket
      rcases hPacket with ⟨α, hα, hA⟩
      exact d.source_not_mem_canonicalStrictPrefixRelation hα hA hPrefix
    have hZero : d.compiledMap A = BoolSeq.zero := by
      rw [d.compiledMap_off_packet hNotPacket]
      exact relationDirectFPF_eq_zero_of_mem_canonicalStrictPrefixRelation hPrefix
    have hNotComp : d.compiledMap A ≠ A.complement := by
      intro hComp
      have hCompZero : A.complement = BoolSeq.zero := by
        exact hComp.symm.trans hZero
      have hAOne : A = BoolSeq.one := (complement_eq_zero_iff A).1 hCompZero
      exact (canonicalStrictPrefixRelation_mem_relationInterior hPrefix).2.2 hAOne
    exact ⟨hZero, hNotComp⟩
  · rintro ⟨hZero, hNotComp⟩
    by_contra hNotPrefix
    have hNotPacket : A ∉ generalPacketSource d.relocatedSelection := by
      intro hPacket
      have hPacketRead := (d.packetReadout_iff_mem_packetSource A).2 hPacket
      exact hPacketRead.1 hZero
    have hComp : d.compiledMap A = A.complement := by
      rw [d.compiledMap_off_packet hNotPacket]
      exact relationDirectFPF_eq_complement_of_not_mem_canonicalStrictPrefixRelation hNotPrefix
    exact hNotComp hComp

private theorem readout_rightAct_natural
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap)
    (A : BoolSeq n) :
    (d.compiledMap A = BoolSeq.zero ∧
      d.compiledMap A ≠ A.complement) ↔
    (d.compiledMap (A.rightAct σ) = BoolSeq.zero ∧
      d.compiledMap (A.rightAct σ) ≠ (A.rightAct σ).complement) := by
  have hZero :
      d.compiledMap (A.rightAct σ) = BoolSeq.zero ↔
        d.compiledMap A = BoolSeq.zero := by
    simpa [hσ A] using (rightAct_eq_zero_iff (d.compiledMap A) σ)
  have hComp :
      d.compiledMap (A.rightAct σ) = (A.rightAct σ).complement ↔
        d.compiledMap A = A.complement := by
    constructor
    · intro hEq
      have hAct :
          (d.compiledMap A).rightAct σ = (A.complement).rightAct σ := by
        calc
          (d.compiledMap A).rightAct σ = d.compiledMap (A.rightAct σ) := (hσ A).symm
          _ = (A.rightAct σ).complement := hEq
          _ = (A.complement).rightAct σ := (complement_rightAct A σ).symm
      exact rightAct_injective σ hAct
    · intro hEq
      calc
        d.compiledMap (A.rightAct σ) = (d.compiledMap A).rightAct σ := hσ A
        _ = (A.complement).rightAct σ := by simpa [hEq]
        _ = (A.rightAct σ).complement := complement_rightAct A σ
  constructor
  · rintro ⟨hA0, hAComp⟩
    refine ⟨hZero.2 hA0, ?_⟩
    intro hAσComp
    exact hAComp (hComp.1 hAσComp)
  · rintro ⟨hAσ0, hAσComp⟩
    refine ⟨hZero.1 hAσ0, ?_⟩
    intro hAComp
    exact hAσComp (hComp.2 hAComp)

/-- Stage-1 output relation invariance. -/
theorem sym_le_relationStabilizer
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    Sym d.compiledMap ≤ relationStabilizer (canonicalStrictPrefixRelation G) := by
  intro σ hσ A
  rw [d.canonicalStrictPrefixRelation_readout A,
    d.canonicalStrictPrefixRelation_readout (A.rightAct σ)]
  exact d.readout_rightAct_natural hσ A

/-- Stage-1 conclusion: every symmetry of the compiled map preserves ground
`G`-orbits. -/
theorem sym_le_outsideStab
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    Sym d.compiledMap ≤ outsideStab G := by
  intro σ hσ
  have hRel : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) :=
    d.sym_le_relationStabilizer hσ
  simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hRel

private theorem finalMap_isGMap
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    IsGMap G d.compiledMap := by
  intro σ hσ A
  by_cases hPacket : A ∈ generalPacketSource d.relocatedSelection
  · obtain ⟨α, hα, hA⟩ := hPacket
    have hAσ : A.rightAct σ ∈ α.source :=
      α.source_invariant A hA σ hσ
    rw [d.compiledMap_on_label hα hAσ, d.compiledMap_on_label hα hA]
    exact α.equivariant σ hσ A hA
  · have hPacketσ : A.rightAct σ ∉ generalPacketSource d.relocatedSelection := by
      intro hPacketσ
      rcases hPacketσ with ⟨α, hα, hAσ⟩
      have hBack :
          A ∈ α.source := by
        have hMoved :=
          α.source_invariant (A.rightAct σ) hAσ σ⁻¹ (G.inv_mem hσ)
        simpa [← BoolSeq.rightAct_mul] using hMoved
      exact hPacket ⟨α, hα, hBack⟩
    rw [d.compiledMap_off_packet hPacketσ, d.compiledMap_off_packet hPacket]
    have hσRel : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) := by
      have hσU : σ ∈ outsideStab G := le_outsideStab G hσ
      simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hσU
    exact (relationStabilizer_le_Sym_relationDirectFPF
      (canonicalStrictPrefixRelation G) hσRel) A

/-- Stage-2 canonical decoder inside the packet union: once packet membership
is known, ground-orbit profile equality recovers the exact selected label. -/
theorem profile_decoder_of_mem_packet
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection)
    {A : BoolSeq n}
    (hPacket : A ∈ generalPacketSource d.relocatedSelection) :
    groundOrbitPairProfile G A (d.compiledMap A) =
        α.canonicalGroundOrbitPairProfile ↔
      A ∈ α.source ∧ d.compiledMap A = α.label A := by
  constructor
  · intro hProf
    rcases hPacket with ⟨β, hβ, hAβ⟩
    have hMapβ : d.compiledMap A = β.label A :=
      d.compiledMap_on_label hβ hAβ
    have hβProf :
        β.canonicalGroundOrbitPairProfile =
          α.canonicalGroundOrbitPairProfile := by
      calc
        β.canonicalGroundOrbitPairProfile =
            groundOrbitPairProfile G A (β.label A) := by
              symm
              exact β.canonicalGroundOrbitPairProfile_eq_of_mem_source hAβ
        _ = groundOrbitPairProfile G A (d.compiledMap A) := by
              simpa [hMapβ]
        _ = α.canonicalGroundOrbitPairProfile := hProf
    by_cases hβα : β = α
    · subst hβα
      exact ⟨hAβ, hMapβ⟩
    · exact False.elim (d.relocated_profiles_distinct β hβ α hα hβα hβProf)
  · rintro ⟨hA, hMap⟩
    rw [hMap]
    exact α.canonicalGroundOrbitPairProfile_eq_of_mem_source hA

/-- Stage-2 graph recovery: each relocated selected label graph is fixed by
every compiled-map symmetry once Stage-1 gives `σ ∈ outsideStab G`. -/
theorem sym_le_unrestrictedLabelGraphStabilizer
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G)
    {α : ActiveFPFLabel G} (hα : α ∈ d.relocatedSelection) :
    Sym d.compiledMap ≤ unrestrictedLabelGraphStabilizer α := by
  intro σ hσ
  have hσU : σ ∈ outsideStab G := d.sym_le_outsideStab hσ
  have preserve (τ : Equiv.Perm (Fin n))
      (hτ : τ ∈ Sym d.compiledMap)
      (hτU : τ ∈ outsideStab G) :
      preservesPairwise (labelGraph α) τ := by
    intro p hp
    have hRow : d.compiledMap p.1 = α.label p.1 :=
      d.compiledMap_on_label hα hp.1
    have hMapτ :
        d.compiledMap (p.1.rightAct τ) = (α.label p.1).rightAct τ := by
      simpa [hRow] using hτ p.1
    have hNotZero :
        d.compiledMap (p.1.rightAct τ) ≠ BoolSeq.zero := by
      intro hZero
      have hBase : α.label p.1 = BoolSeq.zero := by
        exact (rightAct_eq_zero_iff (α.label p.1) τ).1 (hMapτ.symm.trans hZero)
      exact (activeFPFLabel_target_outside α hp.1) (hBase ▸ zero_in_fullyFixed G)
    have hNotComp :
        d.compiledMap (p.1.rightAct τ) ≠ (p.1.rightAct τ).complement := by
      intro hComp
      have hAct :
          (α.label p.1).rightAct τ = (p.1.complement).rightAct τ := by
        calc
          (α.label p.1).rightAct τ = d.compiledMap (p.1.rightAct τ) := hMapτ.symm
          _ = (p.1.rightAct τ).complement := hComp
          _ = (p.1.complement).rightAct τ := (complement_rightAct p.1 τ).symm
      have hBase : α.label p.1 = p.1.complement :=
        rightAct_injective τ hAct
      exact d.relocated_noncomplement α hα p.1 hp.1 hBase
    have hPacketτ :
        p.1.rightAct τ ∈ generalPacketSource d.relocatedSelection :=
      (d.packetReadout_iff_mem_packetSource (p.1.rightAct τ)).1
        ⟨hNotZero, hNotComp⟩
    have hProfτ :
        groundOrbitPairProfile G (p.1.rightAct τ)
          (d.compiledMap (p.1.rightAct τ)) =
            α.canonicalGroundOrbitPairProfile := by
      calc
        groundOrbitPairProfile G (p.1.rightAct τ)
            (d.compiledMap (p.1.rightAct τ)) =
          groundOrbitPairProfile G (p.1.rightAct τ)
            ((d.compiledMap p.1).rightAct τ) := by
              simpa [hτ p.1]
        _ = groundOrbitPairProfile G p.1 (d.compiledMap p.1) :=
              groundOrbitPairProfile_pairRightAct_invariant
                (G := G) (A := p.1) (Y := d.compiledMap p.1) hτU
        _ = α.canonicalGroundOrbitPairProfile := by
              simpa [hRow] using
                α.canonicalGroundOrbitPairProfile_eq_of_mem_source hp.1
    have hDecoded :=
      (d.profile_decoder_of_mem_packet hα hPacketτ).1 hProfτ
    exact ⟨hDecoded.1, by
      rw [hp.2, ← hRow, ← hτ p.1]
      exact hDecoded.2⟩
  refine ⟨by simp, preserve σ hσ hσU, ?_⟩
  exact preserve σ⁻¹
    ((Sym d.compiledMap).inv_mem hσ)
    ((outsideStab G).inv_mem hσU)

/-- Stage-2 completion: graph recovery plus finite relocated named-meet witness
forces every symmetry into `G`. -/
theorem sym_le_G
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    Sym d.compiledMap ≤ G := by
  intro σ hσ
  have hσRel : σ ∈ relationStabilizer (canonicalStrictPrefixRelation G) := by
    simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using
      d.sym_le_outsideStab hσ
  have hMeet :
      generalJointMeetRecovers G (canonicalStrictPrefixRelation G)
        d.relocatedSelection :=
    d.selection.generalJointMeetRecovers_relocatedSelection d.mask
  apply hMeet σ hσRel
  intro α hα
  exact d.sym_le_unrestrictedLabelGraphStabilizer hα hσ

theorem compiledMap_isGMap
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    IsGMap G d.compiledMap :=
  d.finalMap_isGMap

theorem exact_symmetry
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    Sym d.compiledMap = G := by
  exact le_antisymm d.sym_le_G (IsGMap.le_Sym d.compiledMap_isGMap)

theorem fpf
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    FixedPointFree d.compiledMap := by
  intro A
  by_cases hPacket : A ∈ generalPacketSource d.relocatedSelection
  · obtain ⟨α, hα, hA⟩ := hPacket
    rw [d.compiledMap_on_label hα hA]
    exact α.fpf A hA
  · rw [d.compiledMap_off_packet hPacket]
    exact relationDirectFPF_fixedPointFree
      (canonicalStrictPrefixRelation G) A

theorem fpf_representable
    (d : GroundOrbitProfilePrefixOverlayData (n := n) G) :
    FPFRepresentable G :=
  ⟨d.compiledMap, d.exact_symmetry, d.fpf⟩

end GroundOrbitProfilePrefixOverlayData

end

end PermGroupBoolean.Q2fpf
