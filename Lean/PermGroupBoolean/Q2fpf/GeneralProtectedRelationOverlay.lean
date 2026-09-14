import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Union of selected label sources. -/
def generalPacketSource {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) : Set (BoolSeq n) :=
  {A | ∃ α ∈ S, A ∈ α.source}

/-- Overlay payload value on a selected point; defaults to `0` outside the
packet source (the default branch is never used by `generalFinalMap`). -/
def generalOverlayLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if h : ∃ α ∈ S, A ∈ α.source then
    (Classical.choose h).label A
  else BoolSeq.zero

/-- The relation overlay compiler: selected packet points use label payload;
outside the packet, compile by `relationDirectFPF Z`. -/
def generalFinalMap {G : Subgroup (Equiv.Perm (Fin n))}
    (Z : Set (BoolSeq n)) (S : Finset (ActiveFPFLabel G)) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun A =>
    if hS : A ∈ generalPacketSource S then generalOverlayLabel S A
    else relationDirectFPF Z A

/-- Base readout of relation membership from a direct relation row.
Endpoint membership is read separately; non-endpoints are read from the
`0/complement` branch (`Y = 0` means inside). -/
def relationDirectReadout (Z : Set (BoolSeq n))
    (A Y : BoolSeq n) : Prop :=
  (A = BoolSeq.zero ∧ BoolSeq.zero ∈ Z) ∨
  (A = BoolSeq.one ∧ BoolSeq.one ∈ Z) ∨
  (A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one ∧ Y = BoolSeq.zero)

theorem relationDirectReadout_natural
    (Z : Set (BoolSeq n)) (σ : Equiv.Perm (Fin n)) (A Y : BoolSeq n) :
    relationDirectReadout Z A Y ↔
      relationDirectReadout Z (A.rightAct σ) (Y.rightAct σ) := by
  simp [relationDirectReadout, rightAct_eq_zero_iff, rightAct_eq_one_iff]

theorem relationDirectReadout_iff_mem
    (Z : Set (BoolSeq n)) (A : BoolSeq n) :
    A ∈ Z ↔ relationDirectReadout Z A (relationDirectFPF Z A) := by
  classical
  constructor
  · intro hA
    by_cases h0 : A = BoolSeq.zero
    · subst h0
      exact Or.inl ⟨rfl, hA⟩
    · by_cases h1 : A = BoolSeq.one
      · subst h1
        exact Or.inr (Or.inl ⟨rfl, hA⟩)
      · have hInt : A ∈ relationInterior Z := ⟨hA, h0, h1⟩
        exact Or.inr (Or.inr ⟨h0, h1, by simp [relationDirectFPF, hInt]⟩)
  · intro hRead
    rcases hRead with hZero | hOne | hMid
    · rcases hZero with ⟨hEq, hMem⟩
      simpa [hEq] using hMem
    · rcases hOne with ⟨hEq, hMem⟩
      simpa [hEq] using hMem
    · exact
        (mem_relationInterior_of_relationDirectFPF_eq_zero
          (R := Z) hMid.1 hMid.2.1 hMid.2.2).1

/-- Unrestricted label graph stabilizer (`⊤` ambient group). -/
def unrestrictedLabelGraphStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFPFLabel G) :
    Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn ⊤ (labelGraph α)

/-- Joint-meet recoverability with relation stabilizer and unrestricted label
graph stabilizers of selected labels. -/
def generalJointMeetRecovers
    (G : Subgroup (Equiv.Perm (Fin n)))
    (Z : Set (BoolSeq n))
    (S : Finset (ActiveFPFLabel G)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ∈ relationStabilizer Z →
    (∀ α ∈ S, σ ∈ unrestrictedLabelGraphStabilizer α) → σ ∈ G

/-- Data for the general protected-relation overlay: each selected packet is
allowed either inside or outside `Z`, with a constant per-label membership bit.
Row-level packet detection is done by a final-visible natural signature. -/
structure GeneralProtectedRelationOverlayData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  Z : Set (BoolSeq n)
  selected : Finset (ActiveFPFLabel G)
  selected_disjoint : sourcePairwiseDisjoint selected.toList
  membershipBit : ActiveFPFLabel G → Bool
  selected_membership :
    ∀ α ∈ selected, ∀ A ∈ α.source, (A ∈ Z ↔ membershipBit α = true)
  signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop
  signature_natural :
    ∀ α ∈ selected, ∀ σ A Y,
      signature α A Y ↔
        signature α (A.rightAct σ) (Y.rightAct σ)
  signature_decoder :
    ∀ α ∈ selected, ∀ A,
      signature α A (generalFinalMap Z selected A) ↔
        A ∈ α.source ∧ generalFinalMap Z selected A = α.label A
  final_isGMap : IsGMap G (generalFinalMap Z selected)

namespace GeneralProtectedRelationOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (d : GeneralProtectedRelationOverlayData (n := n) G)

def packetReadout (A : BoolSeq n) : Prop :=
  ∃ α ∈ d.selected,
    d.signature α A (generalFinalMap d.Z d.selected A) ∧
      d.membershipBit α = true

/-- Relation readout on final rows: first peel selected packets via signatures,
then use base direct-compiler readout outside the packet source. -/
def generalRelationReadout (A : BoolSeq n) : Prop :=
  d.packetReadout A ∨
    (A ∉ generalPacketSource d.selected ∧
      relationDirectReadout d.Z A (generalFinalMap d.Z d.selected A))

theorem selected_source_mem_of_mem
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    A ∈ generalPacketSource d.selected :=
  ⟨α, hα, hA⟩

theorem generalOverlayLabel_on_label
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    generalOverlayLabel d.selected A = α.label A := by
  classical
  rw [generalOverlayLabel]
  split
  · next h =>
      have hc := Classical.choose_spec h
      have heq : Classical.choose h = α := by
        by_contra hne
        have hd := d.selected_disjoint
          (Classical.choose h) (by simpa using hc.1)
          α (by simpa using hα) hne
        exact Set.disjoint_left.mp hd hc.2 hA
      simp [heq]
  · next h => exact (h ⟨α, hα, hA⟩).elim

theorem generalFinalMap_on_label
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    generalFinalMap d.Z d.selected A = α.label A := by
  simp [generalFinalMap, d.selected_source_mem_of_mem hα hA,
    d.generalOverlayLabel_on_label hα hA]

theorem generalFinalMap_off_packet
    {A : BoolSeq n} (hA : A ∉ generalPacketSource d.selected) :
    generalFinalMap d.Z d.selected A = relationDirectFPF d.Z A := by
  simp [generalFinalMap, hA]

theorem source_mem_rightAct_of_sym
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    {A : BoolSeq n} (hA : A ∈ α.source) :
    A.rightAct σ ∈ α.source := by
  have hrow := d.generalFinalMap_on_label hα hA
  have hTag :
      d.signature α A (generalFinalMap d.Z d.selected A) :=
    (d.signature_decoder α hα A).2 ⟨hA, hrow⟩
  have hTag' :=
    (d.signature_natural α hα σ A
      (generalFinalMap d.Z d.selected A)).1 hTag
  have hTag'' :
      d.signature α (A.rightAct σ)
        (generalFinalMap d.Z d.selected (A.rightAct σ)) := by
    simpa [hσ A] using hTag'
  exact ((d.signature_decoder α hα (A.rightAct σ)).1 hTag'').1

theorem packetSource_mem_rightAct_of_sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    {A : BoolSeq n} (hA : A ∈ generalPacketSource d.selected) :
    A.rightAct σ ∈ generalPacketSource d.selected := by
  rcases hA with ⟨α, hα, hSource⟩
  exact ⟨α, hα, d.source_mem_rightAct_of_sym hα hσ hSource⟩

theorem packetSource_mem_iff_rightAct_of_sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    (A : BoolSeq n) :
    A ∈ generalPacketSource d.selected ↔
      A.rightAct σ ∈ generalPacketSource d.selected := by
  constructor
  · exact d.packetSource_mem_rightAct_of_sym hσ
  · intro hAσ
    have hσinv : σ⁻¹ ∈ Sym (generalFinalMap d.Z d.selected) :=
      (Sym (generalFinalMap d.Z d.selected)).inv_mem hσ
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ generalPacketSource d.selected :=
      d.packetSource_mem_rightAct_of_sym hσinv hAσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem mem_Z_iff_packetReadout_of_mem_packet
    {A : BoolSeq n} (hA : A ∈ generalPacketSource d.selected) :
    A ∈ d.Z ↔ d.packetReadout A := by
  constructor
  · intro hAZ
    rcases hA with ⟨α, hα, hSource⟩
    have hrow := d.generalFinalMap_on_label hα hSource
    have hTag :
        d.signature α A (generalFinalMap d.Z d.selected A) :=
      (d.signature_decoder α hα A).2 ⟨hSource, hrow⟩
    have hBit : d.membershipBit α = true :=
      (d.selected_membership α hα A hSource).1 hAZ
    exact ⟨α, hα, hTag, hBit⟩
  · rintro ⟨α, hα, hTag, hBit⟩
    have hDecode := (d.signature_decoder α hα A).1 hTag
    exact (d.selected_membership α hα A hDecode.1).2 hBit

theorem packetReadout_rightAct_of_sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    {A : BoolSeq n} (hA : d.packetReadout A) :
    d.packetReadout (A.rightAct σ) := by
  rcases hA with ⟨α, hα, hTag, hBit⟩
  have hTag' :=
    (d.signature_natural α hα σ A
      (generalFinalMap d.Z d.selected A)).1 hTag
  have hTag'' :
      d.signature α (A.rightAct σ)
        (generalFinalMap d.Z d.selected (A.rightAct σ)) := by
    simpa [hσ A] using hTag'
  exact ⟨α, hα, hTag'', hBit⟩

theorem packetReadout_natural
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    (A : BoolSeq n) :
    d.packetReadout A ↔ d.packetReadout (A.rightAct σ) := by
  constructor
  · exact d.packetReadout_rightAct_of_sym hσ
  · intro hAσ
    have hσinv : σ⁻¹ ∈ Sym (generalFinalMap d.Z d.selected) :=
      (Sym (generalFinalMap d.Z d.selected)).inv_mem hσ
    have hBack :
        d.packetReadout ((A.rightAct σ).rightAct σ⁻¹) :=
      d.packetReadout_rightAct_of_sym hσinv hAσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem general_relation_readout (A : BoolSeq n) :
    A ∈ d.Z ↔ d.generalRelationReadout A := by
  by_cases hPacket : A ∈ generalPacketSource d.selected
  · constructor
    · intro hAZ
      exact Or.inl ((d.mem_Z_iff_packetReadout_of_mem_packet hPacket).1 hAZ)
    · intro hRead
      rcases hRead with hPacketRead | hOutside
      · exact (d.mem_Z_iff_packetReadout_of_mem_packet hPacket).2 hPacketRead
      · exact False.elim (hOutside.1 hPacket)
  · constructor
    · intro hAZ
      have hBase :
          relationDirectReadout d.Z A (generalFinalMap d.Z d.selected A) := by
        rw [d.generalFinalMap_off_packet hPacket]
        exact (relationDirectReadout_iff_mem (Z := d.Z) A).1 hAZ
      exact Or.inr ⟨hPacket, hBase⟩
    · intro hRead
      rcases hRead with hPacketRead | hOutside
      · rcases hPacketRead with ⟨α, hα, hTag, _hBit⟩
        have hMem : A ∈ generalPacketSource d.selected :=
          ⟨α, hα, ((d.signature_decoder α hα A).1 hTag).1⟩
        exact (hPacket hMem).elim
      · have hBase := hOutside.2
        rw [d.generalFinalMap_off_packet hPacket] at hBase
        exact (relationDirectReadout_iff_mem (Z := d.Z) A).2 hBase

theorem generalRelationReadout_natural
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (generalFinalMap d.Z d.selected))
    (A : BoolSeq n) :
    d.generalRelationReadout A ↔ d.generalRelationReadout (A.rightAct σ) := by
  by_cases hPacket : A ∈ generalPacketSource d.selected
  · have hPacketσ : A.rightAct σ ∈ generalPacketSource d.selected :=
      d.packetSource_mem_rightAct_of_sym hσ hPacket
    simpa [generalRelationReadout, hPacket, hPacketσ] using
      (d.packetReadout_natural hσ A)
  · have hPacketσ : A.rightAct σ ∉ generalPacketSource d.selected := by
      intro hMem
      exact hPacket ((d.packetSource_mem_iff_rightAct_of_sym hσ A).2 hMem)
    have hPacketReadout :
        ¬ d.packetReadout A := by
      intro hRead
      rcases hRead with ⟨α, hα, hTag, _hBit⟩
      exact hPacket ⟨α, hα, ((d.signature_decoder α hα A).1 hTag).1⟩
    have hPacketReadoutσ :
        ¬ d.packetReadout (A.rightAct σ) := by
      intro hRead
      rcases hRead with ⟨α, hα, hTag, _hBit⟩
      exact hPacketσ ⟨α, hα,
        ((d.signature_decoder α hα (A.rightAct σ)).1 hTag).1⟩
    have hBaseNat :
        relationDirectReadout d.Z A (generalFinalMap d.Z d.selected A) ↔
          relationDirectReadout d.Z (A.rightAct σ)
            (generalFinalMap d.Z d.selected (A.rightAct σ)) := by
      have hNat :=
        relationDirectReadout_natural (Z := d.Z) σ A
          (generalFinalMap d.Z d.selected A)
      simpa [hσ A] using hNat
    constructor
    · intro hRead
      rcases hRead with hReadPacket | hOutside
      · exact (hPacketReadout hReadPacket).elim
      · exact Or.inr ⟨hPacketσ, (hBaseNat.1 hOutside.2)⟩
    · intro hRead
      rcases hRead with hReadPacket | hOutside
      · exact (hPacketReadoutσ hReadPacket).elim
      · exact Or.inr ⟨hPacket, (hBaseNat.2 hOutside.2)⟩

theorem sym_le_relationStabilizer :
    Sym (generalFinalMap d.Z d.selected) ≤ relationStabilizer d.Z := by
  intro σ hσ A
  rw [d.general_relation_readout A, d.general_relation_readout (A.rightAct σ)]
  exact d.generalRelationReadout_natural hσ A

theorem sym_le_unrestrictedLabelGraphStabilizer
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected) :
    Sym (generalFinalMap d.Z d.selected) ≤
      unrestrictedLabelGraphStabilizer α := by
  intro σ hσ
  have preserve (τ : Equiv.Perm (Fin n))
      (hτ : τ ∈ Sym (generalFinalMap d.Z d.selected)) :
      preservesPairwise (labelGraph α) τ := by
    intro p hp
    have hrow := d.generalFinalMap_on_label hα hp.1
    have hTag :
        d.signature α p.1 (generalFinalMap d.Z d.selected p.1) :=
      (d.signature_decoder α hα p.1).2 ⟨hp.1, hrow⟩
    have hTag' :=
      (d.signature_natural α hα τ p.1
        (generalFinalMap d.Z d.selected p.1)).1 hTag
    have hDecoded :
        p.1.rightAct τ ∈ α.source ∧
          generalFinalMap d.Z d.selected (p.1.rightAct τ) =
            α.label (p.1.rightAct τ) := by
      apply (d.signature_decoder α hα (p.1.rightAct τ)).1
      simpa [hτ p.1] using hTag'
    exact ⟨hDecoded.1, by
      rw [hp.2, ← hrow, ← hτ p.1]
      exact hDecoded.2⟩
  refine ⟨by simp, preserve σ hσ, ?_⟩
  simpa using preserve σ⁻¹ ((Sym (generalFinalMap d.Z d.selected)).inv_mem hσ)

theorem sym_le_G
    (hMeet : generalJointMeetRecovers G d.Z d.selected) :
    Sym (generalFinalMap d.Z d.selected) ≤ G := by
  intro σ hσ
  apply hMeet σ (d.sym_le_relationStabilizer hσ)
  intro α hα
  exact d.sym_le_unrestrictedLabelGraphStabilizer hα hσ

theorem exact_symmetry
    (hMeet : generalJointMeetRecovers G d.Z d.selected) :
    Sym (generalFinalMap d.Z d.selected) = G := by
  exact le_antisymm (d.sym_le_G hMeet) (IsGMap.le_Sym d.final_isGMap)

theorem fpf [NeZero n] :
    FixedPointFree (generalFinalMap d.Z d.selected) := by
  intro A
  by_cases hS : A ∈ generalPacketSource d.selected
  · obtain ⟨α, hα, hA⟩ := hS
    rw [d.generalFinalMap_on_label hα hA]
    exact α.fpf A hA
  · rw [d.generalFinalMap_off_packet hS]
    exact relationDirectFPF_fixedPointFree d.Z A

theorem fpf_representable [NeZero n]
    (hMeet : generalJointMeetRecovers G d.Z d.selected) :
    FPFRepresentable G :=
  ⟨generalFinalMap d.Z d.selected, d.exact_symmetry hMeet, d.fpf⟩

end GeneralProtectedRelationOverlayData

end
