import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

def packetSource {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) : Set (BoolSeq n) :=
  {A | ∃ α ∈ S, A ∈ α.source}

def overlayLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (S : Finset (ActiveFPFLabel G)) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if h : ∃ α ∈ S, A ∈ α.source then
    (Classical.choose h).label A
  else BoolSeq.zero

/-- The canonical relation compiler, changed only on the selected packet. -/
def finalMap {G : Subgroup (Equiv.Perm (Fin n))}
    (Z : Set (BoolSeq n)) (S : Finset (ActiveFPFLabel G)) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun A =>
    if hS : A ∈ packetSource S then overlayLabel S A
    else relationDirectFPF Z A

/-- Ambient-natural rank seal for residual relation rows. -/
def relationSeal (A Y : BoolSeq n) : Prop :=
  A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one ∧
    Y.lambda.card ≠ n - A.lambda.card

theorem lambda_card_rightAct (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ).lambda.card = A.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

theorem lambda_card_complement (A : BoolSeq n) :
    A.complement.lambda.card = n - A.lambda.card := by
  rw [BoolSeq.lambda_complement]
  simpa using Finset.card_compl A.lambda

theorem lambda_card_eq_zero_iff (A : BoolSeq n) :
    A.lambda.card = 0 ↔ A = BoolSeq.zero := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    funext i
    have hi : i ∉ A.lambda := by simp [h]
    simpa [BoolSeq.mem_lambda] using hi
  · rintro rfl
    exact BoolSeq.lambda_zero

theorem complement_rank_ne_zero_of_ne_one
    {A : BoolSeq n} (hA : A ≠ BoolSeq.one) :
    n - A.lambda.card ≠ 0 := by
  rw [← lambda_card_complement]
  intro h
  have hc : A.complement = BoolSeq.zero :=
    (lambda_card_eq_zero_iff A.complement).1 h
  exact hA ((complement_eq_zero_iff A).1 hc)

/-- `relationSeal` is natural for every ambient ground permutation, independently
of any compiled map or symmetry hypothesis. -/
theorem relationSeal_natural (σ : Equiv.Perm (Fin n)) (A Y : BoolSeq n) :
    relationSeal A Y ↔ relationSeal (A.rightAct σ) (Y.rightAct σ) := by
  simp [relationSeal, rightAct_eq_zero_iff, rightAct_eq_one_iff,
    lambda_card_rightAct]

/-- Conditional inputs for the protected overlay. The signature is an
intrinsic predicate on an ambient pair. Its naturality is unconditional;
`signature_decoder` is only a rowwise separation statement on the concrete
final graph. No symmetry containment or exactness is stored here. -/
structure ProtectedRelationSealOverlayData
    (G : Subgroup (Equiv.Perm (Fin n))) where
  Z : Set (BoolSeq n)
  selected : Finset (ActiveFPFLabel G)
  selected_disjoint : sourcePairwiseDisjoint selected.toList
  selected_interior : packetSource selected ⊆ relationInterior Z
  relation_stabilizer_le_outside :
    relationStabilizer Z ≤ outsideStab G
  target_rank_separator :
    ∀ α ∈ selected, ∀ A ∈ α.source,
      (α.label A).lambda.card ≠ n - A.lambda.card
  signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop
  signature_natural :
    ∀ α ∈ selected, ∀ σ A Y,
      signature α A Y ↔
        signature α (A.rightAct σ) (Y.rightAct σ)
  signature_decoder :
    ∀ α ∈ selected, ∀ A,
      signature α A (finalMap Z selected A) ↔
        A ∈ α.source ∧ finalMap Z selected A = α.label A
  final_isGMap : IsGMap G (finalMap Z selected)

namespace ProtectedRelationSealOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (d : ProtectedRelationSealOverlayData (n := n) G)

theorem selected_source_mem_of_mem
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    A ∈ packetSource d.selected :=
  ⟨α, hα, hA⟩

theorem overlayLabel_on_label
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    overlayLabel d.selected A = α.label A := by
  classical
  rw [overlayLabel]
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

theorem finalMap_on_label
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    finalMap d.Z d.selected A = α.label A := by
  simp [finalMap, d.selected_source_mem_of_mem hα hA,
    d.overlayLabel_on_label hα hA]

theorem finalMap_off_packet
    {A : BoolSeq n} (hA : A ∉ packetSource d.selected) :
    finalMap d.Z d.selected A = relationDirectFPF d.Z A := by
  simp [finalMap, hA]

/-- The rank seal decodes exactly the endpoint-pruned relation. This is derived
from the two branch formulas and the target-rank separator. -/
theorem relation_seal_readout (A : BoolSeq n) :
    A ∈ relationInterior d.Z ↔
      relationSeal A (finalMap d.Z d.selected A) := by
  classical
  constructor
  · intro hInt
    refine ⟨hInt.2.1, hInt.2.2, ?_⟩
    by_cases hS : A ∈ packetSource d.selected
    · obtain ⟨α, hα, hA⟩ := hS
      rw [d.finalMap_on_label hα hA]
      exact d.target_rank_separator α hα A hA
    · rw [d.finalMap_off_packet hS]
      simp only [relationDirectFPF, dif_pos hInt, BoolSeq.lambda_zero,
        Finset.card_empty]
      exact (complement_rank_ne_zero_of_ne_one hInt.2.2).symm
  · rintro ⟨h0, h1, hRank⟩
    by_contra hInt
    have hS : A ∉ packetSource d.selected := by
      intro hPacket
      exact hInt (d.selected_interior hPacket)
    rw [d.finalMap_off_packet hS] at hRank
    have hNotZ : A ∉ d.Z := by
      intro hZ
      exact hInt ⟨hZ, h0, h1⟩
    have hBase : relationDirectFPF d.Z A = A.complement := by
      simp [relationDirectFPF, hInt, h0]
    rw [hBase, lambda_card_complement] at hRank
    exact hRank rfl

theorem sym_le_relationStabilizer :
    Sym (finalMap d.Z d.selected) ≤ relationStabilizer d.Z := by
  intro σ hσ A
  by_cases h0 : A = BoolSeq.zero
  · subst h0
    simp
  · by_cases h1 : A = BoolSeq.one
    · subst h1
      simp
    · have h0σ : A.rightAct σ ≠ BoolSeq.zero := by
        simpa [rightAct_eq_zero_iff] using h0
      have h1σ : A.rightAct σ ≠ BoolSeq.one := by
        simpa [rightAct_eq_one_iff] using h1
      have hSeal :
          relationSeal A (finalMap d.Z d.selected A) ↔
            relationSeal (A.rightAct σ)
              (finalMap d.Z d.selected (A.rightAct σ)) := by
        rw [hσ A]
        exact relationSeal_natural σ A (finalMap d.Z d.selected A)
      have hInt : A ∈ relationInterior d.Z ↔
          A.rightAct σ ∈ relationInterior d.Z := by
        rw [d.relation_seal_readout, d.relation_seal_readout]
        exact hSeal
      simpa [relationInterior, h0, h1, h0σ, h1σ] using hInt

theorem sym_le_outside :
    Sym (finalMap d.Z d.selected) ≤ outsideStab G :=
  (d.sym_le_relationStabilizer).trans d.relation_stabilizer_le_outside

theorem sym_le_activeLabelStab
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected) :
    Sym (finalMap d.Z d.selected) ≤ activeLabelStab α := by
  intro σ hσ
  have preserve (τ : Equiv.Perm (Fin n))
      (hτ : τ ∈ Sym (finalMap d.Z d.selected)) :
      preservesPairwise (labelGraph α) τ := by
    intro p hp
    have hrow := d.finalMap_on_label hα hp.1
    have htag :
        d.signature α p.1 (finalMap d.Z d.selected p.1) :=
      (d.signature_decoder α hα p.1).2 ⟨hp.1, hrow⟩
    have htag' :=
      (d.signature_natural α hα τ p.1
        (finalMap d.Z d.selected p.1)).1 htag
    have hdecoded :
        p.1.rightAct τ ∈ α.source ∧
          finalMap d.Z d.selected (p.1.rightAct τ) =
            α.label (p.1.rightAct τ) := by
      apply (d.signature_decoder α hα (p.1.rightAct τ)).1
      simpa [hτ p.1] using htag'
    exact ⟨hdecoded.1, by
      rw [hp.2, ← hrow, ← hτ p.1]
      exact hdecoded.2⟩
  refine ⟨d.sym_le_outside hσ, preserve σ hσ, ?_⟩
  exact preserve σ⁻¹ ((Sym (finalMap d.Z d.selected)).inv_mem hσ)

theorem sym_le_G
    (hMeet : namedMeetRecovers G d.selected) :
    Sym (finalMap d.Z d.selected) ≤ G := by
  intro σ hσ
  apply hMeet σ (d.sym_le_outside hσ)
  intro α hα
  exact d.sym_le_activeLabelStab hα hσ

theorem exact_symmetry
    (hMeet : namedMeetRecovers G d.selected) :
    Sym (finalMap d.Z d.selected) = G := by
  exact le_antisymm (d.sym_le_G hMeet) (IsGMap.le_Sym d.final_isGMap)

theorem fpf [NeZero n] :
    FixedPointFree (finalMap d.Z d.selected) := by
  intro A
  by_cases hS : A ∈ packetSource d.selected
  · obtain ⟨α, hα, hA⟩ := hS
    rw [d.finalMap_on_label hα hA]
    exact α.fpf A hA
  · rw [d.finalMap_off_packet hS]
    exact relationDirectFPF_fixedPointFree d.Z A

theorem fpf_representable [NeZero n]
    (hMeet : namedMeetRecovers G d.selected) :
    FPFRepresentable G :=
  ⟨finalMap d.Z d.selected, d.exact_symmetry hMeet, d.fpf⟩

end ProtectedRelationSealOverlayData

end
