import PermGroupBoolean.Q2fpf.ProtectedRelationSealOverlay
import PermGroupBoolean.Q2fpf.LoopToComplementCompiler

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- The literal/loop fibre `L = {A | f A = A}`. -/
abbrev literalFibre (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  loopFibre f

/-- The genuinely non-literal, non-complement fibre `D`. -/
def middleFibre (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {A | f A ≠ A ∧ f A ≠ A.complement}

/-- The protected relation zone `Z = Cᶜ`, where `C` is the complement fibre. -/
def protectedZone (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  (complementFibre f)ᶜ

@[simp] theorem mem_literalFibre
    {f : BoolSeq n → BoolSeq n} {A : BoolSeq n} :
    A ∈ literalFibre f ↔ f A = A :=
  Iff.rfl

@[simp] theorem mem_middleFibre
    {f : BoolSeq n → BoolSeq n} {A : BoolSeq n} :
    A ∈ middleFibre f ↔ f A ≠ A ∧ f A ≠ A.complement :=
  Iff.rfl

@[simp] theorem mem_protectedZone
    {f : BoolSeq n → BoolSeq n} {A : BoolSeq n} :
    A ∈ protectedZone f ↔ f A ≠ A.complement :=
  Iff.rfl

theorem middleFibre_subset_protectedZone
    (f : BoolSeq n → BoolSeq n) :
    middleFibre f ⊆ protectedZone f := by
  intro A hA
  exact hA.2

/-- On the middle fibre, explicit nonendpoint input is enough to place the
entire packet in the endpoint-pruned interior of `Z = Cᶜ`. -/
theorem middleFibre_subset_relationInterior_protectedZone
    (f : BoolSeq n → BoolSeq n)
    (hNonendpoint : ∀ A ∈ middleFibre f,
      A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one) :
    middleFibre f ⊆ relationInterior (protectedZone f) := by
  intro A hA
  exact ⟨middleFibre_subset_protectedZone f hA,
    (hNonendpoint A hA).1, (hNonendpoint A hA).2⟩

/-- Once self-complementary points are excluded, the literal fibre is exactly
what remains after removing the complement and middle fibres. -/
theorem literalFibre_eq_compl_complementFibre_union_middleFibre [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    literalFibre f = (complementFibre f ∪ middleFibre f)ᶜ := by
  ext A
  constructor
  · intro hA hBad
    rcases hBad with hComp | hMid
    · have hSelf : A.complement = A := by
        rw [← hComp, hA]
      exact (complement_ne_self (n := n) A) hSelf
    · exact hMid.1 hA
  · intro hA
    by_cases hLoop : f A = A
    · exact hLoop
    · by_cases hComp : f A = A.complement
      · exact False.elim (hA (Or.inl hComp))
      · exact False.elim (hA (Or.inr ⟨hLoop, hComp⟩))

/-- Honest caller-facing data for routing the exact middle fibre of an arbitrary
Boolean transition map through `ProtectedRelationSealOverlay`.

This adapter does not synthesize middle-fibre labels and does not solve the
endpoint payload boundary automatically. Callers must supply the exact packet,
the overlay decoder/signature payload, and the meet witness explicitly. -/
structure ComplementFibreProtectedOverlayData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  selected : Finset (ActiveFPFLabel G)
  selected_disjoint : sourcePairwiseDisjoint selected.toList
  packet_eq_middleFibre : packetSource selected = middleFibre f
  selected_rollback :
    ∀ α ∈ selected, ∀ A ∈ α.source, α.label A = f A
  middle_nonendpoint :
    ∀ A ∈ middleFibre f, A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one
  relation_stabilizer_le_outside :
    relationStabilizer (protectedZone f) ≤ outsideStab G
  middle_target_rank_separator :
    ∀ A ∈ middleFibre f, (f A).lambda.card ≠ n - A.lambda.card
  signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop
  signature_natural :
    ∀ α ∈ selected, ∀ σ A Y,
      signature α A Y ↔
        signature α (A.rightAct σ) (Y.rightAct σ)
  signature_decoder :
    ∀ α ∈ selected, ∀ A,
      signature α A (finalMap (protectedZone f) selected A) ↔
        A ∈ α.source ∧
          finalMap (protectedZone f) selected A = α.label A
  final_isGMap :
    IsGMap G (finalMap (protectedZone f) selected)
  named_meet_recovers :
    namedMeetRecovers G selected

namespace ComplementFibreProtectedOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable (d : ComplementFibreProtectedOverlayData (n := n) G f)

/-- Public abbreviation for the overlay final map attached to this adapter. -/
noncomputable def compiledMap
    (d : ComplementFibreProtectedOverlayData (n := n) G f) :
    BoolSeq n → BoolSeq n :=
  finalMap (protectedZone f) d.selected

theorem mem_middleFibre_of_mem_packet
    {A : BoolSeq n} (hA : A ∈ packetSource d.selected) :
    A ∈ middleFibre f := by
  rw [← d.packet_eq_middleFibre]
  exact hA

theorem mem_packet_of_mem_middleFibre
    {A : BoolSeq n} (hA : A ∈ middleFibre f) :
    A ∈ packetSource d.selected := by
  rw [d.packet_eq_middleFibre]
  exact hA

theorem packet_subset_relationInterior_protectedZone :
    packetSource d.selected ⊆ relationInterior (protectedZone f) := by
  intro A hA
  exact middleFibre_subset_relationInterior_protectedZone f
    d.middle_nonendpoint (d.mem_middleFibre_of_mem_packet hA)

theorem selected_target_rank_separator
    {α : ActiveFPFLabel G} (hα : α ∈ d.selected)
    {A : BoolSeq n} (hA : A ∈ α.source) :
    (α.label A).lambda.card ≠ n - A.lambda.card := by
  have hMid : A ∈ middleFibre f :=
    d.mem_middleFibre_of_mem_packet ⟨α, hα, hA⟩
  rw [d.selected_rollback α hα A hA]
  exact d.middle_target_rank_separator A hMid

/-- Transparent instantiation of the existing protected overlay interface from
the exact middle-fibre packet data above. -/
noncomputable def toProtectedRelationSealOverlayData :
    ProtectedRelationSealOverlayData (n := n) G where
  Z := protectedZone f
  selected := d.selected
  selected_disjoint := d.selected_disjoint
  selected_interior := d.packet_subset_relationInterior_protectedZone
  relation_stabilizer_le_outside := d.relation_stabilizer_le_outside
  target_rank_separator := by
    intro α hα A hA
    exact d.selected_target_rank_separator hα hA
  signature := d.signature
  signature_natural := d.signature_natural
  signature_decoder := d.signature_decoder
  final_isGMap := d.final_isGMap

theorem compiledMap_isGMap :
    IsGMap G d.compiledMap :=
  d.final_isGMap

/-- On the exact middle fibre, the overlay rolls back to the caller's original
transition map `f`. -/
theorem compiledMap_eq_original_on_middleFibre
    {A : BoolSeq n} (hA : A ∈ middleFibre f) :
    d.compiledMap A = f A := by
  have hPacket : A ∈ packetSource d.selected :=
    d.mem_packet_of_mem_middleFibre hA
  obtain ⟨α, hα, hSource⟩ := hPacket
  calc
    d.compiledMap A = α.label A := by
      exact (d.toProtectedRelationSealOverlayData.finalMap_on_label hα hSource)
    _ = f A := d.selected_rollback α hα A hSource

theorem compiledMap_eq_relationDirectFPF_of_not_mem_middleFibre
    {A : BoolSeq n} (hA : A ∉ middleFibre f) :
    d.compiledMap A = relationDirectFPF (protectedZone f) A := by
  have hPacket : A ∉ packetSource d.selected := by
    intro hPacket
    exact hA (d.mem_middleFibre_of_mem_packet hPacket)
  exact d.toProtectedRelationSealOverlayData.finalMap_off_packet hPacket

theorem Sym_compiledMap_eq
    (d : ComplementFibreProtectedOverlayData (n := n) G f) :
    Sym d.compiledMap = G := by
  exact
    (ProtectedRelationSealOverlayData.exact_symmetry
      (d := d.toProtectedRelationSealOverlayData)
      d.named_meet_recovers)

theorem toFPFRepresentable [NeZero n]
    (d : ComplementFibreProtectedOverlayData (n := n) G f) :
    FPFRepresentable G := by
  let dOverlay : ProtectedRelationSealOverlayData (n := n) G :=
    d.toProtectedRelationSealOverlayData
  refine ⟨d.compiledMap, d.Sym_compiledMap_eq, ?_⟩
  simpa [ComplementFibreProtectedOverlayData.compiledMap, dOverlay] using
    (ProtectedRelationSealOverlayData.fpf (d := dOverlay))

end ComplementFibreProtectedOverlayData

end
