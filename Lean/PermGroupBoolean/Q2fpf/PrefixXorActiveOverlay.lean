import PermGroupBoolean.Q2fpf.GeneralProtectedRelationOverlay
import PermGroupBoolean.Q2fpf.PointOrbitPrefixRelation
import PermGroupBoolean.Q2fpf.XorOffsetLabelRelocation
import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Finite caller-supplied active-label family together with the exact named
meet witness that recovers `G` inside `outsideStab G`. -/
structure PrefixXorActiveOverlaySelection
    (G : Subgroup (Equiv.Perm (Fin n))) where
  selected : Finset (ActiveFPFLabel G)
  meet_recovers : namedMeetRecovers G selected

namespace PrefixXorActiveOverlaySelection

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Explicit index type for the selected finite family. -/
abbrev Index
    (s : PrefixXorActiveOverlaySelection (n := n) G) :=
  {α : ActiveFPFLabel G // α ∈ s.selected}

/-- One fully-fixed XOR mask for each selected label. -/
abbrev Mask
    (s : PrefixXorActiveOverlaySelection (n := n) G) :=
  ∀ _ : s.Index, {z : BoolSeq n // z ∈ fullyFixed G}

/-- The relocated version of the selected label indexed by `i`. -/
abbrev relocatedLabel
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask) (i : s.Index) :
    ActiveFPFLabel G :=
  xorOffsetActiveLabel i.1 (mask i).1 (mask i).2

/-- Pairwise source disjointness stated on the indexed relocated family; this
is strong enough to rule out accidental duplicate relocated labels. -/
def RelocatedSourcesPairwiseDisjoint
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask) : Prop :=
  ∀ i j : s.Index, i ≠ j →
    Disjoint (s.relocatedLabel mask i).source (s.relocatedLabel mask j).source

/-- The finite relocated selection used by the general protected overlay. -/
def relocatedSelection
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask) :
    Finset (ActiveFPFLabel G) :=
  by
    classical
    exact s.selected.attach.image (fun i : s.Index => s.relocatedLabel mask i)

theorem relocatedLabel_mem_relocatedSelection
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask)
    (i : s.Index) :
    s.relocatedLabel mask i ∈ s.relocatedSelection mask := by
  classical
  simp [relocatedSelection]

theorem mem_relocatedSelection_iff
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask)
    {β : ActiveFPFLabel G} :
    β ∈ s.relocatedSelection mask ↔
      ∃ i : s.Index, s.relocatedLabel mask i = β := by
  classical
  simp [relocatedSelection]

theorem relocatedSelection_sourcePairwiseDisjoint
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask)
    (hDisj : s.RelocatedSourcesPairwiseDisjoint mask) :
    sourcePairwiseDisjoint (s.relocatedSelection mask).toList := by
  intro β hβ γ hγ hβγ
  obtain ⟨i, rfl⟩ := (s.mem_relocatedSelection_iff mask).1
    ((Finset.mem_toList).1 hβ)
  obtain ⟨j, rfl⟩ := (s.mem_relocatedSelection_iff mask).1
    ((Finset.mem_toList).1 hγ)
  refine hDisj i j ?_
  intro hij
  apply hβγ
  cases hij
  rfl

/-- If `σ` stabilizes the relocated label graph globally and also lies in
`outsideStab G`, then it stabilizes the original selected label graph. -/
theorem mem_activeLabelStab_of_mem_unrestricted_relocated
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask)
    {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G)
    (i : s.Index)
    (hσ :
      σ ∈ unrestrictedLabelGraphStabilizer (s.relocatedLabel mask i)) :
    σ ∈ activeLabelStab i.1 := by
  have hReloc : σ ∈ activeLabelStab (s.relocatedLabel mask i) :=
    ⟨hσU, hσ.2.1, hσ.2.2⟩
  change σ ∈ activeLabelStab
    (xorOffsetActiveLabel i.1 (mask i).1 (mask i).2) at hReloc
  rw [activeLabelStab_xorOffsetActiveLabel_eq i.1 (mask i).1 (mask i).2] at hReloc
  exact hReloc

/-- Automatic joint-meet witness for the relocated family over the canonical
strict-prefix relation. Callers never need to provide this separately. -/
theorem generalJointMeetRecovers_relocatedSelection
    [NeZero n]
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (mask : s.Mask) :
    generalJointMeetRecovers G (canonicalStrictPrefixRelation G)
      (s.relocatedSelection mask) := by
  intro σ hσRel hσLabels
  have hσU : σ ∈ outsideStab G := by
    simpa [relationStabilizer_canonicalStrictPrefixRelation (G := G)] using hσRel
  apply s.meet_recovers σ hσU
  intro α hα
  let i : s.Index := ⟨α, hα⟩
  have hReloc :
      s.relocatedLabel mask i ∈ s.relocatedSelection mask :=
    s.relocatedLabel_mem_relocatedSelection mask i
  exact
    mem_activeLabelStab_of_mem_unrestricted_relocated
      s mask hσU i (hσLabels _ hReloc)

/-- Convenience wrapper selecting a finite recovering family directly from
`KActExact G`. -/
noncomputable def ofKActExact
    (hK : KActExact G) :
    PrefixXorActiveOverlaySelection (n := n) G where
  selected := Classical.choose (exists_finite_activeLabel_meet_recovers hK)
  meet_recovers := Classical.choose_spec (exists_finite_activeLabel_meet_recovers hK)

end PrefixXorActiveOverlaySelection

/-- Caller-facing bundle for the prefix/XOR active overlay producer. The only
automatic ingredient is the joint-meet proof; all genuinely local payload and
decoder data stay explicit. -/
structure PrefixXorActiveOverlayData
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  mask : selection.Mask
  relocated_sources_disjoint :
    selection.RelocatedSourcesPairwiseDisjoint mask
  membershipBit : ActiveFPFLabel G → Bool
  selected_membership :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ A ∈ α.source,
        (A ∈ canonicalStrictPrefixRelation G ↔ membershipBit α = true)
  signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop
  signature_natural :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ σ A Y,
        signature α A Y ↔
          signature α (A.rightAct σ) (Y.rightAct σ)
  signature_decoder :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ A,
        signature α A
            (generalFinalMap
              (canonicalStrictPrefixRelation G)
              (selection.relocatedSelection mask) A) ↔
          A ∈ α.source ∧
            generalFinalMap
              (canonicalStrictPrefixRelation G)
              (selection.relocatedSelection mask) A =
              α.label A
  final_isGMap :
    IsGMap G
      (generalFinalMap
        (canonicalStrictPrefixRelation G)
        (selection.relocatedSelection mask))

namespace PrefixXorActiveOverlayData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

/-- Public abbreviation for the relocated finite selection compiled by the
producer. -/
abbrev relocatedSelection
    (d : PrefixXorActiveOverlayData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.relocatedSelection d.mask

/-- Public abbreviation for the final overlay map produced by this compiler. -/
abbrev compiledMap
    (d : PrefixXorActiveOverlayData (n := n) G) :
    BoolSeq n → BoolSeq n :=
  generalFinalMap (canonicalStrictPrefixRelation G) d.relocatedSelection

/-- The fixed-`Z` producer is a transparent wrapper around the general
protected-relation overlay interface. -/
noncomputable def toGeneralProtectedRelationOverlayData
    (d : PrefixXorActiveOverlayData (n := n) G) :
    GeneralProtectedRelationOverlayData (n := n) G where
  Z := canonicalStrictPrefixRelation G
  selected := d.relocatedSelection
  selected_disjoint := d.selection.relocatedSelection_sourcePairwiseDisjoint
    d.mask d.relocated_sources_disjoint
  membershipBit := d.membershipBit
  selected_membership := d.selected_membership
  signature := d.signature
  signature_natural := d.signature_natural
  signature_decoder := d.signature_decoder
  final_isGMap := d.final_isGMap

theorem generalJointMeetRecovers
    (d : PrefixXorActiveOverlayData (n := n) G) :
    generalJointMeetRecovers G (canonicalStrictPrefixRelation G)
      d.relocatedSelection :=
  d.selection.generalJointMeetRecovers_relocatedSelection d.mask

theorem compiledMap_isGMap
    (d : PrefixXorActiveOverlayData (n := n) G) :
    IsGMap G d.compiledMap :=
  d.final_isGMap

theorem exact_symmetry
    (d : PrefixXorActiveOverlayData (n := n) G) :
    Sym d.compiledMap = G := by
  let dOverlay : GeneralProtectedRelationOverlayData (n := n) G :=
    d.toGeneralProtectedRelationOverlayData
  simpa [compiledMap, relocatedSelection, dOverlay] using
    (GeneralProtectedRelationOverlayData.exact_symmetry
      (d := dOverlay) d.generalJointMeetRecovers)

theorem fpf
    (d : PrefixXorActiveOverlayData (n := n) G) :
    FixedPointFree d.compiledMap := by
  let dOverlay : GeneralProtectedRelationOverlayData (n := n) G :=
    d.toGeneralProtectedRelationOverlayData
  simpa [compiledMap, relocatedSelection, dOverlay] using
    (GeneralProtectedRelationOverlayData.fpf (d := dOverlay))

theorem fpf_representable
    (d : PrefixXorActiveOverlayData (n := n) G) :
    FPFRepresentable G := by
  let dOverlay : GeneralProtectedRelationOverlayData (n := n) G :=
    d.toGeneralProtectedRelationOverlayData
  simpa [compiledMap, relocatedSelection, dOverlay] using
    (GeneralProtectedRelationOverlayData.fpf_representable
      (d := dOverlay) d.generalJointMeetRecovers)

/-- Convenience constructor using the canonical finite witness extracted from
`KActExact G`. -/
noncomputable def ofKActExact
    (hK : KActExact G)
    (mask :
      (PrefixXorActiveOverlaySelection.ofKActExact
        (n := n) (G := G) hK).Mask)
    (relocated_sources_disjoint :
      (PrefixXorActiveOverlaySelection.ofKActExact
        (n := n) (G := G) hK).RelocatedSourcesPairwiseDisjoint mask)
    (membershipBit : ActiveFPFLabel G → Bool)
    (selected_membership :
      ∀ α ∈
          (PrefixXorActiveOverlaySelection.ofKActExact
            (n := n) (G := G) hK).relocatedSelection
              mask,
        ∀ A ∈ α.source,
          (A ∈ canonicalStrictPrefixRelation G ↔ membershipBit α = true))
    (signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop)
    (signature_natural :
      ∀ α ∈
          (PrefixXorActiveOverlaySelection.ofKActExact
            (n := n) (G := G) hK).relocatedSelection
              mask,
        ∀ σ A Y,
          signature α A Y ↔
            signature α (A.rightAct σ) (Y.rightAct σ))
    (signature_decoder :
      ∀ α ∈
          (PrefixXorActiveOverlaySelection.ofKActExact
            (n := n) (G := G) hK).relocatedSelection
              mask,
        ∀ A,
          signature α A
              (generalFinalMap
                (canonicalStrictPrefixRelation G)
                ((PrefixXorActiveOverlaySelection.ofKActExact
                  (n := n) (G := G) hK).relocatedSelection
                    mask) A) ↔
            A ∈ α.source ∧
              generalFinalMap
                (canonicalStrictPrefixRelation G)
                ((PrefixXorActiveOverlaySelection.ofKActExact
                  (n := n) (G := G) hK).relocatedSelection
                    mask) A =
                α.label A)
    (final_isGMap :
      IsGMap G
        (generalFinalMap
          (canonicalStrictPrefixRelation G)
          ((PrefixXorActiveOverlaySelection.ofKActExact
            (n := n) (G := G) hK).relocatedSelection
              mask))) :
    PrefixXorActiveOverlayData (n := n) G where
  selection := PrefixXorActiveOverlaySelection.ofKActExact
    (n := n) (G := G) hK
  mask := mask
  relocated_sources_disjoint := relocated_sources_disjoint
  membershipBit := membershipBit
  selected_membership := selected_membership
  signature := signature
  signature_natural := signature_natural
  signature_decoder := signature_decoder
  final_isGMap := final_isGMap

end PrefixXorActiveOverlayData

end

end PermGroupBoolean.Q2fpf
