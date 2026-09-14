import PermGroupBoolean.Q2fpf.FixedXorSourceComponentCapacity

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- The explicit gate required when two labels share the sole available
fixed-XOR source slot.  Its stabilizer must realize exactly their meet. -/
structure CombinedSingleSlotLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) where
  combined : ActiveFPFLabel G
  activeLabelStab_eq :
    activeLabelStab combined = activeLabelStab α ⊓ activeLabelStab β

/-- An enumeration of a genuinely two-element active-label family. -/
structure TwoActiveLabelPair
    (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G)) where
  first : ActiveFPFLabel G
  second : ActiveFPFLabel G
  first_mem : first ∈ S
  second_mem : second ∈ S
  ne : first ≠ second
  exhaustive : ∀ γ ∈ S, γ = first ∨ γ = second

/-- The honest capacity alternatives for a family of size at most two.

The different-component branch needs no slot data.  The two-slot branch
supplies masks and proves only their slot inequivalence.  The one-slot branch
does not claim source separation: it supplies a combined-label gate instead. -/
inductive TwoActiveLabelPrefixXorBranch
    (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G)) where
  | atMostOne (card_le_one : S.card ≤ 1)
  | differentComponents
      (pair : TwoActiveLabelPair G S)
      (components_ne :
        ¬ sameFixedXorSourceComponent pair.first pair.second)
  | distinctSlots
      (pair : TwoActiveLabelPair G S)
      (same_component :
        sameFixedXorSourceComponent pair.first pair.second)
      (firstMask secondMask : FixedXorMask (n := n) G)
      (slots_ne :
        ¬ relocatedSourceEquivalent pair.first pair.second
          firstMask secondMask)
  | singleSlot
      (pair : TwoActiveLabelPair G S)
      (same_component :
        sameFixedXorSourceComponent pair.first pair.second)
      (slot_unique :
        ∀ firstMask secondMask : FixedXorMask (n := n) G,
          relocatedSourceEquivalent pair.first pair.second
            firstMask secondMask)
      (gate : CombinedSingleSlotLabel pair.first pair.second)

/-- Size bound together with the capacity branch used by the compiler. -/
structure TwoActiveLabelPrefixXorCapacity
    (G : Subgroup (Equiv.Perm (Fin n)))
    (S : Finset (ActiveFPFLabel G)) where
  card_le_two : S.card ≤ 2
  branch : TwoActiveLabelPrefixXorBranch G S

/-- The automatically compiled selection, masks, and relocated-source
disjointness.  The selection already carries its recovering named meet. -/
structure TwoActiveLabelPrefixXorCompiled
    (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  mask : selection.Mask
  relocated_sources_disjoint :
    selection.RelocatedSourcesPairwiseDisjoint mask

namespace TwoActiveLabelPrefixXorCompiled

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The relocated finite family produced by the compiler. -/
abbrev relocatedSelection
    (c : TwoActiveLabelPrefixXorCompiled (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  c.selection.relocatedSelection c.mask

/-- The compiled selection automatically recovers the required joint meet. -/
theorem generalJointMeetRecovers
    [NeZero n]
    (c : TwoActiveLabelPrefixXorCompiled (n := n) G) :
    generalJointMeetRecovers G (canonicalStrictPrefixRelation G)
      c.relocatedSelection :=
  c.selection.generalJointMeetRecovers_relocatedSelection c.mask

/-- Attach the explicit local payload to a compiled selection.  Source
disjointness and the joint meet are not caller premises. -/
noncomputable def toPrefixXorActiveOverlayData
    [NeZero n]
    (c : TwoActiveLabelPrefixXorCompiled (n := n) G)
    (membershipBit : ActiveFPFLabel G → Bool)
    (selected_membership :
      ∀ α ∈ c.relocatedSelection,
        ∀ A ∈ α.source,
          (A ∈ canonicalStrictPrefixRelation G ↔ membershipBit α = true))
    (signature : ActiveFPFLabel G → BoolSeq n → BoolSeq n → Prop)
    (signature_natural :
      ∀ α ∈ c.relocatedSelection,
        ∀ σ A Y,
          signature α A Y ↔
            signature α (A.rightAct σ) (Y.rightAct σ))
    (signature_decoder :
      ∀ α ∈ c.relocatedSelection,
        ∀ A,
          signature α A
              (generalFinalMap
                (canonicalStrictPrefixRelation G) c.relocatedSelection A) ↔
            A ∈ α.source ∧
              generalFinalMap
                (canonicalStrictPrefixRelation G) c.relocatedSelection A =
                α.label A)
    (final_isGMap :
      IsGMap G
        (generalFinalMap
          (canonicalStrictPrefixRelation G) c.relocatedSelection)) :
    PrefixXorActiveOverlayData (n := n) G where
  selection := c.selection
  mask := c.mask
  relocated_sources_disjoint := c.relocated_sources_disjoint
  membershipBit := membershipBit
  selected_membership := selected_membership
  signature := signature
  signature_natural := signature_natural
  signature_decoder := signature_decoder
  final_isGMap := final_isGMap

end TwoActiveLabelPrefixXorCompiled

/-- Compile every cardinality-zero/one/two capacity branch to the prefix/XOR
overlay selection interface. -/
noncomputable def compileTwoActiveLabelPrefixXor
    {G : Subgroup (Equiv.Perm (Fin n))}
    (selection : PrefixXorActiveOverlaySelection (n := n) G)
    (capacity :
      TwoActiveLabelPrefixXorCapacity G selection.selected) :
    TwoActiveLabelPrefixXorCompiled (n := n) G := by
  classical
  cases capacity.branch with
  | atMostOne card_le_one =>
      let mask : selection.Mask :=
        fun _ => fixedXorMaskZero (n := n) G
      refine
        { selection := selection
          mask := mask
          relocated_sources_disjoint := ?_ }
      intro i j hij
      have hval : i.1 = j.1 :=
        Finset.card_le_one.mp card_le_one i.1 i.2 j.1 j.2
      exact False.elim (hij (Subtype.ext hval))
  | differentComponents pair components_ne =>
      let mask : selection.Mask :=
        fun _ => fixedXorMaskZero (n := n) G
      refine
        { selection := selection
          mask := mask
          relocated_sources_disjoint := ?_ }
      intro i j hij
      have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rcases pair.exhaustive i.1 i.2 with hi | hi <;>
        rcases pair.exhaustive j.1 j.2 with hj | hj
      · exact False.elim (hval (hi.trans hj.symm))
      · simpa [mask, PrefixXorActiveOverlaySelection.relocatedLabel,
          xorOffsetActiveLabel_source, hi, hj] using
          disjoint_xorOffsetSource_of_not_sameFixedXorSourceComponent
            pair.first pair.second
            (fixedXorMaskZero (n := n) G)
            (fixedXorMaskZero (n := n) G) components_ne
      · have hne :
            ¬ sameFixedXorSourceComponent pair.second pair.first := by
          intro h
          exact components_ne (sameFixedXorSourceComponent_symm h)
        simpa [mask, PrefixXorActiveOverlaySelection.relocatedLabel,
          xorOffsetActiveLabel_source, hi, hj] using
          disjoint_xorOffsetSource_of_not_sameFixedXorSourceComponent
            pair.second pair.first
            (fixedXorMaskZero (n := n) G)
            (fixedXorMaskZero (n := n) G) hne
      · exact False.elim (hval (hi.trans hj.symm))
  | distinctSlots pair same_component firstMask secondMask slots_ne =>
      let mask : selection.Mask :=
        fun i => if i.1 = pair.first then firstMask else secondMask
      have allSameComponent :
          ∀ i j : selection.Index,
            sameFixedXorSourceComponent i.1 j.1 := by
        intro i j
        rcases pair.exhaustive i.1 i.2 with hi | hi <;>
          rcases pair.exhaustive j.1 j.2 with hj | hj
        · simpa [hi, hj] using
            sameFixedXorSourceComponent_refl pair.first
        · simpa [hi, hj] using same_component
        · simpa [hi, hj] using
            sameFixedXorSourceComponent_symm same_component
        · simpa [hi, hj] using
            sameFixedXorSourceComponent_refl pair.second
      have hPairwise :=
        pairwiseDisjoint_xorOffsetSources_of_componentClassifier
          (labels := fun i : selection.Index => i.1)
          (mask := mask)
          (component := fun _ : selection.Index => (Unit.unit : Unit))
          (fun i j => ⟨fun _ => allSameComponent i j, fun _ => rfl⟩)
          (by
            intro i j hij _
            have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            rcases pair.exhaustive i.1 i.2 with hi | hi <;>
              rcases pair.exhaustive j.1 j.2 with hj | hj
            · exact False.elim (hval (hi.trans hj.symm))
            · simpa [mask, hi, hj, pair.ne, pair.ne.symm] using slots_ne
            · intro hReloc
              apply slots_ne
              have hReverse := hReloc.symm
              simpa [mask, hi, hj, pair.ne, pair.ne.symm] using hReverse
            · exact False.elim (hval (hi.trans hj.symm)))
      refine
        { selection := selection
          mask := mask
          relocated_sources_disjoint := ?_ }
      intro i j hij
      simpa [PrefixXorActiveOverlaySelection.relocatedLabel,
        xorOffsetActiveLabel_source] using hPairwise hij
  | singleSlot pair same_component slot_unique gate =>
      let effective : PrefixXorActiveOverlaySelection (n := n) G :=
        { selected := {gate.combined}
          meet_recovers := by
            intro σ hσOutside hσCombined
            apply selection.meet_recovers σ hσOutside
            intro γ hγ
            have hMeet :
                σ ∈ activeLabelStab pair.first ⊓
                  activeLabelStab pair.second := by
              rw [← gate.activeLabelStab_eq]
              exact hσCombined gate.combined (by simp)
            rcases pair.exhaustive γ hγ with hFirst | hSecond
            · simpa [hFirst] using hMeet.1
            · simpa [hSecond] using hMeet.2 }
      let mask : effective.Mask :=
        fun _ => fixedXorMaskZero (n := n) G
      refine
        { selection := effective
          mask := mask
          relocated_sources_disjoint := ?_ }
      intro i j hij
      have hi : i.1 = gate.combined := Finset.mem_singleton.mp i.2
      have hj : j.1 = gate.combined := Finset.mem_singleton.mp j.2
      exact False.elim (hij (Subtype.ext (hi.trans hj.symm)))

end

end PermGroupBoolean.Q2fpf
