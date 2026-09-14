import PermGroupBoolean.Q2fpf.GroundOrbitProfilePrefixOverlay
import PermGroupBoolean.Q2fpf.BiXorOffsetLabelRelocation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

private theorem activeFPFLabel_ext_source_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    {α β : ActiveFPFLabel G}
    (hSource : α.source = β.source)
    (hLabel : α.label = β.label) :
    α = β := by
  cases α
  cases β
  simp only at hSource hLabel
  cases hSource
  cases hLabel
  rfl

@[simp] theorem xorOffsetActiveLabel_zero_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    xorOffsetActiveLabel α BoolSeq.zero (zero_in_fullyFixed G) = α := by
  apply activeFPFLabel_ext_source_label
  · simp [xorOffsetActiveLabel_source]
  · funext x
    simp [xorOffsetActiveLabel]

namespace PrefixXorActiveOverlaySelection

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- One independent fully-fixed source XOR mask for each selected label. -/
abbrev BiSourceMask
    (s : PrefixXorActiveOverlaySelection (n := n) G) :=
  ∀ _ : s.Index, {z : BoolSeq n // z ∈ fullyFixed G}

/-- One independent fully-fixed target XOR mask for each selected label. -/
abbrev BiTargetMask
    (s : PrefixXorActiveOverlaySelection (n := n) G) :=
  ∀ _ : s.Index, {z : BoolSeq n // z ∈ fullyFixed G}

/-- Explicit no-loop witness for each independently source/target relocated
selected label. -/
abbrev BiNoLoop
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask) :=
  ∀ i : s.Index,
    biXorOffsetNoLoop i.1 (sourceMask i).1 (targetMask i).1

/-- The independent bi-XOR relocation of the selected label indexed by `i`. -/
abbrev biRelocatedLabel
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask)
    (noLoop : s.BiNoLoop sourceMask targetMask)
    (i : s.Index) :
    ActiveFPFLabel G :=
  biXorOffsetActiveLabel
    i.1
    (sourceMask i).1
    (targetMask i).1
    (sourceMask i).2
    (targetMask i).2
    (noLoop i)

/-- The finite independently source/target relocated selection. -/
def biRelocatedSelection
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask)
    (noLoop : s.BiNoLoop sourceMask targetMask) :
    Finset (ActiveFPFLabel G) :=
  by
    classical
    exact s.selected.attach.image (fun i : s.Index =>
      s.biRelocatedLabel sourceMask targetMask noLoop i)

theorem biRelocatedLabel_mem_biRelocatedSelection
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask)
    (noLoop : s.BiNoLoop sourceMask targetMask)
    (i : s.Index) :
    s.biRelocatedLabel sourceMask targetMask noLoop i ∈
      s.biRelocatedSelection sourceMask targetMask noLoop := by
  classical
  simp [biRelocatedSelection]

theorem mem_biRelocatedSelection_iff
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask)
    (noLoop : s.BiNoLoop sourceMask targetMask)
    {β : ActiveFPFLabel G} :
    β ∈ s.biRelocatedSelection sourceMask targetMask noLoop ↔
      ∃ i : s.Index, s.biRelocatedLabel sourceMask targetMask noLoop i = β := by
  classical
  simp [biRelocatedSelection]

/-- The original named-meet-recovers witness transfers to the independently
relocated family because each relocated label has the same `activeLabelStab`. -/
theorem biRelocatedSelection_meet_recovers
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (sourceMask : s.BiSourceMask)
    (targetMask : s.BiTargetMask)
    (noLoop : s.BiNoLoop sourceMask targetMask) :
    namedMeetRecovers G (s.biRelocatedSelection sourceMask targetMask noLoop) := by
  intro σ hσU hσ
  apply s.meet_recovers σ hσU
  intro α hα
  let i : s.Index := ⟨α, hα⟩
  have hReloc :
      s.biRelocatedLabel sourceMask targetMask noLoop i ∈
        s.biRelocatedSelection sourceMask targetMask noLoop :=
    s.biRelocatedLabel_mem_biRelocatedSelection sourceMask targetMask noLoop i
  have hStab :
      σ ∈ activeLabelStab
        (s.biRelocatedLabel sourceMask targetMask noLoop i) :=
    hσ _ hReloc
  change σ ∈ activeLabelStab
      (biXorOffsetActiveLabel
        i.1
        (sourceMask i).1
        (targetMask i).1
        (sourceMask i).2
        (targetMask i).2
        (noLoop i)) at hStab
  rw [activeLabelStab_biXorOffsetActiveLabel_eq
    i.1
    (sourceMask i).1
    (targetMask i).1
    (sourceMask i).2
    (targetMask i).2
    (noLoop i)] at hStab
  exact hStab

/-- The honest zero fully-fixed mask for reusing the existing single-XOR
producer on an already relocated finite family. -/
abbrev zeroMask
    (s : PrefixXorActiveOverlaySelection (n := n) G) :
    s.Mask :=
  fun _ => ⟨BoolSeq.zero, zero_in_fullyFixed G⟩

@[simp] theorem relocatedLabel_zeroMask_eq
    (s : PrefixXorActiveOverlaySelection (n := n) G)
    (i : s.Index) :
    s.relocatedLabel s.zeroMask i = i.1 := by
  change xorOffsetActiveLabel i.1 BoolSeq.zero (zero_in_fullyFixed G) = i.1
  simp

theorem relocatedSelection_zeroMask_eq_selected
    (s : PrefixXorActiveOverlaySelection (n := n) G) :
    s.relocatedSelection s.zeroMask = s.selected := by
  classical
  ext α
  constructor
  · intro hα
    obtain ⟨i, hi⟩ := (s.mem_relocatedSelection_iff s.zeroMask).1 hα
    have hEq : i.1 = α := by
      simpa using hi
    simpa [hEq] using i.2
  · intro hα
    let i : s.Index := ⟨α, hα⟩
    have hi :
        s.relocatedLabel s.zeroMask i ∈ s.relocatedSelection s.zeroMask :=
      s.relocatedLabel_mem_relocatedSelection s.zeroMask i
    simpa [i] using hi

end PrefixXorActiveOverlaySelection

/-- Honest packable-basis payload for the independent bi-XOR ground-orbit
profile endpoint. Each selected label carries its own source mask, target mask,
and explicit no-loop witness. -/
structure BiXorGroundOrbitProfilePackableBasis
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  sourceMask : selection.BiSourceMask
  targetMask : selection.BiTargetMask
  biXorOffsetNoLoop : selection.BiNoLoop sourceMask targetMask
  relocated_sources_pairwise_disjoint :
    ∀ i j : selection.Index, i ≠ j →
      Disjoint
        (selection.biRelocatedLabel
          sourceMask targetMask biXorOffsetNoLoop i).source
        (selection.biRelocatedLabel
          sourceMask targetMask biXorOffsetNoLoop j).source
  relocated_labels_noncomplement :
    ∀ i : selection.Index,
      ∀ A ∈
          (selection.biRelocatedLabel
            sourceMask targetMask biXorOffsetNoLoop i).source,
        (selection.biRelocatedLabel
          sourceMask targetMask biXorOffsetNoLoop i).label A ≠
            A.complement
  canonical_ground_orbit_profiles_pairwise_distinct :
    ∀ i j : selection.Index, i ≠ j →
      (selection.biRelocatedLabel
        sourceMask targetMask biXorOffsetNoLoop i).canonicalGroundOrbitPairProfile ≠
        (selection.biRelocatedLabel
          sourceMask targetMask biXorOffsetNoLoop j).canonicalGroundOrbitPairProfile

namespace BiXorGroundOrbitProfilePackableBasis

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

abbrev relocatedLabel
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G)
    (i : d.selection.Index) :
    ActiveFPFLabel G :=
  d.selection.biRelocatedLabel
    d.sourceMask d.targetMask d.biXorOffsetNoLoop i

abbrev relocatedSelection
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.biRelocatedSelection
    d.sourceMask d.targetMask d.biXorOffsetNoLoop

theorem relocatedLabel_mem_relocatedSelection
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G)
    (i : d.selection.Index) :
    d.relocatedLabel i ∈ d.relocatedSelection :=
  d.selection.biRelocatedLabel_mem_biRelocatedSelection
    d.sourceMask d.targetMask d.biXorOffsetNoLoop i

theorem mem_relocatedSelection_iff
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G)
    {β : ActiveFPFLabel G} :
    β ∈ d.relocatedSelection ↔
      ∃ i : d.selection.Index, d.relocatedLabel i = β :=
  d.selection.mem_biRelocatedSelection_iff
    d.sourceMask d.targetMask d.biXorOffsetNoLoop

theorem relocatedSelection_sourcePairwiseDisjoint
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    sourcePairwiseDisjoint d.relocatedSelection.toList := by
  intro β hβ γ hγ hβγ
  obtain ⟨i, rfl⟩ := d.mem_relocatedSelection_iff.1 ((Finset.mem_toList).1 hβ)
  obtain ⟨j, rfl⟩ := d.mem_relocatedSelection_iff.1 ((Finset.mem_toList).1 hγ)
  exact d.relocated_sources_pairwise_disjoint i j (by
    intro hij
    apply hβγ
    cases hij
    rfl)

theorem relocatedSelection_noncomplement
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    ∀ α ∈ d.relocatedSelection,
      ∀ A ∈ α.source, α.label A ≠ A.complement := by
  intro α hα A hA
  obtain ⟨i, rfl⟩ := d.mem_relocatedSelection_iff.1 hα
  exact d.relocated_labels_noncomplement i A hA

theorem relocatedSelection_profiles_distinct
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    ∀ α ∈ d.relocatedSelection,
      ∀ β ∈ d.relocatedSelection,
        α ≠ β →
          α.canonicalGroundOrbitPairProfile ≠
            β.canonicalGroundOrbitPairProfile := by
  intro α hα β hβ hαβ
  obtain ⟨i, rfl⟩ := d.mem_relocatedSelection_iff.1 hα
  obtain ⟨j, rfl⟩ := d.mem_relocatedSelection_iff.1 hβ
  exact d.canonical_ground_orbit_profiles_pairwise_distinct i j (by
    intro hij
    apply hαβ
    cases hij
    rfl)

/-- The bi-XOR relocated family itself is a finite named-meet-recovers
selection. -/
noncomputable def biRelocatedSelectionData
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    PrefixXorActiveOverlaySelection (n := n) G where
  selected := d.relocatedSelection
  meet_recovers := d.selection.biRelocatedSelection_meet_recovers
    d.sourceMask d.targetMask d.biXorOffsetNoLoop

/-- Honest zero mask fed to the existing single-XOR overlay producer after the
bi-XOR relocation has already been materialized. -/
abbrev zeroMask
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    d.biRelocatedSelectionData.Mask :=
  d.biRelocatedSelectionData.zeroMask

theorem zeroRelocatedSelection_eq
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    d.biRelocatedSelectionData.relocatedSelection d.zeroMask =
      d.relocatedSelection := by
  simpa [BiXorGroundOrbitProfilePackableBasis.zeroMask,
    biRelocatedSelectionData, relocatedSelection] using
    (PrefixXorActiveOverlaySelection.relocatedSelection_zeroMask_eq_selected
      (s := d.biRelocatedSelectionData))

/-- Convert the honest independent bi-XOR bundle into the existing
ground-orbit profile overlay producer by reusing the already relocated family
and giving the producer the fully-fixed zero mask. -/
noncomputable def toGroundOrbitProfilePrefixOverlayData
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    GroundOrbitProfilePrefixOverlayData (n := n) G where
  selection := d.biRelocatedSelectionData
  mask := d.zeroMask
  relocated_sources_disjoint := by
    intro i j hij
    have hDisj :
        Disjoint i.1.source j.1.source :=
      d.relocatedSelection_sourcePairwiseDisjoint
        i.1 ((Finset.mem_toList).2 i.2)
        j.1 ((Finset.mem_toList).2 j.2)
        (by
          intro hEq
          apply hij
          exact Subtype.ext hEq)
    simpa [BiXorGroundOrbitProfilePackableBasis.zeroMask] using hDisj
  relocated_noncomplement := by
    intro α hα A hA
    have hα' : α ∈ d.relocatedSelection := by
      simpa [d.zeroRelocatedSelection_eq] using hα
    exact d.relocatedSelection_noncomplement α hα' A hA
  relocated_profiles_distinct := by
    intro α hα β hβ hαβ
    have hα' : α ∈ d.relocatedSelection := by
      simpa [d.zeroRelocatedSelection_eq] using hα
    have hβ' : β ∈ d.relocatedSelection := by
      simpa [d.zeroRelocatedSelection_eq] using hβ
    exact d.relocatedSelection_profiles_distinct α hα' β hβ' hαβ

abbrev compiledMap
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    BoolSeq n → BoolSeq n :=
  d.toGroundOrbitProfilePrefixOverlayData.compiledMap

theorem exact_symmetry
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    Sym d.compiledMap = G :=
  d.toGroundOrbitProfilePrefixOverlayData.exact_symmetry

theorem fpf
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    FixedPointFree d.compiledMap :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf

theorem fpfRepresentable
    (d : BiXorGroundOrbitProfilePackableBasis (n := n) G) :
    FPFRepresentable G :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf_representable

end BiXorGroundOrbitProfilePackableBasis

/-- Explicit existence of an independent bi-XOR ground-orbit-profile packable
basis tied to the canonical finite selection extracted from `KActExact`. -/
def ExistsBiXorGroundOrbitProfilePackableBasisOfKActExact
    [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hK : KActExact G) : Prop :=
  ∃ d : BiXorGroundOrbitProfilePackableBasis (n := n) G,
    d.selection =
      PrefixXorActiveOverlaySelection.ofKActExact (n := n) (G := G) hK

/-- Direct bridge: exact action plus an explicit independent bi-XOR
ground-orbit-profile packable witness yields fixed-point-free
representability. -/
theorem fpfRepresentable_of_kActExact_of_existsBiXorGroundOrbitProfilePackableBasis
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (hPack : ExistsBiXorGroundOrbitProfilePackableBasisOfKActExact
      (n := n) (G := G) hK) :
    FPFRepresentable G := by
  rcases hPack with ⟨d, _⟩
  exact d.fpfRepresentable

end

end PermGroupBoolean.Q2fpf
