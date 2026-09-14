import PermGroupBoolean.Q2fpf.GroundOrbitProfilePrefixOverlay
import PermGroupBoolean.Q2fpf.GroundOrbitFinPartitionData

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

noncomputable local instance instDecidableEqActiveFPFLabel
    (G : Subgroup (Equiv.Perm (Fin n))) :
    DecidableEq (ActiveFPFLabel G) :=
  Classical.decEq _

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

private theorem xorOffsetActiveLabel_zero_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    xorOffsetActiveLabel α BoolSeq.zero (zero_in_fullyFixed G) = α := by
  apply activeFPFLabel_ext_source_label
  · simp [xorOffsetActiveLabel_source]
  · funext x
    simp [xorOffsetActiveLabel]

/-- Honest caller-certified cyclic-orbit synchronization compiler input.

This is intentionally a caller-data interface (not the future canonical
construction): callers provide concrete successor-lane / phase-lane labels plus
their geometric provenance and the merged-family semantic guarantees. -/
structure CyclicOrbitSynchronizationCompilerData
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  orbitPartition : GroundOrbitFinPartitionData G

  cycleSuccessor : Equiv.Perm (Fin n)
  cycleSuccessor_preserves_blockIndex :
    ∀ p, orbitPartition.blockIndex (cycleSuccessor p) = orbitPartition.blockIndex p
  cycleSuccessor_block_cyclic :
    ∀ b : Fin orbitPartition.m, ∀ p q : Fin n,
      orbitPartition.blockIndex p = b →
        orbitPartition.blockIndex q = b →
          ∃ k : Nat, (cycleSuccessor ^ k) p = q

  successorLaneSize : ℕ
  successorOrbit : Fin successorLaneSize → Fin orbitPartition.m
  successorLabel : Fin successorLaneSize → ActiveFPFLabel G
  successor_row_provenance :
    ∀ i A, A ∈ (successorLabel i).source →
      ∃ p : Fin n,
        A p = true ∧
          orbitPartition.blockIndex p = successorOrbit i ∧
            (successorLabel i).label A (cycleSuccessor p) = true

  phaseLaneSize : ℕ
  phaseSourceOrbit : Fin phaseLaneSize → Fin orbitPartition.m
  phaseTargetOrbit : Fin phaseLaneSize → Fin orbitPartition.m
  phaseLabel : Fin phaseLaneSize → ActiveFPFLabel G
  phase_cross_orbit :
    ∀ i, phaseSourceOrbit i ≠ phaseTargetOrbit i
  phase_row_provenance :
    ∀ i A, A ∈ (phaseLabel i).source →
      ∃ p q : Fin n,
        A p = true ∧
          orbitPartition.blockIndex p = phaseSourceOrbit i ∧
            (phaseLabel i).label A q = true ∧
              orbitPartition.blockIndex q = phaseTargetOrbit i

  combined_sources_pairwise_disjoint :
    ∀ α ∈ ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel)),
      ∀ β ∈ ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel)),
        α ≠ β → Disjoint α.source β.source
  combined_noncomplement :
    ∀ α ∈ ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel)),
      ∀ A ∈ α.source, α.label A ≠ A.complement
  combined_profiles_distinct :
    ∀ α ∈ ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel)),
      ∀ β ∈ ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel)),
        α ≠ β →
          α.canonicalGroundOrbitPairProfile ≠ β.canonicalGroundOrbitPairProfile
  combined_namedMeetRecovers :
    namedMeetRecovers G
      ((Finset.univ.image successorLabel) ∪ (Finset.univ.image phaseLabel))

namespace CyclicOrbitSynchronizationCompilerData

variable [NeZero n]
variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Explicit successor-lane index. -/
abbrev SuccessorIndex
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :=
  Fin d.successorLaneSize

/-- Explicit cross-orbit phase-lane index. -/
abbrev PhaseIndex
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :=
  Fin d.phaseLaneSize

/-- Tagged merged index preserving lane provenance. -/
abbrev CombinedIndex
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :=
  Sum d.SuccessorIndex d.PhaseIndex

/-- Finite successor-lane image family. -/
def successorFamily
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  Finset.univ.image d.successorLabel

/-- Finite phase-synchronization-lane image family. -/
def phaseFamily
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  Finset.univ.image d.phaseLabel

/-- Merged finite family compiled from successor + phase lane images. -/
def combinedFamily
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.successorFamily ∪ d.phaseFamily

/-- Tagged merged label lookup preserving which lane an entry came from. -/
def combinedLabel
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    d.CombinedIndex → ActiveFPFLabel G
  | Sum.inl i => d.successorLabel i
  | Sum.inr i => d.phaseLabel i

theorem combinedLabel_mem_combinedFamily
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G)
    (i : d.CombinedIndex) :
    d.combinedLabel i ∈ d.combinedFamily := by
  classical
  cases i with
  | inl si =>
      exact (Finset.mem_union).2 <| Or.inl <|
        (Finset.mem_image).2 ⟨si, (Finset.mem_univ si), rfl⟩
  | inr pi =>
      exact (Finset.mem_union).2 <| Or.inr <|
        (Finset.mem_image).2 ⟨pi, (Finset.mem_univ pi), rfl⟩

/-- Image de-duplication bridge: every merged-family member has some tagged
source index, so callers can reason by index provenance directly. -/
theorem mem_combinedFamily_iff_exists_index
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G)
    {α : ActiveFPFLabel G} :
    α ∈ d.combinedFamily ↔
      ∃ i : d.CombinedIndex, d.combinedLabel i = α := by
  classical
  constructor
  · intro hα
    rcases (Finset.mem_union).1 (by simpa [combinedFamily] using hα) with hSucc | hPhase
    · rcases Finset.mem_image.mp hSucc with ⟨i, -, hi⟩
      exact ⟨Sum.inl i, hi⟩
    · rcases Finset.mem_image.mp hPhase with ⟨i, -, hi⟩
      exact ⟨Sum.inr i, hi⟩
  · rintro ⟨i, rfl⟩
    exact d.combinedLabel_mem_combinedFamily i

theorem combinedFamily_sources_pairwise_disjoint
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    ∀ α ∈ d.combinedFamily, ∀ β ∈ d.combinedFamily,
      α ≠ β → Disjoint α.source β.source := by
  simpa [combinedFamily, successorFamily, phaseFamily] using
    d.combined_sources_pairwise_disjoint

theorem combinedFamily_noncomplement
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    ∀ α ∈ d.combinedFamily, ∀ A ∈ α.source, α.label A ≠ A.complement := by
  simpa [combinedFamily, successorFamily, phaseFamily] using
    d.combined_noncomplement

theorem combinedFamily_profiles_distinct
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    ∀ α ∈ d.combinedFamily, ∀ β ∈ d.combinedFamily, α ≠ β →
      α.canonicalGroundOrbitPairProfile ≠ β.canonicalGroundOrbitPairProfile := by
  simpa [combinedFamily, successorFamily, phaseFamily] using
    d.combined_profiles_distinct

theorem combinedFamily_namedMeetRecovers
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    namedMeetRecovers G d.combinedFamily := by
  simpa [combinedFamily, successorFamily, phaseFamily] using
    d.combined_namedMeetRecovers

theorem cycleSuccessor_pow_preserves_blockIndex
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G)
    (k : Nat) (p : Fin n) :
    d.orbitPartition.blockIndex ((d.cycleSuccessor ^ k) p) =
      d.orbitPartition.blockIndex p := by
  revert p
  induction k with
  | zero =>
      intro p
      simp
  | succ k ih =>
      intro p
      calc
        d.orbitPartition.blockIndex ((d.cycleSuccessor ^ (Nat.succ k)) p)
            = d.orbitPartition.blockIndex ((d.cycleSuccessor ^ k) (d.cycleSuccessor p)) := by
                simp [pow_succ]
        _ = d.orbitPartition.blockIndex (d.cycleSuccessor p) := ih (d.cycleSuccessor p)
        _ = d.orbitPartition.blockIndex p := d.cycleSuccessor_preserves_blockIndex p

/-- Lift the merged family into the existing prefix-XOR selection interface.
The meet witness is inherited from `combined_namedMeetRecovers`. -/
def selection
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    PrefixXorActiveOverlaySelection (n := n) G where
  selected := d.combinedFamily
  meet_recovers := d.combinedFamily_namedMeetRecovers

/-- Honest zero-mask adapter (no relocation): this only plugs a precompiled
family into the existing producer endpoint. -/
abbrev zeroMask
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    d.selection.Mask :=
  fun _ => ⟨BoolSeq.zero, zero_in_fullyFixed G⟩

@[simp] theorem relocatedLabel_zeroMask_eq
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G)
    (i : d.selection.Index) :
    d.selection.relocatedLabel d.zeroMask i = i.1 := by
  change xorOffsetActiveLabel i.1 BoolSeq.zero (zero_in_fullyFixed G) = i.1
  exact xorOffsetActiveLabel_zero_eq i.1

theorem relocatedSelection_zeroMask_eq_combinedFamily
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    d.selection.relocatedSelection d.zeroMask = d.combinedFamily := by
  classical
  ext α
  constructor
  · intro hα
    obtain ⟨i, hi⟩ := (d.selection.mem_relocatedSelection_iff d.zeroMask).1 hα
    have hEq : i.1 = α := by
      simpa using hi
    simpa [hEq] using i.2
  · intro hα
    let i : d.selection.Index := ⟨α, hα⟩
    have hi :
        d.selection.relocatedLabel d.zeroMask i ∈
          d.selection.relocatedSelection d.zeroMask :=
      d.selection.relocatedLabel_mem_relocatedSelection d.zeroMask i
    simpa [i] using hi

/-- Feed the merged cyclic-synchronization family into the existing
ground-orbit profile endpoint through a transparent zero-mask adapter. -/
def toGroundOrbitProfilePrefixOverlayData
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    GroundOrbitProfilePrefixOverlayData (n := n) G where
  selection := d.selection
  mask := d.zeroMask
  relocated_sources_disjoint := by
    intro i j hij
    have hDisj : Disjoint i.1.source j.1.source :=
      d.combinedFamily_sources_pairwise_disjoint i.1 i.2 j.1 j.2 (by
        intro hEq
        apply hij
        exact Subtype.ext hEq)
    simpa [zeroMask, PrefixXorActiveOverlaySelection.relocatedLabel,
      xorOffsetActiveLabel_source] using hDisj
  relocated_noncomplement := by
    intro α hα A hA
    have hα' : α ∈ d.combinedFamily := by
      simpa [d.relocatedSelection_zeroMask_eq_combinedFamily] using hα
    exact d.combinedFamily_noncomplement α hα' A hA
  relocated_profiles_distinct := by
    intro α hα β hβ hNe
    have hα' : α ∈ d.combinedFamily := by
      simpa [d.relocatedSelection_zeroMask_eq_combinedFamily] using hα
    have hβ' : β ∈ d.combinedFamily := by
      simpa [d.relocatedSelection_zeroMask_eq_combinedFamily] using hβ
    exact d.combinedFamily_profiles_distinct α hα' β hβ' hNe

/-- Final map compiled by the cyclic-orbit synchronization caller-data
interface. -/
abbrev compiledMap
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    BoolSeq n → BoolSeq n :=
  d.toGroundOrbitProfilePrefixOverlayData.compiledMap

theorem compiledMap_symm_eq
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    Sym d.compiledMap = G :=
  d.toGroundOrbitProfilePrefixOverlayData.exact_symmetry

theorem compiledMap_fixedPointFree
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    FixedPointFree d.compiledMap :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf

theorem compiledMap_fpfRepresentable
    (d : CyclicOrbitSynchronizationCompilerData (n := n) G) :
    FPFRepresentable G :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf_representable

end CyclicOrbitSynchronizationCompilerData

end

end PermGroupBoolean.Q2fpf
