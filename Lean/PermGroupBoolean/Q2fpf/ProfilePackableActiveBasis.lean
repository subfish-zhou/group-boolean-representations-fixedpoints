import PermGroupBoolean.Q2fpf.PairProfileSeparatedPrefixOverlay

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Packable active basis payload centered on a finite named-meet-recovers
selection and fully-fixed masks, together with the three geometric/profile
separation requirements used by the pair-profile overlay endpoint. -/
structure ProfilePackableActiveBasis
    [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) where
  selection : PrefixXorActiveOverlaySelection (n := n) G
  mask : selection.Mask
  relocated_sources_pairwise_disjoint :
    selection.RelocatedSourcesPairwiseDisjoint mask
  selected_labels_pairwise_noncomplement :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ β ∈ selection.relocatedSelection mask,
        (∀ A ∈ α.source, α.label A ≠ A.complement) ∧
        (∀ B ∈ β.source, β.label B ≠ B.complement)
  canonical_profiles_pairwise_distinct :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ β ∈ selection.relocatedSelection mask,
        α ≠ β → α.canonicalPairProfile ≠ β.canonicalPairProfile

namespace ProfilePackableActiveBasis

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

abbrev relocatedSelection
    (d : ProfilePackableActiveBasis (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.relocatedSelection d.mask

private theorem selected_label_noncomplement
    (d : ProfilePackableActiveBasis (n := n) G) :
    ∀ α ∈ d.relocatedSelection,
      ∀ A ∈ α.source, α.label A ≠ A.complement := by
  intro α hα A hA
  exact (d.selected_labels_pairwise_noncomplement α hα α hα).1 A hA

/-- Convert packable active basis data into the automatic pair-profile
prefix-overlay producer input. -/
noncomputable def toPairProfileSeparatedPrefixOverlayData
    (d : ProfilePackableActiveBasis (n := n) G) :
    PairProfileSeparatedPrefixOverlayData (n := n) G where
  selection := d.selection
  mask := d.mask
  relocated_sources_disjoint := d.relocated_sources_pairwise_disjoint
  relocated_noncomplement := d.selected_label_noncomplement
  relocated_profiles_distinct := d.canonical_profiles_pairwise_distinct

theorem exact_symmetry
    (d : ProfilePackableActiveBasis (n := n) G) :
    Sym d.toPairProfileSeparatedPrefixOverlayData.compiledMap = G :=
  d.toPairProfileSeparatedPrefixOverlayData.exact_symmetry

theorem fpf
    (d : ProfilePackableActiveBasis (n := n) G) :
    FixedPointFree d.toPairProfileSeparatedPrefixOverlayData.compiledMap :=
  d.toPairProfileSeparatedPrefixOverlayData.fpf

theorem fpfRepresentable
    (d : ProfilePackableActiveBasis (n := n) G) :
    FPFRepresentable G :=
  d.toPairProfileSeparatedPrefixOverlayData.fpf_representable

end ProfilePackableActiveBasis

/-- Explicit existence of a packable active basis tied to the canonical finite
selection extracted from `KActExact`. -/
def ExistsProfilePackableActiveBasisOfKActExact
    [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hK : KActExact G) : Prop :=
  ∃ d : ProfilePackableActiveBasis (n := n) G,
    d.selection =
      PrefixXorActiveOverlaySelection.ofKActExact (n := n) (G := G) hK

/-- Direct bridge: exact action plus an explicit packable-selection existence
witness yields fixed-point-free representability. -/
theorem fpfRepresentable_of_kActExact_of_existsProfilePackableActiveBasis
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (hPack : ExistsProfilePackableActiveBasisOfKActExact
      (n := n) (G := G) hK) :
    FPFRepresentable G := by
  rcases hPack with ⟨d, _⟩
  exact d.fpfRepresentable

end

end PermGroupBoolean.Q2fpf
