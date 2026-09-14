import PermGroupBoolean.Q2fpf.GroundOrbitProfilePrefixOverlay

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- Packable active basis payload for the ground-orbit profile endpoint,
centered on a finite named-meet-recovers selection and fully-fixed masks. -/
structure GroundOrbitProfilePackableBasis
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
  canonical_ground_orbit_profiles_pairwise_distinct :
    ∀ α ∈ selection.relocatedSelection mask,
      ∀ β ∈ selection.relocatedSelection mask,
        α ≠ β →
          α.canonicalGroundOrbitPairProfile ≠
            β.canonicalGroundOrbitPairProfile

namespace GroundOrbitProfilePackableBasis

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable [NeZero n]

abbrev relocatedSelection
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    Finset (ActiveFPFLabel G) :=
  d.selection.relocatedSelection d.mask

private theorem selected_label_noncomplement
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    ∀ α ∈ d.relocatedSelection,
      ∀ A ∈ α.source, α.label A ≠ A.complement := by
  intro α hα A hA
  exact (d.selected_labels_pairwise_noncomplement α hα α hα).1 A hA

/-- Convert packable active basis data into the automatic ground-orbit profile
prefix-overlay producer input. -/
noncomputable def toGroundOrbitProfilePrefixOverlayData
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    GroundOrbitProfilePrefixOverlayData (n := n) G where
  selection := d.selection
  mask := d.mask
  relocated_sources_disjoint := d.relocated_sources_pairwise_disjoint
  relocated_noncomplement := d.selected_label_noncomplement
  relocated_profiles_distinct :=
    d.canonical_ground_orbit_profiles_pairwise_distinct

theorem exact_symmetry
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    Sym d.toGroundOrbitProfilePrefixOverlayData.compiledMap = G :=
  d.toGroundOrbitProfilePrefixOverlayData.exact_symmetry

theorem fpf
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    FixedPointFree d.toGroundOrbitProfilePrefixOverlayData.compiledMap :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf

theorem fpfRepresentable
    (d : GroundOrbitProfilePackableBasis (n := n) G) :
    FPFRepresentable G :=
  d.toGroundOrbitProfilePrefixOverlayData.fpf_representable

end GroundOrbitProfilePackableBasis

/-- Explicit existence of a ground-orbit-profile packable active basis tied to
the canonical finite selection extracted from `KActExact`. -/
def ExistsGroundOrbitProfilePackableBasisOfKActExact
    [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hK : KActExact G) : Prop :=
  ∃ d : GroundOrbitProfilePackableBasis (n := n) G,
    d.selection =
      PrefixXorActiveOverlaySelection.ofKActExact (n := n) (G := G) hK

/-- Direct bridge: exact action plus an explicit ground-orbit-profile
packable-selection witness yields fixed-point-free representability. -/
theorem fpfRepresentable_of_kActExact_of_existsGroundOrbitProfilePackableBasis
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hK : KActExact G)
    (hPack : ExistsGroundOrbitProfilePackableBasisOfKActExact
      (n := n) (G := G) hK) :
    FPFRepresentable G := by
  rcases hPack with ⟨d, _⟩
  exact d.fpfRepresentable

end

end PermGroupBoolean.Q2fpf
