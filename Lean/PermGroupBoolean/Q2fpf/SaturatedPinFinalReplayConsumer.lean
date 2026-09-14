import PermGroupBoolean.Q2fpf.FullOwnerUnarySelector
import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Final replay failure for one concrete minimal-proper-overgroup owner on the
final patched nowhere-zero map. -/
structure FinalFailedEquation
    (G : Subgroup (Equiv.Perm (Fin n)))
    (patchedMap : NowhereZeroGMap G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) where
  permutationOwner : Equiv.Perm (Fin n)
  permutationOwner_mem_overgroup : permutationOwner ∈ owner.1
  permutationOwner_not_mem_exactGroup : permutationOwner ∉ G
  row : BoolSeq n
  covariance_failure :
    patchedMap (row.rightAct permutationOwner) ≠
      (patchedMap row).rightAct permutationOwner

namespace FinalFailedEquation

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {patchedMap : NowhereZeroGMap G}
variable {owner : FullOwnerUnarySelectorOwner (n := n) G}

theorem permutationOwner_not_mem_symm
    (d : FinalFailedEquation (n := n) G patchedMap owner) :
    d.permutationOwner ∉ Sym patchedMap.toFun :=
  not_mem_Sym_of_covariance_failure d.covariance_failure

theorem patchedMap_not_mem_owner_overgroupEvent
    (d : FinalFailedEquation (n := n) G patchedMap owner) :
    patchedMap ∉ overgroupEvent (n := n) (G := G) owner.1 := by
  intro hEvent
  exact d.permutationOwner_not_mem_symm
    (IsGMap.le_Sym hEvent d.permutationOwner_mem_overgroup)

end FinalFailedEquation

/-- Consumer core: concrete final replay at every minimal proper overgroup owner
excludes the final patched map from every minimal overgroup event. -/
theorem not_mem_minimalProperOvergroupEventUnion_of_forall_finalFailedEquation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (patchedMap : NowhereZeroGMap G)
    (hFinal :
      ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
        FinalFailedEquation (n := n) G patchedMap owner) :
    patchedMap ∉ minimalProperOvergroupEventUnion (n := n) G := by
  intro hMem
  rcases (mem_minimalProperOvergroupEventUnion_iff
      (n := n) (G := G) (t := patchedMap)).1 hMem with
    ⟨H, hHmin, hEvent⟩
  let owner : FullOwnerUnarySelectorOwner (n := n) G :=
    ⟨H, (mem_fullOwnerUnarySelectorInventory_iff
      (n := n) (G := G) (H := H)).2 hHmin⟩
  exact (hFinal owner).patchedMap_not_mem_owner_overgroupEvent hEvent

/-- Consumer endpoint: the final patched map has exact symmetry `G`. -/
theorem symm_eq_of_forall_finalFailedEquation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (patchedMap : NowhereZeroGMap G)
    (hFinal :
      ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
        FinalFailedEquation (n := n) G patchedMap owner) :
    Sym patchedMap.toFun = G :=
  (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
    (n := n) (G := G) (t := patchedMap)).1 <|
    not_mem_minimalProperOvergroupEventUnion_of_forall_finalFailedEquation
      (n := n) patchedMap hFinal

/-- Consumer endpoint: exact symmetry of the final patched map yields FPF. -/
theorem fpfRepresentable_of_forall_finalFailedEquation
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (patchedMap : NowhereZeroGMap G)
    (hFinal :
      ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
        FinalFailedEquation (n := n) G patchedMap owner) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact ⟨⟨patchedMap,
    symm_eq_of_forall_finalFailedEquation (n := n) patchedMap hFinal⟩⟩

/-- Final replay packaging for one saturated mixed-pin fibre:
1. representative owners chosen on the fibre;
2. explicit final replay for owners not covered by those representatives. -/
structure SaturatedMixedPinFibreData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (patchedMap : NowhereZeroGMap G)
    (q : SourceOrbitQuotient (n := n) G) where
  representativeOwner :
    LocalFactor (n := n) G q →
      FullOwnerUnarySelectorOwner (n := n) G
  representativeFinalReplay :
    ∀ pin : LocalFactor (n := n) G q,
      FinalFailedEquation (n := n) G patchedMap (representativeOwner pin)
  externalFinalReplay :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      owner ∉ Set.range representativeOwner →
        FinalFailedEquation (n := n) G patchedMap owner

namespace SaturatedMixedPinFibreData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {patchedMap : NowhereZeroGMap G}
variable {q : SourceOrbitQuotient (n := n) G}

/-- Aggregation: representative replay plus explicit external replay covers all
minimal proper overgroup owners. -/
noncomputable def forall_finalFailedEquation
    (d : SaturatedMixedPinFibreData (n := n) G patchedMap q) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G patchedMap owner := by
  classical
  intro owner
  by_cases hCovered : owner ∈ Set.range d.representativeOwner
  · exact
      (Classical.choose_spec hCovered) ▸
        d.representativeFinalReplay (Classical.choose hCovered)
  · exact d.externalFinalReplay owner hCovered

/-- Endpoint inherited from the aggregated final replay coverage. -/
theorem symm_eq
    (d : SaturatedMixedPinFibreData (n := n) G patchedMap q) :
    Sym patchedMap.toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n) patchedMap d.forall_finalFailedEquation

/-- FPF endpoint inherited from the aggregated final replay coverage. -/
theorem fpfRepresentable
    [NeZero n]
    (d : SaturatedMixedPinFibreData (n := n) G patchedMap q) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n) patchedMap d.forall_finalFailedEquation

end SaturatedMixedPinFibreData

end PermGroupBoolean.Q2fpf
