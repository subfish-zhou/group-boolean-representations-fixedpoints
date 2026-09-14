import PermGroupBoolean.Q2fpf.AllGroundOrbitRegularPrefix
import PermGroupBoolean.Q2fpf.RegularActionMarkerEndpoint
import PermGroupBoolean.Q2nono.StructuralLift_Cayley

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N n m : ℕ}

/-- Transporting a subgroup along an equivalence and then back along its inverse
recovers the original subgroup. -/
theorem transportSubgroup_symm_eq
    (e : Fin n ≃ Fin m) (G : Subgroup (GroundPerm n)) :
    transportSubgroup e.symm (transportSubgroup e G) = G := by
  ext σ
  rw [mem_transportSubgroup_iff]
  change e.permCongr σ ∈ transportSubgroup e G ↔ σ ∈ G
  rw [mem_transportSubgroup_iff]
  have hperm : e.symm.permCongr (e.permCongr σ) = σ := by
    ext i
    simp [Equiv.permCongr_def]
  simp [hperm]

namespace IsRegularPermutationSubgroup

/-- Actual regularity is preserved when the subgroup action is transported
across a coordinate equivalence. -/
theorem transport
    (e : Fin n ≃ Fin m) {G : Subgroup (GroundPerm n)}
    (hreg : IsRegularPermutationSubgroup G) :
    IsRegularPermutationSubgroup (transportSubgroup e G) := by
  refine ⟨e (IsRegularPermutationSubgroup.root (G := G) hreg), ?_⟩
  intro j
  rcases IsRegularPermutationSubgroup.root_regular (G := G) hreg (e.symm j) with
    ⟨g, hg, huniq⟩
  refine ⟨⟨e.permCongr (g : GroundPerm n), ⟨(g : GroundPerm n), g.2, rfl⟩⟩, ?_, ?_⟩
  · simpa using congrArg e hg
  · intro τ hτ
    let σ : G := ⟨(e.permCongrHom).symm (τ : GroundPerm m), by
      simpa using (mem_transportSubgroup_iff e G (τ : GroundPerm m)).1 τ.2⟩
    have hτσ : (τ : GroundPerm m) = e.permCongr (σ : GroundPerm n) := by
      change τ.1 = e.permCongr ((e.permCongrHom).symm τ.1)
      simpa [σ] using ((e.permCongrHom).apply_symm_apply τ.1).symm
    have hσroot :
        (σ : GroundPerm n) (IsRegularPermutationSubgroup.root (G := G) hreg) = e.symm j := by
      have h := congrArg e.symm hτ
      rw [hτσ] at h
      simpa using h
    have hσg : σ = g := huniq σ hσroot
    apply Subtype.ext
    rw [hτσ]
    exact congrArg (fun x : G => e.permCongr (x : GroundPerm n)) hσg

/-- Actual regularity can be pulled back from the transported coordinate
action. -/
theorem of_transport
    (e : Fin n ≃ Fin m) {G : Subgroup (GroundPerm n)}
    (hreg : IsRegularPermutationSubgroup (transportSubgroup e G)) :
    IsRegularPermutationSubgroup G := by
  have hback :
      IsRegularPermutationSubgroup
        (transportSubgroup e.symm (transportSubgroup e G)) :=
    transport e.symm hreg
  simpa [transportSubgroup_symm_eq e G] using hback

end IsRegularPermutationSubgroup

private def emptyRightEquiv (N : ℕ) :
    Fin N ≃ RightSubtype (∅ : Set (Fin N)) where
  toFun := fun i => ⟨i, by simp⟩
  invFun := fun i => i.1
  left_inv := by intro i; rfl
  right_inv := by intro i; cases i; rfl

private theorem emptyRestrictionImage_eq_transportSubgroup
    (G : Subgroup (GroundPerm N)) :
    B G (∅ : Set (Fin N)) (by
      intro g i
      simp) =
      transportSubgroup ((emptyRightEquiv N).trans (rightChart (∅ : Set (Fin N)))) G := by
  ext τ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, by
      ext i
      simp [rightRestrictionHom, rightSubtypeHom, rightSubtypePerm, emptyRightEquiv]⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, by
      ext i
      simp [rightRestrictionHom, rightSubtypeHom, rightSubtypePerm, emptyRightEquiv]⟩

private theorem neZero_of_groundOrbit_m_eq_one
    (G : Subgroup (GroundPerm N))
    (hOne : (groundOrbitFinPartitionData G).m = 1) :
    NeZero N := by
  let b : Fin (groundOrbitFinPartitionData G).m := hOne ▸ (0 : Fin 1)
  rcases (groundOrbitFinPartitionData G).block_nonempty b with ⟨i, _⟩
  have hpos : 0 < N :=
    lt_of_lt_of_le (Nat.zero_lt_succ i.1) (Nat.succ_le_of_lt i.isLt)
  exact ⟨Nat.ne_of_gt hpos⟩

private theorem canonicalGroundOrbit_eq_univ_of_m_eq_one
    (G : Subgroup (GroundPerm N))
    (hOne : (groundOrbitFinPartitionData G).m = 1)
    (b : Fin (groundOrbitFinPartitionData G).m) :
    canonicalGroundOrbit G b = Set.univ := by
  ext i
  change i ∈ (groundOrbitFinPartitionData G).block b ↔ True
  rw [(groundOrbitFinPartitionData G).mem_block_iff]
  constructor
  · intro _
    trivial
  · intro _
    apply Fin.ext
    have hi := ((groundOrbitFinPartitionData G).blockIndex i).isLt
    have hb := b.isLt
    omega

/-- If the canonical ground-orbit partition has only one block and the unique
restriction image is regular, then the original subgroup is already a regular
permutation subgroup. -/
theorem oneGroundOrbit_regular
    (G : Subgroup (GroundPerm N))
    (hOne : (groundOrbitFinPartitionData G).m = 1)
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    IsRegularPermutationSubgroup G := by
  letI : NeZero N := neZero_of_groundOrbit_m_eq_one G hOne
  let b : Fin (groundOrbitFinPartitionData G).m := hOne ▸ (0 : Fin 1)
  have hRestr := hAll b
  have hEmpty :
      (canonicalGroundOrbit G b)ᶜ = (∅ : Set (Fin N)) := by
    ext i
    simp [canonicalGroundOrbit_eq_univ_of_m_eq_one G hOne b]
  have hEmptyStable :
      ∀ g : G, ∀ i : Fin N,
        i ∈ (∅ : Set (Fin N)) ↔ g.1 i ∈ (∅ : Set (Fin N)) := by
    intro g i
    simp
  have hEmptyReg : IsRegularPermutationSubgroup (B G (∅ : Set (Fin N)) hEmptyStable) :=
    (isRegular_B_congr G
      (canonicalGroundOrbit_compl_stable G b)
      hEmptyStable
      hEmpty).1 hRestr
  let e : Fin N ≃ Fin (rightCard (∅ : Set (Fin N))) :=
    (emptyRightEquiv N).trans (rightChart (∅ : Set (Fin N)))
  have hTransportReg : IsRegularPermutationSubgroup (transportSubgroup e G) := by
    rw [← emptyRestrictionImage_eq_transportSubgroup (G := G)]
    exact hEmptyReg
  exact IsRegularPermutationSubgroup.of_transport e hTransportReg

/-- The one-ground-orbit regular base case directly yields a marker-endpoint
FPF datum through the canonical regular-action endpoint API. -/
noncomputable def oneGroundOrbitMarkerEndpointFPFDatum
    (G : Subgroup (GroundPerm N))
    (hOne : (groundOrbitFinPartitionData G).m = 1)
    (hAll : AllGroundOrbitRestrictionsRegular G) :
    MarkerEndpointFPFDatum G :=
  regularActionMarkerEndpointFPFDatumCanonical G
    (oneGroundOrbit_regular G hOne hAll)

end

end PermGroupBoolean.Q2fpf
