import PermGroupBoolean.Q2fpf.AllGroundOrbitRegularPrefixInheritance
import PermGroupBoolean.Q2fpf.MarkerEndpointTransport

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- Source-side hypothesis saying that every actual ground-orbit restriction
image carries full marker-endpoint-FPF datum. -/
def AllGroundOrbitRestrictionsMarker
    (G : Subgroup (GroundPerm N)) :=
  ∀ b : Fin (groundOrbitFinPartitionData G).m,
    MarkerEndpointFPFDatum (groundOrbitRestrictionImage G b)

/-- Marker-endpoint-FPF data transport across an explicit pointwise
intertwining equivalence of permutation actions, from `ψ.range` back to
`φ.range`. -/
noncomputable def markerEndpointFPFDatum_range_of_equivariant
    {K : Type*} [Group K] {n₁ n₂ : ℕ}
    (φ : K →* Equiv.Perm (Fin n₁))
    (ψ : K →* Equiv.Perm (Fin n₂))
    (e : Fin n₁ ≃ Fin n₂)
    (he : ∀ g x, e (φ g x) = ψ g (e x))
    (hmarker : MarkerEndpointFPFDatum ψ.range) :
    MarkerEndpointFPFDatum φ.range := by
  let dTransport :
      MarkerEndpointFPFDatum
        (BooleanQ2.StructuralLift.transportSubgroup e.symm ψ.range) :=
    MarkerEndpointFPFDatum.transport e.symm hmarker
  have hconj : ∀ g : K, e.permCongr (φ g) = ψ g := by
    intro g
    apply Equiv.ext
    intro x
    simpa using he g (e.symm x)
  have hperm :
      ∀ τ : Equiv.Perm (Fin n₁),
        ((e.symm).permCongrHom).symm τ = e.permCongr τ := by
    intro τ
    apply (e.symm).permCongrHom.injective
    simp
  have hSub :
      BooleanQ2.StructuralLift.transportSubgroup e.symm ψ.range = φ.range := by
    ext τ
    constructor
    · intro hτ
      have hτ' :
          ((e.symm).permCongrHom).symm τ ∈ ψ.range := by
        exact (BooleanQ2.StructuralLift.mem_transportSubgroup_iff
          e.symm ψ.range τ).1 hτ
      rcases hτ' with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply e.permCongr.injective
      calc
        e.permCongr (φ g) = ψ g := hconj g
        _ = ((e.symm).permCongrHom).symm τ := hg
        _ = e.permCongr τ := hperm τ
    · intro hτ
      rcases hτ with ⟨g, hg⟩
      rw [BooleanQ2.StructuralLift.mem_transportSubgroup_iff e.symm ψ.range τ]
      refine ⟨g, ?_⟩
      calc
        ψ g = e.permCongr (φ g) := (hconj g).symm
        _ = e.permCongr τ := by rw [hg]
        _ = ((e.symm).permCongrHom).symm τ := (hperm τ).symm
  exact MarkerEndpointFPFDatum.transportEq hSub dTransport

/-- Every canonical prefix inherits marker-endpoint-FPF data on all of its
actual ground-orbit restriction images. -/
noncomputable def leftPrefix_allGroundOrbitRestrictionsMarker
    (G : Subgroup (GroundPerm N))
    (hmarker : AllGroundOrbitRestrictionsMarker G)
    (k : ℕ) (hk : k ≤ (groundOrbitFinPartitionData G).m) :
    AllGroundOrbitRestrictionsMarker
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) := by
  intro b
  rw [leftPrefix_groundOrbitRestrictionImage_eq_range_comp G k b]
  apply markerEndpointFPFDatum_range_of_equivariant
    (((rightRestrictionHom
      (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k))
      (canonicalGroundOrbit
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)ᶜ
      (canonicalGroundOrbit_compl_stable
        (A G (groundOrbitPrefix G k) (groundOrbitPrefix_stable G k)) b)).comp
      (leftRestrictionHom G (groundOrbitPrefix G k)
        (groundOrbitPrefix_stable G k)).rangeRestrict))
    (rightRestrictionHom G
      (canonicalGroundOrbit G
        (leftPrefixGroundOrbitOriginalLabel G k hk b))ᶜ
      (canonicalGroundOrbit_compl_stable G
        (leftPrefixGroundOrbitOriginalLabel G k hk b)))
    (leftPrefixGroundOrbitRestrictionCarrierEquiv G k hk b)
    (leftPrefix_groundOrbitRestrictionHom_intertwines G k hk b)
  exact hmarker (leftPrefixGroundOrbitOriginalLabel G k hk b)

/-- In particular, the canonical prefix before the last ground orbit inherits
marker-endpoint-FPF data on all of its actual ground-orbit restriction
images. -/
noncomputable def leftPredPrefix_allGroundOrbitRestrictionsMarker [NeZero N]
    (G : Subgroup (GroundPerm N))
    (hmarker : AllGroundOrbitRestrictionsMarker G) :
    AllGroundOrbitRestrictionsMarker
      (A G
        (groundOrbitPrefix G ((groundOrbitFinPartitionData G).m - 1))
        (groundOrbitPrefix_stable G _)) := by
  apply leftPrefix_allGroundOrbitRestrictionsMarker G hmarker
  omega

end

end PermGroupBoolean.Q2fpf
