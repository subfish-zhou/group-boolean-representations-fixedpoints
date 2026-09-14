import PermGroupBoolean.Q2fpf.InvariantBinaryPartitionCoordinates
import PermGroupBoolean.Q2fpf.IteratedRegularSubdirect
import PermGroupBoolean.Q2fpf.MarkerEndpointTransport

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- A regular subgroup starts the canonical iterated regular-subdirect
construction, including in the degree-one case. -/
noncomputable def invariantBinaryRegularCanonicalBaseDatum
    (G : Subgroup (CoordinatePerm N))
    (hreg : IsRegularPermutationSubgroup G) :
    IteratedRegularSubdirectData N G :=
  IteratedRegularSubdirectData.baseCanonical G hreg

@[simp] theorem actualRelabelSubgroup_eq_transportSubgroup
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N)) :
    actualRelabelSubgroup G U = transportSubgroup (combinedChart U) G :=
  rfl

@[simp] theorem transport_actualRelabelSubgroup_symm_eq
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N)) :
    transportSubgroup (combinedChart U).symm (actualRelabelSubgroup G U) = G := by
  ext σ
  rw [mem_transportSubgroup_iff]
  change
    (combinedChart U).permCongr σ ∈ actualRelabelSubgroup G U ↔ σ ∈ G
  simp [actualRelabelSubgroup]

/-- The canonical regular-subdirect step on the coordinate subgroup, with all
structural facts supplied by the coordinate module. -/
noncomputable def invariantBinaryRegularCanonicalStepDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    IteratedRegularSubdirectData (leftCard U + rightCard U) (S G U hU) :=
  IteratedRegularSubdirectData.stepCanonical
    (A := A G U hU)
    leftDatum
    (B G U hU)
    hregB
    (S G U hU)
    (S_le_blockDiag G U hU)
    (leftProjection_surjective G U hU)
    (rightProjection_surjective G U hU)

/-- Exact marker-endpoint datum on the canonical coordinate subgroup. -/
noncomputable def invariantBinaryRegularCanonicalMarkerEndpointDatumFromMarker
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum (S G U hU) :=
  let closure :
      BlockDiagonalRegularMarkerClosureData
        (A G U hU) (B G U hU) (S G U hU) :=
    BlockDiagonalRegularMarkerClosureData.mk
      leftDatum
      (IsRegularPermutationSubgroup.root (G := B G U hU) hregB)
      (IsRegularPermutationSubgroup.root_regular (G := B G U hU) hregB)
      (regularActionMarkerEndpointFPFDatumCanonical
        (B G U hU) hregB).toEndpointSwapFPFDatum
      (S_le_blockDiag G U hU)
      (leftProjection_surjective G U hU)
      (rightProjection_surjective G U hU)
  closure.markerEndpointFPFDatum

/-- Exact marker-endpoint datum on the canonical coordinate subgroup, via the
iterated compatibility adapter. -/
noncomputable def invariantBinaryRegularCanonicalMarkerEndpointDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum (S G U hU) :=
  invariantBinaryRegularCanonicalMarkerEndpointDatumFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

/-- The canonical datum rewritten onto the literal subgroup relabeled by
`combinedChart U`. -/
noncomputable def invariantBinaryRegularRelabeledMarkerEndpointDatumFromMarker
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum (actualRelabelSubgroup G U) :=
  (invariantBinaryRegularCanonicalMarkerEndpointDatumFromMarker G U hU
      leftDatum hregB).transportEq
    (actualRelabelSubgroup_eq_S G U hU).symm

/-- The canonical datum rewritten onto the literal subgroup relabeled by
`combinedChart U`, via the iterated compatibility adapter. -/
noncomputable def invariantBinaryRegularRelabeledMarkerEndpointDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum (actualRelabelSubgroup G U) :=
  invariantBinaryRegularRelabeledMarkerEndpointDatumFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

/-- The marker-endpoint datum transported along `(combinedChart U).symm` back
to the original carrier. -/
noncomputable def invariantBinaryRegularActualDatumFromMarker
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum G :=
  ((invariantBinaryRegularRelabeledMarkerEndpointDatumFromMarker G U hU
      leftDatum hregB).transport
    (combinedChart U).symm).transportEq
    (transport_actualRelabelSubgroup_symm_eq G U)

/-- The marker-endpoint datum transported along `(combinedChart U).symm` back
to the original carrier, via the iterated compatibility adapter. -/
noncomputable def invariantBinaryRegularActualDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    MarkerEndpointFPFDatum G :=
  invariantBinaryRegularActualDatumFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

/-- The fixed-point-free Boolean map compiled on the original carrier. -/
noncomputable def invariantBinaryRegularActualMapFromMarker
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    BoolSeq N → BoolSeq N :=
  (invariantBinaryRegularActualDatumFromMarker G U hU leftDatum hregB).map

/-- The fixed-point-free Boolean map compiled on the original carrier, via the
iterated compatibility adapter. -/
noncomputable def invariantBinaryRegularActualMap
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    BoolSeq N → BoolSeq N :=
  invariantBinaryRegularActualMapFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

theorem invariantBinaryRegularActualMapFromMarker_symm_eq
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    Sym (invariantBinaryRegularActualMapFromMarker G U hU leftDatum hregB) = G := by
  simpa [invariantBinaryRegularActualMapFromMarker] using
    (invariantBinaryRegularActualDatumFromMarker G U hU leftDatum hregB).sym_eq

theorem invariantBinaryRegularActualMapFromMarker_fixedPointFree
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    FixedPointFree
      (invariantBinaryRegularActualMapFromMarker G U hU leftDatum hregB) := by
  simpa [invariantBinaryRegularActualMapFromMarker] using
    (invariantBinaryRegularActualDatumFromMarker G U hU leftDatum hregB).fixedPointFree

theorem invariantBinaryRegularActualMap_symm_eq
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    Sym (invariantBinaryRegularActualMap G U hU leftDatum hregB) = G := by
  simpa [invariantBinaryRegularActualMap] using
    invariantBinaryRegularActualMapFromMarker_symm_eq G U hU
      leftDatum.markerEndpointFPFDatum hregB

theorem invariantBinaryRegularActualMap_fixedPointFree
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    FixedPointFree (invariantBinaryRegularActualMap G U hU leftDatum hregB) := by
  simpa [invariantBinaryRegularActualMap] using
    invariantBinaryRegularActualMapFromMarker_fixedPointFree G U hU
      leftDatum.markerEndpointFPFDatum hregB

theorem invariantBinaryRegular_fpfRepresentableFromMarker
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : MarkerEndpointFPFDatum (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    FPFRepresentable G :=
  ⟨invariantBinaryRegularActualMapFromMarker G U hU leftDatum hregB,
    invariantBinaryRegularActualMapFromMarker_symm_eq G U hU leftDatum hregB,
    invariantBinaryRegularActualMapFromMarker_fixedPointFree G U hU leftDatum hregB⟩

theorem invariantBinaryRegular_fpfRepresentable
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    FPFRepresentable G :=
  invariantBinaryRegular_fpfRepresentableFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

/-- Q2-facing compatibility wrapper; the branch-interface premise is not
needed after constructing the closure datum. -/
theorem q2fpf_invariantBinaryRegularClosure
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (leftDatum : IteratedRegularSubdirectData (leftCard U) (A G U hU))
    (hregB : IsRegularPermutationSubgroup (B G U hU)) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact invariantBinaryRegular_fpfRepresentableFromMarker G U hU
    leftDatum.markerEndpointFPFDatum hregB

end

end PermGroupBoolean.Q2fpf
