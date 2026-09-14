import PermGroupBoolean.Q2fpf.InvariantBinaryRegularClosure
import PermGroupBoolean.Q2fpf.MarkerMarkerSubdirectFPF

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {N : ℕ}

/-- The canonical marker/marker subdirect closure datum on the invariant binary
coordinate subgroup. -/
noncomputable def invariantBinaryMarkerCanonicalSubdirectData
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    MarkerMarkerSubdirectFPFData (A G U hU) (B G U hU) (S G U hU) :=
  { left := left
    right := right
    blockDiag_le := S_le_blockDiag G U hU }

/-- Exact marker-endpoint datum on the canonical coordinate subgroup `S`. -/
noncomputable def invariantBinaryMarkerCanonicalMarkerEndpointDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    MarkerEndpointFPFDatum (S G U hU) :=
  (invariantBinaryMarkerCanonicalSubdirectData G U hU left right).markerEndpointFPFDatum

/-- The canonical datum rewritten onto the literal subgroup relabeled by
`combinedChart U`. -/
noncomputable def invariantBinaryMarkerRelabeledMarkerEndpointDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    MarkerEndpointFPFDatum (actualRelabelSubgroup G U) :=
  (invariantBinaryMarkerCanonicalMarkerEndpointDatum G U hU left right).transportEq
    (actualRelabelSubgroup_eq_S G U hU).symm

/-- The relabeled datum transported along `(combinedChart U).symm` back to the
original carrier `G`. -/
noncomputable def invariantBinaryMarkerActualDatum
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    MarkerEndpointFPFDatum G :=
  ((invariantBinaryMarkerRelabeledMarkerEndpointDatum G U hU left right).transport
    (combinedChart U).symm).transportEq
    (transport_actualRelabelSubgroup_symm_eq G U)

/-- The fixed-point-free Boolean map compiled on the original carrier. -/
noncomputable def invariantBinaryMarkerActualMap
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    BoolSeq N → BoolSeq N :=
  (invariantBinaryMarkerActualDatum G U hU left right).map

theorem invariantBinaryMarkerActualMap_symm_eq
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    Sym (invariantBinaryMarkerActualMap G U hU left right) = G := by
  simpa [invariantBinaryMarkerActualMap] using
    (invariantBinaryMarkerActualDatum G U hU left right).sym_eq

theorem invariantBinaryMarkerActualMap_fixedPointFree
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    FixedPointFree (invariantBinaryMarkerActualMap G U hU left right) := by
  simpa [invariantBinaryMarkerActualMap] using
    (invariantBinaryMarkerActualDatum G U hU left right).fixedPointFree

theorem invariantBinaryMarker_fpfRepresentable
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    FPFRepresentable G :=
  ⟨invariantBinaryMarkerActualMap G U hU left right,
    invariantBinaryMarkerActualMap_symm_eq G U hU left right,
    invariantBinaryMarkerActualMap_fixedPointFree G U hU left right⟩

/-- Q2-facing compatibility wrapper; the branch-interface premise is not
needed after constructing the closure datum. -/
theorem q2fpf_invariantBinaryMarkerClosure
    (G : Subgroup (CoordinatePerm N)) (U : Set (Fin N))
    (hU : ∀ g : G, ∀ x : Fin N, x ∈ U ↔ g.1 x ∈ U)
    (left : MarkerEndpointFPFDatum (A G U hU))
    (right : MarkerEndpointFPFDatum (B G U hU)) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact invariantBinaryMarker_fpfRepresentable G U hU left right

end

end PermGroupBoolean.Q2fpf
