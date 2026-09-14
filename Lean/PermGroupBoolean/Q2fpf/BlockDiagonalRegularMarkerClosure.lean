import PermGroupBoolean.Q2fpf.BlockDiagonalGoursatProducer
import PermGroupBoolean.Q2fpf.RegularBooleanMarkerGoursatFPF

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {m n : ℕ}

/-- Input bundle for automatically closing a literal block-diagonal subgroup
`S` by first running the block-diagonal Goursat producer and then feeding the
resulting quotient phases into the regular Boolean marker seam compiler.  The
exact target equality with `S` is intentionally *not* stored here; it is
derived below from the two literal membership iff theorems. -/
structure BlockDiagonalRegularMarkerClosureData
    (A : Subgroup (Perm m))
    (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n))) where
  left : MarkerEndpointFPFDatum A
  rootB : Fin n
  root_regular_B : ∀ p : Fin n, ∃! b : B, (b : Perm n) rootB = p
  right : EndpointSwapFPFDatum B
  blockDiag_le : S ≤ A.blockDiag B
  leftCoordinate_surjective :
    Surjective (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)
  rightCoordinate_surjective :
    Surjective (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)

namespace BlockDiagonalRegularMarkerClosureData

variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {S : Subgroup (Perm (m + n))}

/-- Convenience constructor matching the requested worktree-level API. -/
noncomputable def blockDiagonalRegularMarkerClosureData
    (left : MarkerEndpointFPFDatum A)
    (rootB : Fin n)
    (root_regular_B : ∀ p : Fin n, ∃! b : B, (b : Perm n) rootB = p)
    (right : EndpointSwapFPFDatum B)
    (hS : S ≤ A.blockDiag B)
    (hA : Surjective
      (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype))
    (hB : Surjective
      (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)) :
    BlockDiagonalRegularMarkerClosureData A B S :=
  { left := left
    rootB := rootB
    root_regular_B := root_regular_B
    right := right
    blockDiag_le := hS
    leftCoordinate_surjective := hA
    rightCoordinate_surjective := hB }

/-- The automatically produced block-diagonal Goursat certificate. -/
noncomputable def producer
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    BlockDiagonalGoursatProducer A B S :=
  blockDiagonalGoursatProducer A B S d.blockDiag_le
    d.leftCoordinate_surjective d.rightCoordinate_surjective

/-- The common quotient exported by the automatic Goursat producer. -/
abbrev Quotient
    (d : BlockDiagonalRegularMarkerClosureData A B S) : Type :=
  d.producer.Quotient

/-- The regular Boolean marker seam datum obtained from the producer phases. -/
noncomputable def seamData
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    RegularBooleanMarkerGoursatFPFData A B d.Quotient where
  leftEndpoint := d.left.toEndpointSwapFPFDatum
  marker := d.left.marker
  markerOrbit_injective := d.left.markerOrbit_injective
  rootB := d.rootB
  root_regular_B := d.root_regular_B
  rightEndpoint := d.right
  φ := d.producer.leftPhase
  ψ := d.producer.rightPhase
  φ_surjective := d.producer.leftPhase_surjective
  ψ_surjective := d.producer.rightPhase_surjective

/-- The seam target agrees with the literal subgroup `S`.  This equality is
proved extensionally from the two literal membership characterizations:
`BlockDiagonalGoursatProducer.blockDiagPerm_mem_iff_phase_eq` and
`RegularBooleanMarkerGoursatFPFData.mem_target_iff_phase_eq`. -/
theorem target_eq
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    d.seamData.target = S := by
  ext σ
  constructor
  · intro hσ
    have hσ' := hσ
    rcases hσ' with ⟨α, hα, τ, hτ, hσeq, _⟩
    have hTarget :
        blockDiagPerm (m := m) (n := n) α τ ∈ d.seamData.target := by
      simpa [hσeq] using hσ
    have hPhase :
        d.producer.leftPhase ⟨α, hα⟩ =
          d.producer.rightPhase ⟨τ, hτ⟩ :=
      (d.seamData.mem_target_iff_phase_eq α hα τ hτ).1 hTarget
    have hBlock :
        blockDiagPerm (m := m) (n := n) α τ ∈ S :=
      (d.producer.blockDiagPerm_mem_iff_phase_eq
        ⟨α, hα⟩ ⟨τ, hτ⟩).2 hPhase
    simpa [hσeq] using hBlock
  · intro hσ
    have hσbd : σ ∈ A.blockDiag B := d.blockDiag_le hσ
    rw [mem_blockDiag_iff] at hσbd
    rcases hσbd with ⟨α, hα, τ, hτ, hσeq⟩
    have hBlock :
        blockDiagPerm (m := m) (n := n) α τ ∈ S := by
      simpa [hσeq] using hσ
    have hPhase :
        d.producer.leftPhase ⟨α, hα⟩ =
          d.producer.rightPhase ⟨τ, hτ⟩ :=
      (d.producer.blockDiagPerm_mem_iff_phase_eq
        ⟨α, hα⟩ ⟨τ, hτ⟩).1 hBlock
    have hTarget :
        blockDiagPerm (m := m) (n := n) α τ ∈ d.seamData.target :=
      (d.seamData.mem_target_iff_phase_eq α hα τ hτ).2 hPhase
    simpa [hσeq] using hTarget

/-- The explicit Boolean map compiled from the automatically produced seam. -/
noncomputable def map
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  d.seamData.compiledMap

/-- The automatic closure map still swaps the two constant endpoint rows. -/
theorem map_endpointSwap
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    EndpointSwap d.map := by
  simpa [map] using d.seamData.compiledMap_endpointSwap

/-- The automatic closure map has exactly `S` as its symmetry group. -/
theorem map_symm_eq
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    Sym d.map = S := by
  calc
    Sym d.map = d.seamData.target := by
      simpa [map] using d.seamData.compiledMap_symm_eq
    _ = S := d.target_eq

/-- The automatic closure map is fixed-point-free. -/
theorem map_fixedPointFree
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    FixedPointFree d.map := by
  simpa [map] using d.seamData.compiledMap_fixedPointFree

/-- Exact endpoint-swap/fixed-point-free datum on the literal subgroup `S`
obtained from the automatic closure map. -/
noncomputable def endpointSwapFPFDatum
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    EndpointSwapFPFDatum S where
  map := d.map
  endpointSwap := d.map_endpointSwap
  fixedPointFree := d.map_fixedPointFree
  sym_eq := d.map_symm_eq

/-- The transported combined marker still has free right orbit under the
literal subgroup `S`. -/
theorem markerOrbit_injective
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    Function.Injective
      (fun g : S => d.seamData.combinedMarker.rightAct (g : Perm (m + n))) := by
  intro g₁ g₂ hEq
  have hg₁ : (g₁ : Perm (m + n)) ∈ d.seamData.target := by
    rw [d.target_eq]
    exact g₁.property
  have hg₂ : (g₂ : Perm (m + n)) ∈ d.seamData.target := by
    rw [d.target_eq]
    exact g₂.property
  have hTarget :
      (⟨(g₁ : Perm (m + n)), hg₁⟩ : d.seamData.target) =
        ⟨(g₂ : Perm (m + n)), hg₂⟩ := by
    apply d.seamData.combinedMarkerOrbit_injective
    simpa using hEq
  have hVal : (g₁ : Perm (m + n)) = (g₂ : Perm (m + n)) := by
    exact congrArg (fun g : d.seamData.target => (g : Perm (m + n))) hTarget
  exact Subtype.ext hVal

/-- Marker endpoint datum on the literal subgroup `S`, obtained by transporting
the automatic seam target equality to the final closure datum. -/
noncomputable def markerEndpointFPFDatum
    (d : BlockDiagonalRegularMarkerClosureData A B S) :
    MarkerEndpointFPFDatum S where
  toEndpointSwapFPFDatum := d.endpointSwapFPFDatum
  marker := d.seamData.combinedMarker
  markerOrbit_injective := d.markerOrbit_injective

end BlockDiagonalRegularMarkerClosureData

end PermGroupBoolean.Q2fpf
