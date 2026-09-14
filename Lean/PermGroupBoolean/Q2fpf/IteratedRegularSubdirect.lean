import PermGroupBoolean.Q2fpf.RegularActionMarkerEndpoint
import PermGroupBoolean.Q2fpf.BlockDiagonalRegularMarkerClosure

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- Honest finite-depth closure data for iterating the regular block-diagonal
subdirect compiler.  The indices carry the actual ambient arity and the final
literal subgroup produced at the current stage. -/
inductive IteratedRegularSubdirectData :
    (arity : ℕ) → Subgroup (Perm arity) → Type
  | baseCanonical
      {n : ℕ}
      (G : Subgroup (Perm n))
      (hreg : IsRegularPermutationSubgroup G) :
      IteratedRegularSubdirectData n G
  | stepCanonical
      {m n : ℕ}
      {A : Subgroup (Perm m)}
      (prev : IteratedRegularSubdirectData m A)
      (B : Subgroup (Perm n))
      (hregB : IsRegularPermutationSubgroup B)
      (S : Subgroup (Perm (m + n)))
      (blockDiag_le : S ≤ A.blockDiag B)
      (leftCoordinate_surjective :
        Surjective (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype))
      (rightCoordinate_surjective :
        Surjective (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)) :
      IteratedRegularSubdirectData (m + n) S

namespace IteratedRegularSubdirectData

variable {arity : ℕ}
variable {G : Subgroup (Perm arity)}

/-- Canonical base constructor: a single regular factor contributes directly,
even in the degree-one trivial case. -/
abbrev baseOfRegular
    {n : ℕ}
    (G : Subgroup (Perm n))
    (hreg : IsRegularPermutationSubgroup G) :
    IteratedRegularSubdirectData n G :=
  baseCanonical G hreg

/-- Canonical step constructor: the right regular factor no longer needs an
explicit nontriviality witness. -/
abbrev stepOfRegular
    {m n : ℕ}
    {A : Subgroup (Perm m)}
    (prev : IteratedRegularSubdirectData m A)
    (B : Subgroup (Perm n))
    (hregB : IsRegularPermutationSubgroup B)
    (S : Subgroup (Perm (m + n)))
    (blockDiag_le : S ≤ A.blockDiag B)
    (leftCoordinate_surjective :
      Surjective (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype))
    (rightCoordinate_surjective :
      Surjective (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)) :
    IteratedRegularSubdirectData (m + n) S :=
  stepCanonical prev B hregB S blockDiag_le
    leftCoordinate_surjective rightCoordinate_surjective

/-- Historical base constructor retained as a transparent compatibility
adapter. -/
abbrev base
    {n : ℕ}
    (G : Subgroup (Perm n))
    (_hG : G ≠ ⊥)
    (hreg : IsRegularPermutationSubgroup G) :
    IteratedRegularSubdirectData n G :=
  baseOfRegular G hreg

/-- Historical step constructor retained as a transparent compatibility
adapter. -/
abbrev step
    {m n : ℕ}
    {A : Subgroup (Perm m)}
    (prev : IteratedRegularSubdirectData m A)
    (B : Subgroup (Perm n))
    (_hB : B ≠ ⊥)
    (hregB : IsRegularPermutationSubgroup B)
    (S : Subgroup (Perm (m + n)))
    (blockDiag_le : S ≤ A.blockDiag B)
    (leftCoordinate_surjective :
      Surjective (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype))
    (rightCoordinate_surjective :
      Surjective (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)) :
    IteratedRegularSubdirectData (m + n) S :=
  stepOfRegular prev B hregB S blockDiag_le
    leftCoordinate_surjective rightCoordinate_surjective

/-- The arity index carried by the iterated datum. -/
abbrev arityOf (_d : IteratedRegularSubdirectData arity G) : ℕ := arity

/-- The literal subgroup index carried by the iterated datum. -/
abbrev groupOf (_d : IteratedRegularSubdirectData arity G) :
    Subgroup (Perm arity) := G

/-- Recursive compiler exporting the exact marker-endpoint datum on the final
literal subgroup cut out by the iterated construction. -/
noncomputable def markerEndpointFPFDatum :
    {arity : ℕ} → {G : Subgroup (Perm arity)} →
    IteratedRegularSubdirectData arity G → MarkerEndpointFPFDatum G
  | _, _, baseCanonical G hreg =>
      regularActionMarkerEndpointFPFDatumCanonical G hreg
  | _, _, stepCanonical (A := A) prev B hregB S blockDiag_le
      leftCoordinate_surjective rightCoordinate_surjective =>
      let leftDatum := markerEndpointFPFDatum prev
      let rightDatum := regularActionMarkerEndpointFPFDatumCanonical B hregB
      let closure : BlockDiagonalRegularMarkerClosureData A B S :=
        BlockDiagonalRegularMarkerClosureData.mk
          leftDatum
          (IsRegularPermutationSubgroup.root (G := B) hregB)
          (IsRegularPermutationSubgroup.root_regular (G := B) hregB)
          rightDatum.toEndpointSwapFPFDatum
          blockDiag_le
          leftCoordinate_surjective
          rightCoordinate_surjective
      closure.markerEndpointFPFDatum

/-- The actual Boolean map compiled from the iterated closure datum. -/
noncomputable def map
    (d : IteratedRegularSubdirectData arity G) : BoolSeq arity → BoolSeq arity :=
  d.markerEndpointFPFDatum.map

/-- The iterated compiled map still swaps the two constant endpoints. -/
theorem map_endpointSwap
    (d : IteratedRegularSubdirectData arity G) :
    EndpointSwap d.map := by
  simpa [map] using d.markerEndpointFPFDatum.endpointSwap

/-- The iterated compiled map has exactly the indexed literal subgroup as its
symmetry group. -/
theorem map_symm_eq
    (d : IteratedRegularSubdirectData arity G) :
    Sym d.map = G := by
  simpa [map] using d.markerEndpointFPFDatum.sym_eq

/-- The iterated compiled map is fixed-point-free. -/
theorem map_fixedPointFree
    (d : IteratedRegularSubdirectData arity G) :
    FixedPointFree d.map := by
  simpa [map] using d.markerEndpointFPFDatum.fixedPointFree

/-- The iterated closure datum directly yields an FPF representation of its
indexed literal subgroup. -/
theorem toFPFRepresentable
    (d : IteratedRegularSubdirectData arity G) :
    FPFRepresentable G := by
  exact ⟨d.map, d.map_symm_eq, d.map_fixedPointFree⟩

/-- Q2-facing wrapper for an iterated regular block-diagonal subdirect datum.
The nontriviality and representability assumptions are accepted for interface
compatibility but are not needed after compilation. -/
theorem q2fpf
    (d : IteratedRegularSubdirectData arity G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact d.toFPFRepresentable

end IteratedRegularSubdirectData

end

end PermGroupBoolean.Q2fpf
