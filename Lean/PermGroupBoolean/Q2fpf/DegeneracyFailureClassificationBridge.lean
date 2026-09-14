import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ZeroTypeMergeGlobalRouter

open Set
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Palette modes at a fixed zero-orbit vertex, reused as the owner type for the
degeneracy-failure bridge. -/
abbrev ZeroZeroForbiddenOwner
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :=
  {b : LocalFactor (n := n) G q.1 // b ∈ palette q}

/-- Concrete provenance for one forbidden palette mode at a fixed vertex `q`.
The witness keeps the actual zero-zero edge, its orientation, the membership of
the opposite endpoint in `earlier`, and the corresponding transport equation. -/
structure ZeroZeroForbiddenModeWitness
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (owner : ZeroZeroForbiddenOwner (n := n) palette q) where
  actualEdge : ZeroZeroActualEdge (n := n) owners
  edge_mem : actualEdge ∈ edges
  endpoint : ZeroZeroActualEdge.Endpoint
  endpoint_orbit : actualEdge.orbit endpoint = q
  other_mem_earlier : actualEdge.otherOrbit endpoint ∈ earlier
  transport_eq :
    match endpoint with
    | .q1 =>
        (a actualEdge.q2Orbit).target =
          mergeTransportAlongWitness (n := n) actualEdge.owner.witness owner.1.target
    | .q2 =>
        owner.1.target =
          mergeTransportAlongWitness (n := n) actualEdge.owner.witness
            (a actualEdge.q1Orbit).target

namespace ZeroZeroForbiddenModeWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
variable {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
variable {edges : List (ZeroZeroActualEdge (n := n) owners)}
variable {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
variable {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
variable {a : ZeroOrbitAssignment (n := n) (G := G) t}
variable {owner : ZeroZeroForbiddenOwner (n := n) palette q}

theorem forbidden
    (w : ZeroZeroForbiddenModeWitness
      (n := n) (owners := owners) (palette := palette) edges earlier q a owner) :
    zeroZeroOrderedDegeneracyForbidden
      (n := n) edges earlier q a owner.1 := by
  cases w with
  | mk actualEdge edge_mem endpoint endpoint_orbit other_mem_earlier transport_eq =>
    refine ⟨actualEdge, edge_mem, ?_⟩
    cases endpoint with
  | q1 =>
      simpa [ZeroZeroActualEdge.orbit, ZeroZeroActualEdge.otherOrbit,
        ZeroZeroActualEdge.other] using
        (Or.inl ⟨endpoint_orbit, other_mem_earlier, transport_eq⟩ :
          (actualEdge.q1Orbit = q ∧ actualEdge.q2Orbit ∈ earlier ∧
            (a actualEdge.q2Orbit).target =
              mergeTransportAlongWitness (n := n) actualEdge.owner.witness owner.1.target) ∨
          (actualEdge.q2Orbit = q ∧ actualEdge.q1Orbit ∈ earlier ∧
            owner.1.target =
              mergeTransportAlongWitness (n := n) actualEdge.owner.witness
                (a actualEdge.q1Orbit).target))
  | q2 =>
      simpa [ZeroZeroActualEdge.orbit, ZeroZeroActualEdge.otherOrbit,
        ZeroZeroActualEdge.other] using
        (Or.inr ⟨endpoint_orbit, other_mem_earlier, transport_eq⟩ :
          (actualEdge.q1Orbit = q ∧ actualEdge.q2Orbit ∈ earlier ∧
            (a actualEdge.q2Orbit).target =
              mergeTransportAlongWitness (n := n) actualEdge.owner.witness owner.1.target) ∨
          (actualEdge.q2Orbit = q ∧ actualEdge.q1Orbit ∈ earlier ∧
            owner.1.target =
              mergeTransportAlongWitness (n := n) actualEdge.owner.witness
                (a actualEdge.q1Orbit).target))

end ZeroZeroForbiddenModeWitness

theorem zeroZeroOrderedDegeneracyForbidden_nonemptyWitness
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (owner : ZeroZeroForbiddenOwner (n := n) palette q) :
    zeroZeroOrderedDegeneracyForbidden
      (n := n) edges earlier q a owner.1 →
      Nonempty
        (ZeroZeroForbiddenModeWitness
          (n := n) (owners := owners) (palette := palette) edges earlier q a owner) := by
  intro hForbidden
  rcases hForbidden with ⟨e, he, hq1 | hq2⟩
  · exact ⟨{
      actualEdge := e
      edge_mem := he
      endpoint := .q1
      endpoint_orbit := hq1.1
      other_mem_earlier := hq1.2.1
      transport_eq := hq1.2.2
    }⟩
  · exact ⟨{
      actualEdge := e
      edge_mem := he
      endpoint := .q2
      endpoint_orbit := hq2.1
      other_mem_earlier := hq2.2.1
      transport_eq := hq2.2.2
    }⟩

noncomputable def zeroZeroForbiddenModeWitnessOfForbidden
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (owner : ZeroZeroForbiddenOwner (n := n) palette q)
    (hForbidden : zeroZeroOrderedDegeneracyForbidden
      (n := n) edges earlier q a owner.1) :
    ZeroZeroForbiddenModeWitness
      (n := n) (owners := owners) (palette := palette) edges earlier q a owner :=
  Classical.choice
    (zeroZeroOrderedDegeneracyForbidden_nonemptyWitness
      (n := n) (owners := owners) (palette := palette) edges earlier q a owner hForbidden)

def zeroZeroOrderedDegeneracyForbiddenCoversPalette
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) : Prop :=
  ∀ owner : ZeroZeroForbiddenOwner (n := n) palette q,
    zeroZeroOrderedDegeneracyForbidden (n := n) edges earlier q a owner.1

theorem zeroZeroOrderedDegeneracyForbiddenModes_eq_palette_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :
    zeroZeroOrderedDegeneracyForbiddenModes
        (n := n) edges palette earlier q a = palette q ↔
      zeroZeroOrderedDegeneracyForbiddenCoversPalette
        (n := n) edges palette earlier q a := by
  classical
  constructor
  · intro hEq owner
    have hMem :
        owner.1 ∈ zeroZeroOrderedDegeneracyForbiddenModes
          (n := n) edges palette earlier q a := by
      rw [hEq]
      exact owner.2
    exact (Finset.mem_filter.mp hMem).2
  · intro hCover
    ext b
    constructor
    · intro hb
      exact (Finset.mem_filter.mp hb).1
    · intro hb
      exact Finset.mem_filter.mpr ⟨hb, hCover ⟨b, hb⟩⟩

theorem zeroZeroOrderedDegeneracyForbiddenCoversPalette_of_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (hEq :
      zeroZeroOrderedDegeneracyForbiddenModes
        (n := n) edges palette earlier q a = palette q) :
    zeroZeroOrderedDegeneracyForbiddenCoversPalette
      (n := n) edges palette earlier q a :=
  (zeroZeroOrderedDegeneracyForbiddenModes_eq_palette_iff
    (n := n) (owners := owners) edges palette earlier q a).mp hEq

noncomputable def zeroZeroForbiddenOwnerWitnessFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (hCover : zeroZeroOrderedDegeneracyForbiddenCoversPalette
      (n := n) edges palette earlier q a) :
    ∀ owner : ZeroZeroForbiddenOwner (n := n) palette q,
      ZeroZeroForbiddenModeWitness
        (n := n) (owners := owners) (palette := palette) edges earlier q a owner :=
  fun owner =>
    zeroZeroForbiddenModeWitnessOfForbidden
      (n := n) (owners := owners) (palette := palette) edges earlier q a owner
      (hCover owner)

noncomputable def zeroZeroForbiddenOwnerWitnessFamilyOfEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (hEq :
      zeroZeroOrderedDegeneracyForbiddenModes
        (n := n) edges palette earlier q a = palette q) :
    ∀ owner : ZeroZeroForbiddenOwner (n := n) palette q,
      ZeroZeroForbiddenModeWitness
        (n := n) (owners := owners) (palette := palette) edges earlier q a owner :=
  zeroZeroForbiddenOwnerWitnessFamily
    (n := n) (owners := owners) (palette := palette) edges earlier q a
    (zeroZeroOrderedDegeneracyForbiddenCoversPalette_of_eq
      (n := n) (owners := owners) edges palette earlier q a hEq)

/-! The public bridge records actual edge provenance for every saturated mode.
It intentionally does not manufacture a dependent-product or slab
classification from the owner subtype. -/
structure ZeroZeroPaletteSaturationProvenance
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) where
  saturationEq :
    zeroZeroOrderedDegeneracyForbiddenModes
      (n := n) edges palette earlier q a = palette q
  ownerWitness :
    ∀ owner : ZeroZeroForbiddenOwner (n := n) palette q,
      ZeroZeroForbiddenModeWitness
        (n := n) (owners := owners) (palette := palette) edges earlier q a owner

noncomputable def zeroZeroPaletteSaturationProvenanceOfEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (hEq :
      zeroZeroOrderedDegeneracyForbiddenModes
        (n := n) edges palette earlier q a = palette q) :
    ZeroZeroPaletteSaturationProvenance
      (n := n) (G := G) (t := t) (owners := owners) edges palette earlier q a where
  saturationEq := hEq
  ownerWitness :=
    zeroZeroForbiddenOwnerWitnessFamilyOfEq
      (n := n) (owners := owners) (palette := palette) edges earlier q a hEq

end PermGroupBoolean.Q2fpf
