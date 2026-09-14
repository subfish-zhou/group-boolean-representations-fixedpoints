import PermGroupBoolean.Q2fpf.GroundOrbitFinPartitionData
import PermGroupBoolean.Q2fpf.InvariantBinaryRegularClosure
import PermGroupBoolean.Q2fpf.ArbitraryRegularActionFPF

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev TwoOrbitPerm (n : ℕ) := Equiv.Perm (Fin n)

variable {N : ℕ}

/-- Structural two-point fact, without finite case scanning. -/
theorem finTwo_ne_zero_iff_eq_one (i : Fin 2) : i ≠ 0 ↔ i = 1 := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · simp
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp

/-- The canonical quotient labels corresponding to `0` and `1`. -/
noncomputable def groundOrbitZeroIndex
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    Fin (Fintype.card (GroundOrbitQuotient G)) :=
  Fin.cast hTwo.symm 0

noncomputable def groundOrbitOneIndex
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    Fin (Fintype.card (GroundOrbitQuotient G)) :=
  Fin.cast hTwo.symm 1

/-- Canonical first ground orbit when the quotient has exactly two elements. -/
noncomputable def firstGroundOrbit
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) : Set (Fin N) :=
  groundOrbitIndexedBlock G (groundOrbitZeroIndex G hTwo)

/-- Canonical second ground orbit when the quotient has exactly two elements. -/
noncomputable def secondGroundOrbit
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) : Set (Fin N) :=
  groundOrbitIndexedBlock G (groundOrbitOneIndex G hTwo)

/-- The canonical first orbit is setwise stable under the actual group. -/
theorem firstGroundOrbit_stable
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    ∀ g : G, ∀ x : Fin N,
      x ∈ firstGroundOrbit G hTwo ↔ g.1 x ∈ firstGroundOrbit G hTwo := by
  intro g x
  change groundOrbitBlockIndex G x = groundOrbitZeroIndex G hTwo ↔
    groundOrbitBlockIndex G (g.1 x) = groundOrbitZeroIndex G hTwo
  have hs := groundOrbitFinPartitionData_block_stable G g.2 x
  change groundOrbitBlockIndex G (g.1 x) = groundOrbitBlockIndex G x at hs
  rw [hs]

/-- The other canonical orbit is literally the complement of the first one. -/
theorem secondGroundOrbit_eq_compl_first
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    secondGroundOrbit G hTwo = (firstGroundOrbit G hTwo)ᶜ := by
  ext x
  change
    groundOrbitBlockIndex G x = groundOrbitOneIndex G hTwo ↔
      groundOrbitBlockIndex G x ≠ groundOrbitZeroIndex G hTwo
  let i : Fin 2 := Fin.cast hTwo (groundOrbitBlockIndex G x)
  have hi := finTwo_ne_zero_iff_eq_one i
  have hOne :
      groundOrbitBlockIndex G x = groundOrbitOneIndex G hTwo ↔ i = 1 := by
    constructor
    · intro h
      simpa [i, groundOrbitOneIndex] using congrArg (Fin.cast hTwo) h
    · intro h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simpa [i, groundOrbitOneIndex] using hv
  have hZero :
      groundOrbitBlockIndex G x ≠ groundOrbitZeroIndex G hTwo ↔ i ≠ 0 := by
    constructor
    · intro h hcast
      apply h
      apply Fin.ext
      have hv := congrArg Fin.val hcast
      simpa [i, groundOrbitZeroIndex] using hv
    · intro h hzero
      apply h
      simpa [i, groundOrbitZeroIndex] using congrArg (Fin.cast hTwo) hzero
  exact hOne.trans (hi.symm.trans hZero.symm)

/-- Canonical left restriction image. -/
noncomputable abbrev firstRestrictionImage
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    Subgroup (TwoOrbitPerm (leftCard (firstGroundOrbit G hTwo))) :=
  A G (firstGroundOrbit G hTwo) (firstGroundOrbit_stable G hTwo)

/-- Canonical complementary restriction image. -/
noncomputable abbrev secondRestrictionImage
    (G : Subgroup (TwoOrbitPerm N))
    (hTwo : Fintype.card (GroundOrbitQuotient G) = 2) :
    Subgroup (TwoOrbitPerm (rightCard (firstGroundOrbit G hTwo))) :=
  B G (firstGroundOrbit G hTwo) (firstGroundOrbit_stable G hTwo)

/-- Input data for the two-ground-orbit regular-restriction route. -/
structure TwoGroundOrbitRegularRestrictionsData
    (G : Subgroup (TwoOrbitPerm N)) where
  quotient_card : Fintype.card (GroundOrbitQuotient G) = 2
  first_regular : IsRegularPermutationSubgroup
    (firstRestrictionImage G quotient_card)
  second_regular : IsRegularPermutationSubgroup
    (secondRestrictionImage G quotient_card)

namespace TwoGroundOrbitRegularRestrictionsData

variable {G : Subgroup (TwoOrbitPerm N)}

/-- The canonical invariant subset selected by the quotient numbering. -/
abbrev U (d : TwoGroundOrbitRegularRestrictionsData G) : Set (Fin N) :=
  firstGroundOrbit G d.quotient_card

/-- Its canonical complement is the second indexed ground orbit. -/
theorem complement_eq_second (d : TwoGroundOrbitRegularRestrictionsData G) :
    d.Uᶜ = secondGroundOrbit G d.quotient_card :=
  (secondGroundOrbit_eq_compl_first G d.quotient_card).symm

/-- The canonical subset supplied to the invariant-coordinate compiler is stable. -/
theorem U_stable (d : TwoGroundOrbitRegularRestrictionsData G) :
    ∀ g : G, ∀ x : Fin N, x ∈ d.U ↔ g.1 x ∈ d.U :=
  firstGroundOrbit_stable G d.quotient_card

/-- The compiler's `A` is definitionally the first restriction image. -/
theorem A_eq_firstRestrictionImage (d : TwoGroundOrbitRegularRestrictionsData G) :
    A G d.U d.U_stable = firstRestrictionImage G d.quotient_card := rfl

/-- The compiler's `B` is definitionally the complementary restriction image. -/
theorem B_eq_secondRestrictionImage (d : TwoGroundOrbitRegularRestrictionsData G) :
    B G d.U d.U_stable = secondRestrictionImage G d.quotient_card := rfl

/-- The automatic invariant-coordinate Goursat producer. -/
noncomputable def coordinates (d : TwoGroundOrbitRegularRestrictionsData G) :=
  invariantBinaryPartitionCoordinates G d.U d.U_stable

/-- Generic fixed-point-free transport along an equivalence of finite coordinate
carriers. -/
theorem fixedPointFree_relabelEquiv
    {n m : ℕ} (e : Fin n ≃ Fin m) {f : BoolSeq n → BoolSeq n}
    (hf : FixedPointFree f) : FixedPointFree (relabelFunction e f) := by
  intro x hx
  apply hf (pullBoolSeq e x)
  have h := congrArg (pullBoolSeq e) hx
  simpa [relabelFunction] using h

/-- Pull an exact FPF witness back through a finite coordinate equivalence. -/
theorem fpfRepresentable_of_permCongr_map
    {n m : ℕ} (e : Fin n ≃ Fin m)
    (H : Subgroup (TwoOrbitPerm n))
    (h : FPFRepresentable
      (H.map (Equiv.permCongrHom e : TwoOrbitPerm n →* TwoOrbitPerm m))) :
    FPFRepresentable H := by
  rcases h with ⟨f, hsym, hfpf⟩
  refine ⟨relabelFunction e.symm f, ?_, fixedPointFree_relabelEquiv e.symm hfpf⟩
  rw [Sym_relabelFunction_eq_map_permCongrHom, hsym]
  ext σ
  constructor
  · rintro ⟨τ, ⟨ρ, hρ, rfl⟩, rfl⟩
    have heq : e.symm.permCongr (e.permCongr ρ) = ρ := by
      ext j
      simp [Equiv.permCongr_def]
    simpa [heq] using hρ
  · intro hσ
    refine ⟨e.permCongr σ, ⟨σ, hσ, rfl⟩, ?_⟩
    ext j
    simp [Equiv.permCongr_def]

end TwoGroundOrbitRegularRestrictionsData

/-- The canonical left datum supplied by the first regular ground orbit. -/
noncomputable def twoGroundOrbitRegularLeftDatum
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    IteratedRegularSubdirectData (leftCard d.U) (A G d.U d.U_stable) :=
  IteratedRegularSubdirectData.baseOfRegular
    (A G d.U d.U_stable)
    d.first_regular

/-- Literal marker-endpoint datum obtained from the two regular ground-orbit
restrictions. -/
noncomputable def twoGroundOrbitRegularDatum
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    MarkerEndpointFPFDatum G :=
  invariantBinaryRegularActualDatum
    G d.U d.U_stable (twoGroundOrbitRegularLeftDatum G d) d.second_regular

/-- Literal Boolean map on the original ground-coordinate carrier. -/
noncomputable def twoGroundOrbitRegularMap
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    BoolSeq N → BoolSeq N :=
  (twoGroundOrbitRegularDatum G d).map

/-- The literal two-ground-orbit map has exactly the original subgroup as its
symmetry group. -/
theorem twoGroundOrbitRegularMap_symm_eq
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    Sym (twoGroundOrbitRegularMap G d) = G := by
  simpa [twoGroundOrbitRegularMap] using (twoGroundOrbitRegularDatum G d).sym_eq

/-- The literal two-ground-orbit map is fixed-point-free. -/
theorem twoGroundOrbitRegularMap_fixedPointFree
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    FixedPointFree (twoGroundOrbitRegularMap G d) := by
  simpa [twoGroundOrbitRegularMap] using
    (twoGroundOrbitRegularDatum G d).fixedPointFree

/-- Two regular ground-orbit restrictions represent the original subgroup by a
fixed-point-free Boolean map. -/
theorem twoGroundOrbitRegular_fpfRepresentable
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    FPFRepresentable G :=
  ⟨twoGroundOrbitRegularMap G d,
    twoGroundOrbitRegularMap_symm_eq G d,
    twoGroundOrbitRegularMap_fixedPointFree G d⟩

/-- Q2-facing compatibility wrapper for the two-ground-orbit regular route. -/
theorem q2fpf_twoGroundOrbitRegularRestrictions
    (G : Subgroup (TwoOrbitPerm N))
    (d : TwoGroundOrbitRegularRestrictionsData G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact twoGroundOrbitRegular_fpfRepresentable G d

end

end PermGroupBoolean.Q2fpf
