import PermGroupBoolean.Q2nono.StructuralComposition_Product
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.Perm.Finite

/-!
# Goursat producer for block-diagonal permutation subgroups

This module turns a subgroup of a block-diagonal permutation group into an
actual subgroup of the product of its two factors.  For a subdirect coordinate
subgroup, Mathlib's Goursat theorem then produces a common quotient and two
surjective phase maps.  The literal block-diagonal membership theorem is
derived from the Goursat graph certificate.
-/

open Function
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {m n : ℕ}

/-- The block-diagonal homomorphism restricted to the subgroup factors. -/
def blockDiagonalCoordinateHom
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n)) :
    A × B →* Perm (m + n) :=
  (blockDiagHom m n).comp (A.subtype.prodMap B.subtype)

@[simp] theorem blockDiagonalCoordinateHom_apply
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n)) (a : A) (b : B) :
    blockDiagonalCoordinateHom A B (a, b) =
      blockDiagPerm (a : Perm m) (b : Perm n) :=
  rfl

/-- The genuine coordinate subgroup of `A × B` cut out by membership in `S`. -/
def blockDiagonalCoordinateSubgroup
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n))) :
    Subgroup (A × B) :=
  S.comap (blockDiagonalCoordinateHom A B)

@[simp] theorem mem_blockDiagonalCoordinateSubgroup_iff
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n))) (a : A) (b : B) :
    (a, b) ∈ blockDiagonalCoordinateSubgroup A B S ↔
      blockDiagPerm (a : Perm m) (b : Perm n) ∈ S :=
  Iff.rfl

/-- Mapping the coordinate subgroup back to permutations exactly recovers `S`.
The ambient containment is essential in the reverse inclusion. -/
theorem map_blockDiagonalCoordinateSubgroup_eq
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n)))
    (hS : S ≤ A.blockDiag B) :
    (blockDiagonalCoordinateSubgroup A B S).map
        (blockDiagonalCoordinateHom A B) = S := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hp
  · intro σ hσ
    have hσbd := hS hσ
    rw [mem_blockDiag_iff] at hσbd
    rcases hσbd with ⟨a, ha, b, hb, hab⟩
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
    · change blockDiagPerm a b ∈ S
      simpa [hab] using hσ
    · simpa using hab.symm

universe u v

/-- Raw Goursat output for a subdirect subgroup.  The stored equality is
Mathlib's quotient-image/graph certificate, not a pre-assumed fibre iff. -/
structure BlockDiagonalGoursatData
    {A : Type u} {B : Type v} [Group A] [Group B]
    (T : Subgroup (A × B)) where
  leftProjection_surjective :
    Surjective (Prod.fst ∘ T.subtype)
  rightProjection_surjective :
    Surjective (Prod.snd ∘ T.subtype)
  leftKernel_normal : T.goursatFst.Normal
  rightKernel_normal : T.goursatSnd.Normal
  quotientEquiv :
    letI := leftKernel_normal
    letI := rightKernel_normal
    A ⧸ T.goursatFst ≃* B ⧸ T.goursatSnd
  quotientImage_eq_graph :
    letI := leftKernel_normal
    letI := rightKernel_normal
    (((QuotientGroup.mk' T.goursatFst).prodMap
      (QuotientGroup.mk' T.goursatSnd)).comp T.subtype).range =
        quotientEquiv.toMonoidHom.graph
  Q : Type u
  [quotientGroup : Group Q]
  [quotientFintype : Fintype Q]
  [quotientDecidableEq : DecidableEq Q]
  leftQuotientEquiv :
    letI := leftKernel_normal
    Q ≃* A ⧸ T.goursatFst
  leftPhase : A →* Q
  rightPhase : B →* Q
  leftPhase_surjective : Surjective leftPhase
  rightPhase_surjective : Surjective rightPhase
  leftPhase_spec :
    letI := leftKernel_normal
    ∀ a, leftQuotientEquiv (leftPhase a) =
      QuotientGroup.mk' T.goursatFst a
  rightPhase_spec :
    letI := leftKernel_normal
    letI := rightKernel_normal
    ∀ b, leftQuotientEquiv (rightPhase b) =
      quotientEquiv.symm (QuotientGroup.mk' T.goursatSnd b)

namespace BlockDiagonalGoursatData

variable {A : Type u} {B : Type v} [Group A] [Group B]
variable {T : Subgroup (A × B)}

abbrev leftKernel (_d : BlockDiagonalGoursatData T) : Subgroup A :=
  T.goursatFst

abbrev rightKernel (_d : BlockDiagonalGoursatData T) : Subgroup B :=
  T.goursatSnd

instance quotientGroupInstance
    (d : BlockDiagonalGoursatData T) : Group d.Q :=
  d.quotientGroup

instance quotientFintypeInstance
    (d : BlockDiagonalGoursatData T) : Fintype d.Q :=
  d.quotientFintype

instance quotientDecidableEqInstance
    (d : BlockDiagonalGoursatData T) : DecidableEq d.Q :=
  d.quotientDecidableEq

/-- Elementwise fibre description derived from the Goursat graph certificate.
The reverse implication explicitly repairs both representatives inside their
quotient fibres before returning to `T`. -/
theorem mem_iff_phase_eq
    (d : BlockDiagonalGoursatData T) (a : A) (b : B) :
    (a, b) ∈ T ↔ d.leftPhase a = d.rightPhase b := by
  letI := d.leftKernel_normal
  letI := d.rightKernel_normal
  constructor
  · intro hab
    have hr :
        (QuotientGroup.mk' T.goursatFst a,
          QuotientGroup.mk' T.goursatSnd b) ∈
          (((QuotientGroup.mk' T.goursatFst).prodMap
            (QuotientGroup.mk' T.goursatSnd)).comp T.subtype).range := by
      exact ⟨⟨(a, b), hab⟩, rfl⟩
    rw [d.quotientImage_eq_graph] at hr
    have heq :
        d.quotientEquiv (QuotientGroup.mk' T.goursatFst a) =
          QuotientGroup.mk' T.goursatSnd b := hr
    apply d.leftQuotientEquiv.injective
    simpa only [d.leftPhase_spec, d.rightPhase_spec] using
      d.quotientEquiv.eq_symm_apply.mpr heq
  · intro hab
    have hq := congrArg d.leftQuotientEquiv hab
    rw [d.leftPhase_spec, d.rightPhase_spec] at hq
    have heq :
        d.quotientEquiv (QuotientGroup.mk' T.goursatFst a) =
          QuotientGroup.mk' T.goursatSnd b :=
      d.quotientEquiv.eq_symm_apply.mp hq
    have hg :
        (QuotientGroup.mk' T.goursatFst a,
          QuotientGroup.mk' T.goursatSnd b) ∈
          d.quotientEquiv.toMonoidHom.graph := heq
    rw [← d.quotientImage_eq_graph] at hg
    rcases hg with ⟨x, hx⟩
    have hxA :
        QuotientGroup.mk' T.goursatFst x.1.1 =
          QuotientGroup.mk' T.goursatFst a :=
      congrArg Prod.fst hx
    have hxB :
        QuotientGroup.mk' T.goursatSnd x.1.2 =
          QuotientGroup.mk' T.goursatSnd b :=
      congrArg Prod.snd hx
    rcases (QuotientGroup.mk'_eq_mk' (N := T.goursatFst)).mp hxA with
      ⟨u, hu, hxu⟩
    rcases (QuotientGroup.mk'_eq_mk' (N := T.goursatSnd)).mp hxB with
      ⟨v, hv, hxv⟩
    have huv : (u, v) ∈ T :=
      T.goursatFst_prod_goursatSnd_le ⟨hu, hv⟩
    have hprod : x.1 * (u, v) ∈ T := T.mul_mem x.2 huv
    simpa [Prod.mul_def, hxu, hxv] using hprod

end BlockDiagonalGoursatData

/-- Complete block-diagonal producer output: exact coordinate transport plus
the raw Goursat certificate for that coordinate subgroup. -/
structure BlockDiagonalGoursatProducer
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n))) where
  coordinate_recovers :
    (blockDiagonalCoordinateSubgroup A B S).map
      (blockDiagonalCoordinateHom A B) = S
  goursat :
    BlockDiagonalGoursatData (blockDiagonalCoordinateSubgroup A B S)

/-- Construct the production output from literal ambient containment and
surjectivity of both coordinate projections. -/
noncomputable def blockDiagonalGoursatProducer
    (A : Subgroup (Perm m)) (B : Subgroup (Perm n))
    (S : Subgroup (Perm (m + n)))
    (hS : S ≤ A.blockDiag B)
    (hA : Surjective
      (Prod.fst ∘ (blockDiagonalCoordinateSubgroup A B S).subtype))
    (hB : Surjective
      (Prod.snd ∘ (blockDiagonalCoordinateSubgroup A B S).subtype)) :
    BlockDiagonalGoursatProducer A B S := by
  let T := blockDiagonalCoordinateSubgroup A B S
  letI leftNormal : T.goursatFst.Normal :=
    Subgroup.normal_goursatFst hA
  letI rightNormal : T.goursatSnd.Normal :=
    Subgroup.normal_goursatSnd hB
  let hg := Subgroup.goursat_surjective hA hB
  let e := Classical.choose hg
  have he := Classical.choose_spec hg
  exact
    { coordinate_recovers :=
        map_blockDiagonalCoordinateSubgroup_eq A B S hS
      goursat :=
        { leftProjection_surjective := hA
          rightProjection_surjective := hB
          leftKernel_normal := leftNormal
          rightKernel_normal := rightNormal
          quotientEquiv := e
          quotientImage_eq_graph := he
          Q := A ⧸ T.goursatFst
          quotientGroup := inferInstance
          quotientFintype :=
            Fintype.ofFinite (A ⧸ T.goursatFst)
          quotientDecidableEq := Classical.decEq _
          leftQuotientEquiv := MulEquiv.refl _
          leftPhase := QuotientGroup.mk' T.goursatFst
          rightPhase := e.symm.toMonoidHom.comp
            (QuotientGroup.mk' T.goursatSnd)
          leftPhase_surjective :=
            QuotientGroup.mk'_surjective T.goursatFst
          rightPhase_surjective :=
            e.symm.surjective.comp
              (QuotientGroup.mk'_surjective T.goursatSnd)
          leftPhase_spec := fun _ => rfl
          rightPhase_spec := fun _ => rfl } }

namespace BlockDiagonalGoursatProducer

variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {S : Subgroup (Perm (m + n))}

abbrev CoordinateSubgroup (_d : BlockDiagonalGoursatProducer A B S) :
    Subgroup (A × B) :=
  blockDiagonalCoordinateSubgroup A B S

abbrev Quotient (d : BlockDiagonalGoursatProducer A B S) : Type :=
  d.goursat.Q

abbrev leftKernel (d : BlockDiagonalGoursatProducer A B S) :
    Subgroup A :=
  d.goursat.leftKernel

abbrev rightKernel (d : BlockDiagonalGoursatProducer A B S) :
    Subgroup B :=
  d.goursat.rightKernel

noncomputable def leftPhase
    (d : BlockDiagonalGoursatProducer A B S) :
    A →* d.Quotient :=
  d.goursat.leftPhase

noncomputable def rightPhase
    (d : BlockDiagonalGoursatProducer A B S) :
    B →* d.Quotient :=
  d.goursat.rightPhase

theorem leftPhase_surjective
    (d : BlockDiagonalGoursatProducer A B S) :
    Surjective d.leftPhase :=
  d.goursat.leftPhase_surjective

theorem rightPhase_surjective
    (d : BlockDiagonalGoursatProducer A B S) :
    Surjective d.rightPhase :=
  d.goursat.rightPhase_surjective

theorem leftProjection_surjective
    (d : BlockDiagonalGoursatProducer A B S) :
    Surjective (Prod.fst ∘ d.CoordinateSubgroup.subtype) :=
  d.goursat.leftProjection_surjective

theorem rightProjection_surjective
    (d : BlockDiagonalGoursatProducer A B S) :
    Surjective (Prod.snd ∘ d.CoordinateSubgroup.subtype) :=
  d.goursat.rightProjection_surjective

theorem coordinate_mem_iff_phase_eq
    (d : BlockDiagonalGoursatProducer A B S) (a : A) (b : B) :
    (a, b) ∈ d.CoordinateSubgroup ↔
      d.leftPhase a = d.rightPhase b :=
  d.goursat.mem_iff_phase_eq a b

/-- Literal production theorem for the original permutation subgroup. -/
theorem blockDiagPerm_mem_iff_phase_eq
    (d : BlockDiagonalGoursatProducer A B S)
    (a : A) (b : B) :
    blockDiagPerm (a : Perm m) (b : Perm n) ∈ S ↔
      d.leftPhase a = d.rightPhase b := by
  rw [← mem_blockDiagonalCoordinateSubgroup_iff]
  exact d.coordinate_mem_iff_phase_eq a b

end BlockDiagonalGoursatProducer

end PermGroupBoolean.Q2fpf
