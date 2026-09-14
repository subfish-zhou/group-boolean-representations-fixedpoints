import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.BoundaryFullSlabRigidity
import PermGroupBoolean.Q2fpf.DepthTwoCriticalPacketAnchorEscape
import PermGroupBoolean.Q2fpf.ThreeMixedActualAnchorDisjointEscape

open Set
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-!
# Arbitrary-`r` mixed critical packet escape

This module has two independent layers:

1. a genuine finite-cardinality classification for an arbitrary number `r` of
   dependent-product full slabs;
2. an honest packet-local API for arbitrary finite owner type `O`, with
   common-root anchor-complement escape and endpoint discharge.

The packet endpoint does **not** claim automatic extraction from abstract
weighted cover statements: it certifies only explicit packet data.
-/

section ArbitraryRFullSlabClassification

variable {O ι : Type _}
variable {F : ι → Type _}
variable [Fintype O] [DecidableEq O]
variable [DecidableEq ι]
variable [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

noncomputable def ownerPinsAtCoordinate
    (q : O → ι) (a : ∀ o, F (q o)) (i : ι) : Finset (F i) := by
  classical
  exact
    (Finset.univ : Finset {o : O // q o = i}).image
      (fun o => Eq.ndrec (a o.1) o.2)

theorem ownerPin_mem_ownerPinsAtCoordinate
    (q : O → ι) (a : ∀ o, F (q o)) (o : O) :
    a o ∈ ownerPinsAtCoordinate q a (q o) := by
  classical
  unfold ownerPinsAtCoordinate
  refine Finset.mem_image.mpr ?_
  refine ⟨⟨o, rfl⟩, by simp, ?_⟩
  simp

private theorem exists_owner_outside_coordinate_of_exists_owner_ne_canonical
    (q : O → ι) (oA : O)
    (hDiff : ∃ o : O, q o ≠ q oA)
    (i : ι) :
    ∃ o : O, q o ≠ i := by
  by_cases hi : i = q oA
  · rcases hDiff with ⟨o, ho⟩
    exact ⟨o, by simpa [hi] using ho⟩
  · exact ⟨oA, by simpa [eq_comm] using hi⟩

private theorem exists_value_outside_ownerPinsAtCoordinate
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hDiff : ∃ o : O, q o ≠ q oA)
    (i : ι) :
    ∃ v : F i, v ∉ ownerPinsAtCoordinate q a i := by
  classical
  obtain ⟨oOut, hoOut⟩ :=
    exists_owner_outside_coordinate_of_exists_owner_ne_canonical q oA hDiff i
  have hOwnersLt : Fintype.card {o : O // q o = i} < Fintype.card O := by
    exact Fintype.card_subtype_lt (p := fun o : O => q o = i) (x := oOut) hoOut
  have hPinsLe : (ownerPinsAtCoordinate q a i).card ≤ Fintype.card {o : O // q o = i} := by
    unfold ownerPinsAtCoordinate
    exact Finset.card_image_le
  have hPinsLtR : (ownerPinsAtCoordinate q a i).card < r := by
    have hlt : (ownerPinsAtCoordinate q a i).card < Fintype.card O :=
      lt_of_le_of_lt hPinsLe hOwnersLt
    simpa [hCardO] using hlt
  have hPinsLtCard : (ownerPinsAtCoordinate q a i).card < Fintype.card (F i) :=
    lt_of_lt_of_le hPinsLtR (hCardF i)
  obtain ⟨v, -, hvNot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := ownerPinsAtCoordinate q a i)
      (t := (Finset.univ : Finset (F i)))
      (by simpa using hPinsLtCard)
  exact ⟨v, hvNot⟩

noncomputable def slabEscapePoint
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hDiff : ∃ o : O, q o ≠ q oA) :
    ∀ i : ι, F i :=
  fun i =>
    Classical.choose
      (exists_value_outside_ownerPinsAtCoordinate q a oA r hCardO hCardF hDiff i)

private theorem slabEscapePoint_avoids_owner_slabs
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hDiff : ∃ o : O, q o ≠ q oA)
    (o : O) :
    slabEscapePoint q a oA r hCardO hCardF hDiff (q o) ≠ a o := by
  have hNotMem :=
    Classical.choose_spec
      (exists_value_outside_ownerPinsAtCoordinate q a oA r hCardO hCardF hDiff (q o))
  intro hEq
  apply hNotMem
  have hMem : a o ∈ ownerPinsAtCoordinate q a (q o) :=
    ownerPin_mem_ownerPinsAtCoordinate q a o
  have hMem' : slabEscapePoint q a oA r hCardO hCardF hDiff (q o) ∈
      ownerPinsAtCoordinate q a (q o) := by
    simpa [hEq] using hMem
  simpa [slabEscapePoint] using hMem'

theorem owner_fullSlabUnion_ne_univ_of_exists_owner_coord_ne
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hDiff : ∃ o : O, q o ≠ q oA) :
    (⋃ o, full_slab (q o) (a o)) ≠ (Set.univ : Set (∀ i, F i)) := by
  let x := slabEscapePoint q a oA r hCardO hCardF hDiff
  intro hCover
  have hxUnion : x ∈ (⋃ o, full_slab (q o) (a o)) := by
    have : x ∈ (Set.univ : Set (∀ i, F i)) := by simp
    exact hCover.symm ▸ this
  rcases Set.mem_iUnion.1 hxUnion with ⟨o, ho⟩
  exact
    (slabEscapePoint_avoids_owner_slabs q a oA r hCardO hCardF hDiff o)
      (mem_full_slab.mp ho)

theorem owner_fullSlabCover_forces_common_coordinate
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    ∀ o : O, q o = q oA := by
  have _ : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hTwo
  intro o
  by_contra ho
  have hDiff : ∃ o' : O, q o' ≠ q oA := ⟨o, ho⟩
  have hNotUniv :=
    owner_fullSlabUnion_ne_univ_of_exists_owner_coord_ne q a oA r hCardO hCardF hDiff
  exact hNotUniv hCover

noncomputable def transportOwnerPinToCanonical
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (hCommon : ∀ o : O, q o = q oA) :
    O → F (q oA) :=
  fun o => cast (congrArg F (hCommon o)) (a o)

private theorem cast_eval_eq_of_eq_index
    (q : O → ι) (oA o : O)
    (h : q o = q oA)
    (x : ∀ i : ι, F i) :
    cast (congrArg F h) (x (q o)) = x (q oA) := by
  have hxHeq : HEq (x (q o)) (x (q oA)) :=
    Eq.ndrec (motive := fun j => HEq (x (q o)) (x j)) (HEq.rfl) h
  exact (cast_eq_iff_heq).2 hxHeq

private noncomputable def defaultProductPointOfCardLowerBound
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i)) :
    ∀ i : ι, F i := by
  intro i
  refine Classical.choice (Fintype.card_pos_iff.mp ?_)
  have hrPos : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hTwo
  exact lt_of_lt_of_le hrPos (hCardF i)

theorem owner_fullSlabCover_forces_transportedPins_surjective
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    let hCommon := owner_fullSlabCover_forces_common_coordinate q a oA r hTwo hCardO hCardF hCover
    Function.Surjective (transportOwnerPinToCanonical q a oA hCommon) := by
  classical
  intro hCommon
  intro b
  let x0 := defaultProductPointOfCardLowerBound (F := F) r hTwo hCardF
  let x : ∀ i, F i := Function.update x0 (q oA) b
  have hxUnion : x ∈ (⋃ o, full_slab (q o) (a o)) := by
    have : x ∈ (Set.univ : Set (∀ i, F i)) := by simp
    exact hCover.symm ▸ this
  rcases Set.mem_iUnion.1 hxUnion with ⟨o, ho⟩
  refine ⟨o, ?_⟩
  have hxo : x (q o) = a o := mem_full_slab.mp ho
  have hxA : x (q oA) = b := by
    simp [x]
  have hfx :
      transportOwnerPinToCanonical q a oA hCommon o = x (q oA) := by
    calc
      transportOwnerPinToCanonical q a oA hCommon o
          = cast (congrArg F (hCommon o)) (a o) := rfl
      _ = cast (congrArg F (hCommon o)) (x (q o)) := by simpa [hxo]
      _ = x (q oA) := cast_eval_eq_of_eq_index q oA o (hCommon o) x
  exact hfx.trans hxA

theorem owner_fullSlabCover_forces_commonFactor_card_eq_r
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    Fintype.card (F (q oA)) = r := by
  classical
  let hCommon := owner_fullSlabCover_forces_common_coordinate q a oA r hTwo hCardO hCardF hCover
  have hSurj :
      Function.Surjective (transportOwnerPinToCanonical q a oA hCommon) :=
    owner_fullSlabCover_forces_transportedPins_surjective q a oA r hTwo hCardO hCardF hCover
  have hLe : Fintype.card (F (q oA)) ≤ r := by
    calc
      Fintype.card (F (q oA)) ≤ Fintype.card O :=
        Fintype.card_le_of_surjective (transportOwnerPinToCanonical q a oA hCommon) hSurj
      _ = r := hCardO
  exact Nat.le_antisymm hLe (hCardF (q oA))

theorem owner_fullSlabCover_forces_transportedPins_injective
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    let hCommon := owner_fullSlabCover_forces_common_coordinate q a oA r hTwo hCardO hCardF hCover
    Function.Injective (transportOwnerPinToCanonical q a oA hCommon) := by
  classical
  intro hCommon
  let f := transportOwnerPinToCanonical q a oA hCommon
  have hSurj : Function.Surjective f :=
    owner_fullSlabCover_forces_transportedPins_surjective q a oA r hTwo hCardO hCardF hCover
  by_contra hNotInj
  have hlt : Fintype.card (F (q oA)) < Fintype.card O :=
    Fintype.card_lt_of_surjective_not_injective f hSurj hNotInj
  have hCardEq : Fintype.card O = Fintype.card (F (q oA)) := by
    calc
      Fintype.card O = r := hCardO
      _ = Fintype.card (F (q oA)) := by
            symm
            exact owner_fullSlabCover_forces_commonFactor_card_eq_r q a oA r hTwo hCardO hCardF hCover
  have hltSelf : Fintype.card (F (q oA)) < Fintype.card (F (q oA)) := by
    simpa [hCardEq] using hlt
  exact Nat.lt_irrefl _ hltSelf

structure ArbitraryRMixedFullSlabClassification
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O) (r : ℕ) where
  commonCoordinate : ∀ o : O, q o = q oA
  commonFactor_card_eq_r : Fintype.card (F (q oA)) = r
  transportedPins_surjective :
    Function.Surjective (transportOwnerPinToCanonical q a oA commonCoordinate)
  transportedPins_injective :
    Function.Injective (transportOwnerPinToCanonical q a oA commonCoordinate)

theorem owner_fullSlabCover_classification
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    ArbitraryRMixedFullSlabClassification (F := F) q a oA r := by
  refine
    { commonCoordinate :=
        owner_fullSlabCover_forces_common_coordinate q a oA r hTwo hCardO hCardF hCover
      commonFactor_card_eq_r :=
        owner_fullSlabCover_forces_commonFactor_card_eq_r q a oA r hTwo hCardO hCardF hCover
      transportedPins_surjective :=
        owner_fullSlabCover_forces_transportedPins_surjective q a oA r hTwo hCardO hCardF hCover
      transportedPins_injective :=
        owner_fullSlabCover_forces_transportedPins_injective q a oA r hTwo hCardO hCardF hCover }

noncomputable def owner_fullSlabCover_ownerFactorEquiv
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    (hCover : (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i))) :
    O ≃ F (q oA) := by
  classical
  let cls := owner_fullSlabCover_classification (F := F) q a oA r hTwo hCardO hCardF hCover
  exact
    Equiv.ofBijective
      (transportOwnerPinToCanonical q a oA cls.commonCoordinate)
      ⟨cls.transportedPins_injective, cls.transportedPins_surjective⟩

theorem owner_actualTraceCover_forces_fullSlabRigidity
    (q : O → ι) (a : ∀ o, F (q o)) (oA : O)
    (r : ℕ)
    (hTwo : 2 ≤ r)
    (hCardO : Fintype.card O = r)
    (hCardF : ∀ i : ι, r ≤ Fintype.card (F i))
    {E : O → Set (∀ i, F i)}
    (hSub : ∀ o : O, E o ⊆ full_slab (q o) (a o))
    (hCover : (⋃ o, E o) = (Set.univ : Set (∀ i, F i))) :
    ∀ o : O, E o = full_slab (q o) (a o) := by
  have hSlabCover :
      (⋃ o, full_slab (q o) (a o)) = (Set.univ : Set (∀ i, F i)) := by
    apply Set.eq_of_subset_of_subset
    · simp
    · intro x hx
      have hxE : x ∈ (⋃ o, E o) := hCover.symm ▸ hx
      rcases Set.mem_iUnion.1 hxE with ⟨o, ho⟩
      exact Set.mem_iUnion.2 ⟨o, hSub o ho⟩
  let hCommon :=
    owner_fullSlabCover_forces_common_coordinate q a oA r hTwo hCardO hCardF hSlabCover
  let hInj :
      Function.Injective (transportOwnerPinToCanonical q a oA hCommon) :=
    owner_fullSlabCover_forces_transportedPins_injective q a oA r hTwo hCardO hCardF hSlabCover
  let f : O → F (q oA) := transportOwnerPinToCanonical q a oA hCommon
  intro o
  apply Set.eq_of_subset_of_subset (hSub o)
  intro x hxSlab
  have hxE : x ∈ (⋃ o, E o) := hCover.symm ▸ Set.mem_univ x
  rcases Set.mem_iUnion.1 hxE with ⟨o', ho'⟩
  have hxSlab' : x ∈ full_slab (q o') (a o') := hSub o' ho'
  have hfo' : f o' = f o := by
    have hxo : x (q o) = a o := mem_full_slab.mp hxSlab
    have hxo' : x (q o') = a o' := mem_full_slab.mp hxSlab'
    have hfo'Eq : f o' = x (q oA) := by
      calc
        f o' = cast (congrArg F (hCommon o')) (a o') := rfl
        _ = cast (congrArg F (hCommon o')) (x (q o')) := by simpa [hxo']
        _ = x (q oA) := cast_eval_eq_of_eq_index q oA o' (hCommon o') x
    have hfoEq : f o = x (q oA) := by
      calc
        f o = cast (congrArg F (hCommon o)) (a o) := rfl
        _ = cast (congrArg F (hCommon o)) (x (q o)) := by simpa [hxo]
        _ = x (q oA) := cast_eval_eq_of_eq_index q oA o (hCommon o) x
    exact hfo'Eq.trans hfoEq.symm
  have ho'Eq : o' = o := hInj hfo'
  subst ho'Eq
  exact ho'

end ArbitraryRFullSlabClassification

section ArbitraryRPacket

variable {n : ℕ}
variable {O : Type _}
variable [Fintype O] [DecidableEq O]

structure ArbitraryRMixedCriticalPacketData
    (oA : O)
    (r : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  two_le_r : 2 ≤ r
  card_owner_eq_r : Fintype.card O = r
  qRoot : SourceOrbitQuotient (n := n) G
  H : O → Subgroup (Equiv.Perm (Fin n))
  witness : ∀ o : O, VariableZeroPatchMergeWitness (n := n) G (H o)
  ownerPinData :
    ∀ o : O, OrientedAnchoredBoundaryPinData (n := n) t (witness o) qRoot
  ownerLiteral :
    ∀ o : O,
      FactoredLiteralAnchorOccurrence
        (n := n) t (H o) qRoot ((ownerPinData o).pinned)
  ownerMixedLeg :
    ∀ o : O,
      SameOwnerMixedLegCertificate
        (n := n) t (H o) qRoot
        (witness o) (ownerPinData o) (ownerLiteral o)
  ownerPins_surjective :
    Function.Surjective (fun o : O => (ownerPinData o).pinned)
  localFactor_card_ge_r : r ≤ Fintype.card (LocalFactor (n := n) G qRoot)
  ownerA_pin_target :
    (ownerPinData oA).pinned.target =
      sourceOrbitRepresentative (n := n) G qRoot
  D : VariableZeroPatchData (n := n) G t
  DRootChoiceEqA :
    D.zeroOrbitLocalFactor qRoot ((ownerPinData oA).rootRepresentativeZero) =
      (ownerPinData oA).pinned

namespace ArbitraryRMixedCriticalPacketData

variable {oA : O} {r : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

abbrev ownerQ2
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) : SourceOrbitQuotient (n := n) G :=
  OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.witness o)

abbrev isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) : Prop :=
  (d.ownerPinData o).pinned.target =
    sourceOrbitRepresentative (n := n) G d.qRoot

def ownerLiteralOccurrence
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    LiteralAnchorOccurrence (n := n) t (d.H o) d.qRoot
      ((d.ownerPinData o).pinned) :=
  (d.ownerLiteral o).toLiteralAnchorOccurrence

theorem ownerLiteral_row_eq_q2Representative
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    (d.ownerLiteral o).row =
      sourceOrbitRepresentative (n := n) G (d.ownerQ2 o) :=
  (d.ownerMixedLeg o).row_eq_q2Representative

theorem ownerLiteral_row_orbit_eq_q2
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) = d.ownerQ2 o := by
  rw [d.ownerLiteral_row_eq_q2Representative o]
  simp [ownerQ2]

theorem ownerLiteral_row_eq_of_ownerQ2_eq
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o₁ o₂ : O}
    (hQ2 : d.ownerQ2 o₁ = d.ownerQ2 o₂) :
    (d.ownerLiteral o₁).row = (d.ownerLiteral o₂).row := by
  calc
    (d.ownerLiteral o₁).row =
      sourceOrbitRepresentative (n := n) G (d.ownerQ2 o₁) :=
        d.ownerLiteral_row_eq_q2Representative o₁
    _ = sourceOrbitRepresentative (n := n) G (d.ownerQ2 o₂) := by simpa [hQ2]
    _ = (d.ownerLiteral o₂).row :=
      (d.ownerLiteral_row_eq_q2Representative o₂).symm

theorem isAPinOwner_oA
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    d.isAPinOwner oA :=
  d.ownerA_pin_target

theorem rootRepresentative_ne_zero
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.zero := by
  simpa [d.ownerPinData oA |>.root_eq_q1] using
    (d.witness oA).sourceOrbitRepresentative_q1_ne_zero

theorem rootRepresentative_ne_one
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.one := by
  simpa [d.ownerPinData oA |>.root_eq_q1] using
    (d.witness oA).sourceOrbitRepresentative_q1_ne_one

theorem ownerA_pin_target_ne_zero
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    (d.ownerPinData oA).pinned.target ≠ BoolSeq.zero := by
  simpa [d.ownerA_pin_target] using d.rootRepresentative_ne_zero

theorem ownerA_pin_target_ne_one
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    (d.ownerPinData oA).pinned.target ≠ BoolSeq.one := by
  simpa [d.ownerA_pin_target] using d.rootRepresentative_ne_one

theorem rootLocalFactor_card_eq_r
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    Fintype.card (LocalFactor (n := n) G d.qRoot) = r := by
  have hLe : Fintype.card (LocalFactor (n := n) G d.qRoot) ≤ r := by
    calc
      Fintype.card (LocalFactor (n := n) G d.qRoot) ≤ Fintype.card O :=
        Fintype.card_le_of_surjective (fun o : O => (d.ownerPinData o).pinned)
          d.ownerPins_surjective
      _ = r := d.card_owner_eq_r
  exact Nat.le_antisymm hLe d.localFactor_card_ge_r

theorem ownerPin_eq_ownerA_of_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    (d.ownerPinData o).pinned = (d.ownerPinData oA).pinned := by
  apply LocalFactor.ext
  calc
    (d.ownerPinData o).pinned.target =
      sourceOrbitRepresentative (n := n) G d.qRoot := hA
    _ = (d.ownerPinData oA).pinned.target := d.ownerA_pin_target.symm

theorem rootChoice_eq_ownerPin_of_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
      (d.ownerPinData o).pinned := by
  have hRootZeroEq :
      (d.ownerPinData o).rootRepresentativeZero =
        (d.ownerPinData oA).rootRepresentativeZero :=
    Subsingleton.elim _ _
  calc
    d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero)
        = d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData oA).rootRepresentativeZero) := by
            simpa [hRootZeroEq]
    _ = (d.ownerPinData oA).pinned := d.DRootChoiceEqA
    _ = (d.ownerPinData o).pinned := (d.ownerPin_eq_ownerA_of_isAPinOwner hA).symm

theorem ownerLiteral_row_ne_of_isAPinOwner_vs_not
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {oA' o : O}
    (hA : d.isAPinOwner oA')
    (hNotA : ¬ d.isAPinOwner o) :
    (d.ownerLiteral oA').row ≠ (d.ownerLiteral o).row := by
  exact
    LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      (d.ownerLiteralOccurrence oA') (d.ownerLiteralOccurrence o)
      hA hNotA

def ownerFullSupport
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    Set (BoolSeq n) :=
  literalAnchorSupport (n := n) t (d.H o) d.qRoot ((d.ownerPinData o).pinned)

theorem fullSupport_disjoint_of_isAPinOwner_of_not_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {oA' o : O}
    (hA : d.isAPinOwner oA')
    (hNotA : ¬ d.isAPinOwner o) :
    Disjoint (d.ownerFullSupport oA') (d.ownerFullSupport o) := by
  refine Set.disjoint_left.2 ?_
  intro row hrowA hrow
  rcases hrowA with ⟨occA, hOccA⟩
  rcases hrow with ⟨occ, hOcc⟩
  have hRow : occA.row = occ.row := hOccA.trans hOcc.symm
  exact
    (LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      occA occ hA hNotA) hRow

noncomputable def selectedSupportA
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    Finset (BoolSeq n) := by
  classical
  exact
    ((Finset.univ : Finset O).filter fun o => d.isAPinOwner o).image
      fun o => (d.ownerLiteral o).row

theorem mem_selectedSupportA_iff
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {row : BoolSeq n} :
    row ∈ d.selectedSupportA ↔
      ∃ o : O, d.isAPinOwner o ∧ (d.ownerLiteral o).row = row := by
  classical
  unfold selectedSupportA
  simp

theorem selectedSupportA_hits_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    (d.ownerLiteral o).row ∈ d.selectedSupportA := by
  exact (d.mem_selectedSupportA_iff).2 ⟨o, hA, rfl⟩

theorem selectedSupportA_misses_not_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hNotA : ¬ d.isAPinOwner o) :
    (d.ownerLiteral o).row ∉ d.selectedSupportA := by
  intro hMem
  rcases (d.mem_selectedSupportA_iff).1 hMem with ⟨oA', hA, hRowEq⟩
  exact d.ownerLiteral_row_ne_of_isAPinOwner_vs_not hA hNotA hRowEq

def selectedOrbitPred
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (q : SourceOrbitQuotient (n := n) G) : Prop :=
  ∃ row : BoolSeq n, row ∈ d.selectedSupportA ∧
    (⟦row⟧ : SourceOrbitQuotient (n := n) G) = q

theorem selectedOrbitPred_hits_isAPinOwner_q2
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    d.selectedOrbitPred (d.ownerQ2 o) := by
  refine ⟨(d.ownerLiteral o).row, d.selectedSupportA_hits_isAPinOwner hA, ?_⟩
  exact d.ownerLiteral_row_orbit_eq_q2 o

theorem ownerQ2_ne_of_isAPinOwner_vs_not
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {oA' o : O}
    (hA : d.isAPinOwner oA')
    (hNotA : ¬ d.isAPinOwner o) :
    d.ownerQ2 o ≠ d.ownerQ2 oA' := by
  intro hEq
  have hRowEq : (d.ownerLiteral o).row = (d.ownerLiteral oA').row :=
    d.ownerLiteral_row_eq_of_ownerQ2_eq hEq
  exact d.ownerLiteral_row_ne_of_isAPinOwner_vs_not hA hNotA hRowEq.symm

theorem selectedOrbitPred_misses_not_isAPinOwner_q2
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hNotA : ¬ d.isAPinOwner o) :
    ¬ d.selectedOrbitPred (d.ownerQ2 o) := by
  intro hSel
  rcases hSel with ⟨row, hRowMem, hRowOrbit⟩
  rcases (d.mem_selectedSupportA_iff).1 hRowMem with ⟨oA', hA, hRowEq⟩
  have hqA : (⟦(d.ownerLiteral oA').row⟧ : SourceOrbitQuotient (n := n) G) = d.ownerQ2 o := by
    simpa [hRowEq] using hRowOrbit
  have hqA' : d.ownerQ2 oA' = d.ownerQ2 o := by
    exact (d.ownerLiteral_row_orbit_eq_q2 oA').symm.trans hqA
  exact (d.ownerQ2_ne_of_isAPinOwner_vs_not hA hNotA) hqA'.symm

theorem selectedOrbitPred_iff_isAPinOwner_q2
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    d.selectedOrbitPred (d.ownerQ2 o) ↔ d.isAPinOwner o := by
  constructor
  · intro hSel
    by_cases hA : d.isAPinOwner o
    · exact hA
    · exact False.elim (d.selectedOrbitPred_misses_not_isAPinOwner_q2 hA hSel)
  · intro hA
    exact d.selectedOrbitPred_hits_isAPinOwner_q2 hA

theorem selectedOrbitPred_hits_ownerLiteral_row_orbit_of_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    d.selectedOrbitPred (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) := by
  simpa [d.ownerLiteral_row_orbit_eq_q2 o] using
    d.selectedOrbitPred_hits_isAPinOwner_q2 hA

theorem selectedOrbitPred_misses_ownerLiteral_row_orbit_of_not_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hNotA : ¬ d.isAPinOwner o) :
    ¬ d.selectedOrbitPred (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) := by
  simpa [d.ownerLiteral_row_orbit_eq_q2 o] using
    d.selectedOrbitPred_misses_not_isAPinOwner_q2 hNotA

theorem ownerLiteral_target_ne_zero
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    t (d.ownerLiteral o).row ≠ BoolSeq.zero := by
  intro hZero
  have hPinZero : (d.ownerPinData o).pinned.target = BoolSeq.zero := by
    calc
      (d.ownerPinData o).pinned.target =
          (t (d.ownerLiteral o).row).rightAct ((d.ownerLiteral o).transporter) := by
            symm
            exact (d.ownerLiteralOccurrence o).target_to_pin
      _ = BoolSeq.zero := by
            simpa [FactoredLiteralAnchorOccurrence.transporter, hZero]
  exact (d.ownerPinData o).pinned.nonzero hPinZero

theorem target_ne_zero_of_sameOrbit_as_ownerLiteral_row
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) :
    t x ≠ BoolSeq.zero := by
  intro hxZero
  have hRepZeroX :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero :=
    (d.D.representativeZeroIff x).2 hxZero
  have hRepZeroLiteral :
      t (sourceOrbitRepresentative (n := n) G
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero := by
    simpa [hx] using hRepZeroX
  exact d.ownerLiteral_target_ne_zero o
    ((d.D.representativeZeroIff (d.ownerLiteral o).row).1 hRepZeroLiteral)

noncomputable def compiledMap
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    BoolSeq n → BoolSeq n := by
  classical
  exact commonRootAnchorComplementEscapeMap (n := n) d.D d.selectedOrbitPred

theorem compiledMap_apply_complement_of_sameOrbit_as_APinOwner_row
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) :
    d.compiledMap x = (t x).complement := by
  classical
  have hxNe : t x ≠ BoolSeq.zero :=
    d.target_ne_zero_of_sameOrbit_as_ownerLiteral_row o hx
  have hSel :
      d.selectedOrbitPred (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
    rw [hx]
    exact d.selectedOrbitPred_hits_ownerLiteral_row_orbit_of_isAPinOwner hA
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
      (n := n) d.D d.selectedOrbitPred hxNe hSel

theorem compiledMap_ownerLiteral_row_eq_complement_of_isAPinOwner
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {o : O}
    (hA : d.isAPinOwner o) :
    d.compiledMap (d.ownerLiteral o).row =
      (t (d.ownerLiteral o).row).complement :=
  d.compiledMap_apply_complement_of_sameOrbit_as_APinOwner_row hA rfl

theorem selectedOrbit_rep_ne_one
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    ∀ q : SourceOrbitQuotient (n := n) G,
      d.selectedOrbitPred q →
        t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one := by
  intro q hSel
  rcases hSel with ⟨row, hRowMem, hRowOrbit⟩
  rcases (d.mem_selectedSupportA_iff).1 hRowMem with ⟨o, hA, hRowEq⟩
  have hPinANeOne : (d.ownerPinData o).pinned.target ≠ BoolSeq.one := by
    rw [hA]
    exact d.rootRepresentative_ne_one
  have hTransportNeOne :
      mergeTransportAlongWitness (n := n) (d.witness o)
        ((d.ownerPinData o).pinned.target) ≠ BoolSeq.one :=
    mergeTransportAlongWitness_ne_one (n := n) (w := d.witness o) hPinANeOne
  have hQEq : q = d.ownerQ2 o := by
    calc
      q = (⟦row⟧ : SourceOrbitQuotient (n := n) G) := hRowOrbit.symm
      _ = (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) := by
            simpa [hRowEq]
      _ = d.ownerQ2 o := d.ownerLiteral_row_orbit_eq_q2 o
  intro hOne
  apply hTransportNeOne
  calc
    mergeTransportAlongWitness (n := n) (d.witness o)
        ((d.ownerPinData o).pinned.target) =
          t (sourceOrbitRepresentative (n := n) G (d.ownerQ2 o)) :=
      (d.ownerPinData o).orientedTargetEquation.symm
    _ = t (sourceOrbitRepresentative (n := n) G q) := by simpa [hQEq]
    _ = BoolSeq.one := hOne

theorem compiledMap_isGMap
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    IsGMap G d.compiledMap := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_isGMap
      (n := n) d.D d.selectedOrbitPred

theorem compiledMap_ne_zero
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (x : BoolSeq n) :
    d.compiledMap x ≠ BoolSeq.zero := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_ne_zero
      (n := n) d.D d.selectedOrbitPred d.selectedOrbit_rep_ne_one x

noncomputable def compiledNowhereZeroGMap
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    NowhereZeroGMap G where
  toFun := d.compiledMap
  isGMap := d.compiledMap_isGMap
  nowhereZero := d.compiledMap_ne_zero

theorem not_isGMap_owner
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (o : O) :
    ¬ IsGMap (d.H o) d.compiledMap := by
  classical
  by_cases hA : d.isAPinOwner o
  · have hRootPinned :
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
          (d.ownerPinData o).pinned :=
      d.rootChoice_eq_ownerPin_of_isAPinOwner hA
    have hQ2Sel : d.selectedOrbitPred (d.ownerQ2 o) :=
      d.selectedOrbitPred_hits_isAPinOwner_q2 hA
    simpa [compiledMap] using
      (d.ownerPinData o).not_isGMap_of_rootChoice_eq_pinned_of_q2_selected
        (D := d.D) (selected := d.selectedOrbitPred) hRootPinned hQ2Sel
  · intro hMap
    have hQ2NotSel : ¬ d.selectedOrbitPred (d.ownerQ2 o) :=
      d.selectedOrbitPred_misses_not_isAPinOwner_q2 hA
    have hRootPinned :
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
          (d.ownerPinData o).pinned :=
      (d.ownerPinData o).rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
        (D := d.D) (selected := d.selectedOrbitPred)
        (by simpa [compiledMap] using hMap)
        hQ2NotSel
    have hRootZeroEq :
        (d.ownerPinData o).rootRepresentativeZero =
          (d.ownerPinData oA).rootRepresentativeZero :=
      Subsingleton.elim _ _
    have hRootPinned' :
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData oA).rootRepresentativeZero) =
          (d.ownerPinData o).pinned := by
      simpa [hRootZeroEq] using hRootPinned
    have hPinEq : (d.ownerPinData oA).pinned = (d.ownerPinData o).pinned := by
      calc
        (d.ownerPinData oA).pinned =
            d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData oA).rootRepresentativeZero) := by
              symm
              exact d.DRootChoiceEqA
        _ = (d.ownerPinData o).pinned := hRootPinned'
    have hTargetEq :
        (d.ownerPinData o).pinned.target =
          sourceOrbitRepresentative (n := n) G d.qRoot := by
      calc
        (d.ownerPinData o).pinned.target = (d.ownerPinData oA).pinned.target := by
          simpa using congrArg LocalFactor.target hPinEq.symm
        _ = sourceOrbitRepresentative (n := n) G d.qRoot := d.ownerA_pin_target
    exact hA hTargetEq

noncomputable def ownerSubgroupsFinset
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact (Finset.univ : Finset O).image d.H

theorem not_isGMap_of_mem_ownerSubgroupsFinset
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hK : K ∈ d.ownerSubgroupsFinset) :
    ¬ IsGMap K d.compiledMap := by
  classical
  rcases Finset.mem_image.mp hK with ⟨o, -, rfl⟩
  exact d.not_isGMap_owner o

/-- Honest packet-owner exhaustiveness for minimal source-merging overgroups. -/
def MinimalSourceMergeOwnerExhaustive
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) : Prop :=
  ∀ K : Subgroup (Equiv.Perm (Fin n)),
    IsMinimalProperOvergroup G K →
    SourceOrbitMerge G K →
    K ∈ d.ownerSubgroupsFinset

/-- Packet-external source-merge firewall for arbitrary finite owner packet. -/
structure ExternalSourceMergeFailureCertificate
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t) : Prop where
  fails_external :
    ∀ K : Subgroup (Equiv.Perm (Fin n)),
      IsMinimalProperOvergroup G K →
      SourceOrbitMerge G K →
      K ∉ d.ownerSubgroupsFinset →
      ¬ IsGMap K d.compiledMap

theorem externalSourceMergeFailureCertificate_of_minimalSourceMergeOwnerExhaustive
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hexhaustive : MinimalSourceMergeOwnerExhaustive d) :
    ExternalSourceMergeFailureCertificate d := by
  refine ⟨?_⟩
  intro K hMin hMerge hNotOwner hKMap
  exact hNotOwner (hexhaustive K hMin hMerge)

theorem conditional_not_isGMap_of_minimalProperOvergroup
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d)
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hMin : IsMinimalProperOvergroup G K) :
    ¬ IsGMap K d.compiledMap := by
  classical
  intro hKMap
  by_cases hMerge : SourceOrbitMerge G K
  · by_cases hPacket : K ∈ d.ownerSubgroupsFinset
    · exact d.not_isGMap_of_mem_ownerSubgroupsFinset hPacket hKMap
    · exact hexternal.fails_external K hMin hMerge hPacket hKMap
  · have htK : IsGMap K t :=
      isGMap_of_commonRootAnchorComplementEscape_isGMap_of_noSourceOrbitMerge
        (n := n) hMin.1.le d.D d.selectedOrbitPred hMerge
          (by simpa [compiledMap] using hKMap)
    have hKleG : K ≤ G := by
      have hKleSym : K ≤ Sym t := IsGMap.le_Sym htK
      simpa [hSym] using hKleSym
    exact hMin.1.not_ge hKleG

theorem conditional_not_mem_minimalProperOvergroupEventUnion
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    d.compiledNowhereZeroGMap ∉ minimalProperOvergroupEventUnion (n := n) G := by
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨K, hMin, hEvent⟩
  have hKMap : IsGMap K d.compiledMap := by
    simpa [compiledNowhereZeroGMap, compiledMap] using hEvent
  exact d.conditional_not_isGMap_of_minimalProperOvergroup hSym hexternal hMin hKMap

theorem conditional_Sym_compiledMap_eq
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    Sym d.compiledNowhereZeroGMap.toFun = G := by
  exact
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n) (G := G) (t := d.compiledNowhereZeroGMap)).1
      (d.conditional_not_mem_minimalProperOvergroupEventUnion hSym hexternal)

theorem conditional_fpfRepresentable
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  exact ⟨d.compiledNowhereZeroGMap, d.conditional_Sym_compiledMap_eq hSym hexternal⟩

theorem conditional_Sym_compiledMap_eq_of_minimalSourceMergeOwnerExhaustive
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexhaustive : MinimalSourceMergeOwnerExhaustive d) :
    Sym d.compiledNowhereZeroGMap.toFun = G := by
  exact
    d.conditional_Sym_compiledMap_eq hSym
      (d.externalSourceMergeFailureCertificate_of_minimalSourceMergeOwnerExhaustive
        hexhaustive)

theorem conditional_fpfRepresentable_of_minimalSourceMergeOwnerExhaustive
    [NeZero n]
    (d : ArbitraryRMixedCriticalPacketData (n := n) oA r G t)
    (hSym : Sym t = G)
    (hexhaustive : MinimalSourceMergeOwnerExhaustive d) :
    FPFRepresentable G := by
  exact
    d.conditional_fpfRepresentable hSym
      (d.externalSourceMergeFailureCertificate_of_minimalSourceMergeOwnerExhaustive
        hexhaustive)

end ArbitraryRMixedCriticalPacketData

end ArbitraryRPacket

end PermGroupBoolean.Q2fpf
