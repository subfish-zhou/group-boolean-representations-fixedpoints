import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2
import Mathlib.Tactic

/-!
# Actual singleton block profiles for minimal blocks of size `d ≥ 4`

The encoder in this file is not an abstract packet.  A state chooses one actual
endpoint in every translate of the minimal block, numbered by `Fin d`; decoding
produces the corresponding Boolean row on the original `Fin n`.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n d : Nat}

/-- Every translate of a `d`-point minimal block again has cardinality `d`. -/
theorem minimalBlockIndex_ncard_eq_d
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (C : MinimalBlockIndex G himp) : C.1.ncard = d := by
  classical
  obtain ⟨σ, _, hb⟩ := C.2
  rw [hb, Set.ncard_image_of_injective _ σ.injective, hd]

/-- A canonical symbolic numbering of the endpoints in every actual block. -/
noncomputable def dGe4EndpointEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (C : MinimalBlockIndex G himp) :
    C.1 ≃ Fin d := by
  classical
  letI : Fintype C.1 := Fintype.ofFinite C.1
  apply Fintype.equivFinOfCardEq
  calc
    Fintype.card C.1 = C.1.toFinset.card := (Set.toFinset_card C.1).symm
    _ = C.1.ncard := (Set.ncard_eq_toFinset_card C.1).symm
    _ = d := minimalBlockIndex_ncard_eq_d G himp hd C

/-- The finite endpoint state: one `Fin d` mark in every actual minimal block. -/
abbrev DGe4BlockState (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (d : Nat) := MinimalBlockIndex G himp → Fin d

/-- Decode endpoint marks to an actual Boolean row on the original ground set. -/
noncomputable def decodeDGe4BlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (q : DGe4BlockState G himp d) : BoolSeq n := by
  classical
  intro i
  let C := minimalBlockOf G himp i
  exact decide (dGe4EndpointEquiv G himp hd C
    ⟨i, mem_minimalBlockOf G himp i⟩ = q C)

@[simp] theorem decodeDGe4BlockState_eq_true_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (q : DGe4BlockState G himp d) (C : MinimalBlockIndex G himp)
    (i : Fin n) (hi : i ∈ C.1) :
    decodeDGe4BlockState G himp hd q i = true ↔
      dGe4EndpointEquiv G himp hd C ⟨i, hi⟩ = q C := by
  classical
  have heq := minimalBlockOf_eq_of_mem G himp i C hi
  subst C
  simp [decodeDGe4BlockState]

/-- Every decoded block has exactly its marked true endpoint. -/
@[simp] theorem onesInBlock_decodeDGe4BlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (q : DGe4BlockState G himp d) (C : MinimalBlockIndex G himp) :
    onesInBlock (decodeDGe4BlockState G himp hd q) C.1 = 1 := by
  classical
  rw [← ncard_trueEndpointsInBlock, Set.ncard_eq_one]
  let j : C.1 := (dGe4EndpointEquiv G himp hd C).symm (q C)
  refine ⟨j, Set.ext ?_⟩
  intro i
  rw [Set.mem_singleton_iff]
  change decodeDGe4BlockState G himp hd q i.1 = true ↔ i = j
  rw [decodeDGe4BlockState_eq_true_iff G himp hd q C i.1 i.2]
  constructor
  · intro h
    apply (dGe4EndpointEquiv G himp hd C).injective
    simpa [j] using h
  · rintro rfl
    simp [j]

/-- The honest actual singleton profile over the minimal block orbit. -/
def DGe4ActualProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Set (BoolSeq n) :=
  {x | ∀ C : MinimalBlockIndex G himp, onesInBlock x C.1 = 1}

@[simp] theorem mem_DGe4ActualProfile_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (x : BoolSeq n) :
    x ∈ DGe4ActualProfile G himp ↔
      ∀ C : MinimalBlockIndex G himp, onesInBlock x C.1 = 1 := Iff.rfl

/-- Decoding always lands in the actual profile. -/
theorem decodeDGe4BlockState_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (q : DGe4BlockState G himp d) :
    decodeDGe4BlockState G himp hd q ∈ DGe4ActualProfile G himp :=
  fun C => onesInBlock_decodeDGe4BlockState G himp hd q C

/-- Encode an actual row by numbering its unique true endpoint in each block. -/
noncomputable def encodeDGe4ActualProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (x : {x : BoolSeq n // x ∈ DGe4ActualProfile G himp}) :
    DGe4BlockState G himp d :=
  fun C => dGe4EndpointEquiv G himp hd C
    (singletonEndpoint x.1 C.1 (x.2 C))

/-- Decoder after encoder is equality of actual rows, coordinate by coordinate. -/
theorem decode_encodeDGe4ActualProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (x : {x : BoolSeq n // x ∈ DGe4ActualProfile G himp}) :
    decodeDGe4BlockState G himp hd (encodeDGe4ActualProfile G himp hd x) = x.1 := by
  classical
  funext i
  let C := minimalBlockOf G himp i
  have hi : i ∈ C.1 := mem_minimalBlockOf G himp i
  apply Bool.eq_iff_iff.mpr
  rw [decodeDGe4BlockState_eq_true_iff G himp hd _ C i hi]
  change dGe4EndpointEquiv G himp hd C ⟨i, hi⟩ =
      dGe4EndpointEquiv G himp hd C (singletonEndpoint x.1 C.1 (x.2 C)) ↔ _
  rw [(dGe4EndpointEquiv G himp hd C).injective.eq_iff]
  constructor
  · intro heq
    have hval : i = (singletonEndpoint x.1 C.1 (x.2 C)).1 :=
      congrArg Subtype.val heq
    rw [hval]
    exact singletonEndpoint_true x.1 C.1 (x.2 C)
  · intro htrue
    exact eq_singletonEndpoint_of_true x.1 C.1 (x.2 C) ⟨i, hi⟩ htrue

/-- Encoder after decoder recovers every symbolic endpoint mark. -/
theorem encode_decodeDGe4BlockState
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d)
    (q : DGe4BlockState G himp d) :
    encodeDGe4ActualProfile G himp hd
      ⟨decodeDGe4BlockState G himp hd q,
        decodeDGe4BlockState_mem G himp hd q⟩ = q := by
  classical
  funext C
  apply (dGe4EndpointEquiv G himp hd C).symm.injective
  simp only [Equiv.symm_apply_apply, encodeDGe4ActualProfile]
  symm
  apply eq_singletonEndpoint_of_true
  exact (decodeDGe4BlockState_eq_true_iff G himp hd q C
    ((dGe4EndpointEquiv G himp hd C).symm (q C)).1
    ((dGe4EndpointEquiv G himp hd C).symm (q C)).2).2 (by simp)

/-- Actual Boolean rows are exactly equivalent to the finite endpoint encoder. -/
noncomputable def dGe4ActualProfileEquiv
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    {x : BoolSeq n // x ∈ DGe4ActualProfile G himp} ≃
      DGe4BlockState G himp d where
  toFun := encodeDGe4ActualProfile G himp hd
  invFun := fun q => ⟨decodeDGe4BlockState G himp hd q,
    decodeDGe4BlockState_mem G himp hd q⟩
  left_inv := fun x => Subtype.ext (decode_encodeDGe4ActualProfile G himp hd x)
  right_inv := encode_decodeDGe4BlockState G himp hd

noncomputable instance dGe4ActualProfileFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype {x : BoolSeq n // x ∈ DGe4ActualProfile G himp} :=
  Fintype.ofFinite _

/-- Exact symbolic cardinality of the actual profile. -/
theorem card_DGe4ActualProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) :
    Fintype.card {x : BoolSeq n // x ∈ DGe4ActualProfile G himp} =
      d ^ blockCount G himp := by
  classical
  rw [Fintype.card_congr (dGe4ActualProfileEquiv G himp hd),
    Fintype.card_fun, Fintype.card_fin]
  rfl

/-- For `d ≥ 4` the actual singleton profile is positive. -/
theorem DGe4ActualProfile_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d) :
    (DGe4ActualProfile G himp).Nonempty := by
  let q : DGe4BlockState G himp d := fun _ => ⟨0, by omega⟩
  exact ⟨decodeDGe4BlockState G himp hd q,
    decodeDGe4BlockState_mem G himp hd q⟩

/-- Every row in the positive singleton profile has both Boolean values. -/
theorem DGe4ActualProfile_has_false_and_true
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (x : BoolSeq n) (hx : x ∈ DGe4ActualProfile G himp) :
    (∃ i, x i = false) ∧ ∃ j, x j = true := by
  classical
  let C : MinimalBlockIndex G himp :=
    ⟨minimalBlock G himp, ⟨1, G.one_mem, by simp⟩⟩
  have hC : onesInBlock x C.1 = 1 := hx C
  have hj : x (singletonEndpoint x C.1 hC).1 = true :=
    singletonEndpoint_true x C.1 hC
  refine ⟨?_, ⟨(singletonEndpoint x C.1 hC).1, hj⟩⟩
  by_contra hnone
  push_neg at hnone
  have hall : trueEndpointsInBlock x C.1 = Set.univ := by
    ext i
    simp only [trueEndpointsInBlock, Set.mem_univ, iff_true]
    cases hxi : x i.1 with
    | false => exact (hnone i.1 hxi).elim
    | true => exact hxi
  have hcard : onesInBlock x C.1 = d := by
    rw [← ncard_trueEndpointsInBlock, hall]
    calc
      (Set.univ : Set C.1).ncard = C.1.ncard := by
        apply Set.ncard_congr (fun i _ => i.1)
        · simp
        · intro i j _ _ hij
          exact Subtype.ext hij
        · intro i hi
          exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
      _ = d := minimalBlockIndex_ncard_eq_d G himp hd C
  omega

/-- Under transitivity, every actual profile row is genuinely moved. -/
theorem DGe4ActualProfile_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (x : BoolSeq n) (hx : x ∈ DGe4ActualProfile G himp) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  obtain ⟨hx0, hx1⟩ := DGe4ActualProfile_has_false_and_true G himp hd hd4 x hx
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x hx0 hx1

end BooleanQ2.DanusTransitive
