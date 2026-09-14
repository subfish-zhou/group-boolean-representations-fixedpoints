import PermGroupBoolean.Core
import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2fpf.RegularCycleDirectFPF
import PermGroupBoolean.Q2fpf.RegularDihedralDirectFPF
import Mathlib.Data.Fintype.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-! A verified literal prefix for the R1288 construction.

The carrier is obtained from the canonical finite-vector carrier
`Fin k → Bool` by `Fintype.equivFin`; the displayed carrier is therefore
literally `Fin (2^k)`.
-/

abbrev BitVector (k : ℕ) := Fin k → Bool

def bitXor (x y : BitVector k) : BitVector k :=
  fun i => Bool.xor (x i) (y i)

@[simp] theorem bitXor_apply (x y : BitVector k) (i : Fin k) :
    bitXor x y i = Bool.xor (x i) (y i) := rfl

theorem bitXor_self (x : BitVector k) : bitXor x x = fun _ => false := by
  funext i
  cases x i <;> simp [bitXor]

theorem bitXor_zero (x : BitVector k) :
    bitXor x (fun _ => false) = x := by
  funext i
  cases h : x i <;> simp [bitXor, h]

theorem bitXor_comm (x y : BitVector k) : bitXor x y = bitXor y x := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [bitXor, hx, hy]

theorem bitXor_bitXor (x y : BitVector k) :
    bitXor x (bitXor x y) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [bitXor, hx, hy]

theorem bitXor_right_self (x t : BitVector k) :
    bitXor (bitXor x t) t = x := by
  funext i
  cases hx : x i <;> cases ht : t i <;> simp [bitXor, hx, ht]

theorem bitXor_left_right_self (x t : BitVector k) :
    bitXor (bitXor x t) x = t := by
  funext i
  cases hx : x i <;> cases ht : t i <;> simp [bitXor, hx, ht]

theorem bitXor_assoc (x y z : BitVector k) :
    bitXor (bitXor x y) z = bitXor x (bitXor y z) := by
  funext i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
    simp [bitXor, hx, hy, hz]

theorem bitXor_translation_square (q p t : BitVector k) :
    bitXor (bitXor q t) p = bitXor q (bitXor p t) := by
  funext i
  cases hq : q i <;> cases hp : p i <;> cases ht : t i <;>
    simp [bitXor, hq, hp, ht]

def bitTranslation (t : BitVector k) : Equiv.Perm (BitVector k) where
  toFun x := bitXor x t
  invFun x := bitXor x t
  left_inv x := by
    change bitXor (bitXor x t) t = x
    exact bitXor_right_self x t
  right_inv x := by
    change bitXor (bitXor x t) t = x
    exact bitXor_right_self x t

@[simp] theorem bitTranslation_apply (t x : BitVector k) :
    bitTranslation t x = bitXor x t := rfl

@[simp] theorem bitTranslation_symm_apply (t x : BitVector k) :
    (bitTranslation t).symm x = bitXor x t := rfl

theorem bitTranslation_ne_self (hk : 0 < k) (t : BitVector k)
    (ht : t ≠ fun _ => false) (x : BitVector k) :
    bitTranslation t x ≠ x := by
  intro h
  apply ht
  funext i
  by_cases hi : t i = true
  · have hxi := congrFun h i
    cases xi : x i <;> simp [bitTranslation, bitXor, hi, xi] at hxi
  · exact Bool.eq_false_of_not_eq_true hi

noncomputable def bitVectorFinEquiv (k : ℕ) :
    BitVector k ≃ Fin (2 ^ k) := by
  simpa [BitVector, Fintype.card_fun] using (Fintype.equivFin (BitVector k))

noncomputable def canonicalTranslation (k : ℕ) (t : BitVector k) :
    Equiv.Perm (Fin (2 ^ k)) :=
  (bitVectorFinEquiv k).permCongr (bitTranslation t)

noncomputable def canonicalRegularTranslations (k : ℕ) :
    Subgroup (Equiv.Perm (Fin (2 ^ k))) :=
  Subgroup.closure (Set.range (canonicalTranslation k))

def canonicalShift (k : ℕ) : BitVector k := fun _ => true

theorem canonicalShift_ne_zero (hk : 0 < k) :
    canonicalShift k ≠ (fun _ => false) := by
  intro h
  have i : Fin k := ⟨0, hk⟩
  have := congrFun h i
  simp [canonicalShift] at this

noncomputable def canonicalElementaryMap (k : ℕ) :
    BoolSeq (2 ^ k) → BoolSeq (2 ^ k) := fun x =>
  if hx : x.lambda.card = 1 then
    let i := regularCycleSingletonIndex x hx
    groundSingletonRow
      (canonicalTranslation k (canonicalShift k) (i))
  else
    x.complement

@[simp] theorem canonicalElementaryMap_of_not_rankOne
    (k : ℕ) {x : BoolSeq (2 ^ k)} (hx : x.lambda.card ≠ 1) :
    canonicalElementaryMap k x = x.complement := by
  classical
  simp [canonicalElementaryMap, hx]

theorem canonicalElementaryMap_apply_singleton
    (k : ℕ) (i : Fin (2 ^ k)) :
    canonicalElementaryMap k (groundSingletonRow i) =
      groundSingletonRow (canonicalTranslation k (canonicalShift k) i) := by
  classical
  have hcard : (groundSingletonRow i).lambda.card = 1 := by
    simp [regularCycle_groundSingletonRow_lambda]
  have hrow :
      groundSingletonRow i =
        groundSingletonRow
          (regularCycleSingletonIndex (groundSingletonRow i) hcard) :=
    regularCycle_eq_singleton_of_lambda_card_one hcard
  have hidx :
      regularCycleSingletonIndex (groundSingletonRow i) hcard = i :=
    groundSingletonRow_injective hrow.symm
  simp [canonicalElementaryMap, hidx]

theorem canonicalElementaryMap_fixedPointFree (hk : 5 ≤ k) :
    FixedPointFree (canonicalElementaryMap k) := by
  intro x
  classical
  by_cases hx : x.lambda.card = 1
  · let i := regularCycleSingletonIndex x hx
    have hxeq : x = groundSingletonRow i :=
      regularCycle_eq_singleton_of_lambda_card_one hx
    rw [hxeq, canonicalElementaryMap_apply_singleton]
    intro heq
    have heq' := groundSingletonRow_injective heq
    apply bitTranslation_ne_self (by omega) (canonicalShift k)
      (canonicalShift_ne_zero (by omega)) ((bitVectorFinEquiv k).symm i)
    apply (bitVectorFinEquiv k).injective
    simpa [canonicalTranslation, Equiv.permCongr_apply] using heq'
  · rw [canonicalElementaryMap_of_not_rankOne k hx]
    exact complement_ne_self (n := 2 ^ k) x

/-! ## R1288 literal rows -/

def bitBasis (i : Fin k) : BitVector k :=
  fun j => decide (j = i)

@[simp] theorem bitBasis_self (i : Fin k) : bitBasis i i = true := by
  simp [bitBasis]

theorem bitBasis_ne_zero (i : Fin k) :
    bitBasis i ≠ (fun _ => false) := by
  intro h
  have := congrFun h i
  simp [bitBasis] at this

theorem bitXor_eq_zero_iff (x y : BitVector k) :
    bitXor x y = (fun _ => false) ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [bitXor, hx, hy] at hi ⊢
  · intro h
    subst h
    exact bitXor_self x

theorem bitXor_zero_left (x : BitVector k) :
    bitXor (fun _ => false) x = x := by
  rw [bitXor_comm, bitXor_zero]

theorem bitXor_left_cancel {x y z : BitVector k}
    (h : bitXor x y = bitXor x z) : y = z := by
  have h' := congrArg (fun w => bitXor x w) h
  simpa [bitXor_bitXor] using h'

theorem bitXor_right_cancel {x y z : BitVector k}
    (h : bitXor x z = bitXor y z) : x = y := by
  apply bitXor_left_cancel (x := z)
  simpa [bitXor_comm z x, bitXor_comm z y] using h

theorem bitTranslation_injective :
    Function.Injective (@bitTranslation k) := by
  intro a b h
  have h0 := congrFun (congrArg Equiv.toFun h) (fun _ => false)
  simpa [bitTranslation_apply, bitXor_zero_left] using h0

theorem bitTranslation_mul (a b : BitVector k) :
    bitTranslation a * bitTranslation b = bitTranslation (bitXor b a) := by
  ext x i
  cases hx : x i <;> cases ha : a i <;> cases hb : b i <;>
    simp [Equiv.Perm.mul_apply, bitTranslation_apply, bitXor, hx, ha, hb]

@[simp] theorem bitTranslation_zero :
    bitTranslation (k := k) (fun _ => false) = 1 := by
  ext x i
  simp [bitTranslation_apply, bitXor_zero]

theorem canonicalTranslation_injective :
    Function.Injective (canonicalTranslation k) := by
  intro a b h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ k)) =>
    σ ((bitVectorFinEquiv k) (fun _ => false))) h
  apply (bitVectorFinEquiv k).injective
  simpa [canonicalTranslation, Equiv.permCongr_apply,
    bitTranslation_apply, bitXor_zero_left] using h0

theorem canonicalTranslation_zero :
    canonicalTranslation k (fun _ => false) = 1 := by
  ext x
  simp [canonicalTranslation, Equiv.permCongr_apply,
    bitTranslation_apply, bitXor_zero]

theorem canonicalTranslation_mul (a b : BitVector k) :
    canonicalTranslation k a * canonicalTranslation k b =
      canonicalTranslation k (bitXor b a) := by
  apply Equiv.Perm.ext
  intro x
  apply (bitVectorFinEquiv k).symm.injective
  simp [canonicalTranslation, Equiv.permCongr_apply, Equiv.Perm.mul_apply,
    bitTranslation_apply, bitXor_assoc]

def canonicalTranslationRangeSubgroup (k : ℕ) :
    Subgroup (Equiv.Perm (Fin (2 ^ k))) where
  carrier := Set.range (canonicalTranslation k)
  one_mem' := ⟨fun _ => false, canonicalTranslation_zero (k := k)⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨bitXor b a, (canonicalTranslation_mul (k := k) a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext x
    rfl

theorem canonicalRegularTranslations_eq_rangeSubgroup :
    canonicalRegularTranslations k = canonicalTranslationRangeSubgroup k := by
  apply le_antisymm
  · exact (Subgroup.closure_le (canonicalTranslationRangeSubgroup k)).2
      (by intro σ hσ; exact hσ)
  · intro σ hσ
    rcases hσ with ⟨a, rfl⟩
    exact Subgroup.subset_closure ⟨a, rfl⟩

theorem mem_canonicalRegularTranslations_iff :
    σ ∈ canonicalRegularTranslations k ↔ ∃ t, σ = canonicalTranslation k t := by
  rw [canonicalRegularTranslations_eq_rangeSubgroup]
  constructor
  · intro h
    rcases h with ⟨t, ht⟩
    exact ⟨t, ht.symm⟩
  · intro h
    rcases h with ⟨t, ht⟩
    exact ⟨t, ht.symm⟩

noncomputable def canonicalXorPoint (k : ℕ) (a b : Fin (2 ^ k)) : Fin (2 ^ k) :=
  bitVectorFinEquiv k (bitXor ((bitVectorFinEquiv k).symm a) ((bitVectorFinEquiv k).symm b))

@[simp] theorem canonicalTranslation_apply_eq_xorPoint
    (t x : Fin (2 ^ k)) :
    canonicalTranslation k ((bitVectorFinEquiv k).symm t) x =
      canonicalXorPoint k x t := rfl

def extraCoord (hk : 5 ≤ k) (j : Fin (k - 5)) : Fin k :=
  ⟨5 + j.val, by omega⟩

def prefixCoord (hk : 5 ≤ k) (j : Fin (k - 5)) (r : Fin (j.val + 2)) : Fin k :=
  ⟨r.val, by omega⟩

def extraBasis (hk : 5 ≤ k) (j : Fin (k - 5)) : BitVector k :=
  bitBasis (extraCoord hk j)

def prefixBasis (hk : 5 ≤ k) (j : Fin (k - 5)) (r : Fin (j.val + 2)) : BitVector k :=
  bitBasis (prefixCoord hk j r)

theorem prefixCoord_ne_extraCoord (hk : 5 ≤ k) (j : Fin (k - 5))
    (r : Fin (j.val + 2)) :
    prefixCoord hk j r ≠ extraCoord hk j := by
  intro h
  have hv := congrArg Fin.val h
  simp [prefixCoord, extraCoord] at hv
  omega

theorem prefixBasis_at_extraCoord (hk : 5 ≤ k) (j : Fin (k - 5))
    (r : Fin (j.val + 2)) :
    prefixBasis hk j r (extraCoord hk j) = false := by
  have hne : extraCoord hk j ≠ prefixCoord hk j r :=
    (prefixCoord_ne_extraCoord hk j r).symm
  simp [prefixBasis, bitBasis, hne]

theorem extraBasis_at_extraCoord (hk : 5 ≤ k) (j : Fin (k - 5)) :
    extraBasis hk j (extraCoord hk j) = true := by
  simp [extraBasis, bitBasis]

theorem prefixBasis_injective (hk : 5 ≤ k) (j : Fin (k - 5)) :
    Function.Injective (prefixBasis hk j) := by
  intro r s h
  apply Fin.ext
  by_contra hne
  have hAt := congrFun h (prefixCoord hk j r)
  have hcoord : prefixCoord hk j r ≠ prefixCoord hk j s := by
    intro hc
    apply hne
    have hv := congrArg Fin.val hc
    simpa [prefixCoord] using hv
  simp [prefixBasis, bitBasis, hcoord] at hAt

/-- The explicit R1282 connection set
`{01,0a,0c,0e,12,13,16,18,19,1a,1d,1e,1f}`, embedded in the first five
coordinates; every extra coordinate is zero. -/
def r1288S5Code : Fin 13 → Nat
  | 0 => 0x01 | 1 => 0x0a | 2 => 0x0c | 3 => 0x0e | 4 => 0x12
  | 5 => 0x13 | 6 => 0x16 | 7 => 0x18 | 8 => 0x19 | 9 => 0x1a
  | 10 => 0x1d | 11 => 0x1e | 12 => 0x1f

def r1288S5Vector (hk : 5 ≤ k) (a : Fin 13) : BitVector k :=
  fun i => decide (i.val < 5 ∧ (r1288S5Code a).testBit i.val)

def r1288SingletonKernel (hk : 5 ≤ k) (v : BitVector k) : Prop :=
  ∃ a : Fin 13, v = r1288S5Vector hk a

noncomputable def r1288SingletonTarget (hk : 5 ≤ k) (p : Fin (2 ^ k)) :
    BoolSeq (2 ^ k) := fun q =>
  by
    classical
    exact decide (r1288SingletonKernel hk
      (bitXor ((bitVectorFinEquiv k).symm q) ((bitVectorFinEquiv k).symm p)))

noncomputable def r1288ExtraPairRow (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) : BoolSeq (2 ^ k) :=
  dihedralPairRow p (canonicalTranslation k (extraBasis hk j) p)

noncomputable def r1288PairTargetPoint (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    Fin (j.val + 2) × Bool → Fin (2 ^ k)
  | (r, false) =>
      canonicalTranslation k (prefixBasis hk j r) p
  | (r, true) =>
      canonicalTranslation k (extraBasis hk j)
        (canonicalTranslation k (prefixBasis hk j r) p)

noncomputable def r1288PairTarget (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) : BoolSeq (2 ^ k) := fun q =>
  by
    classical
    exact decide (∃ rb : Fin (j.val + 2) × Bool,
      r1288PairTargetPoint hk j p rb = q)

def r1288PairSource (hk : 5 ≤ k) (x : BoolSeq (2 ^ k)) : Prop :=
  ∃ j : Fin (k - 5), ∃ p : Fin (2 ^ k), x = r1288ExtraPairRow hk j p

noncomputable def r1288PairSourceDirection (hk : 5 ≤ k)
    (x : BoolSeq (2 ^ k)) (hx : r1288PairSource hk x) : Fin (k - 5) :=
  Classical.choose hx

noncomputable def r1288PairSourceRoot (hk : 5 ≤ k)
    (x : BoolSeq (2 ^ k)) (hx : r1288PairSource hk x) : Fin (2 ^ k) :=
  Classical.choose (Classical.choose_spec hx)

theorem r1288PairSource_spec (hk : 5 ≤ k)
    (x : BoolSeq (2 ^ k)) (hx : r1288PairSource hk x) :
    x = r1288ExtraPairRow hk
      (r1288PairSourceDirection hk x hx) (r1288PairSourceRoot hk x hx) :=
  Classical.choose_spec (Classical.choose_spec hx)

noncomputable def r1288Map (hk : 5 ≤ k) :
    BoolSeq (2 ^ k) → BoolSeq (2 ^ k) := fun x =>
  by
    classical
    exact
      if hs : x.lambda.card = 1 then
        r1288SingletonTarget hk (regularCycleSingletonIndex x hs)
      else if hp : r1288PairSource hk x then
        r1288PairTarget hk
          (r1288PairSourceDirection hk x hp) (r1288PairSourceRoot hk x hp)
      else
        x.complement

theorem r1288Map_apply_singleton (hk : 5 ≤ k) (p : Fin (2 ^ k)) :
    r1288Map hk (groundSingletonRow p) = r1288SingletonTarget hk p := by
  classical
  have hcard : (groundSingletonRow p).lambda.card = 1 := by
    simp [regularCycle_groundSingletonRow_lambda]
  have hrow :
      groundSingletonRow p =
        groundSingletonRow
          (regularCycleSingletonIndex (groundSingletonRow p) hcard) :=
    regularCycle_eq_singleton_of_lambda_card_one hcard
  have hidx :
      regularCycleSingletonIndex (groundSingletonRow p) hcard = p :=
    groundSingletonRow_injective hrow.symm
  simp [r1288Map, hcard, hidx]

theorem r1288ExtraPairRow_rank_two (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    (r1288ExtraPairRow hk j p).lambda.card = 2 := by
  rw [r1288ExtraPairRow, dihedralPairRow_lambda, Finset.card_pair]
  intro h
  have h' := congrArg ((bitVectorFinEquiv k).symm) h
  have h'' : bitTranslation (extraBasis hk j) ((bitVectorFinEquiv k).symm p) =
      ((bitVectorFinEquiv k).symm p) := by
    simpa [canonicalTranslation, Equiv.permCongr_apply] using h'.symm
  exact bitTranslation_ne_self (by omega) (extraBasis hk j)
    (bitBasis_ne_zero (extraCoord hk j)) _ h''

theorem r1288Map_apply_extraPair (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    ∃ j' : Fin (k - 5), ∃ p' : Fin (2 ^ k),
      r1288Map hk (r1288ExtraPairRow hk j p) = r1288PairTarget hk j' p' ∧
      r1288ExtraPairRow hk j p = r1288ExtraPairRow hk j' p' := by
  classical
  have hnot1 : (r1288ExtraPairRow hk j p).lambda.card ≠ 1 := by
    rw [r1288ExtraPairRow_rank_two hk j p]
    norm_num
  have hpair : r1288PairSource hk (r1288ExtraPairRow hk j p) := ⟨j, p, rfl⟩
  refine ⟨r1288PairSourceDirection hk _ hpair,
    r1288PairSourceRoot hk _ hpair, ?_, ?_⟩
  · simp [r1288Map, hnot1, hpair]
  · exact r1288PairSource_spec hk _ hpair

theorem r1288PairTargetPoint_injective (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    Function.Injective (r1288PairTargetPoint hk j p) := by
  rintro ⟨r, b⟩ ⟨s, c⟩ h
  cases b <;> cases c
  · have hv := congrArg ((bitVectorFinEquiv k).symm) h
    have hbits : prefixBasis hk j r = prefixBasis hk j s := by
      apply bitXor_right_cancel (z := (bitVectorFinEquiv k).symm p)
      simpa [r1288PairTargetPoint, canonicalTranslation, Equiv.permCongr_apply,
        bitTranslation_apply, bitXor_comm] using hv
    have hr : r = s := prefixBasis_injective hk j hbits
    simp [hr]
  · have hv := congrArg ((bitVectorFinEquiv k).symm) h
    have hbits : prefixBasis hk j r =
        bitXor (extraBasis hk j) (prefixBasis hk j s) := by
      apply bitXor_right_cancel (z := (bitVectorFinEquiv k).symm p)
      simpa [r1288PairTargetPoint, canonicalTranslation, Equiv.permCongr_apply,
        bitTranslation_apply, bitXor_comm, bitXor_assoc] using hv
    have hAt := congrFun hbits (extraCoord hk j)
    simp [prefixBasis_at_extraCoord, extraBasis_at_extraCoord, bitXor] at hAt
  · have hv := congrArg ((bitVectorFinEquiv k).symm) h
    have hbits :
        bitXor (extraBasis hk j) (prefixBasis hk j r) =
          prefixBasis hk j s := by
      apply bitXor_right_cancel (z := (bitVectorFinEquiv k).symm p)
      simpa [r1288PairTargetPoint, canonicalTranslation, Equiv.permCongr_apply,
        bitTranslation_apply, bitXor_comm, bitXor_assoc] using hv
    have hAt := congrFun hbits (extraCoord hk j)
    simp [prefixBasis_at_extraCoord, extraBasis_at_extraCoord, bitXor] at hAt
  · have hv := congrArg ((bitVectorFinEquiv k).symm) h
    have hbits : prefixBasis hk j r = prefixBasis hk j s := by
      apply bitXor_left_cancel (x := extraBasis hk j)
      apply bitXor_right_cancel (z := (bitVectorFinEquiv k).symm p)
      simpa [r1288PairTargetPoint, canonicalTranslation, Equiv.permCongr_apply,
        bitTranslation_apply, bitXor_comm, bitXor_assoc] using hv
    have hr : r = s := prefixBasis_injective hk j hbits
    simp [hr]

theorem r1288PairTarget_lambda (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    (r1288PairTarget hk j p).lambda =
      Finset.univ.image (r1288PairTargetPoint hk j p) := by
  ext q
  simp [r1288PairTarget, BoolSeq.lambda]

theorem r1288PairTarget_card (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    (r1288PairTarget hk j p).lambda.card = 2 * (j.val + 2) := by
  rw [r1288PairTarget_lambda]
  rw [Finset.card_image_iff.mpr]
  · simp [Fintype.card_prod]
    omega
  · intro a _ b _ h
    exact r1288PairTargetPoint_injective hk j p h

theorem r1288PairTarget_card_ne_two (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    (r1288PairTarget hk j p).lambda.card ≠ 2 := by
  rw [r1288PairTarget_card hk j p]
  omega

theorem r1288PairCard_injective {j j' : Fin (k - 5)}
    (h : 2 * (j.val + 2) = 2 * (j'.val + 2)) : j = j' := by
  apply Fin.ext
  omega

theorem r1288MatchingDirection_cardinality_recover (hk : 5 ≤ k)
    {j j' : Fin (k - 5)} {p p' : Fin (2 ^ k)}
    (hcard :
      (r1288PairTarget hk j p).lambda.card =
        (r1288PairTarget hk j' p').lambda.card) :
    j = j' := by
  rw [r1288PairTarget_card hk j p, r1288PairTarget_card hk j' p'] at hcard
  exact r1288PairCard_injective hcard

theorem r1288SingletonKernel_first (hk : 5 ≤ k) :
    r1288SingletonKernel hk (r1288S5Vector hk 0) :=
  ⟨0, rfl⟩

theorem r1288S5Vector_first_ne_zero (hk : 5 ≤ k) :
    r1288S5Vector hk 0 ≠ (fun _ => false) := by
  intro h
  have h0 := congrFun h (⟨0, by omega⟩ : Fin k)
  norm_num [r1288S5Vector, r1288S5Code] at h0

theorem r1288SingletonTarget_contains_first (hk : 5 ≤ k)
    (p : Fin (2 ^ k)) :
    r1288SingletonTarget hk p
      (canonicalTranslation k (r1288S5Vector hk 0) p) = true := by
  classical
  have hbits :
      bitXor
        ((bitVectorFinEquiv k).symm
          (canonicalTranslation k (r1288S5Vector hk 0) p))
        ((bitVectorFinEquiv k).symm p) =
        r1288S5Vector hk 0 := by
    simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply,
      bitXor_left_right_self]
  simp [r1288SingletonTarget, hbits, r1288SingletonKernel_first hk]

theorem r1288SingletonTarget_ne_singleton (hk : 5 ≤ k)
    (p : Fin (2 ^ k)) :
    r1288SingletonTarget hk p ≠ groundSingletonRow p := by
  intro h
  let q := canonicalTranslation k (r1288S5Vector hk 0) p
  have hq_ne : q ≠ p := by
    intro hq
    apply bitTranslation_ne_self (by omega)
      (r1288S5Vector hk 0)
      (r1288S5Vector_first_ne_zero hk) ((bitVectorFinEquiv k).symm p)
    apply (bitVectorFinEquiv k).injective
    simpa [q, canonicalTranslation, Equiv.permCongr_apply] using hq
  have htrue := r1288SingletonTarget_contains_first hk p
  have heval := congrFun h q
  simp [q, hq_ne] at heval htrue
  rw [htrue] at heval
  contradiction

theorem r1288Map_fixedPointFree (hk : 5 ≤ k) :
    FixedPointFree (r1288Map hk) := by
  intro x
  classical
  by_cases hs : x.lambda.card = 1
  · let p := regularCycleSingletonIndex x hs
    have hx : x = groundSingletonRow p :=
      regularCycle_eq_singleton_of_lambda_card_one hs
    rw [hx, r1288Map_apply_singleton]
    exact r1288SingletonTarget_ne_singleton hk p
  · by_cases hp : r1288PairSource hk x
    · intro hfix
      have hxspec := r1288PairSource_spec hk x hp
      have hxcard : x.lambda.card = 2 := by
        rw [hxspec]
        exact r1288ExtraPairRow_rank_two hk
          (r1288PairSourceDirection hk x hp) (r1288PairSourceRoot hk x hp)
      have htargetCard :
          (r1288Map hk x).lambda.card ≠ 2 := by
        rw [r1288Map, dif_neg hs, dif_pos hp]
        exact r1288PairTarget_card_ne_two hk
          (r1288PairSourceDirection hk x hp) (r1288PairSourceRoot hk x hp)
      exact htargetCard (by rw [hfix, hxcard])
    · rw [r1288Map]
      simp [hs, hp]
      exact complement_ne_self (n := 2 ^ k) x

@[simp] theorem canonicalTranslation_inv_eq_self (t : BitVector k) :
    (canonicalTranslation k t)⁻¹ = canonicalTranslation k t := by
  ext x
  rfl

theorem canonicalTranslations_commute (a b : BitVector k) :
    Commute (canonicalTranslation k a) (canonicalTranslation k b) := by
  rw [commute_iff_eq]
  rw [canonicalTranslation_mul, canonicalTranslation_mul, bitXor_comm]

theorem canonicalTranslations_apply_commute (a b : BitVector k)
    (p : Fin (2 ^ k)) :
    canonicalTranslation k a (canonicalTranslation k b p) =
      canonicalTranslation k b (canonicalTranslation k a p) := by
  have h := canonicalTranslations_commute (k := k) a b
  have hp := congrArg (fun σ : Equiv.Perm (Fin (2 ^ k)) => σ p) h.eq
  simpa [Equiv.Perm.mul_apply] using hp

theorem r1288ExtraPairRow_rightAct (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) (t : BitVector k) :
    (r1288ExtraPairRow hk j p).rightAct (canonicalTranslation k t) =
      r1288ExtraPairRow hk j (canonicalTranslation k t p) := by
  rw [r1288ExtraPairRow, dihedralPairRow_rightAct, r1288ExtraPairRow,
    canonicalTranslation_inv_eq_self]
  congr 1
  exact canonicalTranslations_apply_commute (k := k) t (extraBasis hk j) p

theorem r1288PairTargetPoint_translate (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) (t : BitVector k)
    (rb : Fin (j.val + 2) × Bool) :
    r1288PairTargetPoint hk j (canonicalTranslation k t p) rb =
      canonicalTranslation k t (r1288PairTargetPoint hk j p rb) := by
  rcases rb with ⟨r, b⟩
  cases b
  · simp [r1288PairTargetPoint,
      canonicalTranslations_apply_commute (k := k) t (prefixBasis hk j r)]
  · simp [r1288PairTargetPoint,
      canonicalTranslations_apply_commute (k := k) t (prefixBasis hk j r),
      canonicalTranslations_apply_commute (k := k) t (extraBasis hk j)]

theorem r1288SingletonTarget_translate (hk : 5 ≤ k)
    (p : Fin (2 ^ k)) (t : BitVector k) :
    (r1288SingletonTarget hk p).rightAct (canonicalTranslation k t) =
      r1288SingletonTarget hk (canonicalTranslation k t p) := by
  funext q
  classical
  change decide
      (r1288SingletonKernel hk
        (bitXor ((bitVectorFinEquiv k).symm
          (canonicalTranslation k t q)) ((bitVectorFinEquiv k).symm p))) =
    decide
      (r1288SingletonKernel hk
        (bitXor ((bitVectorFinEquiv k).symm q)
          ((bitVectorFinEquiv k).symm (canonicalTranslation k t p))))
  have heq :
      bitXor
        (bitXor ((bitVectorFinEquiv k).symm q) t)
        ((bitVectorFinEquiv k).symm p) =
      bitXor ((bitVectorFinEquiv k).symm q)
        (bitXor ((bitVectorFinEquiv k).symm p) t) :=
    bitXor_translation_square _ _ _
  rw [show
    bitXor ((bitVectorFinEquiv k).symm (canonicalTranslation k t q))
      ((bitVectorFinEquiv k).symm p) =
      bitXor
        (bitXor ((bitVectorFinEquiv k).symm q) t)
        ((bitVectorFinEquiv k).symm p) by
      simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply]]
  rw [show
    bitXor ((bitVectorFinEquiv k).symm q)
      ((bitVectorFinEquiv k).symm (canonicalTranslation k t p)) =
      bitXor ((bitVectorFinEquiv k).symm q)
        (bitXor ((bitVectorFinEquiv k).symm p) t) by
      simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply]]
  rw [heq]

theorem r1288PairTarget_translate (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) (t : BitVector k) :
    (r1288PairTarget hk j p).rightAct (canonicalTranslation k t) =
      r1288PairTarget hk j (canonicalTranslation k t p) := by
  funext q
  classical
  change decide (∃ rb : Fin (j.val + 2) × Bool,
      r1288PairTargetPoint hk j p rb = canonicalTranslation k t q) =
    decide (∃ rb : Fin (j.val + 2) × Bool,
      r1288PairTargetPoint hk j (canonicalTranslation k t p) rb = q)
  apply Bool.decide_congr
  have hinv (z : Fin (2 ^ k)) :
      canonicalTranslation k t (canonicalTranslation k t z) = z := by
    apply (bitVectorFinEquiv k).symm.injective
    simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply]
    change bitXor (bitXor ((bitVectorFinEquiv k).symm z) t) t =
      (bitVectorFinEquiv k).symm z
    exact bitXor_right_self _ _
  constructor
  · rintro ⟨rb, hrb⟩
    refine ⟨rb, ?_⟩
    rw [r1288PairTargetPoint_translate]
    rw [hrb]
    exact hinv q
  · rintro ⟨rb, hrb⟩
    refine ⟨rb, ?_⟩
    rw [r1288PairTargetPoint_translate] at hrb
    calc
      r1288PairTargetPoint hk j p rb =
          canonicalTranslation k t
            (canonicalTranslation k t (r1288PairTargetPoint hk j p rb)) :=
              (hinv _).symm
      _ = canonicalTranslation k t q := congrArg (canonicalTranslation k t) hrb

theorem extraCoord_injective (hk : 5 ≤ k) :
    Function.Injective (extraCoord hk) := by
  intro j1 j2 h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [extraCoord] at hv
  omega

theorem extraBasis_injective (hk : 5 ≤ k) :
    Function.Injective (extraBasis hk) := by
  intro j1 j2 h
  have hcoord : extraCoord hk j1 = extraCoord hk j2 := by
    have hAt := congrFun h (extraCoord hk j1)
    simp [extraBasis, bitBasis] at hAt
    by_contra hne
    simp [hne] at hAt
  exact extraCoord_injective hk hcoord

theorem r1288PairTargetPoint_flip (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) (r : Fin (j.val + 2)) (b : Bool) :
    r1288PairTargetPoint hk j (canonicalTranslation k (extraBasis hk j) p) (r, b) =
      r1288PairTargetPoint hk j p (r, !b) := by
  cases b
  · simp [r1288PairTargetPoint]
    exact (canonicalTranslations_apply_commute (k := k) (extraBasis hk j) (prefixBasis hk j r) p).symm
  · simp [r1288PairTargetPoint]
    have h1 := (canonicalTranslations_apply_commute (k := k) (extraBasis hk j) (prefixBasis hk j r) p).symm
    rw [h1]
    have h2 : canonicalTranslation k (extraBasis hk j)
        (canonicalTranslation k (extraBasis hk j)
          (canonicalTranslation k (prefixBasis hk j r) p)) =
        canonicalTranslation k (prefixBasis hk j r) p := by
      apply (bitVectorFinEquiv k).symm.injective
      simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply, bitXor_right_self]
    exact h2

theorem r1288PairTarget_extraBasis_invariant (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    r1288PairTarget hk j (canonicalTranslation k (extraBasis hk j) p) =
      r1288PairTarget hk j p := by
  funext q
  classical
  change decide (∃ rb : Fin (j.val + 2) × Bool,
      r1288PairTargetPoint hk j (canonicalTranslation k (extraBasis hk j) p) rb = q) =
    decide (∃ rb : Fin (j.val + 2) × Bool,
      r1288PairTargetPoint hk j p rb = q)
  apply Bool.decide_congr
  constructor
  · rintro ⟨⟨r, b⟩, hrb⟩
    rw [r1288PairTargetPoint_flip] at hrb
    exact ⟨⟨r, !b⟩, hrb⟩
  · rintro ⟨⟨r, b⟩, hrb⟩
    refine ⟨⟨r, !b⟩, ?_⟩
    rw [r1288PairTargetPoint_flip]
    rw [Bool.not_not]
    exact hrb

theorem r1288ExtraPairRow_eq_iff (hk : 5 ≤ k)
    (j1 j2 : Fin (k - 5)) (p1 p2 : Fin (2 ^ k)) :
    r1288ExtraPairRow hk j1 p1 = r1288ExtraPairRow hk j2 p2 →
    j1 = j2 ∧
    (p2 = p1 ∨ p2 = canonicalTranslation k (extraBasis hk j1) p1) := by
  intro h
  have hlambda : (r1288ExtraPairRow hk j1 p1).lambda =
      (r1288ExtraPairRow hk j2 p2).lambda := congrArg BoolSeq.lambda h
  rw [r1288ExtraPairRow, r1288ExtraPairRow,
    dihedralPairRow_lambda, dihedralPairRow_lambda] at hlambda
  have hp2_in : p2 ∈ ({p1, canonicalTranslation k (extraBasis hk j1) p1} : Finset (Fin (2 ^ k))) := by
    have h2 : p2 ∈ ({p2, canonicalTranslation k (extraBasis hk j2) p2} : Finset (Fin (2 ^ k))) :=
      Finset.mem_insert_self p2 _
    rw [← hlambda] at h2
    exact h2
  have hp2_alt_in : canonicalTranslation k (extraBasis hk j2) p2 ∈
      ({p1, canonicalTranslation k (extraBasis hk j1) p1} : Finset (Fin (2 ^ k))) := by
    have h2 : canonicalTranslation k (extraBasis hk j2) p2 ∈
        ({p2, canonicalTranslation k (extraBasis hk j2) p2} : Finset (Fin (2 ^ k))) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [← hlambda] at h2
    exact h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_in hp2_alt_in
  rcases hp2_in with hp2_eq1 | hp2_eq2
  · subst hp2_eq1
    rcases hp2_alt_in with hp2_alt_eq1 | hp2_alt_eq2
    · exfalso
      have hne := bitTranslation_ne_self (by omega) (extraBasis hk j2)
        (bitBasis_ne_zero (extraCoord hk j2)) ((bitVectorFinEquiv k).symm p2)
      apply hne
      have h_symm := congrArg ((bitVectorFinEquiv k).symm) hp2_alt_eq1
      simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply] at h_symm
      exact h_symm
    · have h_eq : extraBasis hk j2 = extraBasis hk j1 := by
        have h_symm := congrArg ((bitVectorFinEquiv k).symm) hp2_alt_eq2
        simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply] at h_symm
        exact bitXor_left_cancel h_symm
      have hj : j1 = j2 := extraBasis_injective hk h_eq.symm
      subst hj
      exact ⟨rfl, Or.inl rfl⟩
  · subst hp2_eq2
    rcases hp2_alt_in with hp2_alt_eq1 | hp2_alt_eq2
    · have h_eq : extraBasis hk j1 = extraBasis hk j2 := by
        have h_symm := congrArg ((bitVectorFinEquiv k).symm) hp2_alt_eq1
        simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply] at h_symm
        have h_bit : bitXor (bitXor ((bitVectorFinEquiv k).symm p1) (extraBasis hk j1)) (extraBasis hk j2) = (bitVectorFinEquiv k).symm p1 := h_symm
        rw [bitXor_assoc] at h_bit
        have h_zero : bitXor (extraBasis hk j1) (extraBasis hk j2) = (fun _ => false) := by
          have h_cancel := bitXor_left_cancel (y := bitXor (extraBasis hk j1) (extraBasis hk j2)) (z := fun _ => false) (by simpa [bitXor_zero] using h_bit)
          exact h_cancel
        exact (bitXor_eq_zero_iff (extraBasis hk j1) (extraBasis hk j2)).mp h_zero
      have hj : j1 = j2 := extraBasis_injective hk h_eq
      subst hj
      exact ⟨rfl, Or.inr rfl⟩
    · exfalso
      set p1_alt := canonicalTranslation k (extraBasis hk j1) p1
      have hne := bitTranslation_ne_self (by omega) (extraBasis hk j2)
        (bitBasis_ne_zero (extraCoord hk j2))
        ((bitVectorFinEquiv k).symm p1_alt)
      apply hne
      have hp2_alt_symm := congrArg ((bitVectorFinEquiv k).symm) hp2_alt_eq2
      simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply] at hp2_alt_symm
      exact hp2_alt_symm

theorem r1288_lambda_card_rightAct (x : BoolSeq (2 ^ k)) (σ : Equiv.Perm (Fin (2 ^ k))) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

theorem r1288Map_canonicalTranslation_equivariant (hk : 5 ≤ k)
    (t : BitVector k) (x : BoolSeq (2 ^ k)) :
    r1288Map hk (x.rightAct (canonicalTranslation k t)) =
      (r1288Map hk x).rightAct (canonicalTranslation k t) := by
  classical
  set σ := canonicalTranslation k t
  by_cases hs : x.lambda.card = 1
  · have hs' : (x.rightAct σ).lambda.card = 1 := by
      rw [r1288_lambda_card_rightAct, hs]
    set p := regularCycleSingletonIndex x hs
    have hx_eq : x = groundSingletonRow p := regularCycle_eq_singleton_of_lambda_card_one hs
    have hx_act : x.rightAct σ = groundSingletonRow (canonicalTranslation k t p) := by
      rw [hx_eq, groundSingletonRow_rightAct, canonicalTranslation_inv_eq_self]
    dsimp [r1288Map]
    rw [dif_pos hs', dif_pos hs]
    have p_act : regularCycleSingletonIndex (x.rightAct σ) hs' = canonicalTranslation k t p := by
      apply groundSingletonRow_injective
      have h1 := (regularCycle_eq_singleton_of_lambda_card_one hs').symm
      exact h1.trans hx_act
    rw [p_act]
    exact (r1288SingletonTarget_translate hk p t).symm
  · by_cases hp : r1288PairSource hk x
    · have hs' : (x.rightAct σ).lambda.card ≠ 1 := by
        rw [r1288_lambda_card_rightAct]; exact hs
      have hp_witness := hp
      rcases hp_witness with ⟨j, p, hx_pair⟩
      have hp' : r1288PairSource hk (x.rightAct σ) := by
        refine ⟨j, canonicalTranslation k t p, ?_⟩
        rw [hx_pair, r1288ExtraPairRow_rightAct]
      set j_orig := r1288PairSourceDirection hk x hp
      set p_orig := r1288PairSourceRoot hk x hp
      have hx_orig : x = r1288ExtraPairRow hk j_orig p_orig := r1288PairSource_spec hk x hp
      set j_act := r1288PairSourceDirection hk (x.rightAct σ) hp'
      set p_act := r1288PairSourceRoot hk (x.rightAct σ) hp'
      have hx_act_spec : x.rightAct σ = r1288ExtraPairRow hk j_act p_act :=
        r1288PairSource_spec hk (x.rightAct σ) hp'
      have hx_act_known : x.rightAct σ = r1288ExtraPairRow hk j_orig (canonicalTranslation k t p_orig) := by
        rw [hx_orig, r1288ExtraPairRow_rightAct]
      have hmatch := r1288ExtraPairRow_eq_iff hk j_act j_orig p_act (canonicalTranslation k t p_orig)
        (hx_act_spec.symm.trans hx_act_known)
      rcases hmatch with ⟨hj_eq, hp_cases⟩
      dsimp [r1288Map]
      rw [dif_neg hs', dif_pos hp', dif_neg hs, dif_pos hp]
      rw [r1288PairTarget_translate hk j_orig p_orig t]
      change r1288PairTarget hk j_act p_act = r1288PairTarget hk j_orig (canonicalTranslation k t p_orig)
      rw [hj_eq]
      rcases hp_cases with hp_eq | hp_flip
      · rw [hp_eq.symm]
      · have hp_flip' : p_act = canonicalTranslation k (extraBasis hk j_orig) (canonicalTranslation k t p_orig) := by
          have h1 := congrArg (canonicalTranslation k (extraBasis hk j_orig)) hp_flip.symm
          rw [hj_eq] at h1
          have h2 : canonicalTranslation k (extraBasis hk j_orig) (canonicalTranslation k (extraBasis hk j_orig) p_act) = p_act := by
            apply (bitVectorFinEquiv k).symm.injective
            simp [canonicalTranslation, Equiv.permCongr_apply, bitTranslation_apply, bitXor_right_self]
          rwa [h2] at h1
        rw [hp_flip', r1288PairTarget_extraBasis_invariant]
    · have hs' : (x.rightAct σ).lambda.card ≠ 1 := by
        rw [r1288_lambda_card_rightAct]; exact hs
      have hp' : ¬ r1288PairSource hk (x.rightAct σ) := by
        intro hp_act
        apply hp
        rcases hp_act with ⟨j, p, hrow⟩
        refine ⟨j, canonicalTranslation k t p, ?_⟩
        have hinv : (x.rightAct σ).rightAct σ = x := by
          rw [← BoolSeq.rightAct_mul, canonicalTranslation_mul, bitXor_self, canonicalTranslation_zero, BoolSeq.rightAct_one_perm]
        rw [← hinv, hrow, r1288ExtraPairRow_rightAct]
      dsimp [r1288Map]
      rw [dif_neg hs', dif_neg hp', dif_neg hs, dif_neg hp]
      ext i; rfl
theorem r1288Map_isGMap (hk : 5 ≤ k) :
    IsGMap (canonicalRegularTranslations k) (r1288Map hk) := by
  dsimp [IsGMap]
  intro σ hσ x
  have hσ' := (mem_canonicalRegularTranslations_iff (k := k) (σ := σ)).mp hσ
  rcases hσ' with ⟨t, ht⟩
  subst ht
  exact r1288Map_canonicalTranslation_equivariant hk t x

theorem canonicalRegularTranslations_le_Sym_r1288Map (hk : 5 ≤ k) :
    canonicalRegularTranslations k ≤ Sym (r1288Map hk) :=
  (r1288Map_isGMap hk).le_Sym

/-! ## The fixed 32-point rooted refinement certificate -/

def r1288BaseNeighbor (u : Fin 32) (a : Fin 13) : Fin 32 :=
  ⟨Nat.xor u.val (r1288S5Code a) % 32, by omega⟩

def r1288BaseAdjacent (u v : Fin 32) : Bool :=
  decide (∃ a : Fin 13, r1288BaseNeighbor u a = v)

def r1288BaseColor : Fin 5 → Fin 32 → Nat
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
           0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0,
           0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1]
  | 2 => ![8, 6, 2, 1, 3, 2, 2, 2, 1, 1, 5, 3, 6, 2, 5, 2,
           1, 1, 6, 7, 2, 1, 5, 2, 6, 5, 4, 0, 2, 4, 5, 5]
  | 3 => ![28, 23, 6, 1, 14, 10, 7, 12, 3, 2, 22, 15, 24, 8, 20, 11,
           5, 3, 25, 27, 13, 4, 21, 9, 26, 22, 16, 0, 13, 17, 19, 18]
  | 4 => ![31, 26, 7, 1, 16, 11, 8, 13, 4, 2, 25, 17, 27, 9, 22, 12,
           6, 3, 28, 30, 15, 5, 23, 10, 29, 24, 18, 0, 14, 19, 21, 20]

def r1288BaseSignature (c : Fin 32 → Nat) (u : Fin 32) : Nat :=
  c u + 32 *
    ∑ v ∈ Finset.univ.filter (fun v => r1288BaseAdjacent u v = true),
      14 ^ c v

def r1288BaseRefines (c d : Fin 32 → Nat) : Prop :=
  ∀ u v, d u = d v ↔
    r1288BaseSignature c u = r1288BaseSignature c v

theorem r1288BaseColor_zero :
    ∀ u, r1288BaseColor 0 u = 1 ↔ u = 0 := by
  decide

theorem r1288BaseColor_zero_of_ne :
    ∀ u, u ≠ 0 → r1288BaseColor 0 u = 0 := by
  decide

theorem r1288BaseColor_refines (n : Fin 4) :
    r1288BaseRefines (r1288BaseColor n.castSucc)
      (r1288BaseColor n.succ) := by
  unfold r1288BaseRefines
  fin_cases n <;> decide

theorem r1288BaseColor_four_injective :
    Function.Injective (r1288BaseColor 4) := by
  decide

def R1288BaseRootedAutomorphism (φ : Equiv.Perm (Fin 32)) : Prop :=
  φ 0 = 0 ∧
    ∀ u v, r1288BaseAdjacent (φ u) (φ v) =
      r1288BaseAdjacent u v

theorem r1288BaseSignature_invariant
    (φ : Equiv.Perm (Fin 32))
    (hAdj : ∀ u v, r1288BaseAdjacent (φ u) (φ v) =
      r1288BaseAdjacent u v)
    (c : Fin 32 → Nat) (hc : ∀ u, c (φ u) = c u) (u : Fin 32) :
    r1288BaseSignature c (φ u) = r1288BaseSignature c u := by
  classical
  unfold r1288BaseSignature
  rw [hc]
  apply congrArg (fun z => c u + 32 * z)
  apply Finset.sum_equiv φ.symm
  · intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hAdj u (φ.symm v)
    simpa using h
  · intro v _
    simpa using hc (φ.symm v)

theorem r1288BaseColor_invariant
    (φ : Equiv.Perm (Fin 32)) (hφ : R1288BaseRootedAutomorphism φ) :
    ∀ n u, r1288BaseColor n (φ u) = r1288BaseColor n u := by
  rcases hφ with ⟨hzero, hAdj⟩
  have h0 : ∀ u, r1288BaseColor 0 (φ u) = r1288BaseColor 0 u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [hzero]
    · have hφu : φ u ≠ 0 := by
        intro h
        apply hu
        exact φ.injective (h.trans hzero.symm)
      rw [r1288BaseColor_zero_of_ne _ hφu,
        r1288BaseColor_zero_of_ne _ hu]
  have step {n : Fin 4}
      (hc : ∀ u, r1288BaseColor n.castSucc (φ u) =
        r1288BaseColor n.castSucc u) :
      ∀ u, r1288BaseColor n.succ (φ u) =
        r1288BaseColor n.succ u := by
    intro u
    apply (r1288BaseColor_refines n (φ u) u).2
    exact r1288BaseSignature_invariant φ hAdj _ hc u
  have h1 : ∀ u, r1288BaseColor 1 (φ u) = r1288BaseColor 1 u :=
    step (n := 0) h0
  have h2 : ∀ u, r1288BaseColor 2 (φ u) = r1288BaseColor 2 u :=
    step (n := 1) h1
  have h3 : ∀ u, r1288BaseColor 3 (φ u) = r1288BaseColor 3 u :=
    step (n := 2) h2
  have h4 : ∀ u, r1288BaseColor 4 (φ u) = r1288BaseColor 4 u :=
    step (n := 3) h3
  intro n
  fin_cases n <;> assumption

theorem r1288BaseRootedAutomorphism_eq_one
    (φ : Equiv.Perm (Fin 32)) (hφ : R1288BaseRootedAutomorphism φ) :
    φ = 1 := by
  ext u
  exact congrArg Fin.val
    (r1288BaseColor_four_injective
      (r1288BaseColor_invariant φ hφ 4 u))

def r1288BaseDecode (u : Fin 32) : BitVector 5 :=
  fun i => u.val.testBit i.val

def r1288BaseEncode (u : BitVector 5) : Fin 32 :=
  ⟨(∑ i, if u i then 2 ^ i.val else 0) % 32, by omega⟩

theorem r1288BaseDecode_encode (u : BitVector 5) :
    r1288BaseDecode (r1288BaseEncode u) = u := by
  revert u
  decide

theorem r1288BaseEncode_decode (u : Fin 32) :
    r1288BaseEncode (r1288BaseDecode u) = u := by
  revert u
  decide

def r1288BaseEquiv : Fin 32 ≃ BitVector 5 where
  toFun := r1288BaseDecode
  invFun := r1288BaseEncode
  left_inv := r1288BaseEncode_decode
  right_inv := r1288BaseDecode_encode

theorem r1288BaseNeighbor_decode (u : Fin 32) (a : Fin 13) :
    r1288BaseDecode (r1288BaseNeighbor u a) =
      bitXor (r1288BaseDecode u) (r1288S5Vector (by omega) a) := by
  revert u a
  decide

def r1288PrefixPart (hk : 5 ≤ k) (v : BitVector k) : BitVector 5 :=
  fun i => v ⟨i.val, by omega⟩

def r1288ExtraPart (hk : 5 ≤ k) (v : BitVector k) : BitVector (k - 5) :=
  fun j => v (extraCoord hk j)

def r1288Join (hk : 5 ≤ k)
    (v : BitVector 5 × BitVector (k - 5)) : BitVector k :=
  fun i =>
    if hi : i.val < 5 then
      v.1 ⟨i.val, hi⟩
    else
      v.2 ⟨i.val - 5, by omega⟩

def r1288Split (hk : 5 ≤ k) :
    BitVector k ≃ BitVector 5 × BitVector (k - 5) where
  toFun v := (r1288PrefixPart hk v, r1288ExtraPart hk v)
  invFun := r1288Join hk
  left_inv v := by
    funext i
    by_cases hi : i.val < 5
    · simp [r1288Join, r1288PrefixPart, hi]
    · have hcoord :
          extraCoord hk ⟨i.val - 5, by omega⟩ = i := by
        apply Fin.ext
        simp [extraCoord]
        omega
      simp [r1288Join, r1288ExtraPart, hi, hcoord]
  right_inv v := by
    apply Prod.ext
    · funext i
      simp [r1288Join, r1288PrefixPart]
    · funext j
      have hnot : ¬(extraCoord hk j).val < 5 := by
        simp [extraCoord]
      have hj :
          (⟨(extraCoord hk j).val - 5, by omega⟩ : Fin (k - 5)) = j := by
        apply Fin.ext
        simp [extraCoord]
      simp [r1288ExtraPart, r1288Join, hnot, hj]

noncomputable def r1288PointEquiv (hk : 5 ≤ k) :
    Fin (2 ^ k) ≃ Fin 32 × BitVector (k - 5) :=
  (bitVectorFinEquiv k).symm |>.trans
    ((r1288Split hk).trans
      (Equiv.prodCongr r1288BaseEquiv.symm (Equiv.refl _)))

theorem r1288Split_bitXor (hk : 5 ≤ k) (u v : BitVector k) :
    r1288Split hk (bitXor u v) =
      (bitXor (r1288PrefixPart hk u) (r1288PrefixPart hk v),
        bitXor (r1288ExtraPart hk u) (r1288ExtraPart hk v)) := by
  apply Prod.ext <;> funext i <;>
    rfl

theorem r1288Split_s5Vector (hk : 5 ≤ k) (a : Fin 13) :
    r1288Split hk (r1288S5Vector hk a) =
      (r1288S5Vector (by omega) a, fun _ => false) := by
  apply Prod.ext
  · funext i
    simp [r1288Split, r1288PrefixPart, r1288S5Vector]
  · funext j
    have hnot : ¬(extraCoord hk j).val < 5 := by
      simp [extraCoord]
    simp [r1288Split, r1288ExtraPart, r1288S5Vector, hnot]

theorem r1288BaseAdjacent_iff (u v : Fin 32) :
    r1288BaseAdjacent u v = true ↔
      ∃ a : Fin 13,
        bitXor (r1288BaseDecode v) (r1288BaseDecode u) =
          r1288S5Vector (by omega) a := by
  change decide (∃ a : Fin 13, r1288BaseNeighbor u a = v) = true ↔ _
  constructor
  · intro h
    rcases of_decide_eq_true h with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← ha, r1288BaseNeighbor_decode]
    exact bitXor_left_right_self _ _
  · rintro ⟨a, ha⟩
    apply decide_eq_true
    refine ⟨a, ?_⟩
    apply r1288BaseEquiv.injective
    change r1288BaseDecode (r1288BaseNeighbor u a) =
      r1288BaseDecode v
    rw [r1288BaseNeighbor_decode]
    have h := congrArg
      (fun z => bitXor z (r1288BaseDecode u)) ha
    simpa [bitXor_bitXor, bitXor_comm] using h.symm

theorem r1288SingletonKernel_split_iff (hk : 5 ≤ k) (u : BitVector k) :
    r1288SingletonKernel hk u ↔
      ∃ a : Fin 13, r1288Split hk u =
        (r1288S5Vector (by omega) a, fun _ => false) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, r1288Split_s5Vector hk a⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (r1288Split hk).injective ?_⟩
    rw [ha, r1288Split_s5Vector]

theorem r1288SingletonKernel_xor_iff (hk : 5 ≤ k)
    (u v : BitVector k) :
    r1288SingletonKernel hk (bitXor v u) ↔
      r1288ExtraPart hk v = r1288ExtraPart hk u ∧
        r1288BaseAdjacent
          (r1288BaseEncode (r1288PrefixPart hk u))
          (r1288BaseEncode (r1288PrefixPart hk v)) = true := by
  rw [r1288SingletonKernel_split_iff, r1288BaseAdjacent_iff]
  simp only [r1288Split_bitXor, r1288BaseDecode_encode, Prod.mk.injEq]
  constructor
  · rintro ⟨a, hpre, hextra⟩
    refine ⟨?_, ⟨a, hpre⟩⟩
    exact (bitXor_eq_zero_iff _ _).mp hextra
  · rintro ⟨hextra, a, hpre⟩
    exact ⟨a, hpre, (bitXor_eq_zero_iff _ _).2 hextra⟩

def r1288GroundAdjacent (hk : 5 ≤ k)
    (p q : Fin (2 ^ k)) : Prop :=
  r1288SingletonTarget hk p q = true

theorem r1288GroundAdjacent_pointEquiv_iff (hk : 5 ≤ k)
    (p q : Fin (2 ^ k)) :
    r1288GroundAdjacent hk p q ↔
      (r1288PointEquiv hk p).2 = (r1288PointEquiv hk q).2 ∧
        r1288BaseAdjacent (r1288PointEquiv hk p).1
          (r1288PointEquiv hk q).1 = true := by
  classical
  change decide (r1288SingletonKernel hk
    (bitXor ((bitVectorFinEquiv k).symm q)
      ((bitVectorFinEquiv k).symm p))) = true ↔ _
  rw [decide_eq_true_eq, r1288SingletonKernel_xor_iff]
  change
    r1288ExtraPart hk ((bitVectorFinEquiv k).symm q) =
        r1288ExtraPart hk ((bitVectorFinEquiv k).symm p) ∧ _ ↔
      r1288ExtraPart hk ((bitVectorFinEquiv k).symm p) =
        r1288ExtraPart hk ((bitVectorFinEquiv k).symm q) ∧ _
  exact and_congr eq_comm Iff.rfl

theorem r1288GroundAdjacent_preserved_of_mem_Sym (hk : 5 ≤ k)
    {σ : Equiv.Perm (Fin (2 ^ k))} (hσ : σ ∈ Sym (r1288Map hk))
    (p q : Fin (2 ^ k)) :
    r1288GroundAdjacent hk (σ p) (σ q) ↔
      r1288GroundAdjacent hk p q := by
  have hmap := hσ (groundSingletonRow (σ p))
  rw [groundSingletonRow_rightAct_image,
    r1288Map_apply_singleton, r1288Map_apply_singleton] at hmap
  have hq := congrFun hmap q
  change r1288SingletonTarget hk p q =
    r1288SingletonTarget hk (σ p) (σ q) at hq
  unfold r1288GroundAdjacent
  rw [hq]

def r1288BaseReachTwo (u v : Fin 32) : Prop :=
  u = v ∨ r1288BaseAdjacent u v = true ∨
    ∃ z, r1288BaseAdjacent u z = true ∧
      r1288BaseAdjacent z v = true

theorem r1288BaseReachTwo_total (u v : Fin 32) :
    r1288BaseReachTwo u v := by
  unfold r1288BaseReachTwo
  revert u v
  set_option maxRecDepth 10000 in
    decide

def r1288ProductAdjacent {m : Nat}
    (p q : Fin 32 × BitVector m) : Prop :=
  p.2 = q.2 ∧ r1288BaseAdjacent p.1 q.1 = true

theorem r1288Product_fibre_preserved
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) (u v : Fin 32) :
    (π (u, w)).2 = (π (v, w)).2 := by
  rcases r1288BaseReachTwo_total u v with huv | huv | ⟨z, huz, hzv⟩
  · subst huv
    rfl
  · exact (hπ (u, w) (v, w)).2 ⟨rfl, huv⟩ |>.1
  · have h₁ := (hπ (u, w) (z, w)).2 ⟨rfl, huz⟩ |>.1
    have h₂ := (hπ (z, w) (v, w)).2 ⟨rfl, hzv⟩ |>.1
    exact h₁.trans h₂

def r1288BaseXor (u b : Fin 32) : Fin 32 :=
  ⟨Nat.xor u.val b.val % 32, by omega⟩

theorem r1288BaseXor_right_self (u b : Fin 32) :
    r1288BaseXor (r1288BaseXor u b) b = u := by
  revert u b
  decide

def r1288BaseXorEquiv (b : Fin 32) : Equiv.Perm (Fin 32) where
  toFun u := r1288BaseXor u b
  invFun u := r1288BaseXor u b
  left_inv u := r1288BaseXor_right_self u b
  right_inv u := r1288BaseXor_right_self u b

theorem r1288BaseXor_zero (u : Fin 32) :
    r1288BaseXor u u = 0 := by
  revert u
  decide

theorem r1288BaseXor_decode (u b : Fin 32) :
    r1288BaseDecode (r1288BaseXor u b) =
      bitXor (r1288BaseDecode u) (r1288BaseDecode b) := by
  revert u b
  decide

theorem r1288BaseAdjacent_xor (b u v : Fin 32) :
    r1288BaseAdjacent (r1288BaseXor u b) (r1288BaseXor v b) =
      r1288BaseAdjacent u v := by
  apply Bool.eq_iff_iff.mpr
  rw [r1288BaseAdjacent_iff, r1288BaseAdjacent_iff,
    r1288BaseXor_decode, r1288BaseXor_decode]
  have hcancel :
      bitXor
          (bitXor (r1288BaseDecode v) (r1288BaseDecode b))
          (bitXor (r1288BaseDecode u) (r1288BaseDecode b)) =
        bitXor (r1288BaseDecode v) (r1288BaseDecode u) := by
    rw [bitXor_assoc]
    congr 1
    rw [← bitXor_assoc, bitXor_comm (r1288BaseDecode b),
      bitXor_right_self]
  rw [hcancel]

def r1288FibreImage {m : Nat}
    (π : Equiv.Perm (Fin 32 × BitVector m)) (w : BitVector m) :
    BitVector m :=
  (π (0, w)).2

def r1288FibreBaseMap {m : Nat}
    (π : Equiv.Perm (Fin 32 × BitVector m)) (w : BitVector m)
    (u : Fin 32) : Fin 32 :=
  (π (u, w)).1

theorem r1288ProductAdjacent_preserved_inv
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q) :
    ∀ p q, r1288ProductAdjacent (π.symm p) (π.symm q) ↔
      r1288ProductAdjacent p q := by
  intro p q
  simpa using (hπ (π.symm p) (π.symm q)).symm

theorem r1288FibreBaseMap_bijective
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) :
    Function.Bijective (r1288FibreBaseMap π w) := by
  constructor
  · intro u v huv
    have hpairs : (u, w) = (v, w) := by
      apply π.injective
      apply Prod.ext
      · exact huv
      · exact (r1288Product_fibre_preserved π hπ w u v)
    exact congrArg Prod.fst hpairs
  · intro a
    let y : Fin 32 × BitVector m := (a, r1288FibreImage π w)
    let x := π.symm y
    have hInv := r1288Product_fibre_preserved π.symm
      (r1288ProductAdjacent_preserved_inv π hπ)
      (r1288FibreImage π w) a (π (0, w)).1
    have hxsecond : x.2 = w := by
      change (π.symm y).2 = w
      have hbase : π.symm (π (0, w)) = (0, w) := π.symm_apply_apply (0, w)
      simpa [y, r1288FibreImage, hbase] using hInv
    refine ⟨x.1, ?_⟩
    change (π (x.1, w)).1 = a
    have hx : (x.1, w) = x := by
      apply Prod.ext
      · rfl
      · exact hxsecond.symm
    rw [hx]
    simp [x, y]

noncomputable def r1288FibreBaseEquiv
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) : Equiv.Perm (Fin 32) :=
  Equiv.ofBijective (r1288FibreBaseMap π w)
    (r1288FibreBaseMap_bijective π hπ w)

theorem r1288FibreBaseEquiv_apply
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) (u : Fin 32) :
    r1288FibreBaseEquiv π hπ w u = r1288FibreBaseMap π w u := rfl

theorem r1288FibreBaseEquiv_adjacent
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) (u v : Fin 32) :
    r1288BaseAdjacent (r1288FibreBaseEquiv π hπ w u)
        (r1288FibreBaseEquiv π hπ w v) =
      r1288BaseAdjacent u v := by
  apply Bool.eq_iff_iff.mpr
  have h := hπ (u, w) (v, w)
  simp only [r1288ProductAdjacent, Prod.fst, Prod.snd] at h
  have hsnd := r1288Product_fibre_preserved π hπ w u v
  simpa [r1288FibreBaseEquiv_apply, r1288FibreBaseMap, hsnd] using h

theorem r1288FibreBaseMap_translation
    {m : Nat} (π : Equiv.Perm (Fin 32 × BitVector m))
    (hπ : ∀ p q, r1288ProductAdjacent (π p) (π q) ↔
      r1288ProductAdjacent p q)
    (w : BitVector m) (u : Fin 32) :
    r1288FibreBaseMap π w u =
      r1288BaseXor u (r1288FibreBaseMap π w 0) := by
  let φ := r1288FibreBaseEquiv π hπ w
  let b := φ 0
  let ψ : Equiv.Perm (Fin 32) := φ.trans (r1288BaseXorEquiv b)
  have hψ : R1288BaseRootedAutomorphism ψ := by
    constructor
    · change r1288BaseXor (φ 0) b = 0
      exact r1288BaseXor_zero b
    · intro x y
      change r1288BaseAdjacent
          (r1288BaseXor (φ x) b) (r1288BaseXor (φ y) b) =
        r1288BaseAdjacent x y
      rw [r1288BaseAdjacent_xor,
        r1288FibreBaseEquiv_adjacent π hπ w]
  have hψone := r1288BaseRootedAutomorphism_eq_one ψ hψ
  have hu := congrArg (fun e : Equiv.Perm (Fin 32) => e u) hψone
  change r1288BaseXor (φ u) b = u at hu
  have hu' := congrArg (fun z => r1288BaseXor z b) hu
  change r1288BaseXor (r1288BaseXor (φ u) b) b =
    r1288BaseXor u b at hu'
  rw [r1288BaseXor_right_self] at hu'
  simpa [φ, b, r1288FibreBaseEquiv_apply] using hu'

theorem r1288_two_mul_le_two_pow (k : Nat) (hk : 2 ≤ k) :
    2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      omega

theorem r1288PairTarget_card_lt_complement (hk : 5 ≤ k)
    (j : Fin (k - 5)) :
    2 * (j.val + 2) < 2 ^ k - 2 := by
  have hpow := r1288_two_mul_le_two_pow k (by omega)
  have hj := j.isLt
  omega

theorem r1288Map_rank_two_card_recovers_direction (hk : 5 ≤ k)
    (x : BoolSeq (2 ^ k)) (hx : x.lambda.card = 2)
    (j : Fin (k - 5))
    (hcard : (r1288Map hk x).lambda.card = 2 * (j.val + 2)) :
    ∃ p, x = r1288ExtraPairRow hk j p := by
  classical
  have hs : x.lambda.card ≠ 1 := by omega
  by_cases hp : r1288PairSource hk x
  · let j' := r1288PairSourceDirection hk x hp
    let p' := r1288PairSourceRoot hk x hp
    have hspec := r1288PairSource_spec hk x hp
    have hout :
        r1288Map hk x = r1288PairTarget hk j' p' := by
      simp [r1288Map, hs, hp, j', p']
    have hj : j' = j := by
      apply r1288PairCard_injective
      rw [← r1288PairTarget_card hk j' p', ← hcard, hout]
    subst hj
    exact ⟨p', hspec⟩
  · have hout : r1288Map hk x = x.complement := by
      simp [r1288Map, hs, hp]
    have hcomplement :
        (r1288Map hk x).lambda.card = 2 ^ k - 2 := by
      rw [hout, BoolSeq.lambda_complement, Finset.card_compl,
        Fintype.card_fin, hx]
    have hlt := r1288PairTarget_card_lt_complement hk j
    omega

theorem r1288Map_extraPair_card (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    (r1288Map hk (r1288ExtraPairRow hk j p)).lambda.card =
      2 * (j.val + 2) := by
  rcases r1288Map_apply_extraPair hk j p with
    ⟨j', p', hout, hrow⟩
  have hj := (r1288ExtraPairRow_eq_iff hk j j' p p' hrow).1
  subst hj
  rw [hout, r1288PairTarget_card]

theorem r1288ExtraPairRow_flip (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    r1288ExtraPairRow hk j
        (canonicalTranslation k (extraBasis hk j) p) =
      r1288ExtraPairRow hk j p := by
  unfold r1288ExtraPairRow
  have hinv :
      canonicalTranslation k (extraBasis hk j)
          (canonicalTranslation k (extraBasis hk j) p) = p := by
    apply (bitVectorFinEquiv k).symm.injective
    simp [canonicalTranslation, Equiv.permCongr_apply,
      bitTranslation_apply, bitXor_right_self]
  rw [hinv]
  funext q
  simp [dihedralPairRow, or_comm]

theorem r1288ExtraDirection_preserved_of_mem_Sym (hk : 5 ≤ k)
    {σ : Equiv.Perm (Fin (2 ^ k))} (hσ : σ ∈ Sym (r1288Map hk))
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    σ (canonicalTranslation k (extraBasis hk j) p) =
      canonicalTranslation k (extraBasis hk j) (σ p) := by
  let a := σ p
  let b := canonicalTranslation k (extraBasis hk j) a
  let A := r1288ExtraPairRow hk j a
  have hAact :
      A.rightAct σ = dihedralPairRow p (σ⁻¹ b) := by
    simp [A, r1288ExtraPairRow, a, b, dihedralPairRow_rightAct]
  have hrank : (A.rightAct σ).lambda.card = 2 := by
    rw [r1288_lambda_card_rightAct]
    exact r1288ExtraPairRow_rank_two hk j a
  have hcard :
      (r1288Map hk (A.rightAct σ)).lambda.card =
        2 * (j.val + 2) := by
    rw [hσ A, r1288_lambda_card_rightAct]
    exact r1288Map_extraPair_card hk j a
  rcases r1288Map_rank_two_card_recovers_direction hk
      (A.rightAct σ) hrank j hcard with ⟨r, hr⟩
  have hp_mem :
      p ∈ (r1288ExtraPairRow hk j r).lambda := by
    rw [← hr, hAact, dihedralPairRow_lambda]
    simp
  rw [r1288ExtraPairRow, dihedralPairRow_lambda] at hp_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  have hrowp : A.rightAct σ = r1288ExtraPairRow hk j p := by
    rcases hp_mem with hpr | hpr
    · simpa [hpr] using hr
    · have hflip := r1288ExtraPairRow_flip hk j r
      rw [← hpr] at hflip
      exact hr.trans hflip.symm
  have hpairs :
      ({p, σ⁻¹ b} : Finset (Fin (2 ^ k))) =
        {p, canonicalTranslation k (extraBasis hk j) p} := by
    have h := congrArg BoolSeq.lambda hrowp
    simpa [hAact, r1288ExtraPairRow, dihedralPairRow_lambda] using h
  have hr_mem :
      σ⁻¹ b ∈
        ({p, canonicalTranslation k (extraBasis hk j) p} :
          Finset (Fin (2 ^ k))) := by
    rw [← hpairs]
    simp
  have hr_ne : σ⁻¹ b ≠ p := by
    intro heq
    have hab : b = a := by
      have h := congrArg σ heq
      simpa [a] using h
    apply bitTranslation_ne_self (by omega) (extraBasis hk j)
      (bitBasis_ne_zero (extraCoord hk j))
      ((bitVectorFinEquiv k).symm a)
    apply (bitVectorFinEquiv k).injective
    simpa [b, canonicalTranslation, Equiv.permCongr_apply] using hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
  rcases hr_mem with hbad | hgood
  · exact (hr_ne hbad).elim
  · have h := congrArg σ hgood
    simpa [a, b] using h.symm

theorem r1288Split_extraBasis (hk : 5 ≤ k) (j : Fin (k - 5)) :
    r1288Split hk (extraBasis hk j) =
      (fun _ => false, bitBasis j) := by
  apply Prod.ext
  · funext i
    have hne : (⟨i.val, by omega⟩ : Fin k) ≠ extraCoord hk j := by
      intro h
      have := congrArg Fin.val h
      simp [extraCoord] at this
      omega
    simp [r1288Split, r1288PrefixPart, extraBasis, bitBasis, hne]
  · funext l
    have hcoord :
        extraCoord hk l = extraCoord hk j ↔ l = j :=
      (extraCoord_injective hk).eq_iff
    simp [r1288Split, r1288ExtraPart, extraBasis, bitBasis, hcoord]

theorem r1288PointEquiv_extraTranslation (hk : 5 ≤ k)
    (j : Fin (k - 5)) (p : Fin (2 ^ k)) :
    r1288PointEquiv hk
        (canonicalTranslation k (extraBasis hk j) p) =
      ((r1288PointEquiv hk p).1,
        bitXor (r1288PointEquiv hk p).2 (bitBasis j)) := by
  let v := (bitVectorFinEquiv k).symm p
  have hp : bitVectorFinEquiv k v = p := by
    simp [v]
  rw [← hp]
  simp only [r1288PointEquiv, canonicalTranslation,
    Equiv.permCongr_apply, bitTranslation_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  change
    (Equiv.prodCongr r1288BaseEquiv.symm (Equiv.refl _))
        (r1288Split hk (bitXor v (extraBasis hk j))) =
      ((Equiv.prodCongr r1288BaseEquiv.symm (Equiv.refl _)
        (r1288Split hk v)).1,
       bitXor
        (Equiv.prodCongr r1288BaseEquiv.symm (Equiv.refl _)
          (r1288Split hk v)).2 (bitBasis j))
  have he := r1288Split_extraBasis hk j
  have hpre :
      r1288PrefixPart hk (extraBasis hk j) = fun _ => false := by
    exact congrArg Prod.fst he
  have hextra :
      r1288ExtraPart hk (extraBasis hk j) = bitBasis j := by
    exact congrArg Prod.snd he
  rw [r1288Split_bitXor, hpre, hextra]
  simp [bitXor_zero, r1288Split]

noncomputable def r1288Conjugate (hk : 5 ≤ k)
    (σ : Equiv.Perm (Fin (2 ^ k))) :
    Equiv.Perm (Fin 32 × BitVector (k - 5)) :=
  (r1288PointEquiv hk).permCongr σ

theorem r1288Conjugate_apply (hk : 5 ≤ k)
    (σ : Equiv.Perm (Fin (2 ^ k)))
    (p : Fin 32 × BitVector (k - 5)) :
    r1288Conjugate hk σ p =
      r1288PointEquiv hk (σ ((r1288PointEquiv hk).symm p)) := rfl

theorem r1288Conjugate_preserves_productAdjacent (hk : 5 ≤ k)
    {σ : Equiv.Perm (Fin (2 ^ k))} (hσ : σ ∈ Sym (r1288Map hk)) :
    ∀ p q,
      r1288ProductAdjacent (r1288Conjugate hk σ p)
          (r1288Conjugate hk σ q) ↔
        r1288ProductAdjacent p q := by
  intro p q
  let p' := (r1288PointEquiv hk).symm p
  let q' := (r1288PointEquiv hk).symm q
  have hleft :=
    (r1288GroundAdjacent_pointEquiv_iff hk (σ p') (σ q')).symm
  have hmid := r1288GroundAdjacent_preserved_of_mem_Sym hk hσ p' q'
  have hright := r1288GroundAdjacent_pointEquiv_iff hk p' q'
  simpa [r1288Conjugate_apply, p', q'] using
    hleft.trans (hmid.trans hright)

theorem r1288Conjugate_extra_commute (hk : 5 ≤ k)
    {σ : Equiv.Perm (Fin (2 ^ k))} (hσ : σ ∈ Sym (r1288Map hk))
    (j : Fin (k - 5)) (p : Fin 32 × BitVector (k - 5)) :
    r1288Conjugate hk σ (p.1, bitXor p.2 (bitBasis j)) =
      ((r1288Conjugate hk σ p).1,
        bitXor (r1288Conjugate hk σ p).2 (bitBasis j)) := by
  let q := (r1288PointEquiv hk).symm p
  have h := r1288ExtraDirection_preserved_of_mem_Sym hk hσ j q
  have hinput :
      (r1288PointEquiv hk).symm
          (p.1, bitXor p.2 (bitBasis j)) =
        canonicalTranslation k (extraBasis hk j) q := by
    apply (r1288PointEquiv hk).injective
    rw [r1288PointEquiv_extraTranslation]
    simp [q]
  change
    r1288PointEquiv hk
        (σ ((r1288PointEquiv hk).symm
          (p.1, bitXor p.2 (bitBasis j)))) =
      ((r1288PointEquiv hk
        (σ ((r1288PointEquiv hk).symm p))).1,
       bitXor
        (r1288PointEquiv hk
          (σ ((r1288PointEquiv hk).symm p))).2 (bitBasis j))
  rw [hinput, h, r1288PointEquiv_extraTranslation]

def r1288BitTake (n : Nat) (w : BitVector m) : BitVector m :=
  fun i => if i.val < n then w i else false

theorem r1288BitTake_zero (w : BitVector m) :
    r1288BitTake 0 w = fun _ => false := by
  funext i
  simp [r1288BitTake]

theorem r1288BitTake_all (w : BitVector m) :
    r1288BitTake m w = w := by
  funext i
  simp [r1288BitTake, i.isLt]

theorem r1288BitTake_succ (w : BitVector m) (n : Nat) (hn : n < m) :
    r1288BitTake (n + 1) w =
      if w ⟨n, hn⟩ then
        bitXor (r1288BitTake n w) (bitBasis ⟨n, hn⟩)
      else
        r1288BitTake n w := by
  funext i
  by_cases hin : i.val = n
  · have hi : ¬i.val < n := by omega
    have hi' : i.val < n + 1 := by omega
    have hieq : i = (⟨n, hn⟩ : Fin m) := Fin.ext hin
    subst hieq
    cases h : w ⟨n, hn⟩ <;>
      simp [r1288BitTake, bitXor, bitBasis, h, hi, hi']
  · by_cases hi : i.val < n
    · have hi' : i.val < n + 1 := by omega
      have hne : i ≠ (⟨n, hn⟩ : Fin m) := by
        intro h
        exact hin (congrArg Fin.val h)
      cases h : w ⟨n, hn⟩ <;>
        simp [r1288BitTake, bitXor, bitBasis, h, hi, hi', hne]
    · have hi' : ¬i.val < n + 1 := by omega
      have hne : i ≠ (⟨n, hn⟩ : Fin m) := by
        intro h
        exact hin (congrArg Fin.val h)
      cases h : w ⟨n, hn⟩ <;>
        simp [r1288BitTake, bitXor, bitBasis, h, hi, hi', hne]

theorem r1288BasisInvariant_constant
    (F : BitVector m → α)
    (hF : ∀ j w, F (bitXor w (bitBasis j)) = F w)
    (w : BitVector m) :
    F w = F (fun _ => false) := by
  have htake : ∀ n, n ≤ m →
      F (r1288BitTake n w) = F (fun _ => false) := by
    intro n hn
    induction n with
    | zero => rw [r1288BitTake_zero]
    | succ n ih =>
        have hnlt : n < m := by omega
        rw [show n + 1 = Nat.succ n by omega,
          r1288BitTake_succ w n hnlt]
        split
        · rw [hF]
          exact ih (by omega)
        · exact ih (by omega)
  rw [← r1288BitTake_all w]
  exact htake m le_rfl

theorem r1288BitXor_both_right (u v b : BitVector m) :
    bitXor (bitXor u b) (bitXor v b) = bitXor u v := by
  rw [bitXor_assoc]
  congr 1
  rw [← bitXor_assoc, bitXor_comm b v, bitXor_right_self]

theorem r1288BaseEncode_xor (u v : BitVector 5) :
    r1288BaseEncode (bitXor u v) =
      r1288BaseXor (r1288BaseEncode u) (r1288BaseEncode v) := by
  apply r1288BaseEquiv.injective
  change r1288BaseDecode (r1288BaseEncode (bitXor u v)) =
    r1288BaseDecode
      (r1288BaseXor (r1288BaseEncode u) (r1288BaseEncode v))
  rw [r1288BaseDecode_encode, r1288BaseXor_decode,
    r1288BaseDecode_encode, r1288BaseDecode_encode]

theorem r1288PointEquiv_translation (hk : 5 ≤ k)
    (t : BitVector k) (p : Fin (2 ^ k)) :
    r1288PointEquiv hk (canonicalTranslation k t p) =
      (r1288BaseXor (r1288PointEquiv hk p).1
          (r1288BaseEncode (r1288PrefixPart hk t)),
       bitXor (r1288PointEquiv hk p).2 (r1288ExtraPart hk t)) := by
  let v := (bitVectorFinEquiv k).symm p
  have hp : bitVectorFinEquiv k v = p := by simp [v]
  rw [← hp]
  simp only [r1288PointEquiv, canonicalTranslation,
    Equiv.permCongr_apply, bitTranslation_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  change
    (r1288BaseEncode
      (r1288PrefixPart hk (bitXor v t)),
     r1288ExtraPart hk (bitXor v t)) = _
  rw [show r1288PrefixPart hk (bitXor v t) =
      bitXor (r1288PrefixPart hk v) (r1288PrefixPart hk t) by rfl,
    show r1288ExtraPart hk (bitXor v t) =
      bitXor (r1288ExtraPart hk v) (r1288ExtraPart hk t) by rfl,
    r1288BaseEncode_xor]
  rfl

theorem r1288BaseXor_zero_left (u : Fin 32) :
    r1288BaseXor 0 u = u := by
  revert u
  decide

theorem r1288Conjugate_fibre_splicing_rigidity (hk : 5 ≤ k)
    {σ : Equiv.Perm (Fin (2 ^ k))} (hσ : σ ∈ Sym (r1288Map hk))
    (p : Fin 32 × BitVector (k - 5)) :
    r1288Conjugate hk σ p =
      (r1288BaseXor p.1
          (r1288Conjugate hk σ (0, fun _ => false)).1,
       bitXor p.2
          (r1288Conjugate hk σ (0, fun _ => false)).2) := by
  let π := r1288Conjugate hk σ
  have hπ := r1288Conjugate_preserves_productAdjacent hk hσ
  let a : BitVector (k - 5) → Fin 32 :=
    fun w => r1288FibreBaseMap π w 0
  let s : BitVector (k - 5) → BitVector (k - 5) :=
    fun w => r1288FibreImage π w
  have hshape (u : Fin 32) (w : BitVector (k - 5)) :
      π (u, w) = (r1288BaseXor u (a w), s w) := by
    apply Prod.ext
    · exact r1288FibreBaseMap_translation π hπ w u
    · exact r1288Product_fibre_preserved π hπ w u 0
  have ha_step (j : Fin (k - 5)) (w : BitVector (k - 5)) :
      a (bitXor w (bitBasis j)) = a w := by
    have h := congrArg Prod.fst
      (r1288Conjugate_extra_commute hk hσ j (0, w))
    simpa [π, a, r1288FibreBaseMap] using h
  have hs_step (j : Fin (k - 5)) (w : BitVector (k - 5)) :
      s (bitXor w (bitBasis j)) = bitXor (s w) (bitBasis j) := by
    have h := congrArg Prod.snd
      (r1288Conjugate_extra_commute hk hσ j (0, w))
    simpa [π, s, r1288FibreImage] using h
  have ha (w : BitVector (k - 5)) :
      a w = a (fun _ => false) :=
    r1288BasisInvariant_constant a ha_step w
  let g : BitVector (k - 5) → BitVector (k - 5) :=
    fun w => bitXor (s w) w
  have hg_step (j : Fin (k - 5)) (w : BitVector (k - 5)) :
      g (bitXor w (bitBasis j)) = g w := by
    unfold g
    rw [hs_step]
    exact r1288BitXor_both_right (s w) w (bitBasis j)
  have hg (w : BitVector (k - 5)) :
      g w = g (fun _ => false) :=
    r1288BasisInvariant_constant g hg_step w
  have hs (w : BitVector (k - 5)) :
      s w = bitXor w (s (fun _ => false)) := by
    have h := hg w
    change bitXor (s w) w =
      bitXor (s (fun _ => false)) (fun _ => false) at h
    rw [bitXor_zero] at h
    have h' := congrArg (fun z => bitXor z w) h
    change bitXor (bitXor (s w) w) w =
      bitXor (s (fun _ => false)) w at h'
    rw [bitXor_right_self, bitXor_comm] at h'
    exact h'
  rcases p with ⟨u, w⟩
  rw [hshape, ha, hs]
  simp [π, a, s, r1288FibreBaseMap, r1288FibreImage,
    r1288BaseXor_zero_left]

noncomputable def r1288Origin (k : Nat) : Fin (2 ^ k) :=
  bitVectorFinEquiv k (fun _ => false)

theorem r1288BaseEncode_zero :
    r1288BaseEncode (fun _ => false) = 0 := by
  decide

theorem r1288PointEquiv_origin (hk : 5 ≤ k) :
    r1288PointEquiv hk (r1288Origin k) =
      (0, fun _ => false) := by
  simp [r1288PointEquiv, r1288Origin, r1288Split,
    r1288BaseEquiv, r1288PrefixPart, r1288ExtraPart,
    r1288BaseEncode_zero]
  constructor
  · rw [show r1288PrefixPart hk (fun _ => false) =
      (fun _ => false) by rfl]
    exact r1288BaseEncode_zero
  · rfl

theorem Sym_r1288Map_le_canonicalRegularTranslations (hk : 5 ≤ k) :
    Sym (r1288Map hk) ≤ canonicalRegularTranslations k := by
  intro σ hσ
  let t : BitVector k :=
    (bitVectorFinEquiv k).symm (σ (r1288Origin k))
  apply (mem_canonicalRegularTranslations_iff (k := k) (σ := σ)).2
  refine ⟨t, ?_⟩
  apply Equiv.ext
  intro p
  apply (r1288PointEquiv hk).injective
  have hrig :=
    r1288Conjugate_fibre_splicing_rigidity hk hσ
      (r1288PointEquiv hk p)
  have hshift :
      r1288Conjugate hk σ (0, fun _ => false) =
        (r1288BaseEncode (r1288PrefixPart hk t),
          r1288ExtraPart hk t) := by
    change
      r1288PointEquiv hk
          (σ ((r1288PointEquiv hk).symm
            (0, fun _ => false))) = _
    rw [← r1288PointEquiv_origin hk]
    simp only [Equiv.symm_apply_apply]
    change r1288PointEquiv hk (σ (r1288Origin k)) = _
    simp only [r1288PointEquiv, Equiv.trans_apply]
    change
      (r1288BaseEncode
          (r1288PrefixPart hk
            ((bitVectorFinEquiv k).symm (σ (r1288Origin k)))),
        r1288ExtraPart hk
          ((bitVectorFinEquiv k).symm (σ (r1288Origin k)))) = _
    rfl
  have hrig' :
    r1288PointEquiv hk (σ p) =
      (r1288BaseXor (r1288PointEquiv hk p).1
          (r1288Conjugate hk σ (0, fun _ => false)).1,
       bitXor (r1288PointEquiv hk p).2
          (r1288Conjugate hk σ (0, fun _ => false)).2) := by
    simpa only [r1288Conjugate_apply, Equiv.symm_apply_apply] using hrig
  rw [hshift] at hrig'
  rw [r1288PointEquiv_translation]
  exact hrig'

theorem r1288Map_symmetry_exact (hk : 5 ≤ k) :
    Sym (r1288Map hk) = canonicalRegularTranslations k := by
  apply le_antisymm
  · exact Sym_r1288Map_le_canonicalRegularTranslations hk
  · exact canonicalRegularTranslations_le_Sym_r1288Map hk

theorem canonicalRegularTranslations_FPFRepresentable (hk : 5 ≤ k) :
    BooleanQ2.FPFRepresentable (canonicalRegularTranslations k) := by
  exact ⟨r1288Map hk, r1288Map_symmetry_exact hk,
    r1288Map_fixedPointFree hk⟩

end PermGroupBoolean.Q2fpf
