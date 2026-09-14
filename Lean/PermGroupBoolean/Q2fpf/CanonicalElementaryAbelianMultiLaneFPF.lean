import PermGroupBoolean.Q2fpf.RegularDihedralDirectFPF
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

/-! ## A structural matching-lane compiler -/

/-- Data for a family of intrinsically weight-coloured perfect matchings.
The `centralizer_le` field is a structural description of the desired group,
not an exact-symmetry assumption. -/
structure MatchingLaneData (n d : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) where
  move : Fin d → Equiv.Perm (Fin n)
  target : Fin d → Fin n → BoolSeq n
  color : Fin d → ℕ
  n_pos : 0 < n
  move_no_fixed : ∀ i a, move i a ≠ a
  move_involutive : ∀ i a, move i (move i a) = a
  direction_unique :
    ∀ i j a b,
      dihedralPairRow a (move i a) = dihedralPairRow b (move j b) → i = j
  target_flip : ∀ i a, target i (move i a) = target i a
  target_card : ∀ i a, (target i a).lambda.card = color i
  color_injective : Function.Injective color
  color_ne_background : ∀ i, color i ≠ n - 2
  color_ne_two : ∀ i, color i ≠ 2
  move_commute : ∀ σ ∈ G, ∀ i, Commute σ (move i)
  target_equivariant :
    ∀ σ ∈ G, ∀ i a, target i (σ⁻¹ a) = (target i a).rightAct σ
  centralizer_le :
    ∀ σ, (∀ i, Commute σ (move i)) → σ ∈ G

namespace MatchingLaneData

variable {n d : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable (D : MatchingLaneData n d G)

/-- The source matching in direction `i`. -/
def IsLaneSource (i : Fin d) (x : BoolSeq n) : Prop :=
  ∃ a, x = dihedralPairRow a (D.move i a)

/-- The union of all matching lanes. -/
def IsSpecial (x : BoolSeq n) : Prop :=
  ∃ i, D.IsLaneSource i x

theorem pair_root_or_flip {m : Equiv.Perm (Fin n)}
    {a b : Fin n}
    (h : dihedralPairRow a (m a) = dihedralPairRow b (m b)) :
    b = a ∨ b = m a := by
  have hlambda := congrArg BoolSeq.lambda h
  rw [dihedralPairRow_lambda, dihedralPairRow_lambda] at hlambda
  have hb : b ∈ ({b, m b} : Finset (Fin n)) := by simp
  rw [← hlambda] at hb
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hb

theorem pair_matching_partner {m : Equiv.Perm (Fin n)}
    (hinv : ∀ a, m (m a) = a)
    {a c b : Fin n} (hac : a ≠ c)
    (h : dihedralPairRow a c = dihedralPairRow b (m b)) :
    c = m a := by
  have hlambda := congrArg BoolSeq.lambda h
  rw [dihedralPairRow_lambda, dihedralPairRow_lambda] at hlambda
  have ha : a = b ∨ a = m b := by
    have : a ∈ ({b, m b} : Finset (Fin n)) := by
      rw [← hlambda]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc : c = b ∨ c = m b := by
    have : c ∈ ({b, m b} : Finset (Fin n)) := by
      rw [← hlambda]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases ha with rfl | ha
  · rcases hc with hc | hc
    · exact False.elim (hac hc.symm)
    · exact hc
  · rcases hc with hc | hc
    · calc
        c = b := hc
        _ = m (m b) := (hinv b).symm
        _ = m a := congrArg m ha.symm
    · exact False.elim (hac (ha.trans hc.symm))

/-- Formula (2.1): matching rows use their coloured coset target and all
other rows use Boolean complement. -/
def matchingLaneMap : BoolSeq n → BoolSeq n := fun x =>
  by
    classical
    exact
      if hs : D.IsSpecial x then
        D.target (Classical.choose hs)
          (Classical.choose (Classical.choose_spec hs))
      else
        x.complement

theorem matchingLaneMap_apply_lane (i : Fin d) (a : Fin n) :
    matchingLaneMap (G := G) D (dihedralPairRow a (D.move i a)) =
      D.target i a := by
  classical
  let x := dihedralPairRow a (D.move i a)
  have hs : D.IsSpecial x := ⟨i, a, rfl⟩
  let j : Fin d := Classical.choose hs
  let b : Fin n := Classical.choose (Classical.choose_spec hs)
  have hchosen : x = dihedralPairRow b (D.move j b) :=
    Classical.choose_spec (Classical.choose_spec hs)
  have hji : j = i := D.direction_unique j i b a hchosen.symm
  have hchosen' :
      dihedralPairRow a (D.move i a) =
        dihedralPairRow b (D.move i b) := by
    simpa [x, hji] using hchosen
  have hba : b = a ∨ b = D.move i a :=
    pair_root_or_flip hchosen'
  have htarget : D.target j b = D.target i a := by
    calc
      D.target j b = D.target i b :=
        congrArg (fun k => D.target k b) hji
      _ = D.target i a := by
        rcases hba with hba | hba
        · exact congrArg (D.target i) hba
        · exact (congrArg (D.target i) hba).trans
            (D.target_flip i a)
  unfold matchingLaneMap
  rw [dif_pos hs]
  simpa [j, b] using htarget

theorem matchingLaneMap_of_not_special {x : BoolSeq n}
    (hx : ¬ D.IsSpecial x) :
    matchingLaneMap (G := G) D x = x.complement := by
  simp [matchingLaneMap, hx]

private theorem lambda_card_rightAct
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).lambda.card = x.lambda.card := by
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

private theorem pair_rightAct_of_commute
    (i : Fin d) (a : Fin n) (σ : Equiv.Perm (Fin n))
    (hcomm : Commute σ (D.move i)) :
    (dihedralPairRow a (D.move i a)).rightAct σ =
      dihedralPairRow (σ⁻¹ a) (D.move i (σ⁻¹ a)) := by
  rw [dihedralPairRow_rightAct]
  congr 1
  have h := congrArg (fun p : Equiv.Perm (Fin n) => p a) hcomm.inv_left.eq
  simpa [Equiv.Perm.mul_apply] using h

private theorem special_rightAct_iff
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hcomm : ∀ i, Commute σ (D.move i)) :
    D.IsSpecial (x.rightAct σ) ↔ D.IsSpecial x := by
  constructor
  · rintro ⟨i, a, ha⟩
    refine ⟨i, σ a, ?_⟩
    have hcancel := congrArg (fun y : BoolSeq n => y.rightAct σ⁻¹) ha
    have hpair :
        (dihedralPairRow a (D.move i a)).rightAct σ⁻¹ =
          dihedralPairRow (σ a) (D.move i (σ a)) := by
      simpa using D.pair_rightAct_of_commute i a σ⁻¹ (hcomm i).inv_left
    simpa [← BoolSeq.rightAct_mul] using hcancel.trans hpair
  · rintro ⟨i, a, rfl⟩
    exact ⟨i, σ⁻¹ a, D.pair_rightAct_of_commute i a σ (hcomm i)⟩

theorem matchingLaneMap_isGMap :
    IsGMap G (matchingLaneMap (G := G) D) := by
  intro σ hσ x
  classical
  have hcomm : ∀ i, Commute σ (D.move i) := D.move_commute σ hσ
  by_cases hs : D.IsSpecial x
  · rcases hs with ⟨i, a, rfl⟩
    rw [D.pair_rightAct_of_commute i a σ (hcomm i),
      matchingLaneMap_apply_lane (G := G) D,
      matchingLaneMap_apply_lane (G := G) D]
    exact D.target_equivariant σ hσ i a
  · have hs' : ¬ D.IsSpecial (x.rightAct σ) := by
      simpa [D.special_rightAct_iff x σ hcomm] using hs
    rw [matchingLaneMap_of_not_special (G := G) D hs',
      matchingLaneMap_of_not_special (G := G) D hs,
      complement_rightAct]

theorem subgroup_le_Sym_matchingLaneMap :
    G ≤ Sym (matchingLaneMap (G := G) D) :=
  (matchingLaneMap_isGMap (G := G) D).le_Sym

private theorem image_lane_has_same_direction
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (matchingLaneMap (G := G) D))
    (i : Fin d) (a : Fin n) :
    D.IsLaneSource i
      (dihedralPairRow (σ a) (σ (D.move i a))) := by
  let y := dihedralPairRow (σ a) (σ (D.move i a))
  have hyact : y.rightAct σ = dihedralPairRow a (D.move i a) := by
    simp [y, dihedralPairRow_rightAct]
  have hcard :
      (matchingLaneMap (G := G) D y).lambda.card = D.color i := by
    have hEq := hσ y
    rw [hyact, matchingLaneMap_apply_lane (G := G) D] at hEq
    have := congrArg (fun z : BoolSeq n => z.lambda.card) hEq
    change (D.target i a).lambda.card =
      ((matchingLaneMap (G := G) D y).rightAct σ).lambda.card at this
    rw [lambda_card_rightAct] at this
    simpa [D.target_card] using this.symm
  by_cases hs : D.IsSpecial y
  · rcases hs with ⟨j, b, hy⟩
    have hj : j = i := by
      have hcj :
          (matchingLaneMap (G := G) D y).lambda.card = D.color j := by
        rw [hy, matchingLaneMap_apply_lane (G := G) D, D.target_card]
      exact D.color_injective (hcj.symm.trans hcard)
    subst j
    exact ⟨b, hy⟩
  · have hpair : (y.lambda).card = 2 := by
      rw [show y = dihedralPairRow (σ a) (σ (D.move i a)) by rfl,
        dihedralPairRow_lambda, Finset.card_pair]
      exact fun h => D.move_no_fixed i a (σ.injective h.symm)
    have hbg :
        (matchingLaneMap (G := G) D y).lambda.card = n - 2 := by
      rw [matchingLaneMap_of_not_special (G := G) D hs,
        BoolSeq.lambda_complement,
        Finset.card_compl, hpair, Fintype.card_fin]
    exact False.elim (D.color_ne_background i (hcard.symm.trans hbg))

theorem commute_move_of_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (matchingLaneMap (G := G) D))
    (i : Fin d) :
    Commute σ (D.move i) := by
  rw [commute_iff_eq]
  apply Equiv.Perm.ext
  intro a
  have hs := image_lane_has_same_direction (G := G) D hσ i a
  rcases hs with ⟨b, hb⟩
  change σ (D.move i a) = D.move i (σ a)
  exact pair_matching_partner (D.move_involutive i)
    (fun h => D.move_no_fixed i a (σ.injective h.symm)) hb

theorem Sym_matchingLaneMap_le :
    Sym (matchingLaneMap (G := G) D) ≤ G := by
  intro σ hσ
  exact D.centralizer_le σ
    (commute_move_of_mem_Sym (G := G) D hσ)

theorem matchingLaneMap_symmetry_exact :
    Sym (matchingLaneMap (G := G) D) = G :=
  le_antisymm (Sym_matchingLaneMap_le (G := G) D)
    (subgroup_le_Sym_matchingLaneMap (G := G) D)

theorem matchingLaneMap_fixedPointFree :
    FixedPointFree (matchingLaneMap (G := G) D) := by
  letI : NeZero n := ⟨Nat.ne_of_gt D.n_pos⟩
  intro x
  by_cases hs : D.IsSpecial x
  · rcases hs with ⟨i, a, rfl⟩
    intro hfix
    have hcard := congrArg (fun z : BoolSeq n => z.lambda.card) hfix
    rw [matchingLaneMap_apply_lane (G := G) D] at hcard
    change
      (D.target i a).lambda.card =
        (dihedralPairRow a (D.move i a)).lambda.card at hcard
    rw [D.target_card, dihedralPairRow_lambda] at hcard
    have hpair :
        ({a, D.move i a} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (D.move_no_fixed i a).symm
    rw [hpair] at hcard
    exact D.color_ne_two i hcard
  · rw [matchingLaneMap_of_not_special (G := G) D hs]
    exact complement_ne_self x

theorem toFPFRepresentable (D' : MatchingLaneData n d G) :
    FPFRepresentable G :=
  ⟨matchingLaneMap (G := G) D',
    matchingLaneMap_symmetry_exact (G := G) D',
    matchingLaneMap_fixedPointFree (G := G) D'⟩

end MatchingLaneData

/-! ## Canonical little-endian XOR coordinates -/

/-- `Fin (2^d)` with its literal little-endian XOR operation. -/
def eabXor (d : ℕ) (a b : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨Nat.xor a.val b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

@[simp] theorem eabXor_val (d : ℕ) (a b : Fin (2 ^ d)) :
    (eabXor d a b).val = Nat.xor a.val b.val := rfl

theorem eabXor_comm (d : ℕ) (a b : Fin (2 ^ d)) :
    eabXor d a b = eabXor d b a := by
  apply Fin.ext
  exact Nat.xor_comm _ _

theorem eabXor_assoc (d : ℕ) (a b c : Fin (2 ^ d)) :
    eabXor d (eabXor d a b) c = eabXor d a (eabXor d b c) := by
  apply Fin.ext
  exact Nat.xor_assoc _ _ _

@[simp] theorem eabXor_zero_left (d : ℕ) (a : Fin (2 ^ d)) :
    eabXor d 0 a = a := by
  apply Fin.ext
  exact Nat.zero_xor a.val

@[simp] theorem eabXor_zero_right (d : ℕ) (a : Fin (2 ^ d)) :
    eabXor d a 0 = a := by
  rw [eabXor_comm, eabXor_zero_left]

@[simp] theorem eabXor_self (d : ℕ) (a : Fin (2 ^ d)) :
    eabXor d a a = 0 := by
  apply Fin.ext
  exact Nat.xor_self a.val

theorem eabXor_right_cancel (d : ℕ) (a t : Fin (2 ^ d)) :
    eabXor d (eabXor d a t) t = a := by
  apply Fin.ext
  exact Nat.xor_xor_cancel_right _ _

/-- Literal translation `a ↦ a XOR t`. -/
def eabTranslation (d : ℕ) (t : Fin (2 ^ d)) :
    Equiv.Perm (Fin (2 ^ d)) where
  toFun a := eabXor d a t
  invFun a := eabXor d a t
  left_inv a := eabXor_right_cancel d a t
  right_inv a := eabXor_right_cancel d a t

@[simp] theorem eabTranslation_apply (d : ℕ)
    (t a : Fin (2 ^ d)) :
    eabTranslation d t a = eabXor d a t := rfl

@[simp] theorem eabTranslation_inv_apply (d : ℕ)
    (t a : Fin (2 ^ d)) :
    (eabTranslation d t)⁻¹ a = eabXor d a t := rfl

@[simp] theorem eabTranslation_zero (d : ℕ) :
    eabTranslation d 0 = 1 := by
  ext a
  simp

theorem eabTranslation_mul (d : ℕ) (a b : Fin (2 ^ d)) :
    eabTranslation d a * eabTranslation d b =
      eabTranslation d (eabXor d b a) := by
  ext x
  simp [Equiv.Perm.mul_apply, eabXor_assoc]

/-- The actual regular translation subgroup on `Fin (2^d)`. -/
def canonicalRegularEAB (d : ℕ) :
    Subgroup (Equiv.Perm (Fin (2 ^ d))) where
  carrier := Set.range (eabTranslation d)
  one_mem' := ⟨0, eabTranslation_zero d⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨eabXor d b a, (eabTranslation_mul d a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by ext x; rfl⟩

theorem mem_canonicalRegularEAB_iff
    (d : ℕ) (σ : Equiv.Perm (Fin (2 ^ d))) :
    σ ∈ canonicalRegularEAB d ↔ ∃ t, σ = eabTranslation d t := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

/-- The standard bit-vector carrier. -/
abbrev EABBits (d : ℕ) := Fin d → Bool

/-- Decode a natural number below `2^d` into little-endian bits. -/
def littleEndianBits (d : ℕ) (x : Fin (2 ^ d)) : EABBits d :=
  fun i => x.val.testBit i.val

theorem littleEndianBits_injective (d : ℕ) :
    Function.Injective (littleEndianBits d) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact congrFun h ⟨k, hk⟩
  · have hdk : d ≤ k := Nat.le_of_not_gt hk
    have ha : a.val < 2 ^ k :=
      lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hdk)
    have hb : b.val < 2 ^ k :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hdk)
    rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]

/-- The explicit little-endian equivalence used for all public `Fin (2^d)`
endpoints. -/
def littleEndianBitsEquiv (d : ℕ) : Fin (2 ^ d) ≃ EABBits d :=
  Equiv.ofBijective (littleEndianBits d)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨littleEndianBits_injective d, by
        simp [EABBits]⟩)

@[simp] theorem littleEndianBitsEquiv_apply
    (d : ℕ) (x : Fin (2 ^ d)) :
    littleEndianBitsEquiv d x = littleEndianBits d x := rfl

def eabBitXor (x y : EABBits d) : EABBits d :=
  fun i => Bool.xor (x i) (y i)

def eabBitTranslation (t : EABBits d) : Equiv.Perm (EABBits d) where
  toFun x := eabBitXor x t
  invFun x := eabBitXor x t
  left_inv x := by
    funext i
    cases hx : x i <;> cases ht : t i <;>
      simp [eabBitXor, hx, ht]
  right_inv x := by
    funext i
    cases hx : x i <;> cases ht : t i <;>
      simp [eabBitXor, hx, ht]

@[simp] theorem eabBitTranslation_apply
    (t x : EABBits d) :
    eabBitTranslation t x = eabBitXor x t := rfl

/-- The regular translation group before transport to `Fin (2^d)`. -/
def regularEABOnBits (d : ℕ) :
    Subgroup (Equiv.Perm (EABBits d)) where
  carrier := Set.range eabBitTranslation
  one_mem' := by
    refine ⟨fun _ => false, ?_⟩
    ext x i
    cases x i <;> simp [eabBitTranslation, eabBitXor]
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨eabBitXor b a, ?_⟩
    ext x i
    cases x i <;> cases a i <;> cases b i <;>
      simp [eabBitTranslation, eabBitXor, Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by ext x i; simp [eabBitTranslation, eabBitXor]⟩

theorem littleEndianBits_xor
    (d : ℕ) (a b : Fin (2 ^ d)) :
    littleEndianBitsEquiv d (eabXor d a b) =
      eabBitXor (littleEndianBitsEquiv d a)
        (littleEndianBitsEquiv d b) := by
  funext i
  change
    (Nat.xor a.val b.val).testBit i.val =
      Bool.xor (a.val.testBit i.val) (b.val.testBit i.val)
  exact Nat.testBit_xor a.val b.val i.val

theorem littleEndianBits_translation
    (d : ℕ) (t : Fin (2 ^ d)) :
    (littleEndianBitsEquiv d).permCongr (eabTranslation d t) =
      eabBitTranslation (littleEndianBitsEquiv d t) := by
  ext x i
  change
    littleEndianBitsEquiv d
        (eabXor d ((littleEndianBitsEquiv d).symm x) t) i =
      eabBitXor x (littleEndianBitsEquiv d t) i
  rw [littleEndianBits_xor]
  simp [eabBitXor]

/-- Literal equality between the public embedded subgroup and the subgroup
obtained by transporting bit-vector XOR translations along the explicit
little-endian equivalence. -/
theorem canonicalRegularEAB_eq_littleEndian_transport (d : ℕ) :
    canonicalRegularEAB d =
      (regularEABOnBits d).map
        (((littleEndianBitsEquiv d).symm.permCongrHom) :
          Equiv.Perm (EABBits d) →*
            Equiv.Perm (Fin (2 ^ d))) := by
  ext σ
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨eabBitTranslation (littleEndianBitsEquiv d t),
      ⟨littleEndianBitsEquiv d t, rfl⟩, ?_⟩
    apply (littleEndianBitsEquiv d).permCongr.injective
    rw [littleEndianBits_translation]
    ext x
    simp [Equiv.permCongr_apply]
  · rintro ⟨τ, ⟨u, rfl⟩, rfl⟩
    let t := (littleEndianBitsEquiv d).symm u
    refine ⟨t, ?_⟩
    apply (littleEndianBitsEquiv d).permCongr.injective
    rw [littleEndianBits_translation]
    ext x
    simp [t, Equiv.permCongr_apply]

/-- The `i`th little-endian basis mask, namely the integer `2^i`. -/
def eabBasisPoint (d : ℕ) (i : Fin d) : Fin (2 ^ d) :=
  ⟨2 ^ i.val, Nat.pow_lt_pow_right (by decide) i.isLt⟩

/-- The matching involution in basis direction `i`. -/
def eabBasisMove (d : ℕ) (i : Fin d) :
    Equiv.Perm (Fin (2 ^ d)) :=
  eabTranslation d (eabBasisPoint d i)

theorem eabBasisPoint_ne_zero (d : ℕ) (i : Fin d) :
    eabBasisPoint d i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [eabBasisPoint] at this

theorem eabBasisMove_no_fixed (d : ℕ) (i : Fin d) (a : Fin (2 ^ d)) :
    eabBasisMove d i a ≠ a := by
  intro h
  apply eabBasisPoint_ne_zero d i
  apply Fin.ext
  have hv := congrArg Fin.val h
  apply Nat.xor_right_injective (x := a.val)
  simpa [eabBasisMove, eabTranslation, eabXor] using hv

@[simp] theorem eabBasisMove_involutive
    (d : ℕ) (i : Fin d) (a : Fin (2 ^ d)) :
    eabBasisMove d i (eabBasisMove d i a) = a :=
  eabXor_right_cancel d a (eabBasisPoint d i)

/-- The code `B_i`: empty for `i=0`, otherwise the low `(i+1)`-bit subspace. -/
def eabLaneBase (d : ℕ) (i : Fin d) : BoolSeq (2 ^ d) :=
  if i.val = 0 then BoolSeq.zero
  else fun q => decide (q.val < 2 ^ (i.val + 1))

/-- The coset code `B_i+a`. -/
def eabLaneTarget (d : ℕ) (i : Fin d) (a : Fin (2 ^ d)) :
    BoolSeq (2 ^ d) :=
  (eabLaneBase d i).rightAct (eabTranslation d a)

/-- The intrinsic output weight assigned to lane `i`. -/
def eabLaneColor (i : Fin d) : ℕ :=
  if i.val = 0 then 0 else 2 ^ (i.val + 1)

private theorem xor_basis_lt_iff (d : ℕ) (i : Fin d)
    (x : Fin (2 ^ d)) :
    (eabXor d x (eabBasisPoint d i)).val < 2 ^ (i.val + 1) ↔
      x.val < 2 ^ (i.val + 1) := by
  have hb : (eabBasisPoint d i).val < 2 ^ (i.val + 1) := by
    simp [eabBasisPoint]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i.val)
  constructor
  · intro h
    have := Nat.xor_lt_two_pow h hb
    change
      (Nat.xor (Nat.xor x.val (eabBasisPoint d i).val)
        (eabBasisPoint d i).val) < 2 ^ (i.val + 1) at this
    have hcancel :
        Nat.xor (Nat.xor x.val (eabBasisPoint d i).val)
          (eabBasisPoint d i).val = x.val :=
      Nat.xor_xor_cancel_right _ _
    rwa [hcancel] at this
  · intro h
    exact Nat.xor_lt_two_pow h hb

theorem eabLaneTarget_flip (d : ℕ) (i : Fin d) (a : Fin (2 ^ d)) :
    eabLaneTarget d i (eabBasisMove d i a) = eabLaneTarget d i a := by
  funext q
  by_cases hi : i.val = 0
  · simp [eabLaneTarget, eabLaneBase, hi, BoolSeq.rightAct, BoolSeq.zero]
  · simp only [eabLaneTarget, BoolSeq.rightAct_apply, eabTranslation_apply,
      eabBasisMove]
    rw [← eabXor_assoc]
    simp only [eabLaneBase, hi, if_false]
    apply Bool.decide_congr
    exact xor_basis_lt_iff d i (eabXor d q a)

theorem eabLaneBase_card (d : ℕ) (i : Fin d) :
    (eabLaneBase d i).lambda.card = eabLaneColor i := by
  by_cases hi : i.val = 0
  · simp [eabLaneBase, eabLaneColor, hi]
  · have hle : 2 ^ (i.val + 1) ≤ 2 ^ d := by
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_iff.mpr i.isLt)
    rw [eabLaneBase, if_neg hi]
    let row : BoolSeq (2 ^ d) :=
      fun q => decide (q.val < 2 ^ (i.val + 1))
    have hlambda :
        row.lambda =
          Finset.univ.filter
            (fun q : Fin (2 ^ d) => q.val < 2 ^ (i.val + 1)) := by
      ext q
      simp [row, BoolSeq.lambda]
    change row.lambda.card = eabLaneColor i
    rw [hlambda, Fin.card_filter_val_lt]
    simp [eabLaneColor, hi, Nat.min_eq_right hle]

theorem eabLaneTarget_card (d : ℕ) (i : Fin d) (a : Fin (2 ^ d)) :
    (eabLaneTarget d i a).lambda.card = eabLaneColor i := by
  rw [eabLaneTarget, MatchingLaneData.lambda_card_rightAct,
    eabLaneBase_card]

theorem eabLaneColor_injective :
    Function.Injective (@eabLaneColor d) := by
  intro i j h
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      have h' : 0 = 2 ^ (j.val + 1) := by
        simpa [eabLaneColor, hi, hj] using h
      exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) h'.symm
  · by_cases hj : j.val = 0
    · exfalso
      have h' : 2 ^ (i.val + 1) = 0 := by
        simp [eabLaneColor, hi, hj] at h
      exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) h'
    · have hp : i.val + 1 = j.val + 1 :=
        Nat.pow_right_injective (a := 2) (by decide) (by
          simpa [eabLaneColor, hi, hj] using h)
      exact Fin.ext (by omega)

theorem eabBasisMove_commute_translation
    (d : ℕ) (t : Fin (2 ^ d)) (i : Fin d) :
    Commute (eabTranslation d t) (eabBasisMove d i) := by
  rw [commute_iff_eq]
  rw [eabBasisMove, eabTranslation_mul, eabTranslation_mul, eabXor_comm]

theorem eabLaneTarget_equivariant
    (d : ℕ) (t a : Fin (2 ^ d)) (i : Fin d) :
    eabLaneTarget d i ((eabTranslation d t)⁻¹ a) =
      (eabLaneTarget d i a).rightAct (eabTranslation d t) := by
  funext q
  simp only [eabLaneTarget, BoolSeq.rightAct_apply, eabTranslation_apply,
    eabTranslation_inv_apply]
  congr 1
  apply Fin.ext
  simp only [eabXor_val]
  calc
    Nat.xor q.val (Nat.xor a.val t.val) =
        Nat.xor q.val (Nat.xor t.val a.val) := by
          exact congrArg (Nat.xor q.val) (Nat.xor_comm a.val t.val)
    _ = Nat.xor (Nat.xor q.val t.val) a.val := by
          exact (Nat.xor_assoc _ _ _).symm

/-! The following direction-uniqueness proof uses XOR cancellation only; it
does not inspect permutations. -/
theorem eab_direction_unique (d : ℕ)
    (i j : Fin d) (a b : Fin (2 ^ d))
    (h : dihedralPairRow a (eabBasisMove d i a) =
      dihedralPairRow b (eabBasisMove d j b)) :
    i = j := by
  have hmove :
      eabBasisMove d i a = eabBasisMove d j a :=
    MatchingLaneData.pair_matching_partner
      (eabBasisMove_involutive d j)
      (eabBasisMove_no_fixed d i a).symm h
  have hv := congrArg Fin.val hmove
  change
    Nat.xor a.val (eabBasisPoint d i).val =
      Nat.xor a.val (eabBasisPoint d j).val at hv
  have hbasis : eabBasisPoint d i = eabBasisPoint d j :=
    Fin.ext (Nat.xor_right_injective hv)
  apply Fin.ext
  exact Nat.pow_right_injective (by decide) (congrArg Fin.val hbasis)

/-! ## Fixed-dimensional structural centralizer closures -/

private theorem centralizer_apply
    {d : ℕ} {σ : Equiv.Perm (Fin (2 ^ d))}
    (h : ∀ i, Commute σ (eabBasisMove d i))
    (i : Fin d) (a : Fin (2 ^ d)) :
    σ (eabBasisMove d i a) = eabBasisMove d i (σ a) := by
  have hi := congrArg (fun p : Equiv.Perm (Fin (2 ^ d)) => p a) (h i).eq
  simpa [Equiv.Perm.mul_apply] using hi

private theorem centralizer_propagate
    {d : ℕ} {σ : Equiv.Perm (Fin (2 ^ d))}
    (h : ∀ i, Commute σ (eabBasisMove d i))
    (i : Fin d) (a : Fin (2 ^ d))
    (ha : eabTranslation d (σ 0) a = σ a) :
    eabTranslation d (σ 0) (eabBasisMove d i a) =
      σ (eabBasisMove d i a) := by
  calc
    eabTranslation d (σ 0) (eabBasisMove d i a) =
        eabBasisMove d i (eabTranslation d (σ 0) a) := by
          have hc :=
            eabBasisMove_commute_translation d (σ 0) i
          exact congrArg
            (fun p : Equiv.Perm (Fin (2 ^ d)) => p a) hc.eq
    _ = eabBasisMove d i (σ a) := congrArg (eabBasisMove d i) ha
    _ = σ (eabBasisMove d i a) :=
      (centralizer_apply h i a).symm

private theorem centralizer_le_d2
    (σ : Equiv.Perm (Fin 4))
    (h : ∀ i : Fin 2, Commute σ (eabBasisMove 2 i)) :
    σ ∈ canonicalRegularEAB 2 := by
  refine ⟨σ 0, ?_⟩
  apply Equiv.Perm.ext
  intro x
  have hx0 : eabTranslation 2 (σ 0) 0 = σ 0 :=
    eabXor_zero_left 2 (σ 0)
  have hx1 := centralizer_propagate h (0 : Fin 2) (0 : Fin 4) hx0
  have hx2 := centralizer_propagate h (1 : Fin 2) (0 : Fin 4) hx0
  have hx3 := centralizer_propagate h (0 : Fin 2) (2 : Fin 4) hx2
  fin_cases x
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

private theorem centralizer_le_d3
    (σ : Equiv.Perm (Fin 8))
    (h : ∀ i : Fin 3, Commute σ (eabBasisMove 3 i)) :
    σ ∈ canonicalRegularEAB 3 := by
  refine ⟨σ 0, ?_⟩
  apply Equiv.Perm.ext
  intro x
  have hx0 : eabTranslation 3 (σ 0) 0 = σ 0 :=
    eabXor_zero_left 3 (σ 0)
  have hx1 := centralizer_propagate h (0 : Fin 3) (0 : Fin 8) hx0
  have hx2 := centralizer_propagate h (1 : Fin 3) (0 : Fin 8) hx0
  have hx3 := centralizer_propagate h (0 : Fin 3) (2 : Fin 8) hx2
  have hx4 := centralizer_propagate h (2 : Fin 3) (0 : Fin 8) hx0
  have hx5 := centralizer_propagate h (0 : Fin 3) (4 : Fin 8) hx4
  have hx6 := centralizer_propagate h (1 : Fin 3) (4 : Fin 8) hx4
  have hx7 := centralizer_propagate h (0 : Fin 3) (6 : Fin 8) hx6
  fin_cases x
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hx4
  · exact hx5
  · exact hx6
  · exact hx7

private theorem centralizer_le_d4
    (σ : Equiv.Perm (Fin 16))
    (h : ∀ i : Fin 4, Commute σ (eabBasisMove 4 i)) :
    σ ∈ canonicalRegularEAB 4 := by
  refine ⟨σ 0, ?_⟩
  apply Equiv.Perm.ext
  intro x
  have hx0 : eabTranslation 4 (σ 0) 0 = σ 0 :=
    eabXor_zero_left 4 (σ 0)
  have hx1 := centralizer_propagate h (0 : Fin 4) (0 : Fin 16) hx0
  have hx2 := centralizer_propagate h (1 : Fin 4) (0 : Fin 16) hx0
  have hx3 := centralizer_propagate h (0 : Fin 4) (2 : Fin 16) hx2
  have hx4 := centralizer_propagate h (2 : Fin 4) (0 : Fin 16) hx0
  have hx5 := centralizer_propagate h (0 : Fin 4) (4 : Fin 16) hx4
  have hx6 := centralizer_propagate h (1 : Fin 4) (4 : Fin 16) hx4
  have hx7 := centralizer_propagate h (0 : Fin 4) (6 : Fin 16) hx6
  have hx8 := centralizer_propagate h (3 : Fin 4) (0 : Fin 16) hx0
  have hx9 := centralizer_propagate h (0 : Fin 4) (8 : Fin 16) hx8
  have hx10 := centralizer_propagate h (1 : Fin 4) (8 : Fin 16) hx8
  have hx11 := centralizer_propagate h (0 : Fin 4) (10 : Fin 16) hx10
  have hx12 := centralizer_propagate h (2 : Fin 4) (8 : Fin 16) hx8
  have hx13 := centralizer_propagate h (0 : Fin 4) (12 : Fin 16) hx12
  have hx14 := centralizer_propagate h (1 : Fin 4) (12 : Fin 16) hx12
  have hx15 := centralizer_propagate h (0 : Fin 4) (14 : Fin 16) hx14
  fin_cases x
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hx4
  · exact hx5
  · exact hx6
  · exact hx7
  · exact hx8
  · exact hx9
  · exact hx10
  · exact hx11
  · exact hx12
  · exact hx13
  · exact hx14
  · exact hx15

private def eabMatchingLaneData2 :
    MatchingLaneData 4 2 (canonicalRegularEAB 2) where
  move := eabBasisMove 2
  target := eabLaneTarget 2
  color := eabLaneColor
  n_pos := by decide
  move_no_fixed := eabBasisMove_no_fixed 2
  move_involutive := eabBasisMove_involutive 2
  direction_unique := eab_direction_unique 2
  target_flip := eabLaneTarget_flip 2
  target_card := eabLaneTarget_card 2
  color_injective := eabLaneColor_injective
  color_ne_background := by decide
  color_ne_two := by decide
  move_commute := by
    rintro _ ⟨t, rfl⟩ i
    exact eabBasisMove_commute_translation 2 t i
  target_equivariant := by
    rintro _ ⟨t, rfl⟩
    intro i a
    exact eabLaneTarget_equivariant 2 t a i
  centralizer_le := centralizer_le_d2

private def eabMatchingLaneData3 :
    MatchingLaneData 8 3 (canonicalRegularEAB 3) where
  move := eabBasisMove 3
  target := eabLaneTarget 3
  color := eabLaneColor
  n_pos := by decide
  move_no_fixed := eabBasisMove_no_fixed 3
  move_involutive := eabBasisMove_involutive 3
  direction_unique := eab_direction_unique 3
  target_flip := eabLaneTarget_flip 3
  target_card := eabLaneTarget_card 3
  color_injective := eabLaneColor_injective
  color_ne_background := by decide
  color_ne_two := by decide
  move_commute := by
    rintro _ ⟨t, rfl⟩ i
    exact eabBasisMove_commute_translation 3 t i
  target_equivariant := by
    rintro _ ⟨t, rfl⟩
    intro i a
    exact eabLaneTarget_equivariant 3 t a i
  centralizer_le := centralizer_le_d3

private def eabMatchingLaneData4 :
    MatchingLaneData 16 4 (canonicalRegularEAB 4) where
  move := eabBasisMove 4
  target := eabLaneTarget 4
  color := eabLaneColor
  n_pos := by decide
  move_no_fixed := eabBasisMove_no_fixed 4
  move_involutive := eabBasisMove_involutive 4
  direction_unique := eab_direction_unique 4
  target_flip := eabLaneTarget_flip 4
  target_card := eabLaneTarget_card 4
  color_injective := eabLaneColor_injective
  color_ne_background := by decide
  color_ne_two := by decide
  move_commute := by
    rintro _ ⟨t, rfl⟩ i
    exact eabBasisMove_commute_translation 4 t i
  target_equivariant := by
    rintro _ ⟨t, rfl⟩
    intro i a
    exact eabLaneTarget_equivariant 4 t a i
  centralizer_le := centralizer_le_d4

/-! ## Public degree 4, 8, and 16 maps and endpoints -/

def canonicalC2SqMultiLaneMap : BoolSeq 4 → BoolSeq 4 :=
  MatchingLaneData.matchingLaneMap
    (G := canonicalRegularEAB 2) eabMatchingLaneData2

def canonicalC2CubeMultiLaneMap : BoolSeq 8 → BoolSeq 8 :=
  MatchingLaneData.matchingLaneMap
    (G := canonicalRegularEAB 3) eabMatchingLaneData3

def canonicalC2FourthMultiLaneMap : BoolSeq 16 → BoolSeq 16 :=
  MatchingLaneData.matchingLaneMap
    (G := canonicalRegularEAB 4) eabMatchingLaneData4

theorem canonicalC2SqMultiLaneMap_symmetry_exact :
    Sym canonicalC2SqMultiLaneMap = canonicalRegularEAB 2 :=
  MatchingLaneData.matchingLaneMap_symmetry_exact
    (G := canonicalRegularEAB 2) eabMatchingLaneData2

theorem canonicalC2CubeMultiLaneMap_symmetry_exact :
    Sym canonicalC2CubeMultiLaneMap = canonicalRegularEAB 3 :=
  MatchingLaneData.matchingLaneMap_symmetry_exact
    (G := canonicalRegularEAB 3) eabMatchingLaneData3

theorem canonicalC2FourthMultiLaneMap_symmetry_exact :
    Sym canonicalC2FourthMultiLaneMap = canonicalRegularEAB 4 :=
  MatchingLaneData.matchingLaneMap_symmetry_exact
    (G := canonicalRegularEAB 4) eabMatchingLaneData4

theorem canonicalC2SqMultiLaneMap_fixedPointFree :
    FixedPointFree canonicalC2SqMultiLaneMap :=
  MatchingLaneData.matchingLaneMap_fixedPointFree
    (G := canonicalRegularEAB 2) eabMatchingLaneData2

theorem canonicalC2CubeMultiLaneMap_fixedPointFree :
    FixedPointFree canonicalC2CubeMultiLaneMap :=
  MatchingLaneData.matchingLaneMap_fixedPointFree
    (G := canonicalRegularEAB 3) eabMatchingLaneData3

theorem canonicalC2FourthMultiLaneMap_fixedPointFree :
    FixedPointFree canonicalC2FourthMultiLaneMap :=
  MatchingLaneData.matchingLaneMap_fixedPointFree
    (G := canonicalRegularEAB 4) eabMatchingLaneData4

theorem canonicalC2Sq_FPFRepresentable :
    FPFRepresentable (canonicalRegularEAB 2) :=
  MatchingLaneData.toFPFRepresentable
    (G := canonicalRegularEAB 2) eabMatchingLaneData2

theorem canonicalC2Cube_FPFRepresentable :
    FPFRepresentable (canonicalRegularEAB 3) :=
  MatchingLaneData.toFPFRepresentable
    (G := canonicalRegularEAB 3) eabMatchingLaneData3

theorem canonicalC2Fourth_FPFRepresentable :
    FPFRepresentable (canonicalRegularEAB 4) :=
  MatchingLaneData.toFPFRepresentable
    (G := canonicalRegularEAB 4) eabMatchingLaneData4

end

end PermGroupBoolean.Q2fpf
