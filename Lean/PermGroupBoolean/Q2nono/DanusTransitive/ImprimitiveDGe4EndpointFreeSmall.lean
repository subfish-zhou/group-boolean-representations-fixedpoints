import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Final

/-! # Endpoint-free small-block-count profiles

For two blocks we use one rank in each of two disjoint interior intervals. Thus
no mass is placed at rank `0` or rank `d`, and the resulting `k^2` actual rank
vectors are visibly distinct. Every such vector is moment-nondegenerate. With
the asymmetric choice `k = (d - 4) / 4`, `m = d - 2*k - 4`, the rectangular
bank beats the honest greedy budget for every `d ≥ 40`; the earlier square
family is retained below.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Two actual blocks, at the distinct interior ranks `p,q`. -/
def dGe4TwoInteriorDistribution (d p q : Nat) : Fin (d + 1) → Nat :=
  fun r => if r.1 = p ∨ r.1 = q then 1 else 0

private theorem twoInterior_eq_endpointPair
    {d p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q) :
    dGe4TwoInteriorDistribution d p q =
      dGe4EndpointPairDistribution d 2 1 p q false := by
  funext r
  simp only [dGe4TwoInteriorDistribution, dGe4EndpointPairDistribution,
    Bool.false_eq_true, false_and, ↓reduceIte]
  by_cases hr : r.1 = 0
  · have : r = 0 := Fin.ext hr
    subst r
    change (if 0 = p ∨ 0 = q then 1 else 0) = 0
    split <;> omega
  · simp [hr]

/-- Exact first and second falling moments. -/
theorem moments_dGe4TwoInteriorDistribution
    {d p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankFirstMoment d (dGe4TwoInteriorDistribution d p q) = p + q ∧
    dGe4RankSecondFallingMoment d (dGe4TwoInteriorDistribution d p q) =
      p * (p - 1) + q * (q - 1) := by
  rw [twoInterior_eq_endpointPair hp0 hq0]
  constructor
  · rw [firstMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq]
    norm_num
  · rw [secondMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq]
    norm_num

/-- Exact different-block moment: the two orientations contribute `2*p*q`. -/
theorem differentMoment_dGe4TwoInteriorDistribution
    {d p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankDifferentMoment d (dGe4TwoInteriorDistribution d p q) = 2 * p * q := by
  rw [twoInterior_eq_endpointPair hp0 hq0,
    differentMoment_dGe4EndpointPairDistribution_false (by omega)
      hp0 hq0 hpd hqd hpq]
  norm_num

/-- Sufficient structural separation for nondegeneracy. -/
theorem dGe4TwoInteriorDistribution_nondegenerate
    {d p q : Nat} (hd : 0 < d) (hp : 2 ≤ p) (hq : 2 * p + 2 ≤ q)
    (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorDistribution d p q) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4TwoInteriorDistribution (by omega) (by omega) hpd hqd hpq).2,
    differentMoment_dGe4TwoInteriorDistribution (by omega) (by omega) hpd hqd hpq]
  norm_num
  intro h
  have hle : 2 * p * q ≤ p * (p - 1) + q * (q - 1) := by
    obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le hq
    rw [hQ]
    norm_num
    nlinarith
  have hstrict : (2 * p * q) * (2 * d * (d - 1)) <
      (p * (p - 1) + q * (q - 1)) * (2 * d ^ 2) := by
    have hpqpos : 0 < 2 * p * q :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hden : 2 * d * (d - 1) < 2 * d ^ 2 := by
      obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
      nlinarith
    calc
      (2 * p * q) * (2 * d * (d - 1)) < (2 * p * q) * (2 * d ^ 2) :=
        (Nat.mul_lt_mul_left hpqpos).2 hden
      _ ≤ (p * (p - 1) + q * (q - 1)) * (2 * d ^ 2) := by
        exact Nat.mul_le_mul_right (2 * d ^ 2) hle
  exact (Nat.ne_of_lt hstrict) h.symm

/-- A rectangular bank of endpoint-free rank distributions. -/
def DGe4TwoInteriorIndex (k : Nat) := Fin k × Fin k

noncomputable instance (k : Nat) : Fintype (DGe4TwoInteriorIndex k) :=
  inferInstanceAs (Fintype (Fin k × Fin k))

/-- First rank in `[2,k+1]`, second in `[2k+4,3k+3]`. -/
def dGe4TwoInteriorBankDistribution (d k : Nat)
    (t : DGe4TwoInteriorIndex k) : Fin (d + 1) → Nat :=
  dGe4TwoInteriorDistribution d (t.1.1 + 2) (2 * k + t.2.1 + 4)

@[simp] theorem card_DGe4TwoInteriorIndex (k : Nat) :
    Fintype.card (DGe4TwoInteriorIndex k) = k ^ 2 := by
  change Fintype.card (Fin k × Fin k) = _
  simp [pow_two]

/-- Disjoint intervals make the actual vectors injective. -/
theorem dGe4TwoInteriorBankDistribution_injective
    {d k : Nat} (hk : 0 < k) (hkd : 3 * k + 4 ≤ d) :
    Function.Injective (dGe4TwoInteriorBankDistribution d k) := by
  intro u v h
  have hp := congrFun h (⟨u.1.1 + 2, by omega⟩ : Fin (d + 1))
  have hq := congrFun h (⟨2*k + u.2.1 + 4, by omega⟩ : Fin (d + 1))
  simp only [dGe4TwoInteriorBankDistribution, dGe4TwoInteriorDistribution] at hp hq
  have hfirst : u.1.1 = v.1.1 := by
    simp only [true_or, if_true] at hp
    split at hp <;> omega
  have hsecond : u.2.1 = v.2.1 := by
    simp only [or_true, if_true] at hq
    split at hq <;> omega
  apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Every bank member is moment-nondegenerate. -/
theorem dGe4TwoInteriorBankDistribution_nondegenerate
    {d k : Nat} (hk : 2 ≤ k) (hkd : 3 * k + 4 ≤ d)
    (t : DGe4TwoInteriorIndex k) :
    DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorBankDistribution d k t) := by
  apply dGe4TwoInteriorDistribution_nondegenerate <;> omega

/-- A genuinely rectangular endpoint-free bank.  The first interval has length
`k`, while the second has the independent length `m`. -/
def DGe4TwoInteriorRectIndex (k m : Nat) := Fin k × Fin m

noncomputable instance (k m : Nat) : Fintype (DGe4TwoInteriorRectIndex k m) :=
  inferInstanceAs (Fintype (Fin k × Fin m))

/-- First rank in `[2,k+1]`, second in `[2k+4,2k+m+3]`. -/
def dGe4TwoInteriorRectDistribution (d k m : Nat)
    (t : DGe4TwoInteriorRectIndex k m) : Fin (d + 1) → Nat :=
  dGe4TwoInteriorDistribution d (t.1.1 + 2) (2 * k + t.2.1 + 4)

@[simp] theorem card_DGe4TwoInteriorRectIndex (k m : Nat) :
    Fintype.card (DGe4TwoInteriorRectIndex k m) = k * m := by
  change Fintype.card (Fin k × Fin m) = _
  simp

/-- The two disjoint rank intervals recover both rectangular coordinates. -/
theorem dGe4TwoInteriorRectDistribution_injective
    {d k m : Nat} (hk : 0 < k) (hm : 0 < m) (hkm : 2 * k + m + 4 ≤ d) :
    Function.Injective (dGe4TwoInteriorRectDistribution d k m) := by
  intro u v h
  have hp := congrFun h (⟨u.1.1 + 2, by omega⟩ : Fin (d + 1))
  have hq := congrFun h (⟨2*k + u.2.1 + 4, by omega⟩ : Fin (d + 1))
  simp only [dGe4TwoInteriorRectDistribution, dGe4TwoInteriorDistribution] at hp hq
  have hfirst : u.1.1 = v.1.1 := by
    simp only [true_or, if_true] at hp
    split at hp <;> omega
  have hsecond : u.2.1 = v.2.1 := by
    simp only [or_true, if_true] at hq
    split at hq <;> omega
  apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Structural separation, hence moment nondegeneracy, is uniform over the
whole rectangle. -/
theorem dGe4TwoInteriorRectDistribution_nondegenerate
    {d k m : Nat} (hk : 2 ≤ k) (hkm : 2 * k + m + 4 ≤ d)
    (t : DGe4TwoInteriorRectIndex k m) :
    DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorRectDistribution d k m t) := by
  apply dGe4TwoInteriorDistribution_nondegenerate <;> omega

/-- The asymmetric choice fills the available second interval exactly. -/
theorem two_mul_sub_four_div_four_add_rectWidth_add_four_eq
    {d : Nat} (hd : 8 ≤ d) :
    2 * ((d - 4) / 4) + (d - 2 * ((d - 4) / 4) - 4) + 4 = d := by
  omega

/-- At `d ≥ 40`, the non-square rectangle beats the honest two-block budget. -/
theorem four_mul_d_sub_three_lt_rect_card {d : Nat} (hd : 40 ≤ d) :
    4 * d - 3 < ((d - 4) / 4) * (d - 2 * ((d - 4) / 4) - 4) := by
  let k := (d - 4) / 4
  have hk : 9 ≤ k := by dsimp [k]; omega
  have hdlo : 4 * k + 4 ≤ d := by dsimp [k]; omega
  have hdhi : d ≤ 4 * k + 7 := by dsimp [k]; omega
  let r := d - 4 * k - 4
  have hr : r ≤ 3 := by dsimp [r]; omega
  have hd_eq : d = 4 * k + r + 4 := by dsimp [r]; omega
  have hm_eq : d - 2 * k - 4 = 2 * k + r := by dsimp [r]; omega
  change 4 * d - 3 < k * (d - 2 * k - 4)
  rw [hm_eq, hd_eq]
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hk
  rw [hK]
  have htarget : 4 * (4 * (9 + K) + r + 4) - 3 =
      157 + 16 * K + 4 * r := by omega
  rw [htarget]
  have heq : (9 + K) * (2 * (9 + K) + r) =
      (157 + 16 * K + 4 * r) +
        (2 * K ^ 2 + 20 * K + K * r + 5 * r + 5) := by
    ring
  rw [heq]
  omega

/-- The sharpened division choice satisfies interval fit, including natural
number truncation at the lower endpoint. -/
theorem three_mul_sub_four_div_three_add_four_le {d : Nat} (hd : 4 ≤ d) :
    3 * ((d - 4) / 3) + 4 ≤ d := by omega

/-- The previous interval-fit lemma, retained for downstream users. -/
theorem four_mul_div_five_add_two_le {d : Nat} (hd : 10 ≤ d) :
    4 * (d / 5) + 2 ≤ d := by omega

/-- For all `d ≥ 46`, the sharpened bank strictly beats `4*d-3`. -/
theorem four_mul_d_sub_three_lt_sub_four_div_three_sq {d : Nat} (hd : 46 ≤ d) :
    4 * d - 3 < ((d - 4) / 3) ^ 2 := by
  let k := (d - 4) / 3
  have hk : 14 ≤ k := by dsimp [k]; omega
  have hdk : d ≤ 3 * k + 6 := by dsimp [k]; omega
  have hpoly : 12 * k + 21 < k ^ 2 := by nlinarith
  change 4 * d - 3 < k ^ 2
  omega

/-- The previous, weaker arithmetic bound, retained for downstream users. -/
theorem four_mul_d_sub_three_lt_div_five_sq {d : Nat} (hd : 130 ≤ d) :
    4 * d - 3 < (d / 5) ^ 2 := by
  let k := d / 5
  have hk : 26 ≤ k := by dsimp [k]; omega
  have hdk : d ≤ 5 * k + 4 := by dsimp [k]; omega
  have hpoly : 20 * k + 13 < k ^ 2 := by nlinarith
  change 4 * d - 3 < k ^ 2
  omega

/-- Total block mass is exactly two. -/
private theorem twoInterior_sum_ite_val_eq {d r : Nat} (hr : r < d + 1)
    (f : Fin (d+1) → Nat) :
    (∑ k : Fin (d+1), if k.1 = r then f k else 0) = f ⟨r, hr⟩ := by
  classical
  let a : Fin (d+1) := ⟨r,hr⟩
  have h := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun k => if k.1 = r then f k else 0) a (by simp)
    (fun k _ hne => by
      by_cases hk : k.1 = r
      · exact (hne (Fin.ext hk)).elim
      · simp [hk])
  simpa [a] using h

theorem sum_dGe4TwoInteriorDistribution
    {d p q : Nat} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    ∑ r, dGe4TwoInteriorDistribution d p q r = 2 := by
  classical
  have hp : p < d + 1 := by omega
  have hq : q < d + 1 := by omega
  have hpoint : ∀ r : Fin (d+1), dGe4TwoInteriorDistribution d p q r =
      (if r.1=p then 1 else 0) + (if r.1=q then 1 else 0) := by
    intro r
    simp only [dGe4TwoInteriorDistribution]
    split_ifs <;> simp_all
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [twoInterior_sum_ite_val_eq hp, twoInterior_sum_ite_val_eq hq]

/-- The endpoint-free bank as an actual bounded channel index when there are two
minimal blocks. -/
noncomputable def dGe4TwoInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d k : Nat) (t : DGe4TwoInteriorIndex k) :
    DGe4ProfileIndex G himp d := fun r =>
  ⟨dGe4TwoInteriorBankDistribution d k t r, by
    have hle : dGe4TwoInteriorBankDistribution d k t r ≤ 1 := by
      simp only [dGe4TwoInteriorBankDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4TwoInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d k : Nat) (t : DGe4TwoInteriorIndex k) :
    dGe4ProfileIndexValues G himp d
      (dGe4TwoInteriorProfileIndex G himp hs d k t) =
        dGe4TwoInteriorBankDistribution d k t := rfl

/-- Distinct bank parameters give distinct actual full-rank fibres. -/
theorem dGe4TwoInteriorProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d k : Nat} (hk : 0 < k)
    (hkd : 3*k+4 ≤ d) :
    Function.Injective (dGe4TwoInteriorProfileIndex G himp hs d k) := by
  intro u v h
  apply dGe4TwoInteriorBankDistribution_injective hk hkd
  funext r
  exact congrArg Fin.val (congrFun h r)

/-- Every bank fibre is inhabited by an actual row. -/
theorem indexedDGe4Profile_twoInterior_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    {k : Nat} (hk : 2 ≤ k) (hkd : 3*k+4 ≤ d) (t : DGe4TwoInteriorIndex k) :
    (indexedDGe4Profile G himp d
      (dGe4TwoInteriorProfileIndex G himp hs d k t)).Nonempty := by
  let m := dGe4TwoInteriorBankDistribution d k t
  have hm : ∑ r, m r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

/-- Every row of an endpoint-free two-block profile is moved by a nonidentity
 element of the transitive group. The first bank rank supplies an actual block
 on which the row assumes both Boolean values. -/
theorem indexedDGe4Profile_twoInterior_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    {k : Nat} (hk : 2 ≤ k) (hkd : 3*k+4 ≤ d) (t : DGe4TwoInteriorIndex k) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4TwoInteriorProfileIndex G himp hs d k t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  let p : Fin (d + 1) := ⟨t.1.1 + 2, by omega⟩
  have hp0 : 0 < p.1 := by simp [p]
  have hpd : p.1 < d := by simp [p]; omega
  have hpval : dGe4TwoInteriorBankDistribution d k t p = 1 := by
    simp [dGe4TwoInteriorBankDistribution, dGe4TwoInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    change 0 < dGe4TwoInteriorBankDistribution d k t p
    rw [hpval]
    norm_num
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        apply Set.ext
        intro i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

/-- Moment recognition places every bank fibre stabilizer inside the actual block
system stabilizer. -/
theorem indexedDGe4Profile_twoInterior_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : blockCount G himp = 2) {k : Nat} (hk : 2 ≤ k)
    (hkd : 3*k+4 ≤ d) (t : DGe4TwoInteriorIndex k) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4TwoInteriorProfileIndex G himp hs d k t)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4TwoInteriorBankDistribution d k t
  have hm : ∑ r, m r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact dGe4TwoInteriorBankDistribution_nondegenerate hk hkd t

/-- The rectangular bank as an actual bounded profile index. -/
noncomputable def dGe4TwoInteriorRectProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d k m : Nat)
    (t : DGe4TwoInteriorRectIndex k m) : DGe4ProfileIndex G himp d := fun r =>
  ⟨dGe4TwoInteriorRectDistribution d k m t r, by
    have hle : dGe4TwoInteriorRectDistribution d k m t r ≤ 1 := by
      simp only [dGe4TwoInteriorRectDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4TwoInteriorRectProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d k m : Nat)
    (t : DGe4TwoInteriorRectIndex k m) :
    dGe4ProfileIndexValues G himp d
      (dGe4TwoInteriorRectProfileIndex G himp hs d k m t) =
        dGe4TwoInteriorRectDistribution d k m t := rfl

/-- Distinct rectangle coordinates give distinct actual full-rank fibres. -/
theorem dGe4TwoInteriorRectProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d k m : Nat} (hk : 0 < k) (hm : 0 < m)
    (hkm : 2*k+m+4 ≤ d) :
    Function.Injective (dGe4TwoInteriorRectProfileIndex G himp hs d k m) := by
  intro u v h
  apply dGe4TwoInteriorRectDistribution_injective hk hm hkm
  funext r
  exact congrArg Fin.val (congrFun h r)

/-- Every actual rectangular fibre is inhabited. -/
theorem indexedDGe4Profile_twoInteriorRect_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    {k m : Nat} (hk : 2 ≤ k) (hm : 0 < m) (hkm : 2*k+m+4 ≤ d)
    (t : DGe4TwoInteriorRectIndex k m) :
    (indexedDGe4Profile G himp d
      (dGe4TwoInteriorRectProfileIndex G himp hs d k m t)).Nonempty := by
  let dist := dGe4TwoInteriorRectDistribution d k m t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  let st := dGe4StateOfDistribution G himp hd dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

/-- Every row in an actual rectangular fibre is moved. -/
theorem indexedDGe4Profile_twoInteriorRect_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    {k m : Nat} (hk : 2 ≤ k) (hm : 0 < m) (hkm : 2*k+m+4 ≤ d)
    (t : DGe4TwoInteriorRectIndex k m) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4TwoInteriorRectProfileIndex G himp hs d k m t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  let p : Fin (d + 1) := ⟨t.1.1 + 2, by omega⟩
  have hp0 : 0 < p.1 := by simp [p]
  have hpd : p.1 < d := by simp [p]; omega
  have hpval : dGe4TwoInteriorRectDistribution d k m t p = 1 := by
    simp [dGe4TwoInteriorRectDistribution, dGe4TwoInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    change 0 < dGe4TwoInteriorRectDistribution d k m t p
    rw [hpval]
    norm_num
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        apply Set.ext
        intro i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

/-- Moment recognition puts each rectangular fibre stabilizer in the block
system stabilizer. -/
theorem indexedDGe4Profile_twoInteriorRect_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : blockCount G himp = 2) {k m : Nat} (hk : 2 ≤ k) (hm : 0 < m)
    (hkm : 2*k+m+4 ≤ d) (t : DGe4TwoInteriorRectIndex k m) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4TwoInteriorRectProfileIndex G himp hs d k m t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4TwoInteriorRectDistribution d k m t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 dist (dGe4StateOfDistribution G himp hd dist hdist)
  rw [hs]
  exact dGe4TwoInteriorRectDistribution_nondegenerate hk hkm t

/-! ## The complete separated interior-pair family -/

/-- All pairs `p,q` with `2 ≤ p`, `q < d`, and `2*p+2 ≤ q`, coordinatized by
`p = i+2` and `q = 2*i+6+j`. -/
def DGe4TwoInteriorAllIndex (d : Nat) :=
  (i : Fin ((d-4)/2)) × Fin (d-(2*i.1+6))

noncomputable instance (d : Nat) : Fintype (DGe4TwoInteriorAllIndex d) :=
  inferInstanceAs (Fintype ((i : Fin ((d-4)/2)) × Fin (d-(2*i.1+6))))

/-- The actual rank distribution attached to a separated interior pair. -/
def dGe4TwoInteriorAllDistribution (d : Nat) (t : DGe4TwoInteriorAllIndex d) :
    Fin (d+1) → Nat :=
  dGe4TwoInteriorDistribution d (t.1.1+2) (2*t.1.1+6+t.2.1)

/-- The dependent triangle has the expected quadratic cardinality. -/
@[simp] theorem card_DGe4TwoInteriorAllIndex {d : Nat} (hd : 25 ≤ d) :
    Fintype.card (DGe4TwoInteriorAllIndex d) =
      ((d-4)/2) * (d-((d-4)/2)-5) := by
  unfold DGe4TwoInteriorAllIndex
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  let k := (d-4)/2
  have hk : 10 ≤ k := by dsimp [k]; omega
  have hkd : 2*k+4 ≤ d := by dsimp [k]; omega
  have hsum : ∀ K, 2*K+4 ≤ d →
      (∑ i : Fin K, (d-(2*i.1+6))) = K*(d-K-5) := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hK
      have hA : d - K - 5 = K + 1 + D := by omega
      have hB : d - (2 * K + 6) = D := by omega
      have hC : d - (K + 1) - 5 = K + D := by omega
      rw [hA, hB, hC]
      ring
  exact hsum k hkd

/-- At the sharp endpoint there are `100` profiles versus budget `97`; the
quadratic margin then increases in both parity classes. -/
theorem four_mul_d_sub_three_lt_all_card {d : Nat} (hd : 25 ≤ d) :
    4*d-3 < Fintype.card (DGe4TwoInteriorAllIndex d) := by
  rw [card_DGe4TwoInteriorAllIndex hd]
  let k := (d-4)/2
  have hk : 10 ≤ k := by dsimp [k]; omega
  have hdlo : 2*k+4 ≤ d := by dsimp [k]; omega
  have hdhi : d ≤ 2*k+5 := by dsimp [k]; omega
  change 4*d-3 < k*(d-k-5)
  have hd_cases : d = 2*k+4 ∨ d = 2*k+5 := by omega
  rcases hd_cases with hcase | hcase
  · have hk11 : 11 ≤ k := by omega
    rw [hcase]
    have hm : 2*k+4-k-5 = k-1 := by omega
    rw [hm]
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hk11
    rw [hK]
    norm_num
    have htarget : 4*(2*(11+K)+4)-3 = 101+8*K := by omega
    rw [htarget]
    nlinarith
  · rw [hcase]
    have hm : 2*k+5-k-5 = k := by omega
    rw [hm]
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hk
    rw [hK]
    norm_num
    have htarget : 4*(2*(10+K)+5)-3 = 97+8*K := by omega
    rw [htarget]
    nlinarith

/-- Full-rank vectors determine their separated pair. -/
theorem dGe4TwoInteriorAllDistribution_injective {d : Nat} (hd : 25 ≤ d) :
    Function.Injective (dGe4TwoInteriorAllDistribution d) := by
  rintro ⟨ui, uj⟩ ⟨vi, vj⟩ h
  have hp := congrFun h (⟨ui.1+2, by omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨2*ui.1+6+uj.1, by omega⟩ : Fin (d+1))
  simp only [dGe4TwoInteriorAllDistribution, dGe4TwoInteriorDistribution] at hp hq
  have hp' : ui.1+2 = vi.1+2 ∨ ui.1+2 = 2*vi.1+6+vj.1 := by
    by_contra hn
    push_neg at hn
    simp [hn] at hp
    omega
  have hq' : 2*ui.1+6+uj.1 = vi.1+2 ∨
      2*ui.1+6+uj.1 = 2*vi.1+6+vj.1 := by
    by_contra hn
    push_neg at hn
    simp [hn] at hq
  have hult : ui.1+2 < 2*ui.1+6+uj.1 := by omega
  have hvlt : vi.1+2 < 2*vi.1+6+vj.1 := by omega
  have hfirst : ui.1 = vi.1 := by
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> omega
  have hfst : ui = vi := Fin.ext hfirst
  subst vi
  have hsecond : uj.1 = vj.1 := by omega
  have hsnd : uj = vj := Fin.ext hsecond
  subst vj
  rfl

/-- Every member of the complete family is structurally nondegenerate. -/
theorem dGe4TwoInteriorAllDistribution_nondegenerate {d : Nat} (hd : 25 ≤ d)
    (t : DGe4TwoInteriorAllIndex d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorAllDistribution d t) := by
  apply dGe4TwoInteriorDistribution_nondegenerate <;> omega

/-- Complete separated-pair family as actual bounded profile indices. -/
noncomputable def dGe4TwoInteriorAllProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) (t : DGe4TwoInteriorAllIndex d) :
    DGe4ProfileIndex G himp d := fun r =>
  ⟨dGe4TwoInteriorAllDistribution d t r, by
    have hle : dGe4TwoInteriorAllDistribution d t r ≤ 1 := by
      simp only [dGe4TwoInteriorAllDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4TwoInteriorAllProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) (t : DGe4TwoInteriorAllIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4TwoInteriorAllProfileIndex G himp hs d t) =
        dGe4TwoInteriorAllDistribution d t := rfl

/-- Distinct separated pairs give distinct actual profiles. -/
theorem dGe4TwoInteriorAllProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d : Nat} (hd : 25 ≤ d) :
    Function.Injective (dGe4TwoInteriorAllProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4TwoInteriorAllDistribution_injective hd
  funext r
  exact congrArg Fin.val (congrFun h r)

/-- Every complete-family fibre is inhabited by an actual row. -/
theorem indexedDGe4Profile_twoInteriorAll_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (t : DGe4TwoInteriorAllIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4TwoInteriorAllProfileIndex G himp hs d t)).Nonempty := by
  let dist := dGe4TwoInteriorAllDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  let st := dGe4StateOfDistribution G himp hdblock dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hdblock st,
    decodeDGe4RankDistribution_mem G himp hdblock st⟩

/-- Every row in a complete-family fibre is moved by a nonidentity group
element. -/
theorem indexedDGe4Profile_twoInteriorAll_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (t : DGe4TwoInteriorAllIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4TwoInteriorAllProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  let p : Fin (d+1) := ⟨t.1.1+2, by omega⟩
  have hp0 : 0 < p.1 := by simp [p]
  have hpd : p.1 < d := by simp [p]; omega
  have hpval : dGe4TwoInteriorAllDistribution d t p = 1 := by
    simp [dGe4TwoInteriorAllDistribution, dGe4TwoInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    change 0 < dGe4TwoInteriorAllDistribution d t p
    rw [hpval]
    norm_num
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hdblock C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        apply Set.ext
        intro i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

/-- Moment recognition puts each complete-family fibre stabilizer inside the
block-system stabilizer. -/
theorem indexedDGe4Profile_twoInteriorAll_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (t : DGe4TwoInteriorAllIndex d) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4TwoInteriorAllProfileIndex G himp hs d t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4TwoInteriorAllDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    apply sum_dGe4TwoInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hdblock (by omega) dist (dGe4StateOfDistribution G himp hdblock dist hdist)
  rw [hs]
  exact dGe4TwoInteriorAllDistribution_nondegenerate hd t

/-- Any honest greedy family omits an inhabited, recognizable endpoint-free
actual profile throughout the explicit large-`d` range. -/
theorem exists_twoInteriorProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd46 : 46 ≤ d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    ∃ t : DGe4TwoInteriorIndex ((d-4)/3),
      dGe4TwoInteriorProfileIndex G himp hs d ((d-4)/3) t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4TwoInteriorProfileIndex G himp hs d ((d-4)/3) t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4TwoInteriorProfileIndex G himp hs d ((d-4)/3) t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hk : 2 ≤ (d-4)/3 := by omega
  have hkd : 3*((d-4)/3)+4 ≤ d :=
    three_mul_sub_four_div_three_add_four_le (by omega)
  have hbudget : S.card < ((d-4)/3)^2 := by
    rw [hs] at hS
    have heq : 2*d*2 = 4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (four_mul_d_sub_three_lt_sub_four_div_three_sq hd46)
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorIndex ((d-4)/3),
      dGe4TwoInteriorProfileIndex G himp hs d ((d-4)/3) t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorIndex ((d-4)/3) → S := fun t =>
      ⟨dGe4TwoInteriorProfileIndex G himp hs d ((d-4)/3) t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorProfileIndex_injective G himp hs (by omega) hkd
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe, card_DGe4TwoInteriorIndex] at hc
    omega
  exact ⟨t, ht, indexedDGe4Profile_twoInterior_nonempty G himp hd hs hk hkd t,
    indexedDGe4Profile_twoInterior_stabilizer_le G himp hd (by omega) hs hk hkd t⟩

/-- The larger asymmetric rectangle guarantees omission already at `d = 40`. -/
theorem exists_twoInteriorRectProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd40 : 40 ≤ d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    let k := (d-4)/4
    let m := d-2*k-4
    ∃ t : DGe4TwoInteriorRectIndex k m,
      dGe4TwoInteriorRectProfileIndex G himp hs d k m t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4TwoInteriorRectProfileIndex G himp hs d k m t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4TwoInteriorRectProfileIndex G himp hs d k m t)) ≤
        blockSystemStabilizer G himp := by
  classical
  dsimp only
  let k := (d-4)/4
  let m := d-2*k-4
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hm : 0 < m := by dsimp [m, k]; omega
  have hkm : 2*k+m+4 ≤ d := by
    dsimp [m, k]
    rw [two_mul_sub_four_div_four_add_rectWidth_add_four_eq (by omega)]
  have hbudget : S.card < k*m := by
    rw [hs] at hS
    have heq : 2*d*2 = 4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (by
      dsimp [k, m]
      exact four_mul_d_sub_three_lt_rect_card hd40)
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorRectIndex k m,
      dGe4TwoInteriorRectProfileIndex G himp hs d k m t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorRectIndex k m → S := fun t =>
      ⟨dGe4TwoInteriorRectProfileIndex G himp hs d k m t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorRectProfileIndex_injective G himp hs (by omega) (by omega) hkm
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe, card_DGe4TwoInteriorRectIndex] at hc
    omega
  exact ⟨t, ht,
    indexedDGe4Profile_twoInteriorRect_nonempty G himp hd hs hk hm hkm t,
    indexedDGe4Profile_twoInteriorRect_stabilizer_le
      G himp hd (by omega) hs hk hm hkm t⟩

/-- The complete separated-pair family guarantees omission at the sharp
threshold `d = 25`. -/
theorem exists_twoInteriorAllProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    ∃ t : DGe4TwoInteriorAllIndex d,
      dGe4TwoInteriorAllProfileIndex G himp hs d t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4TwoInteriorAllProfileIndex G himp hs d t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4TwoInteriorAllProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4TwoInteriorAllIndex d) := by
    rw [hs] at hS
    have heq : 2*d*2 = 4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (four_mul_d_sub_three_lt_all_card hd)
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorAllIndex d,
      dGe4TwoInteriorAllProfileIndex G himp hs d t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorAllIndex d → S := fun t =>
      ⟨dGe4TwoInteriorAllProfileIndex G himp hs d t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorAllProfileIndex_injective G himp hs hd
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t, ht, indexedDGe4Profile_twoInteriorAll_nonempty
    G himp hdblock hs hd t,
    indexedDGe4Profile_twoInteriorAll_stabilizer_le G himp hdblock hs hd t⟩

/-- Greedy channel selection and the endpoint-free omitted profile are wired to
actual identity insertion (not merely to arithmetic profile counting). -/
theorem exists_selected_channels_and_twoInterior_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd40 : 40 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base u)) → τ ∈ G) ∧
      let k := (d-4)/4
      let m := d-2*k-4
      ∃ t : DGe4TwoInteriorRectIndex k m,
        dGe4TwoInteriorRectProfileIndex G himp hs d k m t ∉ S ∧
        let u := dGe4TwoInteriorRectProfileIndex G himp hs d k m t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧
        (∀ x, q x = x ↔ x ∈ indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u) ≤
          blockSystemStabilizer G himp := by
  have hd4 : 4 ≤ d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_twoInteriorRectProfileIndex_not_mem G himp hd hs hd40 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ ∈ Sym base by simpa [hexact] using hσ) x
  let k := (d-4)/4
  let m := d-2*k-4
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hm : 0 < m := by dsimp [m, k]; omega
  have hkm : 2*k+m+4 ≤ d := by
    dsimp [m, k]
    rw [two_mul_sub_four_div_four_add_rectWidth_add_four_eq (by omega)]
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_twoInteriorRect_every_row_moved
      G himp hd hs hk hm hkm t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- The complete family wired through greedy selection and actual identity
insertion at `d ≥ 25`. -/
theorem exists_selected_channels_and_twoInteriorAll_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base u)) → τ ∈ G) ∧
      ∃ t : DGe4TwoInteriorAllIndex d,
        dGe4TwoInteriorAllProfileIndex G himp hs d t ∉ S ∧
        let u := dGe4TwoInteriorAllProfileIndex G himp hs d t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧
        (∀ x, q x = x ↔ x ∈ indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u) ≤
          blockSystemStabilizer G himp := by
  have hd4 : 4 ≤ d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdblock hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_twoInteriorAllProfileIndex_not_mem G himp hdblock hs hd S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ ∈ Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_twoInteriorAll_every_row_moved
      G himp hdblock hs hd t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF-base no-no assembly for the endpoint-free two-block family. -/
theorem imprimitive_dGe4_twoBlocks_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd40 : 40 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  obtain ⟨S, _hScard, hrecover, t, htS, hqG, hfix, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_twoInterior_identityInsertion
      HB G himp hd hs hd40 base hexact hfpf
  let k := (d-4)/4
  let m := d-2*k-4
  let u := dGe4TwoInteriorRectProfileIndex G himp hs d k m t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u, k, m, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := htNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

/-- Exact-FPF actual no-no assembly from all separated interior pairs, valid at
the sharp threshold `d ≥ 25`. -/
theorem imprimitive_dGe4_twoBlocks_allPairs_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  obtain ⟨S, _hScard, hrecover, t, htS, hqG, hfix, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_twoInteriorAll_identityInsertion
      HB G himp hdblock hs hd base hexact hfpf
  let u := dGe4TwoInteriorAllProfileIndex G himp hs d t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := htNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

/-- Representable wrapper for the endpoint-free two-block family, using the Q2
 dichotomy to obtain an exact FPF base or an already completed no-no witness. -/
theorem imprimitive_dGe4_twoBlocks_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd40 : 40 ≤ d) (_hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_dGe4_twoBlocks_noNo_of_exact_fpf_base
      HB G himp hd hs hd40 base hexact hfpf
  · exact hNoNo

/-- Representable actual no-no theorem for two-block imprimitive groups with
minimal-block size `d ≥ 25`. -/
theorem imprimitive_dGe4_twoBlocks_allPairs_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 25 ≤ d) (_hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_dGe4_twoBlocks_allPairs_noNo_of_exact_fpf_base
      HB G himp hdblock hs hd base hexact hfpf
  · exact hNoNo

/-! ## A low-threshold union of three endpoint-free regions -/

/-- Besides the far region `q ≥ 2*p+1`, we retain the first two diagonals.
These regions are disjoint (the gap-two diagonal starts at `p=2`). -/
def DGe4TwoInteriorLowIndex (d : Nat) :=
  ((i : Fin ((d-1)/2)) × Fin (d-(2*i.1+3))) ⊕
    (Fin (d-2) ⊕ Fin (d-5))

noncomputable instance (d : Nat) : Fintype (DGe4TwoInteriorLowIndex d) :=
  inferInstanceAs (Fintype
    ((((i : Fin ((d-1)/2)) × Fin (d-(2*i.1+3)))) ⊕
      (Fin (d-2) ⊕ Fin (d-5))))

/-- The ordered pair of interior ranks encoded by the low-threshold bank. -/
def dGe4TwoInteriorLowRanks (d : Nat) : DGe4TwoInteriorLowIndex d → Nat × Nat
  | Sum.inl t => (t.1.1+1, 2*t.1.1+3+t.2.1)
  | Sum.inr (Sum.inl i) => (i.1+1, i.1+2)
  | Sum.inr (Sum.inr i) => (i.1+2, i.1+4)

/-- Actual full-rank vector associated to the three-region bank. -/
def dGe4TwoInteriorLowDistribution (d : Nat) (t : DGe4TwoInteriorLowIndex d) :
    Fin (d+1) → Nat :=
  dGe4TwoInteriorDistribution d (dGe4TwoInteriorLowRanks d t).1
    (dGe4TwoInteriorLowRanks d t).2

/-- The far triangle has a closed cardinality, so the whole union has a
transparent polynomial-size count. -/
theorem card_DGe4TwoInteriorLowIndex {d : Nat} (hd : 10 ≤ d) :
    Fintype.card (DGe4TwoInteriorLowIndex d) =
      ((d-1)/2) * (d-(d-1)/2-2) + (d-2) + (d-5) := by
  unfold DGe4TwoInteriorLowIndex
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  let k := (d-1)/2
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hkd : 2*k+1 ≤ d := by dsimp [k]; omega
  have hsum : ∀ K, 2*K+1 ≤ d →
      (∑ i : Fin K, (d-(2*i.1+3))) = K*(d-K-2) := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hK
      have hA : d-K-2 = K+1+D := by omega
      have hB : d-(2*K+3) = D := by omega
      have hC : d-(K+1)-2 = K+D := by omega
      rw [hA, hB, hC]
      ring
  rw [hsum k hkd]
  dsimp [k]
  omega

/-- Already at `d=15` the union has `65` members against budget `57`; the
margin grows in both parity classes. -/
theorem four_mul_d_sub_three_lt_low_card {d : Nat} (hd : 15 ≤ d) :
    4*d-3 < Fintype.card (DGe4TwoInteriorLowIndex d) := by
  rw [card_DGe4TwoInteriorLowIndex (by omega)]
  let k := (d-1)/2
  have hk : 7 ≤ k := by dsimp [k]; omega
  have hdlo : 2*k+1 ≤ d := by dsimp [k]; omega
  have hdhi : d ≤ 2*k+2 := by dsimp [k]; omega
  change 4*d-3 < k*(d-k-2)+(d-2)+(d-5)
  rcases (show d=2*k+1 ∨ d=2*k+2 by omega) with hcase | hcase
  · rw [hcase]
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hk
    rw [hK]
    have h1 : 2*(7+K)+1-(7+K)-2=6+K := by omega
    have h2 : 2*(7+K)+1-2=13+2*K := by omega
    have h3 : 2*(7+K)+1-5=10+2*K := by omega
    have h4 : 4*(2*(7+K)+1)-3=57+8*K := by omega
    rw [h1, h2, h3, h4]
    nlinarith
  · rw [hcase]
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hk
    rw [hK]
    have h1 : 2*(7+K)+2-(7+K)-2=7+K := by omega
    have h2 : 2*(7+K)+2-2=14+2*K := by omega
    have h3 : 2*(7+K)+2-5=11+2*K := by omega
    have h4 : 4*(2*(7+K)+2)-3=61+8*K := by omega
    rw [h1, h2, h3, h4]
    nlinarith

/-- An unordered two-point indicator recovers its ordered support. -/
private theorem dGe4TwoInteriorDistribution_injective_of_lt
    {d p q p' q' : Nat} (hp0 : 0 < p) (hpq : p < q) (hqd : q < d)
    (hp'0 : 0 < p') (hp'q' : p' < q') (hq'd : q' < d)
    (h : dGe4TwoInteriorDistribution d p q =
      dGe4TwoInteriorDistribution d p' q') : p=p' ∧ q=q' := by
  have hp := congrFun h (⟨p, by omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨q, by omega⟩ : Fin (d+1))
  simp only [dGe4TwoInteriorDistribution] at hp hq
  have hp' : p=p' ∨ p=q' := by
    by_contra hn
    push_neg at hn
    simp [hn] at hp
  have hq' : q=p' ∨ q=q' := by
    by_contra hn
    push_neg at hn
    simp [hn] at hq
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;> omega

/-- The gap distinguishes the adjacent diagonal; the far inequality separates
its only gap-two point `(1,3)` from the second diagonal. -/
theorem dGe4TwoInteriorLowRanks_injective {d : Nat} (hd : 10 ≤ d) :
    Function.Injective (dGe4TwoInteriorLowRanks d) := by
  intro u v h
  rcases u with u | (u | u) <;> rcases v with v | (v | v)
  · rcases u with ⟨ui, uj⟩
    rcases v with ⟨vi, vj⟩
    simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    rcases h with ⟨h1,h2⟩
    have hi : ui.1 = vi.1 := by omega
    have hfst : ui = vi := Fin.ext hi
    subst vi
    apply congrArg Sum.inl
    congr 1
    apply Fin.ext
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    rcases h with ⟨h1,h2⟩
    exact congrArg (fun z => Sum.inr (Sum.inl z)) (Fin.ext (by omega))
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    omega
  · simp only [dGe4TwoInteriorLowRanks, Prod.mk.injEq] at h
    rcases h with ⟨h1,h2⟩
    exact congrArg (fun z => Sum.inr (Sum.inr z)) (Fin.ext (by omega))

/-- Full-rank vectors determine their member of the union. -/
theorem dGe4TwoInteriorLowDistribution_injective {d : Nat} (hd : 10 ≤ d) :
    Function.Injective (dGe4TwoInteriorLowDistribution d) := by
  intro u v h
  apply dGe4TwoInteriorLowRanks_injective hd
  apply Prod.ext
  · exact (dGe4TwoInteriorDistribution_injective_of_lt
      (d:=d) (p:=(dGe4TwoInteriorLowRanks d u).1)
      (q:=(dGe4TwoInteriorLowRanks d u).2)
      (p':=(dGe4TwoInteriorLowRanks d v).1)
      (q':=(dGe4TwoInteriorLowRanks d v).2) (by rcases u with u | (u | u) <;>
        simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases u with u | (u | u) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases u with u | (u | u) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega) h).1
  · exact (dGe4TwoInteriorDistribution_injective_of_lt
      (d:=d) (p:=(dGe4TwoInteriorLowRanks d u).1)
      (q:=(dGe4TwoInteriorLowRanks d u).2)
      (p':=(dGe4TwoInteriorLowRanks d v).1)
      (q':=(dGe4TwoInteriorLowRanks d v).2) (by rcases u with u | (u | u) <;>
        simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases u with u | (u | u) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases u with u | (u | u) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega)
      (by rcases v with v | (v | v) <;> simp [dGe4TwoInteriorLowRanks] <;> omega) h).2

/-- The far region is nondegenerate already at the exact boundary
`q = 2*p+1`. -/
theorem dGe4TwoInteriorDistribution_nondegenerate_far
    {d p q : Nat} (hd : 0 < d) (hp : 1 ≤ p) (hq : 2*p+1 ≤ q)
    (hqd : q < d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorDistribution d p q) := by
  have hpq : p ≠ q := by omega
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4TwoInteriorDistribution (by omega) (by omega) (by omega) hqd hpq).2,
    differentMoment_dGe4TwoInteriorDistribution (by omega) (by omega) (by omega) hqd hpq]
  norm_num
  intro h
  have hle : 2*p*q ≤ p*(p-1)+q*(q-1) := by
    obtain ⟨P,rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨Q,hQ⟩ := Nat.exists_eq_add_of_le hq
    rw [hQ]
    norm_num
    nlinarith
  have hden : 2*d*(d-1) < 2*d^2 := by
    obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
    nlinarith
  have hpos : 0 < 2*p*q :=
    Nat.mul_pos (Nat.mul_pos (by omega) hp) (by omega)
  have := calc
    (2*p*q)*(2*d*(d-1)) < (2*p*q)*(2*d^2) :=
      (Nat.mul_lt_mul_left hpos).2 hden
    _ ≤ (p*(p-1)+q*(q-1))*(2*d^2) := Nat.mul_le_mul_right _ hle
  exact (Nat.ne_of_lt this) h.symm

/-- Adjacent interior ranks lie strictly on the other side of the moment
collision equation. -/
theorem dGe4TwoInteriorDistribution_nondegenerate_adjacent
    {d p : Nat} (hp : 0 < p) (hpd : p+1 < d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorDistribution d p (p+1)) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4TwoInteriorDistribution hp (by omega) (by omega) hpd (by omega)).2,
    differentMoment_dGe4TwoInteriorDistribution hp (by omega) (by omega) hpd (by omega)]
  norm_num
  have hlt :
      (p*(p-1)+(p+1)*p)*(2*d^2) <
        2*p*(p+1)*(2*d*(d-1)) := by
    have heq : 2*p*(p+1)*(2*d*(d-1)) =
        (p*(p-1)+(p+1)*p)*(2*d^2) + 4*d*p*(d-p-1) := by
      rw [show d-p-1=d-(p+1) by omega]
      apply Nat.cast_injective (R := Int)
      push_cast [Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : p+1 ≤ d)]
      ring
    rw [heq]
    have : 0 < 4*d*p*(d-p-1) := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp) (by omega)
    omega
  exact Nat.ne_of_lt hlt

/-- The gap-two diagonal is also strictly below the collision equation when
`p ≤ d-4`; `d≥10` leaves a uniform positive margin. -/
theorem dGe4TwoInteriorDistribution_nondegenerate_gapTwo
    {d p : Nat} (hd : 10 ≤ d) (hp : 2 ≤ p) (hpd : p+4 ≤ d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorDistribution d p (p+2)) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4TwoInteriorDistribution (by omega) (by omega) (by omega) (by omega)
      (by omega)).2,
    differentMoment_dGe4TwoInteriorDistribution (by omega) (by omega) (by omega)
      (by omega) (by omega)]
  norm_num
  have hdelta : 0 < d*(p-1)-p*(p+2) := by
    have hmul : (p+4)*(p-1) ≤ d*(p-1) :=
      Nat.mul_le_mul_right (p-1) hpd
    by_cases hsmall : p ≤ 4
    · obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
      norm_num at hsmall hmul ⊢
      nlinarith
    · have hstrict : p*(p+2) < (p+4)*(p-1) := by
        obtain ⟨P,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ p by omega)
        norm_num
        nlinarith
      omega
  have hlt :
      (p*(p-1)+(p+2)*(p+1))*(2*d^2) <
        2*p*(p+2)*(2*d*(d-1)) := by
    have heq : 2*p*(p+2)*(2*d*(d-1)) =
        (p*(p-1)+(p+2)*(p+1))*(2*d^2) +
          4*d*(d*(p-1)-p*(p+2)) := by
      apply Nat.cast_injective (R := Int)
      push_cast [Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_sub (by omega : p*(p+2) ≤ d*(p-1))]
      ring
    rw [heq]
    have : 0 < 4*d*(d*(p-1)-p*(p+2)) := by positivity
    omega
  exact Nat.ne_of_lt hlt

/-- Every member of the three-region bank is moment-nondegenerate. -/
theorem dGe4TwoInteriorLowDistribution_nondegenerate {d : Nat} (hd : 10 ≤ d)
    (t : DGe4TwoInteriorLowIndex d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorLowDistribution d t) := by
  rcases t with t | (t | t)
  · change DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorDistribution d (t.1.1+1) (2*t.1.1+3+t.2.1))
    apply dGe4TwoInteriorDistribution_nondegenerate_far <;> omega
  · change DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorDistribution d (t.1+1) (t.1+2))
    apply dGe4TwoInteriorDistribution_nondegenerate_adjacent <;> omega
  · change DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorDistribution d (t.1+2) (t.1+4))
    apply dGe4TwoInteriorDistribution_nondegenerate_gapTwo hd <;> omega

end BooleanQ2.DanusTransitive
