import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EndpointFreeSmall

/-! # Endpoint-free actual profiles for three minimal blocks

For `blockCount = 3` we put one actual block at each of three distinct interior
ranks.  Two short rank intervals are followed by a strongly separated third
interval.  The separation proves recognition by a strict moment inequality,
without a uniform-cutoff assumption.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Three actual blocks, one at each of three ranks. -/
def dGe4ThreeInteriorDistribution (d p q r : Nat) : Fin (d + 1) → Nat :=
  fun j => if j.1 = p ∨ j.1 = q ∨ j.1 = r then 1 else 0

private theorem three_sum_ite_val_eq {d a : Nat} (ha : a < d + 1)
    (f : Fin (d+1) → Nat) :
    (∑ j : Fin (d+1), if j.1 = a then f j else 0) = f ⟨a, ha⟩ := by
  classical
  let x : Fin (d+1) := ⟨a,ha⟩
  have h := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun j => if j.1 = a then f j else 0) x (by simp)
    (fun j _ hne => by
      by_cases hj : j.1 = a
      · exact (hne (Fin.ext hj)).elim
      · simp [hj])
  simpa [x] using h

private theorem threeInterior_pointwise
    {d p q r : Nat} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (j : Fin (d+1)) :
    dGe4ThreeInteriorDistribution d p q r j =
      (if j.1=p then 1 else 0) + (if j.1=q then 1 else 0) +
        (if j.1=r then 1 else 0) := by
  simp only [dGe4ThreeInteriorDistribution]
  split_ifs <;> simp_all

/-- The distribution has total mass three. -/
theorem sum_dGe4ThreeInteriorDistribution
    {d p q r : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∑ j, dGe4ThreeInteriorDistribution d p q r j = 3 := by
  classical
  simp_rw [threeInterior_pointwise hpq hpr hqr, Finset.sum_add_distrib]
  rw [three_sum_ite_val_eq (by omega : p < d+1),
    three_sum_ite_val_eq (by omega : q < d+1),
    three_sum_ite_val_eq (by omega : r < d+1)]

/-- Exact first and second falling moments of the three-rank family. -/
theorem moments_dGe4ThreeInteriorDistribution
    {d p q r : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    dGe4RankFirstMoment d (dGe4ThreeInteriorDistribution d p q r) = p+q+r ∧
    dGe4RankSecondFallingMoment d (dGe4ThreeInteriorDistribution d p q r) =
      p*(p-1)+q*(q-1)+r*(r-1) := by
  classical
  constructor
  · unfold dGe4RankFirstMoment
    simp_rw [threeInterior_pointwise hpq hpr hqr, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [three_sum_ite_val_eq (by omega : p < d+1),
      three_sum_ite_val_eq (by omega : q < d+1),
      three_sum_ite_val_eq (by omega : r < d+1)]
  · unfold dGe4RankSecondFallingMoment
    simp_rw [threeInterior_pointwise hpq hpr hqr, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [three_sum_ite_val_eq (by omega : p < d+1),
      three_sum_ite_val_eq (by omega : q < d+1),
      three_sum_ite_val_eq (by omega : r < d+1)]

/-- Exact ordered different-block moment. -/
theorem differentMoment_dGe4ThreeInteriorDistribution
    {d p q r : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    dGe4RankDifferentMoment d (dGe4ThreeInteriorDistribution d p q r) =
      2*(p*q+p*r+q*r) := by
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4ThreeInteriorDistribution hpd hqd hrd hpq hpr hqr).1,
    (moments_dGe4ThreeInteriorDistribution hpd hqd hrd hpq hpr hqr).2]
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q*(q-1)+q=q*q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hr : r*(r-1)+r=r*r := by cases r <;> simp [Nat.succ_mul] <;> ring
  have hle : p*(p-1)+q*(q-1)+r*(r-1)+(p+q+r) ≤ (p+q+r)*(p+q+r) := by
    nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

/-- Strong separation of the third rank makes the same-block moment at least the
different-block moment. -/
theorem threeInterior_different_le_second
    {p q r : Nat} (hr : 2*(p+q)+2 ≤ r) :
    2*(p*q+p*r+q*r) ≤ p*(p-1)+q*(q-1)+r*(r-1) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q*(q-1)+q=q*q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hz : (2*(p+q)+2+R)*((2*(p+q)+2+R)-1)+(2*(p+q)+2+R) =
      (2*(p+q)+2+R)^2 := by
    generalize 2*(p+q)+2+R=z
    cases z <;> simp [Nat.succ_mul, pow_two] <;> ring
  have hpq_sq : 2*p*q ≤ p^2+q^2 := by
    nlinarith [sq_nonneg ((p:ℤ)-(q:ℤ))]
  nlinarith [Nat.zero_le (p*R), Nat.zero_le (q*R), Nat.zero_le (R^2)]

/-- Sharp one-sided criterion for three ordered interior ranks.  Once
`p < q < p+q+1 ≤ r`, the same-block falling moment already dominates the
*half* different-block moment. -/
theorem threeInterior_pairSum_le_second
    {p q r : Nat} (hpq : p < q) (hr : p+q+1 ≤ r) :
    p*q+p*r+q*r ≤ p*(p-1)+q*(q-1)+r*(r-1) := by
  obtain ⟨Q, hq⟩ := Nat.exists_eq_add_of_le (show p+1≤q by omega)
  obtain ⟨R, hr'⟩ := Nat.exists_eq_add_of_le hr
  subst q
  subst r
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq0 : (p+1+Q)*((p+1+Q)-1)+(p+1+Q)=(p+1+Q)^2 := by
    generalize p+1+Q=z
    cases z <;> simp [Nat.succ_mul, pow_two] <;> ring
  have hr0 : (p+(p+1+Q)+1+R)*((p+(p+1+Q)+1+R)-1)+
      (p+(p+1+Q)+1+R)=(p+(p+1+Q)+1+R)^2 := by
    generalize p+(p+1+Q)+1+R=z
    cases z <;> simp [Nat.succ_mul, pow_two] <;> ring
  nlinarith [Nat.zero_le (p*Q), Nat.zero_le (p*R), Nat.zero_le (Q*R),
    Nat.zero_le (Q^2), Nat.zero_le (R^2)]

/-- Exact moment nondegeneracy using the sharp half-different-moment bound. -/
theorem dGe4ThreeInteriorDistribution_nondegenerate_sharp
    {d p q r : Nat} (hd : 0 < d) (hp : 0 < p)
    (hpd : p < d) (hqd : q < d) (hrd : r < d)
    (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsep : p+q+1 ≤ r) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeInteriorDistribution d p q r) := by
  have hpqne : p ≠ q := Nat.ne_of_lt hpq
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4ThreeInteriorDistribution hpd hqd hrd hpqne hpr hqr).2,
    differentMoment_dGe4ThreeInteriorDistribution hpd hqd hrd hpqne hpr hqr]
  let A := p*(p-1)+q*(q-1)+r*(r-1)
  let C := p*q+p*r+q*r
  have hCA : C ≤ A := threeInterior_pairSum_le_second hpq hsep
  have hpqpos : 0 < p*q := Nat.mul_pos hp (lt_trans hp hpq)
  have hCpos : 0 < C := by dsimp [C]; omega
  have hdlt : 3*d*(d-1) < 3*d^2 := by
    obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
    nlinarith
  have hstrict : (2*C)*(3*d*(d-1)) < A*(3*2*d^2) := by
    calc
      (2*C)*(3*d*(d-1)) < (2*C)*(3*d^2) :=
        (Nat.mul_lt_mul_left (by positivity : 0<2*C)).2 hdlt
      _ ≤ (2*A)*(3*d^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hCA)
      _ = A*(3*2*d^2) := by ring
  exact (Nat.ne_of_lt hstrict).symm

/-- Structural block-recognition nondegeneracy for three interior ranks. -/
theorem dGe4ThreeInteriorDistribution_nondegenerate
    {d p q r : Nat} (hd : 0 < d) (hp : 0 < p)
    (hpd : p < d) (hqd : q < d) (hrd : r < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsep : 2*(p+q)+2 ≤ r) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeInteriorDistribution d p q r) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4ThreeInteriorDistribution hpd hqd hrd hpq hpr hqr).2,
    differentMoment_dGe4ThreeInteriorDistribution hpd hqd hrd hpq hpr hqr]
  let A := p*(p-1)+q*(q-1)+r*(r-1)
  let B := 2*(p*q+p*r+q*r)
  have hBA : B ≤ A := threeInterior_different_le_second hsep
  have hr0 : 0 < r := by omega
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hdlt : 3*d*(d-1) < 3*d^2 := by
    obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
    nlinarith
  have hstrict : B*(3*d*(d-1)) < A*(3*2*d^2) := by
    calc
      B*(3*d*(d-1)) < B*(3*d^2) := (Nat.mul_lt_mul_left hBpos).2 hdlt
      _ ≤ A*(3*d^2) := Nat.mul_le_mul_right _ hBA
      _ < A*(3*2*d^2) := by
        have hApos : 0 < A := lt_of_lt_of_le hBpos hBA
        nlinarith
  exact (Nat.ne_of_lt hstrict).symm

/-- Cubical parameter bank. -/
def DGe4ThreeInteriorIndex (k : Nat) := Fin k × Fin k × Fin k

noncomputable instance (k : Nat) : Fintype (DGe4ThreeInteriorIndex k) :=
  inferInstanceAs (Fintype (Fin k × Fin k × Fin k))

/-- Ranks lie in `[1,k]`, `[k+1,2k]`, and `[6k+2,7k+1]`. -/
def dGe4ThreeInteriorBankDistribution (d k : Nat)
    (t : DGe4ThreeInteriorIndex k) : Fin (d+1) → Nat :=
  dGe4ThreeInteriorDistribution d (t.1.1+1) (k+t.2.1.1+1) (6*k+t.2.2.1+2)

@[simp] theorem card_DGe4ThreeInteriorIndex (k : Nat) :
    Fintype.card (DGe4ThreeInteriorIndex k) = k^3 := by
  change Fintype.card (Fin k × Fin k × Fin k) = _
  simp [pow_succ, Nat.mul_assoc]

/-- The three disjoint intervals recover every bank coordinate. -/
theorem dGe4ThreeInteriorBankDistribution_injective
    {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d) :
    Function.Injective (dGe4ThreeInteriorBankDistribution d k) := by
  intro u v h
  have hp := congrFun h (⟨u.1.1+1, by omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨k+u.2.1.1+1, by omega⟩ : Fin (d+1))
  have hr := congrFun h (⟨6*k+u.2.2.1+2, by omega⟩ : Fin (d+1))
  simp only [dGe4ThreeInteriorBankDistribution, dGe4ThreeInteriorDistribution] at hp hq hr
  have ha : u.1.1=v.1.1 := by simp only [true_or, if_true] at hp; split at hp <;> omega
  have hb : u.2.1.1=v.2.1.1 := by
    simp only [or_true, true_or, if_true] at hq; split at hq <;> omega
  have hc : u.2.2.1=v.2.2.1 := by
    simp only [or_true, if_true] at hr; split at hr <;> omega
  apply Prod.ext
  · exact Fin.ext ha
  · apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Every member of the cube is structurally nondegenerate. -/
theorem dGe4ThreeInteriorBankDistribution_nondegenerate
    {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d)
    (t : DGe4ThreeInteriorIndex k) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeInteriorBankDistribution d k t) := by
  apply dGe4ThreeInteriorDistribution_nondegenerate <;> omega

/-- The floor choice fills the rank box. -/
theorem seven_mul_sub_two_div_seven_add_two_le {d : Nat} (hd : 2 ≤ d) :
    7*((d-2)/7)+2 ≤ d := by omega

/-- The cubical bank beats the honest three-block budget for every `d ≥ 51`. -/
theorem six_mul_d_sub_three_lt_three_cube {d : Nat} (hd : 51 ≤ d) :
    6*d-3 < ((d-2)/7)^3 := by
  let k := (d-2)/7
  have hk : 7 ≤ k := by dsimp [k]; omega
  have hdu : d ≤ 7*k+8 := by dsimp [k]; omega
  change 6*d-3 < k^3
  have hpoly : 42*k+45 < k^3 := by
    let K := k-7
    have hk_eq : k=7+K := by dsimp [K]; omega
    have hid : k^3 = 42*k+45 + (K^3+21*K^2+105*K+4) := by
      rw [hk_eq]
      ring
    rw [hid]
    omega
  omega

/-! The sharpened bank contains the twelve strips `(p,q,r)` with
`1 ≤ p < q`, `p+q ≤ 8`, and `p+q+1 ≤ r < d`.  Its exact size is
`12*d-86`, already larger than the honest budget at `d=14`. -/

/-- Twelve strips parametrised by `p=1,...,3` and `q=p+1,...,8-p`. -/
def DGe4ThreeSharpIndex (d : Nat) :=
  Σ p : Fin 3, Σ q : Fin (6-2*p.1), Fin (d - (2*p.1 + q.1 + 4))

noncomputable instance (d : Nat) : Fintype (DGe4ThreeSharpIndex d) :=
  inferInstanceAs (Fintype
    (Σ p : Fin 3, Σ q : Fin (6-2*p.1), Fin (d-(2*p.1+q.1+4))))

/-- Rank distribution attached to the sharpened strip bank. -/
def dGe4ThreeSharpDistribution (d : Nat) (t : DGe4ThreeSharpIndex d) :
    Fin (d+1) → Nat :=
  dGe4ThreeInteriorDistribution d (t.1.1+1) (t.1.1+t.2.1.1+2)
    (2*t.1.1+t.2.1.1+4+t.2.2.1)

/-- Exact cardinality of the sharpened bank in its intended range. -/
theorem card_DGe4ThreeSharpIndex {d : Nat} (hd : 14≤d) :
    Fintype.card (DGe4ThreeSharpIndex d) = 12*d-86 := by
  simp only [DGe4ThreeSharpIndex, Fintype.card_sigma, Fintype.card_fin]
  simp [Fin.sum_univ_succ]
  omega

/-- The sharpened bank beats the honest three-block budget from `d=14`. -/
theorem six_mul_d_sub_three_lt_card_threeSharp {d : Nat} (hd : 14≤d) :
    6*d-3 < Fintype.card (DGe4ThreeSharpIndex d) := by
  rw [card_DGe4ThreeSharpIndex hd]
  omega

/-- Distinct strip parameters give distinct three-rank distributions. -/
theorem dGe4ThreeSharpDistribution_injective {d : Nat} (hd : 14≤d) :
    Function.Injective (dGe4ThreeSharpDistribution d) := by
  intro u v h
  rcases u with ⟨up,uq,ur⟩
  rcases v with ⟨vp,vq,vr⟩
  have hp := congrFun h (⟨up.1+1, by omega⟩ : Fin (d+1))
  have hp' := congrFun h (⟨vp.1+1, by omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨up.1+uq.1+2, by omega⟩ : Fin (d+1))
  have hq' := congrFun h (⟨vp.1+vq.1+2, by omega⟩ : Fin (d+1))
  have hr := congrFun h
    (⟨2*up.1+uq.1+4+ur.1, by omega⟩ : Fin (d+1))
  simp only [dGe4ThreeSharpDistribution, dGe4ThreeInteriorDistribution] at hp hp' hq hq' hr
  have hpuv : up.1=vp.1 := by
    simp only [true_or, if_true] at hp hp'
    split at hp <;> split at hp' <;> omega
  have hpfin : up=vp := Fin.ext hpuv
  subst vp
  have hquv : uq.1=vq.1 := by
    simp only [or_true, true_or, if_true] at hq hq'
    split at hq <;> split at hq' <;> omega
  have hqfin : uq=vq := Fin.ext hquv
  subst vq
  have hruv : ur.1=vr.1 := by
    simp only [or_true, if_true] at hr
    split at hr <;> omega
  have hrfin : ur=vr := Fin.ext hruv
  subst vr
  rfl

/-- Every sharpened distribution has three distinct interior ranks and satisfies
our structural moment separation. -/
theorem dGe4ThreeSharpDistribution_data {d : Nat} (hd : 14≤d)
    (t : DGe4ThreeSharpIndex d) :
    ∃ p q r, dGe4ThreeSharpDistribution d t =
        dGe4ThreeInteriorDistribution d p q r ∧
      0<p ∧ p<d ∧ q<d ∧ r<d ∧ p<q ∧ p≠r ∧ q≠r ∧ p+q+1≤r := by
  refine ⟨t.1.1+1,t.1.1+t.2.1.1+2,
    2*t.1.1+t.2.1.1+4+t.2.2.1,rfl,?_⟩
  have hp := t.1.isLt
  have hq := t.2.1.isLt
  have hr := t.2.2.isLt
  omega

/-- Every member of the sharpened bank is structurally nondegenerate. -/
theorem dGe4ThreeSharpDistribution_nondegenerate {d : Nat} (hd : 14≤d)
    (t : DGe4ThreeSharpIndex d) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeSharpDistribution d t) := by
  obtain ⟨p,q,r,ht,hp,hpd,hqd,hrd,hpq,hpr,hqr,hsep⟩ :=
    dGe4ThreeSharpDistribution_data hd t
  rw [ht]
  exact dGe4ThreeInteriorDistribution_nondegenerate_sharp (by omega) hp hpd hqd hrd
    hpq hpr hqr hsep

/-- The bank as actual bounded rank-distribution profile indices. -/
noncomputable def dGe4ThreeInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d k : Nat) (t : DGe4ThreeInteriorIndex k) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4ThreeInteriorBankDistribution d k t j, by
    have hle : dGe4ThreeInteriorBankDistribution d k t j ≤ 1 := by
      simp only [dGe4ThreeInteriorBankDistribution, dGe4ThreeInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4ThreeInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d k : Nat) (t : DGe4ThreeInteriorIndex k) :
    dGe4ProfileIndexValues G himp d
      (dGe4ThreeInteriorProfileIndex G himp hs d k t) =
      dGe4ThreeInteriorBankDistribution d k t := rfl

/-- Global injection into actual profile indices. -/
theorem dGe4ThreeInteriorProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d) :
    Function.Injective (dGe4ThreeInteriorProfileIndex G himp hs d k) := by
  intro u v h
  apply dGe4ThreeInteriorBankDistribution_injective hk hfit
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every indexed actual profile is inhabited. -/
theorem indexedDGe4Profile_threeInterior_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d) (t : DGe4ThreeInteriorIndex k) :
    (indexedDGe4Profile G himp d
      (dGe4ThreeInteriorProfileIndex G himp hs d k t)).Nonempty := by
  let m := dGe4ThreeInteriorBankDistribution d k t
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    apply sum_dGe4ThreeInteriorDistribution <;> omega
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

/-- Every row has both Boolean values and hence is genuinely moved. -/
theorem indexedDGe4Profile_threeInterior_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d) (t : DGe4ThreeInteriorIndex k) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4ThreeInteriorProfileIndex G himp hs d k t),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x := by
  classical
  intro x hx
  let p : Fin (d+1) := ⟨t.1.1+1, by omega⟩
  have hpval : dGe4ThreeInteriorBankDistribution d k t p = 1 := by
    simp [dGe4ThreeInteriorBankDistribution, dGe4ThreeInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1=p.1).card := by
    rw [hx p]
    change 0 < dGe4ThreeInteriorBankDistribution d k t p
    rw [hpval]
    norm_num
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  dsimp [p] at hCrank
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, x j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock x C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i∈C.1, x i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, x i=true := by
      intro i hi; cases hxi:x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ x i=true}=C.1 by
        ext i; constructor
        · exact fun hi=>hi.1
        · exact fun hi=>⟨hi,hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

/-- Moment recognition puts the relation stabilizer inside the actual block
system stabilizer. -/
theorem indexedDGe4Profile_threeInterior_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hd4 : 4≤d)
    (hs : blockCount G himp=3) {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d)
    (t : DGe4ThreeInteriorIndex k) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4ThreeInteriorProfileIndex G himp hs d k t)) ≤ blockSystemStabilizer G himp := by
  let m := dGe4ThreeInteriorBankDistribution d k t
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    apply sum_dGe4ThreeInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact dGe4ThreeInteriorBankDistribution_nondegenerate hk hfit t

/-- Honest greedy selection omits an inhabited recognizable actual profile. -/
theorem exists_threeInteriorProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd51 : 51≤d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : DGe4ThreeInteriorIndex ((d-2)/7),
      dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hk : 0<(d-2)/7 := by omega
  have hfit : 7*((d-2)/7)+2≤d := seven_mul_sub_two_div_seven_add_two_le (by omega)
  have hbudget : S.card<((d-2)/7)^3 := by
    rw [hs] at hS
    have heq : 2*d*3=6*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (six_mul_d_sub_three_lt_three_cube hd51)
  obtain ⟨t,ht⟩ : ∃ t : DGe4ThreeInteriorIndex ((d-2)/7),
      dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S := by
    by_contra h; push_neg at h
    let f : DGe4ThreeInteriorIndex ((d-2)/7) → S := fun t =>
      ⟨dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4ThreeInteriorProfileIndex_injective G himp hs hk hfit
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe, card_DGe4ThreeInteriorIndex] at hc
    omega
  exact ⟨t,ht,indexedDGe4Profile_threeInterior_nonempty G himp hd hs hk hfit t,
    indexedDGe4Profile_threeInterior_stabilizer_le G himp hd (by omega) hs hk hfit t⟩

/-- Greedy channels plus corrected actual identity insertion. -/
theorem exists_selected_channels_and_threeInterior_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd51 : 51≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ u∈S, τ∈Sym (dGe4ProfileChannel G himp d base u)) → τ∈G) ∧
      ∃ t : DGe4ThreeInteriorIndex ((d-2)/7),
        dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S ∧
        let u := dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u)≤blockSystemStabilizer G himp := by
  have hd4 : 4≤d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_threeInteriorProfileIndex_not_mem G himp hd hs hd51 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  have hk : 0<(d-2)/7 := by omega
  have hfit : 7*((d-2)/7)+2≤d := seven_mul_sub_two_div_seven_add_two_le (by omega)
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_threeInterior_every_row_moved G himp hd hs hk hfit t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for three blocks and `d ≥ 51`. -/
theorem imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd51 : 51≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,t,htS,hqG,hfix,htNonempty,htMoved,htStab⟩ :=
    exists_selected_channels_and_threeInterior_identityInsertion
      HB G himp hd hs hd51 base hexact hfpf
  let u := dGe4ThreeInteriorProfileIndex G himp hs d ((d-2)/7) t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u,heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := htNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := htMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable Q2 wrapper for the actual three-block terminal. -/
theorem imprimitive_dGe4_threeBlocks_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd51 : 51≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base
      HB G himp hd hs hd51 base hexact hfpf
  · exact hNoNo

/-! ## Sharpened actual terminal (`d ≥ 14`) -/

noncomputable def dGe4ThreeSharpProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4ThreeSharpIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4ThreeSharpDistribution d t j, by
    have hle : dGe4ThreeSharpDistribution d t j ≤ 1 := by
      cases t <;> simp only [dGe4ThreeSharpDistribution,
        dGe4ThreeInteriorDistribution] <;> split <;> omega
    omega⟩

@[simp] theorem values_dGe4ThreeSharpProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4ThreeSharpIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4ThreeSharpProfileIndex G himp hs d t) =
      dGe4ThreeSharpDistribution d t := rfl

theorem dGe4ThreeSharpProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) {d : Nat} (hd14 : 14≤d) :
    Function.Injective (dGe4ThreeSharpProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4ThreeSharpDistribution_injective hd14
  funext j
  exact congrArg Fin.val (congrFun h j)

theorem indexedDGe4Profile_threeSharp_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (t : DGe4ThreeSharpIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4ThreeSharpProfileIndex G himp hs d t)).Nonempty := by
  obtain ⟨p,q,r,ht,hp,hpd,hqd,hrd,hpq,hpr,hqr,_⟩ :=
    dGe4ThreeSharpDistribution_data hd14 t
  let m := dGe4ThreeSharpDistribution d t
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    change ∑ j, dGe4ThreeSharpDistribution d t j = 3
    rw [ht]
    exact sum_dGe4ThreeInteriorDistribution hpd hqd hrd (Nat.ne_of_lt hpq) hpr hqr
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

theorem indexedDGe4Profile_threeSharp_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (t : DGe4ThreeSharpIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4ThreeSharpProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x := by
  classical
  intro x hx
  obtain ⟨p,q,r,ht,hp,hpd,hqd,hrd,hpq,hpr,hqr,_⟩ :=
    dGe4ThreeSharpDistribution_data hd14 t
  let P : Fin (d+1) := ⟨p,by omega⟩
  have hpval : dGe4ThreeSharpDistribution d t P = 1 := by
    rw [ht]
    simp [dGe4ThreeInteriorDistribution, P]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1=P.1).card := by
    rw [hx P]
    change 0 < dGe4ThreeSharpDistribution d t P
    rw [hpval]
    norm_num
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  dsimp [P] at hCrank
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, x j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock x C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i∈C.1, x i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, x i=true := by
      intro i hi; cases hxi:x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ x i=true}=C.1 by
        ext i; constructor
        · exact fun hi=>hi.1
        · exact fun hi=>⟨hi,hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

theorem indexedDGe4Profile_threeSharp_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (t : DGe4ThreeSharpIndex d) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4ThreeSharpProfileIndex G himp hs d t)) ≤ blockSystemStabilizer G himp := by
  obtain ⟨p,q,r,ht,hp,hpd,hqd,hrd,hpq,hpr,hqr,_⟩ :=
    dGe4ThreeSharpDistribution_data hd14 t
  let m := dGe4ThreeSharpDistribution d t
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    change ∑ j, dGe4ThreeSharpDistribution d t j = 3
    rw [ht]
    exact sum_dGe4ThreeInteriorDistribution hpd hqd hrd (Nat.ne_of_lt hpq) hpr hqr
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact dGe4ThreeSharpDistribution_nondegenerate hd14 t

theorem exists_threeSharpProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : DGe4ThreeSharpIndex d,
      dGe4ThreeSharpProfileIndex G himp hs d t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4ThreeSharpProfileIndex G himp hs d t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4ThreeSharpProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card<Fintype.card (DGe4ThreeSharpIndex d) := by
    rw [hs] at hS
    have heq : 2*d*3=6*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (six_mul_d_sub_three_lt_card_threeSharp hd14)
  obtain ⟨t,ht⟩ : ∃ t : DGe4ThreeSharpIndex d,
      dGe4ThreeSharpProfileIndex G himp hs d t ∉ S := by
    by_contra h; push_neg at h
    let f : DGe4ThreeSharpIndex d → S := fun t =>
      ⟨dGe4ThreeSharpProfileIndex G himp hs d t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4ThreeSharpProfileIndex_injective G himp hs hd14
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t,ht,indexedDGe4Profile_threeSharp_nonempty G himp hd hs hd14 t,
    indexedDGe4Profile_threeSharp_stabilizer_le G himp hd hs hd14 t⟩

theorem exists_selected_channels_and_threeSharp_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ u∈S, τ∈Sym (dGe4ProfileChannel G himp d base u)) → τ∈G) ∧
      ∃ t : DGe4ThreeSharpIndex d,
        dGe4ThreeSharpProfileIndex G himp hs d t ∉ S ∧
        let u := dGe4ThreeSharpProfileIndex G himp hs d t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u)≤blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by omega) base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_threeSharpProfileIndex_not_mem G himp hd hs hd14 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_threeSharp_every_row_moved G himp hd hs hd14 t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for three blocks and `d ≥ 14`. -/
theorem imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base_d14
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,t,htS,hqG,hfix,htNonempty,htMoved,htStab⟩ :=
    exists_selected_channels_and_threeSharp_identityInsertion
      HB G himp hd hs hd14 base hexact hfpf
  let u := dGe4ThreeSharpProfileIndex G himp hs d t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u,heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := htNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := htMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable Q2 wrapper for the sharpened actual three-block terminal. -/
theorem imprimitive_dGe4_threeBlocks_noNo_HB_d14
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd14 : 14≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base_d14
      HB G himp hd hs hd14 base hexact hfpf
  · exact hNoNo

/-- Backwards-compatible `d ≥ 35` exact-FPF entry point. -/
theorem imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base_d35
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd35 : 35≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_threeBlocks_noNo_of_exact_fpf_base_d14
    HB G himp hd hs (by omega) base hexact hfpf

/-- Backwards-compatible `d ≥ 35` representable entry point. -/
theorem imprimitive_dGe4_threeBlocks_noNo_HB_d35
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd35 : 35≤d) (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_dGe4_threeBlocks_noNo_HB_d14
    HB G himp hd hs (by omega) hne hrep

end BooleanQ2.DanusTransitive
