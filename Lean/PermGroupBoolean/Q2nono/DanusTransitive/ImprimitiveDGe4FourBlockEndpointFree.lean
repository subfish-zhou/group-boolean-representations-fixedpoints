import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EndpointFreeSmall

/-! # Endpoint-free actual profiles for four minimal blocks

For `blockCount = 4` we put one actual block at each of four distinct interior
ranks. Three consecutive rank intervals are followed by a separated fourth
interval. A direct four-rank moment calculation proves recognition.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Four actual blocks, one at each of four ranks. -/
def dGe4FourInteriorDistribution (d p q r z : Nat) : Fin (d + 1) → Nat :=
  fun j => if j.1 = p ∨ j.1 = q ∨ j.1 = r ∨ j.1 = z then 1 else 0

private theorem four_sum_ite_val_eq {d a : Nat} (ha : a < d + 1)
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

private theorem fourInterior_pointwise
    {d p q r z : Nat} (hpq : p ≠ q) (hpr : p ≠ r) (hpz : p ≠ z)
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z) (j : Fin (d+1)) :
    dGe4FourInteriorDistribution d p q r z j =
      (if j.1=p then 1 else 0) + (if j.1=q then 1 else 0) +
        (if j.1=r then 1 else 0) + (if j.1=z then 1 else 0) := by
  simp only [dGe4FourInteriorDistribution]
  split_ifs <;> simp_all

/-- The distribution has total mass four. -/
theorem sum_dGe4FourInteriorDistribution
    {d p q r z : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d) (hzd : z < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpz : p ≠ z)
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z) :
    ∑ j, dGe4FourInteriorDistribution d p q r z j = 4 := by
  classical
  simp_rw [fourInterior_pointwise hpq hpr hpz hqr hqz hrz, Finset.sum_add_distrib]
  rw [four_sum_ite_val_eq (by omega : p < d+1),
    four_sum_ite_val_eq (by omega : q < d+1),
    four_sum_ite_val_eq (by omega : r < d+1),
    four_sum_ite_val_eq (by omega : z < d+1)]

/-- Exact first and second falling moments of the four-rank family. -/
theorem moments_dGe4FourInteriorDistribution
    {d p q r z : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d) (hzd : z < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpz : p ≠ z)
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z) :
    dGe4RankFirstMoment d (dGe4FourInteriorDistribution d p q r z) = p+q+r+z ∧
    dGe4RankSecondFallingMoment d (dGe4FourInteriorDistribution d p q r z) =
      p*(p-1)+q*(q-1)+r*(r-1)+z*(z-1) := by
  classical
  constructor
  · unfold dGe4RankFirstMoment
    simp_rw [fourInterior_pointwise hpq hpr hpz hqr hqz hrz, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [four_sum_ite_val_eq (by omega : p < d+1),
      four_sum_ite_val_eq (by omega : q < d+1),
      four_sum_ite_val_eq (by omega : r < d+1),
      four_sum_ite_val_eq (by omega : z < d+1)]
  · unfold dGe4RankSecondFallingMoment
    simp_rw [fourInterior_pointwise hpq hpr hpz hqr hqz hrz, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [four_sum_ite_val_eq (by omega : p < d+1),
      four_sum_ite_val_eq (by omega : q < d+1),
      four_sum_ite_val_eq (by omega : r < d+1),
      four_sum_ite_val_eq (by omega : z < d+1)]

/-- Exact ordered different-block moment. -/
theorem differentMoment_dGe4FourInteriorDistribution
    {d p q r z : Nat} (hpd : p < d) (hqd : q < d) (hrd : r < d) (hzd : z < d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpz : p ≠ z)
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z) :
    dGe4RankDifferentMoment d (dGe4FourInteriorDistribution d p q r z) =
      2*(p*q+p*r+p*z+q*r+q*z+r*z) := by
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4FourInteriorDistribution hpd hqd hrd hzd hpq hpr hpz hqr hqz hrz).1,
    (moments_dGe4FourInteriorDistribution hpd hqd hrd hzd hpq hpr hpz hqr hqz hrz).2]
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q*(q-1)+q=q*q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hr : r*(r-1)+r=r*r := by cases r <;> simp [Nat.succ_mul] <;> ring
  have hz : z*(z-1)+z=z*z := by cases z <;> simp [Nat.succ_mul] <;> ring
  have hle : p*(p-1)+q*(q-1)+r*(r-1)+z*(z-1)+(p+q+r+z) ≤
      (p+q+r+z)*(p+q+r+z) := by nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

/-- The first three ranks already satisfy the factor-three moment bound. -/
theorem threeRanks_different_le_three_second
    {p q r : Nat} (hp : 0<p) (hpq : p<q) (hqr : q<r) :
    2*(p*q+p*r+q*r) ≤ 3*(p*(p-1)+q*(q-1)+r*(r-1)) := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨Q, hq⟩ := Nat.exists_eq_add_of_lt hpq
  obtain ⟨R, hr⟩ := Nat.exists_eq_add_of_lt hqr
  subst q
  subst r
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (P*Q), Nat.zero_le (P*R), Nat.zero_le (Q*R),
    Nat.zero_le (P^2), Nat.zero_le (Q^2), Nat.zero_le (R^2)]

/-- Separation of the fourth rank gives the four-rank factor-three bound. -/
theorem fourInterior_different_le_three_second
    {p q r z : Nat} (hp : 0<p) (hpq : p<q) (hqr : q<r)
    (hz : p+q+r+1 ≤ z) :
    2*(p*q+p*r+p*z+q*r+q*z+r*z) ≤
      3*(p*(p-1)+q*(q-1)+r*(r-1)+z*(z-1)) := by
  have hthree := threeRanks_different_le_three_second hp hpq hqr
  have hcross : 2*z*(p+q+r) ≤ 2*z*(z-1) := by
    apply Nat.mul_le_mul_left
    omega
  nlinarith

/-- Structural block-recognition nondegeneracy for four interior ranks. -/
theorem dGe4FourInteriorDistribution_nondegenerate
    {d p q r z : Nat} (hd : 0 < d) (hp : 0 < p)
    (hpd : p < d) (hqd : q < d) (hrd : r < d) (hzd : z < d)
    (hpq : p < q) (hqr : q < r) (hrz : r < z)
    (hsep : p+q+r+1 ≤ z) :
    DGe4RankMomentNondegenerate d 4 (dGe4FourInteriorDistribution d p q r z) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4FourInteriorDistribution hpd hqd hrd hzd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).2,
    differentMoment_dGe4FourInteriorDistribution hpd hqd hrd hzd (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
  let A := p*(p-1)+q*(q-1)+r*(r-1)+z*(z-1)
  let B := 2*(p*q+p*r+p*z+q*r+q*z+r*z)
  have hBA : B ≤ 3*A := fourInterior_different_le_three_second hp hpq hqr hsep
  have hq : 0 < q := by omega
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hdlt : 4*d*(d-1) < 4*d^2 := by
    obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
    nlinarith
  have hstrict : B*(4*d*(d-1)) < A*(4*3*d^2) := by
    calc
      B*(4*d*(d-1)) < B*(4*d^2) := (Nat.mul_lt_mul_left hBpos).2 hdlt
      _ ≤ (3*A)*(4*d^2) := Nat.mul_le_mul_right _ hBA
      _ = A*(4*3*d^2) := by ring
  exact (Nat.ne_of_lt hstrict).symm

/-- Fourth-power parameter bank. -/
def DGe4FourInteriorIndex (k : Nat) := Fin k × Fin k × Fin k × Fin k

noncomputable instance (k : Nat) : Fintype (DGe4FourInteriorIndex k) :=
  inferInstanceAs (Fintype (Fin k × Fin k × Fin k × Fin k))

/-- Ranks lie in `[1,k]`, `[k+1,2k]`, `[2k+1,3k]`, and `[6k+2,7k+1]`. -/
def dGe4FourInteriorBankDistribution (d k : Nat)
    (t : DGe4FourInteriorIndex k) : Fin (d+1) → Nat :=
  dGe4FourInteriorDistribution d (t.1.1+1) (k+t.2.1.1+1)
    (2*k+t.2.2.1.1+1) (6*k+t.2.2.2.1+2)

@[simp] theorem card_DGe4FourInteriorIndex (k : Nat) :
    Fintype.card (DGe4FourInteriorIndex k) = k^4 := by
  change Fintype.card (Fin k × Fin k × Fin k × Fin k) = _
  simp [pow_succ, Nat.mul_assoc]

/-- The four disjoint intervals recover every bank coordinate. -/
theorem dGe4FourInteriorBankDistribution_injective
    {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d) :
    Function.Injective (dGe4FourInteriorBankDistribution d k) := by
  intro u v h
  have hp := congrFun h (⟨u.1.1+1, by omega⟩ : Fin (d+1))
  have hq := congrFun h (⟨k+u.2.1.1+1, by omega⟩ : Fin (d+1))
  have hr := congrFun h (⟨2*k+u.2.2.1.1+1, by omega⟩ : Fin (d+1))
  have hz := congrFun h (⟨6*k+u.2.2.2.1+2, by omega⟩ : Fin (d+1))
  simp only [dGe4FourInteriorBankDistribution, dGe4FourInteriorDistribution] at hp hq hr hz
  have ha : u.1.1=v.1.1 := by simp only [true_or, if_true] at hp; split at hp <;> omega
  have hb : u.2.1.1=v.2.1.1 := by
    simp only [or_true, true_or, if_true] at hq; split at hq <;> omega
  have hc : u.2.2.1.1=v.2.2.1.1 := by
    simp only [or_true, true_or, if_true] at hr; split at hr <;> omega
  have he : u.2.2.2.1=v.2.2.2.1 := by
    simp only [or_true, if_true] at hz; split at hz <;> omega
  apply Prod.ext
  · exact Fin.ext ha
  · apply Prod.ext
    · exact Fin.ext hb
    · apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Every member of the bank is structurally nondegenerate. -/
theorem dGe4FourInteriorBankDistribution_nondegenerate
    {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d)
    (t : DGe4FourInteriorIndex k) :
    DGe4RankMomentNondegenerate d 4 (dGe4FourInteriorBankDistribution d k t) := by
  apply dGe4FourInteriorDistribution_nondegenerate <;> omega

/-- The floor choice fills the rank box. -/
theorem seven_mul_sub_two_div_seven_add_two_le {d : Nat} (hd : 2 ≤ d) :
    7*((d-2)/7)+2 ≤ d := by omega

/-- The fourth-power bank beats the honest four-block budget for every `d ≥ 37`. -/
theorem eight_mul_d_sub_three_lt_fourth_power {d : Nat} (hd : 37 ≤ d) :
    8*d-3 < ((d-2)/7)^4 := by
  let k := (d-2)/7
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hdu : d ≤ 7*k+8 := by dsimp [k]; omega
  change 8*d-3 < k^4
  have hpoly : 56*k+61 < k^4 := by
    let K := k-5
    have hk_eq : k=5+K := by dsimp [K]; omega
    have hid : k^4 = 56*k+61 +
        (K^4+20*K^3+150*K^2+444*K+284) := by
      rw [hk_eq]
      ring
    rw [hid]
    omega
  omega

/-- The bank as actual bounded rank-distribution profile indices. -/
noncomputable def dGe4FourInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) (d k : Nat) (t : DGe4FourInteriorIndex k) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4FourInteriorBankDistribution d k t j, by
    have hle : dGe4FourInteriorBankDistribution d k t j ≤ 1 := by
      simp only [dGe4FourInteriorBankDistribution, dGe4FourInteriorDistribution]
      split <;> omega
    omega⟩

@[simp] theorem values_dGe4FourInteriorProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) (d k : Nat) (t : DGe4FourInteriorIndex k) :
    dGe4ProfileIndexValues G himp d
      (dGe4FourInteriorProfileIndex G himp hs d k t) =
      dGe4FourInteriorBankDistribution d k t := rfl

/-- Global injection into actual profile indices. -/
theorem dGe4FourInteriorProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 4) {d k : Nat} (hk : 0 < k) (hfit : 7*k+2 ≤ d) :
    Function.Injective (dGe4FourInteriorProfileIndex G himp hs d k) := by
  intro u v h
  apply dGe4FourInteriorBankDistribution_injective hk hfit
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every indexed actual profile is inhabited. -/
theorem indexedDGe4Profile_fourInterior_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d) (t : DGe4FourInteriorIndex k) :
    (indexedDGe4Profile G himp d
      (dGe4FourInteriorProfileIndex G himp hs d k t)).Nonempty := by
  let m := dGe4FourInteriorBankDistribution d k t
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    apply sum_dGe4FourInteriorDistribution <;> omega
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

/-- Every row has both Boolean values and hence is genuinely moved. -/
theorem indexedDGe4Profile_fourInterior_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d) (t : DGe4FourInteriorIndex k) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4FourInteriorProfileIndex G himp hs d k t),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x := by
  classical
  intro x hx
  let p : Fin (d+1) := ⟨t.1.1+1, by omega⟩
  have hpval : dGe4FourInteriorBankDistribution d k t p = 1 := by
    simp [dGe4FourInteriorBankDistribution, dGe4FourInteriorDistribution, p]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1=p.1).card := by
    rw [hx p]
    change 0 < dGe4FourInteriorBankDistribution d k t p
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
theorem indexedDGe4Profile_fourInterior_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hd4 : 4≤d)
    (hs : blockCount G himp=4) {k : Nat} (hk : 0<k) (hfit : 7*k+2≤d)
    (t : DGe4FourInteriorIndex k) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4FourInteriorProfileIndex G himp hs d k t)) ≤ blockSystemStabilizer G himp := by
  let m := dGe4FourInteriorBankDistribution d k t
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    apply sum_dGe4FourInteriorDistribution <;> omega
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact dGe4FourInteriorBankDistribution_nondegenerate hk hfit t

/-- Honest greedy selection omits an inhabited recognizable actual profile. -/
theorem exists_fourInteriorProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd37 : 37≤d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : DGe4FourInteriorIndex ((d-2)/7),
      dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hk : 0<(d-2)/7 := by omega
  have hfit : 7*((d-2)/7)+2≤d := seven_mul_sub_two_div_seven_add_two_le (by omega)
  have hbudget : S.card<((d-2)/7)^4 := by
    rw [hs] at hS
    have heq : 2*d*4=8*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (eight_mul_d_sub_three_lt_fourth_power hd37)
  obtain ⟨t,ht⟩ : ∃ t : DGe4FourInteriorIndex ((d-2)/7),
      dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S := by
    by_contra h; push_neg at h
    let f : DGe4FourInteriorIndex ((d-2)/7) → S := fun t =>
      ⟨dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4FourInteriorProfileIndex_injective G himp hs hk hfit
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe, card_DGe4FourInteriorIndex] at hc
    omega
  exact ⟨t,ht,indexedDGe4Profile_fourInterior_nonempty G himp hd hs hk hfit t,
    indexedDGe4Profile_fourInterior_stabilizer_le G himp hd (by omega) hs hk hfit t⟩

/-- Greedy channels plus corrected actual identity insertion. -/
theorem exists_selected_channels_and_fourInterior_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd37 : 37≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ u∈S, τ∈Sym (dGe4ProfileChannel G himp d base u)) → τ∈G) ∧
      ∃ t : DGe4FourInteriorIndex ((d-2)/7),
        dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t ∉ S ∧
        let u := dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t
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
    exists_fourInteriorProfileIndex_not_mem G himp hd hs hd37 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  have hk : 0<(d-2)/7 := by omega
  have hfit : 7*((d-2)/7)+2≤d := seven_mul_sub_two_div_seven_add_two_le (by omega)
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_fourInterior_every_row_moved G himp hd hs hk hfit t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for four blocks and `d ≥ 51`. -/
theorem imprimitive_dGe4_fourBlocks_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd37 : 37≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,t,htS,hqG,hfix,htNonempty,htMoved,htStab⟩ :=
    exists_selected_channels_and_fourInterior_identityInsertion
      HB G himp hd hs hd37 base hexact hfpf
  let u := dGe4FourInteriorProfileIndex G himp hs d ((d-2)/7) t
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

/-- Representable Q2 wrapper for the actual four-block terminal. -/
theorem imprimitive_dGe4_fourBlocks_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd37 : 37≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_fourBlocks_noNo_of_exact_fpf_base
      HB G himp hd hs hd37 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
