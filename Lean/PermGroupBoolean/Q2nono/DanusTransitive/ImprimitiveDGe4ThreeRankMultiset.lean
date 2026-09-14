import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeBlockEndpointFree

/-!
# Three interior ranks with multiplicity

The distribution in this file is the counting measure of the three ranks.  In
particular it continues to have mass three when two or all three ranks agree.
This is the arithmetic and actual-profile layer only; no cardinality estimate
is made here.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- A sorted multiset of three non-endpoint ranks. -/
structure DGe4ThreeRankMultisetIndex (d : Nat) where
  p : Fin (d + 1)
  q : Fin (d + 1)
  r : Fin (d + 1)
  p_pos : 0 < p.1
  p_le_q : p.1 ≤ q.1
  q_le_r : q.1 ≤ r.1
  r_lt : r.1 < d

instance (d : Nat) : Finite (DGe4ThreeRankMultisetIndex d) :=
  Finite.of_injective (fun t => (t.p, t.q, t.r)) (by
    intro u v h
    cases u
    cases v
    simp_all)

noncomputable instance (d : Nat) : Fintype (DGe4ThreeRankMultisetIndex d) :=
  Fintype.ofFinite _

/-- Counting measure of three ranks; repeated ranks contribute repeatedly. -/
def dGe4ThreeRankMultisetDistribution (d p q r : Nat) : Fin (d + 1) → Nat :=
  fun j => (if j.1 = p then 1 else 0) + (if j.1 = q then 1 else 0) +
    (if j.1 = r then 1 else 0)

/-- Distribution attached to a sorted three-rank multiset. -/
def DGe4ThreeRankMultisetIndex.distribution {d : Nat}
    (t : DGe4ThreeRankMultisetIndex d) : Fin (d + 1) → Nat :=
  dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1

private theorem multiset_sum_ite_val_eq {d a : Nat} (ha : a < d + 1)
    (f : Fin (d + 1) → Nat) :
    (∑ j : Fin (d + 1), if j.1 = a then f j else 0) = f ⟨a, ha⟩ := by
  classical
  let x : Fin (d + 1) := ⟨a, ha⟩
  have h := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun j => if j.1 = a then f j else 0) x (by simp)
    (fun j _ hne => by
      by_cases hj : j.1 = a
      · exact (hne (Fin.ext hj)).elim
      · simp [hj])
  simpa [x] using h

/-- The counting measure always has total mass three, including repetitions. -/
theorem sum_dGe4ThreeRankMultisetDistribution
    {d p q r : Nat} (hpd : p ≤ d) (hqd : q ≤ d) (hrd : r ≤ d) :
    ∑ j, dGe4ThreeRankMultisetDistribution d p q r j = 3 := by
  classical
  unfold dGe4ThreeRankMultisetDistribution
  simp_rw [Finset.sum_add_distrib]
  rw [multiset_sum_ite_val_eq (by omega : p < d + 1),
    multiset_sum_ite_val_eq (by omega : q < d + 1),
    multiset_sum_ite_val_eq (by omega : r < d + 1)]

/-- Every coordinate of the three-point counting measure is at most three. -/
theorem dGe4ThreeRankMultisetDistribution_le_three
    (d p q r : Nat) (j : Fin (d + 1)) :
    dGe4ThreeRankMultisetDistribution d p q r j ≤ 3 := by
  simp only [dGe4ThreeRankMultisetDistribution]
  split_ifs <;> omega

/-- Exact first and second falling moments, with no distinctness assumptions. -/
theorem moments_dGe4ThreeRankMultisetDistribution
    {d p q r : Nat} (hpd : p ≤ d) (hqd : q ≤ d) (hrd : r ≤ d) :
    dGe4RankFirstMoment d (dGe4ThreeRankMultisetDistribution d p q r) = p + q + r ∧
    dGe4RankSecondFallingMoment d (dGe4ThreeRankMultisetDistribution d p q r) =
      p * (p - 1) + q * (q - 1) + r * (r - 1) := by
  classical
  constructor
  · unfold dGe4RankFirstMoment dGe4ThreeRankMultisetDistribution
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [multiset_sum_ite_val_eq (by omega : p < d + 1),
      multiset_sum_ite_val_eq (by omega : q < d + 1),
      multiset_sum_ite_val_eq (by omega : r < d + 1)]
  · unfold dGe4RankSecondFallingMoment dGe4ThreeRankMultisetDistribution
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [multiset_sum_ite_val_eq (by omega : p < d + 1),
      multiset_sum_ite_val_eq (by omega : q < d + 1),
      multiset_sum_ite_val_eq (by omega : r < d + 1)]

/-- Exact ordered different-block moment, valid also at repeated ranks. -/
theorem differentMoment_dGe4ThreeRankMultisetDistribution
    {d p q r : Nat} (hpd : p ≤ d) (hqd : q ≤ d) (hrd : r ≤ d) :
    dGe4RankDifferentMoment d (dGe4ThreeRankMultisetDistribution d p q r) =
      2 * (p * q + p * r + q * r) := by
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4ThreeRankMultisetDistribution hpd hqd hrd).1,
    (moments_dGe4ThreeRankMultisetDistribution hpd hqd hrd).2]
  have hp : p * (p - 1) + p = p * p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q * (q - 1) + q = q * q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hr : r * (r - 1) + r = r * r := by cases r <;> simp [Nat.succ_mul] <;> ring
  have hle : p * (p - 1) + q * (q - 1) + r * (r - 1) + (p + q + r) ≤
      (p + q + r) * (p + q + r) := by nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

/-- Exact reduced nondegeneracy equation for three blocks. -/
theorem dGe4ThreeRankMultisetDistribution_nondegenerate_iff
    {d p q r : Nat} (hp : 0 < p) (hpd : p < d) (hpq : p ≤ q)
    (hqr : q ≤ r) (hrd : r < d) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeRankMultisetDistribution d p q r) ↔
      d * (p * (p - 1) + q * (q - 1) + r * (r - 1)) ≠
        (d - 1) * (p * q + p * r + q * r) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)).2,
    differentMoment_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)]
  norm_num
  let A := p * (p - 1) + q * (q - 1) + r * (r - 1)
  let C := p * q + p * r + q * r
  have hd : 0 < d := by omega
  constructor
  · intro h hred
    apply h
    calc
      A * (6 * d ^ 2) = (6 * d) * (d * A) := by ring
      _ = (6 * d) * ((d - 1) * C) := by rw [hred]
      _ = (2 * C) * (3 * d * (d - 1)) := by ring
  · intro h hfull
    apply h
    have hpos : 0 < 6 * d := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      (6 * d) * (d * A) = A * (6 * d ^ 2) := by ring
      _ = (2 * C) * (3 * d * (d - 1)) := hfull
      _ = (6 * d) * ((d - 1) * C) := by ring

/-- The reduced moment equation also applies when endpoint ranks occur. -/
theorem dGe4ThreeRankMultisetDistribution_nondegenerate_iff_endpoint
    {d p q r : Nat} (hd : 0 < d) (hpd : p ≤ d) (hqd : q ≤ d) (hrd : r ≤ d) :
    DGe4RankMomentNondegenerate d 3 (dGe4ThreeRankMultisetDistribution d p q r) ↔
      d * (p * (p - 1) + q * (q - 1) + r * (r - 1)) ≠
        (d - 1) * (p * q + p * r + q * r) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4ThreeRankMultisetDistribution hpd hqd hrd).2,
    differentMoment_dGe4ThreeRankMultisetDistribution hpd hqd hrd]
  norm_num
  let A := p * (p - 1) + q * (q - 1) + r * (r - 1)
  let C := p * q + p * r + q * r
  constructor
  · intro h hred
    apply h
    calc
      A * (6 * d ^ 2) = (6 * d) * (d * A) := by ring
      _ = (6 * d) * ((d - 1) * C) := by rw [hred]
      _ = (2 * C) * (3 * d * (d - 1)) := by ring
  · intro h hfull
    apply h
    have hpos : 0 < 6 * d := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      (6 * d) * (d * A) = A * (6 * d ^ 2) := by ring
      _ = (2 * C) * (3 * d * (d - 1)) := hfull
      _ = (6 * d) * ((d - 1) * C) := by ring

/-- A sorted triple is recovered from its counting measure, even with repeats. -/
theorem dGe4ThreeRankMultisetIndex_distribution_injective {d : Nat} :
    Function.Injective (DGe4ThreeRankMultisetIndex.distribution (d := d)) := by
  intro u v huv
  have hupq := u.p_le_q
  have huqr := u.q_le_r
  have hvpq := v.p_le_q
  have hvqr := v.q_le_r
  have hp : u.p.1 = v.p.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrFun huv u.p
      simp only [DGe4ThreeRankMultisetIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
    · have h := congrFun huv v.p
      simp only [DGe4ThreeRankMultisetIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
  have hq : u.q.1 = v.q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrFun huv u.q
      simp only [DGe4ThreeRankMultisetIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
    · have h := congrFun huv v.q
      simp only [DGe4ThreeRankMultisetIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
  have hm := congrArg (dGe4RankFirstMoment d) huv
  change dGe4RankFirstMoment d
      (dGe4ThreeRankMultisetDistribution d u.p.1 u.q.1 u.r.1) =
    dGe4RankFirstMoment d
      (dGe4ThreeRankMultisetDistribution d v.p.1 v.q.1 v.r.1) at hm
  rw [(moments_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)).1,
    (moments_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)).1] at hm
  have hr : u.r.1 = v.r.1 := by omega
  have hpfin : u.p = v.p := Fin.ext hp
  have hqfin : u.q = v.q := Fin.ext hq
  have hrfin : u.r = v.r := Fin.ext hr
  cases u
  cases v
  simp_all

/-- The sorted multiset as an actual bounded profile index. -/
noncomputable def dGe4ThreeRankMultisetProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4ThreeRankMultisetIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨t.distribution j, by
    have hle := dGe4ThreeRankMultisetDistribution_le_three
      d t.p.1 t.q.1 t.r.1 j
    change dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1 j <
      blockCount G himp + 1
    rw [hs]
    omega⟩

@[simp] theorem values_dGe4ThreeRankMultisetProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4ThreeRankMultisetIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4ThreeRankMultisetProfileIndex G himp hs d t) = t.distribution := rfl

/-- Injection persists after passing to bounded actual profile indices. -/
theorem dGe4ThreeRankMultisetProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) :
    Function.Injective (dGe4ThreeRankMultisetProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4ThreeRankMultisetIndex_distribution_injective
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every multiset profile is inhabited. -/
theorem indexedDGe4Profile_threeRankMultiset_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 3)
    (t : DGe4ThreeRankMultisetIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4ThreeRankMultisetProfileIndex G himp hs d t)).Nonempty := by
  let m := t.distribution
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    exact sum_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

/-- Every row in a multiset profile is genuinely moved. -/
theorem indexedDGe4Profile_threeRankMultiset_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 3)
    (t : DGe4ThreeRankMultisetIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4ThreeRankMultisetProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  have hpval : 0 < t.distribution t.p := by
    simp [DGe4ThreeRankMultisetIndex.distribution,
      dGe4ThreeRankMultisetDistribution]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = t.p.1).card := by
    rw [hx t.p]
    exact hpval
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hppos := t.p_pos
  have hplt : t.p.1 < d := lt_of_le_of_lt t.p_le_q (lt_of_le_of_lt t.q_le_r t.r_lt)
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
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

/-- Moment nondegeneracy recognizes the actual block system. -/
theorem indexedDGe4Profile_threeRankMultiset_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : blockCount G himp = 3) (t : DGe4ThreeRankMultisetIndex d)
    (hnondeg : d * (t.p.1 * (t.p.1 - 1) + t.q.1 * (t.q.1 - 1) +
        t.r.1 * (t.r.1 - 1)) ≠
      (d - 1) * (t.p.1 * t.q.1 + t.p.1 * t.r.1 + t.q.1 * t.r.1)) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4ThreeRankMultisetProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  let m := t.distribution
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    exact sum_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  change DGe4RankMomentNondegenerate d 3
    (dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1)
  have hpd : t.p.1 < d :=
    lt_of_le_of_lt t.p_le_q (lt_of_le_of_lt t.q_le_r t.r_lt)
  exact (dGe4ThreeRankMultisetDistribution_nondegenerate_iff t.p_pos
    hpd t.p_le_q t.q_le_r t.r_lt).2 hnondeg

end BooleanQ2.DanusTransitive
