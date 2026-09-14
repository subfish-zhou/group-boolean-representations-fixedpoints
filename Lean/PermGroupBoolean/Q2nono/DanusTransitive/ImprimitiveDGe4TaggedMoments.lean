import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4TaggedFamily
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4TwoRankFamily

/-! # Moments and exceptional-scale uniqueness for the tagged family -/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive

private theorem tagged_sum_ite_val_eq {d r : Nat} (hr : r < d + 1)
    (f : Fin (d + 1) → Nat) :
    (∑ k : Fin (d + 1), if k.1 = r then f k else 0) = f ⟨r, hr⟩ := by
  classical
  let a : Fin (d + 1) := ⟨r, hr⟩
  have hsum := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun k => if k.1 = r then f k else 0) a (by simp)
    (fun k _ hne => by
      by_cases hk : k.1 = r
      · exact (hne (Fin.ext hk)).elim
      · simp [hk])
  simpa [a] using hsum

/-- A pair of ranks, each with multiplicity `b`, with the remaining mass at
endpoint `0` or endpoint `d`.  It is the arithmetic model for both pair shapes. -/
def dGe4EndpointPairDistribution
    (d s b p q : Nat) (side : Bool) : Fin (d + 1) → Nat := fun k =>
  if side = false ∧ k.1 = 0 then s - 2 * b
  else if side = true ∧ k.1 = d then s - 2 * b
  else if k.1 = p ∨ k.1 = q then b else 0

private theorem endpointPair_point_decomposition
    {d s b p q : Nat} {side : Bool}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (k : Fin (d + 1)) :
    dGe4EndpointPairDistribution d s b p q side k =
      (if k.1 = (if side then d else 0) then s - 2*b else 0) +
      (if k.1 = p then b else 0) + (if k.1 = q then b else 0) := by
  cases side <;> simp only [dGe4EndpointPairDistribution, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, ↓reduceIte]
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega

/-- First moment of an endpoint-pair distribution. -/
theorem firstMoment_dGe4EndpointPairDistribution
    {d s b p q : Nat} {side : Bool}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankFirstMoment d (dGe4EndpointPairDistribution d s b p q side) =
      (s - 2*b) * (if side then d else 0) + b*p + b*q := by
  classical
  unfold dGe4RankFirstMoment
  simp_rw [endpointPair_point_decomposition hp0 hq0 hpd hqd hpq,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [tagged_sum_ite_val_eq (show (if side then d else 0) < d+1 by split <;> omega),
    tagged_sum_ite_val_eq (by omega : p < d+1),
    tagged_sum_ite_val_eq (by omega : q < d+1)]

/-- Second falling moment of an endpoint-pair distribution. -/
theorem secondMoment_dGe4EndpointPairDistribution
    {d s b p q : Nat} {side : Bool}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankSecondFallingMoment d (dGe4EndpointPairDistribution d s b p q side) =
      (s - 2*b) * ((if side then d else 0) * ((if side then d else 0) - 1)) +
        b*(p*(p-1)) + b*(q*(q-1)) := by
  classical
  unfold dGe4RankSecondFallingMoment
  simp_rw [endpointPair_point_decomposition hp0 hq0 hpd hqd hpq,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [tagged_sum_ite_val_eq (show (if side then d else 0) < d+1 by split <;> omega),
    tagged_sum_ite_val_eq (by omega : p < d+1),
    tagged_sum_ite_val_eq (by omega : q < d+1)]
  cases side <;> rfl

/-- Different-block moment for a zero-endpoint pair. -/
theorem differentMoment_dGe4EndpointPairDistribution_false
    {d s b p q : Nat}
    (hb0 : 0 < b) (hp0 : 0 < p) (hq0 : 0 < q)
    (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankDifferentMoment d
        (dGe4EndpointPairDistribution d s b p q false) =
      b*(b-1)*(p^2+q^2) + 2*b^2*p*q := by
  unfold dGe4RankDifferentMoment
  rw [firstMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq,
    secondMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq]
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  norm_num
  have hle :
      ((B+1)*(P+1)*((P+1)-1) + (B+1)*(Q+1)*((Q+1)-1)) +
          ((B+1)*(P+1) + (B+1)*(Q+1)) ≤
        ((B+1)*(P+1) + (B+1)*(Q+1)) *
          ((B+1)*(P+1) + (B+1)*(Q+1)) := by
    simp only [Nat.succ_sub_one]
    rw [show ((B+1)*(P+1) + (B+1)*(Q+1)) *
          ((B+1)*(P+1) + (B+1)*(Q+1)) =
        ((B+1)*(P+1)*((P+1)-1) + (B+1)*(Q+1)*((Q+1)-1)) +
          ((B+1)*(P+1) + (B+1)*(Q+1)) +
          ((B+1)*B*((P+1)^2+(Q+1)^2) + 2*(B+1)^2*(P+1)*(Q+1)) by
            simp only [Nat.add_sub_cancel_right]
            ring]
    simp only [Nat.add_sub_cancel_right]
    omega
  simp only [Nat.succ_sub_one, ← Nat.mul_assoc] at hle ⊢
  apply (Nat.sub_eq_iff_eq_add' hle).2
  ring

/-- The false-endpoint pair degeneracy equation after cancellation of the
positive factor `b*s*d`: every exceptional scale satisfies a linear equation. -/
theorem endpointPair_false_degenerate_linear
    {d s b p q : Nat} (hd : 1 < d) (hs : 1 < s) (hb0 : 0 < b) (h2b : 2*b < s)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (hdeg : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s b p q false)) :
      d*(s-1)*(p*(p-1)+q*(q-1)) + (d-1)*(p^2+q^2) =
        b*(d-1)*(p+q)^2 := by
  unfold DGe4RankMomentNondegenerate at hdeg
  rw [not_ne_iff,
    secondMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq,
    differentMoment_dGe4EndpointPairDistribution_false hb0 hp0 hq0 hpd hqd hpq]
      at hdeg
  norm_num at hdeg
  have hpos : 0 < b*s*d := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (b*s*d) * (d*(s-1)*(p*(p-1)+q*(q-1)) + (d-1)*(p^2+q^2)) =
        (b*(p*(p-1)) + b*(q*(q-1))) * (s*(s-1)*d^2) +
          (b*s*d) * ((d-1)*(p^2+q^2)) := by ring
    _ = (b*(b-1)*(p^2+q^2) + 2*b^2*p*q) * (s*d*(d-1)) +
          (b*s*d) * ((d-1)*(p^2+q^2)) := by rw [hdeg]
    _ = (b*s*d) * (b*(d-1)*(p+q)^2) := by
      obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
      obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
      obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
      simp only [Nat.succ_eq_add_one, Nat.succ_sub_one] at *
      ring

/-- For fixed zero-endpoint pair ranks, at most one positive scale is degenerate. -/
theorem endpointPair_false_degenerate_scale_unique
    {d s b c p q : Nat} (hd : 1 < d) (hs : 1 < s)
    (hb0 : 0 < b) (h2b : 2*b < s) (hc0 : 0 < c) (h2c : 2*c < s)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s b p q false))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s c p q false)) : b = c := by
  have hb := endpointPair_false_degenerate_linear hd hs hb0 h2b hp0 hq0 hpd hqd hpq hb
  have hc := endpointPair_false_degenerate_linear hd hs hc0 h2c hp0 hq0 hpd hqd hpq hc
  have hp : 0 < (d-1)*(p+q)^2 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  apply Nat.eq_of_mul_eq_mul_right hp
  simpa [Nat.mul_assoc] using hb.symm.trans hc

/-- Different-block moment for a `d`-endpoint pair. -/
theorem differentMoment_dGe4EndpointPairDistribution_true
    {d s b p q : Nat} (hb0 : 0 < b) (h2b : 2*b < s)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q) :
    dGe4RankDifferentMoment d
        (dGe4EndpointPairDistribution d s b p q true) =
      (s-2*b)*((s-2*b)-1)*d^2 + 2*(s-2*b)*b*d*(p+q) +
        b*(b-1)*(p^2+q^2) + 2*b^2*p*q := by
  unfold dGe4RankDifferentMoment
  rw [firstMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq,
    secondMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq]
  norm_num
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have ha : 0 < s - 2 * (B+1) := by omega
  obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [hA]
  simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
  have hid :
      (((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1)) *
          ((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1))) =
        ((A+1)*((D+1)*D) + (B+1)*((P+1)*P) + (B+1)*((Q+1)*Q)) +
          ((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1)) +
          ((A+1)*A*(D+1)^2 + 2*(A+1)*(B+1)*(D+1)*((P+1)+(Q+1)) +
            (B+1)*B*((P+1)^2+(Q+1)^2) + 2*(B+1)^2*(P+1)*(Q+1)) := by ring
  have hle :
      (A+1)*((D+1)*D) + (B+1)*((P+1)*P) + (B+1)*((Q+1)*Q) +
          ((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1)) ≤
        ((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1)) *
          ((A+1)*(D+1) + (B+1)*(P+1) + (B+1)*(Q+1)) := by
    rw [hid]
    omega
  simp only [← Nat.mul_assoc] at hle ⊢
  apply (Nat.sub_eq_iff_eq_add' hle).2
  ring

/-- The `d`-endpoint degeneracy equation is the zero-endpoint linear equation
for the complementary ranks. -/
theorem endpointPair_true_degenerate_linear
    {d s b p q : Nat} (hd : 1 < d) (hs : 1 < s) (hb0 : 0 < b) (h2b : 2*b < s)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (hdeg : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s b p q true)) :
      d*(s-1)*((d-p)*((d-p)-1)+(d-q)*((d-q)-1)) +
          (d-1)*((d-p)^2+(d-q)^2) =
        b*(d-1)*((d-p)+(d-q))^2 := by
  unfold DGe4RankMomentNondegenerate at hdeg
  rw [not_ne_iff,
    secondMoment_dGe4EndpointPairDistribution hp0 hq0 hpd hqd hpq,
    differentMoment_dGe4EndpointPairDistribution_true hb0 h2b hp0 hq0 hpd hqd hpq]
      at hdeg
  norm_num at hdeg
  have hpos : 0 < b*s*d := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hid :
      (b*s*d) *
          (d*(s-1)*((d-p)*((d-p)-1)+(d-q)*((d-q)-1)) +
            (d-1)*((d-p)^2+(d-q)^2)) +
        ((s-2*b)*((s-2*b)-1)*d^2 + 2*(s-2*b)*b*d*(p+q) +
          b*(b-1)*(p^2+q^2) + 2*b^2*p*q) * (s*d*(d-1)) =
      ((s-2*b)*(d*(d-1)) + b*(p*(p-1)) + b*(q*(q-1))) *
          (s*(s-1)*d^2) +
        (b*s*d) * (b*(d-1)*((d-p)+(d-q))^2) := by
    obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
    have ha : 0 < s - 2*(B+1) := by omega
    obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rcases lt_or_gt_of_ne hpq with hpql | hqpl
    · obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hpql)
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
      subst q
      obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hqd)
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      subst d
      have hsval : s = 2*(B+1)+(A+1) := by omega
      rw [hsval]
      have hsm : 2*(B+1)+(A+1)-2*(B+1) = A+1 := by omega
      have hs1 : 2*(B+1)+(A+1)-1 = 2*(B+1)+A := by omega
      have hq1 : (P+1)+(K'+1)-1 = P+K'+1 := by omega
      have hd1 : ((P+1)+(K'+1))+(L'+1)-1 = P+K'+L'+2 := by omega
      have hdp : ((P+1)+(K'+1))+(L'+1)-(P+1) = K'+L'+2 := by omega
      have hdpm : K'+L'+2-1 = K'+L'+1 := by omega
      have hdq : ((P+1)+(K'+1))+(L'+1)-((P+1)+(K'+1)) = L'+1 := by omega
      simp only [hsm, hs1, Nat.add_sub_cancel_right, hq1, hd1, hdp, hdpm, hdq,
        Nat.succ_eq_add_one, Nat.succ_sub_one]
      ring
    · obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hqpl)
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      obtain ⟨Q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
      subst p
      obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hpd)
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      subst d
      have hsval : s = 2*(B+1)+(A+1) := by omega
      rw [hsval]
      have hsm : 2*(B+1)+(A+1)-2*(B+1) = A+1 := by omega
      have hs1 : 2*(B+1)+(A+1)-1 = 2*(B+1)+A := by omega
      have hp1 : (Q+1)+(K'+1)-1 = Q+K'+1 := by omega
      have hd1 : ((Q+1)+(K'+1))+(L'+1)-1 = Q+K'+L'+2 := by omega
      have hdq : ((Q+1)+(K'+1))+(L'+1)-(Q+1) = K'+L'+2 := by omega
      have hdqm : K'+L'+2-1 = K'+L'+1 := by omega
      have hdp : ((Q+1)+(K'+1))+(L'+1)-((Q+1)+(K'+1)) = L'+1 := by omega
      simp only [hsm, hs1, Nat.add_sub_cancel_right, hp1, hd1, hdq, hdqm, hdp,
        Nat.succ_eq_add_one, Nat.succ_sub_one]
      ring
  rw [hdeg] at hid
  omega

/-- For fixed ranks, at most one positive scale of a `d`-endpoint pair is degenerate. -/
theorem endpointPair_true_degenerate_scale_unique
    {d s b c p q : Nat} (hd : 1 < d) (hs : 1 < s)
    (hb0 : 0 < b) (h2b : 2*b < s) (hc0 : 0 < c) (h2c : 2*c < s)
    (hp0 : 0 < p) (hq0 : 0 < q) (hpd : p < d) (hqd : q < d) (hpq : p ≠ q)
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s b p q true))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointPairDistribution d s c p q true)) : b = c := by
  have hb := endpointPair_true_degenerate_linear hd hs hb0 h2b hp0 hq0 hpd hqd hpq hb
  have hc := endpointPair_true_degenerate_linear hd hs hc0 h2c hp0 hq0 hpd hqd hpq hc
  have hp : 0 < (d-1)*((d-p)+(d-q))^2 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  apply Nat.eq_of_mul_eq_mul_right hp
  simpa [Nat.mul_assoc] using hb.symm.trans hc

/-- One interior rank, with multiplicity `b`, and the remaining mass at the
chosen endpoint.  This is the arithmetic model for both tagged singleton banks. -/
def dGe4EndpointSingleDistribution
    (d s b p : Nat) (side : Bool) : Fin (d + 1) → Nat := fun k =>
  if side = false ∧ k.1 = 0 then s - b
  else if side = true ∧ k.1 = d then s - b
  else if k.1 = p then b else 0

private theorem endpointSingle_point_decomposition
    {d s b p : Nat} {side : Bool} (hp0 : 0 < p) (hpd : p < d)
    (k : Fin (d + 1)) :
    dGe4EndpointSingleDistribution d s b p side k =
      (if k.1 = (if side then d else 0) then s - b else 0) +
      (if k.1 = p then b else 0) := by
  cases side <;> simp only [dGe4EndpointSingleDistribution, Bool.false_eq_true,
    Bool.true_eq_false, false_and, true_and, ↓reduceIte] <;>
    split_ifs <;> simp_all <;> omega

/-- First moment of an endpoint-single distribution. -/
theorem firstMoment_dGe4EndpointSingleDistribution
    {d s b p : Nat} {side : Bool} (hp0 : 0 < p) (hpd : p < d) :
    dGe4RankFirstMoment d (dGe4EndpointSingleDistribution d s b p side) =
      (s-b) * (if side then d else 0) + b*p := by
  classical
  unfold dGe4RankFirstMoment
  simp_rw [endpointSingle_point_decomposition hp0 hpd,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [tagged_sum_ite_val_eq (show (if side then d else 0) < d+1 by split <;> omega),
    tagged_sum_ite_val_eq (by omega : p < d+1)]

/-- Second falling moment of an endpoint-single distribution. -/
theorem secondMoment_dGe4EndpointSingleDistribution
    {d s b p : Nat} {side : Bool} (hp0 : 0 < p) (hpd : p < d) :
    dGe4RankSecondFallingMoment d (dGe4EndpointSingleDistribution d s b p side) =
      (s-b) * ((if side then d else 0) * ((if side then d else 0)-1)) +
        b*(p*(p-1)) := by
  classical
  unfold dGe4RankSecondFallingMoment
  simp_rw [endpointSingle_point_decomposition hp0 hpd,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [tagged_sum_ite_val_eq (show (if side then d else 0) < d+1 by split <;> omega),
    tagged_sum_ite_val_eq (by omega : p < d+1)]
  cases side <;> rfl

/-- The zero-endpoint single model is the existing zero-rank model. -/
theorem dGe4EndpointSingleDistribution_false_eq_zeroRank
    (d s b p : Nat) :
    dGe4EndpointSingleDistribution d s b p false =
      dGe4ZeroRankDistribution d s b p := by
  funext k
  simp [dGe4EndpointSingleDistribution, dGe4ZeroRankDistribution]

/-- Zero-endpoint singleton degeneracy is linear in its scale. -/
theorem endpointSingle_false_degenerate_iff_linear
    {d s b p : Nat} (hd : 1 < d) (hs : 1 < s) (hb0 : 0 < b) (hbs : b < s)
    (hp0 : 0 < p) (hpd : p < d) :
    ¬ DGe4RankMomentNondegenerate d s
        (dGe4EndpointSingleDistribution d s b p false) ↔
      (p-1)*(s-1)*d = (b-1)*p*(d-1) := by
  rw [dGe4EndpointSingleDistribution_false_eq_zeroRank]
  exact zeroRank_degenerate_iff_linear (by omega) hs hb0 hbs hp0 (by omega)

/-- For a fixed zero-endpoint rank, a degenerate positive scale is unique. -/
theorem endpointSingle_false_degenerate_scale_unique
    {d s b c p : Nat} (hd : 1 < d) (hs : 1 < s)
    (hb0 : 0 < b) (hbs : b < s) (hc0 : 0 < c) (hcs : c < s)
    (hp0 : 0 < p) (hpd : p < d)
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointSingleDistribution d s b p false))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointSingleDistribution d s c p false)) : b = c := by
  rw [dGe4EndpointSingleDistribution_false_eq_zeroRank] at hb hc
  exact zeroRank_degenerate_parameter_injective hd hs hb0 hbs hc0 hcs hp0
    (by omega) hb hc

/-- Different-block moment for a `d`-endpoint singleton. -/
theorem differentMoment_dGe4EndpointSingleDistribution_true
    {d s b p : Nat} (hb0 : 0 < b) (hbs : b < s)
    (hp0 : 0 < p) (hpd : p < d) :
    dGe4RankDifferentMoment d
        (dGe4EndpointSingleDistribution d s b p true) =
      (s-b)*((s-b)-1)*d^2 + 2*(s-b)*b*d*p + b*(b-1)*p^2 := by
  unfold dGe4RankDifferentMoment
  rw [firstMoment_dGe4EndpointSingleDistribution hp0 hpd,
    secondMoment_dGe4EndpointSingleDistribution hp0 hpd]
  norm_num
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have ha : 0 < s-(B+1) := by omega
  obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [hA]
  simp only [Nat.succ_eq_add_one, Nat.succ_sub_one]
  have hid :
      ((A+1)*(D+1) + (B+1)*(P+1)) * ((A+1)*(D+1) + (B+1)*(P+1)) =
        ((A+1)*((D+1)*D) + (B+1)*((P+1)*P)) +
          ((A+1)*(D+1) + (B+1)*(P+1)) +
          ((A+1)*A*(D+1)^2 + 2*(A+1)*(B+1)*(D+1)*(P+1) +
            (B+1)*B*(P+1)^2) := by ring
  have hle :
      (A+1)*((D+1)*D) + (B+1)*((P+1)*P) +
          ((A+1)*(D+1) + (B+1)*(P+1)) ≤
        ((A+1)*(D+1) + (B+1)*(P+1)) *
          ((A+1)*(D+1) + (B+1)*(P+1)) := by
    rw [hid]
    omega
  simp only [← Nat.mul_assoc] at hle ⊢
  apply (Nat.sub_eq_iff_eq_add' hle).2
  ring

set_option maxHeartbeats 800000 in
/-- The `d`-endpoint singleton degeneracy equation is the zero-endpoint
linear equation at the complementary rank. -/
theorem endpointSingle_true_degenerate_linear
    {d s b p : Nat} (hd : 1 < d) (hs : 1 < s) (hb0 : 0 < b) (hbs : b < s)
    (hp0 : 0 < p) (hpd : p < d)
    (hdeg : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointSingleDistribution d s b p true)) :
      (d-p-1)*(s-1)*d = (b-1)*(d-p)*(d-1) := by
  unfold DGe4RankMomentNondegenerate at hdeg
  rw [not_ne_iff, secondMoment_dGe4EndpointSingleDistribution hp0 hpd,
    differentMoment_dGe4EndpointSingleDistribution_true hb0 hbs hp0 hpd] at hdeg
  norm_num at hdeg
  have hpos : 0 < b*s*d*(d-p) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb0 (by omega)) (by omega)) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hid :
      (b*s*d*(d-p)) * ((d-p-1)*(s-1)*d) +
        ((s-b)*((s-b)-1)*d^2 + 2*(s-b)*b*d*p + b*(b-1)*p^2) *
          (s*d*(d-1)) =
      ((s-b)*(d*(d-1)) + b*(p*(p-1))) * (s*(s-1)*d^2) +
        (b*s*d*(d-p)) * ((b-1)*(d-p)*(d-1)) := by
    obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
    have ha : 0 < s-(B+1) := by omega
    obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
    obtain ⟨U, hU⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hpd)
    obtain ⟨U', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0)
    subst d
    have hsval : s = (B+1)+(A+1) := by omega
    rw [hsval]
    have hsm : (B+1)+(A+1)-(B+1) = A+1 := by omega
    have hsmm : (B+1)+(A+1)-(B+1)-1 = A := by omega
    have hs1 : (B+1)+(A+1)-1 = B+A+1 := by omega
    have hdp : (P+1)+(U'+1)-(P+1) = U'+1 := by omega
    have hdpm : (P+1)+(U'+1)-(P+1)-1 = U' := by omega
    have hd1 : (P+1)+(U'+1)-1 = P+U'+1 := by omega
    simp only [hsm, hsmm, hs1, hdp, hdpm, hd1,
      Nat.succ_eq_add_one, Nat.succ_sub_one]
    ring
  rw [hdeg] at hid
  omega

/-- For a fixed `d`-endpoint rank, a degenerate positive scale is unique. -/
theorem endpointSingle_true_degenerate_scale_unique
    {d s b c p : Nat} (hd : 1 < d) (hs : 1 < s)
    (hb0 : 0 < b) (hbs : b < s) (hc0 : 0 < c) (hcs : c < s)
    (hp0 : 0 < p) (hpd : p < d)
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointSingleDistribution d s b p true))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4EndpointSingleDistribution d s c p true)) : b = c := by
  have hb := endpointSingle_true_degenerate_linear hd hs hb0 hbs hp0 hpd hb
  have hc := endpointSingle_true_degenerate_linear hd hs hc0 hcs hp0 hpd hc
  have hpos : 0 < (d-p)*(d-1) := Nat.mul_pos (by omega) (by omega)
  have : b-1 = c-1 := Nat.eq_of_mul_eq_mul_right hpos (by
    simpa [Nat.mul_assoc] using hb.symm.trans hc)
  omega

private def singleTaggedIndex {d s : Nat} (side : Bool) (r : Fin (d-1))
    (b : Fin (s-1)) : DGe4TaggedIndex d s :=
  ⟨side, ⟨Sum.inl r, b⟩⟩

/-- A tagged singleton is exactly the endpoint-single arithmetic model. -/
theorem dGe4TaggedDistribution_single_eq_endpointSingle
    {d s : Nat} (side : Bool) (r : Fin (d-1)) (b : Fin (s-1)) :
    dGe4TaggedDistribution d s (singleTaggedIndex side r b) =
      dGe4EndpointSingleDistribution d s (b.1+1) (r.1+1) side := by
  funext k
  have hex :
      (∃ q ∈ ({r} : Finset (Fin (d-1))), k.1 = q.1 + 1) ↔
        k.1 = r.1 + 1 := by
    constructor
    · rintro ⟨q, hq, hk⟩
      have hqr : q = r := by simpa using hq
      simpa [hqr] using hk
    · intro hk
      exact ⟨r, by simp, hk⟩
  simp only [dGe4TaggedDistribution, singleTaggedIndex, dGe4ShapeWeight,
    dGe4TaggedScale, dGe4TaggedInteriorMultiplicity, dGe4ShapeSupport,
    dGe4EndpointSingleDistribution]
  simp only [one_mul, hex]

/-- First and second moments for a tagged singleton (both endpoint tags). -/
theorem moments_dGe4TaggedDistribution_single
    {d s : Nat} (hd : 4 ≤ d) (side : Bool) (r : Fin (d-1)) (b : Fin (s-1)) :
    dGe4RankFirstMoment d
        (dGe4TaggedDistribution d s (singleTaggedIndex side r b)) =
      (s-(b.1+1))*(if side then d else 0) + (b.1+1)*(r.1+1) ∧
    dGe4RankSecondFallingMoment d
        (dGe4TaggedDistribution d s (singleTaggedIndex side r b)) =
      (s-(b.1+1))*((if side then d else 0)*((if side then d else 0)-1)) +
        (b.1+1)*((r.1+1)*r.1) := by
  rw [dGe4TaggedDistribution_single_eq_endpointSingle]
  constructor
  · apply firstMoment_dGe4EndpointSingleDistribution <;> omega
  · convert secondMoment_dGe4EndpointSingleDistribution
      (d := d) (s := s) (b := b.1+1) (p := r.1+1) (side := side)
      (by omega) (by omega) using 1 <;> omega

/-- Singleton scales are unique for either endpoint tag. -/
theorem dGe4TaggedDistribution_single_fixed_tag_scale_unique
    {d s : Nat} (hd : 1 < d) (hs : 1 < s) (side : Bool) (r : Fin (d-1))
    (b c : Fin (s-1))
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s (singleTaggedIndex side r b)))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s (singleTaggedIndex side r c))) : b = c := by
  apply Fin.ext
  cases side
  · rw [dGe4TaggedDistribution_single_eq_endpointSingle] at hb hc
    have h := endpointSingle_false_degenerate_scale_unique hd hs
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb hc
    omega
  · rw [dGe4TaggedDistribution_single_eq_endpointSingle] at hb hc
    have h := endpointSingle_true_degenerate_scale_unique hd hs
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb hc
    omega

private def pairTaggedIndex {d s : Nat} (side : Bool) (P : DGe4InteriorPair d)
    (b : Fin ((s-1)/2)) : DGe4TaggedIndex d s :=
  ⟨side, ⟨Sum.inr P, b⟩⟩

/-- On a displayed two-element support, the tagged vector is exactly the
existing polymorphic endpoint-pair model. -/
theorem dGe4TaggedDistribution_pair_eq_endpointPair
    {d s : Nat} (side : Bool) (p q : Fin (d-1)) (hpq : p ≠ q)
    (b : Fin ((s-1)/2)) :
    dGe4TaggedDistribution d s
        (pairTaggedIndex side ⟨{p,q}, by simp [hpq]⟩ b) =
      dGe4EndpointPairDistribution d s (b.1+1) (p.1+1) (q.1+1) side := by
  funext k
  have hex :
      (∃ r ∈ ({p,q} : Finset (Fin (d-1))), k.1 = r.1 + 1) ↔
        k.1 = p.1 + 1 ∨ k.1 = q.1 + 1 := by
    constructor
    · rintro ⟨r, hr, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp_all
    · rintro (hk | hk)
      · exact ⟨p, by simp, hk⟩
      · exact ⟨q, by simp, hk⟩
  simp only [dGe4TaggedDistribution, pairTaggedIndex, dGe4ShapeWeight,
    dGe4TaggedScale, dGe4TaggedInteriorMultiplicity, dGe4ShapeSupport,
    dGe4EndpointPairDistribution]
  simp only [hex]

/-- First and second moments for every unordered interior pair. -/
theorem moments_dGe4TaggedDistribution_pair
    {d s : Nat} (hd : 4 ≤ d) (side : Bool) (p q : Fin (d-1)) (hpq : p ≠ q)
    (b : Fin ((s-1)/2)) :
    dGe4RankFirstMoment d
        (dGe4TaggedDistribution d s
          (pairTaggedIndex side ⟨{p,q}, by simp [hpq]⟩ b)) =
      (s-2*(b.1+1))*(if side then d else 0) +
        (b.1+1)*(p.1+1) + (b.1+1)*(q.1+1) ∧
    dGe4RankSecondFallingMoment d
        (dGe4TaggedDistribution d s
          (pairTaggedIndex side ⟨{p,q}, by simp [hpq]⟩ b)) =
      (s-2*(b.1+1))*((if side then d else 0)*((if side then d else 0)-1)) +
        (b.1+1)*((p.1+1)*p.1) + (b.1+1)*((q.1+1)*q.1) := by
  rw [dGe4TaggedDistribution_pair_eq_endpointPair (hpq := hpq)]
  constructor
  · apply firstMoment_dGe4EndpointPairDistribution <;> omega
  · convert secondMoment_dGe4EndpointPairDistribution
      (d := d) (s := s) (b := b.1+1) (p := p.1+1) (q := q.1+1)
      (side := side) (by omega) (by omega) (by omega) (by omega)
      (fun h => hpq (Fin.ext (by omega))) using 1 <;> omega

/-- Pair scales are unique for a fixed endpoint and arbitrary fixed unordered
rank pair; no distance case split is used. -/
theorem dGe4TaggedDistribution_pair_fixed_tag_scale_unique
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) (side : Bool)
    (P : DGe4InteriorPair d) (b c : Fin ((s-1)/2))
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s (pairTaggedIndex side P b)))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s (pairTaggedIndex side P c))) : b = c := by
  rcases Finset.card_eq_two.mp P.2 with ⟨p, q, hpq, hP⟩
  apply Fin.ext
  have hPeq : P = ⟨{p,q}, by simp [hpq]⟩ := Subtype.ext hP
  subst P
  rw [dGe4TaggedDistribution_pair_eq_endpointPair (hpq := hpq)] at hb hc
  cases side
  · have h := endpointPair_false_degenerate_scale_unique (d := d) (s := s)
      (b := b.1+1) (c := c.1+1) (p := p.1+1) (q := q.1+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (fun h => hpq (Fin.ext (by omega))) hb hc
    omega
  · have h := endpointPair_true_degenerate_scale_unique (d := d) (s := s)
      (b := b.1+1) (c := c.1+1) (p := p.1+1) (q := q.1+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (fun h => hpq (Fin.ext (by omega))) hb hc
    omega

/-- Unified exceptional-scale uniqueness for singleton or arbitrary pair support. -/
theorem dGe4TaggedDistribution_fixed_tag_shape_scale_unique
    {d s : Nat} (hd : 4 ≤ d) (hs : 2 ≤ s) (side : Bool)
    (shape : DGe4AnchorShape d) (b c : Fin (dGe4AnchorScaleCount s shape))
    (hb : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s ⟨side, shape, b⟩))
    (hc : ¬ DGe4RankMomentNondegenerate d s
      (dGe4TaggedDistribution d s ⟨side, shape, c⟩)) : b = c := by
  rcases shape with r | P
  · exact dGe4TaggedDistribution_single_fixed_tag_scale_unique
      (by omega) (by omega) side r b c hb hc
  · exact dGe4TaggedDistribution_pair_fixed_tag_scale_unique hd hs side P b c hb hc

def dGe4FirstAdjacentPair4 : DGe4InteriorPair 4 :=
  ⟨{(⟨0, by omega⟩ : Fin (4 - 1)), (⟨1, by omega⟩ : Fin (4 - 1))}, by
    exact Finset.card_pair (Fin.ne_of_val_ne (by norm_num))⟩

def dGe4FirstAdjacentPair7 : DGe4InteriorPair 7 :=
  ⟨{(⟨0, by omega⟩ : Fin (7 - 1)), (⟨1, by omega⟩ : Fin (7 - 1))}, by
    exact Finset.card_pair (Fin.ne_of_val_ne (by norm_num))⟩

/-- At the first adjacent anchor for `(d,s) = (4,20)`, neither endpoint tag
has an exceptional scale. -/
theorem dGe4TaggedDistribution_firstAdjacent_nondegenerate_4_20
    (side : Bool) (b : Fin ((20 - 1) / 2)) :
    DGe4RankMomentNondegenerate 4 20
      (dGe4TaggedDistribution 4 20
        (pairTaggedIndex side dGe4FirstAdjacentPair4 b)) := by
  unfold dGe4FirstAdjacentPair4
  rw [dGe4TaggedDistribution_pair_eq_endpointPair
    (hpq := Fin.ne_of_val_ne (by norm_num))]
  intro hdeg
  cases side
  · have hdeg' : ¬ DGe4RankMomentNondegenerate 4 20
      (dGe4EndpointPairDistribution 4 20 (b.1 + 1) 1 2 false) := by
      unfold DGe4RankMomentNondegenerate
      rw [not_ne_iff]
      simpa using hdeg
    have hb := b.isLt
    norm_num at hb
    have hb' : b.1 ≤ 8 := by omega
    have hlin := endpointPair_false_degenerate_linear
      (d := 4) (s := 20) (b := b.1 + 1) (p := 1) (q := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hdeg'
    norm_num at hlin
    omega
  · have hdeg' : ¬ DGe4RankMomentNondegenerate 4 20
      (dGe4EndpointPairDistribution 4 20 (b.1 + 1) 1 2 true) := by
      unfold DGe4RankMomentNondegenerate
      rw [not_ne_iff]
      simpa using hdeg
    have hb := b.isLt
    norm_num at hb
    have hb' : b.1 ≤ 8 := by omega
    have hlin := endpointPair_true_degenerate_linear
      (d := 4) (s := 20) (b := b.1 + 1) (p := 1) (q := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hdeg'
    norm_num at hlin
    omega

/-- At the first adjacent anchor for `(d,s) = (7,8)`, neither endpoint tag
has an exceptional scale. -/
theorem dGe4TaggedDistribution_firstAdjacent_nondegenerate_7_8
    (side : Bool) (b : Fin ((8 - 1) / 2)) :
    DGe4RankMomentNondegenerate 7 8
      (dGe4TaggedDistribution 7 8
        (pairTaggedIndex side dGe4FirstAdjacentPair7 b)) := by
  unfold dGe4FirstAdjacentPair7
  rw [dGe4TaggedDistribution_pair_eq_endpointPair
    (hpq := Fin.ne_of_val_ne (by norm_num))]
  intro hdeg
  cases side
  · have hdeg' : ¬ DGe4RankMomentNondegenerate 7 8
      (dGe4EndpointPairDistribution 7 8 (b.1 + 1) 1 2 false) := by
      unfold DGe4RankMomentNondegenerate
      rw [not_ne_iff]
      simpa using hdeg
    have hb := b.isLt
    norm_num at hb
    have hb' : b.1 ≤ 8 := by omega
    have hlin := endpointPair_false_degenerate_linear
      (d := 7) (s := 8) (b := b.1 + 1) (p := 1) (q := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hdeg'
    norm_num at hlin
    omega
  · have hdeg' : ¬ DGe4RankMomentNondegenerate 7 8
      (dGe4EndpointPairDistribution 7 8 (b.1 + 1) 1 2 true) := by
      unfold DGe4RankMomentNondegenerate
      rw [not_ne_iff]
      simpa using hdeg
    have hb := b.isLt
    norm_num at hb
    have hb' : b.1 ≤ 8 := by omega
    have hlin := endpointPair_true_degenerate_linear
      (d := 7) (s := 8) (b := b.1 + 1) (p := 1) (q := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hdeg'
    norm_num at hlin
    omega

end BooleanQ2.DanusTransitive
