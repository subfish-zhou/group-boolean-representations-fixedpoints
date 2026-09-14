import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4MomentFamily

/-!
# Explicit nondegenerate rank-distribution families

Arithmetic certificates for the two endpoint-supported families used in the
actual `d ≥ 4` block system.  The definitions are rank distributions, rather
than replacement-action packets.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

/-- `s-b` empty blocks and `b` blocks of rank `r`. -/
def dGe4ZeroRankDistribution (d s b r : Nat) : Fin (d + 1) → Nat :=
  fun k => if k.1 = 0 then s - b else if k.1 = r then b else 0

@[simp] theorem dGe4ZeroRankDistribution_zero (d s b r : Nat) :
    dGe4ZeroRankDistribution d s b r ⟨0, Nat.zero_lt_succ d⟩ = s - b := by
  simp [dGe4ZeroRankDistribution]

private theorem sum_ite_val_eq {d r : Nat} (hr : r < d + 1) (f : Fin (d+1) → Nat) :
    (∑ k : Fin (d+1), if k.1 = r then f k else 0) = f ⟨r, hr⟩ := by
  classical
  let a : Fin (d + 1) := ⟨r, hr⟩
  have hsum := Finset.sum_eq_single_of_mem (s := Finset.univ)
    (f := fun k => if k.1 = r then f k else 0) a (by simp)
    (fun k _ hne => by
      by_cases hk : k.1 = r
      · exact (hne (Fin.ext hk)).elim
      · simp [hk])
  simpa [a] using hsum

/-- Exact admissibility of the `{0,r}` distribution. -/
theorem sum_dGe4ZeroRankDistribution
    {d s b r : Nat} (hb : b ≤ s) (hr0 : 0 < r) (hrd : r ≤ d) :
    ∑ k, dGe4ZeroRankDistribution d s b r k = s := by
  classical
  have hr : r < d + 1 := by omega
  have hpoint : ∀ k : Fin (d + 1), dGe4ZeroRankDistribution d s b r k =
      (if k.1 = 0 then s - b else 0) + (if k.1 = r then b else 0) := by
    intro k
    simp only [dGe4ZeroRankDistribution]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
      omega
    · simp [hk0]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_ite_val_eq (Nat.zero_lt_succ d) (fun _ => s-b),
    sum_ite_val_eq hr (fun _ => b)]
  omega

/-- First moment of the `{0,r}` family. -/
theorem firstMoment_dGe4ZeroRankDistribution
    {d s b r : Nat} (hr0 : 0 < r) (hrd : r ≤ d) :
    dGe4RankFirstMoment d (dGe4ZeroRankDistribution d s b r) = b * r := by
  classical
  unfold dGe4RankFirstMoment
  have hr : r < d + 1 := by omega
  have hpoint : ∀ k : Fin (d + 1),
      dGe4ZeroRankDistribution d s b r k * k.1 =
        if k.1 = r then b * k.1 else 0 := by
    intro k
    simp only [dGe4ZeroRankDistribution]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hkr : k.1 = r <;> simp [hk0, hkr] <;> omega
  simp_rw [hpoint]
  rw [sum_ite_val_eq hr]

/-- Second falling moment of the `{0,r}` family. -/
theorem secondMoment_dGe4ZeroRankDistribution
    {d s b r : Nat} (hr0 : 0 < r) (hrd : r ≤ d) :
    dGe4RankSecondFallingMoment d (dGe4ZeroRankDistribution d s b r) =
      b * (r * (r - 1)) := by
  classical
  unfold dGe4RankSecondFallingMoment
  have hr : r < d + 1 := by omega
  have hpoint : ∀ k : Fin (d + 1),
      dGe4ZeroRankDistribution d s b r k * (k.1 * (k.1 - 1)) =
        if k.1 = r then b * (k.1 * (k.1 - 1)) else 0 := by
    intro k
    simp only [dGe4ZeroRankDistribution]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hkr : k.1 = r <;> simp [hk0, hkr] <;> omega
  simp_rw [hpoint]
  rw [sum_ite_val_eq hr]

/-- Different-block moment for the `{0,r}` distribution. -/
theorem differentMoment_dGe4ZeroRankDistribution
    {d s b r : Nat} (hb0 : 0 < b) (hr0 : 0 < r) (hrd : r ≤ d) :
    dGe4RankDifferentMoment d (dGe4ZeroRankDistribution d s b r) =
      b * (b - 1) * r ^ 2 := by
  unfold dGe4RankDifferentMoment
  rw [firstMoment_dGe4ZeroRankDistribution hr0 hrd,
    secondMoment_dGe4ZeroRankDistribution hr0 hrd]
  cases b with
  | zero => omega
  | succ b =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one]
      have hid : (b + 1) * (r + 1) * ((b + 1) * (r + 1)) =
          (b + 1) * ((r + 1) * r) + (b + 1) * (r + 1) +
            (b + 1) * b * (r + 1) ^ 2 := by ring
      have hle : (b + 1) * ((r + 1) * r) + (b + 1) * (r + 1) ≤
          (b + 1) * (r + 1) * ((b + 1) * (r + 1)) := by
        rw [hid]
        omega
      apply (Nat.sub_eq_iff_eq_add' hle).2
      rw [hid]

/-- The exact cancellation advertised for endpoint-supported distributions.
The left side is the moment-degeneracy equation; after cancelling the positive
factor `b*r*s*d`, only a linear equation in `b` remains. -/
theorem zeroRank_degenerate_iff_linear
    {d s b r : Nat} (hd : 0 < d) (hs : 1 < s) (hb0 : 0 < b) (hbs : b < s)
    (hr0 : 0 < r) (hrd : r ≤ d) :
    ¬ DGe4RankMomentNondegenerate d s (dGe4ZeroRankDistribution d s b r) ↔
      (r - 1) * (s - 1) * d = (b - 1) * r * (d - 1) := by
  unfold DGe4RankMomentNondegenerate
  rw [not_ne_iff, secondMoment_dGe4ZeroRankDistribution hr0 hrd,
    differentMoment_dGe4ZeroRankDistribution hb0 hr0 hrd]
  have hp : 0 < b * r * s * d := by positivity
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      (b * r * s * d) * ((r - 1) * (s - 1) * d) =
          (b * (r * (r - 1))) * (s * (s - 1) * d ^ 2) := by ring
      _ = (b * (b - 1) * r ^ 2) * (s * d * (d - 1)) := h
      _ = (b * r * s * d) * ((b - 1) * r * (d - 1)) := by ring
  · intro h
    calc
      (b * (r * (r - 1))) * (s * (s - 1) * d ^ 2) =
          (b * r * s * d) * ((r - 1) * (s - 1) * d) := by ring
      _ = (b * r * s * d) * ((b - 1) * r * (d - 1)) := by rw [h]
      _ = (b * (b - 1) * r ^ 2) * (s * d * (d - 1)) := by ring

/-- For fixed `r`, at most one endpoint count is degenerate. -/
theorem zeroRank_degenerate_parameter_injective
    {d s r b c : Nat} (hd : 1 < d) (hs : 1 < s)
    (hb0 : 0 < b) (hbs : b < s) (hc0 : 0 < c) (hcs : c < s)
    (hr0 : 0 < r) (hrd : r ≤ d)
    (hb : ¬ DGe4RankMomentNondegenerate d s (dGe4ZeroRankDistribution d s b r))
    (hc : ¬ DGe4RankMomentNondegenerate d s (dGe4ZeroRankDistribution d s c r)) : b = c := by
  rw [zeroRank_degenerate_iff_linear (by omega) hs hb0 hbs hr0 hrd] at hb
  rw [zeroRank_degenerate_iff_linear (by omega) hs hc0 hcs hr0 hrd] at hc
  have hd1 : 0 < d - 1 := by omega
  have hp : 0 < r * (d - 1) := Nat.mul_pos hr0 hd1
  have heq : (b - 1) * (r * (d - 1)) = (c - 1) * (r * (d - 1)) := by
    simpa [Nat.mul_assoc] using hb.symm.trans hc
  have : b - 1 = c - 1 := Nat.eq_of_mul_eq_mul_right hp heq
  omega

end BooleanQ2.DanusTransitive
