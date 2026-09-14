import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace PermGroupBoolean.Q2fpf

theorem nat_gcd_lcm_distrib_right
    (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c =
      Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hac : Nat.gcd a c ≠ 0 :=
    (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha)).ne'
  have hbc : Nat.gcd b c ≠ 0 :=
    (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb)).ne'
  apply Nat.factorization_inj
  · exact Nat.gcd_ne_zero_left (Nat.lcm_ne_zero ha hb)
  · exact Nat.lcm_ne_zero hac hbc
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) hc,
    Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hac hbc,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

theorem nat_modEq_finset_lcm
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) {a b : ℕ}
    (h : ∀ i ∈ s, a ≡ b [MOD m i]) :
    a ≡ b [MOD s.lcm m] := by
  induction s using Finset.induction_on with
  | empty =>
      change a % 1 = b % 1
      omega
  | @insert i s hi ih =>
      rw [Finset.lcm_insert, lcm_eq_nat_lcm]
      exact Nat.mod_lcm (h i (by simp)) <|
        ih (fun j hj => h j (by simp [hj]))

theorem nat_gcd_finset_lcm_distrib
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (c : ℕ)
    (hm : ∀ i ∈ s, m i ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (s.lcm m) c = s.lcm (fun i => Nat.gcd (m i) c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hmi : m i ≠ 0 := hm i (by simp)
      have hs : ∀ j ∈ s, m j ≠ 0 := fun j hj => hm j (by simp [hj])
      have hlcm : s.lcm m ≠ 0 := by
        simpa [Finset.lcm_eq_zero_iff] using hs
      rw [Finset.lcm_insert, lcm_eq_nat_lcm,
        nat_gcd_lcm_distrib_right _ _ _ hmi hlcm hc,
        ih hs, Finset.lcm_insert, lcm_eq_nat_lcm]

/-- Finite generalized Chinese remainder theorem for non-coprime moduli.
Pairwise compatibility modulo gcd is both the semantic seam condition and the
only arithmetic input. -/
theorem exists_nat_modEq_of_pairwise
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m a : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≠ 0)
    (hcompat :
      ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) :
    ∃ z : ℕ, ∀ i ∈ s, z ≡ a i [MOD m i] := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert i s hi ih =>
      have hmi : m i ≠ 0 := hm i (by simp)
      have hmS : ∀ j ∈ s, m j ≠ 0 := fun j hj => hm j (by simp [hj])
      have hcompatS :
          ∀ j ∈ s, ∀ k ∈ s,
            a j ≡ a k [MOD Nat.gcd (m j) (m k)] :=
        fun j hj k hk => hcompat j (by simp [hj]) k (by simp [hk])
      obtain ⟨z, hz⟩ := ih hmS hcompatS
      have hPair :
          ∀ j ∈ s, z ≡ a i [MOD Nat.gcd (m j) (m i)] := by
        intro j hj
        exact (hz j hj).of_dvd (Nat.gcd_dvd_left (m j) (m i)) |>.trans
          (hcompat j (by simp [hj]) i (by simp))
      have hCompatLcm :
          z ≡ a i [MOD Nat.gcd (s.lcm m) (m i)] := by
        rw [nat_gcd_finset_lcm_distrib s m (m i) hmS hmi]
        exact nat_modEq_finset_lcm s (fun j => Nat.gcd (m j) (m i)) hPair
      let w := Nat.chineseRemainder' hCompatLcm
      refine ⟨w, ?_⟩
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact w.property.2
      · exact (w.property.1.of_dvd (Finset.dvd_lcm hj)).trans (hz j hj)

end PermGroupBoolean.Q2fpf
