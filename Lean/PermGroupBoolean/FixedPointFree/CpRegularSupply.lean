import Mathlib
import PermGroupBoolean.FixedPointFree.RegularMultiOrbitCayleyCompiler

namespace PermGroupBoolean.FixedPointFree

/-- The coordinate group underlying the regular elementary abelian group `(C_p)^k`. -/
abbrev CpVector (p k : ℕ) := Fin k → ZMod p

namespace CpRegular

/-- There are enough explicitly tagged source sizes.  The proof is uniform in
`p`; unlike the odd-size argument for `p=2`, the tags are `p*i+1`. -/
theorem p_mul_le_pow (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    p * k ≤ p ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Nat.pow_succ]
      have hpk : p ≤ p ^ k := Nat.le_pow (by omega)
      calc
        p * (k + 1) = p * k + p := by simp [Nat.mul_add]
        _ ≤ p ^ k + p ^ k := Nat.add_le_add ih hpk
        _ = p ^ k * 2 := by omega
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp

/-- The explicit source rank attached to coordinate `i`. -/
def sourceSize (p : ℕ) {k : ℕ} (i : Fin k) : ℕ := p * i.val + 1

@[simp] theorem sourceSize_mod (p : ℕ) {k : ℕ} (i : Fin k) :
    sourceSize p i % p = 1 % p := by
  simp [sourceSize, Nat.add_mod]

theorem sourceSize_not_dvd (p : ℕ) {k : ℕ} (hp : 2 ≤ p) (i : Fin k) :
    ¬p ∣ sourceSize p i := by
  intro h
  have hz : sourceSize p i % p = 0 := Nat.mod_eq_zero_of_dvd h
  rw [sourceSize_mod] at hz
  have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  omega

theorem sourceSize_pos (p : ℕ) {k : ℕ} (i : Fin k) :
    0 < sourceSize p i := by simp [sourceSize]

/-- Every tag is strictly below the coordinate-set cardinal `p^k`, including
both boundary cases `k=1` and `p=2`. -/
theorem sourceSize_lt_pow (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (i : Fin k) :
    sourceSize p i < p ^ k := by
  have hi : i.val + 1 ≤ k := by omega
  have htag : sourceSize p i < p * k := by
    calc
      sourceSize p i = p * i.val + 1 := rfl
      _ < p * i.val + p := Nat.add_lt_add_left hp (p * i.val)
      _ = p * (i.val + 1) := by simp [Nat.mul_add]
      _ ≤ p * k := Nat.mul_le_mul_left p hi
  exact htag.trans_le (p_mul_le_pow p k hp hk)

/-- The ranks `p*i+1` distinguish all components. -/
theorem sourceSize_injective (p : ℕ) (hp : 1 ≤ p) {k : ℕ} :
    Function.Injective (sourceSize p : Fin k → ℕ) := by
  intro i j h
  apply Fin.ext
  have hmul : p * i.val = p * j.val := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_left hp hmul

@[simp] theorem card_cpVector (p k : ℕ) [NeZero p] :
    Fintype.card (CpVector p k) = p ^ k := by
  rw [Fintype.card_pi_const, ZMod.card]

/-- Abstract counting-to-aperiodicity bridge used by the prime-field
construction.  Its premise is exactly the orbit-counting statement: every
nonzero translation has `p`-cycles. -/
theorem eq_zero_of_card_not_dvd_of_periods_have_p_cycles
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (p : ℕ) (A : Finset G) (hndvd : ¬p ∣ A.card)
    (hcycles : ∀ v : G, v ≠ 0 →
      (∀ x, x ∈ A ↔ x + v ∈ A) → p ∣ A.card)
    (v : G) (hinv : ∀ x, x ∈ A ↔ x + v ∈ A) : v = 0 := by
  by_contra hv
  exact hndvd (hcycles v hv hinv)

variable {G : Type*} [AddCommGroup G]

/-- Aperiodicity alone implies that all translates of a source separate the
coordinate points.  This is the group-theoretic half of the Cayley compiler,
independent of `p`. -/
def addTranslate (A : Finset G) (v : G) : Set G := {x | x + v ∈ A}

theorem translates_separate_of_aperiodic
    (A : Finset G)
    (haper : ∀ v : G, (∀ x, x ∈ A ↔ x + v ∈ A) → v = 0) :
    SetFamilySeparates (fun v : G => addTranslate A v) := by
  intro x y hxy
  have hinv : ∀ z, z ∈ A ↔ z + (y - x) ∈ A := by
    intro z
    have h := hxy (z - x)
    simpa [addTranslate, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hz := haper (y - x) hinv
  exact (sub_eq_zero.mp hz).symm

section Cycles

variable {p k : ℕ} [Fact p.Prime]

theorem card_dvd_of_translation_invariant
    (A : Finset (CpVector p k)) (v : CpVector p k) (hv : v ≠ 0)
    (hinv : ∀ x, x ∈ A ↔ x + v ∈ A) : p ∣ A.card := by
  obtain ⟨c, hc⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  have hinvN : ∀ (n : ℕ) x, x ∈ A ↔ x + n • v ∈ A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro x
        rw [ih x, hinv (x + n • v)]
        have heq : x + n • v + v = x + (n + 1) • v := by module
        rw [heq]
  let fiber (t : ZMod p) := A.filter (fun x => x c = t)
  have hfiber : ∀ t : ZMod p, (fiber t).card = (fiber 0).card := by
    intro t
    let n : ℕ := (t * (v c)⁻¹).val
    symm
    apply Finset.card_bij (fun x _ => x + n • v)
    · intro x hx
      simp only [fiber, Finset.mem_filter] at hx ⊢
      refine ⟨(hinvN n x).mp hx.1, ?_⟩
      change x c + n • v c = t
      rw [hx.2, zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [mul_assoc, inv_mul_cancel₀ (G₀ := ZMod p) hc, mul_one]
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      simp only [fiber, Finset.mem_filter] at hy
      refine ⟨y - n • v, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · apply (hinvN n (y - n • v)).mpr
          simpa using hy.1
        · change y c - n • v c = 0
          rw [hy.2, nsmul_eq_mul, ZMod.natCast_zmod_val]
          rw [mul_assoc, inv_mul_cancel₀ (G₀ := ZMod p) hc, mul_one, sub_self]
      · simp
  refine ⟨(fiber 0).card, ?_⟩
  have hs := Finset.sum_fiberwise A (fun x => x c) (fun _ => 1)
  rw [← Finset.card_eq_sum_ones] at hs
  have hcard : ∑ t : ZMod p, (fiber t).card = A.card := by
    calc
      ∑ t : ZMod p, (fiber t).card =
          ∑ t : ZMod p, ∑ x ∈ A with x c = t, 1 := by
            congr 1
            funext t
            exact Finset.card_eq_sum_ones _
      _ = A.card := hs
  rw [← hcard]
  simp_rw [hfiber]
  calc
    ∑ _ : ZMod p, (fiber 0).card =
        Fintype.card (ZMod p) * (fiber 0).card :=
      Finset.sum_const_nat (fun _ _ => rfl)
    _ = p * (fiber 0).card := by rw [ZMod.card]

end Cycles

end CpRegular
end PermGroupBoolean.FixedPointFree
