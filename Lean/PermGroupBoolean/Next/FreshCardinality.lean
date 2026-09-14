import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

namespace FreshCardinality

/-- A finite scalar function with a zero has a nonempty strict sublevel set
    whose cardinality is omitted by the entire scalar image. No orbit census
    or enumeration of concrete instances is used. -/
theorem exists_fresh_threshold {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hz : ∃ i, c i = 0) :
    ∃ d : ℕ, 0 < d ∧ (Finset.univ.filter (fun i => c i < d)).card = d ∧
      ∀ i, c i ≠ d := by
  classical
  let good (s : Finset α) : Prop := ∀ i ∈ s, c i < s.card
  let candidates := (Finset.univ : Finset α).powerset.filter good
  have hmem (s : Finset α) : s ∈ candidates ↔ good s := by
    simp [candidates]
  obtain ⟨z, hz⟩ := hz
  have hzgood : good {z} := by
    intro i hi
    have hi' : i = z := by simpa using hi
    subst i
    simp [hz]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates Finset.card
    ⟨{z}, (hmem _).mpr hzgood⟩
  have hgood := (hmem s).mp hs
  have hpos : 0 < s.card := by
    have h := hmax {z} ((hmem _).mpr hzgood)
    simp only [Finset.card_singleton] at h
    omega
  have cannot_insert (i : α) (hi : i ∉ s) (hc : c i ≤ s.card) : False := by
    have hg : good (insert i s) := by
      intro j hj
      rw [Finset.card_insert_of_notMem hi]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · have h := hgood j hj
        omega
    have h := hmax (insert i s) ((hmem _).mpr hg)
    rw [Finset.card_insert_of_notMem hi] at h
    omega
  have hfresh : ∀ i, c i ≠ s.card := by
    intro i heq
    by_cases hi : i ∈ s
    · have h := hgood i hi
      omega
    · exact cannot_insert i hi (le_of_eq heq)
  have hset : Finset.univ.filter (fun i => c i < s.card) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      by_contra hi
      exact cannot_insert i hi (Nat.le_of_lt hc)
    · exact hgood i
  exact ⟨s.card, hpos, by rw [hset], hfresh⟩

#print axioms exists_fresh_threshold
end FreshCardinality
