import FPF.Binary
import Mathlib.Order.Antichain

/-!
# Prescribing an antichain of fixed states

All tables in the construction use the same binary coloring. A coordinate
permutation transports one such table to another precisely when it keeps
the coloring and transports their prescribed antichains.
-/

open scoped Pointwise symmDiff
open BooleanFixedPointSymmetry.SetModel

namespace FPF

variable {V : Type*} {G : Subgroup (Equiv.Perm V)} {σ : Equiv.Perm V}
variable {F F' : Set (Set V)}

namespace Antichain

def Below (F : Set (Set V)) (A : Set V) : Prop := ∃ B ∈ F, A ⊂ B

private theorem below_iff (hf : ∀ A, σ • A ∈ F' ↔ A ∈ F) (A : Set V) :
    Below F' (σ • A) ↔ Below F A := by
  have hm (B : Set V) : σ • A ⊂ σ • B ↔ A ⊂ B := by
    simp only [Set.ssubset_def, Set.smul_set_subset_smul_set_iff]
  constructor
  · rintro ⟨C,hC,hlt⟩
    obtain ⟨B,rfl⟩ := MulAction.surjective σ C
    exact ⟨B,(hf B).mp hC,(hm B).mp hlt⟩
  · rintro ⟨B,hB,hlt⟩
    exact ⟨_,(hf B).mpr hB,(hm B).mpr hlt⟩

/-- The outside bit is written at A if A is strictly below the family.
Otherwise the same bit is written at the upper endpoint of the edge. -/
def raw (c : Set V → V → Prop) (F : Set (Set V)) (A : Set V) : Set V :=
  {x | A ∉ F ∧ ((Below F A ∧ (x ∈ A ∨ c A x)) ∨
                (¬ Below F A ∧ (x ∉ A ∨ c (A \ {x}) x)))}

theorem raw_iso (c : Set V → V → Prop) (ha : IsAntichain (· ≤ ·) F)
    (hf : ∀ A, σ • A ∈ F' ↔ A ∈ F) :
    TableIso σ (raw c F') (raw c F) ↔ KeepsBinary c σ := by
  have hmem (A : Set V) (x : V) : σ x ∈ σ • A ↔ x ∈ A := Set.smul_mem_smul_set_iff
  have hdel (A : Set V) (x : V) : σ • A \ {σ x} = σ • (A \ {x}) := by
    rw [Set.smul_set_sdiff, Set.smul_set_singleton]
    rfl
  constructor
  · intro h A x hx
    have bits (D : Set V) : σ x ∈ raw c F' (σ • D) ↔ x ∈ raw c F D := by
      rw [h D]
      exact hmem _ _
    by_cases hl : Below F A
    · have hA : A ∉ F := by
        obtain ⟨B,hB,hle⟩ := hl
        exact fun hA => ha.not_lt hA hB hle
      simpa [raw, hf, below_iff hf, hmem, hx, hA, hl] using bits A
    · have hB : insert x A ∉ F := fun h => hl ⟨_,h,Set.ssubset_insert hx⟩
      have hu : ¬ Below F (insert x A) := by
        rintro ⟨B,hB,hlt⟩
        exact hl ⟨B,hB,Set.ssubset_of_subset_of_ssubset (Set.subset_insert x A) hlt⟩
      simpa only [raw, Set.mem_ofPred_eq, hf, below_iff hf, hB, hu, not_false_eq_true,
        true_and, false_and, false_or, hdel, hmem, Set.mem_insert, not_true_eq_false,
        Set.insert_sdiff_self_of_notMem hx] using bits (insert x A)
  · intro h A
    ext y
    obtain ⟨x,rfl⟩ := σ.surjective y
    rw [hmem]
    by_cases hx : x ∈ A
    · have hd : x ∉ A \ {x} := Set.notMem_sdiff_of_mem (Set.mem_singleton x)
      simp [raw, hf, below_iff hf, hmem, hdel, hx, h _ _ hd]
    simp [raw, hf, below_iff hf, hmem, hx, h A x hx]

private theorem internal (c : Set V → V → Prop) {A : Set V} (hF : A ∉ F)
    (h₀ : A ≠ ∅) (h₁ : A ≠ Set.univ) : raw c F A ≠ ∅ := by
  apply Set.nonempty_iff_ne_empty.mp
  by_cases hl : Below F A
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h₀
    exact ⟨x,hF,Or.inl ⟨hl,Or.inl hx⟩⟩
  · obtain ⟨x,-,hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr h₁)
    exact ⟨x,hF,Or.inr ⟨hl,Or.inl hx⟩⟩

/-- Only an empty value at an endpoint outside F may require filling. -/
noncomputable def realize (c : Set V → V → Prop) (F : Set (Set V)) (A : Set V) : Set V := by
  classical
  exact A ∆ (if A ∉ F ∧ raw c F A = ∅ then Set.univ else raw c F A)

theorem fixed [Nonempty V] (c : Set V → V → Prop) (F : Set (Set V)) (A : Set V) :
    realize c F A = A ↔ A ∈ F := by
  classical
  by_cases hF : A ∈ F
  · have hz : raw c F A = ∅ := by ext; simp [raw,hF]
    simp [realize,hz,hF]
  by_cases hz : raw c F A = ∅ <;> simp [realize,hz,hF,symmDiff_eq_left]

private theorem recover (c : Set V → V → Prop)
    (hf : ∀ A, σ • A ∈ F' ↔ A ∈ F) :
    TableIso σ (realize c F') (realize c F) ↔ TableIso σ (raw c F') (raw c F) := by
  classical
  unfold TableIso
  apply forall_congr'
  intro A
  simp only [realize, Set.smul_set_symmDiff, symmDiff_right_inj, hf]
  by_cases hF : A ∈ F
  · simp [hF]
  by_cases h : σ • A = A
  · have he : raw c F' (σ • A) = raw c F A := by
      ext x
      simp only [raw, Set.mem_ofPred_eq, hf A, below_iff hf A]
      rw [h]
    rw [he]
    by_cases hz : raw c F A = ∅ <;> simp [hF,hz]
  have h₀ : A ≠ ∅ := by rintro rfl; exact h Set.smul_set_empty
  have h₁ : A ≠ Set.univ := by rintro rfl; exact h Set.smul_set_univ
  have hu := internal c hF h₀ h₁
  have hu' := internal c ((hf A).not.mpr hF)
    (Set.smul_set_eq_empty.not.mpr h₀) (Set.smul_set_eq_univ.not.mpr h₁)
  simp [hu,hu']

theorem iso [Nonempty V] (c : Set V → V → Prop) (ha : IsAntichain (· ≤ ·) F) :
    TableIso σ (realize c F') (realize c F) ↔
      KeepsBinary c σ ∧ ∀ A, σ • A ∈ F' ↔ A ∈ F := by
  constructor
  · intro h
    have hf (A : Set V) : σ • A ∈ F' ↔ A ∈ F := by
      rw [← fixed c, ← fixed c, h A, (MulAction.injective σ).eq_iff]
    exact ⟨(raw_iso c ha hf).mp ((recover c hf).mp h),hf⟩
  · rintro ⟨hb,hf⟩
    exact (recover c hf).mpr ((raw_iso c ha hf).mpr hb)

end Antichain

/-- A fixed family can meet different ranks. For any antichain its full
stabilizer intersects the given group exactly as prescribed. -/
theorem Binary.fixed_antichain [Nonempty V] (b : Binary G)
    (ha : IsAntichain (· ≤ ·) F) :
    ∃ f : Set V → Set V, (∀ A, f A = A ↔ A ∈ F) ∧
      ∀ σ, σ ∈ Aut f ↔ σ ∈ G ∧ ∀ A, σ • A ∈ F ↔ A ∈ F := by
  obtain ⟨c,hc⟩ := b
  refine ⟨Antichain.realize c F, Antichain.fixed c F, fun σ => ?_⟩
  rw [← hc]
  exact Antichain.iso c ha

theorem Binary.fixed_invariant_antichain [Nonempty V] (b : Binary G)
    (ha : IsAntichain (· ≤ ·) F) (hi : ∀ σ ∈ G, ∀ A : Set V, σ • A ∈ F ↔ A ∈ F) :
    ∃ f : Set V → Set V, Aut f = G ∧ ∀ A, f A = A ↔ A ∈ F := by
  obtain ⟨f,hf,hs⟩ := b.fixed_antichain ha
  refine ⟨f,?_,hf⟩
  ext σ
  rw [hs]
  exact ⟨And.left,fun h => ⟨h,hi σ h⟩⟩

end FPF
