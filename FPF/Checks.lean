import FPF.Sharp
import FPF.TwoColors

/-!
# Sharpness checks for both coloring bounds

A rank of pointed subsets is transitive for the full symmetric group.
We count the rank records of distinct isomorphism classes. Neither
upper bound uses the external classification.
-/

open scoped Pointwise
open Equiv

namespace FPF

theorem perm_of_flag_rank {V : Type*} [Finite V] {A B : Set V} {x y : V}
    (hx : x ∉ A) (hy : y ∉ B) (h : A.ncard = B.ncard) :
    ∃ σ : Perm V, σ • A = B ∧ σ x = y := by
  classical
  obtain ⟨g,hg⟩ := perm_of_rank _ _ h
  have hx' : g x ∉ B := by rw [← hg]; exact Set.smul_mem_smul_set_iff.not.mpr hx
  let σ := swap (g x) y
  refine ⟨σ*g,?_,by rw [Perm.mul_apply]; exact swap_apply_left _ _⟩
  rw [mul_smul,hg]
  ext z
  obtain ⟨w,rfl⟩ := σ.surjective z
  rw [show σ w ∈ σ • B ↔ w ∈ B from Set.smul_mem_smul_set_iff]
  by_cases hw : w = g x
  · simp [hw,σ,hx',hy]
  by_cases hz : w = y
  · simp [hz,σ,hx',hy]
  rw [show σ w = w from swap_apply_of_ne_of_ne hw hz]

variable {n m : ℕ}

private theorem by_rank {T : Type*} [Finite T] (f : Fin m → Set (Fin n) → Fin n → T)
    (h : ∀ i (σ : Perm (Fin n)) (A : Set (Fin n)), ∀ x ∉ A, f i (σ • A) (σ x) = f i A x)
    (sep : ∀ i j, (∀ A : Set (Fin n), ∀ x ∉ A, f i A x = f j A x) → i = j) :
    m ≤ Nat.card T ^ n := by
  choose R hR using fun i : Fin n => RankBits.exists_flag (V := Fin n) (j := i.val)
    (by simp)
  choose y hy using fun i => (hR i).2
  let code (i : Fin m) (j : Fin n) := f i (R j) (y j)
  have hi : Function.Injective code := by
    intro i j he
    apply sep
    intro A x hx
    have hlt : A.ncard < n := by
      have ha : A ≠ Set.univ := fun h => hx (h ▸ Set.mem_univ x)
      simpa using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr ha)
    let k : Fin n := ⟨A.ncard,hlt⟩
    obtain ⟨σ,hs,ht⟩ := perm_of_flag_rank (hy k) hx (hR k).1
    rw [← hs,← ht,h i σ _ _ (hy k),h j σ _ _ (hy k)]
    exact congrFun he k
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective code hi

theorem symmetric_binary_upper (h : ManyBinary (⊤ : Subgroup (Perm (Fin n))) m) :
    m ≤ 2 ^ n := by
  obtain ⟨c,hc,sep⟩ := h
  have k := by_rank c (fun i σ A x hx => propext (((hc i σ).mpr trivial) A x hx))
    (fun i j eq => sep i j 1 (fun A x hx => by simpa using Iff.of_eq (eq A x hx)))
  simpa using k

private def colorEquiv : Color ≃ Fin 3 where
  toFun
    | .first => 0
    | .second => 1
    | .both => 2
  invFun
    | 0 => .first
    | 1 => .second
    | 2 => .both
  left_inv := fun c => by cases c <;> rfl
  right_inv := by decide

theorem symmetric_ternary_upper (h : ManyColors (⊤ : Subgroup (Perm (Fin n))) m) :
    m ≤ 3 ^ n := by
  obtain ⟨c,hc,sep⟩ := h
  have _ : Finite Color := Finite.of_equiv (Fin 3) colorEquiv.symm
  have k := by_rank c (fun i σ => (hc i σ).mpr trivial)
    (fun i j eq => sep i j 1 (fun A x hx => by simpa using eq A x hx))
  simpa [Nat.card_congr colorEquiv] using k

theorem symmetric_color_counts (n : ℕ) :
    (ManyBinary (⊤ : Subgroup (Perm (Fin n))) (2 ^ n) ∧
      ∀ m, ManyBinary (⊤ : Subgroup (Perm (Fin n))) m → m ≤ 2 ^ n) ∧
    (ManyColors (⊤ : Subgroup (Perm (Fin n))) (3 ^ n) ∧
      ∀ m, ManyColors (⊤ : Subgroup (Perm (Fin n))) m → m ≤ 3 ^ n) := by
  refine ⟨⟨?_,fun _ => symmetric_binary_upper⟩,
    ⟨(binary_top (Fin n)).many_colors,fun _ => symmetric_ternary_upper⟩⟩
  simpa using (manyBinary_of_relation (G := (⊤ : Subgroup (Perm (Fin n)))) ∅ (by simp))

end FPF
