import FPF.Binary
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Counting exact binary colorings

The colors have fixed names. A different useful choice of one bit per
rank is possible even for a relation admitting a color reversal. The
bit on rank k is also used in the dependence on the marked point one
rank below. Descending induction then recovers both the relation and
all bits, without a count of the automorphisms of the relation.
-/

open scoped Pointwise
open Equiv

namespace FPF
variable {V : Type*} {G : Subgroup (Perm V)} {σ : Perm V}

def BinaryIso (σ : Perm V) (c d : Set V → V → Prop) : Prop :=
  ∀ A : Set V, ∀ x ∉ A, c (σ • A) (σ x) ↔ d A x

def ManyBinary (G : Subgroup (Perm V)) (m : ℕ) : Prop :=
  ∃ c : Fin m → Set V → V → Prop, (∀ i σ, KeepsBinary (c i) σ ↔ σ ∈ G) ∧
    ∀ i j σ, BinaryIso σ (c i) (c j) → i = j

theorem manyBinary_of_family {I : Type*} [Finite I] {m : ℕ} (size : m ≤ Nat.card I)
    (c : I → Set V → V → Prop) (exactly : ∀ i σ, KeepsBinary (c i) σ ↔ σ ∈ G)
    (sep : ∀ i j σ, BinaryIso σ (c i) (c j) → i = j) : ManyBinary G m := by
  let _ := Fintype.ofFinite I
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := I)
    (by simpa [Nat.card_eq_fintype_card] using size)
  exact ⟨fun i => c (e i),fun i => exactly (e i),fun _ _ σ h => e.injective (sep _ _ σ h)⟩

theorem ManyBinary.binary {m : ℕ} (h : ManyBinary G m) (hm : 0 < m) : Binary G := by
  obtain ⟨c,hc,-⟩ := h
  exact ⟨_,hc ⟨0,hm⟩⟩

theorem ManyBinary.mono {m k : ℕ} (h : ManyBinary G m) (hk : k ≤ m) : ManyBinary G k := by
  obtain ⟨c,hc,hs⟩ := h
  exact manyBinary_of_family (by simpa using hk) c hc hs

namespace RankBits

def bit {n : ℕ} (t : Fin n → Prop) (j : ℕ) : Prop := ∃ h : j < n, t ⟨j,h⟩

theorem bit_val {n : ℕ} (t : Fin n → Prop) (j : Fin n) : bit t j.val ↔ t j :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨j.isLt,h⟩⟩

theorem exists_flag [Finite V] {j : ℕ} (hj : j < Nat.card V) :
    ∃ A : Set V, A.ncard = j ∧ ∃ x, x ∉ A := by
  have hu : (Set.univ : Set V).ncard = Nat.card V := by simp
  obtain ⟨A,-,hA⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set V)) (n := j)
    (by rw [hu]; exact hj.le)
  have hp : A ≠ Set.univ := by rintro rfl; exact hj.ne (hA.symm.trans hu)
  obtain ⟨x,-,hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hp)
  exact ⟨A,hA,x,hx⟩

theorem many [Finite V] (c : (Fin (Nat.card V) → Prop) → Set V → V → Prop)
    (exactly : ∀ i σ, KeepsBinary (c i) σ ↔ σ ∈ G)
    (sep : ∀ i j σ, BinaryIso σ (c i) (c j) → i = j) :
    ManyBinary G (2 ^ Nat.card V) := by
  classical
  apply manyBinary_of_family _ c exactly sep
  simp

theorem cancelRight {p q r : Prop} : ((p ↔ r) ↔ (q ↔ r)) ↔ (p ↔ q) := by tauto

theorem cancelLeft {p q r : Prop} : ((r ↔ p) ↔ (r ↔ q)) ↔ (p ↔ q) := by tauto

/-- A layer for which every permutation agrees in color at some position
cannot be identified with its opposite. -/
theorem no_reversal [Finite V] (c : Set V → V → Prop)
    (hc : ∀ σ, KeepsBinary c σ ↔ σ ∈ G)
    (hs : ∀ σ : Perm V, ∀ j < Nat.card V, ∃ A : Set V, A.ncard = j ∧
      ∃ x ∉ A, c (σ • A) (σ x) ↔ c A x) :
    ManyBinary G (2 ^ Nat.card V) := by
  apply many (fun t A x => (c A x ↔ bit t A.ncard))
  · intro t σ
    rw [← hc]
    simp only [KeepsBinary,rank_smul,cancelRight]
  intro t u σ iso
  funext j
  obtain ⟨A,hA,x,hx,he⟩ := hs σ j.val j.isLt
  have h := iso A x hx
  simp only [rank_smul,hA,bit_val] at h
  exact propext (by tauto)

private theorem insert_invariant [Finite V] (R : Set (Set V)) (A : Set V)
    (h : ∀ D : Set V, ∀ x ∉ D, ∀ y ∉ D, D.ncard + 1 = A.ncard →
      (insert x D ∈ R ↔ insert y D ∈ R)) (σ : Perm V) : σ • A ∈ R ↔ A ∈ R := by
  classical
  have change_one (B : Set V) (hc : B.ncard = A.ncard) (x y : V)
      (hx : x ∈ B) (hy : y ∉ B) : swap x y • B ∈ R ↔ B ∈ R := by
    let D := B \ {x}
    have hD : insert x D = B := by simp [D,hx]
    have h₁ : x ∉ D := by simp [D]
    have h₂ : y ∉ D := fun hh => hy hh.1
    have h₃ : swap x y • D = D := by
      ext z
      obtain ⟨w,rfl⟩ := (swap x y).surjective z
      rw [show swap x y w ∈ swap x y • D ↔ w ∈ D from Set.smul_mem_smul_set_iff]
      by_cases a : w = x
      · simp [a,h₁,h₂]
      by_cases b : w = y
      · simp [b,h₁,h₂]
      rw [swap_apply_of_ne_of_ne a b]
    have ht := h D x h₁ y h₂ (by rw [← Set.ncard_insert_of_notMem h₁,hD,hc])
    rw [← hD,Set.smul_set_insert,Perm.smul_def,swap_apply_left,h₃]
    exact ht.symm
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y _ ih =>
    rw [mul_smul]
    refine Iff.trans ?_ ih
    by_cases he : x ∈ σ • A ↔ y ∈ σ • A
    · have hh : swap x y • σ • A = σ • A := by
        ext z
        obtain ⟨w,rfl⟩ := (swap x y).surjective z
        rw [show swap x y w ∈ swap x y • σ • A ↔ w ∈ σ • A from Set.smul_mem_smul_set_iff]
        by_cases h₁ : w = x
        · simpa [h₁] using he
        by_cases h₂ : w = y
        · simpa [h₂] using he.symm
        rw [swap_apply_of_ne_of_ne h₁ h₂]
      rw [hh]
    by_cases hx : x ∈ σ • A
    · exact change_one _ (rank_smul σ A) _ _ hx (by tauto)
    rw [swap_comm]
    exact change_one _ (rank_smul σ A) _ _ (by tauto) hx

def code (R : Set (Set V)) (t : Fin (Nat.card V) → Prop) (A : Set V) (x : V) : Prop :=
  (A ∈ R ↔ bit t A.ncard) ↔ (bit t (A.ncard+1) ∧ insert x A ∈ R)

theorem decode [Finite V] (R : Set (Set V)) (t u : Fin (Nat.card V) → Prop)
    (h : BinaryIso σ (code R t) (code R u)) (A : Set V) :
    (bit t A.ncard ↔ bit u A.ncard) ∧ (σ • A ∈ R ↔ A ∈ R) := by
  have iso (D : Set V) (x : V) (hx : x ∉ D) := h D x hx
  simp only [code,rank_smul] at iso
  by_cases ha : A = Set.univ
  · simp [ha,bit]
  obtain ⟨x,-,hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr ha)
  have ih := decode R t u h (insert x A)
  rw [Set.ncard_insert_of_notMem hx,Set.smul_set_insert,Perm.smul_def] at ih
  have he : (σ • A ∈ R ↔ bit t A.ncard) ↔ (A ∈ R ↔ bit u A.ncard) := by
    have h₁ := iso _ _ hx
    rw [ih.1,ih.2] at h₁
    exact cancelRight.mp h₁
  have rel : σ • A ∈ R ↔ A ∈ R := by
    by_cases hb : bit t A.ncard ↔ bit u A.ncard
    · rw [hb] at he
      exact cancelRight.mp he
    by_cases ht : bit t A.ncard
    · have hu : ¬bit u A.ncard := fun h' => hb (iff_of_true ht h')
      have hi : σ • σ⁻¹ • A ∈ R ↔ σ • A ∈ R := by
        apply insert_invariant {S | σ • S ∈ R} A _ σ⁻¹
        intro D y hy z hz hd
        have h₁ := iso _ _ hy
        have h₂ := iso _ _ hz
        simp only [hd,ht,hu,true_and,false_and] at h₁ h₂
        simp only [Set.mem_ofPred_eq,Set.smul_set_insert,Perm.smul_def]
        exact cancelLeft.mp (h₁.trans h₂.symm)
      rw [smul_inv_smul] at hi
      exact hi.symm
    · have hu : bit u A.ncard := by
        by_contra h'
        exact hb (iff_of_false ht h')
      apply insert_invariant
      intro D y hy z hz hd
      have h₁ := iso _ _ hy
      have h₂ := iso _ _ hz
      simp only [hd,ht,hu,true_and,false_and] at h₁ h₂
      exact cancelLeft.mp (h₁.symm.trans h₂)
  rw [rel] at he
  exact ⟨cancelLeft.mp he,rel⟩
termination_by Nat.card V - A.ncard
decreasing_by
  have ha' : A.ncard < Nat.card V := by
    simpa using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr ha)
  rw [Set.ncard_insert_of_notMem hx]
  omega

end RankBits

open RankBits in
theorem manyBinary_of_relation [Finite V] (R : Set (Set V))
    (hR : ∀ σ : Perm V, (∀ S : Set V, σ • S ∈ R ↔ S ∈ R) ↔ σ ∈ G) :
    ManyBinary G (2 ^ Nat.card V) := by
  apply many (code R)
  · intro t σ
    rw [← hR σ]
    refine ⟨fun h A => (decode R t t h A).2,fun h A x _ => ?_⟩
    simp only [code,rank_smul,← Perm.smul_def,← Set.smul_set_insert,h]
  intro t u σ h
  funext i
  obtain ⟨A,hA,-⟩ := exists_flag (V := V) i.isLt
  have h₁ := (decode R t u h A).1
  rw [hA,bit_val,bit_val] at h₁
  exact propext h₁

end FPF
