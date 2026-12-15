import FPF.Binary

/-!
# The symmetric group attains the uniform bound

A fully symmetric FPF table interchanges the endpoints. Each interior
rank has three possible rules, and a single row determines its rule.
This gives an upper bound matching the family built by binary recoloring.
-/

open scoped Pointwise
open BooleanFixedPointSymmetry.SetModel

namespace FPF

variable {V : Type*} {f : Set V → Set V}

theorem perm_of_rank [Finite V] (A B : Set V) (h : A.ncard = B.ncard) :
    ∃ σ : Equiv.Perm V, σ • A = B := by
  classical
  obtain ⟨e⟩ := Finite.card_eq.mp
    (show Nat.card (↥A) = Nat.card (↥B) by rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq])
  obtain ⟨ec⟩ := Finite.card_eq.mp (show Nat.card (↥Aᶜ) = Nat.card (↥Bᶜ) by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_compl, h])
  let σ := Equiv.subtypeCongr (p := fun x => x ∈ A) (q := fun x => x ∈ B) e ec
  refine ⟨σ, Set.eq_of_subset_of_ncard_le ?_ (by rw [rank_smul, h])⟩
  rintro _ ⟨x,hx,rfl⟩
  change σ x ∈ B
  simp only [σ, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
  exact (e ⟨x,hx⟩).property

private theorem same_side (hf : Aut f = ⊤) (A : Set V) (x y : V)
    (h : x ∈ A ↔ y ∈ A) : x ∈ f A ↔ y ∈ f A := by
  classical
  let σ := Equiv.swap x y
  have ha : σ • A = A := by
    ext z
    obtain ⟨w,rfl⟩ := σ.surjective z
    have hw : σ w ∈ σ • A ↔ w ∈ A := Set.smul_mem_smul_set_iff
    rw [hw]
    by_cases hx : w = x
    · simpa [σ,hx] using h
    by_cases hy : w = y
    · simpa [σ,hy] using h.symm
    rw [show σ w = w from Equiv.swap_apply_of_ne_of_ne hx hy]
  have hs : σ ∈ Aut f := by simp [hf]
  have hz := (mem_row_iff f).mp hs A x
  rw [ha, show σ x = y from Equiv.swap_apply_left x y] at hz
  exact hz.symm

/-- The output is constant on each side of the input. The fourth possible
output, the input itself, is excluded by the fixed-point condition. -/
theorem symmetric_row (hf : Aut f = ⊤) (A : Set V) (hA : f A ≠ A) :
    f A = ∅ ∨ f A = Set.univ ∨ f A = Aᶜ := by
  by_cases h₀ : f A = ∅
  · exact Or.inl h₀
  by_cases h₁ : f A = Set.univ
  · exact Or.inr (Or.inl h₁)
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h₀
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h₁
  have diff : ¬ (x ∈ A ↔ y ∈ A) := fun h => hy ((same_side hf A x y h).mp hx)
  by_cases h : x ∈ A
  · have k : y ∉ A := fun k => diff (iff_of_true h k)
    apply False.elim
    apply hA
    ext z
    constructor
    · intro hz
      by_contra hn
      exact hy ((same_side hf A z y (iff_of_false hn k)).mp hz)
    · intro hz
      exact (same_side hf A x z (iff_of_true h hz)).mp hx
  have k : y ∈ A := by_contra fun hn => diff (iff_of_false h hn)
  right
  right
  ext z
  exact ⟨fun hz hn => hy ((same_side hf A z y (iff_of_true hn k)).mp hz),
    fun hz => (same_side hf A x z (iff_of_false h hz)).mp hx⟩

private noncomputable def rowTag (B : Set V) : Fin 3 := by
  classical
  exact if B = ∅ then 0 else if B = Set.univ then 1 else 2

private theorem tag_injective {g : Set V → Set V} (hf : Aut f = ⊤) (hg : Aut g = ⊤)
    (A : Set V) (hA : f A ≠ A) (kA : g A ≠ A) (ht : rowTag (f A) = rowTag (g A)) :
    f A = g A := by
  classical
  unfold rowTag at ht
  have h := symmetric_row hf A hA
  have k := symmetric_row hg A kA
  split_ifs at ht <;> first | contradiction | simp_all

variable {n m : ℕ}

theorem symmetric_upper (h : ManyTables (⊤ : Subgroup (Equiv.Perm (Fin n))) m) :
    m ≤ 3^(n-1) := by
  classical
  obtain ⟨t, ht, hd, hi⟩ := h
  have rep (k : Fin (n-1)) : ∃ A : Set (Fin n), A.ncard = k.val + 1 := by
    obtain ⟨A,-,ha⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set (Fin n)))
      (n := k.val+1) (by simp; omega)
    exact ⟨A,ha⟩
  choose R hR using rep
  let c (i : Fin m) (k : Fin (n-1)) := rowTag (t i (R k))
  have inj : Function.Injective c := by
    intro i j hc
    apply hi i j 1
    intro A
    simp only [one_smul]
    by_cases h₀ : A = ∅
    · subst A
      have hend (l : Fin m) : t l ∅ = Set.univ := by
        simpa [hd l ∅] using symmetric_row (ht l) ∅ (hd l ∅)
      rw [hend, hend]
    by_cases h₁ : A = Set.univ
    · subst A
      have hend (l : Fin m) : t l Set.univ = ∅ := by
        simpa [hd l Set.univ] using symmetric_row (ht l) Set.univ (hd l Set.univ)
      rw [hend, hend]
    have hp := (Set.ncard_pos (s := A)).mpr (Set.nonempty_iff_ne_empty.mpr h₀)
    have hl : A.ncard < n := by
      simpa using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr h₁)
    let k : Fin (n-1) := ⟨A.ncard-1, by omega⟩
    have he := tag_injective (ht i) (ht j) (R k) (hd i _) (hd j _) (congrFun hc k)
    obtain ⟨σ,hσ⟩ := perm_of_rank (R k) A (by rw [hR]; exact Nat.sub_add_cancel hp)
    have hs (l : Fin m) : σ ∈ Aut (t l) := by simp [ht]
    rw [← hσ, hs i (R k), hs j (R k), he]
  simpa using Fintype.card_le_of_injective c inj

theorem symmetric_sharp (n : ℕ) [NeZero n] :
    ManyTables (⊤ : Subgroup (Equiv.Perm (Fin n))) (3^(n-1)) ∧
    ∀ m, ManyTables (⊤ : Subgroup (Equiv.Perm (Fin n))) m → m ≤ 3^(n-1) :=
  ⟨(binary_of_family ∅ (by simp)).sharp_count, fun _ => symmetric_upper⟩

end FPF
