import FPF.Ternary

/-!
# How many nonisomorphic FPF tables does the conversion retain?

Only the pair of endpoint rows can lose information. One of three tags
restores those rows. For each fixed tag even an isomorphism of the output
tables lifts to an isomorphism of the input colorings.
-/

open scoped Pointwise symmDiff
open BooleanFixedPointSymmetry BooleanFixedPointSymmetry.SetModel PermGroupBoolean

namespace FPF
variable {V : Type*} {σ : Equiv.Perm V}

def ColorIso (σ : Equiv.Perm V) (c d : Set V → V → Color) : Prop :=
  ∀ A : Set V, ∀ x ∉ A, c (σ • A) (σ x) = d A x

def TableIso (σ : Equiv.Perm V) (u v : Set V → Set V) : Prop :=
  ∀ A : Set V, u (σ • A) = σ • v A

noncomputable def endpoint (u : Set V → Set V) : Color := by
  classical
  exact if u ∅ = ∅ then .first else if u Set.univ = ∅ then .second else .both

private noncomputable def restore (e : Color) (v : Set V → Set V) (A : Set V) : Set V := by
  classical
  exact if A = ∅ then (if e = .first then ∅ else v A)
        else if A = Set.univ then (if e = .second then ∅ else v A)
        else recover v A

private theorem restore_fill [Nonempty V] {u : Set V → Set V} (hu : Covers u) :
    restore (endpoint u) (fill u) = u := by
  classical
  funext A
  by_cases h₀ : A = ∅
  · subst A
    by_cases h : u ∅ = ∅
    · simp [restore, endpoint, h]
    by_cases k : u Set.univ = ∅
    · have he : u ∅ = Set.univ := by simpa [k] using hu ∅
      simp [restore, endpoint, fill, he, k]
    simp [restore, endpoint, fill, h, k]
  by_cases h₁ : A = Set.univ
  · subst A
    by_cases h : u ∅ = ∅
    · have he : u Set.univ = Set.univ := by simpa [h] using hu ∅
      simp [restore, endpoint, fill, h, he]
    by_cases k : u Set.univ = ∅ <;> simp [restore, endpoint, fill, h, k]
  simpa [restore, h₀, h₁] using recover_internal hu h₀ h₁

private theorem restore_iso {u v : Set V → Set V} (iso : TableIso σ u v) (e : Color) :
    TableIso σ (restore e u) (restore e v) := by
  classical
  intro A
  simp only [restore, recover, Set.smul_set_eq_empty, Set.smul_set_eq_univ,
    ← Set.smul_set_compl, iso A, iso Aᶜ, ← Set.smul_set_union, (MulAction.injective σ).eq_iff]
  split_ifs <;> simp

/-- With the same endpoint tag there is no merging of isomorphism types. -/
theorem lift_table_iso [Nonempty V] {c d : Set V → V → Color}
    (tag : endpoint (encode c) = endpoint (encode d))
    (iso : TableIso σ (table c) (table d)) : ColorIso σ c d := by
  have hf : TableIso σ (fill (encode c)) (fill (encode d)) := by
    intro A
    simpa only [table, Set.smul_set_symmDiff, symmDiff_right_inj] using iso A
  have he := restore_iso hf (endpoint (encode c))
  rw [restore_fill (encode_covers c), tag, restore_fill (encode_covers d)] at he
  intro A x hx
  have hs : σ x ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr hx
  have h₀ : σ x ∈ encode c (σ • A) ↔ x ∈ encode d A := by
    rw [he A]
    exact Set.smul_mem_smul_set_iff
  have h₁ : σ x ∈ encode c (σ • A)ᶜ ↔ x ∈ encode d Aᶜ := by
    rw [← Set.smul_set_compl, he Aᶜ]
    exact Set.smul_mem_smul_set_iff
  simp only [encode, Set.mem_ofPred_eq, hx, hs, Set.mem_compl_iff, compl_compl,
    not_false_eq_true, not_true_eq_false, true_and, false_and, or_false, false_or] at h₀ h₁
  cases h : c (σ • A) (σ x) <;> cases k : d A x <;> simp_all

private theorem three_fibers {k : ℕ} (f : Fin (3*k) → Color) :
    ∃ e : Color, k ≤ (Finset.univ.filter fun i => f i = e).card := by
  let S := (Finset.univ : Finset (Fin (3*k)))
  let T := S.filter fun i => f i ≠ .first
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun i => f i = .first)
  have h' := Finset.card_filter_add_card_filter_not (s := T) (fun i => f i = .second)
  have h₂ : T.filter (fun i => f i = .second) = S.filter (fun i => f i = .second) := by
    ext i
    simp only [T, Finset.mem_filter]
    cases f i <;> simp
  have h₃ : T.filter (fun i => ¬ f i = .second) = S.filter (fun i => f i = .both) := by
    ext i
    simp only [T, Finset.mem_filter]
    cases f i <;> simp
  rw [h₂, h₃] at h'
  change (S.filter fun i => f i = .first).card + T.card = S.card at h
  have hs : S.card = 3*k := by simp [S]
  by_contra! hsmall
  have h₁ := hsmall .first
  have h₂' := hsmall .second
  have h₃' := hsmall .both
  dsimp only [S] at h h' hs
  omega

/-- A family of exact colorings, distinguished even up to arbitrary relabeling. -/
def ManyColors (G : Subgroup (Equiv.Perm V)) (m : ℕ) : Prop :=
  ∃ c : Fin m → Set V → V → Color, (∀ i σ, Preserves (c i) σ ↔ σ ∈ G) ∧
    ∀ i j σ, ColorIso σ (c i) (c j) → i = j

/-- Actual FPF tables on the same ground set up to relabeling. -/
def ManyTables (G : Subgroup (Equiv.Perm V)) (m : ℕ) : Prop :=
  ∃ h : Fin m → Set V → Set V, (∀ i, Aut (h i) = G) ∧
    (∀ i A, h i A ≠ A) ∧ ∀ i j σ, TableIso σ (h i) (h j) → i = j

theorem many_tables [Nonempty V] {G : Subgroup (Equiv.Perm V)} {k : ℕ}
    (hc : ManyColors G (3*k)) : ManyTables G k := by
  obtain ⟨c, hgroup, hdiff⟩ := hc
  let tag i := endpoint (encode (c i))
  obtain ⟨t, ht⟩ := three_fibers tag
  let U := Finset.univ.filter fun i => tag i = t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := U)
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact ht)
  have et (i : Fin k) : tag (e i).val = t := (Finset.mem_filter.mp (e i).property).2
  refine ⟨fun i => table (c (e i).val), ?_, fun i => table_fpf _, ?_⟩
  · intro i
    ext σ
    exact (table_exact _).trans (hgroup _ _)
  · intro i j σ iso
    apply e.injective
    apply Subtype.ext
    exact hdiff _ _ σ (lift_table_iso ((et i).trans (et j).symm) iso)

theorem sharp_count {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : ManyColors G (3^n)) : ManyTables G (3^(n-1)) := by
  apply many_tables
  rw [Nat.mul_comm, ← Nat.pow_succ, show (n-1).succ = n by have := NeZero.pos n; omega]
  exact hc

end FPF
