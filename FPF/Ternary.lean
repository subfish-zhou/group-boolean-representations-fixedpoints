import FPF.Closure

/-!
# Three colors on pointed subsets give one fixed-point-free map

Coordinates and states are unchanged. The values of c A x for x ∈ A are
irrelevant. The three letters encode the pairs (1,0), (0,1), (1,1).
-/

open scoped Pointwise symmDiff
open BooleanFixedPointSymmetry BooleanFixedPointSymmetry.SetModel PermGroupBoolean

namespace FPF
variable {V : Type*} {G : Subgroup (Equiv.Perm V)} {σ : Equiv.Perm V}

inductive Color where
  | first | second | both
  deriving DecidableEq

def Preserves (c : Set V → V → Color) (σ : Equiv.Perm V) : Prop :=
  ∀ A : Set V, ∀ x ∉ A, c (σ • A) (σ x) = c A x

def Ternary (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ c : Set V → V → Color, ∀ σ, Preserves c σ ↔ σ ∈ G

def encode (c : Set V → V → Color) (A : Set V) : Set V :=
  {x | (x ∉ A ∧ c A x ≠ .second) ∨ (x ∈ A ∧ c Aᶜ x ≠ .first)}

def Covers (u : Set V → Set V) : Prop := ∀ A, u A ∪ u Aᶜ = Set.univ

theorem encode_covers (c : Set V → V → Color) : Covers (encode c) := by
  intro A
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x ∈ A
  · cases hc : c Aᶜ x <;> simp [encode, h, hc]
  · cases hc : c A x <;> simp [encode, h, hc]

private theorem outside (c : Set V → V → Color) {A : Set V} {x : V} (h : x ∉ A) :
    x ∈ encode c A ↔ c A x ≠ .second := by simp [encode, h]

private theorem inside (c : Set V → V → Color) {A : Set V} {x : V} (h : x ∉ A) :
    x ∈ encode c Aᶜ ↔ c A x ≠ .first := by simp [encode, h]

theorem aut_encode (c : Set V → V → Color) :
    σ ∈ Aut (encode c) ↔ Preserves c σ := by
  rw [mem_row_iff]
  constructor
  · intro h A x hx
    have hs : σ x ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr hx
    have h₀ := h A x
    have h₁ := h Aᶜ x
    rw [outside c hs, outside c hx] at h₀
    rw [Set.smul_set_compl, inside c hs, inside c hx] at h₁
    cases e : c (σ • A) (σ x) <;> cases d : c A x <;> simp_all
  · intro h A x
    have hs : σ x ∈ σ • A ↔ x ∈ A := Set.smul_mem_smul_set_iff
    by_cases hx : x ∈ A
    · have he := h Aᶜ x (by simpa)
      rw [Set.smul_set_compl] at he
      simp [encode, hs, hx, he]
    · rw [outside c (hs.not.mpr hx), outside c hx, h A x hx]

/-- Replace an empty value at A by A on both rows of the pair.
For the endpoint pair use the full set if either value is empty. -/
noncomputable def fill (u : Set V → Set V) (A : Set V) : Set V := by
  classical
  exact if u A = ∅ then (if A = ∅ then Set.univ else A)
        else if u Aᶜ = ∅ then (if Aᶜ = ∅ then Set.univ else Aᶜ)
        else u A

theorem fill_nonempty [Nonempty V] (u : Set V → Set V) (A : Set V) : fill u A ≠ ∅ := by
  classical
  unfold fill
  split_ifs <;> simp_all

private theorem empty_image (σ : Equiv.Perm V) (A : Set V) :
    σ • A = ∅ ↔ A = ∅ := by
  exact (show σ • A = ∅ ↔ σ • A = σ • (∅ : Set V) by rw [Set.smul_set_empty]).trans
    (MulAction.injective σ).eq_iff

theorem aut_le_fill (u : Set V → Set V) : Aut u ≤ Aut (fill u) := by
  classical
  intro σ hσ A
  simp only [fill, ← Set.smul_set_compl, hσ A, hσ Aᶜ, empty_image]
  split_ifs <;> simp

/-- At internal rows the union of the new pair identifies the edited pairs.
Their common value identifies the original empty row. -/
noncomputable def recover (v : Set V → Set V) (A : Set V) : Set V := by
  classical
  exact if v A ∪ v Aᶜ = Set.univ then v A else if v A = A then ∅ else Set.univ

theorem aut_le_recover (v : Set V → Set V) : Aut v ≤ Aut (recover v) := by
  classical
  intro σ hσ A
  simp only [recover, ← Set.smul_set_compl, hσ A, hσ Aᶜ, ← Set.smul_set_union,
    Set.smul_set_eq_univ, (MulAction.injective σ).eq_iff]
  split_ifs <;> simp

theorem recover_internal [Nonempty V] {u : Set V → Set V} (hc : Covers u)
    {A : Set V} (h₀ : A ≠ ∅) (h₁ : A ≠ Set.univ) : recover (fill u) A = u A := by
  classical
  have h₂ : Aᶜ ≠ ∅ := by simpa
  have h₃ : Aᶜ ≠ Set.univ := by simpa
  have h := hc A
  by_cases e : u A = ∅
  · have e' : u Aᶜ = Set.univ := by simpa [e] using h
    simp [recover, fill, e, e', h₀, h₁]
  by_cases e' : u Aᶜ = ∅
  · have ev : u A = Set.univ := by simpa [e'] using h
    simp [recover, fill, e', ev, h₂, h₃, compl_ne_self]
  simp [recover, fill, e, e', h]

theorem aut_fill [Nonempty V] {u : Set V → Set V} (hc : Covers u) :
    Aut (fill u) = Aut u := by
  classical
  apply le_antisymm _ (aut_le_fill u)
  intro σ hσ A
  by_cases ha : σ • A = A
  · rw [ha]
    by_cases e : u A = ∅
    · rw [e, Set.smul_set_empty]
    by_cases e' : u Aᶜ = ∅
    · have ev : u A = Set.univ := by simpa [e'] using hc A
      rw [ev, Set.smul_set_univ]
    have he := hσ A
    rw [ha] at he
    simpa [fill, e, e'] using he
  · have h₀ : A ≠ ∅ := by rintro rfl; exact ha Set.smul_set_empty
    have h₁ : A ≠ Set.univ := by rintro rfl; exact ha Set.smul_set_univ
    have he := aut_le_recover _ hσ A
    rwa [recover_internal hc h₀ h₁, recover_internal hc ((empty_image σ A).not.mpr h₀)
      (Set.smul_set_eq_univ.not.mpr h₁)] at he

noncomputable def table (c : Set V → V → Color) (A : Set V) : Set V :=
  A ∆ fill (encode c) A

theorem table_fpf [Nonempty V] (c : Set V → V → Color) (A : Set V) :
    table c A ≠ A :=
  symmDiff_eq_left.not.mpr (fill_nonempty _ _)

theorem table_exact [Nonempty V] (c : Set V → V → Color) :
    σ ∈ Aut (table c) ↔ Preserves c σ := by
  rw [← aut_encode c, ← aut_fill (encode_covers c)]
  simp only [mem_aut, table, Set.smul_set_symmDiff, symmDiff_right_inj]

theorem ternary_to_fpf {n : ℕ} [NeZero n] {H : Subgroup (Equiv.Perm (Fin n))}
    (ht : Ternary H) : FixedPointFreeRepresentable H := by
  obtain ⟨c, hc⟩ := ht
  refine ⟨toBoolFunction (table c), ?_, ?_⟩
  · rw [sym_toBoolFunction]
    ext σ
    exact (table_exact c).trans (hc σ)
  · intro x h
    apply table_fpf c (stateSetEquiv x)
    simpa only [toBoolFunction, Equiv.apply_symm_apply] using congrArg stateSetEquiv h

end FPF
