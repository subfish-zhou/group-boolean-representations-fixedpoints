import FPF.Counting

/-!
# Exact binary colorings of pointed subsets

An extensive map records just the outside bits. A single exact binary
coloring yields three independent choices on each rank, hence the sharp
uniform lower bound for the number of FPF tables. No existence theorem
for arbitrary closed groups is assumed silently.
-/

open scoped Pointwise symmDiff
open BooleanFixedPointSymmetry BooleanFixedPointSymmetry.SetModel PermGroupBoolean

namespace FPF

variable {V : Type*} {G : Subgroup (Equiv.Perm V)}

def KeepsBinary (c : Set V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  ∀ A : Set V, ∀ x ∉ A, c (σ • A) (σ x) ↔ c A x

def Binary (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ c : Set V → V → Prop, ∀ σ, KeepsBinary c σ ↔ σ ∈ G

def Extensive (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ f : Set V → Set V, Aut f = G ∧ ∀ A, A ⊆ f A

def enlarge (c : Set V → V → Prop) (A : Set V) : Set V := {x | x ∈ A ∨ c A x}

theorem enlarge_exact (c : Set V → V → Prop) (σ : Equiv.Perm V) :
    σ ∈ Aut (enlarge c) ↔ KeepsBinary c σ := by
  rw [mem_row_iff]
  have hs (A : Set V) (x : V) : σ x ∈ σ • A ↔ x ∈ A := Set.smul_mem_smul_set_iff
  constructor
  · intro h A x hx
    simpa [enlarge, hs, hx] using h A x
  · intro h A x
    by_cases hx : x ∈ A
    · simp [enlarge, hs, hx]
    simp [enlarge, hs, hx, h A x hx]

theorem binary_iff_extensive : Binary G ↔ Extensive G := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨enlarge c, ?_, fun _ _ hx => Or.inl hx⟩
    ext σ
    exact (enlarge_exact c σ).trans (hc σ)
  · rintro ⟨f, hf, he⟩
    let c (A : Set V) (x : V) := x ∈ f A
    have hid : enlarge c = f := by
      funext A
      ext x
      exact or_iff_right_of_imp (fun hx => he A hx)
    refine ⟨c, fun σ => ?_⟩
    rw [← enlarge_exact, hid, hf]

theorem Binary.closed (h : Binary G) : Closed G := by
  obtain ⟨f, hf, -⟩ := binary_iff_extensive.mp h
  exact closed_of_table hf

theorem binary_of_family (R : Set (Set V))
    (hR : ∀ σ : Equiv.Perm V, (∀ S : Set V, σ • S ∈ R ↔ S ∈ R) ↔ σ ∈ G) :
    Binary G := by
  refine ⟨fun A _ => A ∈ R, fun σ => ?_⟩
  rw [← hR σ]
  constructor
  · intro h A
    by_cases ha : A = Set.univ
    · rw [ha, Set.smul_set_univ]
    obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr ha)
    exact h A x hx
  · exact fun h A _ _ => h A

theorem rank_smul (σ : Equiv.Perm V) (A : Set V) : (σ • A).ncard = A.ncard :=
  Set.ncard_image_of_injective A σ.injective

private def rotate : Fin 3 → Bool → Color
  | 0, false => .first
  | 0, true => .second
  | 1, false => .second
  | 1, true => .both
  | 2, false => .both
  | 2, true => .first

private theorem rotate_inj :
    ∀ (a : Fin 3) (u v : Bool), rotate a u = rotate a v ↔ u = v := by decide

/-- Two successive applications of a relabeling force the rotations to agree. -/
private theorem same_rotation :
    ∀ (a b : Fin 3) (u v w : Bool), rotate a v = rotate b u →
      rotate a w = rotate b v → a = b := by decide

noncomputable def recolor (c : Set V → V → Prop) (t : ℕ → Fin 3)
    (A : Set V) (x : V) : Color := by
  classical
  exact rotate (t A.ncard) (decide (c A x))

theorem recolor_exact (c : Set V → V → Prop) (t : ℕ → Fin 3) (σ : Equiv.Perm V) :
    Preserves (recolor c t) σ ↔ KeepsBinary c σ := by
  classical
  unfold Preserves KeepsBinary
  simp only [recolor, rank_smul, rotate_inj, decide_eq_decide]

theorem Binary.ternary (h : Binary G) : Ternary G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨recolor c (fun _ => 0), fun σ => (recolor_exact _ _ σ).trans (hc σ)⟩

theorem recolor_iso (c : Set V → V → Prop) (s t : ℕ → Fin 3) (σ : Equiv.Perm V)
    (iso : ColorIso σ (recolor c s) (recolor c t)) {A : Set V} {x : V}
    (hx : x ∉ A) : s A.ncard = t A.ncard := by
  classical
  have h₁ := iso A x hx
  have h₂ := iso (σ • A) (σ x) (Set.smul_mem_smul_set_iff.not.mpr hx)
  simp only [recolor, rank_smul] at h₁ h₂
  exact same_rotation _ _ _ _ _ h₁ h₂

variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

theorem Binary.many_colors (h : Binary H) : ManyColors H (3^n) := by
  classical
  obtain ⟨c, hc⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (3^n)) (β := Fin n → Fin 3) (by simp)
  let t (i : Fin (3^n)) (k : ℕ) := if h : k < n then e i ⟨k,h⟩ else (0 : Fin 3)
  refine ⟨fun i => recolor c (t i), fun i σ => (recolor_exact _ _ σ).trans (hc σ), ?_⟩
  intro i j σ iso
  apply e.injective
  funext k
  have hu : (Set.univ : Set (Fin n)).ncard = n := by simp
  obtain ⟨A, -, hA⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set (Fin n)))
    (n := k.val) (by rw [hu]; exact k.isLt.le)
  have ha : A ≠ Set.univ := by
    rintro rfl
    exact k.isLt.ne (hA.symm.trans hu)
  obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr ha)
  simpa [hA, t, k.isLt] using recolor_iso c (t i) (t j) σ iso hx

theorem Binary.sharp_count [NeZero n] (h : Binary H) : ManyTables H (3^(n-1)) :=
  FPF.sharp_count h.many_colors

theorem Binary.fpf [NeZero n] (h : Binary H) : FixedPointFreeRepresentable H :=
  ternary_to_fpf h.ternary

end FPF
