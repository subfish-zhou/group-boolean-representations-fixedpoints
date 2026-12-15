import FPF.Binary

/-!
# A direct binary construction from a point stabilizer

Place a set family on the complement of a point and transport it around
that point's orbit. A chain of initial segments works whenever the point
stabilizer acts as the full product of symmetric groups on label classes.
In particular, a single point with trivial stabilizer suffices.
-/

open scoped Pointwise
namespace FPF
variable {V : Type*} {G : Subgroup (Equiv.Perm V)}

/-- Transport the family R. The empty set distinguishes the chosen point
orbit from the other point orbits. Only subsets omitting a are tested. -/
theorem binary_of_point_family (a : V) (R : Set (Set V)) (h₀ : ∅ ∈ R)
    (hr : ∀ σ : Equiv.Perm V, σ a = a →
      ((∀ A : Set V, a ∉ A → (σ • A ∈ R ↔ A ∈ R)) ↔ σ ∈ G)) :
    Binary G := by
  let c (A : Set V) (x : V) := ∃ g ∈ G, g a = x ∧ g⁻¹ • A ∈ R
  have forward (σ : Equiv.Perm V) (hσ : σ ∈ G) (A : Set V) (x : V)
      (h : c A x) : c (σ • A) (σ x) := by
    obtain ⟨g,hg,rfl,hA⟩ := h
    refine ⟨σ*g,G.mul_mem hσ hg,rfl,?_⟩
    rwa [mul_inv_rev, mul_smul, inv_smul_smul]
  have keep (σ : Equiv.Perm V) (hσ : σ ∈ G) : KeepsBinary c σ := by
    intro A x _
    refine ⟨fun h => ?_,forward σ hσ A x⟩
    have z := forward σ⁻¹ (G.inv_mem hσ) _ _ h
    rw [inv_smul_smul] at z
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using z
  have at_a (A : Set V) (ha : a ∉ A) : c A a ↔ A ∈ R := by
    constructor
    · rintro ⟨g,hg,hga,hm⟩
      have hfix : g⁻¹ a = a := by
        have hh := g.symm_apply_apply a
        rw [hga] at hh
        exact hh
      exact ((hr _ hfix).mpr (G.inv_mem hg) A ha).mp hm
    · exact fun h => ⟨1,G.one_mem,rfl,by simpa using h⟩
  refine ⟨c, fun σ => ⟨fun h => ?_,keep σ⟩⟩
  obtain ⟨g,hg,hs,-⟩ := (h ∅ a (by simp)).mpr ((at_a _ (by simp)).mpr h₀)
  let τ := g⁻¹ * σ
  have hτ : τ a = a := by
    rw [show τ = g⁻¹ * σ from rfl,Equiv.Perm.mul_apply,← hs]
    exact g.symm_apply_apply _
  have inG : τ ∈ G := by
    apply (hr _ hτ).mp
    intro A ha
    have hn : a ∉ τ • A := by
      have ht : τ a ∉ τ • A := Set.smul_mem_smul_set_iff.not.mpr ha
      rwa [hτ] at ht
    have hσ : σ a ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr ha
    rw [← at_a _ hn, ← at_a _ ha]
    have he : c (τ • A) (τ a) ↔ c A a := by
      rw [show τ = g⁻¹ * σ from rfl,mul_smul,Equiv.Perm.mul_apply]
      exact (keep _ (G.inv_mem hg) _ _ hσ).trans (h _ _ ha)
    rwa [hτ] at he
  simpa only [τ,mul_inv_cancel_left] using G.mul_mem hg inG

/-- Initial segments separate all label classes, using one binary family. -/
theorem binary_of_point_labels [Finite V] (a : V) (label : V → ℕ)
    (hr : ∀ σ : Equiv.Perm V, σ a = a →
      ((∀ x, label (σ x) = label x) ↔ σ ∈ G)) :
    Binary G := by
  let P (k : ℕ) : Set V := {x | x ≠ a ∧ label x < k}
  have outside (k : ℕ) : a ∉ P k := by simp [P]
  have mono : Monotone P := fun _ _ h _ hx => ⟨hx.1,lt_of_lt_of_le hx.2 h⟩
  refine binary_of_point_family a (Set.range P) ⟨0,?_⟩ ?_
  · ext x
    simp [P]
  intro σ hs
  rw [← hr σ hs]
  have ha (x : V) : σ x ≠ a ↔ x ≠ a := by
    exact (show σ x = a ↔ x = a from ⟨fun h => σ.injective (h.trans hs.symm),
      fun h => h.symm ▸ hs⟩).not
  constructor
  · intro h
    have hp (k : ℕ) : σ • P k = P k := by
      obtain ⟨j,hj⟩ := (h _ (outside k)).mpr (Set.mem_range_self k)
      have hc : (P j).ncard = (P k).ncard := hj ▸ rank_smul σ (P k)
      rw [← hj]
      rcases le_total j k with hle | hle
      · exact Set.eq_of_subset_of_ncard_le (mono hle) hc.ge
      · exact (Set.eq_of_subset_of_ncard_le (mono hle) hc.le).symm
    intro x
    by_cases hx : x = a
    · rw [hx,hs]
    have cut (k : ℕ) : label (σ x) < k ↔ label x < k := by
      have hm : σ x ∈ σ • P k ↔ x ∈ P k := Set.smul_mem_smul_set_iff
      rw [hp] at hm
      simpa [P,ha,hx] using hm
    exact le_antisymm (le_of_not_gt (fun h => lt_irrefl _ ((cut _).mpr h)))
      (le_of_not_gt (fun h => lt_irrefl _ ((cut _).mp h)))
  · intro h A _
    have hp (k : ℕ) : σ • P k = P k := by
      ext y
      obtain ⟨x,rfl⟩ := σ.surjective y
      have hm : σ x ∈ σ • P k ↔ x ∈ P k := Set.smul_mem_smul_set_iff
      rw [hm]
      simp [P,ha,h]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,MulAction.injective σ ((hp k).trans hk)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k,(hp k).symm⟩

theorem binary_of_free_point [Finite V] (a : V)
    (ha : ∀ g ∈ G, g a = a → g = 1) : Binary G := by
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  apply binary_of_point_labels a (fun x => (e x).val)
  intro σ hs
  constructor
  · intro h
    have h1 : σ = 1 := Equiv.Perm.ext (fun x => e.injective (Fin.ext (h x)))
    rw [h1]
    exact G.one_mem
  · intro hg x
    rw [ha _ hg hs]
    rfl

/-- A transitive abelian permutation group acts freely. -/
theorem binary_of_transitive_abelian [Finite V] (a : V)
    (trans : ∀ x, ∃ g ∈ G, g a = x)
    (comm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g) : Binary G := by
  apply binary_of_free_point a
  intro g hg hfix
  apply Equiv.Perm.ext
  intro x
  obtain ⟨h,hh,rfl⟩ := trans x
  change (g * h) a = h a
  rw [comm g hg h hh, Equiv.Perm.mul_apply, hfix]

end FPF
