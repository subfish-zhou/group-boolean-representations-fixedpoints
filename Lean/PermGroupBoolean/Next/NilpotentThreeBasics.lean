import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

namespace NilpotentThreeColors

def ThreeRigid {X : Type} (K : Subgroup (Equiv.Perm X)) : Prop :=
  ∃ c : Fin 3 → X → Fin 3,
    ∀ (i j : Fin 3) (s : K),
      (∀ x, c i (s.val x) = c j x) → i = j ∧ s = 1

theorem nilpotent_range {G H : Type*} [Group G] [Group H]
    [Group.IsNilpotent G] (f : G →* H) : Group.IsNilpotent f.range :=
  nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective

theorem exists_central_ne_one (G : Type*) [Group G] [Group.IsNilpotent G]
    [Nontrivial G] : ∃ z : G, z ∈ Subgroup.center G ∧ z ≠ 1 := by
  by_contra! h
  have hc : Subgroup.center G = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    exact h z hz
  have hs : ∀ n, upperCentralSeries G n = ⊥ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext z
      rw [mem_upperCentralSeries_succ_iff]
      simp only [ih]
      change (∀ y : G, z * y * z⁻¹ * y⁻¹ ∈ upperCentralSeries G 0) ↔ z ∈ ⊥
      rw [← mem_upperCentralSeries_succ_iff, upperCentralSeries_one, hc]
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  have he : (⊤ : Subgroup G) = ⊥ := hn.symm.trans (hs n)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (show g ∈ (⊥ : Subgroup G) from he ▸ Subgroup.mem_top g)

def restrictHom {X : Type} (K : Subgroup (Equiv.Perm X))
    (p : X → Prop) (hp : ∀ (s : K) x, p (s.val x) ↔ p x) :
    K →* Equiv.Perm {x // p x} where
  toFun s :=
    { toFun := fun x => ⟨s.val x, (hp s x).2 x.property⟩
      invFun := fun x => ⟨s⁻¹.val x, (hp s⁻¹ x).2 x.property⟩
      left_inv := by intro x; apply Subtype.ext; exact s.val.symm_apply_apply x
      right_inv := by intro x; apply Subtype.ext; exact s.val.apply_symm_apply x }
  map_one' := by ext x; rfl
  map_mul' := by intros; rfl

@[simp]
theorem restrictHom_apply {X : Type} (K : Subgroup (Equiv.Perm X))
    (p : X → Prop) (hp : ∀ (s : K) x, p (s.val x) ↔ p x)
    (s : K) (x : {x // p x}) :
    ((restrictHom K p hp s) x).val = s.val x := rfl

theorem threeRigid_subsingleton {X : Type} [Nonempty X]
    (K : Subgroup (Equiv.Perm X)) [Subsingleton K] : ThreeRigid K := by
  refine ⟨fun i _ => i, ?_⟩
  intro i j s h
  exact ⟨h (Classical.choice inferInstance), Subsingleton.elim _ _⟩

def nextColor (j : Fin 3) : Fin 3 := j + 1

theorem nextColor_ne (j : Fin 3) : nextColor j ≠ j := by
  fin_cases j <;> decide

theorem color_pair_decode (i j : Fin 3)
    (h : ∀ a : Fin 3, (a = i ∨ a = nextColor i) ↔
      (a = j ∨ a = nextColor j)) : i = j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> fin_cases j <;> simp_all [nextColor]

end NilpotentThreeColors
