import PermGroupBoolean.Next.NilpotentThreeSplit
import PermGroupBoolean.Next.NilpotentThreeLift

namespace NilpotentThreeColors

theorem threeRigid_of_card (n : ℕ) :
    ∀ (X : Type) [Fintype X] [Nonempty X], Fintype.card X = n →
      ∀ (K : Subgroup (Equiv.Perm X)) [Group.IsNilpotent K], ThreeRigid K := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ hcard K _
    by_cases hk : Subsingleton K
    · letI := hk
      exact threeRigid_subsingleton K
    letI : Nontrivial K := not_subsingleton_iff_nontrivial.mp hk
    by_cases ht : ∀ x y : X, ∃ s : K, s.val x = y
    · obtain ⟨z, hz, hne⟩ := exists_central_ne_one K
      let f := cycleHom K z.val (central_commutes K z hz)
      have hm := central_moves K ht z hz hne
      letI : Fintype (CycleQuotient z.val) := Fintype.ofFinite _
      letI : Nonempty (CycleQuotient z.val) :=
        ⟨cycleMk z.val (Classical.choice inferInstance)⟩
      letI : Group.IsNilpotent f.range := nilpotent_range f
      have hlt : Fintype.card (CycleQuotient z.val) < n := by
        rw [← hcard]
        exact cycle_card_lt z.val hm
      exact threeRigid_of_cycles K z.val (central_commutes K z hz) hm
        (ih _ hlt _ rfl f.range)
    · push_neg at ht
      obtain ⟨x₀, y₀, hxy⟩ := ht
      let p : X → Prop := fun x => ∃ s : K, s.val x₀ = x
      have hx : p x₀ := ⟨1, rfl⟩
      have hy : ¬p y₀ := by
        rintro ⟨s, hs⟩
        exact hxy s hs
      have hp : ∀ (s : K) x, p (s.val x) ↔ p x := by
        intro s x
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨s⁻¹ * t, ?_⟩
          change s.val.symm (t.val x₀) = x
          rw [ht, s.val.symm_apply_apply]
        · rintro ⟨t, rfl⟩
          exact ⟨s * t, rfl⟩
      let f := restrictHom K p hp
      let g := restrictHom K (fun x => ¬p x) (fun s x => not_congr (hp s x))
      letI : Nonempty {x // p x} := ⟨⟨x₀, hx⟩⟩
      letI : Nonempty {x // ¬p x} := ⟨⟨y₀, hy⟩⟩
      letI : Group.IsNilpotent f.range := nilpotent_range f
      letI : Group.IsNilpotent g.range := nilpotent_range g
      have hltp : Fintype.card {x // p x} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt hy
      have hltq : Fintype.card {x // ¬p x} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (not_not.mpr hx)
      exact threeRigid_of_split K p hp
        (ih _ hltp _ rfl f.range) (ih _ hltq _ rfl g.range)

theorem exists_three_rigid (X : Type) [Fintype X] [Nonempty X]
    (K : Subgroup (Equiv.Perm X)) [Group.IsNilpotent K] : ThreeRigid K :=
  threeRigid_of_card (Fintype.card X) X rfl K

theorem exists_three_inequivalent (X : Type) [Fintype X] [Nonempty X]
    (K : Subgroup (Equiv.Perm X)) [Group.IsNilpotent K] :
    ∃ c : Fin 3 → X → Fin 3, ∀ (i j : Fin 3) (σ : Equiv.Perm X),
      σ ∈ K → (∀ x, c i (σ x) = c j x) → i = j ∧ σ = 1 := by
  obtain ⟨c, hc⟩ := exists_three_rigid X K
  refine ⟨c, ?_⟩
  intro i j σ hσ h
  obtain ⟨hij, hs⟩ := hc i j ⟨σ, hσ⟩ h
  exact ⟨hij, congrArg Subtype.val hs⟩

theorem exists_distinguishing_perm (X : Type) [Fintype X]
    (K : Subgroup (Equiv.Perm X)) [Group.IsNilpotent K] :
    ∃ c : X → Fin 3, ∀ σ ∈ K, (∀ x, c (σ x) = c x) → σ = 1 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    letI := h
    refine ⟨fun _ => 0, ?_⟩
    intro σ _ _
    exact Subsingleton.elim _ _
  | inr h =>
    letI := h
    obtain ⟨c, hc⟩ := exists_three_inequivalent X K
    refine ⟨c 0, ?_⟩
    intro σ hσ he
    exact (hc 0 0 σ hσ he).2

end NilpotentThreeColors
