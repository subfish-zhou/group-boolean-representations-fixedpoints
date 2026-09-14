import PermGroupBoolean.Next.SupersolvableThreeMarkedLift

namespace SupersolvableThreeColors

universe u

theorem rigid_iff_exists_distinguishing {X : Type u} (K : Subgroup (Equiv.Perm X)) :
    Rigid K ↔ ∃ c : X → Fin 3,
      ∀ σ ∈ K, (∀ x, c (σ x) = c x) → σ = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun σ hσ h => congrArg Subtype.val (hc ⟨σ, hσ⟩ h)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun s h => Subtype.ext (hc s.val s.property h)⟩

theorem rigid_subsingleton_carrier {X : Type u} [Subsingleton X]
    (K : Subgroup (Equiv.Perm X)) : Rigid K := rigid_subsingleton K

theorem exists_moving_generator {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N] (hN : N ≠ ⊥) :
    ∃ z : N, Function.Surjective (fun j : ℤ => z ^ j) ∧
      z ≠ 1 ∧ ∀ x, z.val.val x ≠ x := by
  obtain ⟨z, hz⟩ := exists_zpow_surjective N
  have hzne : z ≠ 1 := by
    intro he
    apply hN
    apply le_antisymm _ bot_le
    intro n hn
    obtain ⟨j, hj⟩ := hz ⟨n, hn⟩
    change z ^ j = ⟨n, hn⟩ at hj
    rw [he, one_zpow] at hj
    exact congrArg Subtype.val hj.symm
  refine ⟨z, hz, hzne, ?_⟩
  intro x hx
  exact hzne (normal_cyclic_semiregular K ht N z x hx)

theorem deletedOrbits_card_lt {X : Type u} [Fintype X] [Nonempty X]
    (K : Subgroup (Equiv.Perm X)) (N : Subgroup K) (z : N)
    (hz : ∀ x, z.val.val x ≠ x) [Fintype (NormalOrbits K N)]
    (q₀ : NormalOrbits K N) [Fintype {q : NormalOrbits K N // q ≠ q₀}] :
    Fintype.card {q : NormalOrbits K N // q ≠ q₀} < Fintype.card X :=
  lt_of_le_of_lt (Fintype.card_subtype_le _) (normalOrbits_card_lt K N z hz)

theorem only_two_of_no_third {A : Type u} [One A] (z : A)
    (h : ¬∃ w : A, w ≠ 1 ∧ w ≠ z) : ∀ w : A, w = 1 ∨ w = z := by
  classical
  intro w
  by_cases hw : w = 1
  · exact Or.inl hw
  · exact Or.inr (by_contra fun hwz => h ⟨w, hw, hwz⟩)

theorem orbit_invariant {X : Type u} (K : Subgroup (Equiv.Perm X))
    (x₀ : X) (s : K) (x : X) :
    (∃ t : K, t.val x₀ = s.val x) ↔ ∃ t : K, t.val x₀ = x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨s⁻¹ * t, ?_⟩
    change s.val.symm (t.val x₀) = x
    rw [ht, s.val.symm_apply_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨s * t, rfl⟩

theorem rigid_of_single_normal_orbit {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N] (hN : N ≠ ⊥)
    [Subsingleton (NormalOrbits K N)] (q₀ : NormalOrbits K N) : Rigid K := by
  classical
  obtain ⟨z, hz, hzne, hm⟩ := exists_moving_generator K ht N hN
  by_cases hw : ∃ w : N, w ≠ 1 ∧ w ≠ z
  · obtain ⟨w, hw, hwz⟩ := hw
    exact rigid_of_marked_blocks K ht N z hz hm w hw hwz q₀
      (rigid_subsingleton _)
  · exact rigid_of_central_blocks K N z hz hm
      (commute_of_only_two K N z hzne (only_two_of_no_third z hw))
      (rigid_subsingleton _)

end SupersolvableThreeColors
