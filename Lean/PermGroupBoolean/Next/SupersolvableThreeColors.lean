import PermGroupBoolean.Next.SupersolvableSeries
import PermGroupBoolean.Next.SupersolvableThreeReduction

namespace SupersolvableThreeColors

universe u

theorem rigid_of_card (n : ℕ) :
    ∀ (X : Type u) [Fintype X], Fintype.card X = n →
      ∀ (K : Subgroup (Equiv.Perm X)) [FiniteSupersolvable.IsSupersolvable K],
        Rigid K := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ hcard K _
    by_cases hk : Subsingleton K
    · letI := hk
      exact rigid_subsingleton K
    letI : Nontrivial K := not_subsingleton_iff_nontrivial.mp hk
    cases isEmpty_or_nonempty X with
    | inl he =>
      letI := he
      exact rigid_subsingleton_carrier K
    | inr he =>
      letI := he
      by_cases ht : ∀ x y : X, ∃ s : K, s.val x = y
      · obtain ⟨N, hN, hnormal, hcyclic⟩ :=
          FiniteSupersolvable.exists_nontrivial_cyclic_normal K
        letI := hnormal
        letI := hcyclic
        obtain ⟨z, hz, hzne, hm⟩ := exists_moving_generator K ht N hN
        let f := normalOrbitHom K N
        letI : Fintype (NormalOrbits K N) := Fintype.ofFinite _
        letI : FiniteSupersolvable.IsSupersolvable f.range :=
          FiniteSupersolvable.range f
        by_cases hw : ∃ w : N, w ≠ 1 ∧ w ≠ z
        · obtain ⟨w, hw, hwz⟩ := hw
          let q₀ := orbitMk K N (Classical.choice he)
          let g := deletedHom f.range q₀
          letI : FiniteSupersolvable.IsSupersolvable
              (MulAction.stabilizer f.range q₀) :=
            FiniteSupersolvable.subgroup f.range _
          letI : FiniteSupersolvable.IsSupersolvable g.range :=
            FiniteSupersolvable.range g
          have hlt : Fintype.card {q : NormalOrbits K N // q ≠ q₀} < n := by
            rw [← hcard]
            exact deletedOrbits_card_lt K N z hm q₀
          exact rigid_of_marked_blocks K ht N z hz hm w hw hwz q₀
            (ih _ hlt _ rfl g.range)
        · have hlt : Fintype.card (NormalOrbits K N) < n := by
            rw [← hcard]
            exact normalOrbits_card_lt K N z hm
          exact rigid_of_central_blocks K N z hz hm
            (commute_of_only_two K N z hzne (only_two_of_no_third z hw))
            (ih _ hlt _ rfl f.range)
      · push_neg at ht
        obtain ⟨x₀, y₀, hxy⟩ := ht
        let p : X → Prop := fun x => ∃ s : K, s.val x₀ = x
        have hx : p x₀ := ⟨1, rfl⟩
        have hy : ¬p y₀ := by
          rintro ⟨s, hs⟩
          exact hxy s hs
        have hp : ∀ (s : K) x, p (s.val x) ↔ p x := orbit_invariant K x₀
        let f := restrictHom K p hp
        let g := restrictHom K (fun x => ¬p x) (fun s x => not_congr (hp s x))
        letI : FiniteSupersolvable.IsSupersolvable f.range :=
          FiniteSupersolvable.range f
        letI : FiniteSupersolvable.IsSupersolvable g.range :=
          FiniteSupersolvable.range g
        have hltp : Fintype.card {x // p x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt hy
        have hltq : Fintype.card {x // ¬p x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (not_not.mpr hx)
        exact rigid_of_split K p hp
          (ih _ hltp _ rfl f.range) (ih _ hltq _ rfl g.range)

theorem exists_distinguishing_perm (X : Type u) [Fintype X]
    (K : Subgroup (Equiv.Perm X)) [FiniteSupersolvable.IsSupersolvable K] :
    ∃ c : X → Fin 3, ∀ σ ∈ K, (∀ x, c (σ x) = c x) → σ = 1 :=
  (rigid_iff_exists_distinguishing K).1 (rigid_of_card (Fintype.card X) X rfl K)

end SupersolvableThreeColors
