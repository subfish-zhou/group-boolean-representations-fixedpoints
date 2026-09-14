import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveCompilerConcrete
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform
import PermGroupBoolean.Q2nono.CyclicNoNo_Polymorphic
import PermGroupBoolean.Q2nono.AlternatingNonrepresentable

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open PermGroupBoolean.Q2nono

private abbrev evenClosure (n : Nat) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}

/-- The sign-one set is already a subgroup, so taking its closure recovers the
natural alternating group. -/
theorem evenClosure_eq_alternatingGroup (n : Nat) :
    evenClosure n = alternatingGroup (Fin n) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro σ hσ
    exact Equiv.Perm.mem_alternatingGroup.mpr hσ
  · intro σ hσ
    exact Subgroup.subset_closure (Equiv.Perm.mem_alternatingGroup.mp hσ)

/-- A subgroup between the sign kernel and the full symmetric group is one of
the two endpoints.  An odd element in the subgroup converts every odd
permutation into an even permutation times that fixed odd element. -/
theorem eq_evenClosure_or_eq_top_of_evenClosure_le {n : Nat}
    (H : Subgroup (Equiv.Perm (Fin n))) (hAlt : evenClosure n ≤ H) :
    H = evenClosure n ∨ H = ⊤ := by
  by_cases hEven : ∀ σ ∈ H, Equiv.Perm.sign σ = 1
  · left
    apply le_antisymm
    · intro σ hσ
      exact Subgroup.subset_closure (hEven σ hσ)
    · exact hAlt
  · right
    push_neg at hEven
    obtain ⟨τ, hτH, hτ⟩ := hEven
    apply le_antisymm le_top
    intro σ _hσ
    by_cases hσ : Equiv.Perm.sign σ = 1
    · exact hAlt (Subgroup.subset_closure hσ)
    · have hτneg : Equiv.Perm.sign τ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hτ
      have hσneg : Equiv.Perm.sign σ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hσ
      have hEvenPart : Equiv.Perm.sign (σ * τ⁻¹) = 1 := by
        simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hσneg, hτneg]
      have hEvenPartH : σ * τ⁻¹ ∈ H :=
        hAlt (Subgroup.subset_closure hEvenPart)
      simpa [mul_assoc] using H.mul_mem hEvenPartH hτH

private theorem subgroup_fin_one_eq_bot
    (H : Subgroup (Equiv.Perm (Fin 1))) : H = ⊥ := by
  ext σ
  constructor
  · intro _hσ
    rw [Subgroup.mem_bot]
    exact Subsingleton.elim σ 1
  · intro hσ
    rw [Subgroup.mem_bot] at hσ
    subst σ
    exact H.one_mem

private theorem closure_singleton_eq_zpowers {G : Type*} [Group G] (g : G) :
    Subgroup.closure ({g} : Set G) = Subgroup.zpowers g :=
  (Subgroup.zpowers_eq_closure g).symm

private theorem cyclicThree_eq_alternatingGroup :
    Subgroup.closure ({finRotate 3} : Set (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) := by
  have hthree : Equiv.Perm.IsThreeCycle (finRotate 3) := by
    rw [← card_support_eq_three_iff,
      support_finRotate_of_le (by omega)]
    simp
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.closure_le]
    intro σ hσ
    simp only [Set.mem_singleton_iff] at hσ
    subst σ
    exact hthree.mem_alternatingGroup
  · rw [nat_card_alternatingGroup,
      closure_singleton_eq_zpowers, Nat.card_zpowers, hthree.orderOf]
    norm_num [Nat.factorial]

private theorem NoNoRepresentable_alternatingGroup_fin_three :
    NoNoRepresentable (alternatingGroup (Fin 3)) := by
  rw [← cyclicThree_eq_alternatingGroup]
  exact BooleanQ2.NoNoRepresentable_C_n_polymorphic 3 (by omega)

/-- In degree at least four, the sign-kernel dichotomy and the structural
alternating-group nonrepresentability theorem settle the entire
alternating-containing branch. -/
theorem alternatingBoundary_ge_four
    {m : Nat} (H : Subgroup (Equiv.Perm (Fin m))) (hm4 : 4 ≤ m)
    (hrep : Representable H) (hAlt : evenClosure m ≤ H) :
    NoNoRepresentable H := by
  rcases eq_evenClosure_or_eq_top_of_evenClosure_le H hAlt with hEven | hTop
  · rw [evenClosure_eq_alternatingGroup] at hEven
    exact False.elim (alternatingGroup_not_representable hm4 (hEven ▸ hrep))
  · rw [hTop]
    exact FPFBridge.NoNoRepresentable_S_n_natural m (by omega)

/-- The alternating-containing primitive boundary. Degrees one through three
are settled by the sign kernel and the existing genuine `C₃` and
full-symmetric no-no terminals; higher degrees use the structural theorem. -/
theorem AlternatingBoundaryConcrete :
    AlternatingBoundaryLiteratureHypothesis := by
  intro m H hFin _hPrimitive hne hrep hAlt
  by_cases hm4 : 4 ≤ m
  · exact alternatingBoundary_ge_four H hm4 hrep hAlt
  have hmpos : 0 < m := by
    obtain ⟨i⟩ := hFin
    have hi := i.isLt
    omega
  rcases eq_evenClosure_or_eq_top_of_evenClosure_le H hAlt with hEven | hTop
  · rw [evenClosure_eq_alternatingGroup] at hEven
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl | rfl
    · exact False.elim (hne (subgroup_fin_one_eq_bot H))
    · exfalso
      apply hne
      rw [hEven, alternatingGroup.eq_bot_of_card_le_two]
      simp
    · rw [hEven]
      exact NoNoRepresentable_alternatingGroup_fin_three
  · by_cases hm2 : 2 ≤ m
    · rw [hTop]
      exact FPFBridge.NoNoRepresentable_S_n_natural m hm2
    · have hm1 : m = 1 := by omega
      subst m
      exact False.elim (hne (subgroup_fin_one_eq_bot H))

/-- The concrete primitive compiler, with all ten DVS exception terminals and
the alternating boundary proved internally. The DVS classification itself is
dispatched by `noNoRepresentable_of_transitive`. -/
def PrimitiveCompilerOfLiteratureInputs : PrimitiveCompiler where
  exceptional := by
    intro m H _hneFin _hp _hne hrep hexception
    exact noNoRepresentable_of_dvsExceptionCase hexception hrep
  alternatingBoundary := AlternatingBoundaryConcrete

end BooleanQ2.DanusTransitive
