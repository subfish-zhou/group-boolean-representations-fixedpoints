import PermGroupBoolean.FixedPointFree.FiniteCerts.V4

open PermGroupBoolean
namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry
open FiniteCerts

abbrev v4SingletonSource : Set (BoolSeq 4) :=
  sourceOrbitOfPair V4_group (X1_v4, X1_v4)

private theorem X1_mem_v4SingletonSource : X1_v4 ∈ v4SingletonSource := by
  exact ⟨1, by simp [BoolSeq.rightAct_one_perm]⟩

private theorem v4_commutes (t : Equiv.Perm (Fin 4)) (ht : t ∈ V4_group)
    (g : Equiv.Perm (Fin 4)) (hg : g ∈ V4_group) : g * t = t * g := by
  rw [mem_V4_iff] at ht hg
  rcases ht with ht | ht | ht | ht <;> rw [ht]
  all_goals rcases hg with hg | hg | hg | hg <;> rw [hg] <;> decide

noncomputable def v4TranslationLabel (t : Equiv.Perm (Fin 4))
    (ht : t ∈ V4_group)
    (hmove : ∀ g : V4_group,
      (X1_v4.rightAct (g : Equiv.Perm (Fin 4))).rightAct t ≠
        X1_v4.rightAct (g : Equiv.Perm (Fin 4))) :
    ActiveFixedPointFreeLabel V4_group where
  source := v4SingletonSource
  label := fun x => x.rightAct t
  source_outside := by
    rintro x ⟨g, rfl⟩ hfixed
    have hmoved := hfixed klein_a klein_a_mem_V4
    have hg := (mem_V4_iff (g : Equiv.Perm (Fin 4))).mp g.property
    rcases hg with hg | hg | hg | hg <;> rw [hg] at hmoved <;>
      revert hmoved <;> decide
  source_invariant := by
    rintro x ⟨g, rfl⟩ σ hσ
    exact ⟨⟨(g : Equiv.Perm (Fin 4)) * σ, V4_group.mul_mem g.property hσ⟩,
      by rw [BoolSeq.rightAct_mul]⟩
  source_transitive := by
    rintro x ⟨gx, rfl⟩ y ⟨gy, rfl⟩
    refine ⟨⟨(gx : Equiv.Perm (Fin 4))⁻¹ * gy,
      V4_group.mul_mem (V4_group.inv_mem gx.property) gy.property⟩, ?_⟩
    simp [← BoolSeq.rightAct_mul, ← mul_assoc]
  equivariant := by
    intro σ hσ x hx
    rw [← BoolSeq.rightAct_mul, ← BoolSeq.rightAct_mul,
      v4_commutes t ht σ hσ]
  fixedPointFree := by
    rintro x ⟨g, rfl⟩
    exact hmove g
  active := by
    refine ⟨X1_v4, X1_mem_v4SingletonSource, ?_⟩
    intro hfixed
    have hmoved := hfixed klein_a klein_a_mem_V4
    have ht' := (mem_V4_iff t).mp ht
    rcases ht' with ht' | ht' | ht' | ht' <;> rw [ht'] at hmoved
    · exfalso
      apply hmove 1
      simp [ht', BoolSeq.rightAct_one_perm]
    all_goals revert hmoved <;> decide

private theorem klein_a_moves_all_singletons (g : V4_group) :
    (X1_v4.rightAct (g : Equiv.Perm (Fin 4))).rightAct klein_a ≠
      X1_v4.rightAct (g : Equiv.Perm (Fin 4)) := by
  have hg := (mem_V4_iff (g : Equiv.Perm (Fin 4))).mp g.property
  rcases hg with hg | hg | hg | hg <;> rw [hg] <;> decide

private theorem klein_b_moves_all_singletons (g : V4_group) :
    (X1_v4.rightAct (g : Equiv.Perm (Fin 4))).rightAct klein_b ≠
      X1_v4.rightAct (g : Equiv.Perm (Fin 4)) := by
  have hg := (mem_V4_iff (g : Equiv.Perm (Fin 4))).mp g.property
  rcases hg with hg | hg | hg | hg <;> rw [hg] <;> decide

noncomputable def v4MergeAlpha : ActiveFixedPointFreeLabel V4_group :=
  v4TranslationLabel klein_a klein_a_mem_V4 klein_a_moves_all_singletons

noncomputable def v4MergeBeta : ActiveFixedPointFreeLabel V4_group :=
  v4TranslationLabel klein_b klein_b_mem_V4 klein_b_moves_all_singletons

abbrev swap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
abbrev swap13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
abbrev swap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3

private theorem swap_normalizes_v4 (τ : Equiv.Perm (Fin 4))
    (hτ : τ = swap12 ∨ τ = swap13 ∨ τ = swap23) :
    ∀ g ∈ V4_group, τ⁻¹ * g * τ ∈ V4_group := by
  intro g hg
  rw [mem_V4_iff] at hg ⊢
  rcases hτ with hτ | hτ | hτ <;> rw [hτ]
  all_goals rcases hg with hg | hg | hg | hg <;> rw [hg] <;> decide

private theorem X1_fixed_by_swap (τ : Equiv.Perm (Fin 4))
    (hτ : τ = swap12 ∨ τ = swap13 ∨ τ = swap23) :
    X1_v4.rightAct τ = X1_v4 := by
  rcases hτ with hτ | hτ | hτ <;> rw [hτ] <;> decide

private theorem every_perm_mem_outsideStab_v4 (τ : Equiv.Perm (Fin 4)) :
    τ ∈ outsideStab V4_group := by
  intro z hz
  have ha := hz klein_a klein_a_mem_V4
  have hb := hz klein_b klein_b_mem_V4
  have h01 : z 1 = z 0 := congrFun ha 0
  have h02 : z 2 = z 0 := congrFun hb 0
  have h32 : z 3 = z 2 := congrFun ha 2
  funext i
  have hτi : τ i = 0 ∨ τ i = 1 ∨ τ i = 2 ∨ τ i = 3 := by omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  change z (τ i) = z i
  rcases hτi with hτi | hτi | hτi | hτi <;> rw [hτi] <;>
    rcases hi with rfl | rfl | rfl | rfl <;>
    simp_all [BoolSeq.rightAct, klein_a, klein_b]

private theorem preservesLabel_of_base_fixed_normalizer
    (γ : ActiveFixedPointFreeLabel V4_group)
    (hx : X1_v4 ∈ γ.source) (τ : Equiv.Perm (Fin 4))
    (hnorm : ∀ g ∈ V4_group, τ⁻¹ * g * τ ∈ V4_group)
    (hX : X1_v4.rightAct τ = X1_v4)
    (hy : (γ.label X1_v4).rightAct τ = γ.label X1_v4) :
    preservesLabel γ τ := by
  have image_eq (g : V4_group) :
      (X1_v4.rightAct (g : Equiv.Perm (Fin 4))).rightAct τ =
        X1_v4.rightAct (τ⁻¹ * (g : Equiv.Perm (Fin 4)) * τ) := by
    rw [← BoolSeq.rightAct_mul]
    calc
      X1_v4.rightAct ((g : Equiv.Perm (Fin 4)) * τ) =
          (X1_v4.rightAct τ).rightAct
            (τ⁻¹ * (g : Equiv.Perm (Fin 4)) * τ) := by
        rw [← BoolSeq.rightAct_mul]
        congr 1
        simp [mul_assoc]
      _ = _ := by rw [hX]
  constructor
  · intro x hxsource
    obtain ⟨g, hg⟩ := γ.source_transitive X1_v4 hx x hxsource
    rw [hg, image_eq]
    exact γ.source_invariant X1_v4 hx _ (hnorm g g.property)
  · intro x hxsource
    obtain ⟨g, hg⟩ := γ.source_transitive X1_v4 hx x hxsource
    rw [hg, image_eq,
      γ.equivariant _ (hnorm g g.property) X1_v4 hx,
      γ.equivariant (g : Equiv.Perm (Fin 4)) g.property X1_v4 hx]
    calc
      (γ.label X1_v4).rightAct (τ⁻¹ * (g : Equiv.Perm (Fin 4)) * τ) =
          ((γ.label X1_v4).rightAct τ).rightAct
            (τ⁻¹ * (g : Equiv.Perm (Fin 4)) * τ) := by rw [hy]
      _ = (γ.label X1_v4).rightAct
          (τ * (τ⁻¹ * (g : Equiv.Perm (Fin 4)) * τ)) := by
            simpa only [BoolSeq.rightAct_mul]
      _ = (γ.label X1_v4).rightAct ((g : Equiv.Perm (Fin 4)) * τ) := by
            congr 1; simp [mul_assoc]
      _ = ((γ.label X1_v4).rightAct (g : Equiv.Perm (Fin 4))).rightAct τ := by
            rw [BoolSeq.rightAct_mul]

private theorem bool_three_has_equal_pair (y : BoolSeq 4) :
    y 1 = y 2 ∨ y 1 = y 3 ∨ y 2 = y 3 := by
  cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;> simp_all

private theorem rightAct_swap12_eq (y : BoolSeq 4) (h : y 1 = y 2) :
    y.rightAct swap12 = y := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · change y 0 = y 0; rfl
  · change y 2 = y 1; exact h.symm
  · change y 1 = y 2; exact h
  · change y 3 = y 3; rfl

private theorem rightAct_swap13_eq (y : BoolSeq 4) (h : y 1 = y 3) :
    y.rightAct swap13 = y := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · change y 0 = y 0; rfl
  · change y 3 = y 1; exact h.symm
  · change y 2 = y 2; rfl
  · change y 1 = y 3; exact h

private theorem rightAct_swap23_eq (y : BoolSeq 4) (h : y 2 = y 3) :
    y.rightAct swap23 = y := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · change y 0 = y 0; rfl
  · change y 1 = y 1; rfl
  · change y 3 = y 2; exact h.symm
  · change y 2 = y 3; exact h

private theorem swap_rejects_alpha_or_beta (τ : Equiv.Perm (Fin 4))
    (hτ : τ = swap12 ∨ τ = swap13 ∨ τ = swap23) :
    ¬ preservesLabel v4MergeAlpha τ ∨ ¬ preservesLabel v4MergeBeta τ := by
  rcases hτ with hτ | hτ | hτ <;> rw [hτ]
  · right
    intro h
    have he := h.2 X1_v4 X1_mem_v4SingletonSource
    simp only [v4MergeBeta, v4TranslationLabel] at he
    revert he; decide
  · left
    intro h
    have he := h.2 X1_v4 X1_mem_v4SingletonSource
    simp only [v4MergeAlpha, v4TranslationLabel] at he
    revert he; decide
  · right
    intro h
    have he := h.2 X1_v4 X1_mem_v4SingletonSource
    simp only [v4MergeBeta, v4TranslationLabel] at he
    revert he; decide

private theorem contradiction_from_preserved_swap
    (γ : ActiveFixedPointFreeLabel V4_group)
    (hmerge : ∀ σ ∈ outsideStab V4_group, preservesLabel γ σ →
      preservesLabel v4MergeAlpha σ ∧ preservesLabel v4MergeBeta σ)
    (τ : Equiv.Perm (Fin 4))
    (hτ : τ = swap12 ∨ τ = swap13 ∨ τ = swap23)
    (hp : preservesLabel γ τ) : False := by
  have hm := hmerge τ (every_perm_mem_outsideStab_v4 τ) hp
  rcases swap_rejects_alpha_or_beta τ hτ with ha | hb
  · exact ha hm.1
  · exact hb hm.2

/-- The unconditional same-source merge theorem is false already for the
regular Boolean action of the Klein four group on four coordinates. -/
theorem v4_no_sameSource_activeLabel_merge :
    v4MergeAlpha.source = v4MergeBeta.source ∧
    ¬ ∃ γ : ActiveFixedPointFreeLabel V4_group,
      γ.source = v4MergeAlpha.source ∧
      ∀ σ ∈ outsideStab V4_group, preservesLabel γ σ →
        preservesLabel v4MergeAlpha σ ∧ preservesLabel v4MergeBeta σ := by
  constructor
  · rfl
  · rintro ⟨γ, hsource, hmerge⟩
    have hx : X1_v4 ∈ γ.source := by
      rw [hsource]
      exact X1_mem_v4SingletonSource
    rcases bool_three_has_equal_pair (γ.label X1_v4) with h12 | h13 | h23
    · apply contradiction_from_preserved_swap γ hmerge swap12 (Or.inl rfl)
      exact preservesLabel_of_base_fixed_normalizer γ hx swap12
        (swap_normalizes_v4 swap12 (Or.inl rfl))
        (X1_fixed_by_swap swap12 (Or.inl rfl))
        (rightAct_swap12_eq _ h12)
    · apply contradiction_from_preserved_swap γ hmerge swap13 (Or.inr (Or.inl rfl))
      exact preservesLabel_of_base_fixed_normalizer γ hx swap13
        (swap_normalizes_v4 swap13 (Or.inr (Or.inl rfl)))
        (X1_fixed_by_swap swap13 (Or.inr (Or.inl rfl)))
        (rightAct_swap13_eq _ h13)
    · apply contradiction_from_preserved_swap γ hmerge swap23 (Or.inr (Or.inr rfl))
      exact preservesLabel_of_base_fixed_normalizer γ hx swap23
        (swap_normalizes_v4 swap23 (Or.inr (Or.inr rfl)))
        (X1_fixed_by_swap swap23 (Or.inr (Or.inr rfl)))
        (rightAct_swap23_eq _ h23)

/-- Pairwise same-source compression fails, but this does not obstruct a whole
source-transversal base for the action: the independent two-source V4
certificate has exact actual residual-union stabilizer. -/
theorem v4_sameSourceMergeFailure_still_recoverable :
    RecoverableActiveBaseSelection V4_group :=
  V4_recoverable

end PermGroupBoolean.FixedPointFree
