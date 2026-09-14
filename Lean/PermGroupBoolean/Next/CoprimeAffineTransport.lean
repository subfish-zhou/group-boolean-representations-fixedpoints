import PermGroupBoolean.Next.CoprimeAffineStructure

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V)

theorem exactColouring_of_action [Fintype V] (G : Subgroup (Equiv.Perm V))
    (h : ∃ c : V → Fin 3, ∀ g : Aff φ,
      (∀ x, c (act φ g x) = c x) ↔ g ∈ G.comap (toPerm φ)) :
    RelativeColouring.ExactColouring 3 (Gamma φ) G := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨g, rfl⟩ := hσ
  exact hc g

theorem affine_permutation_realization (hφ : Function.Injective φ) :
    Function.Injective (toPerm φ) ∧
      ∀ σ : Equiv.Perm V, σ ∈ Gamma φ ↔ ∃ v a, ∀ x, σ x = v * φ a x :=
  ⟨toPerm_injective φ hφ, mem_Gamma_iff φ⟩

end CoprimeAffine
