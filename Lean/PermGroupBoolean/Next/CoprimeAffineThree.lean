import PermGroupBoolean.Next.CoprimeAffineTransport
import PermGroupBoolean.Next.RelativeColouringAbelian

/-! Complete coprime abelian affine relative three-colour producer (paper, section 5.2). -/

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [CommGroup A]
variable [Fintype V] [Finite A]
variable (φ : A →* MulAut V)

theorem exists_three_of_action (K : Subgroup (Aff φ))
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    ∃ c : V → Fin 3, ∀ g : Aff φ, (∀ x, c (act φ g x) = c x) ↔ g ∈ K := by
  classical
  letI : IsMulCommutative A := ⟨⟨mul_comm⟩⟩
  obtain ⟨v, hv⟩ := exists_split_translate φ K hcop
  apply colour_inverse_translate φ K v
  have hc' := translated_orbit_closed φ K v hc
  by_cases hU : translations φ (translatedSubgroup φ K v) = ⊤
  · exact colour_of_all_translations φ _ hU hc'
  · apply split_colour_of_away φ _ hv hc'
    exact RelativeColouring.exists_two_of_abelian _ _
      (awayTarget_le φ _) (away_orbit_closed φ _ hc') (awayImage_comm φ _)

/-- The colouring assertion itself even holds for a noninjective representation. -/
theorem exists_three_of_orbit_closed
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
    (G : Subgroup (Equiv.Perm V)) (hclosed : RelativeColouring.OrbitClosed (Gamma φ) G) :
    RelativeColouring.ExactColouring 3 (Gamma φ) G := by
  apply exactColouring_of_action φ G
  exact exists_three_of_action φ (G.comap (toPerm φ)) hcop (pullback_orbit_closed φ G hclosed)

/-- A faithful affine realization and its complete relative three-colour theorem. -/
theorem faithful_affine_three (hφ : Function.Injective φ)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V)) :
    Function.Injective (toPerm φ) ∧
      ∀ G : Subgroup (Equiv.Perm V), G ≤ Gamma φ →
        RelativeColouring.OrbitClosed (Gamma φ) G →
        RelativeColouring.ExactColouring 3 (Gamma φ) G :=
  ⟨toPerm_injective φ hφ, fun G _ hclosed => exists_three_of_orbit_closed φ hcop G hclosed⟩

/-- No normality, splitting, fixed point, or colouring is an input to this producer. -/
theorem exists_three (hφ : Function.Injective φ)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
    (G : Subgroup (Equiv.Perm V)) (hGH : G ≤ Gamma φ)
    (hclosed : RelativeColouring.OrbitClosed (Gamma φ) G) :
    RelativeColouring.ExactColouring 3 (Gamma φ) G :=
  (faithful_affine_three φ hφ hcop).2 G hGH hclosed

end CoprimeAffine
