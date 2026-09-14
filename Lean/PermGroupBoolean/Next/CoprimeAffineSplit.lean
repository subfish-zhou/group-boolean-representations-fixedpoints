import PermGroupBoolean.Next.CoprimeAffineQuotient

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V) (K : Subgroup (Aff φ))

def slopeProjection : K →* slopes φ K where
  toFun g := ⟨g.val.right, ⟨g.val, g.property, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem slopeProjection_surjective : Function.Surjective (slopeProjection φ K) := by
  intro b
  exact ⟨⟨slopeLift φ K b, slopeLift_mem φ K b⟩, Subtype.ext (slopeLift_right φ K b)⟩

theorem slopeProjection_kernel (g : K) :
    g ∈ (slopeProjection φ K).ker ↔
      ∃ u : translations φ K, (g : Aff φ) = SemidirectProduct.inl (u : V) := by
  change slopeProjection φ K g = 1 ↔ _
  constructor
  · intro h
    have hr : (g : Aff φ).right = 1 := congrArg Subtype.val h
    have he : (g : Aff φ) = SemidirectProduct.inl (g : Aff φ).left :=
      SemidirectProduct.ext rfl hr
    exact ⟨⟨(g : Aff φ).left, he ▸ g.property⟩, he⟩
  · rintro ⟨u, hu⟩
    apply Subtype.ext
    change (g : Aff φ).right = 1
    rw [hu]
    rfl

/-- The quotient by the actual translation kernel is the actual slope image. -/
noncomputable def quotientByTranslationsEquiv :
    K ⧸ (slopeProjection φ K).ker ≃* slopes φ K :=
  QuotientGroup.quotientKerEquivOfSurjective (slopeProjection φ K)
    (slopeProjection_surjective φ K)

theorem slopes_translated (v : V) :
    slopes φ (translatedSubgroup φ K v) = slopes φ K := by
  apply le_antisymm
  · rintro a ⟨g, hg, rfl⟩
    refine ⟨SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹, hg, ?_⟩
    simp
  · rintro a ⟨g, hg, rfl⟩
    refine ⟨(SemidirectProduct.inl v)⁻¹ * g * SemidirectProduct.inl v, ?_, ?_⟩
    · change SemidirectProduct.inl v *
        ((SemidirectProduct.inl v)⁻¹ * g * SemidirectProduct.inl v) *
          (SemidirectProduct.inl v)⁻¹ ∈ K
      simpa [mul_assoc] using hg
    · simp

theorem split_characterization
    (hs : ∀ g ∈ K, g.left ∈ translations φ K) (g : Aff φ) :
    g ∈ K ↔ g.left ∈ translations φ K ∧ g.right ∈ slopes φ K := by
  constructor
  · exact fun hg => ⟨hs g hg, ⟨g, hg, rfl⟩⟩
  · rintro ⟨hl, h, hh, hr⟩
    change h.right = g.right at hr
    have hi : SemidirectProduct.inr h.right ∈ K := by
      have he : (SemidirectProduct.inl h.left)⁻¹ * h =
          SemidirectProduct.inr h.right := by
        ext <;> simp
      rw [← he]
      exact K.mul_mem (K.inv_mem (hs h hh)) hh
    have he : g = SemidirectProduct.inl g.left * SemidirectProduct.inr h.right := by
      ext <;> simp [hr]
    rw [he]
    exact K.mul_mem hl hi

/-- Averaging yields a real translation conjugate with no residual cocycle. -/
theorem exists_split_translate [Finite V] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V)) :
    ∃ v : V, ∀ g ∈ translatedSubgroup φ K v,
      g.left ∈ translations φ (translatedSubgroup φ K v) := by
  obtain ⟨v, hv⟩ := exists_fixed_coset φ K hcop
  refine ⟨v, fun g hg => ?_⟩
  rw [translations_translated]
  apply (QuotientGroup.eq_one_iff g.left).mp
  have he := hv (SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹) hg
  have hact :
      act φ (SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹) v =
        v * g.left := by
    simpa [act] using translated_act φ v g 1
  rw [hact, map_mul] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

end CoprimeAffine
