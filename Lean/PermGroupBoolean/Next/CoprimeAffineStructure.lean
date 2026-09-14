import PermGroupBoolean.Next.CoprimeAffineColourGlue

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V) (K : Subgroup (Aff φ))

theorem split_origin_orbit
    (hs : ∀ g ∈ K, g.left ∈ translations φ K) (x : V) :
    (∃ g ∈ K, act φ g 1 = x) ↔ x ∈ translations φ K := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa [act] using hs g hg
  · intro hx
    exact ⟨SemidirectProduct.inl x, hx, by simp⟩

variable (U : Subgroup V)

theorem stabilizerProjection_surjective :
    Function.Surjective (stabilizerProjection φ U) := by
  intro a
  refine ⟨⟨SemidirectProduct.inr a.val, ?_⟩, rfl⟩
  exact (mem_setStabilizer_iff φ U _).mpr ⟨U.one_mem, a.property⟩

theorem stabilizerProjection_kernel (g : setStabilizer φ U) :
    g ∈ (stabilizerProjection φ U).ker ↔
      ∃ u : U, g.val = SemidirectProduct.inl u.val := by
  constructor
  · intro hg
    have hr : g.val.right = 1 := congrArg Subtype.val hg
    exact ⟨⟨g.val.left, ((mem_setStabilizer_iff φ U _).mp g.property).1⟩,
      SemidirectProduct.ext rfl hr⟩
  · rintro ⟨u, hu⟩
    apply Subtype.ext
    change g.val.right = 1
    rw [hu]
    rfl

noncomputable def stabilizerQuotientEquiv :
    setStabilizer φ U ⧸ (stabilizerProjection φ U).ker ≃* linearStabilizer φ U :=
  QuotientGroup.quotientKerEquivOfSurjective (stabilizerProjection φ U)
    (stabilizerProjection_surjective φ U)

end CoprimeAffine
