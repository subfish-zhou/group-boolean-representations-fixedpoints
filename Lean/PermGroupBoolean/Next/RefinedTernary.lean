import PermGroupBoolean.Next.RefinedTernaryWrite
import Mathlib.GroupTheory.Nilpotent

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF

namespace RefinedTernary

variable {n : ℕ}

section Normal

variable (g : BoolSeq n → BoolSeq n) [(ActualSubgroup g).Normal]

theorem actionImage_nilpotent [Group.IsNilpotent (ActualQuotient g)] :
    Group.IsNilpotent (actionImage g) :=
  nilpotent_of_surjective (quotientAction g).rangeRestrict
    (quotientAction g).rangeRestrict_surjective

theorem quotient_rigidity_of_image_rigidity (c : SourceOrbit g → Fin 3)
    (hrigid : ∀ σ ∈ actionImage g, (∀ x, c (σ x) = c x) → σ = 1) :
    ∀ q : ActualQuotient g, (∀ x, c (quotientAction g q x) = c x) → q = 1 := by
  intro q hq
  apply quotientAction_injective g
  rw [map_one]
  exact hrigid _ ⟨q, rfl⟩ hq

theorem sym_ternaryWrite_of_quotient_rigid (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hrigid : ∀ q : ActualQuotient g,
      (∀ x, c (quotientAction g q x) = c x) → q = 1) :
    Sym (ternaryWrite g c) = Sym g := by
  apply le_antisymm
  · intro σ hσ
    let s : envelope g := ⟨σ, ternaryWrite_sym_le_envelope g c h0 h1 hσ⟩
    exact (QuotientGroup.eq_one_iff s).mp
      (hrigid (QuotientGroup.mk' (ActualSubgroup g) s)
        (ternaryWrite_sym_preserves_colour g c h0 h1 s hσ))
  · exact sym_le_ternaryWrite g c

/-- Conditional write-back helper, not a nilpotent colouring existence theorem. -/
theorem writeback_of_rigid_colouring (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hrigid : ∀ σ ∈ actionImage g, (∀ x, c (σ x) = c x) → σ = 1) :
    Sym (ternaryWrite g c) = Sym g ∧ FixedPointFree (ternaryWrite g c) ∧
      (∀ A, A ∉ writable g → ternaryWrite g c A = g A) ∧
      (∀ A, A ∉ saturatedSources g → ternaryWrite g c A = g A) ∧
      (∀ A, A ∈ writable g →
        ternaryWrite g c A = BoolSeq.zero ∨ ternaryWrite g c A = BoolSeq.one ∨
          ternaryWrite g c A = A.complement) ∧
      decodedSkeleton g (ternaryWrite g c) = skeleton g :=
  ⟨sym_ternaryWrite_of_quotient_rigid g c h0 h1
      (quotient_rigidity_of_image_rigidity g c hrigid),
    ternaryWrite_fpf g c h0 h1,
    fun _ hA => ternaryWrite_outside g c hA,
    fun _ hA => ternaryWrite_outside_saturated g c hA,
    fun _ hA => ternaryWrite_palette g c hA,
    decodedSkeleton_ternaryWrite g c⟩

end Normal

noncomputable def normalizedTernaryWrite (f : BoolSeq n → BoolSeq n)
    (c : SourceOrbit (endpointSwapNormalize f) → Fin 3) : BoolSeq n → BoolSeq n :=
  ternaryWrite (endpointSwapNormalize f) c

theorem normalizedTernaryWrite_fpf [NeZero n] (f : BoolSeq n → BoolSeq n)
    (c : SourceOrbit (endpointSwapNormalize f) → Fin 3) :
    FixedPointFree (normalizedTernaryWrite f c) :=
  ternaryWrite_fpf _ c (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

/-- The colouring remains explicit until the independent production lemma is available. -/
theorem normalized_writeback_of_rigid_colouring [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    [(ActualSubgroup (endpointSwapNormalize f)).Normal]
    (c : SourceOrbit (endpointSwapNormalize f) → Fin 3)
    (hrigid : ∀ σ ∈ actionImage (endpointSwapNormalize f),
      (∀ x, c (σ x) = c x) → σ = 1) :
    Sym (normalizedTernaryWrite f c) = Sym f ∧
      FixedPointFree (normalizedTernaryWrite f c) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedTernaryWrite f c A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedTernaryWrite f c A = endpointSwapNormalize f A) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedTernaryWrite f c) =
        skeleton (endpointSwapNormalize f) := by
  have h := writeback_of_rigid_colouring (endpointSwapNormalize f) c
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2 hrigid
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end RefinedTernary
