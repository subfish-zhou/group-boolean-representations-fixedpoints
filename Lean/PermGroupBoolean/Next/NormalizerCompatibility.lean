import PermGroupBoolean.Next.NormalizerFPFEndpoints
import PermGroupBoolean.Next.RefinedNilpotentFPF

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF
open RefinedTernary (ActualSubgroup ActualQuotient SourceOrbit)

namespace NormalizerTernary

variable {n : ℕ}

section Normal

variable (g : BoolSeq n → BoolSeq n) [(ActualSubgroup g).Normal]

theorem normalizerEnvelope_eq_envelope : normalizerEnvelope g = envelope g := by
  apply inf_eq_left.mpr
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer (sym_le_envelope g)).mp
    inferInstance

def normalizerEnvelopeEquiv : normalizerEnvelope g ≃* envelope g :=
  MulEquiv.subgroupCongr (normalizerEnvelope_eq_envelope g)

@[simp] theorem normalizerEnvelopeEquiv_val (σ : normalizerEnvelope g) :
    (normalizerEnvelopeEquiv g σ).val = σ.val := rfl

theorem normalizerEnvelopeEquiv_map :
    (NormalizerSubgroup g).map (normalizerEnvelopeEquiv g).toMonoidHom =
      ActualSubgroup g := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact hτ
  · intro hσ
    let τ : normalizerEnvelope g := ⟨σ.val, sym_le_normalizerEnvelope g hσ⟩
    exact ⟨τ, hσ, Subtype.ext rfl⟩

def normalizerQuotientEquiv : NormalizerQuotient g ≃* ActualQuotient g :=
  QuotientGroup.congr (NormalizerSubgroup g) (ActualSubgroup g)
    (normalizerEnvelopeEquiv g) (normalizerEnvelopeEquiv_map g)

@[simp] theorem normalizerQuotientEquiv_mk (σ : normalizerEnvelope g) :
    normalizerQuotientEquiv g (QuotientGroup.mk' (NormalizerSubgroup g) σ) =
      QuotientGroup.mk' (ActualSubgroup g) (normalizerEnvelopeEquiv g σ) :=
  QuotientGroup.congr_mk' _ _ _ _ _

theorem sourceAction_normal_compatibility (σ : normalizerEnvelope g) :
    sourceAction g σ = RefinedTernary.sourceAction g (normalizerEnvelopeEquiv g σ) := by
  apply Equiv.Perm.ext
  intro q
  induction q using Quotient.inductionOn with
  | h A => rfl

theorem quotientAction_normal_compatibility (q : NormalizerQuotient g) :
    quotientAction g q =
      RefinedTernary.quotientAction g (normalizerQuotientEquiv g q) := by
  induction q using QuotientGroup.induction_on with
  | H σ =>
    change sourceAction g σ = RefinedTernary.quotientAction g
      (normalizerQuotientEquiv g (QuotientGroup.mk' (NormalizerSubgroup g) σ))
    rw [normalizerQuotientEquiv_mk]
    exact sourceAction_normal_compatibility g σ

theorem normalizerQuotient_nilpotent_of_actual [Group.IsNilpotent (ActualQuotient g)] :
    Group.IsNilpotent (NormalizerQuotient g) :=
  nilpotent_of_surjective (normalizerQuotientEquiv g).symm.toMonoidHom
    (normalizerQuotientEquiv g).symm.surjective

theorem normalizerQuotient_nilpotent_iff_actual :
    Group.IsNilpotent (NormalizerQuotient g) ↔ Group.IsNilpotent (ActualQuotient g) := by
  constructor
  · intro h
    letI := h
    exact nilpotent_of_surjective (normalizerQuotientEquiv g).toMonoidHom
      (normalizerQuotientEquiv g).surjective
  · intro h
    letI := h
    exact normalizerQuotient_nilpotent_of_actual g

theorem actualSubgroup_isSubnormal : (ActualSubgroup g).IsSubnormal :=
  Subgroup.Normal.isSubnormal inferInstance

end Normal

section OldDirectHypotheses

variable (g : BoolSeq n → BoolSeq n)
  [(ActualSubgroup g).Normal] [Group.IsNilpotent (ActualQuotient g)]

noncomputable def normalAdaptedMap : BoolSeq n → BoolSeq n :=
  letI := normalizerQuotient_nilpotent_of_actual g
  compiledMap g

theorem normalAdaptedMap_spec
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (normalAdaptedMap g) = Sym g ∧ FixedPointFree (normalAdaptedMap g) ∧
      (∀ A, A ∉ writable g → normalAdaptedMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → normalAdaptedMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        normalAdaptedMap g A = BoolSeq.zero ∨ normalAdaptedMap g A = BoolSeq.one ∨
          normalAdaptedMap g A = A.complement) ∧
      decodedSkeleton g (normalAdaptedMap g) = skeleton g := by
  letI := normalizerQuotient_nilpotent_of_actual g
  exact compiledMap_spec_of_subnormal g h0 h1 (actualSubgroup_isSubnormal g)

theorem exists_exact_fpf_preserving_of_old_normal_hypotheses
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨normalAdaptedMap g, normalAdaptedMap_spec g h0 h1⟩

end OldDirectHypotheses

section OldNormalizedHypotheses

variable (f : BoolSeq n → BoolSeq n)
  [(ActualSubgroup (endpointSwapNormalize f)).Normal]
  [Group.IsNilpotent (ActualQuotient (endpointSwapNormalize f))]

noncomputable def normalizedNormalAdaptedMap : BoolSeq n → BoolSeq n :=
  normalAdaptedMap (endpointSwapNormalize f)

theorem normalizedNormalAdaptedMap_spec [NeZero n] :
    Sym (normalizedNormalAdaptedMap f) = Sym f ∧
      FixedPointFree (normalizedNormalAdaptedMap f) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedNormalAdaptedMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedNormalAdaptedMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        normalizedNormalAdaptedMap f A = BoolSeq.zero ∨
          normalizedNormalAdaptedMap f A = BoolSeq.one ∨
          normalizedNormalAdaptedMap f A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedNormalAdaptedMap f) =
        skeleton (endpointSwapNormalize f) := by
  have h := normalAdaptedMap_spec (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h.2⟩

theorem exists_exact_fpf_preserving_of_old_normalized_hypotheses [NeZero n] :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedNormalAdaptedMap f, normalizedNormalAdaptedMap_spec f⟩

end OldNormalizedHypotheses
end NormalizerTernary
