import PermGroupBoolean.Next.SupersolvableNormalizerFPFEndpoints
import PermGroupBoolean.Next.NormalizerCompatibility

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF
open RefinedTernary (ActualSubgroup ActualQuotient)
open NormalizerTernary (NormalizerQuotient)

namespace SupersolvableNormalizerFPF

variable {n : ℕ}

theorem normalizerQuotient_supersolvable_of_nilpotent (g : BoolSeq n → BoolSeq n)
    [Group.IsNilpotent (NormalizerQuotient g)] :
    FiniteSupersolvable.IsSupersolvable (NormalizerQuotient g) :=
  FiniteSupersolvable.of_nilpotent (NormalizerQuotient g)

theorem normalizerQuotient_supersolvable_of_actual (g : BoolSeq n → BoolSeq n)
    [(ActualSubgroup g).Normal] [FiniteSupersolvable.IsSupersolvable (ActualQuotient g)] :
    FiniteSupersolvable.IsSupersolvable (NormalizerQuotient g) :=
  FiniteSupersolvable.of_mulEquiv (NormalizerTernary.normalizerQuotientEquiv g).symm

theorem normalizerQuotient_supersolvable_of_nilpotent_envelope
    (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (envelope g)] :
    FiniteSupersolvable.IsSupersolvable (NormalizerQuotient g) := by
  letI := NormalizerTernary.normalizerQuotient_nilpotent g
  exact normalizerQuotient_supersolvable_of_nilpotent g

section NilpotentQuotient

variable (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (NormalizerQuotient g)]

noncomputable def nilpotentQuotientMap : BoolSeq n → BoolSeq n :=
  letI := normalizerQuotient_supersolvable_of_nilpotent g
  compiledMap g

theorem nilpotentQuotientMap_spec
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (ActualSubgroup g).IsSubnormal) :
    Sym (nilpotentQuotientMap g) = Sym g ∧ FixedPointFree (nilpotentQuotientMap g) ∧
      (∀ A, A ∉ writable g → nilpotentQuotientMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → nilpotentQuotientMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        nilpotentQuotientMap g A = BoolSeq.zero ∨ nilpotentQuotientMap g A = BoolSeq.one ∨
          nilpotentQuotientMap g A = A.complement) ∧
      decodedSkeleton g (nilpotentQuotientMap g) = skeleton g := by
  letI := normalizerQuotient_supersolvable_of_nilpotent g
  exact compiledMap_spec_of_subnormal g h0 h1 hsub

theorem exists_exact_fpf_preserving_of_nilpotent_quotient
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (ActualSubgroup g).IsSubnormal) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨nilpotentQuotientMap g, nilpotentQuotientMap_spec g h0 h1 hsub⟩

theorem fpfRepresentable_of_nilpotent_quotient
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (ActualSubgroup g).IsSubnormal) :
    FPFRepresentable (Sym g) :=
  ⟨nilpotentQuotientMap g, (nilpotentQuotientMap_spec g h0 h1 hsub).1,
    (nilpotentQuotientMap_spec g h0 h1 hsub).2.1⟩

end NilpotentQuotient

section NormalizedNilpotentQuotient

variable (f : BoolSeq n → BoolSeq n)
  [Group.IsNilpotent (NormalizerQuotient (endpointSwapNormalize f))]

noncomputable def normalizedNilpotentQuotientMap : BoolSeq n → BoolSeq n :=
  nilpotentQuotientMap (endpointSwapNormalize f)

theorem normalizedNilpotentQuotientMap_spec [NeZero n]
    (hsub : (ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    Sym (normalizedNilpotentQuotientMap f) = Sym f ∧
      FixedPointFree (normalizedNilpotentQuotientMap f) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedNilpotentQuotientMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedNilpotentQuotientMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        normalizedNilpotentQuotientMap f A = BoolSeq.zero ∨
          normalizedNilpotentQuotientMap f A = BoolSeq.one ∨
          normalizedNilpotentQuotientMap f A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedNilpotentQuotientMap f) =
        skeleton (endpointSwapNormalize f) := by
  letI := normalizerQuotient_supersolvable_of_nilpotent (endpointSwapNormalize f)
  exact normalizedCompiledMap_spec_of_subnormal f hsub

theorem exists_exact_fpf_preserving_of_normalized_nilpotent_quotient [NeZero n]
    (hsub : (ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedNilpotentQuotientMap f, normalizedNilpotentQuotientMap_spec f hsub⟩

theorem fpfRepresentable_of_normalized_nilpotent_quotient [NeZero n]
    (hsub : (ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    FPFRepresentable (Sym f) :=
  ⟨normalizedNilpotentQuotientMap f, (normalizedNilpotentQuotientMap_spec f hsub).1,
    (normalizedNilpotentQuotientMap_spec f hsub).2.1⟩

end NormalizedNilpotentQuotient

section Normal

variable (g : BoolSeq n → BoolSeq n)
  [(ActualSubgroup g).Normal] [FiniteSupersolvable.IsSupersolvable (ActualQuotient g)]

noncomputable def normalAdaptedMap : BoolSeq n → BoolSeq n :=
  letI := normalizerQuotient_supersolvable_of_actual g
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
  letI := normalizerQuotient_supersolvable_of_actual g
  exact compiledMap_spec_of_subnormal g h0 h1 (NormalizerTernary.actualSubgroup_isSubnormal g)

theorem exists_exact_fpf_preserving_of_normal_actual_quotient
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨normalAdaptedMap g, normalAdaptedMap_spec g h0 h1⟩

theorem fpfRepresentable_of_normal_actual_quotient
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FPFRepresentable (Sym g) :=
  ⟨normalAdaptedMap g, (normalAdaptedMap_spec g h0 h1).1,
    (normalAdaptedMap_spec g h0 h1).2.1⟩

end Normal

section NormalizedNormal

variable (f : BoolSeq n → BoolSeq n)
  [(ActualSubgroup (endpointSwapNormalize f)).Normal]
  [FiniteSupersolvable.IsSupersolvable (ActualQuotient (endpointSwapNormalize f))]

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
  letI := normalizerQuotient_supersolvable_of_actual (endpointSwapNormalize f)
  exact normalizedCompiledMap_spec_of_subnormal f
    (NormalizerTernary.actualSubgroup_isSubnormal (endpointSwapNormalize f))

theorem exists_exact_fpf_preserving_of_normalized_normal_actual_quotient [NeZero n] :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedNormalAdaptedMap f, normalizedNormalAdaptedMap_spec f⟩

theorem fpfRepresentable_of_normalized_normal_actual_quotient [NeZero n] :
    FPFRepresentable (Sym f) :=
  ⟨normalizedNormalAdaptedMap f, (normalizedNormalAdaptedMap_spec f).1,
    (normalizedNormalAdaptedMap_spec f).2.1⟩

end NormalizedNormal

section NilpotentEnvelope

variable (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (envelope g)]

noncomputable def nilpotentEnvelopeMap : BoolSeq n → BoolSeq n :=
  letI := normalizerQuotient_supersolvable_of_nilpotent_envelope g
  compiledMap g

theorem nilpotentEnvelopeMap_spec
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (nilpotentEnvelopeMap g) = Sym g ∧ FixedPointFree (nilpotentEnvelopeMap g) ∧
      (∀ A, A ∉ writable g → nilpotentEnvelopeMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → nilpotentEnvelopeMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        nilpotentEnvelopeMap g A = BoolSeq.zero ∨ nilpotentEnvelopeMap g A = BoolSeq.one ∨
          nilpotentEnvelopeMap g A = A.complement) ∧
      decodedSkeleton g (nilpotentEnvelopeMap g) = skeleton g := by
  letI := normalizerQuotient_supersolvable_of_nilpotent_envelope g
  exact ⟨sym_compiledMap_of_nilpotent_envelope g h0 h1, compiledMap_properties g h0 h1⟩

theorem exists_exact_fpf_preserving_of_nilpotent_envelope
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨nilpotentEnvelopeMap g, nilpotentEnvelopeMap_spec g h0 h1⟩

theorem fpfRepresentable_of_nilpotent_envelope
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FPFRepresentable (Sym g) :=
  ⟨nilpotentEnvelopeMap g, (nilpotentEnvelopeMap_spec g h0 h1).1,
    (nilpotentEnvelopeMap_spec g h0 h1).2.1⟩

end NilpotentEnvelope

section NormalizedNilpotentEnvelope

variable (f : BoolSeq n → BoolSeq n)
  [Group.IsNilpotent (envelope (endpointSwapNormalize f))]

noncomputable def normalizedNilpotentEnvelopeMap : BoolSeq n → BoolSeq n :=
  nilpotentEnvelopeMap (endpointSwapNormalize f)

theorem normalizedNilpotentEnvelopeMap_spec [NeZero n] :
    Sym (normalizedNilpotentEnvelopeMap f) = Sym f ∧
      FixedPointFree (normalizedNilpotentEnvelopeMap f) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedNilpotentEnvelopeMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedNilpotentEnvelopeMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        normalizedNilpotentEnvelopeMap f A = BoolSeq.zero ∨
          normalizedNilpotentEnvelopeMap f A = BoolSeq.one ∨
          normalizedNilpotentEnvelopeMap f A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedNilpotentEnvelopeMap f) =
        skeleton (endpointSwapNormalize f) := by
  have h := nilpotentEnvelopeMap_spec (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h.2⟩

theorem exists_exact_fpf_preserving_of_normalized_nilpotent_envelope [NeZero n] :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedNilpotentEnvelopeMap f, normalizedNilpotentEnvelopeMap_spec f⟩

theorem fpfRepresentable_of_normalized_nilpotent_envelope [NeZero n] :
    FPFRepresentable (Sym f) :=
  ⟨normalizedNilpotentEnvelopeMap f, (normalizedNilpotentEnvelopeMap_spec f).1,
    (normalizedNilpotentEnvelopeMap_spec f).2.1⟩

end NormalizedNilpotentEnvelope
end SupersolvableNormalizerFPF
