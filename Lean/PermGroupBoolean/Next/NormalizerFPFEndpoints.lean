import PermGroupBoolean.Next.NormalizerTernaryFPF

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF

namespace NormalizerTernary

variable {n : ℕ}

section Subnormal

variable (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (NormalizerQuotient g)]

theorem compiledMap_spec_of_subnormal
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (RefinedTernary.ActualSubgroup g).IsSubnormal) :
    Sym (compiledMap g) = Sym g ∧ FixedPointFree (compiledMap g) ∧
      (∀ A, A ∉ writable g → compiledMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → compiledMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one ∨
          compiledMap g A = A.complement) ∧
      decodedSkeleton g (compiledMap g) = skeleton g :=
  ⟨sym_compiledMap_of_subnormal g h0 h1 hsub, compiledMap_properties g h0 h1⟩

theorem exists_exact_fpf_preserving_of_subnormal
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (RefinedTernary.ActualSubgroup g).IsSubnormal) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨compiledMap g, compiledMap_spec_of_subnormal g h0 h1 hsub⟩

theorem fpfRepresentable_of_subnormal
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (RefinedTernary.ActualSubgroup g).IsSubnormal) :
    FPFRepresentable (Sym g) :=
  ⟨compiledMap g, sym_compiledMap_of_subnormal g h0 h1 hsub,
    (compiledMap_properties g h0 h1).1⟩

end Subnormal

section NormalizedSubnormal

variable (f : BoolSeq n → BoolSeq n)
  [Group.IsNilpotent (NormalizerQuotient (endpointSwapNormalize f))]

noncomputable def normalizedCompiledMap : BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f)

theorem normalizedCompiledMap_spec_of_subnormal [NeZero n]
    (hsub : (RefinedTernary.ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    Sym (normalizedCompiledMap f) = Sym f ∧ FixedPointFree (normalizedCompiledMap f) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedCompiledMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedCompiledMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        normalizedCompiledMap f A = BoolSeq.zero ∨
          normalizedCompiledMap f A = BoolSeq.one ∨
          normalizedCompiledMap f A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedCompiledMap f) =
        skeleton (endpointSwapNormalize f) := by
  have h := compiledMap_spec_of_subnormal (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2 hsub
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h.2⟩

theorem exists_exact_fpf_preserving_of_normalized_subnormal [NeZero n]
    (hsub : (RefinedTernary.ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedCompiledMap f, normalizedCompiledMap_spec_of_subnormal f hsub⟩

theorem fpfRepresentable_of_normalized_subnormal [NeZero n]
    (hsub : (RefinedTernary.ActualSubgroup (endpointSwapNormalize f)).IsSubnormal) :
    FPFRepresentable (Sym f) :=
  ⟨normalizedCompiledMap f, (normalizedCompiledMap_spec_of_subnormal f hsub).1,
    (normalizedCompiledMap_spec_of_subnormal f hsub).2.1⟩

end NormalizedSubnormal

section EnvelopeNilpotent

variable (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (envelope g)]

noncomputable def nilpotentCompiledMap : BoolSeq n → BoolSeq n :=
  letI := normalizerQuotient_nilpotent g
  compiledMap g

theorem nilpotentCompiledMap_spec
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (nilpotentCompiledMap g) = Sym g ∧ FixedPointFree (nilpotentCompiledMap g) ∧
      (∀ A, A ∉ writable g → nilpotentCompiledMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → nilpotentCompiledMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        nilpotentCompiledMap g A = BoolSeq.zero ∨ nilpotentCompiledMap g A = BoolSeq.one ∨
          nilpotentCompiledMap g A = A.complement) ∧
      decodedSkeleton g (nilpotentCompiledMap g) = skeleton g := by
  letI := normalizerQuotient_nilpotent g
  exact ⟨sym_compiledMap_of_nilpotent g h0 h1, compiledMap_properties g h0 h1⟩

theorem exists_exact_fpf_preserving_of_nilpotent_envelope
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨nilpotentCompiledMap g, nilpotentCompiledMap_spec g h0 h1⟩

theorem fpfRepresentable_of_nilpotent_envelope
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FPFRepresentable (Sym g) :=
  ⟨nilpotentCompiledMap g, (nilpotentCompiledMap_spec g h0 h1).1,
    (nilpotentCompiledMap_spec g h0 h1).2.1⟩

end EnvelopeNilpotent

section NormalizedEnvelopeNilpotent

variable (f : BoolSeq n → BoolSeq n)
  [Group.IsNilpotent (envelope (endpointSwapNormalize f))]

noncomputable def normalizedNilpotentCompiledMap : BoolSeq n → BoolSeq n :=
  nilpotentCompiledMap (endpointSwapNormalize f)

theorem normalizedNilpotentCompiledMap_spec [NeZero n] :
    Sym (normalizedNilpotentCompiledMap f) = Sym f ∧
      FixedPointFree (normalizedNilpotentCompiledMap f) ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) →
        normalizedNilpotentCompiledMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        normalizedNilpotentCompiledMap f A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        normalizedNilpotentCompiledMap f A = BoolSeq.zero ∨
          normalizedNilpotentCompiledMap f A = BoolSeq.one ∨
          normalizedNilpotentCompiledMap f A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) (normalizedNilpotentCompiledMap f) =
        skeleton (endpointSwapNormalize f) := by
  have h := nilpotentCompiledMap_spec (endpointSwapNormalize f)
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
  ⟨normalizedNilpotentCompiledMap f, normalizedNilpotentCompiledMap_spec f⟩

theorem fpfRepresentable_of_normalized_nilpotent_envelope [NeZero n] :
    FPFRepresentable (Sym f) :=
  ⟨normalizedNilpotentCompiledMap f, (normalizedNilpotentCompiledMap_spec f).1,
    (normalizedNilpotentCompiledMap_spec f).2.1⟩

end NormalizedEnvelopeNilpotent
end NormalizerTernary
