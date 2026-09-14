import PermGroupBoolean.Next.SupersolvableNormalizerFPF

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF
open NormalizerTernary (NormalizerQuotient)

namespace SupersolvableNormalizerFPF

variable {n : ℕ}

section Direct

variable (g : BoolSeq n → BoolSeq n)
  [FiniteSupersolvable.IsSupersolvable (NormalizerQuotient g)]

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

end Direct

section Normalized

variable (f : BoolSeq n → BoolSeq n)
  [FiniteSupersolvable.IsSupersolvable (NormalizerQuotient (endpointSwapNormalize f))]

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

theorem normalizedCompiledMap_endpoints [NeZero n] :
    normalizedCompiledMap f BoolSeq.zero = endpointSwapNormalize f BoolSeq.zero ∧
      normalizedCompiledMap f BoolSeq.one = endpointSwapNormalize f BoolSeq.one :=
  compiledMap_endpoints (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

end Normalized
end SupersolvableNormalizerFPF
