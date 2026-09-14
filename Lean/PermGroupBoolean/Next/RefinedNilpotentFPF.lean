import PermGroupBoolean.Next.RefinedTernary
import PermGroupBoolean.Next.NilpotentThreeColors

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary

namespace RefinedNilpotentFPF

variable {n : ℕ}

section Direct

variable (g : BoolSeq n → BoolSeq n)
  [(ActualSubgroup g).Normal] [Group.IsNilpotent (ActualQuotient g)]

theorem exists_source_colouring :
    ∃ c : SourceOrbit g → Fin 3,
      ∀ σ ∈ actionImage g, (∀ x, c (σ x) = c x) → σ = 1 := by
  letI := actionImage_nilpotent g
  exact NilpotentThreeColors.exists_distinguishing_perm (SourceOrbit g) (actionImage g)

noncomputable def selectedColour : SourceOrbit g → Fin 3 :=
  Classical.choose (exists_source_colouring g)

theorem selectedColour_rigid :
    ∀ σ ∈ actionImage g, (∀ x, selectedColour g (σ x) = selectedColour g x) → σ = 1 :=
  Classical.choose_spec (exists_source_colouring g)

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  ternaryWrite g (selectedColour g)

theorem compiledMap_spec
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (compiledMap g) = Sym g ∧ FixedPointFree (compiledMap g) ∧
      (∀ A, A ∉ writable g → compiledMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → compiledMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one ∨
          compiledMap g A = A.complement) ∧
      decodedSkeleton g (compiledMap g) = skeleton g :=
  writeback_of_rigid_colouring g (selectedColour g) h0 h1 (selectedColour_rigid g)

theorem sym_compiledMap
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (compiledMap g) = Sym g :=
  (compiledMap_spec g h0 h1).1

theorem compiledMap_fpf
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FixedPointFree (compiledMap g) :=
  (compiledMap_spec g h0 h1).2.1

theorem compiledMap_eq_original {A : BoolSeq n} (hA : A ∉ writable g) :
    compiledMap g A = g A :=
  ternaryWrite_outside g (selectedColour g) hA

theorem compiledMap_eq_original_outside_saturated
    {A : BoolSeq n} (hA : A ∉ saturatedSources g) :
    compiledMap g A = g A :=
  ternaryWrite_outside_saturated g (selectedColour g) hA

theorem compiledMap_on_source (A : Source g) :
    compiledMap g A.val = colourValue A.val (selectedColour g (sourceClass g A)) :=
  ternaryWrite_on_source g (selectedColour g) A

theorem compiledMap_palette {A : BoolSeq n} (hA : A ∈ writable g) :
    compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one ∨
      compiledMap g A = A.complement :=
  ternaryWrite_palette g (selectedColour g) hA

theorem compiledMap_decode :
    decodedSkeleton g (compiledMap g) = skeleton g :=
  decodedSkeleton_ternaryWrite g (selectedColour g)

theorem compiledMap_endpoints
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    compiledMap g BoolSeq.zero = g BoolSeq.zero ∧
      compiledMap g BoolSeq.one = g BoolSeq.one :=
  ternaryWrite_endpoints g (selectedColour g) h0 h1

theorem exists_exact_fpf
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym g ∧ FixedPointFree h :=
  ⟨compiledMap g, sym_compiledMap g h0 h1, compiledMap_fpf g h0 h1⟩

theorem exists_exact_fpf_preserving
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym g ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable g → h A = g A) ∧
      (∀ A, A ∉ saturatedSources g → h A = g A) ∧
      (∀ A, A ∈ writable g →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton g h = skeleton g :=
  ⟨compiledMap g, compiledMap_spec g h0 h1⟩

theorem fpfRepresentable
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FPFRepresentable (Sym g) :=
  exists_exact_fpf g h0 h1

end Direct

section Normalized

variable (f : BoolSeq n → BoolSeq n)
  [(ActualSubgroup (endpointSwapNormalize f)).Normal]
  [Group.IsNilpotent (ActualQuotient (endpointSwapNormalize f))]

noncomputable def normalizedCompiledMap : BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f)

theorem normalizedCompiledMap_spec [NeZero n] :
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
  have h := compiledMap_spec (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h.2⟩

theorem sym_normalizedCompiledMap [NeZero n] :
    Sym (normalizedCompiledMap f) = Sym f :=
  (normalizedCompiledMap_spec f).1

theorem normalizedCompiledMap_fpf [NeZero n] :
    FixedPointFree (normalizedCompiledMap f) :=
  (normalizedCompiledMap_spec f).2.1

theorem normalizedCompiledMap_eq_normalized
    {A : BoolSeq n} (hA : A ∉ writable (endpointSwapNormalize f)) :
    normalizedCompiledMap f A = endpointSwapNormalize f A :=
  compiledMap_eq_original (endpointSwapNormalize f) hA

theorem normalizedCompiledMap_eq_normalized_outside_saturated
    {A : BoolSeq n} (hA : A ∉ saturatedSources (endpointSwapNormalize f)) :
    normalizedCompiledMap f A = endpointSwapNormalize f A :=
  compiledMap_eq_original_outside_saturated (endpointSwapNormalize f) hA

theorem normalizedCompiledMap_palette
    {A : BoolSeq n} (hA : A ∈ writable (endpointSwapNormalize f)) :
    normalizedCompiledMap f A = BoolSeq.zero ∨ normalizedCompiledMap f A = BoolSeq.one ∨
      normalizedCompiledMap f A = A.complement :=
  compiledMap_palette (endpointSwapNormalize f) hA

theorem normalizedCompiledMap_decode :
    decodedSkeleton (endpointSwapNormalize f) (normalizedCompiledMap f) =
      skeleton (endpointSwapNormalize f) :=
  compiledMap_decode (endpointSwapNormalize f)

theorem normalizedCompiledMap_endpoints [NeZero n] :
    normalizedCompiledMap f BoolSeq.zero = endpointSwapNormalize f BoolSeq.zero ∧
      normalizedCompiledMap f BoolSeq.one = endpointSwapNormalize f BoolSeq.one :=
  compiledMap_endpoints (endpointSwapNormalize f)
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

theorem exists_exact_fpf_of_normalized_nilpotent [NeZero n] :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧ FixedPointFree h :=
  ⟨normalizedCompiledMap f, sym_normalizedCompiledMap f, normalizedCompiledMap_fpf f⟩

theorem exists_exact_fpf_preserving_of_normalized_nilpotent [NeZero n] :
    ∃ h : BoolSeq n → BoolSeq n,
      Sym h = Sym f ∧ FixedPointFree h ∧
      (∀ A, A ∉ writable (endpointSwapNormalize f) → h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∉ saturatedSources (endpointSwapNormalize f) →
        h A = endpointSwapNormalize f A) ∧
      (∀ A, A ∈ writable (endpointSwapNormalize f) →
        h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
      decodedSkeleton (endpointSwapNormalize f) h = skeleton (endpointSwapNormalize f) :=
  ⟨normalizedCompiledMap f, normalizedCompiledMap_spec f⟩

theorem fpfRepresentable_of_normalized_nilpotent [NeZero n] :
    FPFRepresentable (Sym f) :=
  exists_exact_fpf_of_normalized_nilpotent f

end Normalized

theorem actual_quotient_nilpotent_of_commutator (g : BoolSeq n → BoolSeq n)
    (hcomm : ⁅envelope g, envelope g⁆ ≤ Sym g) :
    letI := actual_normal g hcomm
    Group.IsNilpotent (ActualQuotient g) := by
  letI := actual_normal g hcomm
  letI : CommGroup (ActualQuotient g) :=
    { inferInstanceAs (Group (ActualQuotient g)) with
      mul_comm := fun a b => (actual_quotient_commutative g hcomm).comm a b }
  infer_instance

end RefinedNilpotentFPF
