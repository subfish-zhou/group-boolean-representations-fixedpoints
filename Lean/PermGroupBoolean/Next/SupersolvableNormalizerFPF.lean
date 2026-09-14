import PermGroupBoolean.Next.SupersolvableThreeColors
import PermGroupBoolean.Next.NormalizerTernaryFPF

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF
open RefinedTernary (SourceOrbit ternaryWrite)
open NormalizerTernary (NormalizerQuotient normalizerEnvelope actionImage
  quotientAction sourceAction NormalizerSubgroup)

namespace SupersolvableNormalizerFPF

variable {n : ℕ} (g : BoolSeq n → BoolSeq n)
  [FiniteSupersolvable.IsSupersolvable (NormalizerQuotient g)]

theorem actionImage_supersolvable : FiniteSupersolvable.IsSupersolvable (actionImage g) :=
  FiniteSupersolvable.range (quotientAction g)

theorem exists_source_colouring :
    ∃ c : SourceOrbit g → Fin 3,
      ∀ σ ∈ actionImage g, (∀ x, c (σ x) = c x) → σ = 1 := by
  letI := actionImage_supersolvable g
  exact SupersolvableThreeColors.exists_distinguishing_perm (SourceOrbit g) (actionImage g)

noncomputable def selectedColour : SourceOrbit g → Fin 3 :=
  Classical.choose (exists_source_colouring g)

theorem selectedColour_rigid :
    ∀ σ ∈ actionImage g, (∀ x, selectedColour g (σ x) = selectedColour g x) → σ = 1 :=
  Classical.choose_spec (exists_source_colouring g)

theorem selectedColour_stabilizer (σ : normalizerEnvelope g) :
    (∀ x, selectedColour g (sourceAction g σ x) = selectedColour g x) ↔
      σ.val ∈ Sym g := by
  constructor
  · intro h
    exact (NormalizerTernary.sourceAction_eq_one_iff g σ).mp
      (selectedColour_rigid g _ ⟨QuotientGroup.mk' (NormalizerSubgroup g) σ, rfl⟩ h)
  · intro h x
    rw [(NormalizerTernary.sourceAction_eq_one_iff g σ).mpr h]
    rfl

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  ternaryWrite g (selectedColour g)

theorem compiledMap_bounds
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym g ≤ Sym (compiledMap g) ∧ Sym (compiledMap g) ≤ envelope g :=
  NormalizerTernary.ternaryWrite_bounds g (selectedColour g) h0 h1

theorem compiledMap_intersection
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (compiledMap g) ⊓ normalizerEnvelope g = Sym g :=
  NormalizerTernary.ternaryWrite_intersection_of_rigid g (selectedColour g) h0 h1
    (selectedColour_rigid g)

theorem sym_compiledMap_of_subnormal
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (RefinedTernary.ActualSubgroup g).IsSubnormal) :
    Sym (compiledMap g) = Sym g :=
  NormalizerEscape.eq_of_subnormal_intersection
    (compiledMap_bounds g h0 h1).1 (compiledMap_bounds g h0 h1).2 hsub
    (compiledMap_intersection g h0 h1)

theorem sym_compiledMap_of_nilpotent_envelope [Group.IsNilpotent (envelope g)]
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (compiledMap g) = Sym g :=
  NormalizerEscape.eq_of_nilpotent_intersection
    (compiledMap_bounds g h0 h1).1 (compiledMap_bounds g h0 h1).2
    (compiledMap_intersection g h0 h1)

theorem compiledMap_properties
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    FixedPointFree (compiledMap g) ∧
      (∀ A, A ∉ writable g → compiledMap g A = g A) ∧
      (∀ A, A ∉ saturatedSources g → compiledMap g A = g A) ∧
      (∀ A, A ∈ writable g →
        compiledMap g A = BoolSeq.zero ∨ compiledMap g A = BoolSeq.one ∨
          compiledMap g A = A.complement) ∧
      decodedSkeleton g (compiledMap g) = skeleton g :=
  ⟨RefinedTernary.ternaryWrite_fpf g (selectedColour g) h0 h1,
    fun _ hA => RefinedTernary.ternaryWrite_outside g (selectedColour g) hA,
    fun _ hA => RefinedTernary.ternaryWrite_outside_saturated g (selectedColour g) hA,
    fun _ hA => RefinedTernary.ternaryWrite_palette g (selectedColour g) hA,
    RefinedTernary.decodedSkeleton_ternaryWrite g (selectedColour g)⟩

theorem compiledMap_endpoints
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    compiledMap g BoolSeq.zero = g BoolSeq.zero ∧
      compiledMap g BoolSeq.one = g BoolSeq.one :=
  RefinedTernary.ternaryWrite_endpoints g (selectedColour g) h0 h1

end SupersolvableNormalizerFPF
