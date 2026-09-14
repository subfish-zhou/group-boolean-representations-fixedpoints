import PermGroupBoolean.Next.NormalizerSourceQuotient
import PermGroupBoolean.Next.SubnormalNormalizerEscape
import PermGroupBoolean.Next.RefinedTernaryWrite
import PermGroupBoolean.Next.NilpotentThreeColors

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF
open RefinedTernary (Source SourceOrbit sourceClass colourValue colourValue_act
  colourValue_injective ternaryWrite ternaryWrite_on_source)

namespace NormalizerTernary

variable {n : ℕ}

theorem ternaryWrite_bounds (g : BoolSeq n → BoolSeq n) (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym g ≤ Sym (ternaryWrite g c) ∧ Sym (ternaryWrite g c) ≤ envelope g :=
  ⟨RefinedTernary.sym_le_ternaryWrite g c,
    RefinedTernary.ternaryWrite_sym_le_envelope g c h0 h1⟩

theorem ternaryWrite_sym_preserves_colour (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (σ : normalizerEnvelope g) (hσ : σ.val ∈ Sym (ternaryWrite g c)) :
    ∀ q, c (sourceAction g σ q) = c q := by
  letI := neZero_of_no_fixed_zero g h0
  intro q
  induction q using Quotient.inductionOn with
  | h A =>
    change c (sourceClass g (sourceAct g σ A)) = c (sourceClass g A)
    have hs := (Sym (ternaryWrite g c)).inv_mem hσ A.val
    change ternaryWrite g c (sourceAct g σ A).val =
      (ternaryWrite g c A.val).rightAct σ.val⁻¹ at hs
    rw [ternaryWrite_on_source g c (sourceAct g σ A),
      ternaryWrite_on_source g c A, ← colourValue_act] at hs
    have hp := writable_proper g h0 h1 (sourceAct g σ A).property
    exact colourValue_injective _ hp.1 hp.2 hs

theorem ternaryWrite_intersection_of_rigid (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hrigid : ∀ σ ∈ actionImage g, (∀ x, c (σ x) = c x) → σ = 1) :
    Sym (ternaryWrite g c) ⊓ normalizerEnvelope g = Sym g := by
  apply le_antisymm
  · intro σ hσ
    let s : normalizerEnvelope g := ⟨σ, hσ.2⟩
    have hs : sourceAction g s ∈ actionImage g :=
      ⟨QuotientGroup.mk' (NormalizerSubgroup g) s, rfl⟩
    exact (sourceAction_eq_one_iff g s).mp
      (hrigid _ hs (ternaryWrite_sym_preserves_colour g c h0 h1 s hσ.1))
  · exact le_inf (RefinedTernary.sym_le_ternaryWrite g c) (sym_le_normalizerEnvelope g)

theorem normalizerQuotient_nilpotent (g : BoolSeq n → BoolSeq n)
    [Group.IsNilpotent (envelope g)] : Group.IsNilpotent (NormalizerQuotient g) := by
  letI : Group.IsNilpotent (normalizerEnvelope g) :=
    NormalizerEscape.nilpotent_of_le (normalizerEnvelope_le_envelope g)
  infer_instance

section QuotientNilpotent

variable (g : BoolSeq n → BoolSeq n) [Group.IsNilpotent (NormalizerQuotient g)]

theorem actionImage_nilpotent : Group.IsNilpotent (actionImage g) :=
  nilpotent_of_surjective (quotientAction g).rangeRestrict
    (quotientAction g).rangeRestrict_surjective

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

theorem selectedColour_stabilizer (σ : normalizerEnvelope g) :
    (∀ x, selectedColour g (sourceAction g σ x) = selectedColour g x) ↔
      σ.val ∈ Sym g := by
  constructor
  · intro h
    exact (sourceAction_eq_one_iff g σ).mp
      (selectedColour_rigid g _ ⟨QuotientGroup.mk' (NormalizerSubgroup g) σ, rfl⟩ h)
  · intro h x
    rw [(sourceAction_eq_one_iff g σ).mpr h]
    rfl

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  ternaryWrite g (selectedColour g)

theorem compiledMap_bounds
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym g ≤ Sym (compiledMap g) ∧ Sym (compiledMap g) ≤ envelope g :=
  ternaryWrite_bounds g (selectedColour g) h0 h1

theorem compiledMap_intersection
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (compiledMap g) ⊓ normalizerEnvelope g = Sym g :=
  ternaryWrite_intersection_of_rigid g (selectedColour g) h0 h1 (selectedColour_rigid g)

theorem sym_compiledMap_of_subnormal
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hsub : (RefinedTernary.ActualSubgroup g).IsSubnormal) :
    Sym (compiledMap g) = Sym g :=
  NormalizerEscape.eq_of_subnormal_intersection
    (compiledMap_bounds g h0 h1).1 (compiledMap_bounds g h0 h1).2 hsub
    (compiledMap_intersection g h0 h1)

theorem sym_compiledMap_of_nilpotent [Group.IsNilpotent (envelope g)]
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

end QuotientNilpotent
end NormalizerTernary
