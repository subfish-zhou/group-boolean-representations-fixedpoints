import PermGroupBoolean.Next.AffineConjugacy
import PermGroupBoolean.Next.AffineWriteback

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary RelativeColouring.Actual

namespace AffineActual

universe u v

variable {n : ℕ} {V : Type u} {A : Type v}
  [CommGroup V] [CommGroup A] [Fintype V] [Finite A]

section Direct

variable (g : BoolSeq n → BoolSeq n) (e : Source g ≃ V) (φ : A →* MulAut V)
  (hφ : Function.Injective φ) (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
  (hchart : AffineConjugacy.image e (imageH g) = CoprimeAffine.Gamma φ)

include hφ hcop hchart

theorem exactColouring : RelativeColouring.ExactColouring 3 (imageH g) (imageG g) :=
  AffineConjugacy.exists_three e φ hφ hcop (imageH g) (imageG g)
    (imageG_le_imageH g) (image_orbitClosed g) hchart

variable (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)

include h0 h1

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  AffineWriteback.compiledMap g h0 h1 (exactColouring g e φ hφ hcop hchart)

theorem compiledMap_spec :
    AffineWriteback.Spec g (compiledMap g e φ hφ hcop hchart h0 h1) :=
  AffineWriteback.compiledMap_spec g h0 h1 (exactColouring g e φ hφ hcop hchart)

theorem exists_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, AffineWriteback.Spec g h :=
  ⟨compiledMap g e φ hφ hcop hchart h0 h1,
    compiledMap_spec g e φ hφ hcop hchart h0 h1⟩

theorem fpfRepresentable : FPFRepresentable (Sym g) :=
  ⟨compiledMap g e φ hφ hcop hchart h0 h1,
    (compiledMap_spec g e φ hφ hcop hchart h0 h1).1,
    (compiledMap_spec g e φ hφ hcop hchart h0 h1).2.1⟩

end Direct

section Normalized

variable (f : BoolSeq n → BoolSeq n) [NeZero n]
  (e : Source (endpointSwapNormalize f) ≃ V) (φ : A →* MulAut V)
  (hφ : Function.Injective φ) (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
  (hchart : AffineConjugacy.image e (imageH (endpointSwapNormalize f)) =
    CoprimeAffine.Gamma φ)

include hφ hcop hchart

noncomputable def normalizedCompiledMap : BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f) e φ hφ hcop hchart
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

theorem normalizedCompiledMap_spec :
    Sym (normalizedCompiledMap f e φ hφ hcop hchart) = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f)
        (normalizedCompiledMap f e φ hφ hcop hchart) := by
  have h := compiledMap_spec (endpointSwapNormalize f) e φ hφ hcop hchart
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h⟩

theorem exists_normalized_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f) h :=
  ⟨normalizedCompiledMap f e φ hφ hcop hchart,
    normalizedCompiledMap_spec f e φ hφ hcop hchart⟩

theorem normalized_fpfRepresentable : FPFRepresentable (Sym f) :=
  ⟨normalizedCompiledMap f e φ hφ hcop hchart,
    (normalizedCompiledMap_spec f e φ hφ hcop hchart).1,
    (normalizedCompiledMap_spec f e φ hφ hcop hchart).2.2.1⟩

end Normalized
end AffineActual
