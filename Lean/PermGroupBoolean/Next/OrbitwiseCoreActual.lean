import PermGroupBoolean.Next.OrbitwiseCore
import PermGroupBoolean.Next.AffineWriteback

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary RelativeColouring.Actual

namespace OrbitwiseCoreActual

variable {n : ℕ}

def Structure (g : BoolSeq n → BoolSeq n) : Prop :=
  Orbitwise.Core.Structure (imageH g) (imageG g)

section Direct

variable (g : BoolSeq n → BoolSeq n) (hs : Structure g)

include hs

theorem exactColouring : RelativeColouring.ExactColouring 3 (imageH g) (imageG g) :=
  Orbitwise.Core.exists_three (imageH g) (imageG g)
    (imageG_le_imageH g) (image_orbitClosed g) hs

variable (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)

include h0 h1

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  AffineWriteback.compiledMap g h0 h1 (exactColouring g hs)

theorem compiledMap_spec : AffineWriteback.Spec g (compiledMap g hs h0 h1) :=
  AffineWriteback.compiledMap_spec g h0 h1 (exactColouring g hs)

theorem exists_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, AffineWriteback.Spec g h :=
  ⟨compiledMap g hs h0 h1, compiledMap_spec g hs h0 h1⟩

theorem fpfRepresentable : FPFRepresentable (Sym g) :=
  ⟨compiledMap g hs h0 h1,
    (compiledMap_spec g hs h0 h1).1, (compiledMap_spec g hs h0 h1).2.1⟩

end Direct

section Normalized

variable (f : BoolSeq n → BoolSeq n) [NeZero n]
  (hs : Structure (endpointSwapNormalize f))

include hs

noncomputable def normalizedCompiledMap : BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f) hs
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

theorem normalizedCompiledMap_spec :
    Sym (normalizedCompiledMap f hs) = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f) (normalizedCompiledMap f hs) := by
  have h := compiledMap_spec (endpointSwapNormalize f) hs
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h⟩

theorem exists_normalized_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f) h :=
  ⟨normalizedCompiledMap f hs, normalizedCompiledMap_spec f hs⟩

theorem normalized_fpfRepresentable : FPFRepresentable (Sym f) :=
  ⟨normalizedCompiledMap f hs,
    (normalizedCompiledMap_spec f hs).1, (normalizedCompiledMap_spec f hs).2.2.1⟩

end Normalized
end OrbitwiseCoreActual
