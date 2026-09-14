import PermGroupBoolean.Next.RegularNormalColouring
import PermGroupBoolean.Next.AffineWriteback

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary RelativeColouring.Actual

namespace RegularNormalActual

variable {n : ℕ}

section Direct

variable (g : BoolSeq n → BoolSeq n) (R : Subgroup (imageH g)) [R.Normal]
  (hreg : RegularNormal.Regular (imageH g) R)
  (hcomm : ∀ r s : R, r * s = s * r)
  (hquot : ∀ a b : imageH g ⧸ R, a * b = b * a)
  (hcop : Nat.Coprime (Nat.card R) (Nat.card (imageH g ⧸ R)))

include hreg hcomm hquot hcop

theorem exactColouring : RelativeColouring.ExactColouring 3 (imageH g) (imageG g) :=
  RegularNormal.exists_three (imageH g) R hreg hcomm hquot hcop
    (imageG g) (imageG_le_imageH g) (image_orbitClosed g)

variable (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)

include h0 h1

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  AffineWriteback.compiledMap g h0 h1 (exactColouring g R hreg hcomm hquot hcop)

theorem compiledMap_spec :
    AffineWriteback.Spec g (compiledMap g R hreg hcomm hquot hcop h0 h1) :=
  AffineWriteback.compiledMap_spec g h0 h1 (exactColouring g R hreg hcomm hquot hcop)

theorem exists_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, AffineWriteback.Spec g h :=
  ⟨compiledMap g R hreg hcomm hquot hcop h0 h1,
    compiledMap_spec g R hreg hcomm hquot hcop h0 h1⟩

theorem fpfRepresentable : FPFRepresentable (Sym g) :=
  ⟨compiledMap g R hreg hcomm hquot hcop h0 h1,
    (compiledMap_spec g R hreg hcomm hquot hcop h0 h1).1,
    (compiledMap_spec g R hreg hcomm hquot hcop h0 h1).2.1⟩

end Direct

section Normalized

variable (f : BoolSeq n → BoolSeq n) [NeZero n]
  (R : Subgroup (imageH (endpointSwapNormalize f))) [R.Normal]
  (hreg : RegularNormal.Regular (imageH (endpointSwapNormalize f)) R)
  (hcomm : ∀ r s : R, r * s = s * r)
  (hquot : ∀ a b : imageH (endpointSwapNormalize f) ⧸ R, a * b = b * a)
  (hcop : Nat.Coprime (Nat.card R)
    (Nat.card (imageH (endpointSwapNormalize f) ⧸ R)))

include hreg hcomm hquot hcop

noncomputable def normalizedCompiledMap : BoolSeq n → BoolSeq n :=
  compiledMap (endpointSwapNormalize f) R hreg hcomm hquot hcop
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2

theorem normalizedCompiledMap_spec :
    Sym (normalizedCompiledMap f R hreg hcomm hquot hcop) = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f)
        (normalizedCompiledMap f R hreg hcomm hquot hcop) := by
  have h := compiledMap_spec (endpointSwapNormalize f) R hreg hcomm hquot hcop
    (endpointSwapNormalize_no_fixed_endpoints f).1
    (endpointSwapNormalize_no_fixed_endpoints f).2
  exact ⟨h.1.trans Sym_endpointSwapNormalize_unrestricted, h⟩

theorem exists_normalized_exact_fpf_preserving :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧
      AffineWriteback.Spec (endpointSwapNormalize f) h :=
  ⟨normalizedCompiledMap f R hreg hcomm hquot hcop,
    normalizedCompiledMap_spec f R hreg hcomm hquot hcop⟩

theorem normalized_fpfRepresentable : FPFRepresentable (Sym f) :=
  ⟨normalizedCompiledMap f R hreg hcomm hquot hcop,
    (normalizedCompiledMap_spec f R hreg hcomm hquot hcop).1,
    (normalizedCompiledMap_spec f R hreg hcomm hquot hcop).2.2.1⟩

end Normalized
end RegularNormalActual
