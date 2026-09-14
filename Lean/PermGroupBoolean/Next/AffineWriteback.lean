import PermGroupBoolean.Next.RelativeColouringActual

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary

namespace AffineWriteback

variable {n : ℕ}

def Spec (g h : BoolSeq n → BoolSeq n) : Prop :=
  Sym h = Sym g ∧
  FixedPointFree h ∧
  (∀ A, A ∉ writable g → h A = g A) ∧
  (∀ A, A ∉ saturatedSources g → h A = g A) ∧
  (h BoolSeq.zero = g BoolSeq.zero ∧ h BoolSeq.one = g BoolSeq.one) ∧
  (∀ A, A ∈ writable g →
    h A = BoolSeq.zero ∨ h A = BoolSeq.one ∨ h A = A.complement) ∧
  decodedSkeleton g h = skeleton g

variable (g : BoolSeq n → BoolSeq n)
  (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
  (hc : RelativeColouring.ExactColouring 3
    (RelativeColouring.Actual.imageH g) (RelativeColouring.Actual.imageG g))

noncomputable def selectedColour : SourceOrbit g → Fin 3 :=
  Classical.choose (RelativeColouring.Actual.writeback_of_exactColouring g h0 h1 hc)

noncomputable def compiledMap : BoolSeq n → BoolSeq n :=
  ternaryWrite g (selectedColour g h0 h1 hc)

theorem compiledMap_spec : Spec g (compiledMap g h0 h1 hc) :=
  Classical.choose_spec
    (RelativeColouring.Actual.writeback_of_exactColouring g h0 h1 hc)

end AffineWriteback
