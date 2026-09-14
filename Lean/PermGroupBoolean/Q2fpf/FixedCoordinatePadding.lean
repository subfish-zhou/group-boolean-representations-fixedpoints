import PermGroupBoolean.Q2fpf.TrivialGroupDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

/-- The exact data required by the endpoint-swap product compiler for an
active coordinate block.  This is stronger than `FPFRepresentable G`: it
also records a representative whose two constant endpoints are swapped. -/
structure EndpointSwapFPFDatum {a : ℕ}
    (G : Subgroup (Equiv.Perm (Fin a))) where
  map : BoolSeq a → BoolSeq a
  endpointSwap : EndpointSwap map
  fixedPointFree : FixedPointFree map
  sym_eq : Sym map = G

/-- Package exact endpoint-swap FPF data in the existing iterative product
datum used by the product compiler. -/
noncomputable def EndpointSwapFPFDatum.toIteratedProductDirectFPFDatum
    {a : ℕ} {G : Subgroup (Equiv.Perm (Fin a))}
    (d : EndpointSwapFPFDatum G) :
    IteratedProductDirectFPFDatum :=
  { arity := a
    map := d.map
    endpointSwap := d.endpointSwap
    fixedPointFree := d.fixedPointFree
    symGroup := G
    sym_eq := d.sym_eq }

/-- The concrete block-diagonal endpoint-swap datum obtained by appending
`b` fixed coordinates to an active exact endpoint-swap datum. -/
noncomputable def fixedCoordinatePaddingDatum
    {a b : ℕ} {G : Subgroup (Equiv.Perm (Fin a))}
    [NeZero b] (d : EndpointSwapFPFDatum G) :
    IteratedProductDirectFPFDatum :=
  d.toIteratedProductDirectFPFDatum.prod (trivialGroupEndpointSwapDatum b)

theorem fixedCoordinatePaddingDatum_exact
    {a b : ℕ} {G : Subgroup (Equiv.Perm (Fin a))}
    [NeZero b] (d : EndpointSwapFPFDatum G) :
    Sym (fixedCoordinatePaddingDatum d).map =
      G.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin b))) :=
  by
    simpa [fixedCoordinatePaddingDatum,
      EndpointSwapFPFDatum.toIteratedProductDirectFPFDatum] using
      (fixedCoordinatePaddingDatum d).sym_eq

/-- Appending one or more fixed coordinates preserves FPF representability
for active blocks supplied with the exact endpoint-swap compiler datum. -/
theorem fpfRepresentable_blockDiag_bot_fixedCoordinate
    {a b : ℕ} {G : Subgroup (Equiv.Perm (Fin a))}
    (hb : 1 ≤ b) (d : EndpointSwapFPFDatum G) :
    FPFRepresentable (G.blockDiag (⊥ : Subgroup (Equiv.Perm (Fin b)))) := by
  letI : NeZero a := neZero_of_fixedPointFree d.fixedPointFree
  letI : NeZero b := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)⟩
  let fixedDatum := trivialGroupEndpointSwapDatum b
  rcases twoBlock_productDirectFPFEndpointSwap_compiler
      (m := a) (n := b) (fG := d.map) (fH := fixedDatum.map)
      d.endpointSwap fixedDatum.endpointSwap
      d.fixedPointFree fixedDatum.fixedPointFree with
    ⟨F, _, hFPF, hSym⟩
  refine ⟨F, ?_, hFPF⟩
  rw [hSym, d.sym_eq, fixedDatum.sym_eq]
  rfl

end PermGroupBoolean.Q2fpf
