import PermGroupBoolean.Q2fpf.ProductDirectFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

variable {m n : ℕ}

/-- Transparent two-block closure for actual FPF witnesses with transitive symmetry
groups. -/
theorem productDirectFPF_actual_spec
    [NeZero m] [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin m))} {H : Subgroup (Equiv.Perm (Fin n))}
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (hTransG : MulAction.IsPretransitive G (Fin m))
    (hTransH : MulAction.IsPretransitive H (Fin n))
    (hSymG : Sym fG = G)
    (hSymH : Sym fH = H)
    (hfpfG : FixedPointFree fG)
    (hfpfH : FixedPointFree fH) :
    Sym (productDirectFPF fG fH) = G.blockDiag H ∧
      FixedPointFree (productDirectFPF fG fH) := by
  subst G
  subst H
  letI := hTransG
  letI := hTransH
  refine ⟨?_, fixedPointFree_productDirectFPF (fG := fG) (fH := fH) hfpfG hfpfH⟩
  exact Sym_productDirectFPF_eq_blockDiag (fG := fG) (fH := fH)

/-- The actual witness obtained by choosing FPF witnesses for `G` and `H` and
feeding them to `productDirectFPF`. -/
noncomputable def productDirectFPFActualWitness
    {G : Subgroup (Equiv.Perm (Fin m))} {H : Subgroup (Equiv.Perm (Fin n))}
    (hFpfG : FPFRepresentable G)
    (hFpfH : FPFRepresentable H) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  productDirectFPF (Classical.choose hFpfG) (Classical.choose hFpfH)

theorem productDirectFPFActualWitness_spec
    [NeZero m] [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin m))} {H : Subgroup (Equiv.Perm (Fin n))}
    (hTransG : MulAction.IsPretransitive G (Fin m))
    (hTransH : MulAction.IsPretransitive H (Fin n))
    (hFpfG : FPFRepresentable G)
    (hFpfH : FPFRepresentable H) :
    Sym (productDirectFPFActualWitness (G := G) (H := H) hFpfG hFpfH) =
        G.blockDiag H ∧
      FixedPointFree
        (productDirectFPFActualWitness (G := G) (H := H) hFpfG hFpfH) := by
  classical
  simpa [productDirectFPFActualWitness] using
    (productDirectFPF_actual_spec
      (G := G) (H := H)
      (fG := Classical.choose hFpfG) (fH := Classical.choose hFpfH)
      hTransG hTransH
      (Classical.choose_spec hFpfG).1
      (Classical.choose_spec hFpfH).1
      (Classical.choose_spec hFpfG).2
      (Classical.choose_spec hFpfH).2)

/-- Two-block closure for transitive FPF-representable groups, with the witness
given by the actual `productDirectFPF` map built from chosen witnesses. -/
theorem blockDiag_fpfRepresentable_of_transitive
    [NeZero m] [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin m))} {H : Subgroup (Equiv.Perm (Fin n))}
    (hTransG : MulAction.IsPretransitive G (Fin m))
    (hTransH : MulAction.IsPretransitive H (Fin n))
    (hFpfG : FPFRepresentable G)
    (hFpfH : FPFRepresentable H) :
    FPFRepresentable (G.blockDiag H) := by
  refine ⟨productDirectFPFActualWitness (G := G) (H := H) hFpfG hFpfH, ?_⟩
  exact productDirectFPFActualWitness_spec
    (G := G) (H := H) hTransG hTransH hFpfG hFpfH

/-- Q2-facing two-block wrapper for the transitive direct-product branch. -/
theorem q2fpf_transitive_blockDiag
    [NeZero m] [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin m))} {H : Subgroup (Equiv.Perm (Fin n))}
    (hTransG : MulAction.IsPretransitive G (Fin m))
    (hTransH : MulAction.IsPretransitive H (Fin n))
    (hFpfG : FPFRepresentable G)
    (hFpfH : FPFRepresentable H) :
    FPFRepresentable (G.blockDiag H) :=
  blockDiag_fpfRepresentable_of_transitive hTransG hTransH hFpfG hFpfH

/-- A bundled transitive FPF-representable input for the two-block closure
theorem.  The data remain honest about iteration: they package only one
transitive group at a time. -/
structure TransitiveFPFDatum where
  arity : ℕ
  group : Subgroup (Equiv.Perm (Fin arity))
  nonempty : NeZero arity
  transitive : MulAction.IsPretransitive group (Fin arity)
  fpfRepresentable : FPFRepresentable group

namespace TransitiveFPFDatum

theorem toFPFRepresentable (d : TransitiveFPFDatum) :
    FPFRepresentable d.group :=
  d.fpfRepresentable

/-- Chosen actual witness for a bundled transitive datum. -/
noncomputable def witness (d : TransitiveFPFDatum) :
    BoolSeq d.arity → BoolSeq d.arity :=
  Classical.choose d.fpfRepresentable

theorem witness_sym_eq (d : TransitiveFPFDatum) :
    Sym d.witness = d.group := by
  classical
  exact (Classical.choose_spec d.fpfRepresentable).1

theorem witness_fixedPointFree (d : TransitiveFPFDatum) :
    FixedPointFree d.witness := by
  classical
  exact (Classical.choose_spec d.fpfRepresentable).2

/-- The honest two-block map built from the chosen witnesses in two bundled
datums. -/
noncomputable def productWitness
    (dG dH : TransitiveFPFDatum) :
    BoolSeq (dG.arity + dH.arity) → BoolSeq (dG.arity + dH.arity) :=
  productDirectFPF dG.witness dH.witness

theorem productWitness_spec
    (dG dH : TransitiveFPFDatum) :
    Sym (dG.productWitness dH) = dG.group.blockDiag dH.group ∧
      FixedPointFree (dG.productWitness dH) := by
  classical
  letI := dG.nonempty
  letI := dH.nonempty
  simpa [productWitness] using
    (productDirectFPF_actual_spec
      (G := dG.group) (H := dH.group)
      (fG := dG.witness) (fH := dH.witness)
      dG.transitive dH.transitive
      dG.witness_sym_eq dH.witness_sym_eq
      dG.witness_fixedPointFree dH.witness_fixedPointFree)

theorem blockDiag_fpfRepresentable
    (dG dH : TransitiveFPFDatum) :
    FPFRepresentable (dG.group.blockDiag dH.group) := by
  refine ⟨dG.productWitness dH, dG.productWitness_spec dH⟩

/-- Bundled Q2-facing wrapper for two transitive factors. -/
theorem q2fpf_pair (dG dH : TransitiveFPFDatum) :
    FPFRepresentable (dG.group.blockDiag dH.group) :=
  dG.blockDiag_fpfRepresentable dH

end TransitiveFPFDatum

/-- A nonempty finite adapter of bundled transitive data.  It records a finite
input family without claiming that repeated block-diagonal products stay
transitive. -/
structure NonemptyTransitiveFPFList where
  head : TransitiveFPFDatum
  tail : List TransitiveFPFDatum

namespace NonemptyTransitiveFPFList

def toList (L : NonemptyTransitiveFPFList) : List TransitiveFPFDatum :=
  L.head :: L.tail

@[simp] theorem toList_ne_nil (L : NonemptyTransitiveFPFList) :
    L.toList ≠ [] := by
  simp [toList]

def singleton (d : TransitiveFPFDatum) : NonemptyTransitiveFPFList where
  head := d
  tail := []

def pair (dG dH : TransitiveFPFDatum) : NonemptyTransitiveFPFList where
  head := dG
  tail := [dH]

theorem singleton_fpfRepresentable (d : TransitiveFPFDatum) :
    FPFRepresentable (singleton d).head.group := by
  simpa [singleton] using d.toFPFRepresentable

theorem pair_twoBlock_fpfRepresentable
    (dG dH : TransitiveFPFDatum) :
    FPFRepresentable ((pair dG dH).head.group.blockDiag dH.group) := by
  simpa [pair] using dG.blockDiag_fpfRepresentable dH

end NonemptyTransitiveFPFList

end PermGroupBoolean.Q2fpf
