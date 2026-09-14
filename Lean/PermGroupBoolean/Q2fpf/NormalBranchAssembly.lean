import PermGroupBoolean.Q2fpf.ProductDirectFPF
import PermGroupBoolean.Q2fpf.NormalOrbitPairTotalFPF
import PermGroupBoolean.Q2fpf.FiniteCerts.V4
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.ProductDirectFPF

/-- Right-associated arity for a literal block-diagonal chain of `k` copies of
`FiniteCerts.V4_group`, followed by one `n`-ary remainder block. -/
def NormalBranchAssemblyArity (k n : ℕ) : ℕ :=
  Nat.rec n (fun _ acc => 4 + acc) k

@[simp] theorem NormalBranchAssemblyArity_zero (n : ℕ) :
    NormalBranchAssemblyArity 0 n = n := rfl

@[simp] theorem NormalBranchAssemblyArity_succ (k n : ℕ) :
    NormalBranchAssemblyArity (k + 1) n = 4 + NormalBranchAssemblyArity k n := rfl

/-- The literal right-associated block-diagonal group
`V4 ⊗ (V4 ⊗ ... ⊗ remainderGroup)`. -/
def normalBranchLiteralGroup {n : ℕ}
    (k : ℕ) (remainderGroup : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin (NormalBranchAssemblyArity k n))) :=
  match k with
  | 0 => remainderGroup
  | k + 1 => FiniteCerts.V4_group.blockDiag (normalBranchLiteralGroup k remainderGroup)

@[simp] theorem normalBranchLiteralGroup_zero
    {n : ℕ} (remainderGroup : Subgroup (Equiv.Perm (Fin n))) :
    normalBranchLiteralGroup 0 remainderGroup = remainderGroup := rfl

@[simp] theorem normalBranchLiteralGroup_succ
    {n : ℕ} (k : ℕ) (remainderGroup : Subgroup (Equiv.Perm (Fin n))) :
    normalBranchLiteralGroup (k + 1) remainderGroup =
      FiniteCerts.V4_group.blockDiag (normalBranchLiteralGroup k remainderGroup) := rfl

/-- Recursively assembles canonical `V4` leaves on the left of a remainder
datum, using the endpoint-swapping direct-product compiler at each step. -/
def normalBranchAssemblyMap
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    BoolSeq (NormalBranchAssemblyArity k remainderDatum.arity) →
      BoolSeq (NormalBranchAssemblyArity k remainderDatum.arity) :=
  match k with
  | 0 => remainderDatum.map
  | k + 1 =>
      productDirectFPFEndpointSwap FiniteCerts.canonicalV4LeafMap
        (normalBranchAssemblyMap k remainderDatum)

@[simp] theorem normalBranchAssemblyMap_zero
    (remainderDatum : IteratedProductDirectFPFDatum) :
    normalBranchAssemblyMap 0 remainderDatum = remainderDatum.map := rfl

@[simp] theorem normalBranchAssemblyMap_succ
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    normalBranchAssemblyMap (k + 1) remainderDatum =
      productDirectFPFEndpointSwap FiniteCerts.canonicalV4LeafMap
        (normalBranchAssemblyMap k remainderDatum) := rfl

theorem normalBranchAssemblyArity_neZero
    {k n : ℕ} [NeZero n] : NeZero (NormalBranchAssemblyArity k n) := by
  induction k with
  | zero =>
      simpa [NormalBranchAssemblyArity]
  | succ k ih =>
      refine ⟨by simp [NormalBranchAssemblyArity]⟩

theorem endpointSwap_normalBranchAssemblyMap
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    EndpointSwap (normalBranchAssemblyMap k remainderDatum) := by
  letI : NeZero remainderDatum.arity :=
    neZero_of_fixedPointFree remainderDatum.fixedPointFree
  induction k with
  | zero =>
      simpa [normalBranchAssemblyMap] using remainderDatum.endpointSwap
  | succ k ih =>
      letI : NeZero (NormalBranchAssemblyArity k remainderDatum.arity) :=
        normalBranchAssemblyArity_neZero (k := k) (n := remainderDatum.arity)
      simpa [normalBranchAssemblyMap] using
        endpointSwap_productDirectFPFEndpointSwap
          (fG := FiniteCerts.canonicalV4LeafMap)
          (fH := normalBranchAssemblyMap k remainderDatum)

theorem fixedPointFree_normalBranchAssemblyMap
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    FixedPointFree (normalBranchAssemblyMap k remainderDatum) := by
  letI : NeZero remainderDatum.arity :=
    neZero_of_fixedPointFree remainderDatum.fixedPointFree
  induction k with
  | zero =>
      simpa [normalBranchAssemblyMap] using remainderDatum.fixedPointFree
  | succ k ih =>
      letI : NeZero (NormalBranchAssemblyArity k remainderDatum.arity) :=
        normalBranchAssemblyArity_neZero (k := k) (n := remainderDatum.arity)
      simpa [normalBranchAssemblyMap] using
        fixedPointFree_productDirectFPFEndpointSwap
          (fG := FiniteCerts.canonicalV4LeafMap)
          (fH := normalBranchAssemblyMap k remainderDatum)
          FiniteCerts.fixedPointFree_canonicalV4LeafMap ih

theorem Sym_normalBranchAssemblyMap_eq
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    Sym (normalBranchAssemblyMap k remainderDatum) =
      normalBranchLiteralGroup k remainderDatum.symGroup := by
  letI : NeZero remainderDatum.arity :=
    neZero_of_fixedPointFree remainderDatum.fixedPointFree
  induction k with
  | zero =>
      simpa [normalBranchAssemblyMap, normalBranchLiteralGroup] using remainderDatum.sym_eq
  | succ k ih =>
      letI : NeZero (NormalBranchAssemblyArity k remainderDatum.arity) :=
        normalBranchAssemblyArity_neZero (k := k) (n := remainderDatum.arity)
      have hTailSwap :
          EndpointSwap (normalBranchAssemblyMap k remainderDatum) :=
        endpointSwap_normalBranchAssemblyMap k remainderDatum
      simpa [normalBranchAssemblyMap, normalBranchLiteralGroup, ih,
        FiniteCerts.Sym_canonicalV4LeafMap_eq_V4_group] using
        Sym_productDirectFPFEndpointSwap_eq_blockDiag
          (fG := FiniteCerts.canonicalV4LeafMap)
          (fH := normalBranchAssemblyMap k remainderDatum)
          FiniteCerts.endpointSwap_canonicalV4LeafMap hTailSwap

theorem normalBranchDatum_toFPFRepresentable
    (k : ℕ) (remainderDatum : IteratedProductDirectFPFDatum) :
    FPFRepresentable (normalBranchLiteralGroup k remainderDatum.symGroup) := by
  exact ⟨normalBranchAssemblyMap k remainderDatum,
    Sym_normalBranchAssemblyMap_eq k remainderDatum,
    fixedPointFree_normalBranchAssemblyMap k remainderDatum⟩

/-- Production data for the literal normal branch: only the structural
block-diagonal decomposition and the concrete orbit-pair remainder package are
supplied externally. -/
structure NormalBranchAssemblyData (k n : ℕ)
    (targetGroup : Subgroup (Equiv.Perm (Fin (NormalBranchAssemblyArity k n)))) where
  remainderGroup : Subgroup (Equiv.Perm (Fin n))
  decomposition : targetGroup = normalBranchLiteralGroup k remainderGroup
  remainderData : NormalOrbitPairTotalFPFData remainderGroup

namespace NormalBranchAssemblyData

theorem toFPFRepresentable
    {k n : ℕ}
    [NeZero n]
    {targetGroup : Subgroup (Equiv.Perm (Fin (NormalBranchAssemblyArity k n)))}
    (d : NormalBranchAssemblyData k n targetGroup) :
    FPFRepresentable targetGroup := by
  let remainderDatum := d.remainderData.toIteratedProductDirectFPFDatum
  have hLiteral :
      FPFRepresentable (normalBranchLiteralGroup k d.remainderGroup) := by
    simpa [remainderDatum, NormalOrbitPairTotalFPFData.toIteratedProductDirectFPFDatum] using
      normalBranchDatum_toFPFRepresentable k remainderDatum
  simpa [d.decomposition] using hLiteral

end NormalBranchAssemblyData

end PermGroupBoolean.Q2fpf
