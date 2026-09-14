/-
# RelationConstruction.A36_NaturalAnQuotient — Sub-MOUNT-3 natural-branch θ_kernel quotient-id (八千代 build)

Builds Noi's Sub-MOUNT-3 `NaturalAnQuotientData`: the natural-branch quotient
identification `θ : H → Sym(X)` with `ker θ = G`, supplying A23's `theta_kernel`
field for the REAL natural branch (not A34's toy `G=⊥` cube). Per Noi's dependency
boundary (§6): this depends on the classification choosing the natural branch, NOT
on A23/T16 — so it is an INPUT to A23, built independently.

  [✓ Lean]  `NaturalAnQuotientData`: branch-witness record carrying `thetaH : H →
            Sym(X)` (homomorphism), `G_le_kernel`, `kernel_le_G`. The kernel
            exactness `θ(h)=1 ⇔ h∈G` is the §2 quotient-faithfulness content,
            carried as the two inclusion fields.
  [✓ Lean]  `theta_kernel`: the forward direction A23 needs, DERIVED as a method.
  [✓ Lean]  `NaturalBranchVennMount`: the §4 mount record (cellOf/pattern/
            qAct_pattern over the REAL first-faithful layer), with
            `flagEmbed_inj`/`flag_equivariant` DERIVED, and `toInterface` building
            A23's `NaturalAnFlagInterface` from branch data + A24 rigidity.
  [△ paper] the record's existence for an actual natural-branch local factor —
            that the first-faithful layer's `Ω0` carries the Venn pattern over `X`
            with `θ`-equivariance, and `image_eq_An` — is paper sub-6 §1 (carried).
            A34 is the self-contained witness that the SHAPE is fillable.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A23_NaturalAnFlagInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open Finset SeparatedFirstFaithfulLayer

/-- **Sub-MOUNT-3 (Noi spec).** Natural-branch quotient-identification data:
`θ : H → Sym(X)` with `G` exactly the kernel. This is sub-6 §1's `H/G ≅ A_n`
content reduced to what A23 load-bearingly needs (`kernel_le_G`); `image_eq_An` is
carried for the paper classification label but not consumed by the rigidity cut. -/
structure NaturalAnQuotientData {BA : BoolAction} (LD : LocalData BA) where
  /-- the natural coordinate set `X` (`|X| ≥ 5`). -/
  X : Type
  x_fintype : Fintype X
  x_decEq : DecidableEq X
  n_ge_5 : 5 ≤ Fintype.card X
  /-- the quotient action `θ : H → Sym(X)`, a homomorphism. -/
  thetaH : LD.H → Equiv.Perm X
  thetaH_one : thetaH 1 = 1
  thetaH_mul : ∀ h k, thetaH (h * k) = thetaH h * thetaH k
  /-- `G ≤ ker θ`: G acts trivially on the natural coordinates. -/
  G_le_kernel : ∀ h : LD.H, (h : BA.K0) ∈ LD.G → thetaH h = 1
  /-- `ker θ ≤ G`: the §2 quotient-faithfulness direction A23 needs. -/
  kernel_le_G : ∀ h : LD.H, thetaH h = 1 → (h : BA.K0) ∈ LD.G

attribute [instance] NaturalAnQuotientData.x_fintype NaturalAnQuotientData.x_decEq

namespace NaturalAnQuotientData

variable {BA : BoolAction} {LD : LocalData BA} (N : NaturalAnQuotientData LD)

/-- **`theta_kernel` (A23 field, supplied).** The forward kernel direction:
`θ(h)=1 ⇒ h∈G`. This is exactly A23's `theta_kernel` requirement, now sourced
from the natural-branch quotient identification (§2), not the toy cube. -/
theorem theta_kernel (h : LD.H) (hh : N.thetaH h = 1) : (h : BA.K0) ∈ LD.G :=
  N.kernel_le_G h hh

/-- **Kernel exactness** `θ(h)=1 ⇔ h∈G` (§2 `theta_kernel_exact`). Both directions
from the carried inclusion fields; A23 only needs forward, but exactness documents
that `G` is EXACTLY the kernel (the paper's `H/G ↪ Sym(X)` faithfulness). -/
theorem theta_kernel_exact (h : LD.H) : N.thetaH h = 1 ↔ (h : BA.K0) ∈ LD.G :=
  ⟨N.kernel_le_G h, N.G_le_kernel h⟩

end NaturalAnQuotientData

/-- **Sub-MOUNT-3 §4 Venn mount.** The real first-faithful layer's Venn-pattern
data over the natural coordinates `X`, equivariant for `θ`. This is the bridge
A23 consumes: `flagEmbed := cellOf`, `flag_equivariant` from `qAct_pattern`,
`flagEmbed_inj` from `cellOf` injectivity. -/
structure NaturalBranchVennMount {BA : BoolAction} (LD : LocalData BA)
    (N : NaturalAnQuotientData LD) where
  L : SeparatedFirstFaithfulLayer LD
  cellOf : Finset N.X → L.Ω0
  pattern : L.Ω0 → Finset N.X
  cell_pattern : ∀ U, pattern (cellOf U) = U
  /-- pattern and cellOf are mutually inverse (the layer IS the Venn layer). -/
  cellOf_pattern : ∀ ω, cellOf (pattern ω) = ω
  /-- `qAct` permutes membership patterns by `θ` (§4 equivariance, carried). -/
  qAct_pattern : ∀ (h : LD.H) (ω : L.Ω0),
    pattern (L.qAct h ω) = (pattern ω).image (N.thetaH h)

namespace NaturalBranchVennMount

variable {BA : BoolAction} {LD : LocalData BA} {N : NaturalAnQuotientData LD}
variable (M : NaturalBranchVennMount LD N)

/-- `cellOf` is injective (DERIVED from `cell_pattern` round-trip). = `flagEmbed_inj`. -/
theorem cellOf_injective : Function.Injective M.cellOf := by
  intro U V h
  have : M.pattern (M.cellOf U) = M.pattern (M.cellOf V) := by rw [h]
  rwa [M.cell_pattern, M.cell_pattern] at this

/-- Equivariance of `cellOf` (DERIVED). `qAct h (cellOf U) = cellOf (U.image (θ h))`.
= A23's `flag_equivariant`. Proved from `qAct_pattern` + `cell_pattern` (same route
as A31's `cellOf_equivariant`). -/
theorem cellOf_equivariant (h : LD.H) (U : Finset N.X) :
    M.L.qAct h (M.cellOf U) = M.cellOf (U.image (N.thetaH h)) := by
  rw [← M.cellOf_pattern (M.L.qAct h (M.cellOf U))]
  congr 1
  rw [M.qAct_pattern, M.cell_pattern]

/-- **Build A23's `NaturalAnFlagInterface` from the natural-branch mount (DERIVED).**
Given a flag family and the A24-transported rigidity witness, the real
natural-branch data (quotient `θ` with `kernel_le_G` + Venn mount) discharges ALL
A23 interface fields: `theta_kernel` from `N.kernel_le_G`, `flagEmbed_inj` from
`cellOf_injective`, `flag_equivariant` from `cellOf_equivariant`. This is the real
(non-toy) seam-(d) interface; A34 was only the self-contained existence witness. -/
def toInterface
    (n : Nat) (hn : 5 ≤ n)
    (flagSet : Finset (Finset N.X))
    (rigid : ∀ h : LD.H,
      (∀ U ∈ flagSet, U.image (N.thetaH h) ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ W ∈ flagSet, W.image (N.thetaH h) = U) →
      N.thetaH h = 1) :
    NaturalAnFlagInterface M.L where
  n := n
  hn := hn
  QuotElt := Equiv.Perm N.X
  theta := N.thetaH
  theta_id := 1
  theta_kernel := N.kernel_le_G
  FlagObj := Finset N.X
  flag_fintype := inferInstance
  flag_decEq := inferInstance
  flagEmbed := M.cellOf
  flagSet := flagSet
  selector := flagSet.image M.cellOf
  selector_eq := rfl
  flagEmbed_inj := M.cellOf_injective
  q_action := fun h U => U.image (N.thetaH h)
  flag_equivariant := M.cellOf_equivariant
  flag_stabilizer_trivial := rigid

/-- **End-to-end (seam d, REAL natural branch):** the selector built from the
natural-branch mount is `Q`-regular, hence yields the natural-branch cut via A17's
T4 engine — sourced from the genuine `θ:H/G≅A_n` quotient id, not the toy cube. -/
theorem selector_rigid_of_branch
    (n : Nat) (hn : 5 ≤ n)
    (flagSet : Finset (Finset N.X))
    (rigid : ∀ h : LD.H,
      (∀ U ∈ flagSet, U.image (N.thetaH h) ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ W ∈ flagSet, W.image (N.thetaH h) = U) →
      N.thetaH h = 1) :
    M.L.IsQRegular ((M.toInterface n hn flagSet rigid).selector) :=
  (M.toInterface n hn flagSet rigid).selector_rigid_of_interface

end NaturalBranchVennMount

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
