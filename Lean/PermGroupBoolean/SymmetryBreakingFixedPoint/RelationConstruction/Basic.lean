/-
# RelationConstruction.Basic — Boolean permutation action, local data, Hom-labels.

Real Mathlib-based encodings. **No `opaque` predicates.** Every
definition is concrete and downstream theorem statements are
paper-faithful.

Notation map (Noi paper → Lean):
- `K0`        = ambient permutation group (the K-closure of the candidate B2 setting).
- `G ≤ H ≤ K0` = nested subgroups; G normal in H (sub-2).
- `Ω`         = Boolean universe (= `2^[n]` in paper, abstract `Fintype` here).
- `Z(A)`      = setwise stabilizer of reserve A; modelled below as
                  `stab BA A` for `A : Finset Ω` in the ambient `K0`.
- `L_G(β)`    = stabilizer in K0 of a Hom-label `β = X ↦ Y` (binary set pair).
- `Admissible`= the label's source/target stabilizers (in G) are compatible.
- `CutsToG`   = `H ∩ L_G(β) = G` (the B2 final-success predicate).
-/

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

universe u

/-- Boolean universe with an ambient finite permutation group action. -/
structure BoolAction where
  Ω : Type u
  [fintypeΩ : Fintype Ω]
  [decEqΩ : DecidableEq Ω]
  K0 : Type u
  [groupK0 : Group K0]
  [decEqK0 : DecidableEq K0]
  /-- The point action. -/
  smul : K0 → Ω → Ω
  one_smul : ∀ x : Ω, smul 1 x = x
  mul_smul : ∀ g h : K0, ∀ x : Ω, smul (g * h) x = smul g (smul h x)

attribute [instance] BoolAction.fintypeΩ BoolAction.decEqΩ
attribute [instance] BoolAction.groupK0 BoolAction.decEqK0

abbrev BSet (BA : BoolAction) := Finset BA.Ω

instance instFintypeBSet (BA : BoolAction) : Fintype (BSet BA) where
  elems := (Finset.univ : Finset BA.Ω).powerset
  complete := by
    intro S
    simp

namespace BoolAction

variable {BA : BoolAction}

/-- The action of a permutation on a finite subset. -/
def smulSet (BA : BoolAction) (g : BA.K0) (S : BSet BA) : BSet BA :=
  S.image (BA.smul g)

@[simp]
lemma smulSet_one (S : BSet BA) : BA.smulSet 1 S = S := by
  unfold smulSet
  apply Finset.ext
  intro x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [BA.one_smul] at hyx
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, BA.one_smul x⟩

lemma smulSet_mul (g h : BA.K0) (S : BSet BA) :
    BA.smulSet (g * h) S = BA.smulSet g (BA.smulSet h S) := by
  unfold smulSet
  apply Finset.ext
  intro x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨BA.smul h y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← BA.mul_smul]; exact hyx
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    refine ⟨z, hz, ?_⟩
    rw [BA.mul_smul, hzy]; exact hyx

/-- The setwise stabilizer of a finite subset. -/
def stab (BA : BoolAction) (S : BSet BA) : Subgroup BA.K0 where
  carrier := {g | BA.smulSet g S = S}
  one_mem' := by simp [Set.mem_setOf_eq]
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq] at *
    rw [BA.smulSet_mul, hh, hg]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    -- We need: smulSet g⁻¹ S = S. Use hg : smulSet g S = S.
    have hkey : BA.smulSet g⁻¹ (BA.smulSet g S) = S := by
      rw [← BA.smulSet_mul]; rw [inv_mul_cancel]; simp
    rw [hg] at hkey
    exact hkey

@[simp]
lemma mem_stab {g : BA.K0} {S : BSet BA} :
    g ∈ BA.stab S ↔ BA.smulSet g S = S := Iff.rfl

end BoolAction

/-- Local data attached to a candidate B2 setting: nested subgroups
`G ≤ H ≤ K0` with `G` normal in `H`. -/
structure LocalData (BA : BoolAction) where
  /-- The target subgroup (symmetry-breaking fixed-point kernel). -/
  G : Subgroup BA.K0
  /-- The reserve centralizer (paper: `Z(A) = H`). -/
  H : Subgroup BA.K0
  hGsubH : G ≤ H
  /-- G is normal in H. -/
  normalGinH : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G

namespace LocalData

variable {BA : BoolAction} (LD : LocalData BA)

/-- The relation: `g · X = X` for all `g ∈ G`. (A reserve stays inside its G-orbit class.) -/
def stableUnderG (X : BSet BA) : Prop :=
  ∀ g ∈ LD.G, BA.smulSet g X = X

end LocalData

/-- Hom-label: pair of Boolean subsets (source `X`, target `Y`). -/
structure HomLabel (BA : BoolAction) where
  X : BSet BA
  Y : BSet BA
deriving DecidableEq

namespace HomLabel

/-- `HomLabel BA` is just a pair of Boolean subsets. This explicit equivalence
replaces unsupported automatic `Fintype` deriving for structures. -/
def equivBSetProd (BA : BoolAction) : HomLabel BA ≃ BSet BA × BSet BA where
  toFun β := (β.X, β.Y)
  invFun p := ⟨p.1, p.2⟩
  left_inv β := by
    cases β
    rfl
  right_inv p := by
    cases p
    rfl

instance instFintype (BA : BoolAction) : Fintype (HomLabel BA) := by
  letI : Fintype (BSet BA) := instFintypeBSet BA
  exact Fintype.ofEquiv (BSet BA × BSet BA) (equivBSetProd BA).symm

end HomLabel

/-- The label stabilizer in `K0`: elements of `K0` that preserve **both**
`X` and `Y` setwise. This is the right notion for source-equals-target
labels (where it collapses to `stab X`) and for general Hom-pairs (where
both endpoints must be fixed for the label to be preserved). -/
def LabelStab {BA : BoolAction} (β : HomLabel BA) : Subgroup BA.K0 :=
  BA.stab β.X ⊓ BA.stab β.Y

/-- Admissibility of a Hom-label in the local data `LD`. Concretely:
every G-element fixing the source `X` setwise also fixes the target `Y`
setwise. This is the compatibility condition that allows G to act on
the labelled Hom `X → Y` without breaking the label. -/
def Admissible {BA : BoolAction} (LD : LocalData BA) (β : HomLabel BA) : Prop :=
  ∀ g ∈ LD.G, BA.smulSet g β.X = β.X → BA.smulSet g β.Y = β.Y

/-- Source = target labels are automatically admissible. -/
theorem admissible_source_eq {BA : BoolAction} (LD : LocalData BA) (X : BSet BA) :
    Admissible LD ⟨X, X⟩ := fun _ _ hX => hX

/-- The desired B2 cut: `Z(A) ∩ L_G(β) = G` (paper notation). In the
Lean encoding: `LD.H ⊓ LabelStab β = LD.G`. -/
def CutsToG {BA : BoolAction} (LD : LocalData BA) (β : HomLabel BA) : Prop :=
  LD.H ⊓ LabelStab β = LD.G

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
