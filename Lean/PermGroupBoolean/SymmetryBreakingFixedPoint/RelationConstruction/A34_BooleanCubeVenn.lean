/-
# RelationConstruction.A34_BooleanCubeVenn — Sub-BC3-A33 Parts I/II concrete Boolean-cube Venn layer (八千代 build)

Builds Noi's Sub-BC3-A33 Parts I/II: a FULLY SELF-CONTAINED concrete
`SeparatedFirstFaithfulLayer` whose `Ω0` IS the Boolean cube `Finset X`, with
`pattern = cellOf = id`, and a concrete `NaturalVennLayer` instance over it. This
proves A31's `NaturalVennLayer` is NON-VACUOUSLY instantiable — closing the last
seam-(d) bottom fields (`cell_pattern`/`cellOf_pattern`/`qAct_pattern`) with an
explicit model, not carried fields. Per 子鱼's GO to (I) concrete construction.

Self-contained model (Noi §II): take the ambient point set `Ω := Finset X`, the
group `K0 := Equiv.Perm X` acting by `U ↦ U.image σ`, `G := ⊥`, `H := ⊤`. Cells
are singletons `C U := {U}` (disjoint, nonempty, trivially G-invariant); the layer
`Ω0 := Finset X` with `qAct h U := U.image (theta h)`. Then `pattern = cellOf = id`
and all three Venn fields are `rfl`/`simp`.

  [✓ Lean]  `cubeBoolAction` / `cubeLocalData` / `cubeLayer`: a real
            `SeparatedFirstFaithfulLayer` (all 8 fields proved, incl. faithfulness
            and cell equivariance).
  [✓ Lean]  `cubeVennLayer`: a real `NaturalVennLayer cubeLayer` with
            `cell_pattern`/`cellOf_pattern`/`qAct_pattern` DISCHARGED (id model).
  [✓ Lean]  `cube_selector_rigid`: composing with A31's `selector_rigid_of_venn`,
            a concrete rigid selector exists for any flag whose stabilizer-only
            permutation is trivial — the seam-(d) interface is instantiated.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
NO carried Venn fields — all `rfl`/derived (anti-fake-progress).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A31_B2VennEmbedding

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction

open Finset SeparatedFirstFaithfulLayer

universe u

variable (X : Type) [Fintype X] [DecidableEq X]

/-- **Boolean-cube ambient action.** Points are subsets of `X`; the permutation
group `Equiv.Perm X` acts by image. -/
def cubeBoolAction : BoolAction where
  Ω := Finset X
  K0 := Equiv.Perm X
  smul := fun σ U => U.image σ
  one_smul := by intro U; simp
  mul_smul := by
    intro σ τ U
    simp [Finset.image_image, Equiv.Perm.coe_mul]

/-- the cube action's `smul` is image under the permutation (unfolding helper). -/
@[simp] theorem cubeBoolAction_smul (σ : Equiv.Perm X) (U : Finset X) :
    (cubeBoolAction X).smul σ U = U.image σ := rfl

/-- the cube action's `K0` is `Equiv.Perm X`. -/
@[simp] theorem cubeBoolAction_K0 : (cubeBoolAction X).K0 = Equiv.Perm X := rfl

/-- the cube action's `Ω` is `Finset X`. -/
@[simp] theorem cubeBoolAction_Ω : (cubeBoolAction X).Ω = Finset X := rfl

/-- **Boolean-cube local data.** `G := ⊥` (trivial target), `H := ⊤` (full group).
This is Noi's `H := Perm X`, `G := {1}` self-contained choice. -/
def cubeLocalData : LocalData (cubeBoolAction X) where
  G := ⊥
  H := ⊤
  hGsubH := bot_le
  normalGinH := by
    intro h _ g hg
    -- g ∈ ⊥ means g = 1, conjugate stays in ⊥
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp

/-- coercion: an `H = ⊤` element of the cube local data is a `Perm X`. -/
abbrev cubePerm (h : (cubeLocalData X).H) : Equiv.Perm X := (h : (cubeBoolAction X).K0)

/-- **Boolean-cube separated first faithful layer.** `Ω0 := Finset X` (the Boolean
cube), `qAct h U := U.image (h:Perm X)`, cells are singletons `C U := {U}`. All
eight layer conditions hold concretely. -/
def cubeLayer : SeparatedFirstFaithfulLayer (cubeLocalData X) where
  Ω0 := Finset X
  qAct := fun h U => U.image (cubePerm X h)
  qAct_one := by intro U; simp [cubePerm]
  qAct_mul := by
    intro h₁ h₂ U
    simp only [cubePerm, Subgroup.coe_mul, Finset.image_image]
    rfl
  qAct_G_trivial := by
    -- G = ⊥, so only the identity coset; image under 1 is identity
    intro h hh U
    rw [show (cubeLocalData X).G = ⊥ from rfl, Subgroup.mem_bot] at hh
    -- (h : K0) = 1, so image is identity
    simp [cubePerm, hh]
  qAct_faithful := by
    -- if U.image (h:Perm) = U for all U, then h = 1 ∈ G = ⊥
    intro h hfix
    rw [show (cubeLocalData X).G = ⊥ from rfl, Subgroup.mem_bot]
    -- act trivially on every singleton {x}: {h x} = {x} ⇒ h x = x
    have hpt : ∀ x : X, (cubePerm X h) x = x := by
      intro x
      have := hfix {x}
      rw [Finset.image_singleton] at this
      exact Finset.singleton_injective this
    -- a permutation fixing every point is the identity; goal is (↑h : K0) = 1
    exact Equiv.Perm.ext hpt
  C := fun U => {U}
  C_disjoint := by
    intro U V hUV
    simp only [Finset.disjoint_singleton]
    exact hUV
  C_nonempty := by intro U; exact Finset.singleton_nonempty U
  C_G_invariant := by
    -- G = ⊥, so g = 1, smulSet 1 {U} = {U}
    intro U g hg
    rw [show (cubeLocalData X).G = ⊥ from rfl, Subgroup.mem_bot] at hg
    subst hg
    simp [BoolAction.smulSet]
  C_equivariant := by
    -- smulSet h {U} = {U.image h} = C (qAct h U)
    intro h U
    simp only [BoolAction.smulSet, Finset.image_singleton, cubeBoolAction_smul, cubePerm]

/-- `qAct` on the cube layer is image by the coerced permutation (helper). -/
@[simp] theorem cubeLayer_qAct (h : (cubeLocalData X).H) (U : Finset X) :
    (cubeLayer X).qAct h U = U.image (cubePerm X h) := rfl

/-- **Boolean-cube natural Venn layer (A31 instance).** `pattern = cellOf = id`, so
`cell_pattern`/`cellOf_pattern` are `rfl` and `qAct_pattern` is definitional. This
is the concrete witness that A31's `NaturalVennLayer` is NON-VACUOUSLY
instantiable. `theta := identity embedding H ↪ Perm X`, kernel = `G = ⊥`. -/
def cubeVennLayer : NaturalVennLayer (cubeLayer X) where
  X := X
  x_fintype := inferInstance
  x_decEq := inferInstance
  theta := fun h => cubePerm X h
  theta_id := 1
  theta_id_eq := rfl
  theta_kernel := by
    -- theta h = 1 ⇒ (h:K0) = 1 ⇒ h ∈ G = ⊥
    intro h hh
    rw [show (cubeLocalData X).G = ⊥ from rfl, Subgroup.mem_bot]
    exact hh
  pattern := id
  cellOf := id
  cell_pattern := by intro U; rfl
  cellOf_pattern := by intro ω; rfl
  qAct_pattern := by
    -- pattern (qAct h ω) = (qAct h ω) = ω.image (theta h) = (pattern ω).image (theta h)
    intro h ω
    rfl

/-- **Seam-(d) interface INSTANTIATED (end-to-end).** For any flag whose
stabilizer-only permutations are trivial, the Boolean-cube model yields a concrete
`Q`-regular selector — i.e. A23 v2's `NaturalAnFlagInterface` is non-vacuously
fillable. This closes the seam-(d) existence residue with an explicit model. -/
theorem cube_selector_rigid
    (n : Nat) (hn : 5 ≤ n)
    (flagSet : Finset (Finset X))
    (rigid : ∀ h : (cubeLocalData X).H,
      (∀ U ∈ flagSet, U.image (cubePerm X h) ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ W ∈ flagSet, W.image (cubePerm X h) = U) →
      cubePerm X h = 1) :
    (cubeLayer X).IsQRegular
      (((cubeVennLayer X).toInterface n hn flagSet rigid).selector) :=
  (cubeVennLayer X).selector_rigid_of_venn n hn flagSet rigid

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.B2Construction
