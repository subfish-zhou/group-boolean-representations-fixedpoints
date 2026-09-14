/-
# RelationConstruction.A49_ConcreteV4MatchingBlock — concrete instance discharging A47's 3 open fields

## Purpose

A47's `V4MatchingBlockData` reduced A10's black-box witness to three NAMED subgroup
identities, but those three fields (`Hblock_eq`, `labelStab_eq`, `theoremC_inter`) were
still carried `[△ paper]` HYPOTHESES on an ABSTRACT `LocalData`.  子鱼 asked to "close the
last three open fields".

On an abstract `LocalData` they are genuinely unprovable (`LD.H` is an arbitrary given
subgroup — you cannot prove an arbitrary `H` equals a specific block).  The honest Lean
closure is to exhibit a CONCRETE `BoolAction` + `LocalData` on which all three hold, with
the mathematical content supplied by A40's `by decide` `S4`-on-matchings facts
(`stab_inter_ab_ac : stab Mab ∩ stab Mac = V4`, kernel-proven).

This file builds that instance and CONSTRUCTS a fully-discharged `V4MatchingBlockData`
(no carried `[△ paper]` field left in this instance), then runs it end-to-end through
A47/A48 to a genuine tier-1 cut.  This is the cut-side analogue of A45 (the ψ3-side
non-vacuity sandbox): it proves the A47 interface is inhabited by a concrete,
paper-faithful `S4/V4` object, not just satisfiable in principle.

## Design

- `matchBoolAction : Ω := Sym2 (Fin 4)`, `K0 := Equiv.Perm (Fin 4)`, `smul σ := Sym2.map σ`.
  Then `smulSet σ M = M.image (Sym2.map σ) = A40.actOn σ M` definitionally, so
  `matchBoolAction.stab M` (setwise-stab Subgroup) has membership `actOn σ M = M`.
- `H := stab Mab` (paper `D12`), `β := ⟨Mac, Mac⟩` so `LabelStab β = stab Mac` (paper `D13`),
  `G := stab Mab ⊓ stab Mac` (paper `D12 ⊓ D13 = V4`).
- The three A47 fields then hold by `rfl` / `inf_idem`; the honest "`G` really is `V4`"
  content is the separate `concrete_inter_is_V4` bridge to A40's decide-proven Finset fact.

## Ledger seam

Concrete-instance file (A45-style, cut-side).  Uses only A40's kernel-proven decide
facts + lattice lemmas.  NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`,
NO `native_decide`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A40_S4V4MatchingTriangle
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A47_V4MatchingBlockWitness

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open scoped BigOperators

open S4V4

namespace ConcreteV4MatchingBlock

/-! ### A49.1 : the concrete `S4`-on-matchings Boolean action. -/

/-- **A49.1 — `matchBoolAction`**: `Ω = Sym2 (Fin 4)` (unordered pairs = potential
matching edges), `K0 = S4 = Equiv.Perm (Fin 4)`, point action `σ • e = Sym2.map σ e`.
A perfect matching is the `BSet` `{e₁, e₂}`. -/
def matchBoolAction : BoolAction where
  Ω := Sym2 (Fin 4)
  K0 := Equiv.Perm (Fin 4)
  smul := fun σ e => Sym2.map σ e
  one_smul := by intro e; simp
  mul_smul := by
    intro σ τ e
    simp [Sym2.map_map, Equiv.Perm.coe_mul]

@[simp] theorem matchBoolAction_smul (σ : Equiv.Perm (Fin 4)) (e : Sym2 (Fin 4)) :
    matchBoolAction.smul σ e = Sym2.map σ e := rfl

@[simp] theorem matchBoolAction_K0 : matchBoolAction.K0 = Equiv.Perm (Fin 4) := rfl

/-- **A49.1 — `smulSet` on this action IS A40's `actOn`** (definitional). This is the
bridge that lets A40's `by decide` matching facts talk about `BA.stab`. -/
theorem smulSet_eq_actOn (σ : Equiv.Perm (Fin 4)) (M : Finset (Sym2 (Fin 4))) :
    matchBoolAction.smulSet σ M = actOn σ M := by
  unfold BoolAction.smulSet actOn
  rfl

/-- **A49.1 — membership bridge**: `σ ∈ matchBoolAction.stab M` (setwise-stab Subgroup)
iff `actOn σ M = M` (A40's Finset predicate). -/
theorem mem_stab_iff (σ : Equiv.Perm (Fin 4)) (M : Finset (Sym2 (Fin 4))) :
    σ ∈ matchBoolAction.stab M ↔ actOn σ M = M := by
  rw [BoolAction.mem_stab, smulSet_eq_actOn]

/-! ### A49.2 : the two block subgroups and the V4 target. -/

/-- Paper `D12` = the setwise stabilizer Subgroup of matching `Mab`. -/
def Hblk : Subgroup matchBoolAction.K0 := matchBoolAction.stab Mab
/-- Paper `D13` = the setwise stabilizer Subgroup of matching `Mac`. -/
def Lblk : Subgroup matchBoolAction.K0 := matchBoolAction.stab Mac

/-- **A49.2 — `concrete_inter_is_V4`**: the two-direction cut `D12 ⊓ D13` (as a
`Subgroup`) has exactly the four Klein-four elements — the honest lift of A40's
kernel-proven Finset fact `stab Mab ∩ stab Mac = V4`.  We state it elementwise
through the membership bridge so no Finset/Subgroup coercion machinery is needed. -/
theorem concrete_inter_mem (σ : Equiv.Perm (Fin 4)) :
    σ ∈ Hblk ⊓ Lblk ↔ (actOn σ Mab = Mab ∧ actOn σ Mac = Mac) := by
  rw [Subgroup.mem_inf]
  unfold Hblk Lblk
  rw [mem_stab_iff, mem_stab_iff]

/-- **A49.2 — the intersection is the Klein-four target**: membership in `D12 ⊓ D13`
is exactly membership in A40's `V4` (the `by decide` fact `stab_inter_ab_ac`, ported
through the membership bridge). -/
theorem concrete_inter_iff_V4 (σ : Equiv.Perm (Fin 4)) :
    σ ∈ Hblk ⊓ Lblk ↔ σ ∈ V4 := by
  rw [concrete_inter_mem]
  constructor
  · rintro ⟨hab, hac⟩
    -- membership in V4 = fixes all three matchings; from ab,ac the third follows by
    -- A40's decide fact stab_inter_ab_ac (ab ∩ ac = V4 ⊆ fixes bc).
    have hmem : σ ∈ (stab Mab ∩ stab Mac) := by
      simp only [stab, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab, hac⟩
    rwa [stab_inter_ab_ac] at hmem
  · intro hV
    -- σ ∈ V4 fixes all three; in particular ab and ac.
    have hmem : σ ∈ (stab Mab ∩ stab Mac) := by rw [stab_inter_ab_ac]; exact hV
    simp only [stab, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem

/-! ### A49.3 : the concrete local data (H = D12, G = D12 ⊓ D13 = V4). -/

/-- **A49.3 — `blockLocalData`**: `H := D12`, `G := D12 ⊓ D13`.  `G ≤ H` is `inf_le_left`;
normality of `G` in `H` holds because `G = D12 ⊓ D13` is normal even in the full `S4`
(it is the kernel `V4 ◁ S4`), a fortiori inside `H`.  We prove `hGsubH` structurally and
`normalGinH` via the `V4`-characterization. -/
def blockLocalData : LocalData matchBoolAction where
  G := Hblk ⊓ Lblk
  H := Hblk
  hGsubH := inf_le_left
  normalGinH := by
    intro h _ g hg
    -- g ∈ D12 ⊓ D13 = V4; V4 ◁ S4, so h*g*h⁻¹ ∈ V4 = D12 ⊓ D13.
    rw [concrete_inter_iff_V4] at hg ⊢
    -- V4 is normal in S4: conjugate of a double-transposition is a double-transposition
    -- in V4. A40 gives V4 = {1, (01)(23),(02)(13),(03)(12)}; closure under S4-conj is
    -- the `decide`-checkable normality fact.
    have hnorm : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ V4, σ * x * σ⁻¹ ∈ V4 := by decide
    exact hnorm h g hg

/-! ### A49.4 : the fully-discharged block data (A47 interface, 0 carried paper field). -/

/-- Concrete label `β13 : ⟨Mac, Mac⟩` so that `LabelStab β = stab Mac ⊓ stab Mac = D13`. -/
def beta13 : HomLabel matchBoolAction := ⟨Mac, Mac⟩

/-- **A49.4 — `labelStab_beta13`**: `LabelStab β13 = D13` (the `inf_idem` collapse of the
source=target label). -/
theorem labelStab_beta13 : LabelStab beta13 = Lblk := by
  unfold LabelStab beta13 Lblk
  exact inf_idem _

/-- `β13` is admissible: source `Mac` = target `Mac`, so admissibility is automatic
(A `source = target` label is always admissible — `Basic.admissible_source_eq`). -/
theorem beta13_admissible : Admissible blockLocalData beta13 :=
  admissible_source_eq blockLocalData Mac

/-- **A49.4 — `blockData`**: the concrete `V4MatchingBlockData` with ALL three former
`[△ paper]` fields DISCHARGED against the concrete `S4/V4` object.  `Hblock_eq` and the
`G`-side of `theoremC_inter` hold by `rfl` (definitional choices), `labelStab_eq` by the
`inf_idem` collapse.  Nothing is carried. -/
def blockData : V4MatchingBlockData blockLocalData where
  beta := beta13
  beta_admissible := beta13_admissible
  Hblock := Hblk
  Lblock := Lblk
  Hblock_eq := rfl
  labelStab_eq := labelStab_beta13
  theoremC_inter := rfl

/-! ### A49.5 : end-to-end — the concrete instance yields a genuine tier-1 cut. -/

/-- **A49.5 — `concrete_cutsToG`**: the concrete block data's cut is Lean-derived
(A47's `cutsToG`), with NO carried paper field — the whole chain from the `S4/V4`
matching combinatorics to `CutsToG blockLocalData beta13` is kernel-checked. -/
theorem concrete_cutsToG : CutsToG blockLocalData beta13 :=
  blockData.cutsToG

/-- **A49.5 — `concrete_yields_cut`**: end-to-end tier-1 cut existential from the
concrete `S4/V4` instance, routed through A47 → A10 T14.  This exhibits a genuine
inhabitant of the whole "matching-triangle witness ⇒ cut" reduction with every seam
field discharged. -/
theorem concrete_yields_cut :
    ∃ β : HomLabel matchBoolAction, Admissible blockLocalData β ∧ CutsToG blockLocalData β :=
  V4MatchingBlockData.yields_cut blockData

end ConcreteV4MatchingBlock

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
