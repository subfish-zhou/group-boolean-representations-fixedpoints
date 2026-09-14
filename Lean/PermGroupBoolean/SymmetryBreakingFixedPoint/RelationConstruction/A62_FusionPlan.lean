/-
# RelationConstruction.A62_FusionPlan — MOUNT-1 iter 5 explicit fusion plan / dependency tree, closure derivation

## Purpose

MOUNT-1 iter 5 (Noi 2026-07-01) attacks the fusion-closure blocker `MultiTagClosureOnFamily`
via the explicit **dependency-tree** route Noi specified in her iter 5 direction:

> "Do NOT try to prove `AllPairsFusionSuccess LD F → MultiTagFusionSuccess LD F` directly
> from leaf-pair success alone.  Leaf-pair fusion success is not obviously stable under
> fusing generated labels.  After fusing β0,β1 to δ01, the next needed datum is success
> for (δ01, β2), not merely success for every original pair (βi,βj).
>
> So the honest closure object is a **fusion plan / dependency tree**, not bare all-pairs
> success."

This file delivers the five sub-tasks Noi named in her iter 5 concrete scope:

1. `appendFamily F G` — family concatenation `Fin (r+s) → HomLabel BA` via `Fin.append`.
2. `meetStabFamily_append` — `MeetStabFamily (appendFamily F G) = MeetStabFamily F ⊓ MeetStabFamily G`.
3. `FusionPlan LD F δ` — inductive dependency-tree type (leaf + node) reflecting the
   actual sequence of Venn fusions used to reach `δ` from the family `F`.
4. `multiTagFusionSuccess_of_fusionPlan` — recursive proof that any completed plan
   witnesses `MultiTagFusionSuccess`.
5. `MultiTagClosureSource LD F := ∃ δ, FusionPlan LD F δ` + `multiTagClosure_of_source`
   which derives A61's `MultiTagClosureOnFamily LD F` from the source.

## Honest boundary

* NO axiom.  The plan is inductive data; the closure derivation is a real theorem by
  recursion on the plan.
* NO `sorry`, NO `admit`, NO `∨ True` filler.
* The remaining gap `AllPairsFusionSuccess → MultiTagClosureSource` (i.e. building a plan
  from leaf-pair success) is deliberately NOT proved — Noi's iter 5 direction:

  > "If you want to use AllPairsFusionSuccess, add a separate paper theorem surface
  > later: `allPairsFusion_produces_plan : AllPairsFusionSuccess LD F → MultiTagClosureSource LD F`.
  > Do not prove or assert it now unless you have the dependency-tree construction."

  Doc-only mention below; no `def` / `theorem` placeholder.

## Ledger seam

Real-math file (not skeleton).  Imports A58 (`VennFusionSuccess`) + A59
(`MultiTagFusionSuccess`, `MeetStabFamily`, `HomOrbitalStab`, `pairFamily` helpers) +
A61 (`MultiTagClosureOnFamily`).  A58/A59/A61 not modified.  No new primitive, no new
axiom.  Expected `#print axioms` cone: standard-only `[propext, Classical.choice,
Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A59_MultiTagFusionInterface
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A61_FusionClosureInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace FusionPlan

open VennFusion MultiTagFusion FusionClosureInterface

/-! ### A62.1 : appendFamily (family concatenation via `Fin.append`). -/

/-- **A62.1 — `appendFamily`** (Noi iter 5 sub-task 1): concatenate two `Fin`-indexed
label families into a `Fin (r+s)`-indexed family via `Fin.append`.  Position `i < r`
carries `F i`; position `i ≥ r` carries `G (i - r)`. -/
def appendFamily {BA : BoolAction} {r s : ℕ}
    (F : Fin r → HomLabel BA) (G : Fin s → HomLabel BA) : Fin (r + s) → HomLabel BA :=
  Fin.append F G

@[simp] theorem appendFamily_left {BA : BoolAction} {r s : ℕ}
    (F : Fin r → HomLabel BA) (G : Fin s → HomLabel BA) (i : Fin r) :
    appendFamily F G (Fin.castAdd s i) = F i :=
  Fin.append_left F G i

@[simp] theorem appendFamily_right {BA : BoolAction} {r s : ℕ}
    (F : Fin r → HomLabel BA) (G : Fin s → HomLabel BA) (j : Fin s) :
    appendFamily F G (Fin.natAdd r j) = G j :=
  Fin.append_right F G j

/-! ### A62.2 : meetStabFamily distributes over appendFamily. -/

/-- **A62.2 — `meetStabFamily_append`** (Noi iter 5 sub-task 2): the meet over an
`appendFamily` splits as the meet of the two sub-family meets.  Proved via
`Subgroup.ext` + `mem_iInf` unfolding, per Noi's technical advice not to invoke full
lattice search. -/
theorem meetStabFamily_append {BA : BoolAction} (LD : LocalData BA) {r s : ℕ}
    (F : Fin r → HomLabel BA) (G : Fin s → HomLabel BA) :
    MeetStabFamily LD (appendFamily F G)
      = MeetStabFamily LD F ⊓ MeetStabFamily LD G := by
  ext x
  simp only [meetStabFamily_def, Subgroup.mem_iInf, Subgroup.mem_inf]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := h (Fin.castAdd s i)
      rwa [show appendFamily F G (Fin.castAdd s i) = F i from appendFamily_left F G i] at this
    · have := h (Fin.natAdd r j)
      rwa [show appendFamily F G (Fin.natAdd r j) = G j from appendFamily_right F G j] at this
  · intro ⟨hF, hG⟩ i
    refine Fin.addCases (motive := fun k =>
        x ∈ HomOrbitalStab LD (appendFamily F G k)) ?_ ?_ i
    · intro a
      rw [appendFamily_left]
      exact hF a
    · intro b
      rw [appendFamily_right]
      exact hG b

/-! ### A62.3 : the FusionPlan inductive (dependency tree, Noi iter 5 sub-task 3). -/

/-- **A62.3 — `Plan`** (Noi iter 5 sub-task 3): the explicit dependency-tree witness
of how the fused label `δ` is built from the input family `F`.  Two constructors:

* `leaf β hβ` — the base case, a length-1 family `fun _ : Fin 1 => β` with admissible `β`,
  yielding `δ = β`.
* `node pF pG hFuse` — combine two sub-plans `pF : Plan F δF` and `pG : Plan G δG`
  through a pair-level fusion success `hFuse : VennFusionSuccess LD δF δG`, yielding
  the appended family `appendFamily F G` with fused label `hFuse.δ`.

Named `Plan` inside the `FusionPlan` namespace (i.e. `FusionPlan.Plan`); this avoids a
name clash between the namespace name and the inductive name. -/
inductive Plan {BA : BoolAction} (LD : LocalData BA) :
    {r : ℕ} → (Fin r → HomLabel BA) → HomLabel BA → Type
  | leaf {β : HomLabel BA} (hβ : Admissible LD β) :
      Plan LD (fun _ : Fin 1 => β) β
  | node {r s : ℕ} {F : Fin r → HomLabel BA} {G : Fin s → HomLabel BA}
      {δF δG : HomLabel BA}
      (pF : Plan LD F δF) (pG : Plan LD G δG)
      (hFuse : VennFusionSuccess LD δF δG) :
      Plan LD (appendFamily F G) hFuse.δ

/-! ### A62.4 : the plan → MultiTagFusionSuccess recursion (Noi iter 5 sub-task 4). -/

/-- **A62.4.pre — `plan_stab_eq`**: the core invariant of the recursion — the plan's
fused label `δ` has H-orbital stabilizer equal to the family meet.  Proved by recursion
on `p` directly (returns a `Prop`, so recursion is straightforward). -/
theorem plan_stab_eq {BA : BoolAction} {LD : LocalData BA} :
    ∀ {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA},
      Plan LD F δ → HomOrbitalStab LD δ = MeetStabFamily LD F
  | _, _, _, Plan.leaf (β := β) _ => by
      -- MeetStabFamily (fun _ : Fin 1 => β) = ⨅ _ : Fin 1, HomOrbitalStab β = HomOrbitalStab β
      show HomOrbitalStab LD β = ⨅ _ : Fin 1, HomOrbitalStab LD β
      ext x
      simp only [Subgroup.mem_iInf]
      exact ⟨fun h _ => h, fun h => h 0⟩
  | _, _, _, Plan.node (F := F) (G := G) (δF := δF) (δG := δG) pF pG hFuse => by
      have ihF : HomOrbitalStab LD δF = MeetStabFamily LD F := plan_stab_eq pF
      have ihG : HomOrbitalStab LD δG = MeetStabFamily LD G := plan_stab_eq pG
      -- Goal: HomOrbitalStab LD hFuse.δ = MeetStabFamily LD (appendFamily F G)
      rw [meetStabFamily_append, ← ihF, ← ihG]
      -- Goal: HomOrbitalStab LD hFuse.δ = HomOrbitalStab LD δF ⊓ HomOrbitalStab LD δG
      show LD.H ⊓ LabelStab hFuse.δ = (LD.H ⊓ LabelStab δF) ⊓ (LD.H ⊓ LabelStab δG)
      rw [hFuse.stab_eq]
      -- Order-theoretic identity: LD.H ⊓ (β ⊓ γ) = (LD.H ⊓ β) ⊓ (LD.H ⊓ γ)
      ext x
      rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf,
          Subgroup.mem_inf]
      tauto

/-- **A62.4 — `plan_admissible`**: the plan's fused label is admissible.  Proved by
recursion on `p`; `leaf` returns the leaf's admissibility field, `node` uses
`hFuse.δ_admissible`. -/
theorem plan_admissible {BA : BoolAction} {LD : LocalData BA} :
    ∀ {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA},
      Plan LD F δ → Admissible LD δ
  | _, _, _, Plan.leaf hβ => hβ
  | _, _, _, Plan.node _ _ hFuse => hFuse.δ_admissible

/-- **A62.4 — `multiTagFusionSuccess_of_plan`** (Noi iter 5 sub-task 4): given a completed
fusion plan `p : Plan LD F δ`, the fused label `δ` witnesses `MultiTagFusionSuccess LD F`.
The two proof fields are supplied by `plan_admissible` and `plan_stab_eq` above. -/
def multiTagFusionSuccess_of_plan {BA : BoolAction} {LD : LocalData BA}
    {r : ℕ} {F : Fin r → HomLabel BA} {δ : HomLabel BA}
    (p : Plan LD F δ) : MultiTagFusionSuccess LD F where
  δ := δ
  δ_admissible := plan_admissible p
  stab_eq := plan_stab_eq p

/-! ### A62.5 : MultiTagClosureSource + derivation of MultiTagClosureOnFamily. -/

/-- **A62.5 — `MultiTagClosureSource`** (Noi iter 5 sub-task 5, source type): the
existence of a completed fusion plan whose fused label carries the closure evidence.
`Type` (not `Prop`) because the plan itself is a `Type`-valued inductive; use `Nonempty`
when only the propositional existence is needed. -/
def MultiTagClosureSource {BA : BoolAction} (LD : LocalData BA) {r : ℕ}
    (F : Fin r → HomLabel BA) : Type :=
  Σ δ : HomLabel BA, Plan LD F δ

/-- **A62.5 — `multiTagClosure_of_source`** (Noi iter 5 sub-task 5, target theorem):
a plan witness immediately supplies `A61.MultiTagClosureOnFamily`.  The `AllPairsFusionSuccess`
hypothesis in A61's `MultiTagClosureOnFamily` is IGNORED here (the plan already carries
all the fusion data it needs); per Noi:

> "Notice `_hAll` is unused.  That is OK **only if the source already carries the actual
> fusion plan**.  This makes the paper seam explicit: the closure theorem is not derived
> from leaf all-pairs; it is derived from a plan."

This closes the fusion-closure blocker CONDITIONALLY on having a `MultiTagClosureSource`.
The remaining paper-side work is: build a plan from Boolean-layer analysis of the
family.  That is the `allPairsFusion_produces_plan` future theorem Noi's iter 5 direction
mentions (NOT declared here). -/
theorem multiTagClosure_of_source {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    {F : Fin r → HomLabel BA} (h : MultiTagClosureSource LD F) :
    MultiTagClosureOnFamily LD F :=
  fun _hAll => ⟨multiTagFusionSuccess_of_plan h.snd⟩

/-! ### A62.6 : deferred paper-side theorem (DOC-ONLY, per Noi iter 5). -/

/-!
**A62.6 — Deferred (DOC-ONLY)**:

Noi's iter 5 direction concludes with:

> "If you want to use `AllPairsFusionSuccess`, add a separate paper theorem surface
> later:
> `allPairsFusion_produces_plan : AllPairsFusionSuccess LD F → MultiTagClosureSource LD F`.
> Do not prove or assert it now unless you have the dependency-tree construction."

This file does NOT declare `allPairsFusion_produces_plan`.  It is future work, involving
Boolean-layer analysis to actually build the dependency tree.  The paper's LP2 §Step 3
"fusion closure convention" is the sketch; Lean-readable extraction awaits a further
iter.
-/

end FusionPlan

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
