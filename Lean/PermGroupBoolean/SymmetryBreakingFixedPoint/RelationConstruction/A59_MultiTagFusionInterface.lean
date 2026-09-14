/-
# RelationConstruction.A59_MultiTagFusionInterface — MOUNT-1 P1 multi-tag fusion / minimal detecting family interface

## Purpose

MOUNT-1 Payload 1 (Noi 2026-07-01) specifies the **indexed multi-label fusion** interface
used by the LP1b "minimal detecting family forces obstruction" theorem.  Per Noi's
2026-07-01 P1 dispatch:

> "先做 indexed `Fin r → HomLabel` 版本, 避免 Finset duplicate/card 噪音"

This file lays down the Lean interface for that indexed side (obstruction extraction
requires the A58 `vennFusion_or_pairShadow` dichotomy proved at P5, not here).  It also
defines `HomOrbitalStab` per Noi's 2026-07-01 P2 review:

> "`HomOrbitalStab` 等 P1 定。P1 需要相对化时定义
> `HomOrbitalStab LD β := LD.H ⊓ LabelStab β` (或项目真实 H 字段名), 再写 bridge lemma
> 从 A58 `stab_eq` 推 HomOrbitalStab meet equality."

Both bullets addressed below.

## Honest design constraints

Same anti-fake-progress spirit as A58:

1. **Structures are Type-valued** (carry `δ : HomLabel BA` field for projection).
2. **No fake dichotomy filler**: the payload-1 targets `minimalDetectingFamily_multiTagFailure`
   and `not_multiTagFusionSuccess_extract_pairShadow` are stated in doc comments as
   intended shapes, but NOT declared as `def` / `theorem` here — their real proofs need
   P5 assembly + the A58 dichotomy.  Placeholder `def` targets are forbidden (would tempt
   a `sorry` or a `∨ True` trivial inhabitant).
3. **Indexed `Fin r → HomLabel`** used throughout, as Noi directed.  No Finset noise.

## Scope of this file (skeleton, iter 1)

* `HomOrbitalStab LD β` — the H-relative label stabilizer per Noi P2 review.
* `MeetStabFamily LD F` — indexed meet `⨅ i, HomOrbitalStab LD (F i)` over `Fin r`.
* `AdmissibleFamily LD F` — every family entry is admissible (Prop).
* `MultiTagFusionSuccess LD F` — the indexed success record: a fused `δ` admissible with
  `HomOrbitalStab LD δ = MeetStabFamily LD F`.
* `multiTagFusionSuccess_of_vennFusion` — bridge lemma: A58 pair-level success lifts to
  a `Fin 2` multi-tag success (with the corresponding meet equality proved from A58's
  `stab_eq` unfolded through `HomOrbitalStab := LD.H ⊓ LabelStab`).
* Payload-1 target theorem statements in doc: `minimalDetectingFamily_multiTagFailure`
  and `not_multiTagFusionSuccess_extract_pairShadow`.  NOT declared here (P5-layer).

## Ledger seam

Interface skeleton file.  Imports Basic + A58.  A41/A58 not modified.  No new primitive,
no new axiom.  NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`,
NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.  Cert count invariant: **18**.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A58_VennFusionInterface

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace MultiTagFusion

open VennFusion

/-! ### A59.1 : the H-relative label stabilizer (Noi 2026-07-01 P2 review). -/

/-- **A59.1 — `HomOrbitalStab`** (Noi 2026-07-01 P2 review, "P1 需要相对化时定义"):
the H-relative label stabilizer

```
HomOrbitalStab LD β := LD.H ⊓ LabelStab β.
```

This matches Noi's paper notation `L_H(β) := HomOrbitalStab_H(β)` where the label
stabilizer is intersected with the reserve centralizer `H` (elements of `H` that also
preserve the label).  The A58 skeleton used the wider `LabelStab β` (in `K0`); this file
introduces the H-relative refinement for P1's meet-family machinery. -/
def HomOrbitalStab {BA : BoolAction} (LD : LocalData BA) (β : HomLabel BA) :
    Subgroup BA.K0 :=
  LD.H ⊓ LabelStab β

@[simp] theorem homOrbitalStab_def {BA : BoolAction} (LD : LocalData BA) (β : HomLabel BA) :
    HomOrbitalStab LD β = LD.H ⊓ LabelStab β := rfl

/-! ### A59.2 : indexed meet of the family (Noi P1 §Step 3). -/

/-- **A59.2 — `MeetStabFamily`** (Noi P1 §Step 3, `Family r := Fin r → HomLabel BA`,
`MeetStabFamily F := ⨅ i, HomOrbitalStab LD (F i)`): the indexed meet of the H-relative
stabilizers across the family.  Under Noi's paper convention, `MeetStabFamily F = G` is
the "detects G" clause. -/
def MeetStabFamily {BA : BoolAction} (LD : LocalData BA)
    {r : ℕ} (F : Fin r → HomLabel BA) : Subgroup BA.K0 :=
  ⨅ i, HomOrbitalStab LD (F i)

@[simp] theorem meetStabFamily_def {BA : BoolAction} (LD : LocalData BA)
    {r : ℕ} (F : Fin r → HomLabel BA) :
    MeetStabFamily LD F = ⨅ i, HomOrbitalStab LD (F i) := rfl

/-! ### A59.3 : admissible-family predicate. -/

/-- **A59.3 — `AdmissibleFamily`**: every family entry is admissible in `LD`.  A Prop-only
condition, unlike the Type-valued `MultiTagFusionSuccess` below. -/
def AdmissibleFamily {BA : BoolAction} (LD : LocalData BA)
    {r : ℕ} (F : Fin r → HomLabel BA) : Prop :=
  ∀ i : Fin r, Admissible LD (F i)

/-! ### A59.4 : the indexed multi-tag fusion success record (Noi P1 §Step 4). -/

/-- **A59.4 — `MultiTagFusionSuccess`** (Noi P1 §Step 4, the indexed version of A58's
`VennFusionSuccess`): a fused label `δ` witnessing admissibility and the H-relative
stabilizer meet identity

```
HomOrbitalStab LD δ = MeetStabFamily LD F.
```

Type-valued (same reasoning as A58: `δ : HomLabel BA` is data that needs projection).
The `stab_eq` field is the H-relative meet, matching Noi's paper convention that fusion
success is measured in the residual `L_H(β)`-lattice rather than the ambient `K0`. -/
structure MultiTagFusionSuccess {BA : BoolAction} (LD : LocalData BA)
    {r : ℕ} (F : Fin r → HomLabel BA) : Type where
  /-- The fused label. -/
  δ : HomLabel BA
  /-- The fused label is admissible in `LD`. -/
  δ_admissible : Admissible LD δ
  /-- The fused label's H-relative stabilizer equals the family meet. -/
  stab_eq : HomOrbitalStab LD δ = MeetStabFamily LD F

/-! ### A59.5 : bridge from A58 pair-level success (Fin 2 case). -/

/-- **A59.5.pre — `pairFamily`**: explicit `Fin 2` indexed family built from two labels
`β, γ`, without invoking `Matrix.vecCons` / `![_,_]` (avoids Matrix import).  Position 0
holds `β`, position 1 holds `γ`. -/
def pairFamily {BA : BoolAction} (β γ : HomLabel BA) : Fin 2 → HomLabel BA :=
  fun i => if i = 0 then β else γ

@[simp] theorem pairFamily_zero {BA : BoolAction} (β γ : HomLabel BA) :
    pairFamily β γ 0 = β := rfl

@[simp] theorem pairFamily_one {BA : BoolAction} (β γ : HomLabel BA) :
    pairFamily β γ 1 = γ := rfl

/-- **A59.5.pre — order-theoretic helper**: in any Subgroup lattice, `H ⊓ (β ⊓ γ)` equals
`(H ⊓ β) ⊓ (H ⊓ γ)`.  Proved via `Subgroup.ext` + `mem_inf` unfolding + `tauto`; this avoids
letting `simp` search the full subgroup-lattice API for order rewrites (per Noi's technical
advice: "别让 simp 搜索全局 lattice, 拆成 subgroup ext + constructor"). -/
private theorem H_inf_distrib {G : Type*} [Group G] (H β γ : Subgroup G) :
    H ⊓ (β ⊓ γ) = (H ⊓ β) ⊓ (H ⊓ γ) := by
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_inf,
      Subgroup.mem_inf]
  tauto

/-- **A59.5 — `meetStabFamily_pair`**: the `MeetStabFamily` over the pair family
`pairFamily β γ : Fin 2 → HomLabel BA` equals the binary meet of the H-relative
stabilizers.  Proved via `Subgroup.ext` + `mem_iInf` + `mem_inf` + `Fin.forall_fin_two` +
`simp [pairFamily]` (bounded rewrite; does NOT engage full lattice search). -/
theorem meetStabFamily_pair {BA : BoolAction} (LD : LocalData BA) (β γ : HomLabel BA) :
    MeetStabFamily LD (pairFamily β γ)
      = HomOrbitalStab LD β ⊓ HomOrbitalStab LD γ := by
  ext x
  rw [meetStabFamily_def, Subgroup.mem_iInf, Subgroup.mem_inf, Fin.forall_fin_two]
  simp [pairFamily]

/-- **A59.5 — `multiTagFusionSuccess_of_vennFusion`** (bridge lemma per Noi 2026-07-01
P2 review + iter 2 direction): A58's pair-level `VennFusionSuccess LD β γ` lifts to the
`Fin 2` indexed `MultiTagFusionSuccess LD (pairFamily β γ)`.

`def` (not `theorem`) because the output `MultiTagFusionSuccess` is `Type`-valued
(carries the fused label `δ` as data).

Proof structure (per Noi's iter 2 technical guidance):

* `δ` and `δ_admissible` pass through directly from `h`.
* `stab_eq` upgrades A58's `LabelStab δ = LabelStab β ⊓ LabelStab γ` into
  `HomOrbitalStab LD δ = MeetStabFamily LD (pairFamily β γ)` by:
  1. `meetStabFamily_pair` rewrites the RHS to `HomOrbitalStab LD β ⊓ HomOrbitalStab LD γ`.
  2. Both sides unfold through `HomOrbitalStab := LD.H ⊓ LabelStab`.
  3. `H_inf_distrib` gives the distributivity/idempotence identity
     `LD.H ⊓ (LabelStab β ⊓ LabelStab γ) = (LD.H ⊓ LabelStab β) ⊓ (LD.H ⊓ LabelStab γ)`.
  4. `h.stab_eq` closes.

This is the exact bridge Noi's P2 review specified — it fixes the A58 → A59 API contract,
so downstream P1 induction (payload 1 §Step 4) has a stable Fin 2 base case to iterate on. -/
def multiTagFusionSuccess_of_vennFusion
    {BA : BoolAction} {LD : LocalData BA} {β γ : HomLabel BA}
    (h : VennFusionSuccess LD β γ) :
    MultiTagFusionSuccess LD (pairFamily β γ) where
  δ := h.δ
  δ_admissible := h.δ_admissible
  stab_eq := by
    rw [meetStabFamily_pair, homOrbitalStab_def, homOrbitalStab_def, homOrbitalStab_def,
        h.stab_eq, H_inf_distrib]

/-! ### A59.6 : payload-1 target theorem statements (DOC-ONLY, deferred to P5). -/

/-!
**A59.6 — Payload-1 target theorem statements (DOC-ONLY, deliberately NOT declared)**
(Noi P1 §Final Lean-facing conclusion):

The two staged target theorems Noi's payload 1 asks for are:

```lean
theorem minimalDetectingFamily_multiTagFailure
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin r → HomLabel BA)
    (hAdm : AdmissibleFamily LD F)
    (hMeet : MeetStabFamily LD F = LD.G.subgroupOf LD.H.toSubmonoid.toSubgroup) -- or similar
    (hNoSingle : ∀ β, Admissible LD β → HomOrbitalStab LD β ≠ LD.G.subgroupOf ...) :
    ¬ Nonempty (MultiTagFusionSuccess LD F)
```

```lean
theorem not_multiTagFusionSuccess_extract_pairShadow
    {BA : BoolAction} {LD : LocalData BA} {r : ℕ}
    (F : Fin r → HomLabel BA)
    (h : ¬ Nonempty (MultiTagFusionSuccess LD F)) :
    ∃ i j : Fin r, i ≠ j ∧ PairShadowObstructionExists LD (F i) (F j)
```

(Precise `LD.G`/`LD.H` coercion form to be finalized when P5 wires them up — the paper
convention `L(δ) = G` needs `G ≤ H` coercion.)

We DELIBERATELY do NOT declare `def` / `theorem` placeholders for these:

* The negative dichotomy is inherently P5-layer content (needs A58
  `vennFusion_or_pairShadow` first, which itself requires the P1 machinery — the
  induction is provided BY these theorems, so they are the target Noi's payload 1 is
  ITSELF the proof sketch of).
* A `∨ True`-style filler or `sorry` placeholder would violate the same anti-fake-progress
  constraint we enforced in A58.

Currently exposed from this file:

* `HomOrbitalStab`, `MeetStabFamily`, `AdmissibleFamily`, `MultiTagFusionSuccess` (defs / structure);
* `homOrbitalStab_def`, `meetStabFamily_def` (simp lemmas);
* `multiTagFusionSuccess_of_vennFusion` (Fin 2 bridge from A58).

The two payload-1 target theorems are declared for real, with real proofs, in the P5
assembly layer (or in a dedicated A60 iteration once the pair-shadow existential form
`PairShadowObstructionExists LD β γ` is chosen — Σ-over-Λ vs abstract Prop).
-/

end MultiTagFusion

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
