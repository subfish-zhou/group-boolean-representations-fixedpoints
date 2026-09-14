/-
# FixedPointFree/Definitions.lean — data types for the QCert conditional proof of FixedPointFree

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: 2026-07-02 子鱼 dispatch — noi delivered QCert proof at
paper/citation+finite-certificate level; formalize consumer side conditionally.

## Purpose

Records the abstract data types that the QCert consumer chain lives on:

```
Representable G
  → KActExact G                       [Consumer bridge 1]
  → RecoverableActiveBaseSelection G  [FixedPointFreeActiveQCert + explicit QCert hypothesis]
  → FixedPointFreeRepresentable G                [Consumer bridge 2]
```

Every type here is **structural / abstract**. No group-theory-heavy definitions
are pinned down — we keep them as `Prop`s / bundled records so that the Layer 1
conditional formalization can compile without committing to particular
`BoolAction` / `stabPointwise` encodings. Those become concrete when the
Consumer bridges get real proof bodies later (currently both are `sorry`).

Design constraints:

1. **Layer 1 = 0 sorry**. This file records definitions only; no proof.
2. **Layer 2 bridges** (`Consumer.lean`) may carry `sorry` bodies — they are
   the honest ledger of what still needs paper-side + Lean construction.
3. **`FixedPointFreeActiveQCert` theorem** (`QCert.lean`) consumes the explicit
   `QCertRecoverabilityHypothesis` for the non-finite remainder.  The 2026-07-29
   citation audit found that the previously advertised GK/DVS + DMH/Seress +
   Babai DRR + Witt/Steiner package does not state or imply that hypothesis:
   the missing step is the active, single-valued, same-Boolean-cube residual
   compiler with actual uncoloured exactness.

NO `sorry`, NO `admit`, NO new `axiom` in this file. All abstract carriers.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.FixedPointNormalization.FixedPointNormalization

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-! ## Boolean point indicators

Small concrete certificates repeatedly use singleton supports written as
`fun i => decide (i = a)`. Keeping that encoding here preserves reduction by
`decide`, while the action lemma below centralizes the only non-computational
step: transporting equality through a permutation.
-/

/-- Boolean indicator of the singleton support `{a}`. -/
def indicator {α : Type*} [DecidableEq α] (a : α) : α → Bool :=
  fun i => decide (i = a)

@[simp] theorem indicator_apply {α : Type*} [DecidableEq α] (a i : α) :
    indicator a i = decide (i = a) := rfl

/-- Equality indicators commute with pulling back along a permutation. -/
theorem decide_perm_apply_eq (σ : Equiv.Perm (Fin n)) (i a : Fin n) :
    decide (σ i = a) = decide (i = σ⁻¹ a) := by
  congr 1
  exact propext (Equiv.apply_eq_iff_eq_symm_apply σ)

/-- The right action pulls a singleton indicator back to the inverse image of
its support. -/
@[simp] theorem indicator_rightAct (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    BoolSeq.rightAct (indicator a : BoolSeq n) σ = indicator (σ⁻¹ a) := by
  funext i
  exact decide_perm_apply_eq σ i a

/-! ## Section 1 — Reservoir `F_G` and outside stabilizer `U`

Following Noi's handoff §1.1: the ambient reservoir `F_G ⊆ BoolSeq n` is
the set of Boolean sequences pointwise fixed by every element of `G`, and
`U = Stab^pt(F_G)` is its pointwise stabilizer in `S_n`.

The Lean-level definitions:

- `fullyFixed G` (already in `FixedPointNormalization.FixedPointNormalization`, alias `F_G`)
- `stabPointwise F` — new: the pointwise stabilizer of a subset `F ⊆ BoolSeq n`
  in `Equiv.Perm (Fin n)`.
- `outsideStab G = stabPointwise (fullyFixed G)` — Noi's `U`.

`stabPointwise F` is defined via the same `rightAct` action already in `Core`.
It is a subgroup of `S_n`, and the trivial (bottom) group is contained.
-/

/-- Pointwise stabilizer of a subset `F ⊆ BoolSeq n` under the paper right
action: the subgroup of permutations `σ` such that `x.rightAct σ = x` for every
`x ∈ F`. -/
def stabPointwise (F : Set (BoolSeq n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | ∀ x ∈ F, x.rightAct σ = x }
  one_mem' := by intro x _; exact BoolSeq.rightAct_one_perm x
  mul_mem' := by
    intro σ τ hσ hτ x hx
    -- goal: x.rightAct (σ * τ) = x
    rw [BoolSeq.rightAct_mul, hσ x hx]
    exact hτ x hx
  inv_mem' := by
    intro σ hσ x hx
    have hxσ : x.rightAct σ = x := hσ x hx
    -- Apply rightAct σ⁻¹ to both sides of hxσ : x.rightAct σ = x.
    have hstep : (x.rightAct σ).rightAct σ⁻¹ = x.rightAct σ⁻¹ :=
      congrArg (fun y => y.rightAct σ⁻¹) hxσ
    -- LHS simplifies to x via rightAct_mul + inv_cancel + rightAct_one_perm.
    have hLHS : (x.rightAct σ).rightAct σ⁻¹ = x := by
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    -- Combine: x = x.rightAct σ⁻¹.
    have h : x = x.rightAct σ⁻¹ := hLHS.symm.trans hstep
    exact h.symm

/-- Every element of `G` stabilizes `fullyFixed G` pointwise, so
`G ≤ stabPointwise (fullyFixed G)`. -/
theorem le_stabPointwise_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ stabPointwise (fullyFixed G) := by
  intro σ hσ x hx
  exact hx σ hσ

/-- **Noi's `U = Stab^pt(F_G)`.** The pointwise stabilizer of the fully-fixed
reservoir of `G`, viewed as a subgroup of `S_n`. Always contains `G`. -/
def outsideStab (G : Subgroup (Equiv.Perm (Fin n))) : Subgroup (Equiv.Perm (Fin n)) :=
  stabPointwise (fullyFixed G)

theorem le_outsideStab (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ outsideStab G :=
  le_stabPointwise_fullyFixed G

/-! ## Section 2 — Active FixedPointFree label (Noi handoff §1.2)

A label is a `G`-equivariant map `α : O → BoolSeq n` on a transitive outside
source orbit `O ⊆ Cᶜ`. In the Layer 1 abstract form we bundle:

- the source orbit `O` (a `Set (BoolSeq n)`),
- the map `α : BoolSeq n → BoolSeq n` (defined everywhere but only used on `O`),
- proof `O` is outside `F_G` (`O ⊆ (fullyFixed G)ᶜ`),
- proof `O` is `G`-invariant (setwise stable),
- proof `α` is `G`-equivariant on `O`,
- **FixedPointFree**: `∀ x ∈ O, α x ≠ x`,
- **active**: `∃ x ∈ O, α x ∉ fullyFixed G` (target orbit not contained in `F_G`).

We keep the bundle as a structure so downstream Consumer code can access
individual fields. The Layer-1 QCert axiom quantifies over finite unions of
such labels; the actual `RecoverableActiveBaseSelection` predicate is the
existential wrapper below (§3). -/

/-- **Active FixedPointFree `G`-equivariant label** on a transitive outside source orbit.

Structure encoding matches Noi handoff §1.2 (`α : O → X` with FixedPointFree + active +
G-equivariance conditions). All conditions are `Prop`-valued so the record
compiles even without a concrete finite representation of orbits.

The `active` field uses `∃ x ∈ O, α x ∉ F_G`; combined with `G`-equivariance
on the transitive source orbit, this gives `∀ x ∈ O, α x ∉ F_G`
(the "active-vs-zero separation" identity, cf. handoff §2.1 lemma). -/
structure ActiveFixedPointFreeLabel (G : Subgroup (Equiv.Perm (Fin n))) where
  /-- The source orbit `O ⊆ BoolSeq n`. -/
  source : Set (BoolSeq n)
  /-- The label `α : BoolSeq n → BoolSeq n` (only its restriction to `source`
  is used, but total to keep the type simple). -/
  label : BoolSeq n → BoolSeq n
  /-- `source ⊆ (fullyFixed G)ᶜ` — the source orbit is outside `F_G`. -/
  source_outside : source ⊆ (fullyFixed G)ᶜ
  /-- `source` is `G`-invariant under `rightAct`. -/
  source_invariant : ∀ x ∈ source, ∀ σ ∈ G, x.rightAct σ ∈ source
  /-- `source` is transitive under `G`. -/
  source_transitive : ∀ x ∈ source, ∀ y ∈ source,
    ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n))
  /-- `label` is `G`-equivariant on `source`: `α(x^σ) = (α x)^σ` for `σ ∈ G`, `x ∈ source`. -/
  equivariant : ∀ σ ∈ G, ∀ x ∈ source,
    label (x.rightAct σ) = (label x).rightAct σ
  /-- **FixedPointFree**: no source point is a fixed point of the label. -/
  fixedPointFree : ∀ x ∈ source, label x ≠ x
  /-- **Active**: at least one target lies outside `F_G` (equivalently — via
  equivariance on a transitive orbit — every target lies outside). -/
  active : ∃ x ∈ source, label x ∉ fullyFixed G

/-! ## Section 3 — Recoverable active base selection (Noi handoff §1.3, Layer 2 W4 real semantics)

A recoverable active base selection is a **finite family** of active FixedPointFree
labels whose actual union graph (over the outside region) has full
stabilizer `G` inside `U = outsideStab G`.

**Layer 1 encoding (W1)**: `:= FixedPointFreeRepresentable G` (abstract alias).
**Layer 2 W3 encoding (deprecated)**: `∃ _labels _graph, graphStabIn ... = G`
— labels unused, semantically too weak (noi audit §2 catch).
**Layer 2 W4 encoding (this)**: labels *determine* the residual graph via
`residualGraphOf labels := selectedGraph labels ∪ zeroBackground labels`,
and the exactness field asserts `graphStabIn U (residualGraphOf labels) = G`.
This closes the semantic guardrail noi §2 flagged (the `C₂³` bad-pair
witness had named intersection 8 but union stabilizer 16, so actual
union-graph stabilizer must appear in the exactness field).

Full definition chain (all in this section):

```
labelGraph α       := {(x, α.label x) | x ∈ α.source}
selectedGraph L    := ⋃ α ∈ L, labelGraph α
selectedSource L   := ⋃ α ∈ L, α.source
zeroBackground L   := {(x, 0) | x ∈ C \ selectedSource L}
residualGraphOf L  := selectedGraph L ∪ zeroBackground L
sourcePairwiseDisjoint L : ∀ α β ∈ L, α ≠ β → Disjoint α.source β.source
```

Then `RecoverableActiveBaseSelection G` is:

```
∃ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] ∧
    sourcePairwiseDisjoint labels ∧
    graphStabIn (outsideStab G) (residualGraphOf labels) = G
```

`labels.Nonempty` (List) is stated as `labels ≠ []` to avoid a spurious
`.Nonempty` field-access complication on the List side. -/

/-- `σ` preserves the graph `Γ ⊆ BoolSeq n × BoolSeq n` pairwise: sends every
`(x, y) ∈ Γ` to `(x^σ, y^σ) ∈ Γ`. Used by `graphStabIn` below and re-exported
in `Cert.lean` for the `HomPairCert` interface. -/
def preservesPairwise (Γ : Set (BoolSeq n × BoolSeq n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p ∈ Γ, (p.1.rightAct σ, p.2.rightAct σ) ∈ Γ

@[simp] theorem preservesPairwise_one (Γ : Set (BoolSeq n × BoolSeq n)) :
    preservesPairwise Γ 1 := by
  intro p hp
  simp only [BoolSeq.rightAct_one_perm]
  exact hp

theorem preservesPairwise_mul {Γ : Set (BoolSeq n × BoolSeq n)}
    {σ τ : Equiv.Perm (Fin n)}
    (hσ : preservesPairwise Γ σ) (hτ : preservesPairwise Γ τ) :
    preservesPairwise Γ (σ * τ) := by
  intro p hp
  have h1 : (p.1.rightAct (σ * τ), p.2.rightAct (σ * τ))
            = ((p.1.rightAct σ).rightAct τ, (p.2.rightAct σ).rightAct τ) := by
    simp [BoolSeq.rightAct_mul]
  rw [h1]
  exact hτ (p.1.rightAct σ, p.2.rightAct σ) (hσ p hp)

/-- **Graph stabilizer in `U`**: `{ σ ∈ U | σ and σ⁻¹ both preserve Γ pairwise }`.

The doubled preservation (`σ` and `σ⁻¹`) makes the definition symmetric under
inversion, ensuring `Subgroup` closure. Used by `RecoverableActiveBaseSelection`
below and by `HomPairCert.graphStab_exact` (Cert.lean). -/
def graphStabIn (U : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ | σ ∈ U ∧ preservesPairwise Γ σ ∧ preservesPairwise Γ σ⁻¹ }
  one_mem' := by
    refine ⟨U.one_mem, ?_, ?_⟩
    · exact preservesPairwise_one Γ
    · simp only [inv_one]; exact preservesPairwise_one Γ
  mul_mem' := by
    intro σ τ ⟨hσU, hσ, hσinv⟩ ⟨hτU, hτ, hτinv⟩
    refine ⟨U.mul_mem hσU hτU, preservesPairwise_mul hσ hτ, ?_⟩
    have hinv : (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹ := mul_inv_rev σ τ
    rw [hinv]
    exact preservesPairwise_mul hτinv hσinv
  inv_mem' := by
    intro σ ⟨hσU, hσ, hσinv⟩
    refine ⟨U.inv_mem hσU, hσinv, ?_⟩
    simp only [inv_inv]
    exact hσ

theorem graphStabIn_mem_iff (U : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ graphStabIn U Γ ↔ σ ∈ U ∧ preservesPairwise Γ σ ∧ preservesPairwise Γ σ⁻¹ :=
  Iff.rfl

/-! ### W4 label-graph infrastructure -/

/-- The graph of a single label `α` on its `source`. -/
def labelGraph {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Set (BoolSeq n × BoolSeq n) :=
  { p | p.1 ∈ α.source ∧ p.2 = α.label p.1 }

/-- The union of `labelGraph`s over a family of labels. -/
def selectedGraph {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Set (BoolSeq n × BoolSeq n) :=
  { p | ∃ α ∈ labels, p ∈ labelGraph α }

/-- The union of `source`s over a family of labels. -/
def selectedSource {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Set (BoolSeq n) :=
  { x | ∃ α ∈ labels, x ∈ α.source }

/-- The zero-background graph: `(x, 0)` for every outside point `x ∈ C` not
covered by any selected source. `BoolSeq.zero = fun _ => false`. -/
def zeroBackground {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Set (BoolSeq n × BoolSeq n) :=
  { p | p.1 ∉ fullyFixed G ∧ p.1 ∉ selectedSource labels ∧
        p.2 = BoolSeq.zero }

/-- The residual outside graph induced by a label family. -/
def residualGraphOf {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Set (BoolSeq n × BoolSeq n) :=
  selectedGraph labels ∪ zeroBackground labels

/-- Pairwise disjointness of `source` sets across a label family. -/
def sourcePairwiseDisjoint {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → Disjoint α.source β.source

/-- **Recoverable active base selection** for `G` (Layer 2 W4 real semantics).

Existential over label families such that the labels determine the
residual graph via `residualGraphOf`, and the actual union-graph
stabilizer inside `outsideStab G` equals `G`.

**Semantic guardrail**: `residualGraphOf labels` is the *actual union graph*
(not any named-intersection substitute). This closes noi §2 audit catch
about the `C₂³` bad-pair witness.

Bridge 2 (`RecoverableActiveBaseSelection G → FixedPointFreeRepresentable G`) becomes
non-trivial at Layer 2 — it needs the piecewise `f` construction. Layer 2
takes this as an axiom (`recoverable_to_fixedPointFreeRepresentable` in `Consumer.lean`);
Layer 3 discharges it from Noi handoff §2.2 construction (uses pairwise
disjoint source domains for clean piecewise build). -/
def RecoverableActiveBaseSelection (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] ∧
    sourcePairwiseDisjoint labels ∧
    graphStabIn (outsideStab G) (residualGraphOf labels) = G

/-! ## Section 4 — KActExact (Noi handoff §2.1)

`K_act^U = G` is the paper-side kernel: the subgroup of `U` preserving every
active FixedPointFree `G`-equivariant label. Layer 1 abstract form: bundle as a `Prop`
saying "for every `σ ∈ U`, if `σ` preserves every active FixedPointFree `G`-label then
`σ ∈ G`". Equivalently, `K_act^U ≤ G`; the reverse `G ≤ K_act^U` is
automatic from `G`-equivariance.

The Consumer bridge 1 (`Representable G → KActExact G`) is Noi handoff §2.1,
proved from the exact representative `f₀` with `Sym f₀ = G` — `σ ∈ K_act^U`
preserves every active FixedPointFree label including complement-based labels, hence
`σ ∈ Sym f₀ = G`. -/

/-- **Preservation predicate**: `σ` preserves the graph of `α`, meaning
both (i) `σ` preserves `α.source` setwise, and (ii) the label equation
`α (y.rightAct σ) = (α y).rightAct σ` holds for every `y ∈ α.source`.

The setwise conjunct (i) is essential: without it, the label equation is
vacuously true for functorial labels like `complement` (which commutes with
`rightAct` regardless of `σ`), giving no information from `hα_preserves α`.
Bridge 1's discharge uses the setwise conjunct to route the complement-label
preservation into "σ preserves outside orbit setwise" (see Noi handoff §3
helper `preserves_active_complementLabel_implies_preserves_sourceOrbit`). -/
def preservesLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x ∈ α.source, x.rightAct σ ∈ α.source) ∧
  (∀ x ∈ α.source, α.label (x.rightAct σ) = (α.label x).rightAct σ)

/-- **`K_act^U = G` predicate.** The subgroup of `U` preserving every active
FixedPointFree `G`-equivariant label equals `G`. Since `G ≤ K_act^U` is automatic from
equivariance, this reduces to: `∀ σ ∈ U`, if `σ` preserves every active FixedPointFree
`G`-label then `σ ∈ G`. -/
def KActExact (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ outsideStab G,
    (∀ α : ActiveFixedPointFreeLabel G, preservesLabel α σ) → σ ∈ G

end PermGroupBoolean.FixedPointFree
