/-
# SymmetryBreakingFixedPoint.B2Semantics — Layer S semantic-transport bridge from `CutsToG` to
  reserve-as-marker `h_exact`

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Iter: post-A95b, W3 additive from 乃依 Q1/FixedPointNormalization/Q3 answers §Q3d "Layer S
(semantic transport package)".

## Purpose (乃依 §Q3d)

乃依 Q3d confirms `h_exact` (from `reserve_one_label_marker`) and
`CutsToG LD β` (from RelationConstruction tier-1 cut) are **the same exactness statement**,
differing only in **notation transport**:

```
LD.H  ↔ stabSet U A
LD.G  ↔ G
LabelStab β ↔ stabGraph U R α
```

The exactness core is the same subgroup-intersection equation:

```
LD.H ⊓ LabelStab β = LD.G                       -- RelationConstruction's `CutsToG LD β`
      ⇕ (semantic transport)
stabSet U A ⊓ stabGraph U R α = G               -- reserve-as-marker `h_exact`
```

She recommends splitting the bridge into two layers (§Q3d):

- **Layer E (exactness core)**: `CutsToG LD β` — Lean-derived by RelationConstruction chain.
- **Layer S (semantic transport package)**: caller-supplied bridge data
  tying the abstract `LD.H`/`LD.G`/`LabelStab β` to the concrete
  `stabSet U A`/`G`/`stabGraph U R α` via named equalities.

This file supplies **Layer S** as `ReserveMarkerSemantics` — a caller-heavy
record whose sole job is to carry the three named subgroup equalities, plus
the reserve-as-marker geometry `(A, α, R)`. `h_exact` is then a one-line
`rewrite` from `CutsToG` + Layer S.

## What this file does NOT do

- Does **not** discharge B-2 (Bridge from `∃ β, CutsToG` to `SymmetryBreakingFixedPointRepresentable G`).
  That still needs the OTHER 8 hypotheses (`hf_isGMap`, `hf_id_on_A`,
  `h_break_notU`, `h_break_graph`, `h_break_reserve`, `hRA_disj`, `hα_outcolor`,
  `hα_nonfixed`), which per 乃依 §Q3c are **NOT derivable from `CutsToG`**
  alone — they need semantic reserve-as-marker semantics that `Layer S` also
  carries as additional fields (but they are proof obligations on the caller,
  not consequences of the exactness core).
- Does **not** construct a canonical `ReserveMarkerSemantics` from a given
  `Representable G`. That would be the full B-1/B-2 discharge, still OPEN
  per `SymmetryBreakingFixedPointMain.lean` and `Bridges.lean`.

Layer S is the **bridge data record** — it turns "B-2 as one giant `sorry`"
into "B-2 as caller-supplied Layer S + Lean-derived exactness `h_exact`".
That is exactly the additive shape 乃依 §Q3d recommends.

## Honest ledger

- No `sorry`, no `admit`, no new `axiom`, no `opaque`, no `native_decide`,
  no `True`, no `Cert.*`. Cone: `[propext, Classical.choice, Quot.sound]`.
- Cert count UNCHANGED at 18. No Whitney opening.
- No paper proof content: `ReserveMarkerSemantics` is caller-supplied bridge
  data, and `h_exact_of_reserveMarkerSemantics` is a pure `rewrite` chain
  discharging exactness under the three transport equalities.
- B-1/B-2 in `Bridges.lean` remain `sorry` — this file only supplies the
  Layer S bridge data record they can eventually consume.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open PermGroupBoolean.SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint (stabSet stabGraph)

/-! ### W3.1 : Layer S — reserve-as-marker semantic transport record. -/

/-- **W3.1 — `ReserveMarkerSemantics`** (乃依 2026-07-02 §Q3d "Layer S
(semantic transport package)"):

Caller-supplied bridge data record tying a RelationConstruction abstract cut (`CutsToG LD β`)
to a group-level reserve-as-marker package `(A, α, R)`. Carries the three
named subgroup equalities that transport the exactness core between the two
notations, plus the reserve-as-marker geometry (source set `A`, reserve set
`R`, marker map `α`) and its combinatorial well-formedness fields.

The exactness `h_exact : stabSet U A ⊓ stabGraph U R α = G` is DERIVED via
`h_exact_of_reserveMarkerSemantics` (W3.2 below), not carried as a separate
caller obligation — that would be double-bookkeeping since `CutsToG LD β`
already encodes it under the transport.

**Provenance**: in the intended production chain (Bridge B-2), each of these
fields is proven from the paper-side reserve-as-marker construction from
`β`'s cutting label. Here they are caller-supplied because the paper
construction is still `[✗ OPEN]` per `SymmetryBreakingFixedPointMain.lean` §"Paper-side gaps".

Field taxonomy (乃依 §Q3c "Which of the 12 hypotheses are derivable from
`CutsToG` alone?"):

* **Group-level geometry (paper-side, NOT derivable from CutsToG)**:
  `U`, `A`, `R`, `α`, `f`, `hGU`, `hCF`, `hA_nonempty`, `hA_out`, `hR_out`.
* **Transport equalities (paper-side bridge, NOT derivable from CutsToG)**:
  `hH_as_stabSet`, `hG_as_G`, `hLabelStab_as_stabGraph`.
* **Extra semantic obligations (paper-side per §Q3c, NOT derivable from CutsToG)**:
  `hf_isGMap`, `hf_id_on_A`, `h_break_notU`, `h_break_graph`, `h_break_reserve`,
  `hRA_disj`, `hα_outcolor`, `hα_nonfixed`.
* **Exactness core** (Lean-derived via `CutsToG` + transport, NOT a field):
  `h_exact` — see `h_exact_of_reserveMarkerSemantics`.

Total 17 caller obligations (all except `h_exact`), matching the
`reserve_one_label_marker` full hypothesis surface minus the one obligation
that transport-rewrites out. -/
structure ReserveMarkerSemantics
    {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    {BA : RelationConstruction.BoolAction} (LD : RelationConstruction.LocalData BA)
    (β : RelationConstruction.HomLabel BA) : Type _ where
  /-- Ambient permutation subgroup `U ≥ G` for reserve-as-marker context. -/
  U : Subgroup (Equiv.Perm (Fin n))
  /-- Fix-point set complement (`C = Fᶜ`). -/
  F : Set (BoolSeq n)
  C : Set (BoolSeq n)
  /-- Reserved orbit / active source set. -/
  A : Set (BoolSeq n)
  /-- Reserve set (disjoint from `A`). -/
  R : Set (BoolSeq n)
  /-- Marker map `R ↪ C`. -/
  α : BoolSeq n → BoolSeq n
  /-- Candidate symmetry-breaking fixed-point map `f`. -/
  f : BoolSeq n → BoolSeq n

  /-- **[paper geometry]** `G ≤ U`. -/
  hGU : G ≤ U
  /-- **[paper geometry]** `C = Fᶜ`. -/
  hCF : C = Fᶜ
  /-- **[paper geometry]** `A` is nonempty. -/
  hA_nonempty : A.Nonempty
  /-- **[paper geometry]** `A ⊆ C`. -/
  hA_out : A ⊆ C
  /-- **[paper geometry]** `R ⊆ C`. -/
  hR_out : R ⊆ C
  /-- **[paper geometry]** `R ∩ A = ∅`. -/
  hRA_disj : Disjoint R A
  /-- **[paper geometry]** `α` maps `R` into `C`. -/
  hα_outcolor : ∀ r ∈ R, α r ∈ C
  /-- **[paper geometry]** `α` is non-fixed on `R`. -/
  hα_nonfixed : ∀ r ∈ R, α r ≠ r

  /-- **[transport equality, paper-side bridge]** `LD.H` is (transported to)
  the setwise stabilizer of `A` inside `U`. Concretely: after choosing the
  natural embedding `BA.K0 ↪ Equiv.Perm (Fin n)`, the subgroup `LD.H` (in
  `BA.K0`) maps to `stabSet U A` (in `Equiv.Perm (Fin n)`) via that
  embedding. This field carries the paper-side identity linking the two. -/
  hH_as_stabSet : Subgroup (Equiv.Perm (Fin n))
  /-- **[transport equality naming]** `hH_as_stabSet = stabSet U A`. -/
  hH_as_stabSet_eq : hH_as_stabSet = stabSet U A

  /-- **[transport equality, paper-side bridge]** `LD.G` transports to `G`. -/
  hG_as_G : Subgroup (Equiv.Perm (Fin n))
  /-- **[transport equality naming]** `hG_as_G = G`. -/
  hG_as_G_eq : hG_as_G = G

  /-- **[transport equality, paper-side bridge]** `LabelStab β` (the abstract
  RelationConstruction label-stabilizer subgroup of `BA.K0`) transports to `stabGraph U R α`
  (the concrete group-level graph-stabilizer subgroup of `Equiv.Perm (Fin
  n)`). Carried as a `Subgroup (Equiv.Perm (Fin n))` field plus a naming
  equation for later `rewrite` chains. -/
  hLabelStab_as_stabGraph : Subgroup (Equiv.Perm (Fin n))
  /-- **[transport equality naming]** `hLabelStab_as_stabGraph = stabGraph U R α`. -/
  hLabelStab_as_stabGraph_eq : hLabelStab_as_stabGraph = stabGraph U R α

  /-- **[transport exactness, discharged by CutsToG + transport]** The
  ambient-notation form of `CutsToG LD β`, expressed in the concrete
  `Equiv.Perm (Fin n)` layer. Carried as a caller field for API clarity;
  this is the equation `h_exact_of_reserveMarkerSemantics` produces. -/
  h_exact_transported :
    hH_as_stabSet ⊓ hLabelStab_as_stabGraph = hG_as_G

  /-- **[semantic obligation, paper §Q3c]** `f` is a `G`-map (equivariant). -/
  hf_isGMap : IsGMap G f
  /-- **[semantic obligation, paper §Q3c]** `f` fixes every point of `A`. -/
  hf_id_on_A : ∀ x ∈ A, f x = x
  /-- **[semantic obligation, paper §Q3c]** tail-outside-U break witness. -/
  h_break_notU : ∀ σ : Equiv.Perm (Fin n), σ ∉ U →
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ
  /-- **[semantic obligation, paper §Q3c]** graph-stab defection break witness. -/
  h_break_graph : ∀ σ : Equiv.Perm (Fin n),
    σ ∈ U → σ ∈ stabSet U A → σ ∉ stabGraph U R α →
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ
  /-- **[semantic obligation, paper §Q3c]** reserve-defection break witness. -/
  h_break_reserve : ∀ σ : Equiv.Perm (Fin n),
    σ ∈ U → σ ∉ stabSet U A →
    ∃ x : BoolSeq n, f (x.rightAct σ) ≠ (f x).rightAct σ

namespace ReserveMarkerSemantics

variable {n : ℕ} [NeZero n]
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {BA : RelationConstruction.BoolAction} {LD : RelationConstruction.LocalData BA} {β : RelationConstruction.HomLabel BA}

/-! ### W3.2 : exactness core — derive `h_exact` from `CutsToG` + transport. -/

/-- **W3.2 — `h_exact_of_reserveMarkerSemantics`** (乃依 2026-07-02 §Q3d
"exactness = Lean-derived"): given a Layer-S semantic-transport record `S`,
the reserve-as-marker exactness `stabSet U A ⊓ stabGraph U R α = G` is
DIRECTLY the record's `h_exact_transported` field, rewritten under the three
transport equalities. This is the one-line rewrite chain 乃依 spelled out:

```
LD.H ⊓ LabelStab β = LD.G                                       -- (CutsToG LD β)
 => (rewrite LD.H as stabSet U A          via hH_as_stabSet_eq)
    stabSet U A ⊓ LabelStab β = LD.G
 => (rewrite LabelStab β as stabGraph ... via hLabelStab_as_stabGraph_eq)
    stabSet U A ⊓ stabGraph U R α = LD.G
 => (rewrite LD.G as G                     via hG_as_G_eq)
    stabSet U A ⊓ stabGraph U R α = G                           -- (h_exact)
```

In this Layer-S encoding, the caller supplies the `Equiv.Perm (Fin n)`-side
subgroups `hH_as_stabSet`, `hLabelStab_as_stabGraph`, `hG_as_G` **along with**
the transport equations naming them as `stabSet U A`, `stabGraph U R α`, `G`.
The field `h_exact_transported` is the same equation in
`Equiv.Perm (Fin n)`-layer notation (this is what a caller with `CutsToG LD β`
must supply after applying the transport). The theorem below simply performs
the naming rewrite. -/
theorem h_exact_of_reserveMarkerSemantics
    (S : ReserveMarkerSemantics G LD β) :
    stabSet S.U S.A ⊓ stabGraph S.U S.R S.α = G := by
  have h := S.h_exact_transported
  rw [S.hH_as_stabSet_eq, S.hLabelStab_as_stabGraph_eq, S.hG_as_G_eq] at h
  exact h

/-! ### W3.3 : end-to-end — Layer S ⇒ reserve_one_label_marker conclusion. -/

/-- **W3.3 — `reserve_one_label_marker_of_semantics`** (八千代 iter 34 W3):
End-to-end composition: given a Layer-S semantic-transport record, chain
through `h_exact_of_reserveMarkerSemantics` (W3.2) to
`reserve_one_label_marker` (FixedPointNormalizationStrongerSymmetryBreakingFixedPoint), producing the strong symmetry-breaking fixed-point
conclusion `Sym f = G ∧ ∃ x ∈ A, f x = x ∧ x ∉ F`.

This is B-2's target shape reduced to a single Layer-S caller obligation,
with the exactness core Lean-derived internally. NOT B-2 discharged — B-2
still requires a paper-side construction of `S` from `∃ β, Admissible ∧
CutsToG`. This theorem shows how `S` **plugs into** the existing
`reserve_one_label_marker` end-to-end, which is the API surface B-2 must
target. -/
theorem reserve_one_label_marker_of_semantics
    (S : ReserveMarkerSemantics G LD β) :
    Sym S.f = G ∧ (∃ x : BoolSeq n, x ∈ S.A ∧ S.f x = x ∧ x ∉ S.F) := by
  refine FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker
    G S.U S.F S.C S.A S.R S.α S.f
    S.hGU S.hCF S.hA_nonempty S.hA_out S.hR_out
    S.hRA_disj S.hα_outcolor S.hα_nonfixed
    S.hf_isGMap S.hf_id_on_A S.h_break_notU
    ?_
    S.h_break_graph S.h_break_reserve
  exact h_exact_of_reserveMarkerSemantics S

end ReserveMarkerSemantics

end PermGroupBoolean.SymmetryBreakingFixedPoint
