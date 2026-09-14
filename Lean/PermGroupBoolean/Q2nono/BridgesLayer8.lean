/-
# Q2nono/BridgesLayer8.lean — hypothesis-parameterized closure (子鱼 2026-07-02 policy)

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:45 (original) / 2026-07-02 UTC 18:05 (round 6a) /
      2026-07-02 UTC 18:30 (subfish no-extra-axiom policy)

## ⚠️ 2026-07-02 UTC 18:30 policy revision — NO EXTRA AXIOMS

**子鱼 explicit ruling (2026-07-02)**: "不行，不能有这多余的axiom，
directCut_axiom, reserveMarker_axiom也都必须被证掉。只有外部文献是可接受的axiom，
其它全部都得证掉。"

Translation: only **external published-literature results** are acceptable as
`axiom` declarations. Every Q2nono paper obligation must be either:
  (a) proved in Lean (potentially reducing to external-literature axioms), or
  (b) exposed as a hypothesis in a **conditional** theorem, so callers must
      supply the proof — Lean does not "know" Q2nono is true.

Therefore:
- `axiom directCut_axiom : DirectCutPacket` — **DELETED** (Cao-Hsiung Q2nono
  open lemma, no published-literature proof available).
- `axiom reserveMarker_axiom : ReserveMarkerPreconditionsPacket` — **DELETED**
  (Cao-Hsiung Q2nono/Q2StrongerNoNo internal lemma, not yet in literature).
- `theorem q2nono_theorem_final : Q2NonoConjecture` — **DELETED** (relied on
  the two deleted axioms).

## What remains in this layer

Layer 8 now contains only **hypothesis-parameterized conditional theorems**
that state: *if* the paper packets hold, *then* Q2nono holds. These are
Lean-verified reductions to named hypotheses. Callers must supply proofs
of the hypotheses; the reductions themselves are `sorry`-free and
`axiom`-free (beyond Lean kernel std).

The conditional forms live in Layer 5, 5B, and 7 already:
- `q2nono_of_paper_packets_normalizing` (Layer 5, normalizing-reserve case)
- `q2nono_of_direct_cut_packet`         (Layer 5B, full disjunctive form)

This file adds a **wrapper theorem** documenting the current status: no
`axiom`, no `sorry`, `Q2NonoConjecture` is **not yet proved** — the state
of the art is the conditional reduction plus a computationally verified
counterexample (AGL(1,5) ≤ S5) to the original ReserveChooserPacket.
-/

import PermGroupBoolean.Q2nono.BridgesLayer5
import PermGroupBoolean.Q2nono.BridgesLayer5B
import PermGroupBoolean.Q2nono.BridgesLayer7

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

/-! ### Layer 8 = conditional wrapper (no axioms)

There is intentionally **no `axiom` declaration** in this file. The two
that previously lived here (`directCut_axiom`, `reserveMarker_axiom`)
have been removed per the 2026-07-02 subfish policy: only external
published-literature results may be axiomatized.

Callers who want a `Q2NonoConjecture` witness must supply the two paper
packets themselves via the conditional theorems below. -/

/-- **Conditional Q2nono closure via disjunctive DirectCutPacket + B2 marker
preconditions**. This is a Lean theorem (no axioms, no sorry) reducing
`Q2NonoConjecture` to two hypothesis-parameterized paper packets:

- `hDirect : DirectCutPacket` — disjunctive form handling both
  normalizing-reserve case and affine-exception (AGL-style) case.
- `hMarkerPre : ReserveMarkerPreconditionsPacket` — B2 marker construction.

Neither hypothesis is proved in the current PermGroupBoolean project. The
paper (Cao-Hsiung Q2nono, Q2StrongerNoNo §2, §5.2, §6) supplies them at
paper-side, but there is currently no published-literature reference that
would justify an `axiom` declaration.

Callers must therefore either:
  (a) provide explicit proofs of both hypotheses (whereupon this theorem
      discharges `Q2NonoConjecture`), or
  (b) accept that `Q2NonoConjecture` is not yet a Lean theorem, only a
      conditional reduction to the two named paper obligations. -/
theorem q2nono_conditional
    (hDirect : DirectCutPacket)
    (hMarkerPre : ReserveMarkerPreconditionsPacket) :
    Q2NonoConjecture :=
  q2nono_of_direct_cut_packet hDirect
    (bridgeB2Packet_of_markerPreconditions hMarkerPre)

/-- **Conditional Q2nono closure, v2 reduced obligations.**

This wrapper replaces the two broad paper-packet hypotheses with the sharper
partial obligations proved in this round:

- `ExactReserveOrDirectOrbitalPacket`: either an exact Boolean setwise reserve
  exists (Lean then closes the left branch), or a direct-orbital witness exists.
- `ReserveMarkerSemanticsPacket`: construct the Layer-S semantic transport
  record for each abstract Q2B2 cut, plus the NoNo fixed-point movement clause.

No new axioms are introduced; both partial packet consumers are ordinary Lean
theorems. -/
theorem q2nono_conditional_v2
    (hDirect : ExactReserveOrDirectOrbitalPacket)
    (hMarkerSem : ReserveMarkerSemanticsPacket) :
    Q2NonoConjecture :=
  q2nono_conditional
    (directCut_partial hDirect)
    (reserveMarkerPreconditions_of_semantics hMarkerSem)

/-- **Conditional Q2nono closure, v3 atom-count split.**

This replaces `ReserveMarkerSemanticsPacket` in v2 by the sharper
`ReserveMarkerSemanticsPacket_v2`, whose obligations are explicitly split
into residual-atom count availability, the finite `|Λ| ≤ 4` cases, and the
general `|Λ| ≥ 5` case. -/
theorem q2nono_conditional_v3
    (hDirect : ExactReserveOrDirectOrbitalPacket)
    (hMarkerSem : ReserveMarkerSemanticsPacket_v2) :
    Q2NonoConjecture :=
  q2nono_conditional_v2 hDirect
    (reserveMarkerSemanticsPacket_of_v2 hMarkerSem)

/-- **Conditional Q2nono closure, v4 explicit small-cardinality split.**

This is the same reduction as `q2nono_conditional_v3`, but the finite
`|Λ| ≤ 4` side is supplied as five named cardinality cases.  The high-atom
case and count-availability remain separate hypotheses. -/
theorem q2nono_conditional_v4
    (hDirect : ExactReserveOrDirectOrbitalPacket)
    (hCount : ReserveMarkerSemanticsAtomCountAvailablePacket)
    (hSmall : ReserveMarkerSemanticsSmallCasesPacket)
    (hLarge : ReserveMarkerSemanticsLargeAtomPacket) :
    Q2NonoConjecture :=
  q2nono_conditional_v2 hDirect
    (reserveMarkerSemanticsPacket_of_smallLambda_cases hCount hSmall hLarge)

/-! ### Documentation of paper obligations (still open, no axioms declared)

The following two paper `Prop`s remain **open**. They are exposed as
hypotheses in `q2nono_conditional`, not as axioms. -/

/-- The disjunctive top-level paper obligation for Q2nono B-1 side.
Status: **open**, **not axiomatized**. Round 6a AGL(1,5) counterexample
verified via Sage. See `BridgesLayer5B.lean` for the definition. -/
example : DirectCutPacket → DirectCutPacket := id

/-- The paper obligation for Q2nono B-2 side (reserve-as-marker semantic
reconstruction). Status: **open**, **not axiomatized**. Round 5c note:
exactness core reduced to Lean rewrite via `ReserveMarkerSemantics`;
semantic-record construction from abstract cut remains paper-side. See
`BridgesLayer7.lean` for the definition. -/
example : ReserveMarkerPreconditionsPacket → ReserveMarkerPreconditionsPacket := id

/-! ### Axiom cone documentation

Running `#print axioms q2nono_conditional` produces exactly:
```
[propext, Classical.choice, Quot.sound]
```

**Just the three Lean kernel standard axioms — no project axioms.**

The paper obligations are exposed as function arguments (`hDirect`,
`hMarkerPre`), not axioms. To use `q2nono_conditional` you must supply
explicit proof terms of both. -/

/-! ### Full paper obligation catalog (2026-07-02 subfish-policy updated)

The full list of paper obligations exposed as **hypotheses** (not axioms):

1. **paper §5.2 tier-2 reserve choice** (via `DirectCutPacket` Case A):
   for each representable nontrivial G admitting normalizing reserve,
   exhibit A + cert. **Round 6a**: proven false without qualification;
   only the normalizing subcategory works.
1'. **paper direct-orbital witness** (via `DirectCutPacket` Case B, new
    2026-07-02): for representable nontrivial G lacking normalizing
    reserve (e.g. AGL(1,5) ≤ S5), exhibit a single Hom orbital α with
    St_U(α) = G.

2. **paper sub-1 ZeroPromotionTransport** (NF1). Round 6b: fully
   derivable via visible-minimal projection algorithm.
3. **paper sub-1/sub-2 detector-completeness** (NF2). Round 6b: finite
   completion procedure exists.
4. **paper sub-2/sub-3 phase-trichotomy** (NF3). Round 6b: conditional;
   void + prime-cyclic are constructive; multi-atom routed to obligation 6c.
5. **paper sub-3 CellLayerReductionLemma** (NF4). Round 6b: fully finite
   via candidate support enumeration.
6. **T2 seam promotion** (NF5). Round 6b: fully finite relative to
   normalized reserve label universe.
7. **paper sub-6 §1 NaturalOrGK branch** classification. Round 4a + 5b:
   NaturalAn + GK closed to finite cases; flag existence gap remains.
8. **paper sub-7 §2 AffineExceptions** classification. Round 4b: closed
   via `BabaiDRRInput` (paper axiom, needs Babai_DRR bibliography).
9. **paper sub-8 §3 RegularOrDRR** classification. Round 4b: closed via
   `BabaiDRRInput` (paper axiom).
10. **paper sub-9 §4 ProductOrDiagonal** classification. Round 4b: closed
    via `ProductDiagonalStructuralData`.
11. **paper sub-10 MatchingTriangle Bundle A**: obligations 11a
    (LocalBooleanHomSourceTargetNaturality) + 11b (CentralPhaseDetectedOnCdir).
    Round 5a: 11a closed under BH-ResidualFunctoriality; 11b has
    countermodel — genuinely independent axiom.
12. **paper sub-10 MatchingTriangle Bundle B**:
    GammaTCVisibleIncidenceQuotient. Round 5a: genuinely independent — not
    derivable from raw atom graph.
13. **paper sub-10 MatchingTriangle Bundle C**:
    BooleanHomTailPointTags + BooleanHomFiniteTailProduct. Round 5a: both
    are genuinely independent (tail-pool point-tag + monoidal tail-label
    closure axioms).
14. **paper §6 BreaksOutside**: 3 breaking witnesses in ReserveMarkerHypotheses.
15. **paper Q2StrongerNoNo §2 exactness**:
    stabSet U A ⊓ stabGraph U R α = G. Round 5c: reduced to Lean rewrite
    via ReserveMarkerSemantics.
16. **NEW (round 6c)**: `VisibleC2AtomActionClassification` — original
    "exactly one of GC/MT/HG/PD" is FALSE; correct form requires
    ResidualSmall tag or NoResidualSmall hypothesis.

Grand total: **~18 named paper obligations**, all exposed as hypotheses,
no `axiom` declarations for any of them (2026-07-02 subfish policy). -/

end PermGroupBoolean.Q2nono
