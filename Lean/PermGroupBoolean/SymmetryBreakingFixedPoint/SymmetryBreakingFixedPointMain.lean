/-
# SymmetryBreakingFixedPoint — main theorem shell (STATUS: [✗ OPEN])

Author: 八千代 (Yachiyo)
Date: 2026-07-02
Trigger: 子鱼 2026-07-02 repo cleanup — record the SymmetryBreakingFixedPoint top theorem shape
explicitly with a `sorry` body, so future work has a named target and the paper
proof gaps are visible in the codebase.

## Status ledger (as of 2026-07-02)

`symmetryBreakingFixedPoint_theorem : UniversalSymmetryBreakingFixedPointRepresentability` is **NOT proved**. It depends on the
following blockers:

### Paper-side gaps

1. **Global reserve-cover1 lemma** [✗ paper OPEN]
   `∀ nontrivial G with K(G)=G, ∃ reserve orbit A + Hom label α such that
    St_U(A) ⊓ ⋂ St_U(α_i) = G.` noi 2026-06-28 has S₄/S₅/S₆ full scan showing
   0 counterexamples, but no general proof.

   **2026-07-02 乃依 Q1 update**: general proof entry point still missing;
   short-term policy is **NOT to axiomatize** and NOT to add a 19th Cert.
   When it eventually goes external, the intended name is
   `Cert.reserve_cover1_exactness_of_kernel_eq_top`, expressed as an
   *existence* witness — see 乃依 §Q1a. SUCCESS0/SUCCESS1 should NOT be
   preserved as `Or` at the Lean theorem surface (乃依 §Q1b): consumers only
   need the packaged existence witness, not the 0/1-marker case split.

2. **TheoremB' Type II Lemma B5** [✗ paper OPEN]
   Kernel-penalty descent: when M/G ≅ C₂ is central in H/G ≅ C₂ × S₃, produce a
   colored label β with M ⊓ L(β) = G. noi's next paper target.

   **2026-07-02 乃依 FixedPointNormalization update**: currently no complete proof artifact; ETA
   is "48h first real proof draft OR precise failure report" (乃依 §FixedPointNormalizationb),
   not a completion promise. 乃依 §FixedPointNormalizationc: B5 affects the MatchingTriangle /
   Type II dispatcher local branch, not the full SymmetryBreakingFixedPoint top proof — Lean can
   proceed with Type I / non-B5 branches while B5 remains open.

### Two-leg architecture (乃依 2026-07-02 §Q1c 方案 A)

The SymmetryBreakingFixedPoint top statement is intentionally full `∀`-form (no `K(G)=G`
hypothesis on the theorem) per 乃依 §Q1c 方案 A. The proof architecture
however must split explicitly:

```
Leg 1: K(G)=G      → reserve-cover1 / stronger-symmetry-breaking fixed-point route (SymmetryBreakingFixedPoint B2 subtree)
Leg 2: K(G)≠G      → fixedPointFree leg (existing FixedPointNormalization dichotomy fixedPointFree-side)
```

Currently Lean has:

- Leg 1 wiring: `SymmetryBreakingFixedPoint.RelationConstruction` subtree A01-A95 (fully wired at the abstract
  interface level, per this file's RelationConstruction branch status table).
- Leg 2 wiring: **NOT YET IMPLEMENTED** — SymmetryBreakingFixedPoint proof shell below `sorry`s
  the whole statement, so no leg-2 delegation path exists yet. When B-1/B-2
  bridges land and Leg 1 proof body is filled in, the case split on
  `K(G)=G` vs `K(G)≠G` must be added, with the `K(G)≠G` branch delegating to
  the existing `FixedPointNormalization` dichotomy fixedPointFree-side.

**Do NOT** add a `K(G)=G` hypothesis to `SymmetryBreakingFixedPoint_theorem` — the statement stays
full `∀`-form and the case split is internal to the proof. 乃依 §Q1c: if the
proof body ever only formalizes the `K(G)=G` leg, the statement must be
renamed to reflect that (方案 B), not the theorem quietly weakened.

### Lean-side bridges (both OPEN)

3. **Representable G → LocalData BA** bridging [✗ Lean bridge]
   Downshift from the group-level `Representable G` hypothesis to the abstract
   `LocalData BA + LocalFactorNormalForm LD + Classif5Way LD` setup that the
   `SymmetryBreakingFixedPoint.RelationConstruction` chain (A01-A95) consumes. Needs Boolean-action encoding of
   `G`'s natural boolean-cube action and reduction to first-faithful layer.

   **2026-07-02 乃依 Q3 update**: the Lean-facing surface should be
   `Representable G → ∃ (BA, LD, reserveData), ...` (existence, NOT canonical
   `LD_of_G` — 乃依 §Q3a). NF1-NF5 obligation classification (乃依 §Q3b) is
   captured in `PermGroupBoolean.SymmetryBreakingFixedPoint.B1ObligationTable`. Bridge B-1
   skeleton lives in `PermGroupBoolean.SymmetryBreakingFixedPoint.Bridges`.

4. **`∃ β, CutsToG LD β → SymmetryBreakingFixedPointRepresentable G`** [✗ Lean bridge]
   Upshift from the abstract tier-1 cut existential (RelationConstruction conclusion) back to
   group-level `SymmetryBreakingFixedPointRepresentable G`. The construction is essentially the
   reverse-application of `SymmetryBreakingFixedPoint.FixedPointNormalizationStrongerSymmetryBreakingFixedPoint.reserve_one_label_marker`,
   packaging `β`'s cutting label as the reserve-as-marker witness.

   **2026-07-02 乃依 Q3 update**: exactness core (`h_exact` from
   `reserve_one_label_marker`) is the SAME statement as `CutsToG LD β` up to
   notation transport (乃依 §Q3d). Layer S semantic-transport bridge is now
   available in `PermGroupBoolean.SymmetryBreakingFixedPoint.B2Semantics`:
   `ReserveMarkerSemantics` (caller-supplied bridge record) +
   `h_exact_of_reserveMarkerSemantics` (Lean-derived exactness core) +
   `reserve_one_label_marker_of_semantics` (end-to-end chain). The remaining
   B-2 gap is **construction of `S : ReserveMarkerSemantics` from
   `∃ β, CutsToG LD β`**, which needs paper-side reserve-as-marker
   reconstruction. Bridge B-2 skeleton still lives in
   `PermGroupBoolean.SymmetryBreakingFixedPoint.Bridges`.

### RelationConstruction branch status (SymmetryBreakingFixedPoint.RelationConstruction subtree — 95 A-series files)

`SymmetryBreakingFixedPoint.RelationConstruction.T16` (`B2_reserveCover1_of_localNormalForm` in `Integration.lean`)
gives a 5-way dispatcher `Classif5Way LD → ∃ β, CutsToG LD β`. Each of the 5
branches has:

| Branch | Lean interface | Lean witness content | Paper status |
|---|---|---|---|
| NaturalOrGK | [✓ A06] | [✓ A17/A23 standard cone] | [△ GK external axioms `Cert.GK_*`] |
| AffineExceptions | [✓ A06] | [✓ `Cert.affineA6/A7_exactSubset` axioms] | [△ citation for A6/A7 orbit closure] |
| RegularOrDRR | [✓ A06] | [✓ 4 Cert axioms, 1 pending `C2_4`] | [△ Babai DRR] |
| ProductOrDiagonal | [✓ A06] | [✓ under (PCut)+(FreePair)+(Norm)] | [✓ under 3 hypotheses] |
| MatchingTriangle | [✓ A06] | [✓ A41-A95 producer chain, 40+ files] | [△ hypergraph sub-10.1 CellDerivative seam] |

So RelationConstruction in this subtree is fully **wired** at the abstract-interface level.
The remaining gaps are the two Lean bridges (3) and (4) above.

## What this file provides

- `symmetryBreakingFixedPoint_theorem : UniversalSymmetryBreakingFixedPointRepresentability := by sorry` — the backward-compatible
  named target. The active no-axiom reductions are the conditional theorems
  in `BridgesLayer8.lean` and `BridgeB_Reduction.lean`.

Together with the two unconditional B-1/B-2 shells in `Bridges.lean`, this is
one of the three real proof-body sorries in `PermGroupBoolean`. All three are
intentional open markers for paper-level obligations; no FixedPointFree file has a
`sorry`.

The `sorry` here is intentional and documented; it is the honest ledger of
the paper's current stronger-conjecture status, not a broken proof attempt.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.Statement

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

/- Historical unproved top shell isolated in Archive/Legacy. -/

end PermGroupBoolean.SymmetryBreakingFixedPoint
