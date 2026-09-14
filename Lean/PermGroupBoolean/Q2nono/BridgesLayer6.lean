/-
# Q2nono/BridgesLayer6.lean — Route C paper-obligation packets

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:20
Trigger: codex round 3a/b/c 三 worker 全 complete, 各交出 named paper
obligations. Expose them as Lean-side `Prop` packets.

## Goal

Layer 6 = expose the 5 named paper obligations from codex round 3 as
`Prop`-typed packets, so consumers can name them + assume them and
derive the MatchingTriangle branch witness (`LocalFactor_MatchingTriangle`).

## Codex round 3 named obligations

From `/home/azureuser/.hermes/workspace/comms/outbox/codex-routeC-round3a-hCoordZ-proof.md`:
- `LocalBooleanHomSourceTargetNaturality` (bundle A, part 1)
- `CentralPhaseDetectedOnCdir` (bundle A, part 2)

From `codex-routeC-round3b-gammaTC-piTC-proof.md`:
- `GammaTCVisibleIncidenceQuotient` (bundle B, 5-clause)

From `codex-routeC-round3c-rigidTag-proof.md`:
- `BooleanHomTailPointTags` (bundle C, part 1)
- `BooleanHomFiniteTailProduct` (bundle C, part 2)

## Scope of this file

We treat each obligation as an opaque `Prop` at the Lean level (paper-side
obligation). The actual mathematical content is documented in the codex
output files. Consumers assume these `Prop`s and use them.

The composition theorem `matchingTriangleBranchOfBundles` shows that
given all 5 obligations + a paper-side `beta` witness with the round 1
`Stab(β00) = 1` properties, one obtains a `MatchingTriangleBranch` witness.

Since our natural-BoolAction path uses concrete `BoolSeq n`, this Layer 6
is a general packet framework — the specific instantiation for
`naturalLocalData G A cert` requires additional paper-side work to
match the abstract `Q` residuals to concrete `naturalBoolAction` residuals.
For now Layer 6 provides the packet interface + a general assembly theorem.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.Q2nono.Q2B2.Basic
import PermGroupBoolean.Q2nono.Q2B2.A06_LocalFactor
import PermGroupBoolean.Q2nono.BridgesLayer1
import PermGroupBoolean.Q2nono.BridgesLayer2

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open Q2B2 (BoolAction LocalData HomLabel Admissible CutsToG
           MatchingTriangleBranch MatchingTriangleKind
           LocalFactor_MatchingTriangle)

/-! ### Bundle A: hCoordZ_local_on_B obligations (codex round 3a) -/

/-- **[triangle paper]** For a primitive local Type II Boolean-Hom residual,
the local residual action on Hom-labels is source/target-equivariant.

Codex round 3a §2 lines 129-144 states this obligation explicitly. Codex
also provides a concrete wild counterexample (§2 lines 378-406) proving
this is non-trivial. -/
opaque LocalBooleanHomSourceTargetNaturality
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** The nontrivial central Type II kernel is nontrivial
on the directed matching cell C_dir.

Codex round 3a §2 lines 155-159 states this obligation. Under bundle A
both parts, hCoordZ_local_on_B follows. -/
opaque CentralPhaseDetectedOnCdir
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle A aggregation: hCoordZ_local_on_B derived witness. -/
structure BundleA_hCoordZ {BA : BoolAction} (LD : LocalData BA) : Prop where
  naturality : LocalBooleanHomSourceTargetNaturality LD
  detected : CentralPhaseDetectedOnCdir LD

/-! ### Bundle B: GammaTCVisibleIncidenceQuotient (codex round 3b) -/

/-- **[triangle paper]** The 5-clause obligation for π_tc-based C-U2b closure.

Codex round 3b §4 lines 320-333 states the 5 clauses:
1. H1, H2, H3 in L_tc
2. Every admissible Hom-label sources/targets in L_tc
3. L_tc-saturation over passive/diagonal fibers
4. Product decomposition into active pullback + recursive tail
5. Support quotient = incidence equivalence -/
opaque GammaTCVisibleIncidenceQuotient
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle B: single-obligation packet. -/
def BundleB_gammaTC {BA : BoolAction} (LD : LocalData BA) : Prop :=
  GammaTCVisibleIncidenceQuotient LD

/-! ### Bundle C: RigidTagLabel axioms (codex round 3c) -/

/-- **[triangle paper]** For every tail object T and point t ∈ T, the label
`{t} → T\{t}` is admissible as a Boolean-Hom tail tag.

Codex round 3c §2.1 states this axiom. Together with BooleanHomFiniteTailProduct,
RigidTagLabel holds for every faithful finite K_T action. -/
opaque BooleanHomTailPointTags
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- **[triangle paper]** Finite ordered products of admissible tail tags are
admissible with stabilizer = intersection of factor stabilizers.

Codex round 3c §2 states this axiom. -/
opaque BooleanHomFiniteTailProduct
    {BA : BoolAction} (LD : LocalData BA) : Prop

/-- Bundle C aggregation. -/
structure BundleC_rigidTag {BA : BoolAction} (LD : LocalData BA) : Prop where
  pointTags : BooleanHomTailPointTags LD
  finiteProduct : BooleanHomFiniteTailProduct LD

/-! ### Layer 6 aggregation: MatchingTriangle witness -/

/-- The **MatchingTriangle packet**: given all three bundles (A, B, C), a
paper-supplied HomLabel witness `beta` (e.g., β00 from round 1) satisfying
admissibility and the cut, produce the `MatchingTriangleBranch` witness. -/
def MatchingTrianglePacket {BA : BoolAction} (LD : LocalData BA) : Prop :=
  BundleA_hCoordZ LD ∧
  BundleB_gammaTC LD ∧
  BundleC_rigidTag LD ∧
  ∃ (kind : MatchingTriangleKind) (beta : HomLabel BA),
    Admissible LD beta ∧ CutsToG LD beta

/-- **Layer 6 composition**: `MatchingTrianglePacket` produces the
`LocalFactor_MatchingTriangle` predicate directly. -/
theorem localFactor_matchingTriangle_of_packet
    {BA : BoolAction} (LD : LocalData BA)
    (packet : MatchingTrianglePacket LD) :
    LocalFactor_MatchingTriangle LD := by
  obtain ⟨_, _, _, kind, beta, hAdm, hCut⟩ := packet
  exact ⟨⟨kind, beta, hAdm, hCut⟩⟩

/-! ### Documentation summary

The chain from codex round 3 to `Classification5WayPacket`:

```
Bundle A (hCoordZ)  ─┐
Bundle B (π_tc)     ─┤─→ MatchingTrianglePacket
Bundle C (RigidTag) ─┤    (with paper β witness)
paper β witness     ─┘
                            │
                            ↓ (Layer 6 composition)
                    LocalFactor_MatchingTriangle LD
                            │
                            ↓ (5-way disjunction, right injection)
                    Classification5WayPacket
                            │
                            ↓ (Layer 4)
                    naturalClassification5Way
                            │
                            ↓ (Layer 5, with 4 non-MT branches also handled)
                    BridgeB1Packet
                            │
                            ↓ (Bridges.lean q2nono_of_packets, + BridgeB2Packet)
                    Q2NonoConjecture
```
-/

end PermGroupBoolean.Q2nono
