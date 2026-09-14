/-
# RelationConstruction.A48_TriangleTransportV4Wiring — physical main-chain wiring (八千代 build)

## Purpose

A47 proved the *existence* reduction `V4MatchingBlockData → MultiAtomTier2GraphCellWitness`
(black-box eliminated to named V4-block primitives + Lean-derived cut).  But A41's
main-chain field `PairShadowTriangleTransport.theoremC_cut` was still an *independent*
carried witness — the A47 constructor was proved in *parallel* and never fed into the
main transport.  子鱼 asked whether the two are "completely connected".

This file supplies the missing PHYSICAL wiring, additively (A41 and A47 both untouched):

- `PairShadowTriangleTransport.ofV4Block` — build a full main-chain transport whose
  load-bearing `theoremC_cut` field is `A47`'s DERIVED `toWitness`, not a carried
  black box.  Every other transport field (obstruction / k3Iso / dictionary / kernel)
  is passed through unchanged.
- `ofV4Block_cutsToG` — the main-chain end-to-end cut (`triangle_exception_cutsToG`)
  for such a transport is now Lean-derived from the named V4-block primitives.

After this file, the answer to "is `theoremC_cut` connected to A47?" is: YES — there
is a constructor exhibiting the main transport with its cut field supplied by A47's
Lean derivation.  The original carried-field constructor is retained for the general
`[△ paper primitive]` case, so nothing downstream (A42/A43/A44) breaks.

## Ledger seam

Wiring-only. Introduces NO new primitive: `ofV4Block` consumes exactly the A47
`V4MatchingBlockData` named fields plus the A41 non-cut transport fields.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]` for every declaration.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A41_PairShadowTriangleTransport
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A47_V4MatchingBlockWitness

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SimpleGraph

variable {BA : BoolAction} {LD : LocalData BA}
variable {V : Type} [Fintype V] [DecidableEq V]
variable {Λ : SimpleGraph V} [DecidableRel Λ.Adj]

/-! ### A48.1 : build the main-chain transport with an A47-derived cut. -/

/-- **A48.1 — `PairShadowTriangleTransport.ofV4Block`**: assemble a full A41 K3
transport whose load-bearing `theoremC_cut` is supplied by A47's DERIVED
`V4MatchingBlockData.toWitness` (named V4-block primitives → Lean-derived cut), rather
than a parallel carried black box.  All non-cut transport fields are passed through.

This is the physical connection A47 was missing: the derived witness now actually
inhabits the main-chain field. -/
noncomputable def PairShadowTriangleTransport.ofV4Block
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (edges_to_matchings : K3MatchingDictionary)
    (kernel_is_V4 : S4V4.V4.card = 4)
    (block : V4MatchingBlockData LD) :
    PairShadowTriangleTransport LD Λ where
  obstruction := obstruction
  k3Iso := k3Iso
  edges_to_matchings := edges_to_matchings
  kernel_is_V4 := kernel_is_V4
  theoremC_cut := block.toWitness

/-! ### A48.2 : the main-chain cut is now Lean-derived from named primitives. -/

/-- **A48.2 — `ofV4Block_cutsToG`**: for a transport assembled via `ofV4Block`, the
A41 main-chain end-to-end cut existential (`triangle_exception_cutsToG`) holds — and its
`theoremC_cut` field is the A47 Lean-derived witness, so the cut traces back to the
named V4-block subgroup identities (`Hblock_eq`, `labelStab_eq`, `theoremC_inter`), NOT
to a carried black box.  This is the fully-connected statement 子鱼 asked for. -/
theorem ofV4Block_cutsToG
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (edges_to_matchings : K3MatchingDictionary)
    (kernel_is_V4 : S4V4.V4.card = 4)
    (block : V4MatchingBlockData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  triangle_exception_cutsToG
    (PairShadowTriangleTransport.ofV4Block obstruction k3Iso edges_to_matchings
      kernel_is_V4 block)

/-- **A48.2 — `ofV4Block_theoremC_cut_eq`**: witnesses definitionally that the assembled
transport's load-bearing field IS the A47 derived witness (not a carried field). -/
theorem ofV4Block_theoremC_cut_eq
    (obstruction : PairShadowObstructionData LD V Λ)
    (k3Iso : Λ ≃g triangleGraph)
    (edges_to_matchings : K3MatchingDictionary)
    (kernel_is_V4 : S4V4.V4.card = 4)
    (block : V4MatchingBlockData LD) :
    (PairShadowTriangleTransport.ofV4Block obstruction k3Iso edges_to_matchings
      kernel_is_V4 block).theoremC_cut = block.toWitness :=
  rfl

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
