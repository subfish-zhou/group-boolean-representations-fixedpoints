/-
# SymmetryBreakingFixedPoint/BridgesLayer3.lean — LocalFactorNormalForm packet

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:30
Trigger: 子鱼 "3 并行 codex, 你慢慢做" — during round 3 codex workers running,
continue Layer 3 / 4 Lean skeleton.

## Goal

Layer 3 of the 4-layer BridgeB1Packet Lean-ization: for a natural LocalData
`naturalLocalData G A cert`, produce a `LocalFactorNormalForm` witness.

Since NF1..NF5 are individually paper obligations (each derived from noi
sub-1/2/3 packets), Layer 3 exposes each as a separate `Prop`-typed hypothesis
and closes the LocalFactorNormalForm structure by consuming those 5 packets.

## Reduction path (updated)

```
BridgeB1Packet
  = ∀ representable nontrivial G, ∃ (BA, LD), NormalForm ∧ 5-Way

Layer 1: naturalBoolAction                              ← DONE
Layer 2: naturalLocalData + ReserveNormCert             ← DONE
Layer 3 (this): NF1..NF5 → LocalFactorNormalForm       ← DONE (5-packet)
Layer 4: 5-way classification packet                    ← next
```

Each NF_i packet corresponds to a paper obligation:

- NF1_atom_minimal: paper sub-1 (ZeroPromotionTransport)
- NF2_detector_complete: paper sub-1 or sub-2 detector-completeness
- NF3_phase_trichotomy: paper sub-2 or sub-3 phase-trichotomy
- NF4_product_factors_separated: paper sub-3 (CellLayerReductionLemma)
- NF5_no_phase_regular_marker: 八千代 + noi 2026-06-30 T2 seam promotion
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer1
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer2

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open RelationConstruction (BoolAction LocalData BSet LocalFactorNormalForm
           NF1_atom_minimal NF2_detector_complete NF3_phase_trichotomy
           NF4_product_factors_separated NF5_no_phase_regular_marker)

/-! ### Layer 3: LocalFactorNormalForm packet

Each NFi corresponds to a paper obligation. Rather than assemble the packet
inside a single opaque `sorry`, we expose each NFi as a separate
`Prop`-typed hypothesis and consume them one at a time.
-/

/-- Layer 3 aggregation type: the 5-tuple of NF1..NF5 packets. -/
structure LocalFactorNormalFormPacket (n : ℕ) [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A) : Prop where
  nf1 : NF1_atom_minimal (naturalLocalData G A cert)
  nf2 : NF2_detector_complete (naturalLocalData G A cert)
  nf3 : NF3_phase_trichotomy (naturalLocalData G A cert)
  nf4 : NF4_product_factors_separated (naturalLocalData G A cert)
  nf5 : NF5_no_phase_regular_marker (naturalLocalData G A cert)

/-- **Layer 3**: assemble `LocalFactorNormalForm` from the 5-packet. -/
theorem naturalLocalFactorNormalForm {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A)
    (packet : LocalFactorNormalFormPacket n G A cert) :
    LocalFactorNormalForm (naturalLocalData G A cert) where
  NF1 := packet.nf1
  NF2 := packet.nf2
  NF3 := packet.nf3
  NF4 := packet.nf4
  NF5 := packet.nf5

end PermGroupBoolean.SymmetryBreakingFixedPoint
