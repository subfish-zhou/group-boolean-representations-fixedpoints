/-
# SymmetryBreakingFixedPoint/BridgesLayer4.lean — 5-way classification packet

Author: 八千代 (Yachiyo)
Date: 2026-07-02 UTC 17:35
Trigger: Layer 3 done, continue to Layer 4.

## Goal

Layer 4 of the 4-layer BridgeB1Packet Lean-ization: for a natural LocalData
`naturalLocalData G A cert`, supply the 5-way classification disjunction

```
LocalFactor_NaturalOrGK ∨
LocalFactor_AffineExceptions ∨
LocalFactor_RegularOrDRR ∨
LocalFactor_ProductOrDiagonal ∨
LocalFactor_MatchingTriangle
```

Since this disjunction is the substantive **paper theorem** (sub-6 §1-§5 in
Cao-Hsiung's FixedPointNormalization paper: complete 5-way classification of local Boolean-Hom
factors), Layer 4 exposes it as a `Prop`-typed packet.

## Reduction path (final)

```
BridgeB1Packet
  = ∀ representable nontrivial G, ∃ (BA, LD), NormalForm ∧ 5-Way

Layer 1: naturalBoolAction                              ← DONE
Layer 2: naturalLocalData + ReserveNormCert             ← DONE
Layer 3: LocalFactorNormalFormPacket (5 NFi)           ← DONE
Layer 4 (this): Classification5WayPacket               ← DONE (single Prop)
```

After all four layers land, `BridgeB1Packet` follows from:

```
∀ G nontrivial representable, ∃ A + ReserveNormCert +
                                LocalFactorNormalFormPacket +
                                Classification5WayPacket,
  such that the LocalData produced satisfies both NF and 5-Way.
```

The residual paper obligations are exactly:
- **paper §5.2**: choice of reserve `A` from group-theoretic representation data
- **paper sub-1/2/3**: NF1..NF5 proofs (5 NFi packets)
- **paper sub-6/10.1**: 5-way classification (1 packet)

Total: 7 named paper packets + 1 reserve-choice obligation.
-/

import PermGroupBoolean.Core
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A06_LocalFactor
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer1
import PermGroupBoolean.SymmetryBreakingFixedPoint.BridgesLayer2

open PermGroupBoolean

namespace PermGroupBoolean.SymmetryBreakingFixedPoint

open RelationConstruction (BoolAction LocalData BSet
           LocalFactor_NaturalOrGK LocalFactor_AffineExceptions
           LocalFactor_RegularOrDRR LocalFactor_ProductOrDiagonal
           LocalFactor_MatchingTriangle)

/-! ### Layer 4: 5-way classification packet -/

/-- Layer 4 packet: the 5-way classification disjunction for
`naturalLocalData G A cert`. This is the paper's substantive classification
theorem (Cao-Hsiung sub-6 §1-§5) packaged as a single `Prop`. -/
def Classification5WayPacket (n : ℕ) [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A) : Prop :=
  LocalFactor_NaturalOrGK (naturalLocalData G A cert) ∨
  LocalFactor_AffineExceptions (naturalLocalData G A cert) ∨
  LocalFactor_RegularOrDRR (naturalLocalData G A cert) ∨
  LocalFactor_ProductOrDiagonal (naturalLocalData G A cert) ∨
  LocalFactor_MatchingTriangle (naturalLocalData G A cert)

/-- **Layer 4**: expose the 5-way classification packet via a trivial
identity theorem (the packet IS the disjunction). -/
theorem naturalClassification5Way {n : ℕ} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n)))
    (A : BSet (naturalBoolAction n))
    (cert : ReserveNormalizationCertificate n G A)
    (packet : Classification5WayPacket n G A cert) :
    LocalFactor_NaturalOrGK (naturalLocalData G A cert) ∨
    LocalFactor_AffineExceptions (naturalLocalData G A cert) ∨
    LocalFactor_RegularOrDRR (naturalLocalData G A cert) ∨
    LocalFactor_ProductOrDiagonal (naturalLocalData G A cert) ∨
    LocalFactor_MatchingTriangle (naturalLocalData G A cert) :=
  packet

end PermGroupBoolean.SymmetryBreakingFixedPoint
