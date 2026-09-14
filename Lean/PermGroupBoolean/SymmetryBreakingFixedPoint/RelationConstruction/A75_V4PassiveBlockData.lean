/-
# RelationConstruction.A75_V4PassiveBlockData — caller-packed V4 active/passive block data

Iter 18 §3 (Noi CATCH 2026-07-01): compresses the `V4MatchingBlockData` caller seam.
The `V4MatchingBlockData` (A47) already gives a NAMED product-form surface with
three fields `Hblock`, `Lblock`, `Hblock_eq / labelStab_eq / theoremC_inter`. Paper
§ V4-block writeup decomposes those blocks further as **active × passive** products:

```text
Hblock = D_ab ⊓ K_P        (reserve block ∩ passive fiber)
Lblock = D_ac ⊓ K_P        (label block ∩ passive fiber)
Hblock ⊓ Lblock = (D_ab ⊓ D_ac) ⊓ K_P = LD.G
```

Where:
- `K_P` = passive-fiber stabilizer (paper: `Stab({(4)}×P) ∩ K0`, `V4`-fiber).
- `D_ab`, `D_ac` = active-block subgroups (paper: two pullback-of-matching stabilizers
  inside the ambient V4-permutation image).

This file supplies a caller-packed record `V4PassiveBlockData` carrying those active /
passive equalities as NAMED fields, plus a pure-algebra `.toV4MatchingBlockData`
projection into A47. Downstream (A69, A73) continues to receive
`V4MatchingBlockData`; callers now have the option of supplying the finer-grained
active/passive decomposition and getting the coarser matching-block product for free.

## Honest ledger

- `K_P`, `D_ab`, `D_ac`      : caller-supplied `Subgroup BA.K0`; **[named surface]**.
- `H_eq` (LD.H = D_ab ⊓ K_P) : **[△ paper primitive, named]** (reserve = active × passive).
- `labelStab_eq`             : **[△ paper primitive, named]** (label stabiliser =
  active × passive; the same NAMED field A47 already exposed, retained under new name).
- `inter_eq_G`               : **[△ paper primitive, named]** (Theorem C active-block
  equality `D_ab ⊓ D_ac = LD.G on the active factor`, lifted to the product; SAME paper
  content as A47.theoremC_inter, exposed at finer granularity).
- `beta`, `beta_admissible`  : **[△ paper primitive, named]** (same as A47).
- `toV4MatchingBlockData`    : **[✓ Lean pure lattice manipulation]** — projects to A47
  by supplying `Hblock := D_ab ⊓ K_P`, `Lblock := D_ac ⊓ K_P`, then the three A47
  equalities follow by `simp` on `⊓` associativity / commutativity / idempotence.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `native_decide`, NO `True`,
NO `Cert.*`. Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]`.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A47_V4MatchingBlockWitness

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### A75.1 : the caller-packed active/passive record. -/

/-- **A75.1 — `V4PassiveBlockData`** (Noi CATCH iter 18 §3): the caller-packed
active × passive decomposition of the V4 matching-block data. Every field is a NAMED
paper primitive; the coarser A47 `V4MatchingBlockData` is DERIVED by `⊓`-lattice
manipulation (no new theorem content).

Concretely:
- `K_P` = passive-fiber stabilizer (paper: `Stab({(4)}×P) ∩ K0`).
- `D_ab` = reserve-side active block (paper: pullback of matching-`{ab}` stabilizer in
  the V4-permutation image).
- `D_ac` = label-side active block (paper: pullback of matching-`{ac}` stabilizer).
- `H_eq : LD.H = D_ab ⊓ K_P` = "reserve = active × passive" identification.
- `labelStab_eq : LabelStab beta = D_ac ⊓ K_P` = "label stabilizer = active × passive".
- `inter_eq_G : (D_ab ⊓ D_ac) ⊓ K_P = LD.G` = "Theorem C active-block equality lifted
  to the product". -/
structure V4PassiveBlockData {BA : BoolAction} (LD : LocalData BA) where
  /-- Passive-fiber stabilizer (paper: `Stab({(4)}×P) ∩ K0`). -/
  K_P : Subgroup BA.K0
  /-- Reserve-side active block (paper: pullback of matching-`{ab}` stabilizer). -/
  D_ab : Subgroup BA.K0
  /-- Label-side active block (paper: pullback of matching-`{ac}` stabilizer). -/
  D_ac : Subgroup BA.K0
  /-- **[△ paper primitive]**: reserve `LD.H` equals `D_ab × K_P` product. -/
  H_eq : LD.H = D_ab ⊓ K_P
  /-- Mismatched singleton-phase Hom-label `β13`. -/
  beta : HomLabel BA
  /-- Admissibility of `beta`. -/
  beta_admissible : Admissible LD beta
  /-- **[△ paper primitive]**: `LabelStab beta` equals `D_ac × K_P` product. -/
  labelStab_eq : LabelStab beta = D_ac ⊓ K_P
  /-- **[△ paper primitive, Theorem C lift]**: `(D_ab ⊓ D_ac) ⊓ K_P = LD.G`. -/
  inter_eq_G : (D_ab ⊓ D_ac) ⊓ K_P = LD.G

namespace V4PassiveBlockData

variable {BA : BoolAction} {LD : LocalData BA} (d : V4PassiveBlockData LD)

/-! ### A75.2 : `⊓`-lattice manipulation lemma. -/

/-- **A75.2 (private lattice lemma)** — the product form: for any subgroups
`A, B, K` in `BA.K0`, `(A ⊓ K) ⊓ (B ⊓ K) = (A ⊓ B) ⊓ K`. Pure lattice manipulation
via associativity / commutativity / idempotence of `⊓`. -/
private theorem inter_product_form (A B K : Subgroup BA.K0) :
    (A ⊓ K) ⊓ (B ⊓ K) = (A ⊓ B) ⊓ K := by
  rw [inf_assoc A K, ← inf_assoc K B, inf_comm K B, inf_assoc B K, inf_idem,
      ← inf_assoc A B K]

/-! ### A75.3 : projection into `V4MatchingBlockData`. -/

/-- **A75.3 — `toV4MatchingBlockData`**: project the caller-packed active/passive
record into A47's product-form `V4MatchingBlockData`. This is pure `⊓`-lattice
manipulation via A75.2; no new theorem content beyond the caller-supplied paper
primitives. -/
noncomputable def toV4MatchingBlockData : V4MatchingBlockData LD where
  beta := d.beta
  beta_admissible := d.beta_admissible
  Hblock := d.D_ab ⊓ d.K_P
  Lblock := d.D_ac ⊓ d.K_P
  Hblock_eq := d.H_eq
  labelStab_eq := d.labelStab_eq
  theoremC_inter := by
    rw [inter_product_form]
    exact d.inter_eq_G

/-! ### A75.4 : end-to-end — the passive block data yields the tier-1 cut. -/

/-- **A75.4 — end-to-end**: caller-packed V4 active/passive data yields the tier-1
cut existential, routed through the coarser A47 `V4MatchingBlockData.yields_cut` and
ultimately through A10's T14. -/
theorem yields_cut (d : V4PassiveBlockData LD) :
    ∃ β : HomLabel BA, Admissible LD β ∧ CutsToG LD β :=
  (d.toV4MatchingBlockData).yields_cut

end V4PassiveBlockData

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
