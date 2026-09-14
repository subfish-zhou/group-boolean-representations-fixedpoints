# actual-blockdiag-product-q2 report

## Summary

Implemented `PermGroupBoolean.Q2fpf.ActualTwoBlockProductTransport` and its audit companion, then wired both into `Q2fpfMain`.

The new leaf exposes honest elementwise actual-product transport data:

- `TwoBlockProductActionData` stores an explicit relabel permutation plus
  forward/backward membership-factorization laws against `A.blockDiag B`.
- `TwoBlockProductActionData.sameCarrierConjugacy` derives
  `SameCarrierConjugacy G (A.blockDiag B)` from those laws.
- `TwoBlockProductActionData.toFPFRepresentable` reuses the existing
  transitive two-block direct-FPF compiler on `A` and `B`, then transports the
  resulting witness back to the actual subgroup `G`.
- `TwoBlockProductActionData.q2fpf` provides the Q2-shaped wrapper on the
  actual subgroup.

## Public declarations and full types

From `PermGroupBoolean/Q2fpf/ActualTwoBlockProductTransportAxiomCheck.lean`:

```lean
PermGroupBoolean.Q2fpf.TwoBlockProductActionData {m n : ℕ}
  (G : Subgroup (Equiv.Perm (Fin (m + n))))
  (A : Subgroup (Equiv.Perm (Fin m)))
  (B : Subgroup (Equiv.Perm (Fin n))) : Type

PermGroupBoolean.Q2fpf.TwoBlockProductActionData.relabelSubgroup_eq_blockDiag
  {m n : ℕ}
  {G : Subgroup (Equiv.Perm (Fin (m + n)))}
  {A : Subgroup (Equiv.Perm (Fin m))}
  {B : Subgroup (Equiv.Perm (Fin n))}
  (d : TwoBlockProductActionData G A B) :
  relabelSubgroup d.relabel G = A.blockDiag B

PermGroupBoolean.Q2fpf.TwoBlockProductActionData.sameCarrierConjugacy
  {m n : ℕ}
  {G : Subgroup (Equiv.Perm (Fin (m + n)))}
  {A : Subgroup (Equiv.Perm (Fin m))}
  {B : Subgroup (Equiv.Perm (Fin n))}
  (d : TwoBlockProductActionData G A B) :
  SameCarrierConjugacy G (A.blockDiag B)

PermGroupBoolean.Q2fpf.TwoBlockProductActionData.blockDiag_fpfRepresentable
  {m n : ℕ}
  {A : Subgroup (Equiv.Perm (Fin m))}
  {B : Subgroup (Equiv.Perm (Fin n))}
  [NeZero m] [NeZero n]
  (hA : FPFRepresentable A)
  (hB : FPFRepresentable B)
  (hTransA : MulAction.IsPretransitive (↥A) (Fin m))
  (hTransB : MulAction.IsPretransitive (↥B) (Fin n)) :
  FPFRepresentable (A.blockDiag B)

PermGroupBoolean.Q2fpf.TwoBlockProductActionData.toFPFRepresentable
  {m n : ℕ}
  {G : Subgroup (Equiv.Perm (Fin (m + n)))}
  {A : Subgroup (Equiv.Perm (Fin m))}
  {B : Subgroup (Equiv.Perm (Fin n))}
  [NeZero m] [NeZero n]
  (d : TwoBlockProductActionData G A B)
  (hA : FPFRepresentable A)
  (hB : FPFRepresentable B)
  (hTransA : MulAction.IsPretransitive (↥A) (Fin m))
  (hTransB : MulAction.IsPretransitive (↥B) (Fin n)) :
  FPFRepresentable G

PermGroupBoolean.Q2fpf.TwoBlockProductActionData.q2fpf
  {m n : ℕ}
  {G : Subgroup (Equiv.Perm (Fin (m + n)))}
  {A : Subgroup (Equiv.Perm (Fin m))}
  {B : Subgroup (Equiv.Perm (Fin n))}
  [NeZero m] [NeZero n]
  (d : TwoBlockProductActionData G A B)
  (hA : FPFRepresentable A)
  (hB : FPFRepresentable B)
  (hTransA : MulAction.IsPretransitive (↥A) (Fin m))
  (hTransB : MulAction.IsPretransitive (↥B) (Fin n)) :
  G ≠ ⊥ ∧ Representable G → FPFRepresentable G
```

## Proof dependencies

The implementation reuses existing project transport and compiler surfaces; no
new axioms or alternate product compilers were introduced.

1. `BooleanQ2.StructuralProduct.mem_blockDiag_iff` for the extensional proof of
   `relabelSubgroup d.relabel G = A.blockDiag B`.
2. `PermGroupBoolean.Q2fpf.relabelSubgroup` and
   `PermGroupBoolean.Q2fpf.SameCarrierConjugacy` from
   `LiteralConjugacyTransport.lean` for same-carrier transport.
3. `BooleanQ2.ProductDirectFPF.twoBlock_productDirectFPF_compiler` from
   `ProductDirectFPF.lean` for the canonical transitive two-block FPF witness.
4. `SameCarrierConjugacy.fpf_actual` to move the canonical
   `FPFRepresentable (A.blockDiag B)` witness back to the actual subgroup `G`.

## Build and validation commands

Final successful run of the required commands:

| Label | Command | Exit |
|---|---|---:|
| CMD1 | `lake env lean -o /tmp/ActualTwoBlockProductTransport.olean PermGroupBoolean/Q2fpf/ActualTwoBlockProductTransport.lean` | 0 |
| CMD2 | `lake build PermGroupBoolean.Q2fpf.ActualTwoBlockProductTransport` | 0 |
| CMD3 | `lake env lean -o /tmp/ActualTwoBlockProductTransportAxiomCheck.olean PermGroupBoolean/Q2fpf/ActualTwoBlockProductTransportAxiomCheck.lean` | 0 |
| CMD4 | `lake build PermGroupBoolean.Q2fpf.ActualTwoBlockProductTransportAxiomCheck` | 0 |
| CMD5 | `lake env lean -o /tmp/Q2fpfMain-actual-product.olean PermGroupBoolean/Q2fpf/Q2fpfMain.lean` | 0 |

Auxiliary command used to materialize facade imports before the final exact
`CMD5` rerun:

| Command | Exit |
|---|---:|
| `lake build PermGroupBoolean.Q2fpf.Q2fpfMain` | 0 |

Operational note: in this environment the lake guard raised
`NotADirectoryError` if `.lake/build` already existed as a symlink, so each
Lake invocation was preceded by `rm -f .lake/build`. After that workaround, the
required exact commands all exited `0`.

## Axiom audit summary

From `ActualTwoBlockProductTransportAxiomCheck.lean`:

- `TwoBlockProductActionData.relabelSubgroup_eq_blockDiag` depends on
  `[propext, Classical.choice, Quot.sound]`
- `TwoBlockProductActionData.blockDiag_fpfRepresentable` depends on
  `[propext, Classical.choice, Quot.sound]`
- `TwoBlockProductActionData.toFPFRepresentable` depends on
  `[propext, Classical.choice, Quot.sound]`
- `TwoBlockProductActionData.q2fpf` depends on
  `[propext, Classical.choice, Quot.sound]`

No new project-local axioms were added.

## Forbidden-token check

`rg '\b(sorry|admit|axiom|unsafe)\b'` over the two new files returned no
matches.

## Allowlist diff check

`git diff --name-only fa99cdf388f0725d93f18e9011081030a2b9044d..HEAD` after the
production commit listed only:

1. `PermGroupBoolean/Q2fpf/ActualTwoBlockProductTransport.lean`
2. `PermGroupBoolean/Q2fpf/ActualTwoBlockProductTransportAxiomCheck.lean`
3. `PermGroupBoolean/Q2fpf/Q2fpfMain.lean`

## Production commit

- Commit: `2fa3a1bad86e074d128589423a5ab8473c445019`

## Remaining issues

No code or proof blockers remain for this task.
