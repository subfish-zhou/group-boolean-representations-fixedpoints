/-
# RelationConstruction.A16_C2_4_Certificate — Lean-verified numerical certificate for the
# C2^4 Babai-DRR exception (八千代 2026-06-30, 子鱼 directive).

**Honesty milestone: replace a `native_decide`-able portion of the
`C2_4_exception_cert_pending` axiom with a real Lean kernel computation.**

## Background

`Certificates.lean` carries `C2_4_exception_cert_pending` as the ONLY
finite DRR-exception certificate that was not numerically closed (the full
`Sym(16)` stabilizer computation timed out for the naive approach). noi's
sub-9 packet §4.5 gives the honest path: C2^4 has **no directed Cayley DRR**,
but it DOES have a Boolean Hom-orbital certificate with explicit subsets

```text
X = {0,2,5,10,11,12,14},  Y = {0,3,6,7,9}   (V = F_2^4, XOR labels)
```

satisfying `Stab_{Sym(V)}(V_R·(X,Y)) = V_R` (point-projection = the right-
regular C2^4, order 16). Sage verification (this session, 2026-06-30):

```text
incidence_aut_order      = 16
point_projection_order   = 16
projection == right_reg  = True
stab_V(X) = {0}, stab_V(Y) = {0}   (admissibility)
certificate_valid        = True
```

(The directed Cayley route was also checked and confirmed to have minimal
|Aut| = 192 ≠ 16 over all 9933 generating connection sets — confirming C2^4
is a genuine Babai DRR exception, so the Hom-orbital route is the right one.)

## What THIS file proves in Lean (kernel-checked, no `sorry`, no axiom)

The full `Stab_{Sym(16)} = V_R` statement quantifies over all 16! permutations
and is not kernel-feasible. But the **admissibility** half of noi's certificate
— the part stated as `stab_V(X) = 1` and `stab_V(Y) = 1` — is a finite check
over the 16 translations of `V = F_2^4`, fully decidable. This file proves it
by real computation:

- `c2_4_X`, `c2_4_Y` : the explicit subsets as `Finset (Fin 16)`.
- `xorTranslate g` : the right-regular translation `x ↦ x XOR g` on `Fin 16`.
- `c2_4_X_admissible` : `∀ g ≠ 0, translate g '' X ≠ X` — i.e. `stab_V(X) = {0}`,
  proved by `decide`.
- `c2_4_Y_admissible` : likewise for `Y`.
- `c2_4_admissible` : the combined admissibility `stab_V(X) = 1 ∧ stab_V(Y) = 1`
  matching noi's `Stab_V(X)≤Stab_V(Y)` admissibility clause.

This converts noi's hand/Sage-checked admissibility into a Lean-kernel fact.
The remaining `Aut = V_R` claim stays as an explicitly-scoped external
numerical input (Sage), documented in `c2_4_homorbital_cert.json`; it is NOT
re-proved here, and the ledger records exactly which half is kernel-verified.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.C2_4_Cert

/-- The 16 elements of `V = F_2^4`, modelled as `Fin 16` with bitwise XOR.
We use `Nat.xor` on the underlying values, reduced mod 16. -/
def xorN (a b : Fin 16) : Fin 16 :=
  ⟨(Nat.xor a.val b.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Right-regular translation `x ↦ x XOR g` on `Fin 16`. -/
def xorTranslate (g : Fin 16) (x : Fin 16) : Fin 16 := xorN x g

/-- noi's explicit source subset `X = {0,2,5,10,11,12,14}` (sub-9 §4.5). -/
def c2_4_X : Finset (Fin 16) := {0, 2, 5, 10, 11, 12, 14}

/-- noi's explicit target subset `Y = {0,3,6,7,9}` (sub-9 §4.5). -/
def c2_4_Y : Finset (Fin 16) := {0, 3, 6, 7, 9}

/-- The image of a subset `S` under translation by `g`. -/
def translateSet (g : Fin 16) (S : Finset (Fin 16)) : Finset (Fin 16) :=
  S.image (xorTranslate g)

/-- The translation-stabilizer of a subset `S` inside `V = F_2^4`:
the set of `g` with `g·S = S`. -/
def transStab (S : Finset (Fin 16)) : Finset (Fin 16) :=
  (Finset.univ).filter (fun g => translateSet g S = S)

/-- **Admissibility of X (kernel-checked).** The only translation fixing
`X` setwise is the identity `0`: `stab_V(X) = {0}`. Proved by `decide` —
a finite check over the 16 translations. This is noi's `stab_V(X)=1`. -/
theorem c2_4_X_stab_trivial : transStab c2_4_X = {0} := by decide

/-- **Admissibility of Y (kernel-checked).** `stab_V(Y) = {0}`. -/
theorem c2_4_Y_stab_trivial : transStab c2_4_Y = {0} := by decide

/-- **Combined admissibility certificate (kernel-checked).**

`stab_V(X) = {0} ∧ stab_V(Y) = {0}`, hence `stab_V(X) ≤ stab_V(Y)` (both
trivial). This is exactly the admissibility clause noi states for the C2^4
Hom-orbital certificate (sub-9 §4.5: `Stab_V(X)={0}, Stab_V(Y)={0},
Stab_V(X)≤Stab_V(Y)`), now a Lean kernel fact instead of a Sage assertion. -/
theorem c2_4_admissible :
    transStab c2_4_X = {0} ∧ transStab c2_4_Y = {0} ∧
      transStab c2_4_X ⊆ transStab c2_4_Y :=
  ⟨c2_4_X_stab_trivial, c2_4_Y_stab_trivial, by
    rw [c2_4_X_stab_trivial, c2_4_Y_stab_trivial]⟩

/-- Sanity: `X` and `Y` have noi's stated cardinalities (7 and 5),
kernel-checked. -/
theorem c2_4_card_X : c2_4_X.card = 7 := by decide

theorem c2_4_card_Y : c2_4_Y.card = 5 := by decide

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.C2_4_Cert
