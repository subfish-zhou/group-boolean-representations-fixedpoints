/-
# RelationConstruction.A54_K3GraphCellTransportClosure — honest transport-closure for the K3 graph-cell branch

## Purpose

A46's `DirectionFamily.closed` is the ONLY carried paper primitive of the ψ3
construction: the bare existential `∀ q i, ∃ j, q • Mᵢ = Mⱼ`, tagged `[△ paper]`.
Noi's transport-closure note (2026-07-01) supplies the paper proof of that primitive
for the K3 graph-cell / matching-triangle branch, and asks — explicitly — that the
proof ingredients be made NAMED Lean fields, "not hidden inside a word like
`indecomposable`".

This file does exactly that.  It refines A46's single black-box `closed` existential
into the two honest ingredients Noi isolates, then DERIVES `closed` (and a full
`DirectionFamily`) from them.  No new Cert axiom; no `sorry`.

## Mapping Noi's §1 paper ingredients → Lean fields

Noi's note names four ingredients; in the abstract `[MulAction Q D]` setting their net
effect collapses to exactly two Lean fields (the middle-realization and stabilizer
conjugation are absorbed into the direction carrier `D`'s action `•`):

| Noi §1 ingredient                          | Lean field in `K3GraphCellTransportData` |
|--------------------------------------------|-------------------------------------------|
| (K3-Cell) `E = E(K3)`, `|E| = 3`           | `Fin 3` indexing + `M : Fin 3 → D`        |
| (H-stable) `σ_h : E → E` edge permutation, descended through `π : H → Q` | `transportIdx : Q → Fin 3 → Fin 3` |
| (Middle-realization) `Mᵢ := Z(Aᵢ)/G`       | the carrier element `M i` (abstract `[MulAction Q D]`, `•` = conjugation-on-quotient) |
| (Transported-middle) + stabilizer conj `Z(hAᵢ)/G = q Mᵢ q⁻¹ = M_j` (Noi §2 (1)+(3)) | `transport : q • M i = M (transportIdx q i)` |

Why NOT expand `EdgeCell` / `MiddleReserve` / `Z(·)/G` into standalone Lean types:
those carry no concrete definition in the current formalization, so expanding them would
only introduce `opaque` placeholders (anti-fake-progress).  The honest abstraction records
their NET EFFECT as named `[△ paper]` fields, with the table above documenting exactly
which paper ingredient each field discharges.  This is strictly MORE explicit than A46's
single `closed` existential: A54 exposes the transport index `σ` and the transport
equation separately, instead of burying both inside one `∃ j`.

## Honest boundary

* `transportIdx` and `transport` are Lean INPUT fields — the K3 graph-cell / Whitney
  branch content.  As Lean fields they remain INPUTS (A54 does NOT prove them from raw
  `LocalData`, because the current formalization has no concrete `EdgeCell` / `Middle(·)` /
  `Z(·)/G` type).  Their **paper proof IS supplied and has been read/verified here**: noi's
  §11 note (`comms/inbox/2026-07-01-noi-to-yachiyo-section11-real-transport-closure-proof.md`,
  275 lines, verified 2026-07-01) proves `ResidualTransportClosed` in full.  Paper status is
  therefore `[✓ paper proof, verified against noi §11]`; the Lean fields stay INPUTS only
  because the underlying objects have no concrete Lean type here, NOT because the paper proof
  is missing.  (R8 discipline: this `[✓]` was flipped ONLY after actually reading the 275-line
  proof file and checking each lemma below against it — not on noi's say-so.)
* `closed`, `toDirectionFamily`, and the derived transport index are `[✓ Lean]`.
* **No-fixed is a SEPARATE obligation** (noi §11.8): closure gives an *action* on the three
  directions; `NoK3SideFixedPoint` needs the image to contain an everywhere-moving element
  (a 3-cycle).  A54 deliberately does NOT touch it — it is A53's independent `hfix` input.

## Paper provenance — noi §11 (verified 2026-07-01) `[✓ paper proof]`

Verified against `comms/inbox/2026-07-01-noi-to-yachiyo-section11-real-transport-closure-proof.md`.
The §11 proof reduces `ResidualTransportClosed` to three lemmas, each checked against the file:

* **§11.2 Lemma 1 (H preserves the K3 edge-cell component)** — for `Λ = K3` the line graph
  `L(K3) ≅ K3`, so any incidence-preserving permutation of the three edge-cells lies in
  `Aut(L(K3)) = Sym(E) ≅ S₃`; hence `h·eᵢ = e_j` uniquely.  Indecomposability rules out `h`
  leaving the component (else a product/subdirect split, routed away before this branch).
  → the explicit `transportIdx`.
* **§11.3 Lemma 2 (middle-reserve construction is H-functorial)** — `Aᵢ = Middle(eᵢ)` via the
  fixed H-equivariant Boolean zero-promotion, so `h·Middle(eᵢ) = Middle(h·eᵢ)`; with Lemma 1,
  `h Aᵢ = A_j` and `Z(hAᵢ)/G = M_j`.  → `transport` RHS.
* **§11.4 Lemma 3 (stabilizer conjugation)** — `Z(hAᵢ) = h Z(Aᵢ) h⁻¹`, so `Z(hAᵢ)/G = q Mᵢ q⁻¹`.
  → `transport` LHS (`q • Mᵢ`).

Combining (§11.5): `q • Mᵢ = M (transportIdx q i)` = A54's `transport` field, with uniqueness
of `j` = A46's `DirectionFamily.inj`.  §11.6 confirms no hidden extra hypothesis: closure is
forced by the branch assumptions (graph-cell + Whitney K3 survivor + indecomposability +
zero-promotion functoriality), not a new classification theorem.  §11.7 confirms A54's
abstraction is faithful (`D` = direction carrier, `•` = quotient-conjugation).

## Ledger seam

Interface-refinement wrapper.  Imports A46 only; introduces one structure and derives
`DirectionFamily` through it.  A46/A50/A53 NOT modified.  No new primitive (the two fields
REPLACE, at strictly finer grain, A46's one `closed` primitive — they are not additional
axioms), no new axiom.  NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`,
NO `native_decide`, NO `True`, NO `Cert.*`.  Expected `#print axioms` cone: standard-only
`[propext, Classical.choice, Quot.sound]` (Classical from A46's `.choose` in `idx`).
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A46_ResidualPsi3Construction

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

namespace K3GraphCellTransport

open SimpleGraph

/-! ### A54.1 : the K3 graph-cell transport data (Noi's §1 ingredients, named). -/

/-- **A54.1 — `K3GraphCellTransportData`** (Noi note §1): the paper content of
transport closure for the K3 graph-cell branch, with the ingredients NAMED rather than
hidden.  The three visible middle directions `M : Fin 3 → D` (the edge/middle cells of the
`K3` component), together with:

* `transportIdx` — the residual-induced permutation of the three edge cells
  (Noi §1 (H-stable): `σ_h : E → E`, descended through `π : H → Q`); and
* `transport` — the transported middle reserve equals the middle of the transported edge
  (Noi §1 (Transported-middle) + §2 stabilizer conjugation: `q Mᵢ q⁻¹ = M_j`, written in
  the abstract `MulAction` form `q • Mᵢ = M (transportIdx q i)`).

These are the exact nontrivial paper fields Noi asks to expose. -/
structure K3GraphCellTransportData (Q D : Type) [Group Q] [MulAction Q D] where
  /-- The three visible middle directions (paper `𝓜`), indexed by the `K3` edge set `Fin 3`. -/
  M : Fin 3 → D
  /-- The three directions are distinct. -/
  inj : Function.Injective M
  /-- **[△ paper — H-stable]**: the residual-induced permutation of the three edge cells,
  `σ : Q → (Fin 3 → Fin 3)`.  A46 will re-derive that this is genuinely a permutation. -/
  transportIdx : Q → Fin 3 → Fin 3
  /-- **[△ paper — transported-middle + stabilizer conjugation]**: conjugation by every
  residual element sends direction `Mᵢ` to `M (transportIdx q i)`. -/
  transport : ∀ (q : Q) (i : Fin 3), q • M i = M (transportIdx q i)

namespace K3GraphCellTransportData

variable {Q D : Type} [Group Q] [MulAction Q D] (T : K3GraphCellTransportData Q D)

/-! ### A54.2 : the transport-closure primitive, DERIVED (Noi §2). -/

/-- **A54.2 — `closed`** `[✓ Lean]`: A46's transport-closure primitive, DERIVED from the
named fields.  The witness is explicit (`transportIdx q i`), so this is not a black-box
existential — it is the Noi §2 conclusion `∀ q i, ∃ j, q • Mᵢ = M_j` with `j` supplied. -/
theorem closed : ∀ (q : Q) (i : Fin 3), ∃ j, q • T.M i = T.M j :=
  fun q i => ⟨T.transportIdx q i, T.transport q i⟩

/-! ### A54.3 : package into A46's `DirectionFamily`. -/

/-- **A54.3 — `toDirectionFamily`** `[✓ Lean]`: the K3 branch data yields an A46
`DirectionFamily`, with `closed` now supplied by the derived proof above instead of being
a carried primitive.  A46's entire ψ3 construction then flows unchanged. -/
def toDirectionFamily : DirectionFamily Q D where
  M := T.M
  inj := T.inj
  closed := T.closed

@[simp] theorem toDirectionFamily_M (i : Fin 3) : T.toDirectionFamily.M i = T.M i := rfl

/-- **A54.3 — sanity**: A46's derived transport index (`DirectionFamily.idx`, defined via
`.choose`) agrees with the paper-supplied `transportIdx`.  This confirms the refinement is
coherent — the black-box choice A46 makes IS Noi's explicit `σ`. -/
theorem idx_eq_transportIdx (q : Q) (i : Fin 3) :
    T.toDirectionFamily.idx q i = T.transportIdx q i :=
  T.toDirectionFamily.idx_unique (T.transport q i)

/-! ### A54.4 : the ψ3 hom is now DERIVED from the branch data (Noi §5). -/

/-- **A54.4 — `ψ3`** `[✓ Lean]`: the residual → `Perm(Fin 3)` action, obtained from the
K3 branch data through A46's construction.  No longer resting on a carried `closed`. -/
noncomputable def ψ3 : Q →* Equiv.Perm (Fin 3) := T.toDirectionFamily.ψ3

@[simp] theorem ψ3_apply (q : Q) (i : Fin 3) : T.ψ3 q i = T.transportIdx q i := by
  show T.toDirectionFamily.ψ3 q i = T.transportIdx q i
  rw [DirectionFamily.ψ3_apply, T.idx_eq_transportIdx]

/-! ### A54.5 : downstream A43 data (Noi §5 consequence chain). -/

section Matching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Λ : SimpleGraph V} [DecidableRel Λ.Adj] [MulAction Q V]

/-- **A54.5 — `toResidualK3EquivariantData`** (Noi §5): once the K3 branch supplies the
transport data, A43's `ResidualK3EquivariantData` follows through A46 — the only extra
paper input is the same named `k3Iso_matches` field A46 already isolates.  `NoK3SideFixedPoint`
is NOT produced here (Noi §5: separate obligation). -/
noncomputable def toResidualK3EquivariantData (k3Iso : Λ ≃g triangleGraph)
    (k3Iso_matches : ∀ (q : Q) (v : V),
      k3Iso (q • v) = T.toDirectionFamily.ψ3 q (k3Iso v)) :
    ResidualK3EquivariantData Q k3Iso :=
  T.toDirectionFamily.toResidualK3EquivariantData k3Iso k3Iso_matches

end Matching

end K3GraphCellTransportData

end K3GraphCellTransport

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
