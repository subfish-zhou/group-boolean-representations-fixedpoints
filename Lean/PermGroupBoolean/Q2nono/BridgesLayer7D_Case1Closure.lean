/-
# Q2nono/BridgesLayer7D_Case1Closure.lean

Layer 7D: honest status for the `m = 1` reserve-marker semantics case.

The Lean-side atom-count hypothesis is strong enough to extract a unique
`Q2B2.ResidualAtom LD`, together with its witnessing label and subgroup data.
It is not strong enough, by itself, to construct the concrete
`ReserveMarkerSemantics` fields over `BoolSeq n`: those fields include the
ambient reserve geometry, transport equalities from the abstract `BA.K0`
subgroups to `Equiv.Perm (Fin n)`, and the no-no movement clause.

This file therefore proves the singleton residual-atom facts and records the
precise paper-side singleton transport packet which would close
`ReserveMarkerSemanticsCase1Packet`.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7
import Mathlib.Data.Fintype.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-! ### Singleton residual-atom extraction -/

/-- If the encoded residual-atom count is one, then there is a unique
`ResidualAtom LD`.

The `ResidualAtomCount` predicate carries its own `Fintype` instance, so the
proof works locally under that instance and does not need to compare it with
the canonical `Q2B2.ResidualAtom.instFintype` instance. -/
theorem residualAtomCount_one_exists_unique
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 1) :
    ∃ A0 : Q2B2.ResidualAtom LD,
      ∀ A : Q2B2.ResidualAtom LD, A = A0 := by
  rcases hCount with ⟨inst, hcard⟩
  letI : Fintype (Q2B2.ResidualAtom LD) := inst
  have hcard' : Fintype.card (Q2B2.ResidualAtom LD) = 1 := hcard
  rw [Fintype.card_eq_one_iff] at hcard'
  rcases hcard' with ⟨A0, huniq⟩
  exact ⟨A0, huniq⟩

/-- The same singleton extraction in `ExistsUnique` form. -/
theorem residualAtomCount_one_existsUnique_true
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 1) :
    ∃! _A0 : Q2B2.ResidualAtom LD, True := by
  rcases residualAtomCount_one_exists_unique (LD := LD) hCount with
    ⟨A0, huniq⟩
  exact ⟨A0, trivial, fun A _ => huniq A⟩

/-- The unique residual atom supplies the expected paper data:
`G < K <= H`, an admissible witnessing label `beta0`, and the stabilizer
identity `K = H inf LabelStab beta0`.

This is exactly the data available from the current `ResidualAtom` API in the
`m = 1` case; it still lives entirely in the abstract `BA.K0` layer. -/
theorem residualAtomCount_one_witness_data
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 1) :
    ∃ A0 : Q2B2.ResidualAtom LD,
      (∀ A : Q2B2.ResidualAtom LD, A = A0) ∧
      LD.G < A0.K ∧
      A0.K ≤ LD.H ∧
      Q2B2.Admissible LD A0.β ∧
      A0.K = LD.H ⊓ Q2B2.LabelStab A0.β := by
  rcases residualAtomCount_one_exists_unique (LD := LD) hCount with
    ⟨A0, huniq⟩
  exact ⟨A0, huniq, A0.hGsub, A0.hKsubH, A0.hβAdm, A0.hKeq⟩

/-- Under residual-atom count one, any two encoded residual atoms are equal. -/
theorem residualAtomCount_one_all_atoms_eq
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 1)
    (A B : Q2B2.ResidualAtom LD) :
    A = B := by
  rcases residualAtomCount_one_exists_unique (LD := LD) hCount with
    ⟨A0, huniq⟩
  rw [huniq A, huniq B]

/-! ### The remaining singleton-atom semantic bridge -/

/-- The exact singleton-atom paper-side bridge needed to close case 1.

Compared with `ReserveMarkerSemanticsCase1Packet`, this packet is given the
unique residual atom `A0` and its uniqueness proof explicitly. A proof of this
packet would have to build the concrete `BoolSeq n` reserve-marker semantics
from the singleton atom's witness label and the caller's cutting label.

The point of separating this packet is to make clear what Lean has already
derived (`A0` and its abstract local data) and what remains paper-side semantic
transport (the concrete reserve marker and no-no movement clause). -/
structure ReserveMarkerSemanticsCase1SingletonAtomPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A0 : Q2B2.ResidualAtom LD) →
        (∀ A : Q2B2.ResidualAtom LD, A = A0) →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- A singleton-atom semantic bridge closes the `m = 1` reserve-marker
semantics packet.

This is the strongest Lean reduction currently available from
`ResidualAtomCount LD 1`: the count hypothesis is consumed only to expose the
unique atom; the remaining construction is exactly the semantic transport
record that the current API does not derive from abstract atom data alone. -/
theorem reserveMarkerSemanticsCase1Packet_of_singletonAtomPacket
    (h : ReserveMarkerSemanticsCase1SingletonAtomPacket) :
    ReserveMarkerSemanticsCase1Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  rcases residualAtomCount_one_exists_unique (LD := LD) hCount with
    ⟨A0, huniq⟩
  exact h.construct G hG_nontrivial hRep BA LD β A0 huniq hAdm hCut

end PermGroupBoolean.Q2nono
