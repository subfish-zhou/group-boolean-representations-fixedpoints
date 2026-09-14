/- 保留历史packet条件归约及已证组合，两个未证无参桥只存Archive。完整NONO不经过这两个壳。 原历史说明见 Archive/Legacy。 -/

import PermGroupBoolean.Q2nono.Statement
import PermGroupBoolean.Q2nono.Q2B2
import PermGroupBoolean.Q2nono.Q2StrongerNoNo

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

universe u

/-! ### Bridge B-1 : `Representable G → LocalData BA` downshift -/

/-- The paper-side packet needed to close bridge B-1 unconditionally.

The packet is exactly the statement that, for every representable nontrivial
`G ≤ S_n`, one can construct a `BoolAction`+`LocalData` pair with normal form
and 5-way classification. This is a `Prop` because the existential is over
`Q2B2.BoolAction` and `Q2B2.LocalData`, both of which live in `Type u`.

Splitting the bridge into this named `Prop` packet lets us reduce
`q2nono_theorem` to a small collection of named paper obligations, rather than
hiding the debt inside a single opaque `sorry`. -/
def BridgeB1Packet : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G →
    ∃ (BA : Q2nono.Q2B2.BoolAction.{0}) (LD : Q2nono.Q2B2.LocalData BA),
      Q2nono.Q2B2.LocalFactorNormalForm LD ∧
      (Q2nono.Q2B2.LocalFactor_NaturalOrGK LD ∨
       Q2nono.Q2B2.LocalFactor_AffineExceptions LD ∨
       Q2nono.Q2B2.LocalFactor_RegularOrDRR LD ∨
       Q2nono.Q2B2.LocalFactor_ProductOrDiagonal LD ∨
       Q2nono.Q2B2.LocalFactor_MatchingTriangle LD)

/-- **Bridge B-1 (hypothesis-parameterized).** Given `BridgeB1Packet`, the
bridge closes cleanly. This is the version consumers should call from
`q2nono_theorem` once `BridgeB1Packet` is separately established.

Uses of this form appear in the hypothesis-parameterized recipe at the bottom
of this file. -/
theorem representable_gives_localData_and_dispatch_of_packet
    (hB1 : BridgeB1Packet)
    {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    (hG_nontrivial : G ≠ ⊥) (hRep : Representable G) :
    ∃ (BA : Q2nono.Q2B2.BoolAction.{0}) (LD : Q2nono.Q2B2.LocalData BA),
      Q2nono.Q2B2.LocalFactorNormalForm LD ∧
      (Q2nono.Q2B2.LocalFactor_NaturalOrGK LD ∨
       Q2nono.Q2B2.LocalFactor_AffineExceptions LD ∨
       Q2nono.Q2B2.LocalFactor_RegularOrDRR LD ∨
       Q2nono.Q2B2.LocalFactor_ProductOrDiagonal LD ∨
       Q2nono.Q2B2.LocalFactor_MatchingTriangle LD) :=
  hB1 G hG_nontrivial hRep

/- 历史未证无参桥已原样保全至 Archive/Legacy；使用上方显式 packet 入口。 -/

/-! ### Bridge B-2 : `∃ β, CutsToG LD β → NoNoRepresentable G` upshift -/

/-- The paper-side packet needed to close bridge B-2 unconditionally.

Given the abstract Q2B2 setup `(BA, LD)` produced by B-1 and a tier-1 cut
witness `β`, this packet asserts that we can produce a `NoNoRepresentable`
witness for the group `G` in disguise. -/
def BridgeB2Packet : Prop :=
  ∀ {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))},
    G ≠ ⊥ → Representable G →
    ∀ (BA : Q2nono.Q2B2.BoolAction.{0}) (LD : Q2nono.Q2B2.LocalData BA),
      (∃ β : Q2nono.Q2B2.HomLabel BA,
          Q2nono.Q2B2.Admissible LD β ∧ Q2nono.Q2B2.CutsToG LD β) →
      NoNoRepresentable G

/-- **Bridge B-2 (hypothesis-parameterized).** Given `BridgeB2Packet`, the
bridge closes cleanly. -/
theorem noNoRepresentable_of_cutsToG_setup_of_packet
    (hB2 : BridgeB2Packet)
    {n : ℕ} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (hG_nontrivial : G ≠ ⊥) (hRep : Representable G)
    (BA : Q2nono.Q2B2.BoolAction.{0}) (LD : Q2nono.Q2B2.LocalData BA)
    (h_cut : ∃ β : Q2nono.Q2B2.HomLabel BA,
        Q2nono.Q2B2.Admissible LD β ∧ Q2nono.Q2B2.CutsToG LD β) :
    NoNoRepresentable G :=
  hB2 hG_nontrivial hRep BA LD h_cut

/- 历史未证无参桥已原样保全至 Archive/Legacy；使用上方显式 packet 入口。 -/

/-! ### Hypothesis-parameterized `q2nono_theorem` via bridges

The version below closes `Q2NonoConjecture` assuming both `BridgeB1Packet` and
`BridgeB2Packet`. This reduces the top-level `q2nono_theorem` proof debt to
those two named packets, exposing exactly what paper-side work is still open.

The `T16` piece (`Q2B2.B2_reserveCover1_of_localNormalForm`) is already
`[✓ Lean-closed]` at the abstract layer, so it drops into the recipe without
new obligations. -/

/-- **Hypothesis-parameterized Q2nono top theorem.** Given both bridge packets
(the `Prop`-typed obligations that state, respectively, the B-1 construction
and the B-2 lift), `Q2NonoConjecture` closes cleanly. -/
theorem q2nono_of_packets
    (hB1 : BridgeB1Packet) (hB2 : BridgeB2Packet) :
    Q2NonoConjecture := by
  intro n _ G hG_nontrivial hRep
  obtain ⟨BA, LD, hNF, hClass⟩ :=
    representable_gives_localData_and_dispatch_of_packet hB1 G hG_nontrivial hRep
  -- T16: `B2_reserveCover1_of_localNormalForm` produces a tier-1 cut.
  -- This is `[✓ Lean-closed]` at the abstract layer. Signature is
  -- `(LD)(hNF)(dispatch_witness)`.
  have h_cut := Q2nono.Q2B2.B2_reserveCover1_of_localNormalForm LD hNF hClass
  exact noNoRepresentable_of_cutsToG_setup_of_packet hB2 hG_nontrivial hRep BA LD h_cut

end PermGroupBoolean.Q2nono
