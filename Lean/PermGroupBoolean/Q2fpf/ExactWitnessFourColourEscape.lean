import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.FourColourOwnerEscape
import PermGroupBoolean.Q2fpf.IncidenceTwoRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

/-- Honest exact-witness adapter for the four-colour owner-escape route.

It exposes finite packet owners `ι`, middle-rank packet facts, literal owner
colours, explicit `G`-stability data for the two public roots, and finite owner
subgroup witnesses carrying concrete transport permutations. -/
structure ExactWitnessFourColourEscapeData
    (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  m : ℕ
  O : ι → Set (BoolSeq n)
  colour : ι → Colour
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  packetMiddleRank : PacketFamilyMiddleRank m O
  packetDisjoint : PairwiseDisjointPackets O
  G : Subgroup (Equiv.Perm (Fin n))
  G_le_root0_stabilizer : G ≤ relationStabilizer (colourBit0Root O colour)
  G_le_root1_stabilizer : G ≤ relationStabilizer (colourBit1Root O colour)
  owners : Finset (Subgroup (Equiv.Perm (Fin n)))
  ownerTransport :
    ∀ H : Subgroup (Equiv.Perm (Fin n)), H ∈ owners →
      ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ HasColourTransportWitness O colour σ

namespace ExactWitnessFourColourEscapeData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compiled incidence map produced from the two literal colour roots. -/
noncomputable def compiledMap
    (d : ExactWitnessFourColourEscapeData n ι) :
    BoolSeq n → BoolSeq n :=
  incidenceTwoRelationMap d.m
    (colourBit0Root d.O d.colour)
    (colourBit1Root d.O d.colour)

theorem compiledMap_fixedPointFree
    (d : ExactWitnessFourColourEscapeData n ι) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (incidenceTwoRelationMap_fixedPointFree
      (n := n) (m := d.m)
      (R0 := colourBit0Root d.O d.colour)
      (R1 := colourBit1Root d.O d.colour)
      d.n_eq_two_mul d.m_ge_two)

theorem compiledMap_isGMap
    (d : ExactWitnessFourColourEscapeData n ι) :
    IsGMap d.G d.compiledMap := by
  simpa [compiledMap] using
    (incidenceTwoRelationMap_isGMap
      (n := n) (m := d.m)
      (R0 := colourBit0Root d.O d.colour)
      (R1 := colourBit1Root d.O d.colour)
      (G := d.G)
      d.G_le_root0_stabilizer
      d.G_le_root1_stabilizer)

theorem owner_witness_not_mem_Sym
    (d : ExactWitnessFourColourEscapeData n ι)
    {H : Subgroup (Equiv.Perm (Fin n))} (hH : H ∈ d.owners) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ σ ∉ Sym d.compiledMap := by
  rcases d.ownerTransport H hH with ⟨σ, hσH, hTransport⟩
  rcases hTransport with ⟨u, v, x, hx, hxσ, hColour⟩
  have hExact : ExactColourRootMembership d.O d.colour :=
    exactColourRootMembership_of_pairwiseDisjoint d.packetDisjoint
  have hσNot :
      σ ∉ Sym
        (incidenceTwoRelationMap d.m
          (colourBit0Root d.O d.colour)
          (colourBit1Root d.O d.colour)) :=
    colourRoot_Sym_escape_of_transport
      (n := n) (m := d.m)
      (O := d.O) (c := d.colour)
      (σ := σ) (u := u) (v := v) (x := x)
      d.n_eq_two_mul d.m_ge_two d.packetMiddleRank hExact hx hxσ hColour
  refine ⟨σ, hσH, ?_⟩
  simpa [compiledMap] using hσNot

theorem owner_not_le_Sym
    (d : ExactWitnessFourColourEscapeData n ι)
    {H : Subgroup (Equiv.Perm (Fin n))} (hH : H ∈ d.owners) :
    ¬ H ≤ Sym d.compiledMap := by
  intro hle
  rcases d.owner_witness_not_mem_Sym hH with ⟨σ, hσH, hσNot⟩
  exact hσNot (hle hσH)

theorem owners_escape
    (d : ExactWitnessFourColourEscapeData n ι) :
    ∀ {H : Subgroup (Equiv.Perm (Fin n))}, H ∈ d.owners →
      ¬ H ≤ Sym d.compiledMap := by
  intro H hH
  exact d.owner_not_le_Sym hH

end ExactWitnessFourColourEscapeData

end PermGroupBoolean.Q2fpf
