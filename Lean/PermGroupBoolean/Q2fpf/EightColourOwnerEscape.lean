import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.FourColourOwnerEscape
import PermGroupBoolean.Q2fpf.IncidenceThreeRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {ι : Type*} {n : ℕ}

/-- Literal three-bit colour labels for packet owners. -/
abbrev Colour3 := Fin 3 → Bool

/-- The public root collecting exactly the owners whose chosen literal bit is
`true`. -/
def colour3BitRoot
    (bit : Fin 3) (O : ι → Set (BoolSeq n)) (c : ι → Colour3) :
    Set (BoolSeq n) :=
  {x | ∃ i : ι, x ∈ O i ∧ c i bit = true}

/-- Owners whose first literal colour bit is `true`. -/
def colour3Bit0Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) : Set (BoolSeq n) :=
  colour3BitRoot 0 O c

/-- Owners whose second literal colour bit is `true`. -/
def colour3Bit1Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) : Set (BoolSeq n) :=
  colour3BitRoot 1 O c

/-- Owners whose third literal colour bit is `true`. -/
def colour3Bit2Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) : Set (BoolSeq n) :=
  colour3BitRoot 2 O c

@[simp] theorem mem_colour3BitRoot
    (bit : Fin 3) (O : ι → Set (BoolSeq n)) (c : ι → Colour3)
    (x : BoolSeq n) :
    x ∈ colour3BitRoot bit O c ↔ ∃ i : ι, x ∈ O i ∧ c i bit = true :=
  Iff.rfl

@[simp] theorem mem_colour3Bit0Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) (x : BoolSeq n) :
    x ∈ colour3Bit0Root O c ↔ ∃ i : ι, x ∈ O i ∧ c i 0 = true :=
  Iff.rfl

@[simp] theorem mem_colour3Bit1Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) (x : BoolSeq n) :
    x ∈ colour3Bit1Root O c ↔ ∃ i : ι, x ∈ O i ∧ c i 1 = true :=
  Iff.rfl

@[simp] theorem mem_colour3Bit2Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) (x : BoolSeq n) :
    x ∈ colour3Bit2Root O c ↔ ∃ i : ι, x ∈ O i ∧ c i 2 = true :=
  Iff.rfl

/-- Exact three-root decoding on packet members: once `x` is known to lie in
`O i`, the three public roots recover the literal bits of `c i`. -/
def ExactColour3RootMembership
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3) : Prop :=
  ∀ ⦃i : ι⦄ ⦃x : BoolSeq n⦄, x ∈ O i →
    (x ∈ colour3Bit0Root O c ↔ c i 0 = true) ∧
      (x ∈ colour3Bit1Root O c ↔ c i 1 = true) ∧
      (x ∈ colour3Bit2Root O c ↔ c i 2 = true)

theorem mem_colour3BitRoot_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (bit : Fin 3) (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colour3BitRoot bit O c ↔ c i bit = true := by
  constructor
  · rintro ⟨j, hj, hjc⟩
    by_cases hji : j = i
    · simpa [hji] using hjc
    · exact False.elim ((Set.disjoint_left.mp (hDisjoint j i hji)) hj hx)
  · intro hci
    exact ⟨i, hx, hci⟩

theorem mem_colour3Bit0Root_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colour3Bit0Root O c ↔ c i 0 = true := by
  simpa [colour3Bit0Root] using
    mem_colour3BitRoot_iff_of_mem_packet 0 hDisjoint hx

theorem mem_colour3Bit1Root_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colour3Bit1Root O c ↔ c i 1 = true := by
  simpa [colour3Bit1Root] using
    mem_colour3BitRoot_iff_of_mem_packet 1 hDisjoint hx

theorem mem_colour3Bit2Root_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colour3Bit2Root O c ↔ c i 2 = true := by
  simpa [colour3Bit2Root] using
    mem_colour3BitRoot_iff_of_mem_packet 2 hDisjoint hx

theorem exactColour3RootMembership_of_pairwiseDisjoint
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hDisjoint : PairwiseDisjointPackets O) :
    ExactColour3RootMembership O c := by
  intro i x hx
  exact ⟨
    mem_colour3Bit0Root_iff_of_mem_packet hDisjoint hx,
    mem_colour3Bit1Root_iff_of_mem_packet hDisjoint hx,
    mem_colour3Bit2Root_iff_of_mem_packet hDisjoint hx⟩

theorem middleRank_colour3BitRoot
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (bit : Fin 3) (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colour3BitRoot bit O c → rank x = m := by
  intro x hx
  rcases hx with ⟨i, hxi, -⟩
  exact hMiddle hxi

theorem middleRank_colour3Bit0Root
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colour3Bit0Root O c → rank x = m := by
  simpa [colour3Bit0Root] using
    middleRank_colour3BitRoot 0 hMiddle

theorem middleRank_colour3Bit1Root
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colour3Bit1Root O c → rank x = m := by
  simpa [colour3Bit1Root] using
    middleRank_colour3BitRoot 1 hMiddle

theorem middleRank_colour3Bit2Root
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colour3Bit2Root O c → rank x = m := by
  simpa [colour3Bit2Root] using
    middleRank_colour3BitRoot 2 hMiddle

private theorem bool_eq_of_true_iff_true
    {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem colour3_eq_of_bits
    {a b : Colour3}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  funext bit
  fin_cases bit
  · simpa using h0
  · simpa using h1
  · simpa using h2

def HasColour3TransportWitness
    (O : ι → Set (BoolSeq n)) (c : ι → Colour3)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ u v : ι, ∃ x : BoolSeq n,
    x ∈ O u ∧ x.rightAct σ ∈ O v ∧ c u ≠ c v

theorem not_mem_colour3Roots_triple_inf_of_transport
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hExact : ExactColour3RootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉
      (relationStabilizer (colour3Bit0Root O c) ⊓
        relationStabilizer (colour3Bit1Root O c)) ⊓
        relationStabilizer (colour3Bit2Root O c) := by
  intro hσ
  have hσ0 : σ ∈ relationStabilizer (colour3Bit0Root O c) := hσ.1.1
  have hσ1 : σ ∈ relationStabilizer (colour3Bit1Root O c) := hσ.1.2
  have hσ2 : σ ∈ relationStabilizer (colour3Bit2Root O c) := hσ.2
  have hu0 : x ∈ colour3Bit0Root O c ↔ c u 0 = true := (hExact hx).1
  have hu1 : x ∈ colour3Bit1Root O c ↔ c u 1 = true := (hExact hx).2.1
  have hu2 : x ∈ colour3Bit2Root O c ↔ c u 2 = true := (hExact hx).2.2
  have hv0 : x.rightAct σ ∈ colour3Bit0Root O c ↔ c v 0 = true := (hExact hxσ).1
  have hv1 : x.rightAct σ ∈ colour3Bit1Root O c ↔ c v 1 = true := (hExact hxσ).2.1
  have hv2 : x.rightAct σ ∈ colour3Bit2Root O c ↔ c v 2 = true := (hExact hxσ).2.2
  have hbit0 : c u 0 = c v 0 := by
    apply bool_eq_of_true_iff_true
    exact hu0.symm.trans ((hσ0 x).trans hv0)
  have hbit1 : c u 1 = c v 1 := by
    apply bool_eq_of_true_iff_true
    exact hu1.symm.trans ((hσ1 x).trans hv1)
  have hbit2 : c u 2 = c v 2 := by
    apply bool_eq_of_true_iff_true
    exact hu2.symm.trans ((hσ2 x).trans hv2)
  exact hColour (colour3_eq_of_bits hbit0 hbit1 hbit2)

theorem colour3Root_escape_of_transport
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hExact : ExactColour3RootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colour3Bit0Root O c) ∨
      σ ∉ relationStabilizer (colour3Bit1Root O c) ∨
      σ ∉ relationStabilizer (colour3Bit2Root O c) := by
  by_cases hσ0 : σ ∈ relationStabilizer (colour3Bit0Root O c)
  · right
    by_cases hσ1 : σ ∈ relationStabilizer (colour3Bit1Root O c)
    · right
      intro hσ2
      exact not_mem_colour3Roots_triple_inf_of_transport hExact hx hxσ hColour
        ⟨⟨hσ0, hσ1⟩, hσ2⟩
    · exact Or.inl hσ1
  · exact Or.inl hσ0

theorem colour3Root_escape_of_transport_of_pairwiseDisjoint
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hDisjoint : PairwiseDisjointPackets O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colour3Bit0Root O c) ∨
      σ ∉ relationStabilizer (colour3Bit1Root O c) ∨
      σ ∉ relationStabilizer (colour3Bit2Root O c) := by
  exact colour3Root_escape_of_transport
    (exactColour3RootMembership_of_pairwiseDisjoint hDisjoint) hx hxσ hColour

theorem colour3Root_Sym_escape_of_transport
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColour3RootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ Sym
      (incidenceThreeRelationMap (n := n) m
        (colour3Bit0Root O c) (colour3Bit1Root O c) (colour3Bit2Root O c)) := by
  intro hσ
  have hσRoots :
      σ ∈
        (relationStabilizer (colour3Bit0Root O c) ⊓
          relationStabilizer (colour3Bit1Root O c)) ⊓
          relationStabilizer (colour3Bit2Root O c) :=
    Sym_incidenceThreeRelationMap_le_relationStabilizer_triple_inf
      (n := n) (m := m)
      (R0 := colour3Bit0Root O c)
      (R1 := colour3Bit1Root O c)
      (R2 := colour3Bit2Root O c)
      hn hm
      (middleRank_colour3Bit0Root (c := c) hMiddle)
      (middleRank_colour3Bit1Root (c := c) hMiddle)
      (middleRank_colour3Bit2Root (c := c) hMiddle)
      hσ
  exact not_mem_colour3Roots_triple_inf_of_transport hExact hx hxσ hColour hσRoots

theorem colour3Root_Sym_escape_of_transport_of_pairwiseDisjoint
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hDisjoint : PairwiseDisjointPackets O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ Sym
      (incidenceThreeRelationMap (n := n) m
        (colour3Bit0Root O c) (colour3Bit1Root O c) (colour3Bit2Root O c)) := by
  exact colour3Root_Sym_escape_of_transport hn hm hMiddle
    (exactColour3RootMembership_of_pairwiseDisjoint hDisjoint) hx hxσ hColour

theorem finiteOwners_pointwise_colour3Root_Sym_escape
    {m : ℕ} (owners : Finset (Equiv.Perm (Fin n)))
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColour3RootMembership O c)
    (hWitness : ∀ σ ∈ owners, HasColour3TransportWitness O c σ) :
    ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ owners →
      σ ∉ Sym
        (incidenceThreeRelationMap (n := n) m
          (colour3Bit0Root O c) (colour3Bit1Root O c) (colour3Bit2Root O c)) := by
  intro σ hσ
  rcases hWitness σ hσ with ⟨u, v, x, hx, hxσ, hColour⟩
  exact colour3Root_Sym_escape_of_transport hn hm hMiddle hExact hx hxσ hColour

theorem finiteOwners_disjoint_colour3Root_Sym
    {m : ℕ} (owners : Finset (Equiv.Perm (Fin n)))
    {O : ι → Set (BoolSeq n)} {c : ι → Colour3}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColour3RootMembership O c)
    (hWitness : ∀ σ ∈ owners, HasColour3TransportWitness O c σ) :
    Disjoint
      (owners : Set (Equiv.Perm (Fin n)))
      ((Sym
        (incidenceThreeRelationMap (n := n) m
          (colour3Bit0Root O c) (colour3Bit1Root O c) (colour3Bit2Root O c))) :
        Set (Equiv.Perm (Fin n))) := by
  refine Set.disjoint_left.2 ?_
  intro σ hσOwners hσSym
  exact (finiteOwners_pointwise_colour3Root_Sym_escape
    (m := m) owners hn hm hMiddle hExact hWitness hσOwners) hσSym

/-- Honest exact-witness adapter for the eight-colour owner-escape route.

It exposes finite packet owners `ι`, middle-rank packet facts, literal owner
colours, explicit `G`-stability data for the three public roots, and finite
owner subgroup witnesses carrying concrete transport permutations. -/
structure ExactWitnessEightColourEscapeData
    (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  m : ℕ
  O : ι → Set (BoolSeq n)
  colour : ι → Colour3
  n_eq_two_mul : n = 2 * m
  m_ge_two : 2 ≤ m
  packetMiddleRank : PacketFamilyMiddleRank m O
  packetDisjoint : PairwiseDisjointPackets O
  G : Subgroup (Equiv.Perm (Fin n))
  G_le_root0_stabilizer : G ≤ relationStabilizer (colour3Bit0Root O colour)
  G_le_root1_stabilizer : G ≤ relationStabilizer (colour3Bit1Root O colour)
  G_le_root2_stabilizer : G ≤ relationStabilizer (colour3Bit2Root O colour)
  owners : Finset (Subgroup (Equiv.Perm (Fin n)))
  ownerTransport :
    ∀ H : Subgroup (Equiv.Perm (Fin n)), H ∈ owners →
      ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ HasColour3TransportWitness O colour σ

namespace ExactWitnessEightColourEscapeData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compiled incidence map produced from the three literal colour roots. -/
noncomputable def compiledMap
    (d : ExactWitnessEightColourEscapeData n ι) :
    BoolSeq n → BoolSeq n :=
  incidenceThreeRelationMap d.m
    (colour3Bit0Root d.O d.colour)
    (colour3Bit1Root d.O d.colour)
    (colour3Bit2Root d.O d.colour)

theorem compiledMap_fixedPointFree
    (d : ExactWitnessEightColourEscapeData n ι) :
    FixedPointFree d.compiledMap := by
  simpa [compiledMap] using
    (incidenceThreeRelationMap_fixedPointFree
      (n := n) (m := d.m)
      (R0 := colour3Bit0Root d.O d.colour)
      (R1 := colour3Bit1Root d.O d.colour)
      (R2 := colour3Bit2Root d.O d.colour)
      d.n_eq_two_mul d.m_ge_two)

theorem compiledMap_isGMap
    (d : ExactWitnessEightColourEscapeData n ι) :
    IsGMap d.G d.compiledMap := by
  simpa [compiledMap] using
    (incidenceThreeRelationMap_isGMap
      (n := n) (m := d.m)
      (R0 := colour3Bit0Root d.O d.colour)
      (R1 := colour3Bit1Root d.O d.colour)
      (R2 := colour3Bit2Root d.O d.colour)
      (G := d.G)
      d.G_le_root0_stabilizer
      d.G_le_root1_stabilizer
      d.G_le_root2_stabilizer)

theorem owner_witness_not_mem_Sym
    (d : ExactWitnessEightColourEscapeData n ι)
    {H : Subgroup (Equiv.Perm (Fin n))} (hH : H ∈ d.owners) :
    ∃ σ : Equiv.Perm (Fin n), σ ∈ H ∧ σ ∉ Sym d.compiledMap := by
  rcases d.ownerTransport H hH with ⟨σ, hσH, hTransport⟩
  rcases hTransport with ⟨u, v, x, hx, hxσ, hColour⟩
  have hσNot :
      σ ∉ Sym
        (incidenceThreeRelationMap d.m
          (colour3Bit0Root d.O d.colour)
          (colour3Bit1Root d.O d.colour)
          (colour3Bit2Root d.O d.colour)) :=
    colour3Root_Sym_escape_of_transport_of_pairwiseDisjoint
      (n := n) (m := d.m)
      (O := d.O) (c := d.colour)
      (σ := σ) (u := u) (v := v) (x := x)
      d.n_eq_two_mul d.m_ge_two d.packetMiddleRank d.packetDisjoint
      hx hxσ hColour
  refine ⟨σ, hσH, ?_⟩
  simpa [compiledMap] using hσNot

theorem owner_not_le_Sym
    (d : ExactWitnessEightColourEscapeData n ι)
    {H : Subgroup (Equiv.Perm (Fin n))} (hH : H ∈ d.owners) :
    ¬ H ≤ Sym d.compiledMap := by
  intro hle
  rcases d.owner_witness_not_mem_Sym hH with ⟨σ, hσH, hσNot⟩
  exact hσNot (hle hσH)

theorem owners_escape
    (d : ExactWitnessEightColourEscapeData n ι) :
    ∀ {H : Subgroup (Equiv.Perm (Fin n))}, H ∈ d.owners →
      ¬ H ≤ Sym d.compiledMap := by
  intro H hH
  exact d.owner_not_le_Sym hH

end ExactWitnessEightColourEscapeData

end PermGroupBoolean.Q2fpf
