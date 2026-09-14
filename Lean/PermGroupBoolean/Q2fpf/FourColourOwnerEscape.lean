import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.IncidenceTwoRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {ι : Type*} {n : ℕ}

/-- Literal two-bit colour labels for packet owners. -/
abbrev Colour := Bool × Bool

/-- All packets in the family lie on the same middle rank `m`. -/
def PacketFamilyMiddleRank
    (m : ℕ) (O : ι → Set (BoolSeq n)) : Prop :=
  ∀ ⦃i : ι⦄ ⦃x : BoolSeq n⦄, x ∈ O i → rank x = m

/-- Honest pairwise-disjointness entry for packet ownership. -/
def PairwiseDisjointPackets
    (O : ι → Set (BoolSeq n)) : Prop :=
  ∀ i j : ι, i ≠ j → Disjoint (O i) (O j)

/-- Honest partition entry for packet ownership on a chosen universe `U`. -/
structure PacketPartitionOn
    (U : Set (BoolSeq n)) (O : ι → Set (BoolSeq n)) : Prop where
  packet_subset : ∀ i : ι, O i ⊆ U
  cover : ∀ ⦃x : BoolSeq n⦄, x ∈ U → ∃ i : ι, x ∈ O i
  unique :
    ∀ ⦃x : BoolSeq n⦄ ⦃i j : ι⦄,
      x ∈ U → x ∈ O i → x ∈ O j → i = j

/-- The public root collecting exactly the owners whose first colour bit is
`true`. -/
def colourBit0Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour) : Set (BoolSeq n) :=
  {x | ∃ i : ι, x ∈ O i ∧ (c i).1 = true}

/-- The public root collecting exactly the owners whose second colour bit is
`true`. -/
def colourBit1Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour) : Set (BoolSeq n) :=
  {x | ∃ i : ι, x ∈ O i ∧ (c i).2 = true}

@[simp] theorem mem_colourBit0Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour) (x : BoolSeq n) :
    x ∈ colourBit0Root O c ↔ ∃ i : ι, x ∈ O i ∧ (c i).1 = true :=
  Iff.rfl

@[simp] theorem mem_colourBit1Root
    (O : ι → Set (BoolSeq n)) (c : ι → Colour) (x : BoolSeq n) :
    x ∈ colourBit1Root O c ↔ ∃ i : ι, x ∈ O i ∧ (c i).2 = true :=
  Iff.rfl

/-- Exact root-membership decoding on packet members: once `x` is known to lie
in `O i`, the two colour roots recover the literal bits of `c i`. -/
def ExactColourRootMembership
    (O : ι → Set (BoolSeq n)) (c : ι → Colour) : Prop :=
  ∀ ⦃i : ι⦄ ⦃x : BoolSeq n⦄, x ∈ O i →
    (x ∈ colourBit0Root O c ↔ (c i).1 = true) ∧
      (x ∈ colourBit1Root O c ↔ (c i).2 = true)

theorem mem_colourBit0Root_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colourBit0Root O c ↔ (c i).1 = true := by
  constructor
  · rintro ⟨j, hj, hjc⟩
    by_cases hji : j = i
    · simpa [hji] using hjc
    · exact False.elim ((Set.disjoint_left.mp (hDisjoint j i hji)) hj hx)
  · intro hci
    exact ⟨i, hx, hci⟩

theorem mem_colourBit1Root_iff_of_mem_packet
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hDisjoint : PairwiseDisjointPackets O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colourBit1Root O c ↔ (c i).2 = true := by
  constructor
  · rintro ⟨j, hj, hjc⟩
    by_cases hji : j = i
    · simpa [hji] using hjc
    · exact False.elim ((Set.disjoint_left.mp (hDisjoint j i hji)) hj hx)
  · intro hci
    exact ⟨i, hx, hci⟩

theorem exactColourRootMembership_of_pairwiseDisjoint
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hDisjoint : PairwiseDisjointPackets O) :
    ExactColourRootMembership O c := by
  intro i x hx
  exact ⟨
    mem_colourBit0Root_iff_of_mem_packet hDisjoint hx,
    mem_colourBit1Root_iff_of_mem_packet hDisjoint hx⟩

namespace PacketPartitionOn

theorem existsUnique_owner
    {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)}
    (hPart : PacketPartitionOn U O)
    {x : BoolSeq n} (hxU : x ∈ U) :
    ∃! i : ι, x ∈ O i := by
  rcases hPart.cover hxU with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact hPart.unique hxU hj hi

theorem mem_colourBit0Root_iff_of_mem_packet
    {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hPart : PacketPartitionOn U O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colourBit0Root O c ↔ (c i).1 = true := by
  have hxU : x ∈ U := hPart.packet_subset i hx
  constructor
  · rintro ⟨j, hj, hjc⟩
    have hji : j = i := hPart.unique hxU hj hx
    simpa [hji] using hjc
  · intro hci
    exact ⟨i, hx, hci⟩

theorem mem_colourBit1Root_iff_of_mem_packet
    {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hPart : PacketPartitionOn U O)
    {i : ι} {x : BoolSeq n} (hx : x ∈ O i) :
    x ∈ colourBit1Root O c ↔ (c i).2 = true := by
  have hxU : x ∈ U := hPart.packet_subset i hx
  constructor
  · rintro ⟨j, hj, hjc⟩
    have hji : j = i := hPart.unique hxU hj hx
    simpa [hji] using hjc
  · intro hci
    exact ⟨i, hx, hci⟩

theorem exactColourRootMembership
    {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hPart : PacketPartitionOn U O) :
    ExactColourRootMembership O c := by
  intro i x hx
  exact ⟨
    hPart.mem_colourBit0Root_iff_of_mem_packet hx,
    hPart.mem_colourBit1Root_iff_of_mem_packet hx⟩

end PacketPartitionOn

theorem middleRank_colourBit0Root
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colourBit0Root O c → rank x = m := by
  intro x hx
  rcases hx with ⟨i, hxi, -⟩
  exact hMiddle hxi

theorem middleRank_colourBit1Root
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hMiddle : PacketFamilyMiddleRank m O) :
    ∀ x : BoolSeq n, x ∈ colourBit1Root O c → rank x = m := by
  intro x hx
  rcases hx with ⟨i, hxi, -⟩
  exact hMiddle hxi

private theorem bool_eq_of_true_iff_true
    {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

def HasColourTransportWitness
    (O : ι → Set (BoolSeq n)) (c : ι → Colour)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ u v : ι, ∃ x : BoolSeq n,
    x ∈ O u ∧ x.rightAct σ ∈ O v ∧ c u ≠ c v

theorem not_mem_colourBitRoots_inf_of_transport
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hExact : ExactColourRootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colourBit0Root O c) ⊓
      relationStabilizer (colourBit1Root O c) := by
  intro hσ
  have hσ0 : σ ∈ relationStabilizer (colourBit0Root O c) := hσ.1
  have hσ1 : σ ∈ relationStabilizer (colourBit1Root O c) := hσ.2
  have hu0 : x ∈ colourBit0Root O c ↔ (c u).1 = true := (hExact hx).1
  have hv0 : x.rightAct σ ∈ colourBit0Root O c ↔ (c v).1 = true := (hExact hxσ).1
  have hu1 : x ∈ colourBit1Root O c ↔ (c u).2 = true := (hExact hx).2
  have hv1 : x.rightAct σ ∈ colourBit1Root O c ↔ (c v).2 = true := (hExact hxσ).2
  have hbit0 : (c u).1 = (c v).1 := by
    apply bool_eq_of_true_iff_true
    exact hu0.symm.trans ((hσ0 x).trans hv0)
  have hbit1 : (c u).2 = (c v).2 := by
    apply bool_eq_of_true_iff_true
    exact hu1.symm.trans ((hσ1 x).trans hv1)
  exact hColour (Prod.ext hbit0 hbit1)

theorem colourRoot_escape_of_transport
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hExact : ExactColourRootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colourBit0Root O c) ∨
      σ ∉ relationStabilizer (colourBit1Root O c) := by
  by_cases hσ0 : σ ∈ relationStabilizer (colourBit0Root O c)
  · right
    intro hσ1
    exact not_mem_colourBitRoots_inf_of_transport hExact hx hxσ hColour
      ⟨hσ0, hσ1⟩
  · exact Or.inl hσ0

theorem colourRoot_escape_of_transport_of_pairwiseDisjoint
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hDisjoint : PairwiseDisjointPackets O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colourBit0Root O c) ∨
      σ ∉ relationStabilizer (colourBit1Root O c) := by
  exact colourRoot_escape_of_transport
    (exactColourRootMembership_of_pairwiseDisjoint hDisjoint) hx hxσ hColour

theorem colourRoot_escape_of_transport_of_partition
    {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hPart : PacketPartitionOn U O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ relationStabilizer (colourBit0Root O c) ∨
      σ ∉ relationStabilizer (colourBit1Root O c) := by
  exact colourRoot_escape_of_transport
    hPart.exactColourRootMembership hx hxσ hColour

theorem colourRoot_Sym_escape_of_transport
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColourRootMembership O c)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c)) := by
  intro hσ
  have hσRoots :
      σ ∈ relationStabilizer (colourBit0Root O c) ⊓
        relationStabilizer (colourBit1Root O c) :=
    Sym_incidenceTwoRelationMap_le_relationStabilizer_inf_relationStabilizer
      (n := n) (m := m)
      (R0 := colourBit0Root O c) (R1 := colourBit1Root O c)
      hn hm
      (middleRank_colourBit0Root (c := c) hMiddle)
      (middleRank_colourBit1Root (c := c) hMiddle)
      hσ
  exact not_mem_colourBitRoots_inf_of_transport hExact hx hxσ hColour hσRoots

theorem colourRoot_Sym_escape_of_transport_of_pairwiseDisjoint
    {m : ℕ} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hDisjoint : PairwiseDisjointPackets O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c)) := by
  exact colourRoot_Sym_escape_of_transport hn hm hMiddle
    (exactColourRootMembership_of_pairwiseDisjoint hDisjoint) hx hxσ hColour

theorem colourRoot_Sym_escape_of_transport_of_partition
    {m : ℕ} {U : Set (BoolSeq n)} {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    {σ : Equiv.Perm (Fin n)} {u v : ι} {x : BoolSeq n}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hPart : PacketPartitionOn U O)
    (hx : x ∈ O u)
    (hxσ : x.rightAct σ ∈ O v)
    (hColour : c u ≠ c v) :
    σ ∉ Sym
      (incidenceTwoRelationMap (n := n) m
        (colourBit0Root O c) (colourBit1Root O c)) := by
  exact colourRoot_Sym_escape_of_transport hn hm hMiddle
    hPart.exactColourRootMembership hx hxσ hColour

theorem finiteOwners_pointwise_colourRoot_Sym_escape
    {m : ℕ} (owners : Finset (Equiv.Perm (Fin n)))
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColourRootMembership O c)
    (hWitness : ∀ σ ∈ owners, HasColourTransportWitness O c σ) :
    ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ owners →
      σ ∉ Sym
        (incidenceTwoRelationMap (n := n) m
          (colourBit0Root O c) (colourBit1Root O c)) := by
  intro σ hσ
  rcases hWitness σ hσ with ⟨u, v, x, hx, hxσ, hColour⟩
  exact colourRoot_Sym_escape_of_transport hn hm hMiddle hExact hx hxσ hColour

theorem finiteOwners_disjoint_colourRoot_Sym
    {m : ℕ} (owners : Finset (Equiv.Perm (Fin n)))
    {O : ι → Set (BoolSeq n)} {c : ι → Colour}
    (hn : n = 2 * m) (hm : 2 ≤ m)
    (hMiddle : PacketFamilyMiddleRank m O)
    (hExact : ExactColourRootMembership O c)
    (hWitness : ∀ σ ∈ owners, HasColourTransportWitness O c σ) :
    Disjoint
      (owners : Set (Equiv.Perm (Fin n)))
      ((Sym
        (incidenceTwoRelationMap (n := n) m
          (colourBit0Root O c) (colourBit1Root O c))) :
        Set (Equiv.Perm (Fin n))) := by
  refine Set.disjoint_left.2 ?_
  intro σ hσOwners hσSym
  exact (finiteOwners_pointwise_colourRoot_Sym_escape
    (m := m) owners hn hm hMiddle hExact hWitness hσOwners) hσSym

end PermGroupBoolean.Q2fpf
