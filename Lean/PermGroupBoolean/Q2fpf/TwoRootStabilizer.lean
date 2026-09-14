import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The literal `bit0 = 1` packet root: exactly `O 2 ∪ O 3`. -/
def packetBit0Root (O : Fin 4 → Set (BoolSeq n)) : Set (BoolSeq n) :=
  O 2 ∪ O 3

/-- The literal `bit1 = 1` packet root: exactly `O 1 ∪ O 3`. -/
def packetBit1Root (O : Fin 4 → Set (BoolSeq n)) : Set (BoolSeq n) :=
  O 1 ∪ O 3

/-- `σ` induces the packet permutation `π` on the indexed packet family `O`
when right action by `σ` moves packet membership exactly from `O i` to
`O (π i)`. -/
def InducesPacketPermutation
    (O : Fin 4 → Set (BoolSeq n))
    (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i : Fin 4, ∀ A : BoolSeq n, A ∈ O i ↔ A.rightAct σ ∈ O (π i)

@[simp] theorem mem_packetBit0Root
    (O : Fin 4 → Set (BoolSeq n)) (A : BoolSeq n) :
    A ∈ packetBit0Root O ↔ A ∈ O 2 ∨ A ∈ O 3 :=
  Iff.rfl

@[simp] theorem mem_packetBit1Root
    (O : Fin 4 → Set (BoolSeq n)) (A : BoolSeq n) :
    A ∈ packetBit1Root O ↔ A ∈ O 1 ∨ A ∈ O 3 :=
  Iff.rfl

theorem mem_packetBit0Root_iff_of_mem_packet
    {O : Fin 4 → Set (BoolSeq n)}
    (hDisjoint : ∀ i j : Fin 4, i ≠ j → Disjoint (O i) (O j))
    {i : Fin 4} {A : BoolSeq n} (hA : A ∈ O i) :
    A ∈ packetBit0Root O ↔ i = 2 ∨ i = 3 := by
  constructor
  · rintro (hA2 | hA3)
    · by_cases hi2 : i = 2
      · exact Or.inl hi2
      · exact False.elim ((Set.disjoint_left.mp (hDisjoint i 2 hi2)) hA hA2)
    · by_cases hi3 : i = 3
      · exact Or.inr hi3
      · exact False.elim ((Set.disjoint_left.mp (hDisjoint i 3 hi3)) hA hA3)
  · rintro (rfl | rfl)
    · exact Or.inl hA
    · exact Or.inr hA

theorem mem_packetBit1Root_iff_of_mem_packet
    {O : Fin 4 → Set (BoolSeq n)}
    (hDisjoint : ∀ i j : Fin 4, i ≠ j → Disjoint (O i) (O j))
    {i : Fin 4} {A : BoolSeq n} (hA : A ∈ O i) :
    A ∈ packetBit1Root O ↔ i = 1 ∨ i = 3 := by
  constructor
  · rintro (hA1 | hA3)
    · by_cases hi1 : i = 1
      · exact Or.inl hi1
      · exact False.elim ((Set.disjoint_left.mp (hDisjoint i 1 hi1)) hA hA1)
    · by_cases hi3 : i = 3
      · exact Or.inr hi3
      · exact False.elim ((Set.disjoint_left.mp (hDisjoint i 3 hi3)) hA hA3)
  · rintro (rfl | rfl)
    · exact Or.inl hA
    · exact Or.inr hA

private theorem fin4_eq_of_packetBit_signatures
    {i j : Fin 4}
    (h0 : (i = 2 ∨ i = 3) ↔ (j = 2 ∨ j = 3))
    (h1 : (i = 1 ∨ i = 3) ↔ (j = 1 ∨ j = 3)) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢

/-- If `σ` induces `π` on four nonempty, pairwise-disjoint packets, and `σ`
stabilizes both literal packet roots `O 2 ∪ O 3` and `O 1 ∪ O 3`, then the
induced packet permutation is trivial. The proof is honest: the two root
membership bits uniquely identify each point of `Fin 4`. -/
theorem packet_perm_eq_one_of_mem_packetBitRoot_stabilizers
    {O : Fin 4 → Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin 4)}
    (hNonempty : ∀ i : Fin 4, (O i).Nonempty)
    (hDisjoint : ∀ i j : Fin 4, i ≠ j → Disjoint (O i) (O j))
    (hInd : InducesPacketPermutation O σ π)
    (hσ0 : σ ∈ relationStabilizer (packetBit0Root O))
    (hσ1 : σ ∈ relationStabilizer (packetBit1Root O)) :
    π = 1 := by
  ext i
  rcases hNonempty i with ⟨A, hA⟩
  have hAπ : A.rightAct σ ∈ O (π i) := (hInd i A).1 hA
  have hbit0 :
      (i = 2 ∨ i = 3) ↔ (π i = 2 ∨ π i = 3) := by
    exact
      (mem_packetBit0Root_iff_of_mem_packet hDisjoint hA).symm.trans
        ((hσ0 A).trans (mem_packetBit0Root_iff_of_mem_packet hDisjoint hAπ))
  have hbit1 :
      (i = 1 ∨ i = 3) ↔ (π i = 1 ∨ π i = 3) := by
    exact
      (mem_packetBit1Root_iff_of_mem_packet hDisjoint hA).symm.trans
        ((hσ1 A).trans (mem_packetBit1Root_iff_of_mem_packet hDisjoint hAπ))
  exact congrArg Fin.val (fin4_eq_of_packetBit_signatures hbit0 hbit1).symm

/-- If the induced packet permutation is the identity, then `σ` stabilizes
each packet individually. -/
theorem mem_relationStabilizer_packet_of_induces_id
    {O : Fin 4 → Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hInd : InducesPacketPermutation O σ 1)
    (i : Fin 4) :
    σ ∈ relationStabilizer (O i) := by
  intro A
  simpa using hInd i A

/-- The identity packet action stabilizes the literal `bit0 = 1` root
`O 2 ∪ O 3`. -/
theorem mem_relationStabilizer_packetBit0Root_of_induces_id
    {O : Fin 4 → Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hInd : InducesPacketPermutation O σ 1) :
    σ ∈ relationStabilizer (packetBit0Root O) := by
  intro A
  constructor
  · rintro (hA2 | hA3)
    · left
      simpa using (hInd 2 A).1 hA2
    · right
      simpa using (hInd 3 A).1 hA3
  · rintro (hA2 | hA3)
    · left
      simpa using (hInd 2 A).2 hA2
    · right
      simpa using (hInd 3 A).2 hA3

/-- The identity packet action stabilizes the literal `bit1 = 1` root
`O 1 ∪ O 3`. -/
theorem mem_relationStabilizer_packetBit1Root_of_induces_id
    {O : Fin 4 → Set (BoolSeq n)}
    {σ : Equiv.Perm (Fin n)}
    (hInd : InducesPacketPermutation O σ 1) :
    σ ∈ relationStabilizer (packetBit1Root O) := by
  intro A
  constructor
  · rintro (hA1 | hA3)
    · left
      simpa using (hInd 1 A).1 hA1
    · right
      simpa using (hInd 3 A).1 hA3
  · rintro (hA1 | hA3)
    · left
      simpa using (hInd 1 A).2 hA1
    · right
      simpa using (hInd 3 A).2 hA3

/-- Left-associated subgroup endpoint:
`P ⊓ relationStabilizer (packetBit0Root O) ⊓ relationStabilizer (packetBit1Root O) = G`,
that is, `((P ⊓ ...) ⊓ ...) = G` in Lean's `⊓` parsing. -/
theorem packetBitRoot_stabilizer_intersection_eq
    {P G : Subgroup (Equiv.Perm (Fin n))}
    (hGP : G ≤ P)
    (ρ : P →* Equiv.Perm (Fin 4))
    (hker : ρ.ker = G.subgroupOf P)
    (O : Fin 4 → Set (BoolSeq n))
    (hNonempty : ∀ i : Fin 4, (O i).Nonempty)
    (hDisjoint : ∀ i j : Fin 4, i ≠ j → Disjoint (O i) (O j))
    (hInd : ∀ p : P, InducesPacketPermutation O p.1 (ρ p)) :
    P ⊓ relationStabilizer (packetBit0Root O) ⊓
        relationStabilizer (packetBit1Root O) = G := by
  apply le_antisymm
  · intro σ hσ
    rcases hσ with ⟨⟨hσP, hσ0⟩, hσ1⟩
    let p : P := ⟨σ, hσP⟩
    have hρid : ρ p = 1 := by
      exact packet_perm_eq_one_of_mem_packetBitRoot_stabilizers
        hNonempty hDisjoint (hInd p) hσ0 hσ1
    have hpKer : p ∈ ρ.ker := by
      simpa using hρid
    have hpG : p ∈ G.subgroupOf P := by
      rw [← hker]
      exact hpKer
    simpa [Subgroup.mem_subgroupOf] using hpG
  · intro σ hσG
    have hσP : σ ∈ P := hGP hσG
    let p : P := ⟨σ, hσP⟩
    have hpG : p ∈ G.subgroupOf P := by
      simpa [Subgroup.mem_subgroupOf] using hσG
    have hpKer : p ∈ ρ.ker := by
      rw [hker]
      exact hpG
    have hρid : ρ p = 1 := by
      simpa using hpKer
    have hIndId : InducesPacketPermutation O σ 1 := by
      intro i A
      simpa [p, hρid] using hInd p i A
    refine ⟨⟨hσP, mem_relationStabilizer_packetBit0Root_of_induces_id hIndId⟩,
      mem_relationStabilizer_packetBit1Root_of_induces_id hIndId⟩

end PermGroupBoolean.Q2fpf
