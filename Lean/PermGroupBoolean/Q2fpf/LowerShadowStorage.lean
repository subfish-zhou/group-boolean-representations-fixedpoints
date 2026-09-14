import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.TwoStorageBankEndpoint

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf
namespace LowerShadowStorage

variable {n : ℕ}

/-- Clear the bit at coordinate `i`. If `x i = true`, this deletes one point of
the support `λ(x)`. -/
def eraseBit (x : BoolSeq n) (i : Fin n) : BoolSeq n :=
  fun j => if j = i then false else x j

@[simp] theorem eraseBit_apply_same (x : BoolSeq n) (i : Fin n) :
    eraseBit x i i = false := by
  simp [eraseBit]

@[simp] theorem eraseBit_apply_ne (x : BoolSeq n) {i j : Fin n} (h : j ≠ i) :
    eraseBit x i j = x j := by
  simp [eraseBit, h]

@[simp] theorem eraseBit_eq_self_of_false {x : BoolSeq n} {i : Fin n}
    (hi : x i = false) :
    eraseBit x i = x := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [eraseBit, hi]
  · simp [eraseBit, hji]

@[simp] theorem lambda_eraseBit (x : BoolSeq n) (i : Fin n) :
    (eraseBit x i).lambda = x.lambda.erase i := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [eraseBit]
  · simp [eraseBit, hji]

/-- Rank/weight of a Boolean sequence. -/
def rank (x : BoolSeq n) : ℕ :=
  x.lambda.card

/-- Weight is an alias for `rank`. -/
abbrev weight (x : BoolSeq n) : ℕ :=
  rank x

@[simp] theorem rank_eq_lambda_card (x : BoolSeq n) :
    rank x = x.lambda.card := rfl

@[simp] theorem weight_eq_rank (x : BoolSeq n) :
    weight x = rank x := rfl

@[simp] theorem weight_eq_lambda_card (x : BoolSeq n) :
    weight x = x.lambda.card := rfl

@[simp] theorem rank_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    rank (x.rightAct σ) = rank x := by
  simp [rank, BoolSeq.lambda_rightAct]

theorem rank_eraseBit_of_true (x : BoolSeq n) (i : Fin n) (hi : x i = true) :
    rank (eraseBit x i) + 1 = rank x := by
  rw [rank, lambda_eraseBit]
  have hmem : i ∈ x.lambda := (BoolSeq.mem_lambda x i).2 hi
  simpa [rank] using (Finset.card_erase_add_one hmem)

theorem rank_lt_of_eraseBit_of_true (x : BoolSeq n) (i : Fin n) (hi : x i = true) :
    rank (eraseBit x i) < rank x := by
  calc
    rank (eraseBit x i) < rank (eraseBit x i) + 1 := Nat.lt_succ_self _
    _ = rank x := rank_eraseBit_of_true x i hi

/-- `y` is obtained from `x` by deleting exactly one true bit. -/
def LowerShadowOf (y x : BoolSeq n) : Prop :=
  ∃ i : Fin n, x i = true ∧ y = eraseBit x i

/-- Pointwise lower shadow of a Boolean sequence. -/
def lowerShadow (x : BoolSeq n) : Set (BoolSeq n) :=
  {y | LowerShadowOf y x}

/-- Lower shadow of a packet/set of parents. -/
def lowerShadowSet (parents : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {y | ∃ x, x ∈ parents ∧ LowerShadowOf y x}

@[simp] theorem mem_lowerShadow {x y : BoolSeq n} :
    y ∈ lowerShadow x ↔ LowerShadowOf y x := Iff.rfl

@[simp] theorem mem_lowerShadowSet {parents : Set (BoolSeq n)} {y : BoolSeq n} :
    y ∈ lowerShadowSet parents ↔ ∃ x, x ∈ parents ∧ LowerShadowOf y x := Iff.rfl

theorem eraseBit_mem_lowerShadow {x : BoolSeq n} {i : Fin n} (hi : x i = true) :
    eraseBit x i ∈ lowerShadow x := by
  exact ⟨i, hi, rfl⟩

theorem mem_lowerShadowSet_of_mem {parents : Set (BoolSeq n)} {x y : BoolSeq n}
    (hx : x ∈ parents) (hshadow : LowerShadowOf y x) :
    y ∈ lowerShadowSet parents := by
  exact ⟨x, hx, hshadow⟩

theorem rank_eq_add_one_of_lowerShadowOf {x y : BoolSeq n}
    (hshadow : LowerShadowOf y x) :
    rank y + 1 = rank x := by
  rcases hshadow with ⟨i, hi, rfl⟩
  exact rank_eraseBit_of_true x i hi

theorem rank_lt_of_lowerShadowOf {x y : BoolSeq n}
    (hshadow : LowerShadowOf y x) :
    rank y < rank x := by
  calc
    rank y < rank y + 1 := Nat.lt_succ_self _
    _ = rank x := rank_eq_add_one_of_lowerShadowOf hshadow

theorem eraseBit_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    eraseBit (x.rightAct σ) i = (eraseBit x (σ i)).rightAct σ := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [eraseBit, BoolSeq.rightAct]
  · have hσ : σ j ≠ σ i := by
      intro hEq
      exact hji (σ.injective hEq)
    simp [eraseBit, BoolSeq.rightAct, hji, hσ]

theorem rightAct_eraseBit (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (eraseBit x i).rightAct σ = eraseBit (x.rightAct σ) (σ⁻¹ i) := by
  simpa using (eraseBit_rightAct x σ (σ⁻¹ i)).symm

theorem lowerShadowOf_rightAct {x y : BoolSeq n}
    (hshadow : LowerShadowOf y x) (σ : Equiv.Perm (Fin n)) :
    LowerShadowOf (y.rightAct σ) (x.rightAct σ) := by
  rcases hshadow with ⟨i, hi, rfl⟩
  refine ⟨σ⁻¹ i, ?_, ?_⟩
  · simpa [BoolSeq.rightAct] using hi
  · simpa using rightAct_eraseBit x σ i

theorem lowerShadowOf_rightAct_iff
    (y x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    LowerShadowOf (y.rightAct σ) (x.rightAct σ) ↔ LowerShadowOf y x := by
  constructor
  · intro hshadow
    have hback := lowerShadowOf_rightAct hshadow σ⁻¹
    simpa [← BoolSeq.rightAct_mul] using hback
  · intro hshadow
    exact lowerShadowOf_rightAct hshadow σ

theorem mem_lowerShadow_rightAct_iff
    (y x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    y.rightAct σ ∈ lowerShadow (x.rightAct σ) ↔ y ∈ lowerShadow x :=
  lowerShadowOf_rightAct_iff y x σ

theorem lowerShadow_rightAct_image (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    lowerShadow (x.rightAct σ) =
      (fun y : BoolSeq n => y.rightAct σ) '' lowerShadow x := by
  ext y
  constructor
  · intro hy
    refine ⟨y.rightAct σ⁻¹, ?_, ?_⟩
    · have hy' : (y.rightAct σ⁻¹).rightAct σ ∈ lowerShadow (x.rightAct σ) := by
        simpa [← BoolSeq.rightAct_mul] using hy
      exact (mem_lowerShadow_rightAct_iff (y.rightAct σ⁻¹) x σ).1 hy'
    · simp [← BoolSeq.rightAct_mul]
  · rintro ⟨z, hz, rfl⟩
    exact (mem_lowerShadow_rightAct_iff z x σ).2 hz

theorem mem_lowerShadowSet_rightAct_iff_of_mem_relationStabilizer
    {parents : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer parents) (y : BoolSeq n) :
    y ∈ lowerShadowSet parents ↔ y.rightAct σ ∈ lowerShadowSet parents := by
  constructor
  · rintro ⟨x, hx, hshadow⟩
    exact ⟨x.rightAct σ, (hσ x).1 hx, lowerShadowOf_rightAct hshadow σ⟩
  · rintro ⟨x, hx, hshadow⟩
    refine ⟨x.rightAct σ⁻¹, ?_, ?_⟩
    · have hxσ : (x.rightAct σ⁻¹).rightAct σ ∈ parents := by
        simpa [← BoolSeq.rightAct_mul] using hx
      exact (hσ (x.rightAct σ⁻¹)).2 hxσ
    · have hback : LowerShadowOf ((y.rightAct σ).rightAct σ⁻¹) (x.rightAct σ⁻¹) :=
        lowerShadowOf_rightAct hshadow σ⁻¹
      simpa [← BoolSeq.rightAct_mul] using hback

theorem mem_relationStabilizer_lowerShadowSet_of_mem_relationStabilizer
    {parents : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer parents) :
    σ ∈ relationStabilizer (lowerShadowSet parents) := by
  intro y
  exact mem_lowerShadowSet_rightAct_iff_of_mem_relationStabilizer hσ y

theorem le_relationStabilizer_lowerShadowSet_of_le_relationStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} {parents : Set (BoolSeq n)}
    (hparents : G ≤ relationStabilizer parents) :
    G ≤ relationStabilizer (lowerShadowSet parents) := by
  intro σ hσ
  exact mem_relationStabilizer_lowerShadowSet_of_mem_relationStabilizer (hparents hσ)

/-- Pointwise uniqueness of a parent extending `y`. -/
def HasUniqueParent (parents : Set (BoolSeq n)) (y : BoolSeq n) : Prop :=
  ∃! x, x ∈ parents ∧ LowerShadowOf y x

/-- Every shadow element of `parents` has a unique parent in `parents`. -/
def UniqueExtension (parents : Set (BoolSeq n)) : Prop :=
  ∀ y, y ∈ lowerShadowSet parents → HasUniqueParent parents y

/-- Decoder picking the unique parent when `y` lies in the lower shadow. -/
noncomputable def decodeParent
    (parents : Set (BoolSeq n))
    (hUnique : UniqueExtension parents)
    (y : BoolSeq n) : BoolSeq n := by
  classical
  by_cases hy : y ∈ lowerShadowSet parents
  · exact Classical.choose (ExistsUnique.exists (hUnique y hy))
  · exact BoolSeq.zero

theorem decodeParent_mem
    {parents : Set (BoolSeq n)}
    (hUnique : UniqueExtension parents)
    {y : BoolSeq n} (hy : y ∈ lowerShadowSet parents) :
    decodeParent parents hUnique y ∈ parents := by
  classical
  unfold decodeParent
  simpa [hy] using
    (Classical.choose_spec (ExistsUnique.exists (hUnique y hy))).1

theorem decodeParent_lowerShadowOf
    {parents : Set (BoolSeq n)}
    (hUnique : UniqueExtension parents)
    {y : BoolSeq n} (hy : y ∈ lowerShadowSet parents) :
    LowerShadowOf y (decodeParent parents hUnique y) := by
  classical
  unfold decodeParent
  simpa [hy] using
    (Classical.choose_spec (ExistsUnique.exists (hUnique y hy))).2

theorem eq_decodeParent_of_mem_of_lowerShadowOf
    {parents : Set (BoolSeq n)}
    (hUnique : UniqueExtension parents)
    {y x : BoolSeq n} (hy : y ∈ lowerShadowSet parents)
    (hx : x ∈ parents) (hshadow : LowerShadowOf y x) :
    x = decodeParent parents hUnique y := by
  exact ExistsUnique.unique (hUnique y hy) ⟨hx, hshadow⟩
    ⟨decodeParent_mem hUnique hy, decodeParent_lowerShadowOf hUnique hy⟩

theorem decodeParent_eq_of_mem_of_lowerShadowOf
    {parents : Set (BoolSeq n)}
    (hUnique : UniqueExtension parents)
    {y x : BoolSeq n} (hy : y ∈ lowerShadowSet parents)
    (hx : x ∈ parents) (hshadow : LowerShadowOf y x) :
    decodeParent parents hUnique y = x :=
  (eq_decodeParent_of_mem_of_lowerShadowOf hUnique hy hx hshadow).symm

theorem decodeParent_congr
    {parents parents' : Set (BoolSeq n)}
    (hParents : parents = parents')
    (hUnique : UniqueExtension parents)
    (hUnique' : UniqueExtension parents')
    (y : BoolSeq n) :
    decodeParent parents hUnique y = decodeParent parents' hUnique' y := by
  subst hParents
  cases Subsingleton.elim hUnique hUnique'
  rfl

/-- Lower shadow attached to one of the four packets indexed by `(bank, code)`. -/
def packetLowerShadow
    (packets : Bool → Bool → Set (BoolSeq n))
    (bank code : Bool) : Set (BoolSeq n) :=
  lowerShadowSet (packets bank code)

/-- Union of the four packet lower shadows. -/
def packetLowerShadowUnion
    (packets : Bool → Bool → Set (BoolSeq n)) : Set (BoolSeq n) :=
  {y | ∃ bank code, y ∈ packetLowerShadow packets bank code}

/-- Pairwise disjointness assumption on the four lower shadows. -/
def PairwiseDisjointPacketLowerShadows
    (packets : Bool → Bool → Set (BoolSeq n)) : Prop :=
  ∀ bank code bank' code', (bank, code) ≠ (bank', code') →
    Disjoint (packetLowerShadow packets bank code)
      (packetLowerShadow packets bank' code')

/-- Every packet supports a unique-extension decoder on its lower shadow. -/
def PacketUniqueExtension
    (packets : Bool → Bool → Set (BoolSeq n)) : Prop :=
  ∀ bank code, UniqueExtension (packets bank code)

@[simp] theorem mem_packetLowerShadow
    {packets : Bool → Bool → Set (BoolSeq n)}
    {bank code : Bool} {y : BoolSeq n} :
    y ∈ packetLowerShadow packets bank code ↔
      ∃ x, x ∈ packets bank code ∧ LowerShadowOf y x := Iff.rfl

@[simp] theorem mem_packetLowerShadowUnion
    {packets : Bool → Bool → Set (BoolSeq n)}
    {y : BoolSeq n} :
    y ∈ packetLowerShadowUnion packets ↔
      ∃ bank code, y ∈ packetLowerShadow packets bank code := Iff.rfl

theorem mem_packetLowerShadow_of_mem_of_lowerShadowOf
    {packets : Bool → Bool → Set (BoolSeq n)}
    {bank code : Bool} {x y : BoolSeq n}
    (hx : x ∈ packets bank code) (hshadow : LowerShadowOf y x) :
    y ∈ packetLowerShadow packets bank code := by
  exact ⟨x, hx, hshadow⟩

theorem mem_packetLowerShadowUnion_of_mem
    {packets : Bool → Bool → Set (BoolSeq n)}
    {bank code : Bool} {y : BoolSeq n}
    (hy : y ∈ packetLowerShadow packets bank code) :
    y ∈ packetLowerShadowUnion packets := by
  exact ⟨bank, code, hy⟩

theorem packetIndex_eq_of_mem_packetLowerShadow
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    {y : BoolSeq n}
    {bank code bank' code' : Bool}
    (hy : y ∈ packetLowerShadow packets bank code)
    (hy' : y ∈ packetLowerShadow packets bank' code') :
    (bank, code) = (bank', code') := by
  by_cases hEq : (bank, code) = (bank', code')
  · exact hEq
  · exact False.elim ((Set.disjoint_left.mp (hDisj bank code bank' code' hEq)) hy hy')

theorem existsUnique_packetIndex_of_mem_packetLowerShadowUnion
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    {y : BoolSeq n} (hy : y ∈ packetLowerShadowUnion packets) :
    ∃! idx : Bool × Bool, y ∈ packetLowerShadow packets idx.1 idx.2 := by
  rcases hy with ⟨bank, code, hybc⟩
  refine ⟨(bank, code), hybc, ?_⟩
  intro idx hidx
  exact (packetIndex_eq_of_mem_packetLowerShadow hDisj hybc hidx).symm

/-- Decode the unique packet index for an element of the shadow union. Outside
the shadow union the value is arbitrary. -/
noncomputable def decodePacketIndex
    (packets : Bool → Bool → Set (BoolSeq n))
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (y : BoolSeq n) : Bool × Bool := by
  classical
  by_cases hy : y ∈ packetLowerShadowUnion packets
  · exact Classical.choose (ExistsUnique.exists
      (existsUnique_packetIndex_of_mem_packetLowerShadowUnion hDisj hy))
  · exact (false, false)

theorem decodePacketIndex_mem
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    {y : BoolSeq n} (hy : y ∈ packetLowerShadowUnion packets) :
    y ∈ packetLowerShadow packets
      (decodePacketIndex packets hDisj y).1
      (decodePacketIndex packets hDisj y).2 := by
  classical
  unfold decodePacketIndex
  simpa [hy] using
    (Classical.choose_spec (ExistsUnique.exists
      (existsUnique_packetIndex_of_mem_packetLowerShadowUnion hDisj hy)))

theorem eq_decodePacketIndex_of_mem_packetLowerShadow
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    {y : BoolSeq n} (hyUnion : y ∈ packetLowerShadowUnion packets)
    {bank code : Bool} (hy : y ∈ packetLowerShadow packets bank code) :
    decodePacketIndex packets hDisj y = (bank, code) := by
  exact ExistsUnique.unique
    (existsUnique_packetIndex_of_mem_packetLowerShadowUnion hDisj hyUnion)
    (decodePacketIndex_mem hDisj hyUnion) hy

theorem eq_decodePacketIndex_of_mem_of_lowerShadowOf
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    {y x : BoolSeq n} (hyUnion : y ∈ packetLowerShadowUnion packets)
    {bank code : Bool}
    (hx : x ∈ packets bank code) (hshadow : LowerShadowOf y x) :
    decodePacketIndex packets hDisj y = (bank, code) :=
  eq_decodePacketIndex_of_mem_packetLowerShadow hDisj hyUnion
    (mem_packetLowerShadow_of_mem_of_lowerShadowOf hx hshadow)

/-- Decode the unique parent attached to the decoded packet index. Outside the
shadow union the value is arbitrary. -/
noncomputable def decodePacketParent
    (packets : Bool → Bool → Set (BoolSeq n))
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (hUnique : PacketUniqueExtension packets)
    (y : BoolSeq n) : BoolSeq n :=
  decodeParent
    (packets (decodePacketIndex packets hDisj y).1
      (decodePacketIndex packets hDisj y).2)
    (hUnique (decodePacketIndex packets hDisj y).1
      (decodePacketIndex packets hDisj y).2)
    y

theorem decodePacketParent_mem
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (hUnique : PacketUniqueExtension packets)
    {y : BoolSeq n} (hy : y ∈ packetLowerShadowUnion packets) :
    decodePacketParent packets hDisj hUnique y ∈
      packets (decodePacketIndex packets hDisj y).1
        (decodePacketIndex packets hDisj y).2 := by
  exact decodeParent_mem
    (hUnique := hUnique (decodePacketIndex packets hDisj y).1
      (decodePacketIndex packets hDisj y).2)
    (y := y)
    (decodePacketIndex_mem hDisj hy)

theorem decodePacketParent_lowerShadowOf
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (hUnique : PacketUniqueExtension packets)
    {y : BoolSeq n} (hy : y ∈ packetLowerShadowUnion packets) :
    LowerShadowOf y (decodePacketParent packets hDisj hUnique y) := by
  exact decodeParent_lowerShadowOf
    (hUnique := hUnique (decodePacketIndex packets hDisj y).1
      (decodePacketIndex packets hDisj y).2)
    (y := y)
    (decodePacketIndex_mem hDisj hy)

theorem decodePacketParent_eq_of_mem_of_lowerShadowOf
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (hUnique : PacketUniqueExtension packets)
    {y x : BoolSeq n} (hyUnion : y ∈ packetLowerShadowUnion packets)
    {bank code : Bool}
    (hx : x ∈ packets bank code) (hshadow : LowerShadowOf y x) :
    decodePacketParent packets hDisj hUnique y = x := by
  have hyPacket : y ∈ lowerShadowSet (packets bank code) :=
    mem_packetLowerShadow_of_mem_of_lowerShadowOf hx hshadow
  have hParent :
      decodeParent (packets bank code) (hUnique bank code) y = x :=
    decodeParent_eq_of_mem_of_lowerShadowOf
      (hUnique := hUnique bank code) hyPacket hx hshadow
  have hParents :
      packets (decodePacketIndex packets hDisj y).1
          (decodePacketIndex packets hDisj y).2 =
        packets bank code := by
    simpa using congrArg (fun idx : Bool × Bool => packets idx.1 idx.2)
      (eq_decodePacketIndex_of_mem_of_lowerShadowOf hDisj hyUnion hx hshadow)
  unfold decodePacketParent
  calc
    decodeParent
        (packets (decodePacketIndex packets hDisj y).1
          (decodePacketIndex packets hDisj y).2)
        (hUnique (decodePacketIndex packets hDisj y).1
          (decodePacketIndex packets hDisj y).2)
        y
      =
        decodeParent (packets bank code) (hUnique bank code) y := by
          exact decodeParent_congr hParents
            (hUnique (decodePacketIndex packets hDisj y).1
              (decodePacketIndex packets hDisj y).2)
            (hUnique bank code) y
    _ = x := hParent

theorem decodePacket_correct_of_mem_of_lowerShadowOf
    {packets : Bool → Bool → Set (BoolSeq n)}
    (hDisj : PairwiseDisjointPacketLowerShadows packets)
    (hUnique : PacketUniqueExtension packets)
    {y x : BoolSeq n} (hyUnion : y ∈ packetLowerShadowUnion packets)
    {bank code : Bool}
    (hx : x ∈ packets bank code) (hshadow : LowerShadowOf y x) :
    decodePacketIndex packets hDisj y = (bank, code) ∧
      decodePacketParent packets hDisj hUnique y = x := by
  exact ⟨
    eq_decodePacketIndex_of_mem_of_lowerShadowOf hDisj hyUnion hx hshadow,
    decodePacketParent_eq_of_mem_of_lowerShadowOf hDisj hUnique hyUnion hx hshadow
  ⟩

end LowerShadowStorage

namespace TwoStorageBankEndpoint

open LowerShadowStorage

variable {n : ℕ}

/-- Lower shadow of one decoded root packet. -/
def rootLowerShadow (d : TwoStorageBankEndpoint n) (bank code : Bool) :
    Set (BoolSeq n) :=
  packetLowerShadow d.decodedRoot bank code

/-- Union of lower shadows of the four decoded root packets. -/
def rootLowerShadowUnion (d : TwoStorageBankEndpoint n) : Set (BoolSeq n) :=
  packetLowerShadowUnion d.decodedRoot

/-- Unique-extension assumption for each decoded root packet. -/
def rootUniqueExtension (d : TwoStorageBankEndpoint n) : Prop :=
  PacketUniqueExtension d.decodedRoot

/-- Pairwise disjointness assumption on the four decoded root lower shadows. -/
def pairwiseDisjointRootLowerShadows (d : TwoStorageBankEndpoint n) : Prop :=
  PairwiseDisjointPacketLowerShadows d.decodedRoot

/-- Decode which root packet a shadow point belongs to. -/
noncomputable def decodeRootLowerShadowIndex
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    (y : BoolSeq n) : Bool × Bool :=
  decodePacketIndex d.decodedRoot hDisj y

/-- Decode the unique root parent attached to a shadow point. -/
noncomputable def decodeRootLowerShadowParent
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    (hUnique : d.rootUniqueExtension)
    (y : BoolSeq n) : BoolSeq n :=
  decodePacketParent d.decodedRoot hDisj hUnique y

theorem decodeRootLowerShadowIndex_mem
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    {y : BoolSeq n} (hy : y ∈ d.rootLowerShadowUnion) :
    y ∈ d.rootLowerShadow
      (d.decodeRootLowerShadowIndex hDisj y).1
      (d.decodeRootLowerShadowIndex hDisj y).2 := by
  simpa [rootLowerShadow, rootLowerShadowUnion, decodeRootLowerShadowIndex] using
    (decodePacketIndex_mem (packets := d.decodedRoot) hDisj
      (by simpa [rootLowerShadowUnion] using hy))

theorem decodeRootLowerShadowParent_mem
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    (hUnique : d.rootUniqueExtension)
    {y : BoolSeq n} (hy : y ∈ d.rootLowerShadowUnion) :
    d.decodeRootLowerShadowParent hDisj hUnique y ∈
      d.decodedRoot (d.decodeRootLowerShadowIndex hDisj y).1
        (d.decodeRootLowerShadowIndex hDisj y).2 := by
  simpa [decodeRootLowerShadowParent, decodeRootLowerShadowIndex] using
    (decodePacketParent_mem (packets := d.decodedRoot) hDisj hUnique
      (by simpa [rootLowerShadowUnion] using hy))

theorem decodeRootLowerShadowParent_lowerShadowOf
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    (hUnique : d.rootUniqueExtension)
    {y : BoolSeq n} (hy : y ∈ d.rootLowerShadowUnion) :
    LowerShadowStorage.LowerShadowOf y
      (d.decodeRootLowerShadowParent hDisj hUnique y) := by
  simpa [decodeRootLowerShadowParent] using
    (decodePacketParent_lowerShadowOf (packets := d.decodedRoot) hDisj hUnique
      (by simpa [rootLowerShadowUnion] using hy))

theorem decodeRootLowerShadow_correct_of_mem_of_lowerShadowOf
    (d : TwoStorageBankEndpoint n)
    (hDisj : d.pairwiseDisjointRootLowerShadows)
    (hUnique : d.rootUniqueExtension)
    {y x : BoolSeq n} {bank code : Bool}
    (hx : x ∈ d.decodedRoot bank code)
    (hshadow : LowerShadowStorage.LowerShadowOf y x) :
    d.decodeRootLowerShadowIndex hDisj y = (bank, code) ∧
      d.decodeRootLowerShadowParent hDisj hUnique y = x := by
  have hyPacket : y ∈ d.rootLowerShadow bank code :=
    mem_packetLowerShadow_of_mem_of_lowerShadowOf hx hshadow
  have hyUnion : y ∈ d.rootLowerShadowUnion :=
    mem_packetLowerShadowUnion_of_mem hyPacket
  simpa [rootLowerShadow, rootLowerShadowUnion,
      decodeRootLowerShadowIndex, decodeRootLowerShadowParent] using
    (decodePacket_correct_of_mem_of_lowerShadowOf
      (packets := d.decodedRoot) hDisj hUnique
      (by simpa [rootLowerShadowUnion] using hyUnion) hx hshadow)

end TwoStorageBankEndpoint

end PermGroupBoolean.Q2fpf
