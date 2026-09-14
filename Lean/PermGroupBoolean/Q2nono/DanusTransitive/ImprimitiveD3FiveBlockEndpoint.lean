import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3SmallBlockCount

/-!
# Five-block endpoint profiles for D3

At five blocks the thirteen profiles with a positive full-block count do not
beat the selected-channel budget.  The missing profiles are the genuine
singleton endpoints `a = 0, b ≥ 2`.  Their same-block pair incidence is zero,
while their different-block incidence is nonzero.  This file extends incidence
recognition to those endpoints and obtains a seventeen-element clean family.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open D3Incidence
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- Boundary-correct same-block incidence.  The usual choose expression uses
`a - 1` and therefore must be guarded at `a = 0`. -/
def endpointSamePairChooseCountD3 (N a b : Nat) : Nat :=
  if 0 < a then samePairChooseCountD3 N a b else 0

/-- Incidence nondegeneracy without the unnecessary positive-full-block guard. -/
def EndpointProfileD3IncidenceNondegenerate (N a b : Nat) : Prop :=
  endpointSamePairChooseCountD3 N a b ≠ differentPairChooseCountD3 N a b

/-- For two points in one block, the choose formula remains valid at the
singleton endpoint `a = 0`: no row can contain both points. -/
theorem pairIncidenceCount_ProfileD3_sameMinimalBlock_choose_endpoint
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
      endpointSamePairChooseCountD3 (blockCount G himp) a b := by
  by_cases ha : 0 < a
  · rw [endpointSamePairChooseCountD3, if_pos ha]
    exact pairIncidenceCount_ProfileD3_sameMinimalBlock_choose
      G himp h3 a b c ha hsplit p q hpq hsame
  · have ha0 : a = 0 := by omega
    subst a
    have hempty : {x : BoolSeq n | x ∈ ProfileD3 G himp 0 b c ∧
        x p = true ∧ x q = true} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, hp, hq⟩
      have hfull := (fullBlock_encodeBlockStateD3_iff_pair_true
        G himp h3 0 b c p q hpq hsame ⟨x, hx⟩).2 ⟨hp, hq⟩
      have hcard := BlockStateChoiceD3.fullBlocks_card
        (encodeBlockStateD3 G himp h3 0 b c ⟨x, hx⟩)
      have hpos : 0 < (BlockStateChoiceD3.fullBlocks
          (encodeBlockStateD3 G himp h3 0 b c ⟨x, hx⟩)).card :=
        Finset.card_pos.mpr ⟨_, hfull⟩
      omega
    unfold pairIncidenceCount endpointSamePairChooseCountD3
    rw [hempty, Set.ncard_empty]
    simp

/-- Endpoint incidence still recovers the same-block relation. -/
theorem pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock_endpoint
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (hnon : EndpointProfileD3IncidenceNondegenerate (blockCount G himp) a b)
    (p q : Fin n) (hpq : p ≠ q) :
    pairIncidenceCount (ProfileD3 G himp a b c) p q =
        endpointSamePairChooseCountD3 (blockCount G himp) a b ↔
      sameMinimalBlock G himp p q := by
  constructor
  · intro hcount
    by_contra hnot
    have hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q := by
      intro heq
      exact hnot ((sameMinimalBlock_iff_minimalBlockOf_eq_D3 G himp p q).2 heq)
    have hd := pairIncidenceCount_ProfileD3_different_eq_differentPairChooseCountD3
      G himp h3 a b c hsplit p q hdiff
    exact hnon (hcount.symm.trans hd)
  · intro hsame
    exact pairIncidenceCount_ProfileD3_sameMinimalBlock_choose_endpoint
      G himp h3 a b c hsplit p q hpq hsame

/-- Every endpoint-nondegenerate profile stabilizer preserves the block system. -/
theorem relationStabilizer_ProfileD3_endpoint_le_blockSystemStabilizer
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (hnon : EndpointProfileD3IncidenceNondegenerate (blockCount G himp) a b) :
    relationStabilizer (ProfileD3 G himp a b c) ≤ blockSystemStabilizer G himp := by
  intro σ hσR
  apply mem_blockSystemStabilizer_of_preserves_sameMinimalBlock_D3 G himp h3 σ
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [sameMinimalBlock_refl]
  · have hσpq : σ p ≠ σ q := fun h => hpq (σ.injective h)
    rw [← pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock_endpoint
      G himp h3 a b c hsplit hnon (σ p) (σ q) hσpq,
      ← pairIncidenceCount_ProfileD3_eq_samePairChooseCountD3_iff_sameMinimalBlock_endpoint
      G himp h3 a b c hsplit hnon p q hpq]
    rw [pairIncidenceCount_eq_of_mem_relationStabilizer
      (ProfileD3 G himp a b c) σ hσR p q]

/-- The endpoint-augmented family: every component has a mover, and its pair
incidence distinguishes same from different blocks. -/
def EndpointGoodProfileIndexD3 (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) :=
  {t : Fin (blockCount G himp + 1) × Fin (blockCount G himp + 1) ×
      Fin (blockCount G himp + 1) //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = blockCount G himp ∧
    (0 < (t.2.1 : Nat) ∨ (0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat))) ∧
    EndpointProfileD3IncidenceNondegenerate (blockCount G himp) t.1 t.2.1}

noncomputable instance endpointGoodProfileIndexD3Fintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (EndpointGoodProfileIndexD3 G himp) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

def PureEndpointGoodProfileIndexD3 (s : Nat) :=
  {t : Fin (s + 1) × Fin (s + 1) × Fin (s + 1) //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = s ∧
    (0 < (t.2.1 : Nat) ∨ (0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat))) ∧
    EndpointProfileD3IncidenceNondegenerate s t.1 t.2.1}

instance pureEndpointGoodProfileIndexD3Fintype (s : Nat) :
    Fintype (PureEndpointGoodProfileIndexD3 s) := by
  unfold PureEndpointGoodProfileIndexD3 EndpointProfileD3IncidenceNondegenerate
    endpointSamePairChooseCountD3 samePairChooseCountD3 differentPairChooseCountD3
  infer_instance

def endpointGoodProfileIndexD3EquivPure
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (s : Nat)
    (hs : blockCount G himp = s) :
    EndpointGoodProfileIndexD3 G himp ≃ PureEndpointGoodProfileIndexD3 s := by
  subst s
  exact Equiv.refl _

/-- Endpoint family members use the same exhaustive channel coordinates. -/
def EndpointGoodProfileIndexD3.channelIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (t : EndpointGoodProfileIndexD3 G himp) : ProfileIndex G himp :=
  (⟨t.1.2.2, by omega⟩, ⟨t.1.2.1, by omega⟩, ⟨0, by omega⟩)

theorem EndpointGoodProfileIndexD3.channelIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Function.Injective (EndpointGoodProfileIndexD3.channelIndex G himp) := by
  intro t u h
  have hc : (t.1.2.2 : Nat) = u.1.2.2 :=
    congrArg Fin.val (congrArg Prod.fst h)
  have hb : (t.1.2.1 : Nat) = u.1.2.1 :=
    congrArg Fin.val (congrArg (fun z => z.2.1) h)
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have ht := t.2.1
    have hu := u.2.1
    omega
  · apply Prod.ext
    · exact Fin.ext hb
    · exact Fin.ext hc

private theorem incidenceNondegenerateD3_two_to_five
    (N a b : Nat) (hNlo : 2 ≤ N) (hNhi : N ≤ 5) (hab : a + b ≤ N) :
    ProfileD3IncidenceNondegenerate N a b ↔
      0 < a ∧ a < N ∧ ¬(N = 5 ∧ a = 1 ∧ b = 4) := by
  constructor
  · rintro ⟨ha, hne⟩
    refine ⟨ha, ?_, ?_⟩
    · by_contra hnot
      have haeq : a = N := by omega
      have hbeq : b = 0 := by omega
      subst a
      subst b
      apply hne
      have hN2 : 2 ≤ N := by omega
      norm_num [samePairChooseCountD3, differentPairChooseCountD3, hN2]
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num [samePairChooseCountD3, differentPairChooseCountD3] at hne
  · rintro ⟨ha, haN, hnotExceptional⟩
    by_cases ha1 : a = 1
    · subst a
      refine ⟨by omega, ?_⟩
      intro heq
      by_cases hb2 : 2 ≤ b
      · have hspos : 0 < samePairChooseCountD3 N 1 b := by
          unfold samePairChooseCountD3
          exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
            (Nat.choose_pos (by omega))) (pow_pos (by omega) _)
        have hm := incidenceMasterD3_of_a_eq_one N b hb2 (by omega)
        rw [← heq] at hm
        have hc : 9 * (N - 1) = b * (b + 5) :=
          Nat.eq_of_mul_eq_mul_right hspos (by simpa [mul_assoc] using hm)
        have hb4 : b ≤ 4 := by omega
        by_cases hb3 : b ≤ 3
        · by_cases hbeq : b = 2
          · subst b
            norm_num at hc
            omega
          · have hbeq : b = 3 := by omega
            subst b
            norm_num at hc
            omega
        · have hbeq : b = 4 := by omega
          have hNeq : N = 5 := by omega
          exact hnotExceptional ⟨hNeq, rfl, hbeq⟩
      · have hbsmall : b = 0 ∨ b = 1 := by omega
        rcases hbsmall with rfl | rfl
        · simp [samePairChooseCountD3, differentPairChooseCountD3] at heq
        · norm_num [samePairChooseCountD3, differentPairChooseCountD3] at heq
          nlinarith [Nat.sub_add_cancel (show 1 ≤ N from by omega)]
    · exact incidenceNondegenerateD3_of_two_le_of_b_le_six N a b
        (by omega) (by omega) hab haN

theorem endpointIncidenceNondegenerateD3_two_to_five
    (N a b : Nat) (hNlo : 2 ≤ N) (hNhi : N ≤ 5) (hab : a + b ≤ N) :
    EndpointProfileD3IncidenceNondegenerate N a b ↔
      (a = 0 ∧ 2 ≤ b) ∨
        (0 < a ∧ a < N ∧ ¬(N = 5 ∧ a = 1 ∧ b = 4)) := by
  by_cases ha : a = 0
  · subst a
    constructor
    · intro hnon
      left
      refine ⟨rfl, ?_⟩
      by_contra hb
      have hbsmall : b = 0 ∨ b = 1 := by omega
      rcases hbsmall with rfl | rfl
      · exact hnon (by norm_num [EndpointProfileD3IncidenceNondegenerate,
          endpointSamePairChooseCountD3, differentPairChooseCountD3])
      · exact hnon (by norm_num [EndpointProfileD3IncidenceNondegenerate,
          endpointSamePairChooseCountD3, differentPairChooseCountD3])
    · rintro (⟨_, hb⟩ | hpos)
      · have hchoose : 0 < (N - 2).choose (b - 2) := Nat.choose_pos (by omega)
        have hpow : 0 < 3 ^ (b - 2) := pow_pos (by omega) _
        unfold EndpointProfileD3IncidenceNondegenerate endpointSamePairChooseCountD3
          differentPairChooseCountD3
        simp only [if_neg (by omega : ¬0 < (0 : Nat)),
          if_neg (by omega : ¬2 ≤ (0 : Nat)),
          if_neg (by omega : ¬(1 ≤ (0 : Nat) ∧ 1 ≤ b)), if_pos hb,
          Nat.choose_zero_right, one_mul, zero_add]
        exact Nat.ne_of_lt (Nat.mul_pos hchoose hpow)
      · omega
  · have hapos : 0 < a := by omega
    rw [EndpointProfileD3IncidenceNondegenerate, endpointSamePairChooseCountD3,
      if_pos hapos]
    constructor
    · intro hne
      exact Or.inr ((incidenceNondegenerateD3_two_to_five N a b hNlo hNhi hab).1
        ⟨hapos, hne⟩)
    · rintro (_ | h)
      · omega
      · exact ((incidenceNondegenerateD3_two_to_five N a b hNlo hNhi hab).2 h).2

def SmallEndpointStructuralIndexD3 (s : Nat) :=
  (Σ i : Fin (s - 1), Fin (s - (i : Nat))) ⊕ Fin (s - 1)

def SmallEndpointStructuralAdmissibleD3 (s : Nat) :
    SmallEndpointStructuralIndexD3 s → Prop
  | Sum.inl u => ¬(s = 5 ∧ (u.1 : Nat) = 0 ∧ (u.2 : Nat) = 4)
  | Sum.inr _ => True

noncomputable instance smallEndpointStructuralIndexD3Fintype (s : Nat) :
    Fintype (SmallEndpointStructuralIndexD3 s) := by
  unfold SmallEndpointStructuralIndexD3
  infer_instance

noncomputable instance smallEndpointStructuralAdmissibleD3Fintype (s : Nat) :
    Fintype {u : SmallEndpointStructuralIndexD3 s //
      SmallEndpointStructuralAdmissibleD3 s u} := by
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

private def encodeSmallEndpointProfileD3
    (s : Nat) (hslo : 2 ≤ s) (hshi : s ≤ 5)
    (t : PureEndpointGoodProfileIndexD3 s) :
    {u : SmallEndpointStructuralIndexD3 s //
      SmallEndpointStructuralAdmissibleD3 s u} := by
  have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
    have := t.2.1
    omega
  have hinc := (endpointIncidenceNondegenerateD3_two_to_five
    s t.1.1 t.1.2.1 hslo hshi hab).1 t.2.2.2
  by_cases ha : (t.1.1 : Nat) = 0
  · have hb : 2 ≤ (t.1.2.1 : Nat) := by
      rcases hinc with h | h
      · exact h.2
      · omega
    refine ⟨Sum.inr ⟨(t.1.2.1 : Nat) - 2, by omega⟩, trivial⟩
  · have hordinary :
        0 < (t.1.1 : Nat) ∧ (t.1.1 : Nat) < s ∧
          ¬(s = 5 ∧ (t.1.1 : Nat) = 1 ∧ (t.1.2.1 : Nat) = 4) := by
      rcases hinc with h | h
      · omega
      · exact h
    let i : Fin (s - 1) := ⟨(t.1.1 : Nat) - 1, by omega⟩
    let j : Fin (s - (i : Nat)) := ⟨(t.1.2.1 : Nat), by
      dsimp [i]
      omega⟩
    refine ⟨Sum.inl ⟨i, j⟩, ?_⟩
    simp only [SmallEndpointStructuralAdmissibleD3]
    rintro ⟨hs, hi, hj⟩
    apply hordinary.2.2
    refine ⟨hs, ?_, hj⟩
    dsimp [i] at hi
    omega

private def decodeSmallEndpointProfileD3
    (s : Nat) (hslo : 2 ≤ s) (hshi : s ≤ 5)
    (u : {u : SmallEndpointStructuralIndexD3 s //
      SmallEndpointStructuralAdmissibleD3 s u}) :
    PureEndpointGoodProfileIndexD3 s := by
  rcases u with ⟨u, hu⟩
  rcases u with u | k
  · let a : Nat := (u.1 : Nat) + 1
    let b : Nat := (u.2 : Nat)
    let c : Nat := s - a - b
    have ha : a < s := by
      have := u.1.isLt
      dsimp [a]
      omega
    have hab : a + b ≤ s := by
      have := u.2.isLt
      dsimp [a, b] at this ⊢
      omega
    have hc : c < s + 1 := by
      dsimp [c]
      omega
    refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩), ?_⟩
    refine ⟨by dsimp [c]; omega, ?_, ?_⟩
    · by_cases hb : 0 < b
      · exact Or.inl hb
      · right
        refine ⟨by dsimp [a]; omega, ?_⟩
        dsimp [c, a]
        omega
    · apply (endpointIncidenceNondegenerateD3_two_to_five s a b hslo hshi hab).2
      right
      refine ⟨by dsimp [a]; omega, ha, ?_⟩
      rintro ⟨hs, ha1, hb4⟩
      exact hu ⟨hs, by dsimp [a] at ha1; omega, hb4⟩
  · let b : Nat := (k : Nat) + 2
    let c : Nat := s - b
    have hb : b ≤ s := by
      have := k.isLt
      dsimp [b]
      omega
    have hc : c < s + 1 := by
      dsimp [c]
      omega
    refine ⟨(⟨0, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩), ?_⟩
    refine ⟨by dsimp [c]; omega, Or.inl (by dsimp [b]; omega), ?_⟩
    apply (endpointIncidenceNondegenerateD3_two_to_five s 0 b hslo hshi (by omega)).2
    exact Or.inl ⟨rfl, by dsimp [b]; omega⟩

private theorem encodeSmallEndpointProfileD3_val_of_eq_zero
    (s : Nat) (hslo : 2 ≤ s) (hshi : s ≤ 5)
    (t : PureEndpointGoodProfileIndexD3 s) (ha : (t.1.1 : Nat) = 0) :
    (encodeSmallEndpointProfileD3 s hslo hshi t).1 =
      Sum.inr ⟨(t.1.2.1 : Nat) - 2, by
        have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
          have := t.2.1
          omega
        have hinc := (endpointIncidenceNondegenerateD3_two_to_five
          s t.1.1 t.1.2.1 hslo hshi hab).1 t.2.2.2
        rcases hinc with h | h <;> omega⟩ := by
  unfold encodeSmallEndpointProfileD3
  split
  · rfl
  · contradiction

private theorem encodeSmallEndpointProfileD3_val_of_ne_zero
    (s : Nat) (hslo : 2 ≤ s) (hshi : s ≤ 5)
    (t : PureEndpointGoodProfileIndexD3 s) (ha : (t.1.1 : Nat) ≠ 0) :
    (encodeSmallEndpointProfileD3 s hslo hshi t).1 =
      Sum.inl ⟨⟨(t.1.1 : Nat) - 1, by
        have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
          have := t.2.1
          omega
        have hinc := (endpointIncidenceNondegenerateD3_two_to_five
          s t.1.1 t.1.2.1 hslo hshi hab).1 t.2.2.2
        rcases hinc with h | h <;> omega⟩,
        ⟨(t.1.2.1 : Nat), by
          have := t.2.1
          have hapos : 0 < (t.1.1 : Nat) := by omega
          change (t.1.2.1 : Nat) < s - ((t.1.1 : Nat) - 1)
          omega⟩⟩ := by
  unfold encodeSmallEndpointProfileD3
  split
  · contradiction
  · rfl

def pureEndpointGoodProfileIndexD3EquivStructural
    (s : Nat) (hslo : 2 ≤ s) (hshi : s ≤ 5) :
    PureEndpointGoodProfileIndexD3 s ≃
      {u : SmallEndpointStructuralIndexD3 s //
        SmallEndpointStructuralAdmissibleD3 s u} where
  toFun := encodeSmallEndpointProfileD3 s hslo hshi
  invFun := decodeSmallEndpointProfileD3 s hslo hshi
  left_inv t := by
    by_cases ha : (t.1.1 : Nat) = 0
    · let v : SmallEndpointStructuralIndexD3 s :=
        Sum.inr ⟨(t.1.2.1 : Nat) - 2, by
          have hinc := (endpointIncidenceNondegenerateD3_two_to_five
            s t.1.1 t.1.2.1 hslo hshi (by have := t.2.1; omega)).1 t.2.2.2
          have hb : 2 ≤ (t.1.2.1 : Nat) := by
            rcases hinc with h | h
            · exact h.2
            · omega
          have := t.2.1
          omega⟩
      have hv : SmallEndpointStructuralAdmissibleD3 s v := trivial
      have henc : encodeSmallEndpointProfileD3 s hslo hshi t = ⟨v, hv⟩ := by
        apply Subtype.ext
        exact encodeSmallEndpointProfileD3_val_of_eq_zero s hslo hshi t ha
      rw [henc]
      apply Subtype.ext
      simp only [decodeSmallEndpointProfileD3]
      dsimp [v]
      apply Prod.ext
      · apply Fin.ext
        change (0 : Nat) = (t.1.1 : Nat)
        exact ha.symm
      · apply Prod.ext
        · apply Fin.ext
          have hinc := (endpointIncidenceNondegenerateD3_two_to_five
            s t.1.1 t.1.2.1 hslo hshi (by have := t.2.1; omega)).1 t.2.2.2
          have hb : 2 ≤ (t.1.2.1 : Nat) := by
            rcases hinc with h | h
            · exact h.2
            · omega
          change (t.1.2.1 : Nat) - 2 + 2 = (t.1.2.1 : Nat)
          omega
        · apply Fin.ext
          have hinc := (endpointIncidenceNondegenerateD3_two_to_five
            s t.1.1 t.1.2.1 hslo hshi (by have := t.2.1; omega)).1 t.2.2.2
          have hb : 2 ≤ (t.1.2.1 : Nat) := by
            rcases hinc with h | h
            · exact h.2
            · omega
          have := t.2.1
          change s - ((t.1.2.1 : Nat) - 2 + 2) = (t.1.2.2 : Nat)
          omega
    · let v : SmallEndpointStructuralIndexD3 s :=
        Sum.inl ⟨⟨(t.1.1 : Nat) - 1, by
          have hinc := (endpointIncidenceNondegenerateD3_two_to_five
            s t.1.1 t.1.2.1 hslo hshi (by have := t.2.1; omega)).1 t.2.2.2
          rcases hinc with h | h <;> omega⟩,
          ⟨(t.1.2.1 : Nat), by
            have := t.2.1
            have hapos : 0 < (t.1.1 : Nat) := by omega
            change (t.1.2.1 : Nat) < s - ((t.1.1 : Nat) - 1)
            omega⟩⟩
      have hv : SmallEndpointStructuralAdmissibleD3 s v := by
        have hval := encodeSmallEndpointProfileD3_val_of_ne_zero s hslo hshi t ha
        dsimp [v]
        rw [← hval]
        exact (encodeSmallEndpointProfileD3 s hslo hshi t).2
      have henc : encodeSmallEndpointProfileD3 s hslo hshi t = ⟨v, hv⟩ := by
        apply Subtype.ext
        exact encodeSmallEndpointProfileD3_val_of_ne_zero s hslo hshi t ha
      rw [henc]
      apply Subtype.ext
      simp only [decodeSmallEndpointProfileD3]
      dsimp [v]
      apply Prod.ext
      · apply Fin.ext
        change (t.1.1 : Nat) - 1 + 1 = (t.1.1 : Nat)
        omega
      · apply Prod.ext
        · apply Fin.ext
          rfl
        · apply Fin.ext
          have := t.2.1
          change s - ((t.1.1 : Nat) - 1 + 1) - (t.1.2.1 : Nat) =
            (t.1.2.2 : Nat)
          omega
  right_inv u := by
    rcases u with ⟨u, hu⟩
    rcases u with u | k
    · rcases u with ⟨i, j⟩
      apply Subtype.ext
      have hval := encodeSmallEndpointProfileD3_val_of_ne_zero s hslo hshi
        (decodeSmallEndpointProfileD3 s hslo hshi ⟨Sum.inl ⟨i, j⟩, hu⟩) (by
          simp only [decodeSmallEndpointProfileD3]
          omega)
      rw [hval]
      apply congrArg Sum.inl
      congr 1
    · apply Subtype.ext
      have hval := encodeSmallEndpointProfileD3_val_of_eq_zero s hslo hshi
        (decodeSmallEndpointProfileD3 s hslo hshi ⟨Sum.inr k, hu⟩) (by
          simp only [decodeSmallEndpointProfileD3])
      rw [hval]
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [decodeSmallEndpointProfileD3]
      omega

def smallEndpointStructuralAdmissibleD3EquivOfNeFive
    (s : Nat) (hs : s ≠ 5) :
    {u : SmallEndpointStructuralIndexD3 s //
      SmallEndpointStructuralAdmissibleD3 s u} ≃
      SmallEndpointStructuralIndexD3 s where
  toFun u := u.1
  invFun u := ⟨u, by
    rcases u with u | k
    · simp only [SmallEndpointStructuralAdmissibleD3]
      exact fun h => hs h.1
    · trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_smallEndpointStructuralAdmissibleD3_of_ne_five
    (s : Nat) (hs : s ≠ 5) :
    Fintype.card {u : SmallEndpointStructuralIndexD3 s //
      SmallEndpointStructuralAdmissibleD3 s u} =
      Fintype.card (SmallEndpointStructuralIndexD3 s) :=
  Fintype.card_congr (smallEndpointStructuralAdmissibleD3EquivOfNeFive s hs)

def fiveBadEndpointStructuralIndexD3 : SmallEndpointStructuralIndexD3 5 :=
  Sum.inl ⟨⟨0, by omega⟩, ⟨4, by norm_num⟩⟩

private theorem smallEndpointStructuralAdmissibleD3_five_iff
    (u : SmallEndpointStructuralIndexD3 5) :
    SmallEndpointStructuralAdmissibleD3 5 u ↔
      u ≠ fiveBadEndpointStructuralIndexD3 := by
  rcases u with u | k
  · rcases u with ⟨i, j⟩
    simp only [SmallEndpointStructuralAdmissibleD3]
    constructor
    · intro h hbad
      have hi := congrArg (fun z : SmallEndpointStructuralIndexD3 5 => match z with
        | Sum.inl z => (z.1 : Nat)
        | Sum.inr _ => 5) hbad
      have hj := congrArg (fun z : SmallEndpointStructuralIndexD3 5 => match z with
        | Sum.inl z => (z.2 : Nat)
        | Sum.inr _ => 5) hbad
      exact h ⟨trivial, by simpa [fiveBadEndpointStructuralIndexD3] using hi,
        by simpa [fiveBadEndpointStructuralIndexD3] using hj⟩
    · rintro hbad ⟨_, hi, hj⟩
      rcases i with ⟨i, hiLt⟩
      change i = 0 at hi
      subst i
      apply hbad
      apply congrArg Sum.inl
      congr 1
      apply Fin.ext
      simpa using hj
  · simp [SmallEndpointStructuralAdmissibleD3, fiveBadEndpointStructuralIndexD3]

private theorem card_smallEndpointStructuralAdmissibleD3_five :
    Fintype.card {u : SmallEndpointStructuralIndexD3 5 //
      SmallEndpointStructuralAdmissibleD3 5 u} = 17 := by
  let e :
      {u : SmallEndpointStructuralIndexD3 5 //
        SmallEndpointStructuralAdmissibleD3 5 u} ≃
      {u : SmallEndpointStructuralIndexD3 5 //
        u ≠ fiveBadEndpointStructuralIndexD3} :=
    { toFun := fun u => ⟨u.1, (smallEndpointStructuralAdmissibleD3_five_iff u.1).1 u.2⟩
      invFun := fun u => ⟨u.1, (smallEndpointStructuralAdmissibleD3_five_iff u.1).2 u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype {u : SmallEndpointStructuralIndexD3 5 //
      u ≠ fiveBadEndpointStructuralIndexD3} :=
    Fintype.ofInjective Subtype.val Subtype.val_injective
  rw [Fintype.card_congr e]
  rw [Fintype.card_subtype_compl
    (fun u : SmallEndpointStructuralIndexD3 5 =>
      u = fiveBadEndpointStructuralIndexD3)]
  have hone :
      Fintype.card {u : SmallEndpointStructuralIndexD3 5 //
        u = fiveBadEndpointStructuralIndexD3} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fiveBadEndpointStructuralIndexD3, rfl⟩, ?_⟩
    intro u
    exact Subtype.ext u.2
  rw [hone]
  norm_num [SmallEndpointStructuralIndexD3, Fintype.card_sigma, Fin.sum_univ_succ]

/-- Exactly seventeen of the nineteen moved five-block components recognize the
block system individually; only `(0,1,4)` and `(1,4,0)` have equal incidences. -/
theorem card_endpointGoodProfileIndexD3_of_blockCount_eq_five
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 5) :
    Fintype.card (EndpointGoodProfileIndexD3 G himp) = 17 := by
  rw [Fintype.card_congr (endpointGoodProfileIndexD3EquivPure G himp 5 hs)]
  rw [Fintype.card_congr (pureEndpointGoodProfileIndexD3EquivStructural 5
    (by omega) (by omega))]
  exact card_smallEndpointStructuralAdmissibleD3_five

/-- Membership in an endpoint component implies membership in its exhaustive
channel. -/
theorem mem_indexedProfile_endpointChannel_of_mem_ProfileD3
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (t : EndpointGoodProfileIndexD3 G himp) {x : BoolSeq n}
    (hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) :
    x ∈ indexedProfile G himp (t.channelIndex G himp) :=
  ⟨hx.2.2.1, hx.2.1, hx.2.2.2⟩

theorem endpointGoodProfileD3_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : EndpointGoodProfileIndexD3 G himp) :
    (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2).Nonempty := by
  classical
  let a : Nat := t.1.1
  let b : Nat := t.1.2.1
  let c : Nat := t.1.2.2
  have ha : a ≤ blockCount G himp := by omega
  have hb : b ≤ blockCount G himp - a := by
    apply Nat.le_sub_of_add_le
    have := t.2.1
    dsimp [a, b]
    omega
  have hp : 0 < Fintype.card (BlockStateChoiceD3 (MinimalBlockIndex G himp) a b) := by
    rw [card_BlockStateChoiceD3]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb))
      (pow_pos (by decide) _)
  let q : BlockStateChoiceD3 (MinimalBlockIndex G himp) a b :=
    Classical.choice (Fintype.card_pos_iff.mp hp)
  exact ⟨decodeBlockStateD3 G himp h3 q,
    decodeBlockStateD3_mem_ProfileD3 G himp h3 a b c t.2.1 q⟩

theorem endpointGoodProfileD3_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : EndpointGoodProfileIndexD3 G himp) :
    ∀ x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2,
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  exact exists_mover_of_ProfileD3_endpoint G himp h3 t.2.2.1 hx

theorem endpointGoodProfileD3_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3)
    (t : EndpointGoodProfileIndexD3 G himp) :
    relationStabilizer (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) ≤
      blockSystemStabilizer G himp :=
  relationStabilizer_ProfileD3_endpoint_le_blockSystemStabilizer
    G himp h3 _ _ _ t.2.1 t.2.2.2

/-- The sharp selected budget leaves one of the seventeen endpoint profiles
clean at five blocks. -/
theorem exists_selected_channels_and_omitted_endpointProfileD3_blockCount_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 5)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 15 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : EndpointGoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S := by
  classical
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  have hW := blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three_d3
    HB G himp h3
  have hS15 : S.card ≤ 15 := by
    rw [hs] at hW
    omega
  refine ⟨S, hS15, hr, ?_⟩
  by_contra h
  push_neg at h
  let f : EndpointGoodProfileIndexD3 G himp → S :=
    fun t => ⟨t.channelIndex G himp, h t⟩
  have hle : Fintype.card (EndpointGoodProfileIndexD3 G himp) ≤ S.card := by
    simpa using Fintype.card_le_of_injective f (fun x y hxy =>
      EndpointGoodProfileIndexD3.channelIndex_injective G himp
        (congrArg (fun z : S => z.1) hxy))
  rw [card_endpointGoodProfileIndexD3_of_blockCount_eq_five G himp hs] at hle
  omega

noncomputable def endpointProfileD3IdentityInsertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : EndpointGoodProfileIndexD3 G himp) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 then x else base x

theorem endpointProfileD3IdentityInsertion_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hbase : IsGMap G base)
    (t : EndpointGoodProfileIndexD3 G himp) :
    IsGMap G (endpointProfileD3IdentityInsertion G himp base t) := by
  classical
  intro σ hσ x
  have hσW := le_blockSystemStabilizer G himp hσ
  have hm (y : BoolSeq n) :
      y.rightAct σ ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 ↔
      y ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
    rw [mem_ProfileD3_iff, mem_ProfileD3_iff]
    simp_rw [ncard_blockClass_rightAct_eq G himp σ hσW y]
  by_cases hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2
  · simp [endpointProfileD3IdentityInsertion, hx, (hm x).2 hx]
  · have hx' := fun h => hx ((hm x).1 h)
    unfold endpointProfileD3IdentityInsertion
    rw [if_neg hx', if_neg hx, hbase σ hσ x]

@[simp] theorem endpointProfileD3IdentityInsertion_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree base)
    (t : EndpointGoodProfileIndexD3 G himp) (x : BoolSeq n) :
    endpointProfileD3IdentityInsertion G himp base t x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
  classical
  by_cases hx : x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2
  · simp [endpointProfileD3IdentityInsertion, hx]
  · simp [endpointProfileD3IdentityInsertion, hx, hfpf x]

theorem mem_Sym_profileChannel_of_endpoint_d3_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (t : EndpointGoodProfileIndexD3 G himp)
    (u : ProfileIndex G himp) (htu : t.channelIndex G himp ≠ u)
    (τ : Equiv.Perm (Fin n)) (hτW : τ ∈ blockSystemStabilizer G himp)
    (hτq : τ ∈ Sym (endpointProfileD3IdentityInsertion G himp base t)) :
    τ ∈ Sym (profileChannel G himp base u) := by
  classical
  intro x
  have hu := mem_indexedProfile_rightAct_iff G himp τ hτW u x
  by_cases hxu : x ∈ indexedProfile G himp u
  · have hxuτ := hu.2 hxu
    have hxt : x ∉ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
      intro hxd
      have hxi := mem_indexedProfile_endpointChannel_of_mem_ProfileD3 G himp t hxd
      exact htu (indexedProfile_eq_index_of_mem G himp hxi hxu)
    have hxtτ : x.rightAct τ ∉ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 := by
      intro hxd
      have hi := mem_indexedProfile_endpointChannel_of_mem_ProfileD3 G himp t hxd
      exact hxt (by
        rw [mem_ProfileD3_iff]
        rw [mem_ProfileD3_iff] at hxd
        simpa only [ncard_blockClass_rightAct_eq G himp τ hτW x] using hxd)
    simpa [profileChannel, endpointProfileD3IdentityInsertion, hxu, hxuτ, hxt, hxtτ]
      using hτq x
  · have hxuτ : x.rightAct τ ∉ indexedProfile G himp u := fun h => hxu (hu.1 h)
    simp only [profileChannel, if_neg hxuτ, if_neg hxu]
    funext i
    rfl

/-- Actual five-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 5)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, _hS, hr, t, htS⟩ :=
    exists_selected_channels_and_omitted_endpointProfileD3_blockCount_five
      HB G himp h3 hs base hexact
  let q := endpointProfileD3IdentityInsertion G himp base t
  have hqG := endpointProfileD3IdentityInsertion_isGMap G himp base hbase t
  have hfix (x : BoolSeq n) : q x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 :=
    endpointProfileD3IdentityInsertion_fixed_iff G himp base hfpf t x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτR : τ ∈ relationStabilizer
        (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) := by
      have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact hh x
    have hτW := endpointGoodProfileD3_stabilizer_le G himp h3 t hτR
    apply hr τ hτW
    intro u hu
    exact mem_Sym_profileChannel_of_endpoint_d3_insertion G himp base t u
      (fun h => htS (h ▸ hu)) τ hτW hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := endpointGoodProfileD3_nonempty G himp h3 t
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hp := (hfix x).1 hx
    obtain ⟨σ, hσ, hne, hm⟩ := endpointGoodProfileD3_every_row_moved G himp h3 t x hp
    exact ⟨σ, by simpa [hSym] using hσ, hne, hm⟩

/-- Actual representable five-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_five_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 5)
    (_hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_d3_noNo_of_exact_fpf_base_blockCount_five
      HB G himp h3 hs base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
