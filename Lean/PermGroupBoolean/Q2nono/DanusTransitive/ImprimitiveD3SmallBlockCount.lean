import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD3Assembly

/-!
# The actual D3 endpoints at seven and eight blocks

The cardinality argument below is structural.  After isolating the small finite
arithmetic fact saying which incidence profiles are nondegenerate, good triples
are identified with a triangular sigma type: choose a positive, non-total number
of full blocks, and then choose the number of singleton blocks.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open D3Incidence
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- The group-independent version of the good-profile index. -/
def PureGoodProfileIndexD3 (s : Nat) :=
  {t : Fin (s + 1) × Fin (s + 1) × Fin (s + 1) //
    (t.1 : Nat) + (t.2.1 : Nat) + (t.2.2 : Nat) = s ∧
    (0 < (t.2.1 : Nat) ∨ (0 < (t.1 : Nat) ∧ 0 < (t.2.2 : Nat))) ∧
    ProfileD3IncidenceNondegenerate s t.1 t.2.1}

noncomputable instance pureGoodProfileIndexD3Fintype (s : Nat) :
    Fintype (PureGoodProfileIndexD3 s) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- Replacing the actual block count by a specified numeral changes no data. -/
def goodProfileIndexD3EquivPure
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) (s : Nat)
    (hs : blockCount G himp = s) :
    GoodProfileIndexD3 G himp ≃ PureGoodProfileIndexD3 s := by
  subst s
  exact Equiv.refl _

private theorem incidenceMasterD3_of_two_le
    (N a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ N) :
    9 * a * (N - 1) * differentPairChooseCountD3 N a b =
      (9 * a * (a - 1) + 6 * a * b + b * (b - 1)) *
        samePairChooseCountD3 N a b := by
  have hN : 2 ≤ N := by omega
  have hA : (N - 1) * (N - 2).choose (a - 2) =
      (N - 1).choose (a - 1) * (a - 1) := by
    have h := Nat.succ_mul_choose_eq (N - 2) (a - 2)
    rw [show (N - 2).succ = N - 1 by omega,
      show (a - 2).succ = a - 1 by omega] at h
    exact h
  have hB : (N - 2).choose (a - 1) * (N - 1) =
      (N - 1).choose (a - 1) * (N - a) := by
    have h := Nat.choose_mul_succ_eq (N - 2) (a - 1)
    rw [show N - 2 + 1 = N - 1 by omega,
      show N - 1 - (a - 1) = N - a by omega] at h
    exact h
  have hD : (N - a) * (N - a - 1).choose (b - 1) =
      (N - a).choose b * b := by
    have h := Nat.succ_mul_choose_eq (N - a - 1) (b - 1)
    rw [show (N - a - 1).succ = N - a by omega,
      show (b - 1).succ = b by omega] at h
    exact h
  have hC : (N - 2).choose a * a =
      (N - 2).choose (a - 1) * (N - a - 1) := by
    have h := Nat.choose_succ_right_eq (N - 2) (a - 1)
    rw [show a - 1 + 1 = a by omega,
      show N - 2 - (a - 1) = N - a - 1 by omega] at h
    exact h
  have hE : (N - a - 1) * (N - a - 2).choose (b - 2) =
      (N - a - 1).choose (b - 1) * (b - 1) := by
    have h := Nat.succ_mul_choose_eq (N - a - 2) (b - 2)
    rw [show (N - a - 2).succ = N - a - 1 by omega,
      show (b - 2).succ = b - 1 by omega] at h
    exact h
  have hp1 : 3 ^ b = 3 * 3 ^ (b - 1) := by
    calc
      3 ^ b = 3 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (b - 1) := by rw [pow_add]; ring
  have hp2 : 3 ^ b = 9 * 3 ^ (b - 2) := by
    calc
      3 ^ b = 3 ^ ((b - 2) + 2) := by congr 1; omega
      _ = 9 * 3 ^ (b - 2) := by rw [pow_add]; ring
  have hFF :
      9 * a * (N - 1) *
          ((N - 2).choose (a - 2) * (N - a).choose b * 3 ^ b) =
        9 * a * (a - 1) *
          ((N - 1).choose (a - 1) * (N - a).choose b * 3 ^ b) := by
    calc
      _ = 9 * a * ((N - 1) * (N - 2).choose (a - 2)) *
          ((N - a).choose b * 3 ^ b) := by ring
      _ = _ := by rw [hA]; ring
  have hFS :
      9 * a * (N - 1) *
          (2 * ((N - 2).choose (a - 1) *
            (N - a - 1).choose (b - 1) * 3 ^ (b - 1))) =
        6 * a * b *
          ((N - 1).choose (a - 1) * (N - a).choose b * 3 ^ b) := by
    rw [hp1]
    calc
      _ = 18 * a * ((N - 2).choose (a - 1) * (N - 1)) *
          ((N - a - 1).choose (b - 1) * 3 ^ (b - 1)) := by ring
      _ = 18 * a * ((N - 1).choose (a - 1) * (N - a)) *
          ((N - a - 1).choose (b - 1) * 3 ^ (b - 1)) := by rw [hB]
      _ = 18 * a * (N - 1).choose (a - 1) *
          ((N - a) * (N - a - 1).choose (b - 1)) * 3 ^ (b - 1) := by ring
      _ = _ := by rw [hD]; ring
  have hSS :
      9 * a * (N - 1) *
          ((N - 2).choose a * (N - 2 - a).choose (b - 2) * 3 ^ (b - 2)) =
        b * (b - 1) *
          ((N - 1).choose (a - 1) * (N - a).choose b * 3 ^ b) := by
    rw [hp2]
    have hsub : N - 2 - a = N - a - 2 := by omega
    rw [hsub]
    calc
      _ = 9 * ((N - 2).choose a * a) * (N - 1) *
          ((N - a - 2).choose (b - 2) * 3 ^ (b - 2)) := by ring
      _ = 9 * ((N - 2).choose (a - 1) * (N - a - 1)) * (N - 1) *
          ((N - a - 2).choose (b - 2) * 3 ^ (b - 2)) := by rw [hC]
      _ = 9 * ((N - 2).choose (a - 1) * (N - 1)) *
          ((N - a - 1) * (N - a - 2).choose (b - 2)) *
          3 ^ (b - 2) := by ring
      _ = 9 * ((N - 1).choose (a - 1) * (N - a)) *
          ((N - a - 1).choose (b - 1) * (b - 1)) *
          3 ^ (b - 2) := by rw [hB, hE]
      _ = 9 * (N - 1).choose (a - 1) *
          ((N - a) * (N - a - 1).choose (b - 1)) *
          (b - 1) * 3 ^ (b - 2) := by ring
      _ = _ := by rw [hD]; ring
  simp only [differentPairChooseCountD3, samePairChooseCountD3,
    if_pos ha, if_pos (show 1 ≤ a ∧ 1 ≤ b from ⟨by omega, by omega⟩), if_pos hb]
  calc
    _ = 9 * a * (N - 1) *
          ((N - 2).choose (a - 2) * (N - a).choose b * 3 ^ b) +
        9 * a * (N - 1) *
          (2 * ((N - 2).choose (a - 1) *
            (N - a - 1).choose (b - 1) * 3 ^ (b - 1))) +
        9 * a * (N - 1) *
          ((N - 2).choose a * (N - 2 - a).choose (b - 2) * 3 ^ (b - 2)) := by ring
    _ = _ := by rw [hFF, hFS, hSS]; ring

theorem incidenceNondegenerateD3_of_two_le_of_b_le_six
    (N a b : Nat) (ha : 2 ≤ a) (hb : b ≤ 6)
    (hab : a + b ≤ N) (haN : a < N) :
    ProfileD3IncidenceNondegenerate N a b := by
  refine ⟨by omega, ?_⟩
  have hspos : 0 < samePairChooseCountD3 N a b := by
    unfold samePairChooseCountD3
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (pow_pos (by omega) _)
  intro heq
  by_cases hb2 : 2 ≤ b
  · have hm := incidenceMasterD3_of_two_le N a b ha hb2 hab
    rw [← heq] at hm
    have hc : 9 * a * (N - 1) =
        9 * a * (a - 1) + 6 * a * b + b * (b - 1) :=
      Nat.eq_of_mul_eq_mul_right hspos (by simpa [mul_assoc] using hm)
    have hba : b < 3 * a + 1 := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ N from by omega),
      Nat.sub_add_cancel (show 1 ≤ a from by omega),
      Nat.sub_add_cancel (show 1 ≤ b from by omega)]
  · have hbsmall : b = 0 ∨ b = 1 := by omega
    rcases hbsmall with rfl | rfl
    · simp only [samePairChooseCountD3, differentPairChooseCountD3,
        Nat.choose_zero_right, pow_zero, mul_one, if_neg (by omega : ¬2 ≤ (0 : Nat)),
        if_pos ha, if_neg (by omega : ¬(1 ≤ a ∧ 1 ≤ (0 : Nat))), add_zero] at heq
      have hpascal := Nat.choose_succ_succ (N - 2) (a - 2)
      rw [show (N - 2).succ = N - 1 by omega,
        show (a - 2).succ = a - 1 by omega] at hpascal
      have hpos := Nat.choose_pos (show a - 1 ≤ N - 2 by omega)
      rw [hpascal] at heq
      omega
    · norm_num [samePairChooseCountD3, differentPairChooseCountD3] at heq
      simp only [if_pos ha, if_pos (show 1 ≤ a by omega)] at heq
      have hpascal := Nat.choose_succ_succ (N - 2) (a - 2)
      rw [show (N - 2).succ = N - 1 by omega,
        show (a - 2).succ = a - 1 by omega] at hpascal
      have hpos := Nat.choose_pos (show a - 1 ≤ N - 2 by omega)
      rw [hpascal] at heq
      have hmul : (N - 2).choose (a - 1) ≤
          (N - 2).choose (a - 1) * (N - a) :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith

theorem incidenceMasterD3_of_a_eq_one
    (N b : Nat) (hb : 2 ≤ b) (hbN : b ≤ N - 1) :
    9 * (N - 1) * differentPairChooseCountD3 N 1 b =
      b * (b + 5) * samePairChooseCountD3 N 1 b := by
  have hN : 3 ≤ N := by omega
  have hB : (N - 1) * (N - 2).choose (b - 1) =
      (N - 1).choose b * b := by
    have h := Nat.succ_mul_choose_eq (N - 2) (b - 1)
    rw [show (N - 2).succ = N - 1 by omega,
      show (b - 1).succ = b by omega] at h
    exact h
  have hC : (N - 2) * (N - 3).choose (b - 2) =
      (N - 2).choose (b - 1) * (b - 1) := by
    have h := Nat.succ_mul_choose_eq (N - 3) (b - 2)
    rw [show (N - 3).succ = N - 2 by omega,
      show (b - 2).succ = b - 1 by omega] at h
    exact h
  have hp1 : 3 ^ b = 3 * 3 ^ (b - 1) := by
    calc
      3 ^ b = 3 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (b - 1) := by rw [pow_add]; ring
  have hp2 : 3 ^ b = 9 * 3 ^ (b - 2) := by
    calc
      3 ^ b = 3 ^ ((b - 2) + 2) := by congr 1; omega
      _ = 9 * 3 ^ (b - 2) := by rw [pow_add]; ring
  norm_num [differentPairChooseCountD3, samePairChooseCountD3, hb]
  simp only [if_pos (show 1 ≤ b by omega)]
  rw [show N - 1 - 1 = N - 2 by omega]
  rw [show N - 2 - 1 = N - 3 by omega]
  calc
    _ = 18 * ((N - 1) * (N - 2).choose (b - 1)) * 3 ^ (b - 1) +
        9 * (N - 1) * ((N - 2) * (N - 3).choose (b - 2)) *
          3 ^ (b - 2) := by ring
    _ = 18 * ((N - 1).choose b * b) * 3 ^ (b - 1) +
        9 * (N - 1) * ((N - 2).choose (b - 1) * (b - 1)) *
          3 ^ (b - 2) := by rw [hB, hC]
    _ = 18 * ((N - 1).choose b * b) * 3 ^ (b - 1) +
        9 * ((N - 1) * (N - 2).choose (b - 1)) * (b - 1) *
          3 ^ (b - 2) := by ring
    _ = 18 * ((N - 1).choose b * b) * 3 ^ (b - 1) +
        9 * ((N - 1).choose b * b) * (b - 1) * 3 ^ (b - 2) := by rw [hB]
    _ = 6 * b * ((N - 1).choose b * (3 * 3 ^ (b - 1))) +
        b * (b - 1) * ((N - 1).choose b * (9 * 3 ^ (b - 2))) := by ring
    _ = 6 * b * ((N - 1).choose b * 3 ^ b) +
        b * (b - 1) * ((N - 1).choose b * 3 ^ b) := by rw [← hp1, ← hp2]
    _ = (6 * b + b * (b - 1)) * ((N - 1).choose b * 3 ^ b) := by ring
    _ = _ := by
      congr 1
      nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]

private theorem incidenceNondegenerateD3_small_frontier
    (N a b : Nat) (hNlo : 6 ≤ N) (hNhi : N ≤ 8) (hab : a + b ≤ N) :
    ProfileD3IncidenceNondegenerate N a b ↔ 0 < a ∧ a < N := by
  constructor
  · rintro ⟨ha, hne⟩
    refine ⟨ha, ?_⟩
    by_contra hnot
    have haeq : a = N := by omega
    have hbeq : b = 0 := by omega
    subst a
    subst b
    apply hne
    have hN2 : 2 ≤ N := by omega
    norm_num [samePairChooseCountD3, differentPairChooseCountD3, hN2]
  · rintro ⟨ha, haN⟩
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
        by_cases hb4 : b ≤ 4
        · nlinarith [Nat.sub_add_cancel (show 1 ≤ N from by omega)]
        · by_cases hb5 : b = 5
          · subst b
            norm_num at hc
            omega
          · have hb6 : 6 ≤ b := by omega
            nlinarith [Nat.sub_add_cancel (show 1 ≤ N from by omega)]
      · have hbsmall : b = 0 ∨ b = 1 := by omega
        rcases hbsmall with rfl | rfl
        · simp [samePairChooseCountD3, differentPairChooseCountD3] at heq
        · norm_num [samePairChooseCountD3, differentPairChooseCountD3] at heq
          nlinarith [Nat.sub_add_cancel (show 1 ≤ N from by omega)]
    · exact incidenceNondegenerateD3_of_two_le_of_b_le_six N a b
        (by omega) (by omega) hab haN

private theorem incidenceNondegenerate_six :
    ∀ a b : Fin 7, (a : Nat) + (b : Nat) ≤ 6 →
      (ProfileD3IncidenceNondegenerate 6 a b ↔ 0 < (a : Nat) ∧ (a : Nat) < 6) := by
  intro a b hab
  exact incidenceNondegenerateD3_small_frontier 6 a b (by omega) (by omega) hab

private theorem incidenceNondegenerate_seven :
    ∀ a b : Fin 8, (a : Nat) + (b : Nat) ≤ 7 →
      (ProfileD3IncidenceNondegenerate 7 a b ↔ 0 < (a : Nat) ∧ (a : Nat) < 7) := by
  intro a b hab
  exact incidenceNondegenerateD3_small_frontier 7 a b (by omega) (by omega) hab

private theorem incidenceNondegenerate_eight :
    ∀ a b : Fin 9, (a : Nat) + (b : Nat) ≤ 8 →
      (ProfileD3IncidenceNondegenerate 8 a b ↔ 0 < (a : Nat) ∧ (a : Nat) < 8) := by
  intro a b hab
  exact incidenceNondegenerateD3_small_frontier 8 a b (by omega) (by omega) hab

/-- Structurally, good profiles are the triangular sigma type obtained by first
choosing `a-1`, then choosing `b`. -/
def pureGoodProfileIndexD3EquivStructural (s : Nat) (hs : 2 ≤ s)
    (hinc : ∀ a b : Fin (s + 1), (a : Nat) + (b : Nat) ≤ s →
      (ProfileD3IncidenceNondegenerate s a b ↔
        0 < (a : Nat) ∧ (a : Nat) < s)) :
    PureGoodProfileIndexD3 s ≃ (Σ i : Fin (s - 1), Fin (s - (i : Nat))) where
  toFun t := by
    have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
      have := t.2.1
      omega
    have ha := (hinc t.1.1 t.1.2.1 hab).1 t.2.2.2
    have hi : (t.1.1 : Nat) - 1 < s - 1 := by omega
    have hj : (t.1.2.1 : Nat) < s - ((t.1.1 : Nat) - 1) := by
      have := t.2.1
      omega
    exact ⟨⟨(t.1.1 : Nat) - 1, hi⟩, ⟨(t.1.2.1 : Nat), hj⟩⟩
  invFun u := by
    let a : Nat := (u.1 : Nat) + 1
    let b : Nat := (u.2 : Nat)
    let c : Nat := s - a - b
    have ha : a < s := by
      dsimp [a]
      omega
    have hab : a + b ≤ s := by
      have hu := u.2.isLt
      dsimp [a, b] at hu ⊢
      omega
    have hc : c < s + 1 := by
      dsimp [c]
      omega
    refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩), ?_⟩
    have hsplit : a + b + c = s := by
      dsimp [c]
      omega
    refine ⟨hsplit, ?_, (hinc ⟨a, by omega⟩ ⟨b, by omega⟩ hab).2 ⟨by
      dsimp [a]
      omega, ha⟩⟩
    by_cases hb : 0 < b
    · exact Or.inl hb
    · right
      constructor
      · dsimp [a]
        omega
      · dsimp [c]
        have hu := u.1.isLt
        omega
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp only
      have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
        have := t.2.1
        omega
      have ha := (hinc t.1.1 t.1.2.1 hab).1 t.2.2.2
      omega
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        simp only
        have hab : (t.1.1 : Nat) + (t.1.2.1 : Nat) ≤ s := by
          have := t.2.1
          omega
        have ha := (hinc t.1.1 t.1.2.1 hab).1 t.2.2.2
        have := t.2.1
        omega
  right_inv u := by
    rcases u with ⟨i, j⟩
    apply Sigma.ext
    · apply Fin.ext
      simp only
      omega
    · simp

/-- There are exactly 20 good actual profiles at six blocks. -/
theorem card_goodProfileIndexD3_of_blockCount_eq_six
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 6) :
    Fintype.card (GoodProfileIndexD3 G himp) = 20 := by
  rw [Fintype.card_congr (goodProfileIndexD3EquivPure G himp 6 hs)]
  rw [Fintype.card_congr (pureGoodProfileIndexD3EquivStructural 6 (by omega)
    incidenceNondegenerate_six)]
  norm_num [Fintype.card_sigma, Fin.sum_univ_succ]

/-- There are exactly 27 good actual profiles at seven blocks. -/
theorem card_goodProfileIndexD3_of_blockCount_eq_seven
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 7) :
    Fintype.card (GoodProfileIndexD3 G himp) = 27 := by
  rw [Fintype.card_congr (goodProfileIndexD3EquivPure G himp 7 hs)]
  rw [Fintype.card_congr (pureGoodProfileIndexD3EquivStructural 7 (by omega)
    incidenceNondegenerate_seven)]
  norm_num [Fintype.card_sigma, Fin.sum_univ_succ]

/-- There are exactly 35 good actual profiles at eight blocks. -/
theorem card_goodProfileIndexD3_of_blockCount_eq_eight
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 8) :
    Fintype.card (GoodProfileIndexD3 G himp) = 35 := by
  rw [Fintype.card_congr (goodProfileIndexD3EquivPure G himp 8 hs)]
  rw [Fintype.card_congr (pureGoodProfileIndexD3EquivStructural 8 (by omega)
    incidenceNondegenerate_eight)]
  norm_num [Fintype.card_sigma, Fin.sum_univ_succ]

/-- At six blocks the sharpened selected-channel estimate gives at most 19
channels, so one of the 20 good profiles is omitted. -/
theorem exists_selected_channels_and_omitted_goodProfileD3_blockCount_six
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 6)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 19 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (profileChannel G himp base u)) → τ ∈ G) ∧
      ∃ t : GoodProfileIndexD3 G himp, t.channelIndex G himp ∉ S := by
  classical
  obtain ⟨S, hS, hr⟩ :=
    exists_selected_profileChannels_d3_card_add_two_le_chainLength
      G himp h3 base hexact
  have hW := blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three_d3
    HB G himp h3
  have hS19 : S.card ≤ 19 := by
    rw [hs] at hW
    omega
  refine ⟨S, hS19, hr, ?_⟩
  by_contra h
  push_neg at h
  let f : GoodProfileIndexD3 G himp → S :=
    fun t => ⟨t.channelIndex G himp, h t⟩
  have hle : Fintype.card (GoodProfileIndexD3 G himp) ≤ S.card := by
    simpa using Fintype.card_le_of_injective f (fun x y hxy =>
      GoodProfileIndexD3.channelIndex_injective G himp
        (congrArg (fun z : S => z.1) hxy))
  rw [card_goodProfileIndexD3_of_blockCount_eq_six G himp hs] at hle
  omega

/-- Actual six-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_six
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 6)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  have hbase : IsGMap G base := by
    intro σ hσ
    exact (show σ ∈ Sym base by simpa [hexact] using hσ)
  obtain ⟨S, _hS, hr, t, htS⟩ :=
    exists_selected_channels_and_omitted_goodProfileD3_blockCount_six
      HB G himp h3 hs base hexact
  let q := profileD3IdentityInsertion G himp base t
  have hqG := profileD3IdentityInsertion_isGMap G himp base hbase t
  have hfix (x : BoolSeq n) : q x = x ↔
      x ∈ ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2 :=
    profileD3IdentityInsertion_fixed_iff G himp base hfpf t x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτR : τ ∈ relationStabilizer
        (ProfileD3 G himp t.1.1 t.1.2.1 t.1.2.2) := by
      have hh := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact hh x
    have hτW := goodProfileD3_stabilizer_le G himp h3 t hτR
    apply hr τ hτW
    intro u hu
    exact mem_Sym_profileChannel_of_d3_insertion G himp base t u
      (fun h => htS (h ▸ hu)) τ hτW hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := goodProfileD3_nonempty G himp h3 t
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hp := (hfix x).1 hx
    obtain ⟨σ, hσ, hne, hm⟩ := goodProfileD3_every_row_moved G himp h3 t x hp
    exact ⟨σ, by simpa [hSym] using hσ, hne, hm⟩

/-- Actual representable six-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_six_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 6)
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
    exact imprimitive_d3_noNo_of_exact_fpf_base_blockCount_six
      HB G himp h3 hs base hexact hfpf
  · exact hNoNo

/-- Actual seven-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_seven
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 7)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  apply imprimitive_d3_noNo_of_exact_fpf_base HB G himp h3 _ base hexact hfpf
  rw [hs, card_goodProfileIndexD3_of_blockCount_eq_seven G himp hs]
  omega

/-- Actual eight-block D3 terminal from an exact fixed-point-free base. -/
theorem imprimitive_d3_noNo_of_exact_fpf_base_blockCount_eight
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 8)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  apply imprimitive_d3_noNo_of_exact_fpf_base HB G himp h3 _ base hexact hfpf
  rw [hs, card_goodProfileIndexD3_of_blockCount_eq_eight G himp hs]
  omega

/-- Actual representable seven-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_seven_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 7)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_d3_noNo_of_large_good_family_HB HB G himp h3 _ hne hrep
  rw [hs, card_goodProfileIndexD3_of_blockCount_eq_seven G himp hs]
  omega

/-- Actual representable eight-block D3 terminal. -/
theorem imprimitive_d3_noNo_of_representable_blockCount_eight_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h3 : (minimalBlock G himp).ncard = 3) (hs : blockCount G himp = 8)
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  apply imprimitive_d3_noNo_of_large_good_family_HB HB G himp h3 _ hne hrep
  rw [hs, card_goodProfileIndexD3_of_blockCount_eq_eight G himp hs]
  omega

end BooleanQ2.DanusTransitive
