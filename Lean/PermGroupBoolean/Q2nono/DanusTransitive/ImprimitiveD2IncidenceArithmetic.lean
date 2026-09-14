import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2DifferentCount

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

/-- The choose-form count for a pair in one two-point block. -/
def samePairChooseCount (s a b : Nat) : Nat :=
  (s - 1).choose a * (s - 1 - a).choose b * 2 ^ b

/-- The choose-form count for a pair in distinct two-point blocks.
The guards are essential: when there are fewer than one (respectively two)
singleton blocks, the corresponding component is empty; truncated subtraction
in an unguarded `choose (b-k)` expression would instead create a spurious term. -/
def differentPairChooseCount (s a b : Nat) : Nat :=
  (s - 2).choose a * (s - 2 - a).choose b * 2 ^ b +
  (if 1 ≤ b then
    2 * ((s - 2).choose a * (s - 2 - a).choose (b - 1) * 2 ^ (b - 1))
  else 0) +
  (if 2 ≤ b then
    (s - 2).choose a * (s - 2 - a).choose (b - 2) * 2 ^ (b - 2)
  else 0)

/-- The actual same-block incidence count, in the arithmetic spelling used by
the nondegeneracy lemmas. -/
theorem pairIncidenceCount_Profile_sameMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hpq : p ≠ q) (hsame : sameMinimalBlock G himp p q) :
    pairIncidenceCount (Profile G himp a b c) p q =
      samePairChooseCount (blockCount G himp) a b := by
  exact pairIncidenceCount_Profile_sameMinimalBlock_choose
    G himp h2 a b c hsplit p q hpq hsame

/-- The actual different-block incidence count agrees with the guarded
arithmetic formula for every number of singleton blocks. -/
theorem pairIncidenceCount_Profile_differentMinimalBlock_guarded
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) (a b c : Nat)
    (hsplit : a + b + c = blockCount G himp)
    (p q : Fin n) (hdiff : minimalBlockOf G himp p ≠ minimalBlockOf G himp q) :
    pairIncidenceCount (Profile G himp a b c) p q =
      differentPairChooseCount (blockCount G himp) a b := by
  exact pairIncidenceCount_Profile_differentMinimalBlock_guarded_choose
    G himp h2 a b c hsplit p q hdiff

private theorem degeneracy_of_scaled_identity
    {s a b c : Nat} (hsplit : a + b + c = s) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : 4 * c * (s - 1) =
      4 * c * (c - 1) + 4 * c * b + b * (b - 1)) :
    4 * a * c = b * (b - 1) := by
  have hcsub : c - 1 + 1 = c := by omega
  have hbsub : b - 1 + 1 = b := by omega
  have hsSub : s - 1 + 1 = s := by omega
  nlinarith

/-- Equality of the two genuine choose-form counts forces exactly the familiar
pair-incidence degeneracy.  The proof treats `b = 0,1` separately, rather than
interpreting truncated predecessor indices as factorial quotients. -/
theorem samePairChooseCount_eq_different_imp_degenerate
    {s a b c : Nat} (hsplit : a + b + c = s) (ha : 0 < a) (hc : 0 < c)
    (heq : samePairChooseCount s a b = differentPairChooseCount s a b) :
    4 * a * c = b * (b - 1) := by
  rcases lt_trichotomy b 1 with hb0 | hb1 | hb2
  · have hb : b = 0 := by omega
    subst b
    have hs1 : s - 2 + 1 = s - 1 := by omega
    simp [samePairChooseCount, differentPairChooseCount] at heq
    have haPred : a - 1 ≤ s - 2 := by omega
    have hpos : 0 < (s - 2).choose (a - 1) := Nat.choose_pos haPred
    have hpascal := Nat.choose_succ_succ' (s - 2) (a - 1)
    have haSucc : a - 1 + 1 = a := by omega
    rw [hs1, haSucc] at hpascal
    omega
  · have hb : b = 1 := by omega
    subst b
    have ha_le : a ≤ s - 2 := by omega
    have hX : 0 < (s - 2).choose a := Nat.choose_pos ha_le
    have hcpos : 0 < 2 * c := by positivity
    have hs2a : s - 2 - a = c - 1 := by omega
    have hs1a : s - 1 - a = c := by omega
    simp only [samePairChooseCount, differentPairChooseCount, hs2a, hs1a,
      Nat.choose_one_right, if_pos (by omega : 1 ≤ 1), if_neg (by omega : ¬ 2 ≤ 1),
      pow_one, add_zero] at heq
    norm_num at heq
    have hcsub : c - 1 + 1 = c := by omega
    have hc2 : 2 * (c - 1) + 2 = 2 * c := by omega
    have hrhs : (s - 2).choose a * (c - 1) * 2 + 2 * (s - 2).choose a =
        (s - 2).choose a * (2 * c) := by
      calc
        _ = (s - 2).choose a * (2 * (c - 1) + 2) := by ring
        _ = _ := by rw [hc2]
    have hcounts : (s - 1).choose a * (2 * c) = (s - 2).choose a * (2 * c) := by
      rw [← hrhs]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using heq
    have hchoose : (s - 1).choose a = (s - 2).choose a :=
      Nat.mul_right_cancel hcpos hcounts
    have houter := Nat.choose_mul_succ_eq (s - 2) a
    have hs1 : s - 2 + 1 = s - 1 := by omega
    rw [hs1, hs1a, hchoose] at houter
    have hcancel : s - 1 = c := Nat.mul_left_cancel hX houter
    omega
  · have hb2' : 2 ≤ b := by omega
    let X := (s - 2).choose a
    let O := (s - 1).choose a
    let n := s - 2 - a
    let C0 := n.choose (b - 2)
    let C1 := n.choose (b - 1)
    let C2 := n.choose b
    let P := 2 ^ (b - 2)
    have hn : n = b + c - 2 := by dsimp [n]; omega
    have hn1 : n + 1 = b + c - 1 := by omega
    have hna0 : n - (b - 2) = c := by omega
    have hna1 : n - (b - 1) = c - 1 := by omega
    have hs1a : s - 1 - a = b + c - 1 := by omega
    have hs1 : s - 2 + 1 = s - 1 := by omega
    have houter : X * (s - 1) = O * (b + c - 1) := by
      simpa [X, O, hs1, hs1a] using Nat.choose_mul_succ_eq (s - 2) a
    have hsameInner : (b + c - 1) * C1 = (b + c - 1).choose b * b := by
      have h := Nat.add_one_mul_choose_eq n (b - 1)
      change (n + 1) * C1 = (n + 1).choose ((b - 1) + 1) * ((b - 1) + 1) at h
      have hbpred : b - 1 + 1 = b := by omega
      rw [hn1] at h
      rw [hbpred] at h
      exact h
    have hstep0 : C1 * (b - 1) = C0 * c := by
      have h := Nat.choose_succ_right_eq n (b - 2)
      change n.choose ((b - 2) + 1) * ((b - 2) + 1) = C0 * (n - (b - 2)) at h
      have hbpred : b - 2 + 1 = b - 1 := by omega
      rw [hna0] at h
      rw [hbpred] at h
      exact h
    have hstep1 : C2 * b = C1 * (c - 1) := by
      have h := Nat.choose_succ_right_eq n (b - 1)
      change n.choose ((b - 1) + 1) * ((b - 1) + 1) = C1 * (n - (b - 1)) at h
      have hbpred : b - 1 + 1 = b := by omega
      rw [hna1] at h
      rw [hbpred] at h
      exact h
    have hpow1 : 2 ^ (b - 1) = 2 * P := by
      have : b - 1 = (b - 2) + 1 := by omega
      rw [this, pow_succ]
      dsimp [P]
      ring
    have hpow2 : 2 ^ b = 4 * P := by
      have : b = (b - 2) + 2 := by omega
      rw [this, pow_add]
      dsimp [P]
      ring
    have hSscaled :
        samePairChooseCount s a b * (b * (b - 1)) =
          (X * C0 * P) * (4 * c * (s - 1)) := by
      unfold samePairChooseCount
      rw [hs1a]
      calc
        O * (b + c - 1).choose b * 2 ^ b * (b * (b - 1)) =
            O * ((b + c - 1).choose b * b) * (b - 1) * 2 ^ b := by ring
        _ = O * ((b + c - 1) * C1) * (b - 1) * 2 ^ b := by rw [← hsameInner]
        _ = (O * (b + c - 1)) * (C1 * (b - 1)) * 2 ^ b := by ring
        _ = (X * (s - 1)) * (C0 * c) * (4 * P) := by rw [← houter, hstep0, hpow2]
        _ = (X * C0 * P) * (4 * c * (s - 1)) := by ring
    have hFF : X * C2 * 2 ^ b * (b * (b - 1)) =
        (X * C0 * P) * (4 * c * (c - 1)) := by
      calc
        X * C2 * 2 ^ b * (b * (b - 1)) =
            X * (C2 * b) * (b - 1) * 2 ^ b := by ring
        _ = X * (C1 * (c - 1)) * (b - 1) * (4 * P) := by rw [hstep1, hpow2]
        _ = X * (C1 * (b - 1)) * (c - 1) * (4 * P) := by ring
        _ = X * (C0 * c) * (c - 1) * (4 * P) := by rw [hstep0]
        _ = (X * C0 * P) * (4 * c * (c - 1)) := by ring
    have hFS : 2 * (X * C1 * 2 ^ (b - 1)) * (b * (b - 1)) =
        (X * C0 * P) * (4 * c * b) := by
      calc
        2 * (X * C1 * 2 ^ (b - 1)) * (b * (b - 1)) =
            X * (C1 * (b - 1)) * b * (2 * 2 ^ (b - 1)) := by ring
        _ = X * (C0 * c) * b * (2 * (2 * P)) := by rw [hstep0, hpow1]
        _ = (X * C0 * P) * (4 * c * b) := by ring
    have hSS : X * C0 * 2 ^ (b - 2) * (b * (b - 1)) =
        (X * C0 * P) * (b * (b - 1)) := by simp [P]
    have hDscaled :
        differentPairChooseCount s a b * (b * (b - 1)) =
          (X * C0 * P) *
            (4 * c * (c - 1) + 4 * c * b + b * (b - 1)) := by
      unfold differentPairChooseCount
      simp only [if_pos (by omega : 1 ≤ b), if_pos hb2']
      change (X * C2 * 2 ^ b + 2 * (X * C1 * 2 ^ (b - 1)) +
        X * C0 * 2 ^ (b - 2)) * (b * (b - 1)) = _
      calc
        _ = X * C2 * 2 ^ b * (b * (b - 1)) +
            2 * (X * C1 * 2 ^ (b - 1)) * (b * (b - 1)) +
            X * C0 * 2 ^ (b - 2) * (b * (b - 1)) := by ring
        _ = _ := by rw [hFF, hFS, hSS]; ring
    have ha_le : a ≤ s - 2 := by omega
    have hb_le : b - 2 ≤ n := by omega
    have hK : 0 < X * C0 * P := by
      exact Nat.mul_pos
        (Nat.mul_pos (Nat.choose_pos ha_le) (Nat.choose_pos hb_le)) (pow_pos (by decide) _)
    have hscaled := congrArg (fun z : Nat => z * (b * (b - 1))) heq
    dsimp only at hscaled
    rw [hSscaled, hDscaled] at hscaled
    have hcore : 4 * c * (s - 1) =
        4 * c * (c - 1) + 4 * c * b + b * (b - 1) :=
      Nat.mul_left_cancel hK hscaled
    exact degeneracy_of_scaled_identity hsplit (by omega) (by omega) hcore

/-- Every profile in the explicit six-singleton slice has distinct genuine
same-block and different-block choose counts. -/
theorem recognizableSingletonCounts_choose_unequal
    {s a b c : Nat} (hsplit : a + b + c = s) (ha : 0 < a) (hc : 0 < c)
    (hb : b ∈ recognizableSingletonCounts) :
    samePairChooseCount s a b ≠ differentPairChooseCount s a b := by
  intro heq
  exact recognizableSingletonCounts_nondegenerate ha hc hb
    (samePairChooseCount_eq_different_imp_degenerate hsplit ha hc heq)

end BooleanQ2.DanusTransitive
