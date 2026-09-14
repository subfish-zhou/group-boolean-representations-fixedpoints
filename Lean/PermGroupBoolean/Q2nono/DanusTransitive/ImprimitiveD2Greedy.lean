import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Wreath
import PermGroupBoolean.Q2nono.DanusIntransitive.ChainLength

/-!
# Greedy selection of actual two-point-block profile channels

This module extracts a minimum recovering subfamily of the concrete finite
profile channels and bounds it by the exact Helfgott--Babai budget.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open BooleanQ2.DanusIntransitive

variable {n : Nat}

/-- Total prime-factor multiplicity of a positive finite group order. -/
def cardPrimeRank (m : Nat) : Nat :=
  m.factorization.sum (fun _ e => e)

theorem cardPrimeRank_mul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    cardPrimeRank (a * b) = cardPrimeRank a + cardPrimeRank b := by
  unfold cardPrimeRank
  simp only [Nat.factorization_mul ha hb]
  rw [Finsupp.sum_add_index]
  · simp
  · simp

theorem cardPrimeRank_prime_pow {p k : Nat} (hp : p.Prime) :
    cardPrimeRank (p ^ k) = k := by
  rw [cardPrimeRank, hp.factorization_pow]
  simp

theorem cardPrimeRank_six : cardPrimeRank 6 = 2 := by
  rw [show 6 = 2 ^ 1 * 3 ^ 1 by norm_num,
    cardPrimeRank_mul (by norm_num) (by norm_num),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 2),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 3)]

theorem cardPrimeRank_eight : cardPrimeRank 8 = 3 := by
  rw [show 8 = 2 ^ 3 by norm_num,
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 2)]

theorem cardPrimeRank_sixteen : cardPrimeRank 16 = 4 := by
  rw [show 16 = 2 ^ 4 by norm_num,
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 2)]

theorem cardPrimeRank_twentyFour : cardPrimeRank 24 = 4 := by
  rw [show 24 = 2 ^ 3 * 3 ^ 1 by norm_num,
    cardPrimeRank_mul (by norm_num) (by norm_num),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 2),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 3)]

theorem cardPrimeRank_oneHundredTwenty : cardPrimeRank 120 = 5 := by
  rw [show 120 = (2 ^ 3 * 3 ^ 1) * 5 ^ 1 by norm_num,
    cardPrimeRank_mul (by norm_num) (by norm_num),
    cardPrimeRank_mul (by norm_num) (by norm_num),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 2),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 3),
    cardPrimeRank_prime_pow (by norm_num : Nat.Prime 5)]

theorem cardPrimeRank_lt_of_dvd_of_lt {a b : Nat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : a ∣ b) (hlt : a < b) :
    cardPrimeRank a < cardPrimeRank b := by
  classical
  have hfac : a.factorization ≤ b.factorization :=
    (Nat.factorization_le_iff_dvd ha hb).2 hdvd
  have hne : a.factorization ≠ b.factorization := by
    intro h
    exact (Nat.ne_of_lt hlt) (Nat.factorization_inj ha hb h)
  have hex : ∃ p, a.factorization p < b.factorization p := by
    by_contra h
    push_neg at h
    apply hne
    ext p
    exact Nat.le_antisymm (hfac p) (h p)
  obtain ⟨p, hp⟩ := hex
  have hpB : p ∈ b.factorization.support := by
    simp only [Finsupp.mem_support_iff]
    omega
  have hsupp : a.factorization.support ⊆ b.factorization.support := by
    intro q hq
    simp only [Finsupp.mem_support_iff] at hq ⊢
    exact fun hz => hq (Nat.eq_zero_of_le_zero (hz ▸ hfac q))
  unfold cardPrimeRank
  simp only [Finsupp.sum]
  rw [Finset.sum_subset hsupp]
  · exact Finset.sum_lt_sum (fun q _ => hfac q) ⟨p, hpB, hp⟩
  · intro q _hqB hqA
    simp only [Finsupp.mem_support_iff] at hqA
    exact not_ne_iff.mp hqA

theorem cardPrimeRank_le_of_dvd {a b : Nat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : a ∣ b) :
    cardPrimeRank a ≤ cardPrimeRank b := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd) with h | h
  · simpa [h]
  · exact (cardPrimeRank_lt_of_dvd_of_lt ha hb hdvd h).le

noncomputable local instance blockSystemStabilizerFintype
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

noncomputable local instance subgroupElementFintypeGreedy
    (A : Type*) [Group A] [Fintype A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

def SuffixProfileStabilizer
    {G : Subgroup (Equiv.Perm (Fin n))} (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (S : Finset (ProfileIndex G himp))
    (k : Nat) (e : S ≃ Fin k) (t : Fin (k + 1)) :
    Subgroup (blockSystemStabilizer G himp) where
  carrier := {τ | ∀ j : Fin k, t.val ≤ j.val →
    (τ : Equiv.Perm (Fin n)) ∈ Sym (profileChannel G himp base (e.symm j).1)}
  one_mem' := by
    intro j _
    exact (Sym (profileChannel G himp base (e.symm j).1)).one_mem
  mul_mem' := by
    intro a b ha hb j hj
    exact (Sym (profileChannel G himp base (e.symm j).1)).mul_mem
      (ha j hj) (hb j hj)
  inv_mem' := by
    intro a ha j hj
    exact (Sym (profileChannel G himp base (e.symm j).1)).inv_mem (ha j hj)

/-- A minimum-cardinality recovering family of concrete profile channels has
at most as many members as a longest subgroup chain in the block-system
stabilizer. -/
theorem exists_selected_profileChannels_card_le_chainLength
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ subgroupChainLength (blockSystemStabilizer G himp) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  classical
  let W := blockSystemStabilizer G himp
  let Recovers : Finset (ProfileIndex G himp) → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ W →
      (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset (ProfileIndex G himp),
      S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact (all_profileChannels_recover_inside_blockSystemStabilizer
      G himp base hexact τ hτ).1 (fun t => hall t (Finset.mem_univ t))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset (ProfileIndex G himp),
      T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  have hchain : HasSubgroupChain W k := by
    refine ⟨fun t => SuffixProfileStabilizer himp base S k e t, ?_⟩
    intro i
    let c : ProfileIndex G himp := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      apply Nat.sub_lt
      · exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      · exact Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτW, hτerase, hτG⟩ := hnrec
    let τW : W := ⟨τ, hτW⟩
    have hmemSucc : τW ∈ SuffixProfileStabilizer himp base S k e i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have heqsub : e.symm j = e.symm i := Subtype.ext heq
      have hji : j = i := e.symm.injective heqsub
      subst j
      simp at hj
    have hnotMem : τW ∉ SuffixProfileStabilizer himp base S k e i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτW
      intro d hdS
      by_cases hdc : d = c
      · subst d
        exact hmem i (by simp)
      · exact hτerase d (Finset.mem_erase.mpr ⟨hdc, hdS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      change τW ∈ (fun t => SuffixProfileStabilizer himp base S k e t) i.castSucc
      rw [heq]
      exact hmemSucc
  refine ⟨S, ?_, hrecover⟩
  rw [hSk]
  exact subgroup_chain_le_length W hchain

/-- If the represented group is nontrivial, the recovering chain starts above
bottom.  Prepending bottom saves one channel from the ambient chain budget. -/
theorem exists_selected_profileChannels_card_add_one_le_chainLength
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card + 1 ≤ subgroupChainLength (blockSystemStabilizer G himp) ∧
      S.card + cardPrimeRank (Fintype.card G) ≤
        cardPrimeRank (Fintype.card (blockSystemStabilizer G himp)) ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  classical
  let W := blockSystemStabilizer G himp
  let Recovers : Finset (ProfileIndex G himp) → Prop := fun S =>
    ∀ τ : Equiv.Perm (Fin n), τ ∈ W →
      (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G
  have hex : ∃ k : Nat, ∃ S : Finset (ProfileIndex G himp),
      S.card = k ∧ Recovers S := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro τ hτ hall
    exact (all_profileChannels_recover_inside_blockSystemStabilizer
      G himp base hexact τ hτ).1 (fun t => hall t (Finset.mem_univ t))
  let k := Nat.find hex
  obtain ⟨S, hSk, hrecover⟩ := Nat.find_spec hex
  change S.card = k at hSk
  have hminimal : ∀ T : Finset (ProfileIndex G himp),
      T.card < k → ¬ Recovers T := by
    intro T hT hrec
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, hrec⟩)) hT
  have hcardS : Fintype.card S = k := by simpa using hSk
  let e : S ≃ Fin k := (Fintype.equivFin S).trans (finCongr hcardS)
  let C : Fin (k + 1) → Subgroup W :=
    fun t => SuffixProfileStabilizer himp base S k e t
  have hC : ∀ i : Fin k, C i.castSucc < C i.succ := by
    intro i
    let c : ProfileIndex G himp := (e.symm i).1
    have hcS : c ∈ S := (e.symm i).2
    have herasecard : (S.erase c).card < k := by
      rw [Finset.card_erase_of_mem hcS, hSk]
      apply Nat.sub_lt
      · exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      · exact Nat.zero_lt_one
    have hnrec : ¬ Recovers (S.erase c) := hminimal _ herasecard
    simp only [Recovers] at hnrec
    push_neg at hnrec
    obtain ⟨τ, hτW, hτerase, hτG⟩ := hnrec
    let τW : W := ⟨τ, hτW⟩
    have hmemSucc : τW ∈ C i.succ := by
      intro j hj
      apply hτerase (e.symm j).1
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e.symm j).2⟩
      intro heq
      have heqsub : e.symm j = e.symm i := Subtype.ext heq
      have hji : j = i := e.symm.injective heqsub
      subst j
      simp at hj
    have hnotMem : τW ∉ C i.castSucc := by
      intro hmem
      apply hτG
      apply hrecover τ hτW
      intro d hdS
      by_cases hdc : d = c
      · subst d
        exact hmem i (by simp)
      · exact hτerase d (Finset.mem_erase.mpr ⟨hdc, hdS⟩)
    refine lt_of_le_of_ne ?_ ?_
    · intro ρ hρ j hj
      exact hρ j (Nat.le_trans (Nat.le_succ i.val) hj)
    · intro heq
      apply hnotMem
      rw [heq]
      exact hmemSucc
  have hCzero : C 0 ≠ ⊥ := by
    have hbotG : (⊥ : Subgroup (Equiv.Perm (Fin n))) < G :=
      lt_of_le_of_ne bot_le (Ne.symm hne)
    obtain ⟨σ, hσG, hσbot⟩ := SetLike.exists_of_lt hbotG
    have hσW : σ ∈ W := le_blockSystemStabilizer G himp hσG
    let σW : W := ⟨σ, hσW⟩
    have hσC : σW ∈ C 0 := by
      intro j _hj
      apply mem_Sym_profileChannel_of_mem_Sym_base G himp base σ hσW
      rw [hexact]
      exact hσG
    intro hzero
    have : σW ∈ (⊥ : Subgroup W) := by rw [← hzero]; exact hσC
    apply hσbot
    have hσWone : σW = 1 := by simpa using this
    exact congrArg (fun z : W => (z : Equiv.Perm (Fin n))) hσWone
  let eG : G ≃ C 0 := {
    toFun := fun σ => ⟨⟨σ.1, le_blockSystemStabilizer G himp σ.2⟩, by
      intro j _hj
      apply mem_Sym_profileChannel_of_mem_Sym_base G himp base σ.1
      · exact le_blockSystemStabilizer G himp σ.2
      · rw [hexact]
        exact σ.2⟩
    invFun := fun τ => ⟨τ.1.1, by
      apply hrecover τ.1.1 τ.1.2
      intro t htS
      let j : Fin k := e ⟨t, htS⟩
      simpa [j] using τ.2 j (Nat.zero_le _)⟩
    left_inv := by intro σ; ext; rfl
    right_inv := by intro τ; ext; rfl }
  let r : Fin (k + 1) → Nat := fun i => cardPrimeRank (Fintype.card (C i))
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    apply cardPrimeRank_lt_of_dvd_of_lt
    · exact Fintype.card_ne_zero
    · exact Fintype.card_ne_zero
    · simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le (hC i).le
    · exact Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion (hC i).le)
        (Subgroup.inclusion_injective _) (fun hsurj => (hC i).ne (by
          apply le_antisymm (hC i).le
          intro x hx
          obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
          have hyx : (y : W) = x := congrArg Subtype.val hy
          rw [← hyx]
          exact y.property))
  have hrLower : ∀ i : Fin (k + 1), r 0 + i.val ≤ r i := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
        have hs := hrstep i
        change r 0 + i.val ≤ r i.castSucc at ih
        change r 0 + i.val + 1 ≤ r i.succ
        omega
  have hrelative : k + cardPrimeRank (Fintype.card G) ≤
      cardPrimeRank (Fintype.card W) := by
    have hlast := hrLower (Fin.last k)
    have hecard : Fintype.card G = Fintype.card (C 0) := Fintype.card_congr eG
    have htopdvd : Fintype.card (C (Fin.last k)) ∣ Fintype.card W := by
      simpa [Nat.card_eq_fintype_card] using
        Subgroup.card_subgroup_dvd_card (C (Fin.last k))
    have htoprank : r (Fin.last k) ≤ cardPrimeRank (Fintype.card W) :=
      cardPrimeRank_le_of_dvd Fintype.card_ne_zero Fintype.card_ne_zero htopdvd
    dsimp [r] at hlast htoprank
    rw [← hecard] at hlast
    omega
  let D : Fin (k + 2) → Subgroup W :=
    Fin.cases ⊥ (fun i : Fin (k + 1) => C i)
  have hchain : HasSubgroupChain W (k + 1) := by
    refine ⟨D, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [D, Fin.cases_succ]
      exact bot_lt_iff_ne_bot.mpr hCzero
    · simpa only [D, Fin.cases_succ] using hC j
  refine ⟨S, ?_, ?_, hrecover⟩
  · rw [hSk]
    exact subgroup_chain_le_length W hchain
  · rw [hSk]
    exact hrelative

/-- Coordinates are the disjoint union of the actual minimal blocks. -/
noncomputable def finEquivSigmaMinimalBlock
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    Fin n ≃ Σ C : MinimalBlockIndex G himp, C.1 where
  toFun i := ⟨minimalBlockOf G himp i, ⟨i, mem_minimalBlockOf G himp i⟩⟩
  invFun z := z.2.1
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨C, i⟩
    have hC : minimalBlockOf G himp i.1 = C :=
      minimalBlockOf_eq_of_mem G himp i.1 C i.2
    apply Sigma.ext hC
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ (minimalBlockOf G himp i.1).1 ↔ x ∈ C.1
      rw [hC])).2
    rfl

/-- If every actual minimal block has two points, the original degree is twice
the number of blocks. -/
theorem ground_card_eq_two_mul_blockCount
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2) :
    n = 2 * blockCount G himp := by
  classical
  have hcard := Fintype.card_congr (finEquivSigmaMinimalBlock G himp)
  rw [Fintype.card_fin, Fintype.card_sigma] at hcard
  have hblock : ∀ C : MinimalBlockIndex G himp, Fintype.card C.1 = 2 := by
    intro C
    simpa using Fintype.card_congr (minimalBlockEndpointEquiv G himp h2 C)
  simp_rw [hblock] at hcard
  simpa [blockCount, Nat.mul_comm] using hcard

set_option maxHeartbeats 0 in
/-- The full block-system stabilizer obeys the exact `4s-3` chain budget. -/
theorem blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (_hs : 9 ≤ blockCount G himp) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤
      4 * blockCount G himp - 3 := by
  classical
  have hground := ground_card_eq_two_mul_blockCount G himp h2
  have hn : 2 ≤ n := by omega
  calc
    subgroupChainLength (blockSystemStabilizer G himp) ≤
        subgroupChainLength (Equiv.Perm (Fin n)) :=
      subgroupChainLength_mono_injective
        (Subgroup.subtype (blockSystemStabilizer G himp))
        (Subgroup.subtype_injective (blockSystemStabilizer G himp))
    _ ≤ 2 * n - 3 := subgroupChainLength_perm_fin_le_of_HB HB n hn
    _ = 4 * blockCount G himp - 3 := by omega

/-- Combined greedy selection and exact Helfgott--Babai budget. -/
theorem exists_selected_profileChannels_card_le_four_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 9 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 4 * blockCount G himp - 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, hcard, hrecover⟩ :=
    exists_selected_profileChannels_card_le_chainLength G himp base hexact
  exact ⟨S, hcard.trans
    (blockSystemStabilizer_chainLength_le_four_mul_blockCount_sub_three
      HB G himp h2 hs), hrecover⟩

/-- Combined greedy selection with the faithful wreath-extension budget. -/
theorem exists_selected_profileChannels_card_le_three_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 2 ≤ blockCount G himp)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card ≤ 3 * blockCount G himp - 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, hcard, hrecover⟩ :=
    exists_selected_profileChannels_card_le_chainLength G himp base hexact
  exact ⟨S, hcard.trans
    (blockSystemStabilizer_chainLength_le_three_mul_blockCount_sub_three
      HB G himp h2 hs), hrecover⟩

/-- For a nontrivial represented group, prepending bottom to the recovering
chain improves the faithful wreath budget by one strict unit. -/
theorem exists_selected_profileChannels_card_lt_three_mul_blockCount_sub_three
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : 2 ≤ blockCount G himp) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 3 * blockCount G himp - 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, hcard, _hrelative, hrecover⟩ :=
    exists_selected_profileChannels_card_add_one_le_chainLength
      G himp hne base hexact
  refine ⟨S, ?_, hrecover⟩
  rw [Nat.lt_iff_add_one_le]
  exact hcard.trans
    (blockSystemStabilizer_chainLength_le_three_mul_blockCount_sub_three
      HB G himp h2 hs)

end BooleanQ2.DanusTransitive
