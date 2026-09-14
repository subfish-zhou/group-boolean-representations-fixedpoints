import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Greedy

/-!
# Exact small wreath-chain budget

A prime-factor rank bounds subgroup chains structurally: every strict subgroup
step consumes a prime factor of the ambient group order.  For the top `S₅`
coordinate this gives the exact bound five, without subgroup enumeration.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BooleanQ2.DanusIntransitive

variable {n : Nat}

noncomputable local instance subgroupElementFintypeSmall
    (A : Type*) [Group A] [Fintype A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

/-- Prime-factor rank of an extension is bounded by that of the codomain and
any finite group into which its kernel embeds. -/
private theorem cardPrimeRank_le_codomain_add_of_ker_injects
    {A B C : Type*} [Group A] [Fintype A] [Group B] [Fintype B]
    [Group C] [Fintype C] (f : A →* B) (g : f.ker →* C)
    (hg : Function.Injective g) :
    cardPrimeRank (Fintype.card A) ≤
      cardPrimeRank (Fintype.card B) + cardPrimeRank (Fintype.card C) := by
  have hcard : Fintype.card A =
      Fintype.card f.range * Fintype.card f.ker := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    calc
      Nat.card A = f.ker.index * Nat.card f.ker := (Subgroup.index_mul_card f.ker).symm
      _ = Nat.card f.range * Nat.card f.ker := by
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  rw [hcard, cardPrimeRank_mul Fintype.card_ne_zero Fintype.card_ne_zero]
  apply Nat.add_le_add
  · apply cardPrimeRank_le_of_dvd Fintype.card_ne_zero Fintype.card_ne_zero
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card f.range
  · have he : Fintype.card f.ker = Fintype.card g.range :=
      Fintype.card_congr (MonoidHom.ofInjective hg).toEquiv
    rw [he]
    apply cardPrimeRank_le_of_dvd Fintype.card_ne_zero Fintype.card_ne_zero
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card g.range

/-- For four two-point blocks, the full actual block stabilizer has
prime-factor rank at most `Ω(4!) + Ω(2⁴) = 8`. -/
theorem blockSystemStabilizer_cardPrimeRank_le_eight_of_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) :
    cardPrimeRank (Fintype.card (blockSystemStabilizer G himp)) ≤ 8 := by
  classical
  have h := cardPrimeRank_le_codomain_add_of_ker_injects
    (blockActionHom G himp) (blockActionKernelBaseHom G himp h2)
    (blockActionKernelBaseHom_injective G himp h2)
  have htop : cardPrimeRank
      (Fintype.card (Equiv.Perm (MinimalBlockIndex G himp))) = 4 := by
    have hc : Fintype.card (MinimalBlockIndex G himp) = 4 := by
      simpa [blockCount] using hs
    rw [Fintype.card_perm, hc]
    exact cardPrimeRank_twentyFour
  have hbase : cardPrimeRank (Fintype.card
      (MinimalBlockIndex G himp → Equiv.Perm (Fin 2))) = 4 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_two,
      Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card (MinimalBlockIndex G himp) = 4 := by
      simpa [blockCount] using hs
    rw [hc]
    exact cardPrimeRank_sixteen
  rw [htop, hbase] at h
  exact h

/-- For three two-point blocks the actual wreath stabilizer has prime-factor
rank at most `Ω(3!) + Ω(2³) = 5`. -/
theorem blockSystemStabilizer_cardPrimeRank_le_five_of_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 3) :
    cardPrimeRank (Fintype.card (blockSystemStabilizer G himp)) ≤ 5 := by
  classical
  have h := cardPrimeRank_le_codomain_add_of_ker_injects
    (blockActionHom G himp) (blockActionKernelBaseHom G himp h2)
    (blockActionKernelBaseHom_injective G himp h2)
  have htop : cardPrimeRank
      (Fintype.card (Equiv.Perm (MinimalBlockIndex G himp))) = 2 := by
    have hc : Fintype.card (MinimalBlockIndex G himp) = 3 := by
      simpa [blockCount] using hs
    rw [Fintype.card_perm, hc]
    exact cardPrimeRank_six
  have hbase : cardPrimeRank (Fintype.card
      (MinimalBlockIndex G himp → Equiv.Perm (Fin 2))) = 3 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_two,
      Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card (MinimalBlockIndex G himp) = 3 := by
      simpa [blockCount] using hs
    rw [hc]
    exact cardPrimeRank_eight
  rw [htop, hbase] at h
  exact h

private theorem cardPrimeRank_strict_subgroup {A : Type*} [Group A] [Fintype A]
    {K L : Subgroup A} (hKL : K < L) :
    cardPrimeRank (Fintype.card K) < cardPrimeRank (Fintype.card L) := by
  apply cardPrimeRank_lt_of_dvd_of_lt
  · exact Fintype.card_ne_zero
  · exact Fintype.card_ne_zero
  · simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hKL.le
  · exact Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion hKL.le)
      (Subgroup.inclusion_injective _) (fun hsurj => hKL.ne (by
        apply le_antisymm hKL.le
        intro x hxL
        obtain ⟨y, hy⟩ := hsurj ⟨x, hxL⟩
        have hyx : (y : A) = x := congrArg Subtype.val hy
        rw [← hyx]
        exact y.property))

/-- Every strict subgroup step consumes at least one prime factor of the
ambient finite group order. -/
theorem subgroupChainLength_le_cardPrimeRank (A : Type*) [Group A] [Fintype A] :
    subgroupChainLength A ≤ cardPrimeRank (Fintype.card A) := by
  let k := subgroupChainLength A
  obtain ⟨C, hC⟩ := hasSubgroupChain_subgroupChainLength A
  let r : Fin (k + 1) → Nat := fun i => cardPrimeRank (Fintype.card (C i))
  have hrstep : ∀ i : Fin k, r i.castSucc < r i.succ := by
    intro i
    exact cardPrimeRank_strict_subgroup (hC i)
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hrstep
  have hrbound : ∀ i, r i ≤ cardPrimeRank (Fintype.card A) := by
    intro i
    by_cases htop : C i = ⊤
    · simpa [r, htop]
    · have hh : cardPrimeRank (Fintype.card (C i)) <
          cardPrimeRank (Fintype.card A) := by
        simpa using (cardPrimeRank_strict_subgroup (K := C i) (L := ⊤)
          (lt_top_iff_ne_top.mpr htop))
      exact hh.le
  let e : Fin (k + 1) → Fin (cardPrimeRank (Fintype.card A) + 1) :=
    fun i => ⟨r i, Nat.lt_succ_of_le (hrbound i)⟩
  have he : Function.Injective e := fun i j hij => hr.injective (Fin.mk.inj hij)
  have hc := Fintype.card_le_of_injective e he
  simpa [k] using hc

/-- At five blocks the exact prime-factor rank of `S₅` sharpens the top part of
the wreath-extension budget from seven to five. -/
theorem blockSystemStabilizer_chainLength_le_ten_of_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 5) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 10 := by
  classical
  have htop : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 5 := by
    refine (subgroupChainLength_le_cardPrimeRank _).trans ?_
    have hcard : Fintype.card (MinimalBlockIndex G himp) = 5 := by
      simpa [blockCount] using hs
    rw [Fintype.card_perm, hcard]
    exact cardPrimeRank_oneHundredTwenty.le
  have hext := subgroupChainLength_le_codomain_add_ker (blockActionHom G himp)
  have hbase := blockActionKernel_chainLength_le_blockCount HB G himp h2
  omega

/-- The same structural calculation gives the honest remaining four-block budget:
`Ω(|S₄|) + 4 = 8`. -/
theorem blockSystemStabilizer_chainLength_le_eight_of_four
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) :
    subgroupChainLength (blockSystemStabilizer G himp) ≤ 8 := by
  classical
  have htop : subgroupChainLength (Equiv.Perm (MinimalBlockIndex G himp)) ≤ 4 := by
    refine (subgroupChainLength_le_cardPrimeRank _).trans ?_
    have hcard : Fintype.card (MinimalBlockIndex G himp) = 4 := by
      simpa [blockCount] using hs
    rw [Fintype.card_perm, hcard]
    exact cardPrimeRank_twentyFour.le
  have hext := subgroupChainLength_le_codomain_add_ker (blockActionHom G himp)
  have hbase := blockActionKernel_chainLength_le_blockCount HB G himp h2
  omega

/-- With only the existing bottom-step saving, four blocks require fewer than
eight channels.  The six-profile target therefore still needs two further
structural savings (or additional recognizable profiles). -/
theorem exists_selected_profileChannels_card_lt_eight_of_four
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 8 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, hcard, _hrelative, hrecover⟩ :=
    exists_selected_profileChannels_card_add_one_le_chainLength
      G himp hne base hexact
  refine ⟨S, ?_, hrecover⟩
  have hw := blockSystemStabilizer_chainLength_le_eight_of_four HB G himp h2 hs
  omega

/-- Nontriviality saves the bottom step, so at five blocks at most nine profile
channels are needed. -/
theorem exists_selected_profileChannels_card_lt_ten_of_five
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 5) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 10 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, hcard, _hrelative, hrecover⟩ :=
    exists_selected_profileChannels_card_add_one_le_chainLength
      G himp hne base hexact
  refine ⟨S, ?_, hrecover⟩
  have hw := blockSystemStabilizer_chainLength_le_ten_of_five HB G himp h2 hs
  omega

/-- A finite transitive permutation group has order divisible by its degree.
This is the orbit--stabilizer theorem, phrased for the concrete action on
`Fin n`. -/
theorem degree_dvd_card_of_transitive
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G) :
    n ∣ Fintype.card G := by
  classical
  letI : MulAction.IsPretransitive G (Fin n) :=
    (MulAction.isPretransitive_iff G (Fin n)).2 (fun i j => by
      obtain ⟨σ, hσG, hσij⟩ := himp.1 i j
      exact ⟨⟨σ, hσG⟩, hσij⟩)
  obtain ⟨i, _hi⟩ := (minimalBlock_spec G himp).1
  have hindex : (MulAction.stabilizer G i).index = n := by
    rw [Subgroup.index_eq_card]
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G i)]
    rw [MulAction.orbit_eq_univ]
    simp [Nat.card_eq_fintype_card]
  have hdvd := Subgroup.index_dvd_card (MulAction.stabilizer G i)
  simpa only [hindex, Nat.card_eq_fintype_card] using hdvd

/-- Four two-point blocks force degree eight, hence transitivity contributes
the three prime factors of `8` to the relative greedy budget.  Thus at most
five profile channels are needed. -/
theorem exists_selected_profileChannels_card_lt_six_of_four
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 4) (hne : G ≠ ⊥)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 6 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, _hchain, hrelative, hrecover⟩ :=
    exists_selected_profileChannels_card_add_one_le_chainLength
      G himp hne base hexact
  have hn : n = 8 := by
    have := ground_card_eq_two_mul_blockCount G himp h2
    omega
  have hdvd8 : 8 ∣ Fintype.card G := by
    simpa only [hn] using degree_dvd_card_of_transitive G himp
  have hrank : 3 ≤ cardPrimeRank (Fintype.card G) := by
    have h := cardPrimeRank_le_of_dvd (a := 8) (b := Fintype.card G)
      (by norm_num) Fintype.card_ne_zero hdvd8
    simpa only [cardPrimeRank_eight] using h
  have hW := blockSystemStabilizer_cardPrimeRank_le_eight_of_four G himp h2 hs
  refine ⟨S, ?_, hrecover⟩
  omega

/-- If the order of the transitive group has at least three prime factors, the
three-block relative budget omits one of the three usable actual profiles. -/
theorem exists_selected_profileChannels_card_lt_three_of_three_of_rank_ge_three
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 3) (hne : G ≠ ⊥)
    (hrank : 3 ≤ cardPrimeRank (Nat.card G))
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G) :
    ∃ S : Finset (ProfileIndex G himp),
      S.card < 3 ∧
      ∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ t ∈ S, τ ∈ Sym (profileChannel G himp base t)) → τ ∈ G := by
  obtain ⟨S, _hchain, hrelative, hrecover⟩ :=
    exists_selected_profileChannels_card_add_one_le_chainLength
      G himp hne base hexact
  have hW := blockSystemStabilizer_cardPrimeRank_le_five_of_three G himp h2 hs
  have hrank' : 3 ≤ cardPrimeRank (Fintype.card G) := by
    simpa [Nat.card_eq_fintype_card] using hrank
  exact ⟨S, by omega, hrecover⟩

end BooleanQ2.DanusTransitive
