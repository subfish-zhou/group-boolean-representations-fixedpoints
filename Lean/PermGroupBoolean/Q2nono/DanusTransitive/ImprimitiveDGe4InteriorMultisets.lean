import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EndpointFreeLow

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- The actual rank multiset distribution: repeated ranks have multiplicity two. -/
def dGe4TwoInteriorMultisetDistribution (d p q : Nat) : Fin (d+1) → Nat :=
  fun r => (if r.1 = p then 1 else 0) + (if r.1 = q then 1 else 0)

private theorem sum_eq_value {d a : Nat} (ha : a < d+1) (f : Fin (d+1) → Nat) :
    (∑ r : Fin (d+1), if r.1 = a then f r else 0) = f ⟨a,ha⟩ := by
  classical
  simpa [Fin.ext_iff] using
    (Fintype.sum_ite_eq' (⟨a,ha⟩ : Fin (d+1)) f)

/-- Authoritative exact first and second falling moments, including `p=q`. -/
theorem moments_dGe4TwoInteriorMultisetDistribution
    {d p q : Nat} (hpd : p < d) (hqd : q < d) :
    dGe4RankFirstMoment d (dGe4TwoInteriorMultisetDistribution d p q) = p+q ∧
    dGe4RankSecondFallingMoment d (dGe4TwoInteriorMultisetDistribution d p q) =
      p*(p-1)+q*(q-1) := by
  classical
  constructor <;> simp only [dGe4RankFirstMoment, dGe4RankSecondFallingMoment,
    dGe4TwoInteriorMultisetDistribution, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul]
  · rw [sum_eq_value (by omega), sum_eq_value (by omega)]
  · rw [sum_eq_value (by omega), sum_eq_value (by omega)]

/-- The different-block ordered moment is exactly `2*p*q`, also on the diagonal. -/
theorem differentMoment_dGe4TwoInteriorMultisetDistribution
    {d p q : Nat} (hpd : p < d) (hqd : q < d) :
    dGe4RankDifferentMoment d (dGe4TwoInteriorMultisetDistribution d p q) = 2*p*q := by
  rw [dGe4RankDifferentMoment,
    (moments_dGe4TwoInteriorMultisetDistribution hpd hqd).1,
    (moments_dGe4TwoInteriorMultisetDistribution hpd hqd).2]
  have hp : p*(p-1)+p = p^2 := by
    rcases p with _ | p
    · simp
    · simp [pow_two]
      ring
  have hq : q*(q-1)+q = q^2 := by
    rcases q with _ | q
    · simp
    · simp [pow_two]
      ring
  have hsum : p*(p-1)+q*(q-1)+(p+q) = p^2+q^2 := by
    calc
      _ = (p*(p-1)+p) + (q*(q-1)+q) := by omega
      _ = _ := by rw [hp, hq]
  rw [hsum]
  have hsquare : (p+q)*(p+q) = p^2+q^2+2*p*q := by ring
  omega

/-- Exact moment criterion for every endpoint-free interior rank multiset. -/
theorem dGe4TwoInteriorMultiset_nondegenerate_iff
    {d p q : Nat} (hd : 0 < d) (hpd : p < d) (hqd : q < d) :
    DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorMultisetDistribution d p q) ↔
      d*(p*(p-1)+q*(q-1)) ≠ 2*(d-1)*p*q := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4TwoInteriorMultisetDistribution hpd hqd).2,
    differentMoment_dGe4TwoInteriorMultisetDistribution hpd hqd]
  norm_num
  rw [show (p*(p-1)+q*(q-1))*(2*d^2) =
      (2*d)*(d*(p*(p-1)+q*(q-1))) by ring,
    show 2*p*q*(2*d*(d-1)) = (2*d)*(2*(d-1)*p*q) by ring]
  constructor
  · intro hne heq
    exact hne (congrArg (fun z => (2*d)*z) heq)
  · intro hne heq
    exact hne (Nat.mul_left_cancel (by omega) heq)

/-- Every repeated interior rank is nondegenerate. -/
theorem dGe4TwoInteriorMultiset_diagonal_nondegenerate
    {d p : Nat} (hp0 : 0 < p) (hpd : p < d) :
    DGe4RankMomentNondegenerate d 2
      (dGe4TwoInteriorMultisetDistribution d p p) := by
  rw [dGe4TwoInteriorMultiset_nondegenerate_iff (by omega) hpd hpd]
  intro h
  have hfac : (2*p)*(d*(p-1)) = (2*p)*((d-1)*p) := by
    calc
      _ = d*(p*(p-1)+p*(p-1)) := by ring
      _ = 2*(d-1)*p*p := h
      _ = _ := by ring
  have hcancel : d*(p-1) = (d-1)*p := Nat.mul_left_cancel (by omega) hfac
  have hcast := congrArg (fun z : Nat => (z : Int)) hcancel
  push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ d)] at hcast
  have : (d : Int) = p := by nlinarith
  omega

/-- Low distinct pairs plus every repeated-rank multiset. -/
def DGe4TwoInteriorMultisetBankIndex (d : Nat) :=
  DGe4TwoInteriorLowIndex d ⊕ Fin (d-1)

noncomputable instance (d : Nat) : Fintype (DGe4TwoInteriorMultisetBankIndex d) :=
  inferInstanceAs (Fintype (DGe4TwoInteriorLowIndex d ⊕ Fin (d-1)))

def dGe4TwoInteriorMultisetBankDistribution (d : Nat) :
    DGe4TwoInteriorMultisetBankIndex d → Fin (d+1) → Nat
  | Sum.inl t => dGe4TwoInteriorLowDistribution d t
  | Sum.inr i => dGe4TwoInteriorMultisetDistribution d (i.1+1) (i.1+1)

@[simp] theorem card_DGe4TwoInteriorMultisetBankIndex (d : Nat) :
    Fintype.card (DGe4TwoInteriorMultisetBankIndex d) =
      Fintype.card (DGe4TwoInteriorLowIndex d) + (d-1) := by
  change Fintype.card (DGe4TwoInteriorLowIndex d ⊕ Fin (d-1)) = _
  simp

/-- At the exact threshold `d=10`, the bank has 38 profiles against budget 37. -/
theorem four_mul_d_sub_three_lt_multisetBank_card {d : Nat} (hd : 10 ≤ d) :
    4*d-3 < Fintype.card (DGe4TwoInteriorMultisetBankIndex d) := by
  rw [card_DGe4TwoInteriorMultisetBankIndex, card_DGe4TwoInteriorLowIndex hd]
  let k := (d-1)/2
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hlo : 2*k+1 ≤ d := by dsimp [k]; omega
  have hhi : d ≤ 2*k+2 := by dsimp [k]; omega
  change 4*d-3 < k*(d-k-2)+(d-2)+(d-5)+(d-1)
  rcases (show d=2*k+1 ∨ d=2*k+2 by omega) with h | h
  · rw [h]
    obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le hk
    rw [hK]
    have h1 : 2*(4+K)+1-(4+K)-2=3+K := by omega
    have h2 : 2*(4+K)+1-2=7+2*K := by omega
    have h3 : 2*(4+K)+1-5=4+2*K := by omega
    have h4 : 4*(2*(4+K)+1)-3=33+8*K := by omega
    have h5 : 2*(4+K)+1-1=8+2*K := by omega
    have hKpos : 1 ≤ K := by omega
    rw [h1, h2, h3, h4, h5]
    nlinarith
  · rw [h]
    obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le hk
    rw [hK]
    have h1 : 2*(4+K)+2-(4+K)-2=4+K := by omega
    have h2 : 2*(4+K)+2-2=8+2*K := by omega
    have h3 : 2*(4+K)+2-5=5+2*K := by omega
    have h4 : 4*(2*(4+K)+2)-3=37+8*K := by omega
    have h5 : 2*(4+K)+2-1=9+2*K := by omega
    rw [h1, h2, h3, h4, h5]
    nlinarith

/-- All bank members satisfy the exact criterion. -/
theorem dGe4TwoInteriorMultisetBankDistribution_nondegenerate {d : Nat} (hd : 10 ≤ d)
    (t : DGe4TwoInteriorMultisetBankIndex d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorMultisetBankDistribution d t) := by
  rcases t with t | i
  · exact dGe4TwoInteriorLowDistribution_nondegenerate hd t
  · exact dGe4TwoInteriorMultiset_diagonal_nondegenerate (by omega) (by omega)

/-! ## Actual profile chain -/

variable {n d : Nat}

noncomputable def dGe4TwoInteriorMultisetBankProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) :
    DGe4TwoInteriorMultisetBankIndex d → DGe4ProfileIndex G himp d := fun t r =>
  ⟨dGe4TwoInteriorMultisetBankDistribution d t r, by
    rw [hs]
    rcases t with t | i
    · simp only [dGe4TwoInteriorMultisetBankDistribution,
        dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    · simp only [dGe4TwoInteriorMultisetBankDistribution,
        dGe4TwoInteriorMultisetDistribution]
      split <;> omega⟩

@[simp] theorem values_dGe4TwoInteriorMultisetBankProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat)
    (t : DGe4TwoInteriorMultisetBankIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t) =
        dGe4TwoInteriorMultisetBankDistribution d t := by
  rfl

theorem dGe4TwoInteriorMultisetBankProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d : Nat} (hd : 10 ≤ d) :
    Function.Injective (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d) := by
  intro u v h
  have hv : dGe4TwoInteriorMultisetBankDistribution d u =
      dGe4TwoInteriorMultisetBankDistribution d v := by
    funext r
    exact congrArg Fin.val (congrFun h r)
  rcases u with u | i <;> rcases v with v | j
  · exact congrArg Sum.inl (dGe4TwoInteriorLowDistribution_injective hd hv)
  · have hz := congrFun hv (⟨j.1+1, by omega⟩ : Fin (d+1))
    have hle : dGe4TwoInteriorLowDistribution d u ⟨j.1+1, by omega⟩ ≤ 1 := by
      simp only [dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    simp only [dGe4TwoInteriorMultisetBankDistribution,
      dGe4TwoInteriorMultisetDistribution] at hz
    simp at hz
    omega
  · have hz := congrFun hv (⟨i.1+1, by omega⟩ : Fin (d+1))
    have hle : dGe4TwoInteriorLowDistribution d v ⟨i.1+1, by omega⟩ ≤ 1 := by
      simp only [dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
      split <;> omega
    simp only [dGe4TwoInteriorMultisetBankDistribution,
      dGe4TwoInteriorMultisetDistribution] at hz
    simp at hz
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    have hz := congrFun hv (⟨i.1+1, by omega⟩ : Fin (d+1))
    simp only [dGe4TwoInteriorMultisetBankDistribution,
      dGe4TwoInteriorMultisetDistribution] at hz
    by_contra hne
    simp [hne] at hz

private theorem sum_dGe4TwoInteriorMultisetBankDistribution {d : Nat} (hd : 10 ≤ d)
    (t : DGe4TwoInteriorMultisetBankIndex d) :
    ∑ r, dGe4TwoInteriorMultisetBankDistribution d t r = 2 := by
  rcases t with (t | (t | t)) | i
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1.1+1)
      (2*t.1.1+3+t.2.1) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1+1) (t.1+2) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega
  · change ∑ r, dGe4TwoInteriorDistribution d (t.1+2) (t.1+4) r = 2
    apply sum_dGe4TwoInteriorDistribution <;> omega
  · change ∑ r, dGe4TwoInteriorMultisetDistribution d (i.1+1) (i.1+1) r = 2
    simp only [dGe4TwoInteriorMultisetDistribution, Finset.sum_add_distrib]
    rw [sum_eq_value (by omega)]

theorem indexedDGe4Profile_twoInteriorMultisetBank_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (t : DGe4TwoInteriorMultisetBankIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t)).Nonempty := by
  let dist := dGe4TwoInteriorMultisetBankDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorMultisetBankDistribution hd t
  let st := dGe4StateOfDistribution G himp hdblock dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hdblock st,
    decodeDGe4RankDistribution_mem G himp hdblock st⟩

theorem indexedDGe4Profile_twoInteriorMultisetBank_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (t : DGe4TwoInteriorMultisetBankIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  obtain ⟨p, hp0, hpd, hpval⟩ : ∃ p : Fin (d+1), 0 < p.1 ∧ p.1 < d ∧
      0 < dGe4TwoInteriorMultisetBankDistribution d t p := by
    rcases t with t | i
    · let p : Fin (d+1) := ⟨(dGe4TwoInteriorLowRanks d t).1, by
        rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega⟩
      refine ⟨p, ?_, ?_, ?_⟩
      · dsimp [p]
        rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
      · dsimp [p]
        rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
      · simp only [dGe4TwoInteriorMultisetBankDistribution,
          dGe4TwoInteriorLowDistribution, dGe4TwoInteriorDistribution]
        dsimp [p]
        rcases t with t | (t | t) <;> simp [dGe4TwoInteriorLowRanks] <;> omega
    · have hi0 := i.isLt
      have hd1 : d-1+1=d := by omega
      have hi : i.1+1 < d := by omega
      refine ⟨⟨i.1+1, Nat.lt_succ_of_lt hi⟩, Nat.succ_pos i.1, hi, ?_⟩
      simp [dGe4TwoInteriorMultisetBankDistribution,
        dGe4TwoInteriorMultisetDistribution]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    exact hpval
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hdblock C
  have hone : ∃ j ∈ C.1, x j = true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock x C.1 = 0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i ∈ C.1, x i = false := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ C.1, x i = true := by
      intro i hi
      cases hxi : x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1 = d := by
      unfold onesInBlock
      rw [show {i | i ∈ C.1 ∧ x i = true} = C.1 by
        apply Set.ext
        intro i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

theorem indexedDGe4Profile_twoInteriorMultisetBank_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (t : DGe4TwoInteriorMultisetBankIndex d) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4TwoInteriorMultisetBankDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorMultisetBankDistribution hd t
  change relationStabilizer (DGe4RankDistributionProfile G himp d dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hdblock (by omega) dist (dGe4StateOfDistribution G himp hdblock dist hdist)
  rw [hs]
  exact dGe4TwoInteriorMultisetBankDistribution_nondegenerate hd t

theorem exists_twoInteriorMultisetBankProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    ∃ t : DGe4TwoInteriorMultisetBankIndex d,
      dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4TwoInteriorMultisetBankIndex d) := by
    rw [hs] at hS
    have heq : 2*d*2 = 4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (four_mul_d_sub_three_lt_multisetBank_card hd)
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorMultisetBankIndex d,
      dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorMultisetBankIndex d → S := fun t =>
      ⟨dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorMultisetBankProfileIndex_injective G himp hs hd
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t, ht, indexedDGe4Profile_twoInteriorMultisetBank_nonempty
    G himp hdblock hs hd t,
    indexedDGe4Profile_twoInteriorMultisetBank_stabilizer_le G himp hdblock hs hd t⟩

theorem exists_selected_channels_and_twoInteriorMultisetBank_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card ≤ 2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp d base u)) → τ ∈ G) ∧
      ∃ t : DGe4TwoInteriorMultisetBankIndex d,
        dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t ∉ S ∧
        let u := dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧
        (∀ x, q x = x ↔ x ∈ indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u) ≤
          blockSystemStabilizer G himp := by
  have hd4 : 4 ≤ d := by omega
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdblock hd4 base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_twoInteriorMultisetBankProfileIndex_not_mem G himp hdblock hs hd S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ ∈ Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_twoInteriorMultisetBank_every_row_moved
      G himp hdblock hs hd t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

theorem imprimitive_dGe4_twoBlocks_multiset_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base = G) (hfpf : FixedPointFree base) :
    NoNoRepresentable G := by
  classical
  obtain ⟨S, _hScard, hrecover, t, htS, hqG, hfix, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_twoInteriorMultisetBank_identityInsertion
      HB G himp hdblock hs hd base hexact hfpf
  let u := dGe4TwoInteriorMultisetBankProfileIndex G himp hs d t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [← hfix (x.rightAct τ), ← hfix x]
      exact h x
    have hτW : τ ∈ blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u, heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q = G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q, hSym, ?_⟩
  constructor
  · obtain ⟨x, hx⟩ := htNonempty
    exact ⟨x, (hfix x).2 hx⟩
  · intro x hx
    have hxProfile : x ∈ indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

theorem imprimitive_dGe4_twoBlocks_multiset_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd : 10 ≤ d) (_hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨i, hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G := G) hrep with hFPF | hNoNo
  · obtain ⟨base, hexact, hfpf⟩ := hFPF
    exact imprimitive_dGe4_twoBlocks_multiset_noNo_of_exact_fpf_base
      HB G himp hdblock hs hd base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
