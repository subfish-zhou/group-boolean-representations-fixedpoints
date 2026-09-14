import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4InteriorMultisets

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- The 36 unordered pairs of interior ranks of a nine-point block. -/
def DGe4TwoInteriorMultisetD9Index := Σ i : Fin 8, Fin (8 - i.1)

noncomputable instance : Fintype DGe4TwoInteriorMultisetD9Index :=
  inferInstanceAs (Fintype (Σ i : Fin 8, Fin (8 - i.1)))

/-- The lower and upper rank represented by a triangular index. -/
def dGe4TwoInteriorMultisetD9Ranks (t : DGe4TwoInteriorMultisetD9Index) : Nat × Nat :=
  (t.1.1 + 1, t.1.1 + t.2.1 + 1)

/-- All actual two-block interior-rank multisets for `d=9`. -/
def dGe4TwoInteriorMultisetD9Distribution
    (t : DGe4TwoInteriorMultisetD9Index) : Fin 10 → Nat :=
  dGe4TwoInteriorMultisetDistribution 9
    (dGe4TwoInteriorMultisetD9Ranks t).1 (dGe4TwoInteriorMultisetD9Ranks t).2

@[simp] theorem card_DGe4TwoInteriorMultisetD9Index :
    Fintype.card DGe4TwoInteriorMultisetD9Index = 36 := by
  rw [show Fintype.card DGe4TwoInteriorMultisetD9Index =
      ∑ i : Fin 8, Fintype.card (Fin (8-i.1)) by
    exact Fintype.card_sigma]
  norm_num [Fin.sum_univ_succ]

/-- The divisibility obstruction at `d=9`: an equality would force both ranks
into `{3,6}`, where the three ordered possibilities all contradict it. -/
theorem dGe4TwoInteriorMultiset_d9_arithmetic
    {p q : Nat} (hp0 : 0 < p) (hpq : p ≤ q) (hq9 : q < 9) :
    9 * (p*(p-1) + q*(q-1)) ≠ 16*p*q := by
  intro heq
  have h9 : 9 ∣ p*q := by
    apply (show Nat.Coprime 9 16 by norm_num).dvd_of_dvd_mul_left
    exact ⟨p*(p-1)+q*(q-1), by simpa [mul_assoc] using heq.symm⟩
  have h3 : 3 ∣ p ∨ 3 ∣ q := by
    apply (Nat.prime_three.dvd_mul).mp
    exact dvd_trans (by norm_num : 3 ∣ 9) h9
  rcases h9 with ⟨k, hk⟩
  rcases h3 with hp3 | hq3
  · rcases hp3 with ⟨a, ha⟩
    have hp : p = 3 ∨ p = 6 := by omega
    rcases hp with rfl | rfl
    · have hq : q = 3 ∨ q = 6 := by omega
      rcases hq with rfl | rfl <;> norm_num at heq
    · have hq : q = 6 := by omega
      subst q
      norm_num at heq
  · rcases hq3 with ⟨b, hb⟩
    have hq : q = 3 ∨ q = 6 := by omega
    rcases hq with rfl | rfl
    · have hp : p = 3 := by omega
      subst p
      norm_num at heq
    · have hp : p = 3 ∨ p = 6 := by omega
      rcases hp with rfl | rfl <;> norm_num at heq

/-- Every one of the 36 interior rank multisets is moment-nondegenerate. -/
theorem dGe4TwoInteriorMultisetD9Distribution_nondegenerate
    (t : DGe4TwoInteriorMultisetD9Index) :
    DGe4RankMomentNondegenerate 9 2
      (dGe4TwoInteriorMultisetD9Distribution t) := by
  let p := (dGe4TwoInteriorMultisetD9Ranks t).1
  let q := (dGe4TwoInteriorMultisetD9Ranks t).2
  rw [dGe4TwoInteriorMultisetD9Distribution,
    dGe4TwoInteriorMultiset_nondegenerate_iff (by norm_num) (by
      dsimp [p, dGe4TwoInteriorMultisetD9Ranks]
      omega) (by
      dsimp [q, dGe4TwoInteriorMultisetD9Ranks]
      omega)]
  norm_num
  exact dGe4TwoInteriorMultiset_d9_arithmetic (by
    dsimp [p, dGe4TwoInteriorMultisetD9Ranks]
    omega) (by
    dsimp [p, q, dGe4TwoInteriorMultisetD9Ranks]
    omega) (by
    dsimp [q, dGe4TwoInteriorMultisetD9Ranks]
    omega)

/-- The exact first and second moments recover an unordered pair, because the
triangular coordinates put its two ranks in increasing order. -/
theorem dGe4TwoInteriorMultisetD9Distribution_injective :
    Function.Injective dGe4TwoInteriorMultisetD9Distribution := by
  intro u v huv
  let pu := (dGe4TwoInteriorMultisetD9Ranks u).1
  let qu := (dGe4TwoInteriorMultisetD9Ranks u).2
  let pv := (dGe4TwoInteriorMultisetD9Ranks v).1
  let qv := (dGe4TwoInteriorMultisetD9Ranks v).2
  have huMom := moments_dGe4TwoInteriorMultisetDistribution
    (d := 9) (p := pu) (q := qu) (by
      dsimp [pu, dGe4TwoInteriorMultisetD9Ranks]; omega) (by
      dsimp [qu, dGe4TwoInteriorMultisetD9Ranks]; omega)
  have hvMom := moments_dGe4TwoInteriorMultisetDistribution
    (d := 9) (p := pv) (q := qv) (by
      dsimp [pv, dGe4TwoInteriorMultisetD9Ranks]; omega) (by
      dsimp [qv, dGe4TwoInteriorMultisetD9Ranks]; omega)
  have hfirstMoment := congrArg (dGe4RankFirstMoment 9) huv
  have hfirst : pu + qu = pv + qv := by
    rw [dGe4TwoInteriorMultisetD9Distribution, huMom.1,
      dGe4TwoInteriorMultisetD9Distribution, hvMom.1] at hfirstMoment
    exact hfirstMoment
  have hsecondMoment := congrArg (dGe4RankSecondFallingMoment 9) huv
  have hsecond : pu*(pu-1)+qu*(qu-1) = pv*(pv-1)+qv*(qv-1) := by
    rw [dGe4TwoInteriorMultisetD9Distribution, huMom.2,
      dGe4TwoInteriorMultisetD9Distribution, hvMom.2] at hsecondMoment
    exact hsecondMoment
  have hpu : pu = pv := by
    have hu0 : 0 < pu := by dsimp [pu, dGe4TwoInteriorMultisetD9Ranks]; omega
    have hv0 : 0 < pv := by dsimp [pv, dGe4TwoInteriorMultisetD9Ranks]; omega
    have huq : pu ≤ qu := by dsimp [pu, qu, dGe4TwoInteriorMultisetD9Ranks]; omega
    have hvq : pv ≤ qv := by dsimp [pv, qv, dGe4TwoInteriorMultisetD9Ranks]; omega
    have hcast1 := congrArg (fun z : Nat => (z : Int)) hfirst
    have hcast2 := congrArg (fun z : Nat => (z : Int)) hsecond
    push_cast [Nat.cast_sub (by omega : 1 ≤ pu), Nat.cast_sub (by omega : 1 ≤ qu),
      Nat.cast_sub (by omega : 1 ≤ pv), Nat.cast_sub (by omega : 1 ≤ qv)] at hcast1 hcast2
    by_contra hne
    have : (pu : Int) < pv ∨ (pv : Int) < pu := by omega
    rcases this with hlt | hlt <;> nlinarith
  have hqu : qu = qv := by omega
  rcases u with ⟨ui, uj⟩
  rcases v with ⟨vi, vj⟩
  dsimp [pu, pv, qu, qv, dGe4TwoInteriorMultisetD9Ranks] at hpu hqu
  have hi : ui = vi := by
    apply Fin.ext
    omega
  subst vi
  have hj : uj = vj := by
    apply Fin.ext
    omega
  subst vj
  rfl

/-! ## Actual profile and NoNo chain -/

variable {n : Nat}

noncomputable def dGe4TwoInteriorMultisetD9ProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) :
    DGe4TwoInteriorMultisetD9Index → DGe4ProfileIndex G himp 9 := fun t r =>
  ⟨dGe4TwoInteriorMultisetD9Distribution t r, by
    rw [hs]
    simp only [dGe4TwoInteriorMultisetD9Distribution,
      dGe4TwoInteriorMultisetDistribution]
    split <;> split <;> omega⟩

@[simp] theorem values_dGe4TwoInteriorMultisetD9ProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (t : DGe4TwoInteriorMultisetD9Index) :
    dGe4ProfileIndexValues G himp 9
      (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t) =
        dGe4TwoInteriorMultisetD9Distribution t := by
  rfl

theorem dGe4TwoInteriorMultisetD9ProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) :
    Function.Injective (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs) := by
  intro u v h
  apply dGe4TwoInteriorMultisetD9Distribution_injective
  funext r
  exact congrArg Fin.val (congrFun h r)

private theorem d9_sum_eq_value {a : Nat} (ha : a < 10) (f : Fin 10 → Nat) :
    (∑ r : Fin 10, if r.1 = a then f r else 0) = f ⟨a,ha⟩ := by
  classical
  simpa [Fin.ext_iff] using (Fintype.sum_ite_eq' (⟨a,ha⟩ : Fin 10) f)

private theorem sum_dGe4TwoInteriorMultisetD9Distribution
    (t : DGe4TwoInteriorMultisetD9Index) :
    ∑ r, dGe4TwoInteriorMultisetD9Distribution t r = 2 := by
  simp only [dGe4TwoInteriorMultisetD9Distribution,
    dGe4TwoInteriorMultisetDistribution, Finset.sum_add_distrib]
  rw [d9_sum_eq_value (by
    dsimp [dGe4TwoInteriorMultisetD9Ranks]; omega),
    d9_sum_eq_value (by
      dsimp [dGe4TwoInteriorMultisetD9Ranks]; omega)]

 theorem indexedDGe4Profile_twoInteriorMultisetD9_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (t : DGe4TwoInteriorMultisetD9Index) :
    (indexedDGe4Profile G himp 9
      (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t)).Nonempty := by
  let dist := dGe4TwoInteriorMultisetD9Distribution t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorMultisetD9Distribution t
  let st := dGe4StateOfDistribution G himp hdblock dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hdblock st,
    decodeDGe4RankDistribution_mem G himp hdblock st⟩

theorem indexedDGe4Profile_twoInteriorMultisetD9_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (t : DGe4TwoInteriorMultisetD9Index) :
    ∀ x ∈ indexedDGe4Profile G himp 9
      (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  let p : Fin 10 := ⟨(dGe4TwoInteriorMultisetD9Ranks t).1, by
    dsimp [dGe4TwoInteriorMultisetD9Ranks]; omega⟩
  have hp0 : 0 < p.1 := by dsimp [p, dGe4TwoInteriorMultisetD9Ranks]; omega
  have hp9 : p.1 < 9 := by dsimp [p, dGe4TwoInteriorMultisetD9Ranks]; omega
  have hpval : 0 < dGe4TwoInteriorMultisetD9Distribution t p := by
    simp [p, dGe4TwoInteriorMultisetD9Distribution,
      dGe4TwoInteriorMultisetDistribution]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by
    rw [hx p]
    exact hpval
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = 9 := minimalBlockIndex_ncard_eq_d G himp hdblock C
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
    have hf : onesInBlock x C.1 = 9 := by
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

theorem indexedDGe4Profile_twoInteriorMultisetD9_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (t : DGe4TwoInteriorMultisetD9Index) :
    relationStabilizer (indexedDGe4Profile G himp 9
      (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4TwoInteriorMultisetD9Distribution t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_dGe4TwoInteriorMultisetD9Distribution t
  change relationStabilizer (DGe4RankDistributionProfile G himp 9 dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hdblock (by norm_num) dist (dGe4StateOfDistribution G himp hdblock dist hdist)
  rw [hs]
  exact dGe4TwoInteriorMultisetD9Distribution_nondegenerate t

theorem exists_twoInteriorMultisetD9ProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (S : Finset (DGe4ProfileIndex G himp 9))
    (hS : S.card ≤ 2*9*blockCount G himp-3) :
    ∃ t : DGe4TwoInteriorMultisetD9Index,
      dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t ∉ S ∧
      (indexedDGe4Profile G himp 9
        (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp 9
        (dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card DGe4TwoInteriorMultisetD9Index := by
    rw [hs] at hS
    rw [card_DGe4TwoInteriorMultisetD9Index]
    omega
  obtain ⟨t, ht⟩ : ∃ t : DGe4TwoInteriorMultisetD9Index,
      dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4TwoInteriorMultisetD9Index → S := fun t =>
      ⟨dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t, h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4TwoInteriorMultisetD9ProfileIndex_injective G himp hs
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t, ht, indexedDGe4Profile_twoInteriorMultisetD9_nonempty
    G himp hdblock hs t,
    indexedDGe4Profile_twoInteriorMultisetD9_stabilizer_le G himp hdblock hs t⟩

theorem exists_selected_channels_and_twoInteriorMultisetD9_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp 9),
      S.card ≤ 2*9*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ ∈ blockSystemStabilizer G himp →
        (∀ u ∈ S, τ ∈ Sym (dGe4ProfileChannel G himp 9 base u)) → τ ∈ G) ∧
      ∃ t : DGe4TwoInteriorMultisetD9Index,
        dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t ∉ S ∧
        let u := dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t
        let q := dGe4ProfileIdentityInsertion G himp 9 base u
        IsGMap G q ∧
        (∀ x, q x = x ↔ x ∈ indexedDGe4Profile G himp 9 u) ∧
        (indexedDGe4Profile G himp 9 u).Nonempty ∧
        (∀ x ∈ indexedDGe4Profile G himp 9 u,
          ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x) ∧
        relationStabilizer (indexedDGe4Profile G himp 9 u) ≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdblock (by norm_num) base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_twoInteriorMultisetD9ProfileIndex_not_mem G himp hdblock hs S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ ∈ Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_twoInteriorMultisetD9_every_row_moved
      G himp hdblock hs t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

theorem imprimitive_dGe4_twoBlocks_d9_multiset_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
    (base : BoolSeq n → BoolSeq n) (hexact : Sym base = G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S, _hScard, hrecover, t, htS, hqG, hfix, htNonempty, htMoved, htStab⟩ :=
    exists_selected_channels_and_twoInteriorMultisetD9_identityInsertion
      HB G himp hdblock hs base hexact hfpf
  let u := dGe4TwoInteriorMultisetD9ProfileIndex G himp hs t
  let q := dGe4ProfileIdentityInsertion G himp 9 base u
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ ∈ relationStabilizer (indexedDGe4Profile G himp 9 u) := by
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
    have hxProfile : x ∈ indexedDGe4Profile G himp 9 u := (hfix x).1 hx
    obtain ⟨σ, hσG, hσne, hσmove⟩ := htMoved x hxProfile
    exact ⟨σ, by simpa [hSym] using hσG, hσne, hσmove⟩

theorem imprimitive_dGe4_twoBlocks_d9_multiset_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = 9) (hs : blockCount G himp = 2)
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
    exact imprimitive_dGe4_twoBlocks_d9_multiset_noNo_of_exact_fpf_base
      HB G himp hdblock hs base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
