import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultiset

/-! Endpoint-augmented sorted three-rank profiles. -/
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- A structural sub-bank of endpoint-augmented triples: the middle rank is
interior, while the first and last ranks may be `0` and `d`. -/
structure DGe4EndpointThreeRankIndex (d : Nat) where
  p : Fin (d + 1)
  q : Fin (d + 1)
  r : Fin (d + 1)
  p_le_q : p.1 ≤ q.1
  q_le_r : q.1 ≤ r.1
  q_pos : 0 < q.1
  q_lt : q.1 < d

instance (d : Nat) : Finite (DGe4EndpointThreeRankIndex d) :=
  Finite.of_injective (fun t => (t.p, t.q, t.r)) (by
    intro u v h
    cases u
    cases v
    simp_all)
noncomputable instance (d : Nat) : Fintype (DGe4EndpointThreeRankIndex d) :=
  Fintype.ofFinite _

def DGe4EndpointThreeRankIndex.distribution {d : Nat}
    (t : DGe4EndpointThreeRankIndex d) : Fin (d + 1) → Nat :=
  dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1

theorem dGe4EndpointThreeRankIndex_distribution_injective {d : Nat} :
    Function.Injective (DGe4EndpointThreeRankIndex.distribution (d := d)) := by
  intro u v huv
  have hupq := u.p_le_q
  have huqr := u.q_le_r
  have hvpq := v.p_le_q
  have hvqr := v.q_le_r
  have hp : u.p.1 = v.p.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrFun huv u.p
      simp only [DGe4EndpointThreeRankIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
    · have h := congrFun huv v.p
      simp only [DGe4EndpointThreeRankIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
  have hq : u.q.1 = v.q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := congrFun huv u.q
      simp only [DGe4EndpointThreeRankIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
    · have h := congrFun huv v.q
      simp only [DGe4EndpointThreeRankIndex.distribution,
        dGe4ThreeRankMultisetDistribution] at h
      split_ifs at h <;> omega
  have hm := congrArg (dGe4RankFirstMoment d) huv
  change dGe4RankFirstMoment d
      (dGe4ThreeRankMultisetDistribution d u.p.1 u.q.1 u.r.1) =
    dGe4RankFirstMoment d
      (dGe4ThreeRankMultisetDistribution d v.p.1 v.q.1 v.r.1) at hm
  rw [(moments_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)).1,
    (moments_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)).1] at hm
  have hr : u.r.1 = v.r.1 := by omega
  have hpfin : u.p = v.p := Fin.ext hp
  have hqfin : u.q = v.q := Fin.ext hq
  have hrfin : u.r = v.r := Fin.ext hr
  cases u
  cases v
  simp_all

noncomputable def dGe4EndpointThreeRankProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4EndpointThreeRankIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨t.distribution j, by
    have hle := dGe4ThreeRankMultisetDistribution_le_three
      d t.p.1 t.q.1 t.r.1 j
    change dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1 j <
      blockCount G himp + 1
    rw [hs]
    omega⟩

@[simp] theorem values_dGe4EndpointThreeRankProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) (t : DGe4EndpointThreeRankIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4EndpointThreeRankProfileIndex G himp hs d t) = t.distribution := rfl

theorem dGe4EndpointThreeRankProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 3) (d : Nat) :
    Function.Injective (dGe4EndpointThreeRankProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4EndpointThreeRankIndex_distribution_injective
  funext j
  exact congrArg Fin.val (congrFun h j)

theorem indexedDGe4Profile_endpointThreeRank_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 3)
    (t : DGe4EndpointThreeRankIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4EndpointThreeRankProfileIndex G himp hs d t)).Nonempty := by
  let m := t.distribution
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    exact sum_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)
  let st := dGe4StateOfDistribution G himp hd m hm
  exact ⟨decodeDGe4RankDistribution G himp hd st,
    decodeDGe4RankDistribution_mem G himp hd st⟩

theorem indexedDGe4Profile_endpointThreeRank_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 3)
    (t : DGe4EndpointThreeRankIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4EndpointThreeRankProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  have hqval : 0 < t.distribution t.q := by
    simp [DGe4EndpointThreeRankIndex.distribution,
      dGe4ThreeRankMultisetDistribution]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = t.q.1).card := by
    rw [hx t.q]
    exact hqval
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard = d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hqpos := t.q_pos
  have hqlt := t.q_lt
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
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi, hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose, hzero.choose_spec.2⟩ ⟨hone.choose, hone.choose_spec.2⟩

theorem indexedDGe4Profile_endpointThreeRank_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard = d) (hd4 : 4 ≤ d)
    (hs : blockCount G himp = 3) (t : DGe4EndpointThreeRankIndex d)
    (hnondeg : d * (t.p.1 * (t.p.1 - 1) + t.q.1 * (t.q.1 - 1) +
        t.r.1 * (t.r.1 - 1)) ≠
      (d - 1) * (t.p.1 * t.q.1 + t.p.1 * t.r.1 + t.q.1 * t.r.1)) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4EndpointThreeRankProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  let m := t.distribution
  have hm : ∑ j, m j = blockCount G himp := by
    rw [hs]
    exact sum_dGe4ThreeRankMultisetDistribution (by omega) (by omega) (by omega)
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd hd4 m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  change DGe4RankMomentNondegenerate d 3
    (dGe4ThreeRankMultisetDistribution d t.p.1 t.q.1 t.r.1)
  exact (dGe4ThreeRankMultisetDistribution_nondegenerate_iff_endpoint
    (by omega) (by omega) (by omega) (by omega)).2 hnondeg

end BooleanQ2.DanusTransitive
