import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4InteriorMultisetsD9

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-! Endpoint-augmented unordered rank pairs for the remaining two-block cases.
The six summands are respectively `(0,q)`, `(p,d)`, the far triangle,
the adjacent diagonal, the repeated-rank diagonal, and the single extra
`(2,4)` needed only at `d=6`.  Thus no element has both ranks at endpoints. -/

def DGe4EndpointAugmentedLowIndex (d : Nat) :=
  Fin (d-2) ⊕ Fin (d-2) ⊕
  (((i : Fin ((d-1)/2)) × Fin (d-(2*i.1+3))) ⊕
    Fin (d-2) ⊕ Fin (d-1) ⊕ Fin (7-d))

noncomputable instance (d : Nat) : Fintype (DGe4EndpointAugmentedLowIndex d) :=
  inferInstanceAs (Fintype (Fin (d-2) ⊕ Fin (d-2) ⊕
    (((i : Fin ((d-1)/2)) × Fin (d-(2*i.1+3))) ⊕
      Fin (d-2) ⊕ Fin (d-1) ⊕ Fin (7-d))))

def dGe4EndpointAugmentedLowRanks (d : Nat) :
    DGe4EndpointAugmentedLowIndex d → Nat × Nat
  | Sum.inl i => (0, i.1+2)
  | Sum.inr (Sum.inl i) => (i.1+1, d)
  | Sum.inr (Sum.inr (Sum.inl t)) => (t.1.1+1, 2*t.1.1+3+t.2.1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => (i.1+1, i.1+2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => (i.1+1, i.1+1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => (2,4)

def dGe4EndpointAugmentedLowDistribution (d : Nat)
    (t : DGe4EndpointAugmentedLowIndex d) : Fin (d+1) → Nat :=
  dGe4TwoInteriorMultisetDistribution d
    (dGe4EndpointAugmentedLowRanks d t).1
    (dGe4EndpointAugmentedLowRanks d t).2

private theorem endpointLow_sum_eq_value {d a : Nat} (ha : a < d+1)
    (f : Fin (d+1) → Nat) :
    (∑ r : Fin (d+1), if r.1 = a then f r else 0) = f ⟨a,ha⟩ := by
  classical
  simpa [Fin.ext_iff] using (Fintype.sum_ite_eq' (⟨a,ha⟩ : Fin (d+1)) f)

private theorem moments_endpointLow {d p q : Nat} (hpd : p ≤ d) (hqd : q ≤ d) :
    dGe4RankFirstMoment d (dGe4TwoInteriorMultisetDistribution d p q) = p+q ∧
    dGe4RankSecondFallingMoment d (dGe4TwoInteriorMultisetDistribution d p q) =
      p*(p-1)+q*(q-1) := by
  classical
  constructor <;> simp only [dGe4RankFirstMoment, dGe4RankSecondFallingMoment,
    dGe4TwoInteriorMultisetDistribution, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul]
  · rw [endpointLow_sum_eq_value (by omega), endpointLow_sum_eq_value (by omega)]
  · rw [endpointLow_sum_eq_value (by omega), endpointLow_sum_eq_value (by omega)]

private theorem differentMoment_endpointLow {d p q : Nat} (hpd : p ≤ d) (hqd : q ≤ d) :
    dGe4RankDifferentMoment d (dGe4TwoInteriorMultisetDistribution d p q) = 2*p*q := by
  rw [dGe4RankDifferentMoment, (moments_endpointLow hpd hqd).1,
    (moments_endpointLow hpd hqd).2]
  have hp : p*(p-1)+p=p^2 := by rcases p with _ | p <;> simp [pow_two] <;> ring
  have hq : q*(q-1)+q=q^2 := by rcases q with _ | q <;> simp [pow_two] <;> ring
  have hsum : p*(p-1)+q*(q-1)+(p+q)=p^2+q^2 := by
    calc
      _ = (p*(p-1)+p)+(q*(q-1)+q) := by omega
      _ = _ := by rw [hp,hq]
  rw [hsum]
  have hsquare : (p+q)*(p+q)=p^2+q^2+2*p*q := by ring
  omega

private theorem endpointLow_nondegenerate_iff {d p q : Nat} (hd : 0 < d)
    (hpd : p ≤ d) (hqd : q ≤ d) :
    DGe4RankMomentNondegenerate d 2 (dGe4TwoInteriorMultisetDistribution d p q) ↔
      d*(p*(p-1)+q*(q-1)) ≠ 2*(d-1)*p*q := by
  rw [DGe4RankMomentNondegenerate, (moments_endpointLow hpd hqd).2,
    differentMoment_endpointLow hpd hqd]
  norm_num
  rw [show (p*(p-1)+q*(q-1))*(2*d^2)=
      (2*d)*(d*(p*(p-1)+q*(q-1))) by ring,
    show 2*p*q*(2*d*(d-1))=(2*d)*(2*(d-1)*p*q) by ring]
  constructor
  · exact fun hne heq => hne (congrArg (fun z => (2*d)*z) heq)
  · exact fun hne heq => hne (Nat.mul_left_cancel (by omega) heq)

private theorem multiset_eq_distinct {d p q : Nat} (hpq : p ≠ q) :
    dGe4TwoInteriorMultisetDistribution d p q = dGe4TwoInteriorDistribution d p q := by
  funext r
  simp only [dGe4TwoInteriorMultisetDistribution, dGe4TwoInteriorDistribution]
  by_cases hp : r.1=p <;> by_cases hq : r.1=q <;> simp [hp,hq] <;> omega

@[simp] theorem card_DGe4EndpointAugmentedLowIndex_d6 :
    Fintype.card (DGe4EndpointAugmentedLowIndex 6) = 22 := by
  simp [DGe4EndpointAugmentedLowIndex, Fintype.card_sigma, Fin.sum_univ_succ]

@[simp] theorem card_DGe4EndpointAugmentedLowIndex_d7 :
    Fintype.card (DGe4EndpointAugmentedLowIndex 7) = 27 := by
  simp [DGe4EndpointAugmentedLowIndex, Fintype.card_sigma, Fin.sum_univ_succ]

@[simp] theorem card_DGe4EndpointAugmentedLowIndex_d8 :
    Fintype.card (DGe4EndpointAugmentedLowIndex 8) = 34 := by
  simp [DGe4EndpointAugmentedLowIndex, Fintype.card_sigma, Fin.sum_univ_succ]

theorem four_mul_d_sub_three_lt_endpointAugmentedLow_card {d : Nat}
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) :
    4*d-3 < Fintype.card (DGe4EndpointAugmentedLowIndex d) := by
  simp only [DGe4EndpointAugmentedLowIndex, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma]
  have htwo : 2 ≤ (d - 1) / 2 := by omega
  let i0 : Fin ((d - 1) / 2) := ⟨0, by omega⟩
  let i1 : Fin ((d - 1) / 2) := ⟨1, htwo⟩
  have hi : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let f : Fin ((d - 1) / 2) → Nat := fun x => d - (2 * x.1 + 3)
  have hsum : d - 3 + (d - 5) ≤ ∑ x, f x := by
    have hsub :
        ({i0, i1} : Finset (Fin ((d - 1) / 2))) ⊆ Finset.univ := by
      simp
    have hle := Finset.sum_le_sum_of_subset (f := f) hsub
    simpa [f, i0, i1, hi] using hle
  change 4 * d - 3 <
    d - 2 + (d - 2 + ((∑ x, f x) + (d - 2 + (d - 1 + (7 - d)))))
  omega

theorem dGe4EndpointAugmentedLowDistribution_nondegenerate {d : Nat}
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) (t : DGe4EndpointAugmentedLowIndex d) :
    DGe4RankMomentNondegenerate d 2 (dGe4EndpointAugmentedLowDistribution d t) := by
  rcases t with i | (i | (t | (i | (i | i))))
  · rw [dGe4EndpointAugmentedLowDistribution, endpointLow_nondegenerate_iff (by omega)
      (by simp [dGe4EndpointAugmentedLowRanks]) (by dsimp [dGe4EndpointAugmentedLowRanks]; omega)]
    dsimp [dGe4EndpointAugmentedLowRanks]
    intro h
    have hq : 0 < (i.1+2)*((i.1+2)-1) := Nat.mul_pos (by omega) (by omega)
    have : 0 < d*((i.1+2)*((i.1+2)-1)) := Nat.mul_pos (by omega) hq
    have hz : d*((i.1+2)*((i.1+2)-1)) = 0 := by simpa using h
    exact (Nat.ne_of_gt this) hz
  · rw [dGe4EndpointAugmentedLowDistribution, endpointLow_nondegenerate_iff (by omega)
      (by dsimp [dGe4EndpointAugmentedLowRanks]; omega) (by simp [dGe4EndpointAugmentedLowRanks])]
    dsimp [dGe4EndpointAugmentedLowRanks]
    intro h
    have hcNat : (i.1+1)*((i.1+1)-1)+d*(d-1)=2*(d-1)*(i.1+1) := by
      have hfac : d*((i.1+1)*((i.1+1)-1)+d*(d-1)) =
          d*(2*(d-1)*(i.1+1)) := by
        calc
          _ = 2*(d-1)*(i.1+1)*d := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using h
          _ = _ := by ring
      exact Nat.mul_left_cancel (by omega) hfac
    have hc := congrArg (fun z : Nat => (z : Int)) hcNat
    push_cast [Nat.cast_sub (by omega : 1 ≤ i.1+1),
      Nat.cast_sub (by omega : 1 ≤ d)] at hc
    have hi : i.1+3 ≤ d := by omega
    have hic : (i.1:Int)+3 ≤ d := by exact_mod_cast hi
    nlinarith
  · rw [dGe4EndpointAugmentedLowDistribution, multiset_eq_distinct (by
      dsimp [dGe4EndpointAugmentedLowRanks]; omega)]
    apply dGe4TwoInteriorDistribution_nondegenerate_far <;>
      dsimp [dGe4EndpointAugmentedLowRanks] <;> omega
  · rw [dGe4EndpointAugmentedLowDistribution, multiset_eq_distinct (by
      dsimp [dGe4EndpointAugmentedLowRanks]; omega)]
    apply dGe4TwoInteriorDistribution_nondegenerate_adjacent <;>
      dsimp [dGe4EndpointAugmentedLowRanks] <;> omega
  · exact dGe4TwoInteriorMultiset_diagonal_nondegenerate (by
      dsimp [dGe4EndpointAugmentedLowRanks]; omega) (by
      dsimp [dGe4EndpointAugmentedLowRanks]; omega)
  · have hd : d=6 := by have := i.isLt; omega
    subst d
    rw [dGe4EndpointAugmentedLowDistribution, endpointLow_nondegenerate_iff (by norm_num)
      (by norm_num [dGe4EndpointAugmentedLowRanks])
      (by norm_num [dGe4EndpointAugmentedLowRanks])]
    norm_num [dGe4EndpointAugmentedLowRanks]

private theorem endpointLowRanks_injective {d : Nat} (hd6 : 6 ≤ d) (hd8 : d ≤ 8) :
    Function.Injective (dGe4EndpointAugmentedLowRanks d) := by
  intro u v h
  rcases u with u | (u | (u | (u | (u | u)))) <;>
    rcases v with v | (v | (v | (v | (v | v)))) <;>
    simp only [dGe4EndpointAugmentedLowRanks, Prod.mk.injEq] at h
  all_goals try omega
  · congr 1; apply Fin.ext; omega
  · congr 2; apply Fin.ext; omega
  · apply congrArg (fun z => Sum.inr (Sum.inr (Sum.inl z)))
    rcases u with ⟨ui,uj⟩
    rcases v with ⟨vi,vj⟩
    have hfst : ui = vi := Fin.ext (Nat.add_right_cancel h.1)
    subst vi
    have hsnd : uj.1 = vj.1 := Nat.add_left_cancel h.2
    exact congrArg (Sigma.mk ui) (Fin.ext hsnd)
  · apply congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inl z))))
    apply Fin.ext; omega
  · apply congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))))
    apply Fin.ext; omega
  · apply congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))))
    apply Fin.ext
    have hu := u.isLt
    have hv := v.isLt
    omega

theorem dGe4EndpointAugmentedLowDistribution_injective {d : Nat}
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) :
    Function.Injective (dGe4EndpointAugmentedLowDistribution d) := by
  intro u v huv
  let pu := (dGe4EndpointAugmentedLowRanks d u).1
  let qu := (dGe4EndpointAugmentedLowRanks d u).2
  let pv := (dGe4EndpointAugmentedLowRanks d v).1
  let qv := (dGe4EndpointAugmentedLowRanks d v).2
  have huLe : pu ≤ d ∧ qu ≤ d := by
    dsimp [pu,qu]; rcases u with u | (u | (u | (u | (u | u)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega
  have hvLe : pv ≤ d ∧ qv ≤ d := by
    dsimp [pv,qv]; rcases v with v | (v | (v | (v | (v | v)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega
  have hm1 := congrArg (dGe4RankFirstMoment d) huv
  have hm2 := congrArg (dGe4RankSecondFallingMoment d) huv
  have hsum : pu+qu=pv+qv := by
    rw [dGe4EndpointAugmentedLowDistribution,
      (moments_endpointLow huLe.1 huLe.2).1,
      dGe4EndpointAugmentedLowDistribution,
      (moments_endpointLow hvLe.1 hvLe.2).1] at hm1
    exact hm1
  have hfall : pu*(pu-1)+qu*(qu-1)=pv*(pv-1)+qv*(qv-1) := by
    rw [dGe4EndpointAugmentedLowDistribution,
      (moments_endpointLow huLe.1 huLe.2).2,
      dGe4EndpointAugmentedLowDistribution,
      (moments_endpointLow hvLe.1 hvLe.2).2] at hm2
    exact hm2
  have huord : pu ≤ qu := by
    dsimp [pu,qu]; rcases u with u | (u | (u | (u | (u | u)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega
  have hvord : pv ≤ qv := by
    dsimp [pv,qv]; rcases v with v | (v | (v | (v | (v | v)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega
  have hsquares : pu^2+qu^2=pv^2+qv^2 := by
    have hu : pu*(pu-1)+pu=pu^2 := by rcases pu with _ | p <;> simp [pow_two] <;> ring
    have huq : qu*(qu-1)+qu=qu^2 := by rcases qu with _ | q <;> simp [pow_two] <;> ring
    have hv : pv*(pv-1)+pv=pv^2 := by rcases pv with _ | p <;> simp [pow_two] <;> ring
    have hvq : qv*(qv-1)+qv=qv^2 := by rcases qv with _ | q <;> simp [pow_two] <;> ring
    omega
  have hp : pu=pv := by
    by_contra hn
    have hcast1 := congrArg (fun z : Nat => (z:Int)) hsum
    have hcast2 := congrArg (fun z : Nat => (z:Int)) hsquares
    push_cast at hcast1 hcast2
    have : (pu:Int)<pv ∨ (pv:Int)<pu := by omega
    rcases this with h | h <;> nlinarith
  have hq : qu=qv := by omega
  apply endpointLowRanks_injective hd6 hd8
  exact Prod.ext hp hq

private theorem sum_endpointAugmentedLowDistribution {d : Nat}
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) (t : DGe4EndpointAugmentedLowIndex d) :
    ∑ r, dGe4EndpointAugmentedLowDistribution d t r = 2 := by
  simp only [dGe4EndpointAugmentedLowDistribution,
    dGe4TwoInteriorMultisetDistribution, Finset.sum_add_distrib]
  rw [endpointLow_sum_eq_value (by
    rcases t with t | (t | (t | (t | (t | t)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega),
    endpointLow_sum_eq_value (by
    rcases t with t | (t | (t | (t | (t | t)))) <;>
      simp [dGe4EndpointAugmentedLowRanks] <;> omega)]

/-! ## Actual profile and NoNo chain -/

variable {n d : Nat}

noncomputable def dGe4EndpointAugmentedLowProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) :
    DGe4EndpointAugmentedLowIndex d → DGe4ProfileIndex G himp d := fun t r =>
  ⟨dGe4EndpointAugmentedLowDistribution d t r, by
    rw [hs]
    simp only [dGe4EndpointAugmentedLowDistribution,
      dGe4TwoInteriorMultisetDistribution]
    split <;> split <;> omega⟩

@[simp] theorem values_dGe4EndpointAugmentedLowProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) (d : Nat) (t : DGe4EndpointAugmentedLowIndex d) :
    dGe4ProfileIndexValues G himp d
      (dGe4EndpointAugmentedLowProfileIndex G himp hs d t) =
        dGe4EndpointAugmentedLowDistribution d t := rfl

theorem dGe4EndpointAugmentedLowProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp = 2) {d : Nat} (hd6 : 6 ≤ d) (hd8 : d ≤ 8) :
    Function.Injective (dGe4EndpointAugmentedLowProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4EndpointAugmentedLowDistribution_injective hd6 hd8
  funext r
  exact congrArg Fin.val (congrFun h r)

theorem indexedDGe4Profile_endpointAugmentedLow_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) (t : DGe4EndpointAugmentedLowIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4EndpointAugmentedLowProfileIndex G himp hs d t)).Nonempty := by
  let dist := dGe4EndpointAugmentedLowDistribution d t
  have hdist : ∑ r, dist r = blockCount G himp := by
    rw [hs]
    exact sum_endpointAugmentedLowDistribution hd6 hd8 t
  let st := dGe4StateOfDistribution G himp hdblock dist hdist
  exact ⟨decodeDGe4RankDistribution G himp hdblock st,
    decodeDGe4RankDistribution_mem G himp hdblock st⟩

theorem indexedDGe4Profile_endpointAugmentedLow_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) (t : DGe4EndpointAugmentedLowIndex d) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4EndpointAugmentedLowProfileIndex G himp hs d t),
      ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  classical
  intro x hx
  obtain ⟨p,hp0,hpd,hpval⟩ : ∃ p : Fin (d+1), 0<p.1 ∧ p.1<d ∧
      0<dGe4EndpointAugmentedLowDistribution d t p := by
    have hd2le : 2 ≤ d := by omega
    have hd1le : 1 ≤ d := by omega
    have hdsub2 : d-2+2=d := Nat.sub_add_cancel hd2le
    have hdsub1 : d-1+1=d := Nat.sub_add_cancel hd1le
    rcases t with i | (i | (u | (i | (i | i))))
    · have hi := i.isLt
      have hirank : i.1+2 < d := by omega
      have hirank' : i.1+2 < d+1 := by omega
      refine ⟨⟨i.1+2,hirank'⟩,Nat.add_pos_right i.1 (by norm_num),hirank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
    · have hi := i.isLt
      have hirank : i.1+1 < d := by omega
      have hirank' : i.1+1 < d+1 := by omega
      refine ⟨⟨i.1+1,hirank'⟩,Nat.succ_pos i.1,hirank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
    · have hi := u.1.isLt
      have hj := u.2.isLt
      have htwodiv : 2*((d-1)/2) ≤ d-1 := Nat.mul_div_le (d-1) 2
      have hbase : 2*u.1.1+3 ≤ d := by omega
      have hdsub : d-(2*u.1.1+3)+(2*u.1.1+3)=d := by omega
      have hfarRank : 2*u.1.1+3+u.2.1 < d := by omega
      have hirank : u.1.1+1 < d := by omega
      have hirank' : u.1.1+1 < d+1 := by omega
      refine ⟨⟨u.1.1+1,hirank'⟩,Nat.succ_pos u.1.1,hirank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
    · have hi := i.isLt
      have hirank : i.1+1 < d := by omega
      have hirank' : i.1+1 < d+1 := by omega
      refine ⟨⟨i.1+1,hirank'⟩,Nat.succ_pos i.1,hirank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
    · have hi := i.isLt
      have hirank : i.1+1 < d := by omega
      have hirank' : i.1+1 < d+1 := by omega
      refine ⟨⟨i.1+1,hirank'⟩,Nat.succ_pos i.1,hirank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
    · have hi := i.isLt
      have hdactual : d=6 := by omega
      have hrank : 2 < d := by omega
      have hrank' : 2 < d+1 := by omega
      refine ⟨⟨2,hrank'⟩,by norm_num,hrank,?_⟩
      simp [dGe4EndpointAugmentedLowDistribution, dGe4EndpointAugmentedLowRanks,
        dGe4TwoInteriorMultisetDistribution]
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock x C.1 = p.1).card := by rw [hx p]; exact hpval
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hdblock C
  have hone : ∃ j∈C.1, x j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock x C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]; ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero : ∃ i∈C.1, x i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, x i=true := by
      intro i hi; cases hxi:x i
      · exact False.elim (h i hi hxi)
      · rfl
    have hf : onesInBlock x C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ x i=true}=C.1 by
        ext i; constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi,hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 x
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

theorem indexedDGe4Profile_endpointAugmentedLow_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard = d) (hs : blockCount G himp = 2)
    (hd6 : 6 ≤ d) (hd8 : d ≤ 8) (t : DGe4EndpointAugmentedLowIndex d) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4EndpointAugmentedLowProfileIndex G himp hs d t)) ≤
      blockSystemStabilizer G himp := by
  let dist := dGe4EndpointAugmentedLowDistribution d t
  have hdist : ∑ r,dist r=blockCount G himp := by
    rw [hs]; exact sum_endpointAugmentedLowDistribution hd6 hd8 t
  change relationStabilizer (DGe4RankDistributionProfile G himp d dist) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hdblock (by omega) dist (dGe4StateOfDistribution G himp hdblock dist hdist)
  rw [hs]
  exact dGe4EndpointAugmentedLowDistribution_nondegenerate hd6 hd8 t

theorem exists_endpointAugmentedLowProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=2)
    (hd6 : 6≤d) (hd8 : d≤8) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card ≤ 2*d*blockCount G himp-3) :
    ∃ t : DGe4EndpointAugmentedLowIndex d,
      dGe4EndpointAugmentedLowProfileIndex G himp hs d t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4EndpointAugmentedLowProfileIndex G himp hs d t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4EndpointAugmentedLowProfileIndex G himp hs d t)) ≤
        blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4EndpointAugmentedLowIndex d) := by
    rw [hs] at hS
    have heq : 2*d*2=4*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (four_mul_d_sub_three_lt_endpointAugmentedLow_card hd6 hd8)
  obtain ⟨t,ht⟩ : ∃ t : DGe4EndpointAugmentedLowIndex d,
      dGe4EndpointAugmentedLowProfileIndex G himp hs d t ∉ S := by
    by_contra h; push_neg at h
    let f : DGe4EndpointAugmentedLowIndex d → S := fun t =>
      ⟨dGe4EndpointAugmentedLowProfileIndex G himp hs d t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4EndpointAugmentedLowProfileIndex_injective G himp hs hd6 hd8
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t,ht,indexedDGe4Profile_endpointAugmentedLow_nonempty
    G himp hdblock hs hd6 hd8 t,
    indexedDGe4Profile_endpointAugmentedLow_stabilizer_le
      G himp hdblock hs hd6 hd8 t⟩

theorem imprimitive_dGe4_twoBlocks_endpointAugmentedLow_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=2)
    (hd6 : 6≤d) (hd8 : d≤8) (base : BoolSeq n → BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdblock (by omega) base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_endpointAugmentedLowProfileIndex_not_mem G himp hdblock hs hd6 hd8 S hS
  let u := dGe4EndpointAugmentedLowProfileIndex G himp hs d t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  have hqG : IsGMap G q := dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  have hfix : ∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d u := fun x =>
    dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x
  have hSymLe : Sym q ≤ G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x; rw [←hfix (x.rightAct τ),←hfix x]; exact h x
    have hτW : τ∈blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq; apply htS; simpa [u,heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_,?_⟩
  · obtain ⟨x,hx⟩ := htNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ :=
      indexedDGe4Profile_endpointAugmentedLow_every_row_moved
        G himp hdblock hs hd6 hd8 t x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

theorem imprimitive_dGe4_twoBlocks_endpointAugmentedLow_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=2)
    (hd6 : 6≤d) (hd8 : d≤8) (_hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF | hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_twoBlocks_endpointAugmentedLow_noNo_of_exact_fpf_base
      HB G himp hdblock hs hd6 hd8 base hexact hfpf
  · exact hNoNo

/-- Actual two-block dispatcher for every block size at least six. -/
theorem imprimitive_dGe4_twoBlocks_dge6_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdblock : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=2)
    (hd6 : 6≤d) (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  by_cases hd8 : d≤8
  · exact imprimitive_dGe4_twoBlocks_endpointAugmentedLow_noNo_HB
      HB G himp hdblock hs hd6 hd8 hne hrep
  by_cases hd9 : d=9
  · subst d
    exact imprimitive_dGe4_twoBlocks_d9_multiset_noNo_HB
      HB G himp hd9 hs hne hrep
  · exact imprimitive_dGe4_twoBlocks_multiset_noNo_HB
      HB G himp hdblock hs (by omega) hne hrep

end BooleanQ2.DanusTransitive
