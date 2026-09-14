import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FourRankMultiset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-! ## Endpoint-augmented banks for `d=4,5` -/

/-- Nondecreasing triples of ranks in `0,...,d`. -/
def DGe4EndpointTripleIndex (d : Nat) :=
  Σ a : Fin (d+1), Σ b : Fin (d+1-a.1), Fin (d+1-(a.1+b.1))

noncomputable instance (d : Nat) : Fintype (DGe4EndpointTripleIndex d) := by
  unfold DGe4EndpointTripleIndex
  letI (a : Fin (d+1)) : Fintype (Fin (d+1-a.1)) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1)) :
      Fintype (Fin (d+1-(a.1+b.1))) := Fin.fintype _
  infer_instance

@[simp] theorem card_DGe4EndpointTripleIndex_four :
    Fintype.card (DGe4EndpointTripleIndex 4) = 35 := by
  simp only [DGe4EndpointTripleIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointTripleIndex_five :
    Fintype.card (DGe4EndpointTripleIndex 5) = 56 := by
  simp only [DGe4EndpointTripleIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

private def dGe4EndpointTriple (u : DGe4EndpointTripleIndex d) : Nat × Nat × Nat :=
  (u.1.1, u.1.1 + u.2.1.1, u.1.1 + u.2.1.1 + u.2.2.1)

private theorem dGe4EndpointTriple_spec (u : DGe4EndpointTripleIndex d) :
    (dGe4EndpointTriple u).1 ≤ (dGe4EndpointTriple u).2.1 ∧
    (dGe4EndpointTriple u).2.1 ≤ (dGe4EndpointTriple u).2.2 ∧
    (dGe4EndpointTriple u).2.2 ≤ d := by
  have ha := u.1.2
  have hb := u.2.1.2
  have hc := u.2.2.2
  simp only [dGe4EndpointTriple]
  omega

private theorem endpoint_sigma_fin_ext {α : Type} {f : α → Nat} {u v : Σ a, Fin (f a)}
    (hfst : u.1 = v.1) (hval : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  dsimp at hfst hval
  subst v
  have h : hu = hv := Fin.ext hval
  subst hv
  rfl

private theorem dGe4EndpointTriple_injective : Function.Injective (dGe4EndpointTriple (d:=d)) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  simp only [dGe4EndpointTriple, Prod.mk.injEq] at h
  have ha : a.1=a'.1 := h.1
  have hb : b.1=b'.1 := by omega
  have hc : c.1=c'.1 := by omega
  have haa : a=a' := Fin.ext ha
  subst a'
  have hbb : b=b' := Fin.ext hb
  subst b'
  have hcc : c=c' := Fin.ext hc
  subst c'
  rfl

private theorem endpoint_sum_ite_val_eq {d a : Nat} (ha : a < d+1)
    (f : Fin (d+1) → Nat) :
    (∑ j : Fin (d+1), if j.1=a then f j else 0) = f ⟨a,ha⟩ := by
  classical
  let x : Fin (d+1) := ⟨a,ha⟩
  have h := Finset.sum_eq_single_of_mem (s:=Finset.univ)
    (f:=fun j => if j.1=a then f j else 0) x (by simp)
    (fun j _ hne => by
      by_cases hj : j.1=a
      · exact (hne (Fin.ext hj)).elim
      · simp [hj])
  simpa [x] using h

/-- One fixed interior anchor at rank one, and three arbitrary endpoint/interior
ranks.  Thus every profile has a nonconstant block even when endpoints occur. -/
def dGe4EndpointDistribution (d : Nat) (u : DGe4EndpointTripleIndex d) : Fin (d+1) → Nat :=
  let x := dGe4EndpointTriple u
  dGe4FourMultisetDistribution d 1 x.1 x.2.1 x.2.2

private theorem moments_dGe4EndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointTripleIndex d) :
    (∑ j, dGe4EndpointDistribution d u j) = 4 ∧
    dGe4RankFirstMoment d (dGe4EndpointDistribution d u) =
      1+(dGe4EndpointTriple u).1+(dGe4EndpointTriple u).2.1+
        (dGe4EndpointTriple u).2.2 ∧
    dGe4RankSecondFallingMoment d (dGe4EndpointDistribution d u) =
      (dGe4EndpointTriple u).1*((dGe4EndpointTriple u).1-1)+
      (dGe4EndpointTriple u).2.1*((dGe4EndpointTriple u).2.1-1)+
      (dGe4EndpointTriple u).2.2*((dGe4EndpointTriple u).2.2-1) := by
  classical
  let x := dGe4EndpointTriple u
  have hx := dGe4EndpointTriple_spec u
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2 ∧ x.2.2≤d at hx
  unfold dGe4EndpointDistribution dGe4FourMultisetDistribution dGe4RankFirstMoment
    dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  constructor
  · rw [endpoint_sum_ite_val_eq (by omega : 1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.2<d+1)]
  constructor
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [endpoint_sum_ite_val_eq (by omega : 1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.2<d+1)]
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [endpoint_sum_ite_val_eq (by omega : 1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.1<d+1),
      endpoint_sum_ite_val_eq (by omega : x.2.2<d+1)]
    simpa [x]

private theorem differentMoment_dGe4EndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointTripleIndex d) :
    dGe4RankDifferentMoment d (dGe4EndpointDistribution d u) =
      2*((dGe4EndpointTriple u).1+(dGe4EndpointTriple u).2.1+
        (dGe4EndpointTriple u).2.2+
        (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.1+
        (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.2+
        (dGe4EndpointTriple u).2.1*(dGe4EndpointTriple u).2.2) := by
  let x := dGe4EndpointTriple u
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4EndpointDistribution hd u).2.1,
    (moments_dGe4EndpointDistribution hd u).2.2]
  change (1+x.1+x.2.1+x.2.2)*(1+x.1+x.2.1+x.2.2) -
      (x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2*(x.2.2-1)+
        (1+x.1+x.2.1+x.2.2)) =
    2*(x.1+x.2.1+x.2.2+x.1*x.2.1+x.1*x.2.2+x.2.1*x.2.2)
  have ha : x.1*(x.1-1)+x.1=x.1*x.1 := by cases x.1 <;> simp [Nat.succ_mul] <;> ring
  have hb : x.2.1*(x.2.1-1)+x.2.1=x.2.1*x.2.1 := by cases x.2.1 <;> simp [Nat.succ_mul] <;> ring
  have hc : x.2.2*(x.2.2-1)+x.2.2=x.2.2*x.2.2 := by cases x.2.2 <;> simp [Nat.succ_mul] <;> ring
  have hle : x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2*(x.2.2-1)+
      (1+x.1+x.2.1+x.2.2) ≤ (1+x.1+x.2.1+x.2.2)*(1+x.1+x.2.1+x.2.2) := by nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

private def dGe4EndpointGood (d : Nat) (u : DGe4EndpointTripleIndex d) : Prop :=
  let x := dGe4EndpointTriple u
  3*d*(x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2*(x.2.2-1)) ≠
    2*(d-1)*(x.1+x.2.1+x.2.2+x.1*x.2.1+x.1*x.2.2+x.2.1*x.2.2)

private theorem endpoint_nondegenerate_iff {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointTripleIndex d) :
    DGe4RankMomentNondegenerate d 4 (dGe4EndpointDistribution d u) ↔
      dGe4EndpointGood d u := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4EndpointDistribution hd u).2.2,
    differentMoment_dGe4EndpointDistribution hd u]
  unfold dGe4EndpointGood
  dsimp only
  constructor
  · intro h hsmall
    apply h
    calc
      _ = (4*d) * (3*d*((dGe4EndpointTriple u).1*((dGe4EndpointTriple u).1-1)+
          (dGe4EndpointTriple u).2.1*((dGe4EndpointTriple u).2.1-1)+
          (dGe4EndpointTriple u).2.2*((dGe4EndpointTriple u).2.2-1))) := by ring
      _ = (4*d) * (2*(d-1)*((dGe4EndpointTriple u).1+
          (dGe4EndpointTriple u).2.1+(dGe4EndpointTriple u).2.2+
          (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.1+
          (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.2+
          (dGe4EndpointTriple u).2.1*(dGe4EndpointTriple u).2.2)) := by rw [hsmall]
      _ = _ := by ring
  · intro h hbig
    apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*d)
    calc
      (4*d) * (3*d*((dGe4EndpointTriple u).1*((dGe4EndpointTriple u).1-1)+
          (dGe4EndpointTriple u).2.1*((dGe4EndpointTriple u).2.1-1)+
          (dGe4EndpointTriple u).2.2*((dGe4EndpointTriple u).2.2-1))) = _ := by ring
      _ = _ := hbig
      _ = (4*d) * (2*(d-1)*((dGe4EndpointTriple u).1+
          (dGe4EndpointTriple u).2.1+(dGe4EndpointTriple u).2.2+
          (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.1+
          (dGe4EndpointTriple u).1*(dGe4EndpointTriple u).2.2+
          (dGe4EndpointTriple u).2.1*(dGe4EndpointTriple u).2.2)) := by ring

private theorem pairwise_three_of_le {a b c : Nat} (hab : a≤b) (hbc : b≤c) :
    List.Pairwise (·≤·) [a,b,c] := by
  simp
  omega

private theorem dGe4EndpointDistribution_injective {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4EndpointDistribution d) := by
  intro u v huv
  let x := dGe4EndpointTriple u
  let y := dGe4EndpointTriple v
  have hx := dGe4EndpointTriple_spec u
  have hy := dGe4EndpointTriple_spec v
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2 ∧ x.2.2≤d at hx
  change y.1≤y.2.1 ∧ y.2.1≤y.2.2 ∧ y.2.2≤d at hy
  have hm : x.1 ::ₘ x.2.1 ::ₘ x.2.2 ::ₘ 0 = y.1 ::ₘ y.2.1 ::ₘ y.2.2 ::ₘ 0 := by
    ext a
    simp only [Multiset.count_cons, Multiset.count_zero, if_true]
    by_cases ha : a≤d
    · have h := congrFun huv (⟨a,by omega⟩ : Fin (d+1))
      change (if a=1 then 1 else 0)+(if a=x.1 then 1 else 0)+
          (if a=x.2.1 then 1 else 0)+(if a=x.2.2 then 1 else 0) =
        (if a=1 then 1 else 0)+(if a=y.1 then 1 else 0)+
          (if a=y.2.1 then 1 else 0)+(if a=y.2.2 then 1 else 0) at h
      omega
    · have hxu := dGe4EndpointTriple_spec u
      have hyv := dGe4EndpointTriple_spec v
      have hxa : a≠x.1 := by dsimp [x]; omega
      have hxb : a≠x.2.1 := by dsimp [x]; omega
      have hxc : a≠x.2.2 := by dsimp [x]; omega
      have hya : a≠y.1 := by dsimp [y]; omega
      have hyb : a≠y.2.1 := by dsimp [y]; omega
      have hyc : a≠y.2.2 := by dsimp [y]; omega
      simp [hxa,hxb,hxc,hya,hyb,hyc]
  have hp : [x.1,x.2.1,x.2.2].Perm [y.1,y.2.1,y.2.2] := Multiset.coe_eq_coe.mp hm
  have heq : [x.1,x.2.1,x.2.2]=[y.1,y.2.1,y.2.2] := by
    apply List.Perm.eq_of_pairwise (le := (·≤·))
      (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    · exact pairwise_three_of_le hx.1 hx.2.1
    · exact pairwise_three_of_le hy.1 hy.2.1
    · exact hp
  apply dGe4EndpointTriple_injective
  apply Prod.ext
  · exact (List.cons.inj heq).1
  · apply Prod.ext
    · exact (List.cons.inj (List.cons.inj heq).2).1
    · exact (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1

noncomputable def dGe4EndpointProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) (d : Nat) (u : DGe4EndpointTripleIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4EndpointDistribution d u j, by
    simp only [dGe4EndpointDistribution, dGe4FourMultisetDistribution]
    split <;> split <;> split <;> split <;> omega⟩

private theorem dGe4EndpointProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4EndpointProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4EndpointDistribution_injective hd
  funext j
  exact congrArg Fin.val (congrFun h j)

private theorem endpoint_bad_four_classify {a b c : Nat} (ha : a≤b) (hb:b≤c) (hc:c≤4)
    (hbad : 3*4*(a*(a-1)+b*(b-1)+c*(c-1)) =
      2*(4-1)*(a+b+c+a*b+a*c+b*c)) :
    (a=0∧b=0∧c=0) ∨ (a=0∧b=2∧c=2) ∨
      (a=1∧b=1∧c=3) ∨ (a=3∧b=3∧c=3) := by
  have ha4 : a≤4 := by omega
  have hb4 : b≤4 := by omega
  let S := 1+a+b+c
  let Q := 1+a*a+b*b+c*c
  have ha' : a*(a-1)+a=a*a := by cases a <;> simp [Nat.succ_mul] <;> ring
  have hb' : b*(b-1)+b=b*b := by cases b <;> simp [Nat.succ_mul] <;> ring
  have hc' : c*(c-1)+c=c*c := by cases c <;> simp [Nat.succ_mul] <;> ring
  have heq : 5*Q=S*(S+4) := by dsimp [S,Q]; norm_num at hbad; nlinarith
  have hdvd : 5 ∣ S*(S+4) := ⟨Q, by omega⟩
  rcases (by norm_num : Nat.Prime 5).dvd_mul.mp hdvd with hS | hT
  · obtain ⟨k,hk⟩ := hS
    dsimp [S] at hk
    have hs : S=5 ∨ S=10 := by dsimp [S]; omega
    rcases hs with hs|hs
    · right; left
      dsimp [S,Q] at heq hs
      have ha0 : a=0 := by
        by_contra h
        have ha1 : 1≤a := by omega
        nlinarith [sq_nonneg (a-b), sq_nonneg (b-c)]
      subst a
      constructor
      · rfl
      · constructor <;> nlinarith [sq_nonneg (b-c)]
    · right; right; right
      dsimp [S,Q] at heq hs
      have ha3 : 3≤a := by
        by_contra h
        have har : a=1 ∨ a=2 := by omega
        rcases har with har|har
        · have hb4' : b=4 := by omega
          have hc4' : c=4 := by omega
          subst a; subst b; subst c; norm_num at heq
        · have hb3 : b=3 := by omega
          have hc4' : c=4 := by omega
          subst a; subst b; subst c; norm_num at heq
      omega
  · obtain ⟨k,hk⟩ := hT
    have hs : S=1 ∨ S=6 ∨ S=11 := by dsimp [S] at hk ⊢; omega
    rcases hs with hs|hs|hs
    · left; dsimp [S] at hs; omega
    · right; right; left
      dsimp [S,Q] at heq hs
      have ha1 : a=1 := by
        have ha_le : a≤1 := by omega
        by_contra h
        have ha0 : a=0 := by omega
        subst a
        nlinarith [sq_nonneg (b-c)]
      subst a
      have hb1 : b=1 := by
        by_contra h
        have hb2 : 2≤b := by omega
        nlinarith
      subst b
      omega
    · dsimp [S,Q] at heq hs
      nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

private theorem endpoint_bad_five_classify {a b c : Nat} (ha : a≤b) (hb:b≤c) (hc:c≤5)
    (hbad : 3*5*(a*(a-1)+b*(b-1)+c*(c-1)) =
      2*(5-1)*(a+b+c+a*b+a*c+b*c)) : a=0∧b=0∧c=0 := by
  let S := 1+a+b+c
  let Q := 1+a*a+b*b+c*c
  have ha' : a*(a-1)+a=a*a := by cases a <;> simp [Nat.succ_mul] <;> ring
  have hb' : b*(b-1)+b=b*b := by cases b <;> simp [Nat.succ_mul] <;> ring
  have hc' : c*(c-1)+c=c*c := by cases c <;> simp [Nat.succ_mul] <;> ring
  have heq : 19*Q=S*(4*S+15) := by dsimp [S,Q]; norm_num at hbad; nlinarith
  have hdvd : 19 ∣ S*(4*S+15) := ⟨Q, by omega⟩
  rcases (by norm_num : Nat.Prime 19).dvd_mul.mp hdvd with hS | hT
  · obtain ⟨k,hk⟩ := hS
    dsimp [S] at hk
    omega
  · obtain ⟨k,hk⟩ := hT
    have hs : S=1 := by dsimp [S] at hk ⊢; omega
    dsimp [S] at hs
    omega

private def endpointBadTag (u : DGe4EndpointTripleIndex d) : Fin 5 :=
  let x := dGe4EndpointTriple u
  if x.1=0 ∧ x.2.1=0 ∧ x.2.2=0 then 0
  else if x.1=0 ∧ x.2.1=2 ∧ x.2.2=2 then 1
  else if x.1=1 ∧ x.2.1=1 ∧ x.2.2=3 then 2
  else if x.1=3 ∧ x.2.1=3 ∧ x.2.2=3 then 3 else 4

private theorem endpoint_bad_tag_injective {d : Nat} (hd : d=4 ∨ d=5)
    {u v : DGe4EndpointTripleIndex d} (hu : ¬dGe4EndpointGood d u)
    (hv : ¬dGe4EndpointGood d v) (htag : endpointBadTag u=endpointBadTag v) : u=v := by
  have xu := dGe4EndpointTriple_spec u
  have xv := dGe4EndpointTriple_spec v
  rcases hd with rfl|rfl
  · have cu := endpoint_bad_four_classify xu.1 xu.2.1 xu.2.2 (by simpa [dGe4EndpointGood] using hu)
    have cv := endpoint_bad_four_classify xv.1 xv.2.1 xv.2.2 (by simpa [dGe4EndpointGood] using hv)
    apply dGe4EndpointTriple_injective
    rcases cu with cu|cu|cu|cu <;> rcases cv with cv|cv|cv|cv <;>
      simp_all [endpointBadTag] <;> ext <;> simp_all
  · have cu := endpoint_bad_five_classify xu.1 xu.2.1 xu.2.2 (by simpa [dGe4EndpointGood] using hu)
    have cv := endpoint_bad_five_classify xv.1 xv.2.1 xv.2.2 (by simpa [dGe4EndpointGood] using hv)
    apply dGe4EndpointTriple_injective
    ext <;> simp_all

/-- The 35/56 element endpoint-augmented banks leave room for the recovery
budget and all possible bad moment profiles. -/
theorem exists_good_endpointProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) (hd : d=4 ∨ d=5)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ u : DGe4EndpointTripleIndex d,
      dGe4EndpointProfileIndex G himp hs d u ∉ S ∧ dGe4EndpointGood d u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointTripleIndex d → S ⊕ Fin 5 := fun u =>
    if hu : dGe4EndpointGood d u then
      Sum.inl ⟨dGe4EndpointProfileIndex G himp hs d u, by
        by_contra hm
        exact (h u hm) hu⟩
    else Sum.inr (endpointBadTag u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4EndpointProfileIndex_injective G himp hs (by rcases hd with rfl|rfl <;> omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · exact endpoint_bad_tag_injective hd (by assumption) (by assumption) (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hc
  rw [hs] at hS
  rcases hd with rfl|rfl <;> simp at hc <;> omega

/-- Every endpoint profile is an actual, nonempty rank-distribution orbit. -/
theorem indexedDGe4Profile_endpoint_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (u : DGe4EndpointTripleIndex d) :
    (indexedDGe4Profile G himp d (dGe4EndpointProfileIndex G himp hs d u)).Nonempty := by
  let m := dGe4EndpointDistribution d u
  have hd1 : 1≤d := by rcases hd45 with rfl|rfl <;> omega
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4EndpointDistribution hd1 u).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- The fixed rank-one anchor supplies a nonconstant block in every row. -/
theorem indexedDGe4Profile_endpoint_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (u : DGe4EndpointTripleIndex d) :
    ∀ y ∈ indexedDGe4Profile G himp d (dGe4EndpointProfileIndex G himp hs d u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  have hd1 : 1≤d := by rcases hd45 with rfl|rfl <;> omega
  let k : Fin (d+1) := ⟨1,by omega⟩
  have hk : 0 < dGe4EndpointDistribution d u k := by
    simp only [dGe4EndpointDistribution, dGe4FourMultisetDistribution]
    dsimp [k]
    simp
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock y C.1=k.1).card := by rw [hy k]; exact hk
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, y j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock y C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    dsimp [k] at hCrank
    omega
  have hzero : ∃ i∈C.1, y i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, y i=true := by
      intro i hi
      cases hyi : y i
      · exact False.elim (h i hi hyi)
      · rfl
    have hf : onesInBlock y C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ y i=true}=C.1 by
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi,hall i hi⟩]
      exact hCd
    dsimp [k] at hCrank
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 y
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

/-- Authoritative moment recognition for a good endpoint profile. -/
theorem indexedDGe4Profile_endpoint_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (u : DGe4EndpointTripleIndex d)
    (hu : dGe4EndpointGood d u) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4EndpointProfileIndex G himp hs d u)) ≤ blockSystemStabilizer G himp := by
  let m := dGe4EndpointDistribution d u
  have hd1 : 1≤d := by rcases hd45 with rfl|rfl <;> omega
  have hm : ∑ j, m j=blockCount G himp := by rw [hs]; exact (moments_dGe4EndpointDistribution hd1 u).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by rcases hd45 with rfl|rfl <;> omega) m
      (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact (endpoint_nondegenerate_iff hd1 u).2 hu

/-- Recovery, omission, and corrected identity insertion for `d=4,5`. -/
theorem exists_selected_channels_and_endpoint_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointTripleIndex d,
        dGe4EndpointProfileIndex G himp hs d u ∉ S ∧
        let v := dGe4EndpointProfileIndex G himp hs d u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by rcases hd45 with rfl|rfl <;> omega) base hexact
  obtain ⟨u,huS,huGood⟩ := exists_good_endpointProfileIndex_not_mem G himp hs hd45 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,u,huS,?_,?_,
    indexedDGe4Profile_endpoint_nonempty G himp hd hs hd45 u,
    indexedDGe4Profile_endpoint_every_row_moved G himp hd hs hd45 u,
    indexedDGe4Profile_endpoint_stabilizer_le G himp hd hs hd45 u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for four blocks at `d=4,5`. -/
theorem imprimitive_dGe4_fourBlocks_endpoint_noNo_of_exact_fpf_base_d45
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_endpoint_identityInsertion HB G himp hd hs hd45 base hexact hfpf
  let v := dGe4EndpointProfileIndex G himp hs d u
  let q := dGe4ProfileIdentityInsertion G himp d base v
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d v) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := huStab hτFix
    apply hrecover τ hτW
    intro w hwS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base v w
    · intro heq
      apply huS
      simpa [v,heq] using hwS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := huNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d v := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := huMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable wrapper closing the actual `s=4,d=4,5` branches. -/
theorem imprimitive_dGe4_fourBlocks_endpoint_noNo_HB_d45
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd45 : d=4 ∨ d=5) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_fourBlocks_endpoint_noNo_of_exact_fpf_base_d45
      HB G himp hd hs hd45 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
