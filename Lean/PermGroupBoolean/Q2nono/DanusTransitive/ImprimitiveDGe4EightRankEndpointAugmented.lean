import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4SevenRankEndpointAugmented

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-!
# Eight-block endpoint-augmented multiset profiles

A member is the multiset `[1,1,a,b,c,e,z,w]`, with a doubled interior anchor and
`0 ≤ a ≤ b ≤ c ≤ e ≤ z ≤ w ≤ d`.  Repetitions and both endpoints are allowed.
-/

/-- Nondecreasing sextuples, encoded by successive gaps. -/
def DGe4EndpointSextIndex (d : Nat) :=
  Σ a : Fin (d+1), Σ b : Fin (d+1-a.1),
    Σ c : Fin (d+1-(a.1+b.1)), Σ e : Fin (d+1-(a.1+b.1+c.1)),
      Σ z : Fin (d+1-(a.1+b.1+c.1+e.1)),
        Fin (d+1-(a.1+b.1+c.1+e.1+z.1))

noncomputable instance (d : Nat) : Fintype (DGe4EndpointSextIndex d) := by
  unfold DGe4EndpointSextIndex
  letI (a : Fin (d+1)) : Fintype (Fin (d+1-a.1)) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1)) :
      Fintype (Fin (d+1-(a.1+b.1))) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1))
      (c : Fin (d+1-(a.1+b.1))) :
      Fintype (Fin (d+1-(a.1+b.1+c.1))) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1))
      (c : Fin (d+1-(a.1+b.1))) (e : Fin (d+1-(a.1+b.1+c.1))) :
      Fintype (Fin (d+1-(a.1+b.1+c.1+e.1))) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1))
      (c : Fin (d+1-(a.1+b.1))) (e : Fin (d+1-(a.1+b.1+c.1)))
      (z : Fin (d+1-(a.1+b.1+c.1+e.1))) :
      Fintype (Fin (d+1-(a.1+b.1+c.1+e.1+z.1))) := Fin.fintype _
  infer_instance

@[simp] theorem card_DGe4EndpointSextIndex_four :
    Fintype.card (DGe4EndpointSextIndex 4) = 210 := by
  simp only [DGe4EndpointSextIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointSextIndex_five :
    Fintype.card (DGe4EndpointSextIndex 5) = 462 := by
  simp only [DGe4EndpointSextIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

private def eightRanks (u : DGe4EndpointSextIndex d) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  (u.1.1,
    u.1.1 + u.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1.1 + u.2.2.2.2.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1.1 + u.2.2.2.2.1 + u.2.2.2.2.2.1)

private theorem eightRanks_spec (u : DGe4EndpointSextIndex d) :
    (eightRanks u).1 ≤ (eightRanks u).2.1 ∧
    (eightRanks u).2.1 ≤ (eightRanks u).2.2.1 ∧
    (eightRanks u).2.2.1 ≤ (eightRanks u).2.2.2.1 ∧
    (eightRanks u).2.2.2.1 ≤ (eightRanks u).2.2.2.2.1 ∧
    (eightRanks u).2.2.2.2.1 ≤ (eightRanks u).2.2.2.2.2 ∧
    (eightRanks u).2.2.2.2.2 ≤ d := by
  rcases u with ⟨a,b,c,e,z,w⟩
  simp only [eightRanks]
  have ha := a.2; have hb := b.2; have hc := c.2
  have he := e.2; have hz := z.2; have hw := w.2
  omega

private theorem eightRanks_injective : Function.Injective (eightRanks (d:=d)) := by
  rintro ⟨a,b,c,e,z,w⟩ ⟨a',b',c',e',z',w'⟩ h
  simp only [eightRanks, Prod.mk.injEq] at h
  have ha : a.1=a'.1 := h.1
  have hb : b.1=b'.1 := by omega
  have hc : c.1=c'.1 := by omega
  have he : e.1=e'.1 := by omega
  have hz : z.1=z'.1 := by omega
  have hw : w.1=w'.1 := by omega
  have haa : a=a' := Fin.ext ha; subst a'
  have hbb : b=b' := Fin.ext hb; subst b'
  have hcc : c=c' := Fin.ext hc; subst c'
  have hee : e=e' := Fin.ext he; subst e'
  have hzz : z=z' := Fin.ext hz; subst z'
  have hww : w=w' := Fin.ext hw; subst w'
  rfl

private theorem eight_sum_ite_val_eq {d a : Nat} (ha : a<d+1)
    (f : Fin (d+1) → Nat) :
    (∑ j : Fin (d+1), if j.1=a then f j else 0)=f ⟨a,ha⟩ := by
  classical
  let x : Fin (d+1) := ⟨a,ha⟩
  have h := Finset.sum_eq_single_of_mem (s:=Finset.univ)
    (f:=fun j => if j.1=a then f j else 0) x (by simp)
    (fun j _ hne => by
      by_cases hj : j.1=a
      · exact (hne (Fin.ext hj)).elim
      · simp [hj])
  simpa [x] using h

/-- Multiplicity-aware distribution of `[1,1,a,b,c,e,z,w]`. -/
def dGe4EightEndpointDistribution (d : Nat) (u : DGe4EndpointSextIndex d) :
    Fin (d+1) → Nat :=
  let x := eightRanks u
  fun j => (if j.1=1 then 2 else 0)+(if j.1=x.1 then 1 else 0)+
    (if j.1=x.2.1 then 1 else 0)+(if j.1=x.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2.1 then 1 else 0)+(if j.1=x.2.2.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2.2.2 then 1 else 0)

private def eightM₂ (u : DGe4EndpointSextIndex d) : Nat :=
  let x := eightRanks u
  x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
    x.2.2.2.1*(x.2.2.2.1-1)+x.2.2.2.2.1*(x.2.2.2.2.1-1)+x.2.2.2.2.2*(x.2.2.2.2.2-1)

private def eightP (u : DGe4EndpointSextIndex d) : Nat :=
  let x := eightRanks u
  1+2*(x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2)+
  x.1*x.2.1+x.1*x.2.2.1+x.1*x.2.2.2.1+x.1*x.2.2.2.2.1+x.1*x.2.2.2.2.2+
  x.2.1*x.2.2.1+x.2.1*x.2.2.2.1+x.2.1*x.2.2.2.2.1+x.2.1*x.2.2.2.2.2+
  x.2.2.1*x.2.2.2.1+x.2.2.1*x.2.2.2.2.1+x.2.2.1*x.2.2.2.2.2+
  x.2.2.2.1*x.2.2.2.2.1+x.2.2.2.1*x.2.2.2.2.2+x.2.2.2.2.1*x.2.2.2.2.2

/-- Exact mass and the two rank moments. -/
theorem moments_dGe4EightEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointSextIndex d) :
    (∑ j, dGe4EightEndpointDistribution d u j)=8 ∧
    dGe4RankFirstMoment d (dGe4EightEndpointDistribution d u)=
      2+(eightRanks u).1+(eightRanks u).2.1+(eightRanks u).2.2.1+
        (eightRanks u).2.2.2.1+(eightRanks u).2.2.2.2.1+
        (eightRanks u).2.2.2.2.2 ∧
    dGe4RankSecondFallingMoment d (dGe4EightEndpointDistribution d u)=eightM₂ u := by
  classical
  let x := eightRanks u
  have hx := eightRanks_spec u
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2.1 ∧
    x.2.2.2.1≤x.2.2.2.2.1 ∧ x.2.2.2.2.1≤x.2.2.2.2.2 ∧ x.2.2.2.2.2≤d at hx
  unfold dGe4EightEndpointDistribution dGe4RankFirstMoment
    dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  constructor
  · rw [eight_sum_ite_val_eq (by omega : 1<d+1),
      eight_sum_ite_val_eq (by omega : x.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.2<d+1)]
  constructor
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [eight_sum_ite_val_eq (by omega : 1<d+1),
      eight_sum_ite_val_eq (by omega : x.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.2<d+1)]
    change 2*1+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2 =
      2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2
    omega
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [eight_sum_ite_val_eq (by omega : 1<d+1),
      eight_sum_ite_val_eq (by omega : x.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),
      eight_sum_ite_val_eq (by omega : x.2.2.2.2.2<d+1)]
    simp [eightM₂, x]

/-- Ordered different-block moment. -/
theorem differentMoment_dGe4EightEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointSextIndex d) :
    dGe4RankDifferentMoment d (dGe4EightEndpointDistribution d u)=2*eightP u := by
  let x := eightRanks u
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4EightEndpointDistribution hd u).2.1,
    (moments_dGe4EightEndpointDistribution hd u).2.2]
  have h1 : x.1*(x.1-1)+x.1=x.1*x.1 := by cases x.1 <;> simp [Nat.succ_mul] <;> ring
  have h2 : x.2.1*(x.2.1-1)+x.2.1=x.2.1*x.2.1 := by cases x.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h3 : x.2.2.1*(x.2.2.1-1)+x.2.2.1=x.2.2.1*x.2.2.1 := by cases x.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h4 : x.2.2.2.1*(x.2.2.2.1-1)+x.2.2.2.1=x.2.2.2.1*x.2.2.2.1 := by cases x.2.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h5 : x.2.2.2.2.1*(x.2.2.2.2.1-1)+x.2.2.2.2.1=x.2.2.2.2.1*x.2.2.2.2.1 := by cases x.2.2.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h6 : x.2.2.2.2.2*(x.2.2.2.2.2-1)+x.2.2.2.2.2=x.2.2.2.2.2*x.2.2.2.2.2 := by cases x.2.2.2.2.2 <;> simp [Nat.succ_mul] <;> ring
  change (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2)*
      (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2) -
      (eightM₂ u+(2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2)) = 2*eightP u
  have hle : eightM₂ u+(2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2) ≤
      (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2)*
        (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2.1+x.2.2.2.2.2) := by
    simp only [eightM₂, x]
    nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  simp only [eightM₂, eightP, x]
  nlinarith

/-- Authoritative eight-rank criterion: `7 d M₂ ≠ 2(d-1)P`. -/
theorem eightEndpoint_nondegenerate_iff {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointSextIndex d) :
    DGe4RankMomentNondegenerate d 8 (dGe4EightEndpointDistribution d u) ↔
      7*d*eightM₂ u ≠ 2*(d-1)*eightP u := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4EightEndpointDistribution hd u).2.2,
    differentMoment_dGe4EightEndpointDistribution hd u]
  change eightM₂ u*(8*7*d^2) ≠ (2*eightP u)*(8*d*(d-1)) ↔ _
  constructor
  · intro h hs
    apply h
    calc
      _ = (8*d)*(7*d*eightM₂ u) := by ring
      _ = (8*d)*(2*(d-1)*eightP u) := by rw [hs]
      _ = _ := by ring
  · intro h hb
    apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<8*d)
    calc
      (8*d)*(7*d*eightM₂ u) = _ := by ring
      _ = _ := hb
      _ = (8*d)*(2*(d-1)*eightP u) := by ring

private theorem pairwise_six {a b c e z w : Nat}
    (hab:a≤b) (hbc:b≤c) (hce:c≤e) (hez:e≤z) (hzw:z≤w) :
    List.Pairwise (·≤·) [a,b,c,e,z,w] := by simp; omega

/-- Distribution equality recovers the sorted multiplicity-aware index. -/
theorem dGe4EightEndpointDistribution_injective {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4EightEndpointDistribution d) := by
  intro u v huv
  let x := eightRanks u
  let y := eightRanks v
  have hx := eightRanks_spec u
  have hy := eightRanks_spec v
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2.1 ∧
    x.2.2.2.1≤x.2.2.2.2.1 ∧ x.2.2.2.2.1≤x.2.2.2.2.2 ∧ x.2.2.2.2.2≤d at hx
  change y.1≤y.2.1 ∧ y.2.1≤y.2.2.1 ∧ y.2.2.1≤y.2.2.2.1 ∧
    y.2.2.2.1≤y.2.2.2.2.1 ∧ y.2.2.2.2.1≤y.2.2.2.2.2 ∧ y.2.2.2.2.2≤d at hy
  have hm : x.1 ::ₘ x.2.1 ::ₘ x.2.2.1 ::ₘ x.2.2.2.1 ::ₘ x.2.2.2.2.1 ::ₘ x.2.2.2.2.2 ::ₘ 0 =
      y.1 ::ₘ y.2.1 ::ₘ y.2.2.1 ::ₘ y.2.2.2.1 ::ₘ y.2.2.2.2.1 ::ₘ y.2.2.2.2.2 ::ₘ 0 := by
    ext a
    simp only [Multiset.count_cons, Multiset.count_zero, if_true]
    by_cases ha : a≤d
    · have h := congrFun huv (⟨a,by omega⟩ : Fin (d+1))
      change (if a=1 then 2 else 0)+(if a=x.1 then 1 else 0)+
          (if a=x.2.1 then 1 else 0)+(if a=x.2.2.1 then 1 else 0)+
          (if a=x.2.2.2.1 then 1 else 0)+(if a=x.2.2.2.2.1 then 1 else 0)+(if a=x.2.2.2.2.2 then 1 else 0) =
        (if a=1 then 2 else 0)+(if a=y.1 then 1 else 0)+
          (if a=y.2.1 then 1 else 0)+(if a=y.2.2.1 then 1 else 0)+
          (if a=y.2.2.2.1 then 1 else 0)+(if a=y.2.2.2.2.1 then 1 else 0)+(if a=y.2.2.2.2.2 then 1 else 0) at h
      omega
    · have hx1 : a≠x.1 := by omega
      have hx2 : a≠x.2.1 := by omega
      have hx3 : a≠x.2.2.1 := by omega
      have hx4 : a≠x.2.2.2.1 := by omega
      have hx5 : a≠x.2.2.2.2.1 := by omega
      have hx6 : a≠x.2.2.2.2.2 := by omega
      have hy1 : a≠y.1 := by omega
      have hy2 : a≠y.2.1 := by omega
      have hy3 : a≠y.2.2.1 := by omega
      have hy4 : a≠y.2.2.2.1 := by omega
      have hy5 : a≠y.2.2.2.2.1 := by omega
      have hy6 : a≠y.2.2.2.2.2 := by omega
      simp [hx1,hx2,hx3,hx4,hx5,hx6,hy1,hy2,hy3,hy4,hy5,hy6]
  have hp : [x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2].Perm
      [y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2.1,y.2.2.2.2.2] := Multiset.coe_eq_coe.mp hm
  have heq := List.Perm.eq_of_pairwise
    (le := (·≤·)) (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (pairwise_six hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1)
    (pairwise_six hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1) hp
  simp only [List.cons.injEq, and_true] at heq
  apply eightRanks_injective
  change x=y
  exact Prod.ext heq.1
    (Prod.ext heq.2.1
      (Prod.ext heq.2.2.1 (Prod.ext heq.2.2.2.1 (Prod.ext heq.2.2.2.2.1 heq.2.2.2.2.2))))

/-- Actual profile index for eight blocks. -/
noncomputable def dGe4EightEndpointProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=8) (d : Nat) (u : DGe4EndpointSextIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4EightEndpointDistribution d u j, by
    simp only [dGe4EightEndpointDistribution]
    split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega⟩

theorem dGe4EightEndpointProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=8) {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4EightEndpointProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4EightEndpointDistribution_injective hd
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every encoded distribution is realized by an actual row. -/
theorem indexedDGe4Profile_eightEndpoint_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hd4 : 4≤d) (u : DGe4EndpointSextIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4EightEndpointProfileIndex G himp hs d u)).Nonempty := by
  let m := dGe4EightEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4EightEndpointDistribution (by omega) u).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- The rank-one anchor makes every row nonconstant and moved. -/
theorem indexedDGe4Profile_eightEndpoint_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hd4 : 4≤d) (u : DGe4EndpointSextIndex d) :
    ∀ y ∈ indexedDGe4Profile G himp d
      (dGe4EightEndpointProfileIndex G himp hs d u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  let k : Fin (d+1) := ⟨1,by omega⟩
  have hk : 0<dGe4EightEndpointDistribution d u k := by
    simp only [dGe4EightEndpointDistribution]; dsimp [k]; simp
  have hcount : 0<(Finset.univ.filter fun C : MinimalBlockIndex G himp =>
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
    dsimp [k] at hCrank; omega
  have hzero : ∃ i∈C.1, y i=false := by
    by_contra h; push_neg at h
    have hall : ∀ i∈C.1, y i=true := by
      intro i hi; cases hyi : y i
      · exact False.elim (h i hi hyi)
      · rfl
    have hf : onesInBlock y C.1=d := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ y i=true}=C.1 by
        ext i; constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi,hall i hi⟩]
      exact hCd
    dsimp [k] at hCrank; omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 y
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

/-- Every good eight-rank profile recognizes the minimal block system. -/
theorem indexedDGe4Profile_eightEndpoint_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hd4 : 4≤d) (u : DGe4EndpointSextIndex d)
    (hu : 7*d*eightM₂ u ≠ 2*(d-1)*eightP u) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4EightEndpointProfileIndex G himp hs d u)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4EightEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4EightEndpointDistribution (by omega) u).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact (eightEndpoint_nondegenerate_iff (by omega) u).2 hu

/-! Bad profiles are charged to their fixed first-five-rank prefix. -/

/-- For fixed first five free ranks, the bad equation has at most one last root. -/
theorem eightEndpoint_bad_last_unique
    {d a b c e z w₁ w₂ : Nat} (hd : 1<d)
    (hab : a≤b) (hbc : b≤c) (hce : c≤e) (hez : e≤z)
    (hzw₁ : z≤w₁) (hzw₂ : z≤w₂)
    (h₁ : 7*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w₁*(w₁-1)) =
      2*(d-1)*(1+2*(a+b+c+e+z+w₁)+a*b+a*c+a*e+a*z+
        b*c+b*e+b*z+c*e+c*z+e*z+w₁*(a+b+c+e+z)))
    (h₂ : 7*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w₂*(w₂-1)) =
      2*(d-1)*(1+2*(a+b+c+e+z+w₂)+a*b+a*c+a*e+a*z+
        b*c+b*e+b*z+c*e+c*z+e*z+w₂*(a+b+c+e+z))) : w₁=w₂ := by
  have lt_false : ∀ {p q : Nat}, z≤p → z≤q →
      7*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+p*(p-1)) =
        2*(d-1)*(1+2*(a+b+c+e+z+p)+a*b+a*c+a*e+a*z+
          b*c+b*e+b*z+c*e+c*z+e*z+p*(a+b+c+e+z)) →
      7*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+q*(q-1)) =
        2*(d-1)*(1+2*(a+b+c+e+z+q)+a*b+a*c+a*e+a*z+
          b*c+b*e+b*z+c*e+c*z+e*z+q*(a+b+c+e+z)) → p<q → False := by
    intro p q hzp hzq hp hq hpq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hpq
    by_cases hp0 : p=0
    · subst p
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      have he : e=0 := by omega
      have hz : z=0 := by omega
      subst a; subst b; subst c; subst e; subst z
      norm_num at hp
      omega
    · obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hp hq
      have hs : 2+a+b+c+e+z ≤ 2+5*(T+1) := by omega
      have hdiff : (7*d*(2*(T+1)+k))*(k+1) =
          (2*(d-1)*(2+a+b+c+e+z))*(k+1) := by
        linear_combination hq - hp
      have hcanc : 7*d*(2*(T+1)+k)=2*(d-1)*(2+a+b+c+e+z) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) hdiff
      have hR : 2*(d-1)*(2+a+b+c+e+z) ≤
          2*(d-1)*(2+5*(T+1)) :=
        Nat.mul_le_mul_left (2*(d-1)) hs
      have hM : 2*(d-1)*(2+5*(T+1)) < 14*d*(T+1) := by
        calc
          _ = (d-1)*(2*(2+5*(T+1))) := by ring
          _ < d*(2*(2+5*(T+1))) :=
            (Nat.mul_lt_mul_right (by positivity : 0<2*(2+5*(T+1)))).2 (by omega)
          _ ≤ 14*d*(T+1) := by nlinarith
      have hL : 14*d*(T+1) ≤ 7*d*(2*(T+1)+k) := by nlinarith
      omega
  have hng : ¬w₁<w₂ := lt_false hzw₁ hzw₂ h₁ h₂
  have hnl : ¬w₂<w₁ := lt_false hzw₂ hzw₁ h₂ h₁
  omega

private def eightEndpointBadPrefix (u : DGe4EndpointSextIndex d) :
    DGe4EndpointQuintIndex d :=
  ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1⟩

private theorem eightEndpoint_bad_prefix_injective {d : Nat} (hd : 1<d)
    {u v : DGe4EndpointSextIndex d}
    (hu : 7*d*eightM₂ u = 2*(d-1)*eightP u)
    (hv : 7*d*eightM₂ v = 2*(d-1)*eightP v)
    (hp : eightEndpointBadPrefix u=eightEndpointBadPrefix v) : u=v := by
  rcases u with ⟨a,b,c,e,z,w⟩
  rcases v with ⟨a',b',c',e',z',w'⟩
  simp only [eightEndpointBadPrefix, Sigma.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hwval := eightEndpoint_bad_last_unique hd
    (eightRanks_spec ⟨a,b,c,e,z,w⟩).1
    (eightRanks_spec ⟨a,b,c,e,z,w⟩).2.1
    (eightRanks_spec ⟨a,b,c,e,z,w⟩).2.2.1
    (eightRanks_spec ⟨a,b,c,e,z,w⟩).2.2.2.1
    (eightRanks_spec ⟨a,b,c,e,z,w⟩).2.2.2.2.1
    (eightRanks_spec ⟨a,b,c,e,z,w'⟩).2.2.2.2.1
    (by
      convert hu using 1 <;> simp only [eightM₂,eightP,eightRanks] <;> ring)
    (by
      convert hv using 1 <;> simp only [eightM₂,eightP,eightRanks] <;> ring)
  have hw : w=w' := Fin.ext (by simp only [eightRanks] at hwval; omega)
  subst w'
  rfl

/-- Full bank minus the bad-prefix bank contains an omitted good profile. -/
theorem exists_good_eightEndpointProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=8) {d : Nat} (hd : 1<d)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hcard : S.card + Fintype.card (DGe4EndpointQuintIndex d) <
      Fintype.card (DGe4EndpointSextIndex d)) :
    ∃ u : DGe4EndpointSextIndex d,
      dGe4EightEndpointProfileIndex G himp hs d u ∉ S ∧
      7*d*eightM₂ u ≠ 2*(d-1)*eightP u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointSextIndex d → S ⊕ DGe4EndpointQuintIndex d := fun u =>
    if hu : 7*d*eightM₂ u ≠ 2*(d-1)*eightP u then
      Sum.inl ⟨dGe4EightEndpointProfileIndex G himp hs d u,by
        by_contra hm; exact hu (h u hm)⟩
    else Sum.inr (eightEndpointBadPrefix u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4EightEndpointProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · exact eightEndpoint_bad_prefix_injective hd (by omega) (by omega)
        (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  omega

/-- Recovery, omission and identity insertion for both low degrees. -/
theorem exists_selected_channels_and_eightEndpointLow_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hdlow : d=4 ∨ d=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤16*d-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointSextIndex d,
        dGe4EightEndpointProfileIndex G himp hs d u ∉ S ∧
        let v := dGe4EightEndpointProfileIndex G himp hs d u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by rcases hdlow with rfl|rfl <;> omega) base hexact
  have hS' : S.card≤16*d-3 := by rw [hs] at hS; omega
  have hcard : S.card + Fintype.card (DGe4EndpointQuintIndex d) <
      Fintype.card (DGe4EndpointSextIndex d) := by
    rcases hdlow with rfl|rfl <;> simp_all <;> omega
  obtain ⟨u,huS,huGood⟩ := exists_good_eightEndpointProfileIndex_not_mem
    G himp hs (by rcases hdlow with rfl|rfl <;> omega) S hcard
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS',hrecover,u,huS,?_,?_,
    indexedDGe4Profile_eightEndpoint_nonempty G himp hd hs
      (by rcases hdlow with rfl|rfl <;> omega) u,
    indexedDGe4Profile_eightEndpoint_every_row_moved G himp hd hs
      (by rcases hdlow with rfl|rfl <;> omega) u,
    indexedDGe4Profile_eightEndpoint_stabilizer_le G himp hd hs
      (by rcases hdlow with rfl|rfl <;> omega) u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for eight blocks in degrees four and five. -/
theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hdlow : d=4 ∨ d=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_eightEndpointLow_identityInsertion
      HB G himp hd hs hdlow base hexact hfpf
  let v := dGe4EightEndpointProfileIndex G himp hs d u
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

/-- Representable actual NoNo terminal for the low eight-block range. -/
theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=8)
    (hdlow : d=4 ∨ d=5) (_hne : G≠⊥)
    (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_low
      HB G himp hd hs hdlow base hexact hfpf
  · exact hNoNo

/-- Degree-specific exact-FPF terminals. -/
theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_d4
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=4)
    (hs : blockCount G himp=8) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inl rfl) base hexact hfpf

theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_d5
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=5)
    (hs : blockCount G himp=8) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_eightBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr rfl) base hexact hfpf

/-- Degree-specific representable terminals. -/
theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_d4
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=4)
    (hs : blockCount G himp=8) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_low HB G himp hd hs (Or.inl rfl) hne hrep

theorem imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_d5
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=5)
    (hs : blockCount G himp=8) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_eightBlocks_endpoint_noNo_HB_low HB G himp hd hs (Or.inr rfl) hne hrep

end BooleanQ2.DanusTransitive
