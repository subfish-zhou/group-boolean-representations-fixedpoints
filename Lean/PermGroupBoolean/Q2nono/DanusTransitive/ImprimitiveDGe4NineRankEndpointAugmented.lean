import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4EightRankEndpointAugmented

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-! Nine occupied blocks: `[1,a,b,c,e,z,w,p,q]`; all remaining blocks have rank zero. -/

def DGe4EndpointOctIndex (d : Nat) :=
  Σ a : Fin (d+1), Σ b : Fin (d+1-a.1),
  Σ c : Fin (d+1-(a.1+b.1)), Σ e : Fin (d+1-(a.1+b.1+c.1)),
  Σ z : Fin (d+1-(a.1+b.1+c.1+e.1)),
  Σ w : Fin (d+1-(a.1+b.1+c.1+e.1+z.1)),
  Σ p : Fin (d+1-(a.1+b.1+c.1+e.1+z.1+w.1)),
    Fin (d+1-(a.1+b.1+c.1+e.1+z.1+w.1+p.1))

private theorem sum_fin_choose_rev (r k : Nat) :
    (∑ a : Fin (r+1), Nat.choose (r-a.1+k) k) = Nat.choose (r+k+1) (k+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ (r+k+1) k).symm

/-- A structural weak-composition model, used to avoid reducing the eight nested `Sigma`s. -/
private def endpointGapIndex : Nat → Nat → Nat → Type
  | 0, _, _ => PUnit
  | k+1, d, t => Σ a : Fin (d+1-t), endpointGapIndex k d (t+a.1)

private instance (k d t : Nat) : Fintype (endpointGapIndex k d t) := by
  induction k generalizing t with
  | zero =>
      change Fintype PUnit
      infer_instance
  | succ k ih =>
      simp only [endpointGapIndex]
      letI (a : Fin (d+1-t)) : Fintype (endpointGapIndex k d (t+a.1)) := ih (t+a.1)
      infer_instance

private theorem card_endpointGapIndex (k d t : Nat) (ht : t≤d) :
    Fintype.card (endpointGapIndex k d t) = Nat.choose (d-t+k) k := by
  induction k generalizing t with
  | zero => simp [endpointGapIndex]
  | succ k ih =>
      simp only [endpointGapIndex]
      rw [Fintype.card_sigma]
      apply Eq.trans (Finset.sum_congr rfl (fun a _ => ih (t:=t+a.1) (by
        have ha := a.2
        omega)))
      have hbound : d+1-t=d-t+1 := by omega
      rw [hbound]
      calc
        (∑ a : Fin (d-t+1), Nat.choose (d-(t+a.1)+k) k) =
            ∑ a : Fin (d-t+1), Nat.choose ((d-t)-a.1+k) k := by
          apply Finset.sum_congr rfl
          intro a _
          congr 2 <;> omega
        _ = Nat.choose ((d-t)+k+1) (k+1) := sum_fin_choose_rev (d-t) k
        _ = Nat.choose (d-t+(k+1)) (k+1) := by simp [Nat.add_assoc]

private def endpointOctGapEquiv (d : Nat) :
    DGe4EndpointOctIndex d ≃ Σ a : Fin (d+1), endpointGapIndex 7 d a.1 where
  toFun := fun ⟨a,b,c,e,z,w,p,q⟩ => ⟨a,b,c,e,z,w,p,q,PUnit.unit⟩
  invFun := fun ⟨a,b,c,e,z,w,p,q,_⟩ => ⟨a,b,c,e,z,w,p,q⟩
  left_inv := by rintro ⟨a,b,c,e,z,w,p,q⟩; rfl
  right_inv := by rintro ⟨a,b,c,e,z,w,p,q,u⟩; cases u; rfl

noncomputable instance (d : Nat) : Fintype (DGe4EndpointOctIndex d) := by
  unfold DGe4EndpointOctIndex
  repeat' first | letI (a : Fin _) : Fintype (Fin _) := Fin.fintype _
                  | letI (a : Fin _) (b : Fin _) : Fintype (Fin _) := Fin.fintype _
  infer_instance

@[simp] theorem card_DGe4EndpointOctIndex_four :
    Fintype.card (DGe4EndpointOctIndex 4) = 495 := by
  rw [Fintype.card_congr (endpointOctGapEquiv 4), Fintype.card_sigma]
  apply Eq.trans (Finset.sum_congr rfl (fun a _ =>
    card_endpointGapIndex 7 4 a.1 (by have := a.2; omega)))
  simpa using sum_fin_choose_rev 4 7

private def nineRanks (u : DGe4EndpointOctIndex d) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (u.1.1,
   u.1.1+u.2.1.1,
   u.1.1+u.2.1.1+u.2.2.1.1,
   u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1.1,
   u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1.1+u.2.2.2.2.1,
   u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1.1+u.2.2.2.2.1+u.2.2.2.2.2.1,
   u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1.1+u.2.2.2.2.1+u.2.2.2.2.2.1+u.2.2.2.2.2.2.1,
   u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1.1+u.2.2.2.2.1+u.2.2.2.2.2.1+u.2.2.2.2.2.2.1+u.2.2.2.2.2.2.2.1)

private theorem nineRanks_spec (u : DGe4EndpointOctIndex d) :
    (nineRanks u).1 ≤ (nineRanks u).2.1 ∧
    (nineRanks u).2.1 ≤ (nineRanks u).2.2.1 ∧
    (nineRanks u).2.2.1 ≤ (nineRanks u).2.2.2.1 ∧
    (nineRanks u).2.2.2.1 ≤ (nineRanks u).2.2.2.2.1 ∧
    (nineRanks u).2.2.2.2.1 ≤ (nineRanks u).2.2.2.2.2.1 ∧
    (nineRanks u).2.2.2.2.2.1 ≤ (nineRanks u).2.2.2.2.2.2.1 ∧
    (nineRanks u).2.2.2.2.2.2.1 ≤ (nineRanks u).2.2.2.2.2.2.2 ∧
    (nineRanks u).2.2.2.2.2.2.2 ≤ d := by
  rcases u with ⟨a,b,c,e,z,w,p,q⟩
  simp only [nineRanks]
  have ha:=a.2; have hb:=b.2; have hc:=c.2; have he:=e.2
  have hz:=z.2; have hw:=w.2; have hp:=p.2; have hq:=q.2
  omega

private theorem nineRanks_injective : Function.Injective (nineRanks (d:=d)) := by
  rintro ⟨a,b,c,e,z,w,p,q⟩ ⟨a',b',c',e',z',w',p',q'⟩ h
  simp only [nineRanks, Prod.mk.injEq] at h
  have ha : a.1=a'.1 := h.1
  have hb : b.1=b'.1 := by omega
  have hc : c.1=c'.1 := by omega
  have he : e.1=e'.1 := by omega
  have hz : z.1=z'.1 := by omega
  have hw : w.1=w'.1 := by omega
  have hp : p.1=p'.1 := by omega
  have hq : q.1=q'.1 := by omega
  have haa : a=a' := Fin.ext ha; subst a'
  have hbb : b=b' := Fin.ext hb; subst b'
  have hcc : c=c' := Fin.ext hc; subst c'
  have hee : e=e' := Fin.ext he; subst e'
  have hzz : z=z' := Fin.ext hz; subst z'
  have hww : w=w' := Fin.ext hw; subst w'
  have hpp : p=p' := Fin.ext hp; subst p'
  have : q=q' := Fin.ext hq
  subst q'; rfl

private theorem nine_sum_ite_val_eq {d a : Nat} (ha : a<d+1) (f : Fin (d+1) → Nat) :
    (∑ j : Fin (d+1), if j.1=a then f j else 0)=f ⟨a,ha⟩ := by
  classical
  let x : Fin (d+1) := ⟨a,ha⟩
  have h := Finset.sum_eq_single_of_mem (s:=Finset.univ)
    (f:=fun j => if j.1=a then f j else 0) x (by simp)
    (fun j _ hne => by by_cases hj:j.1=a; exact (hne (Fin.ext hj)).elim; simp [hj])
  simpa [x] using h

private def nineRankList (u : DGe4EndpointOctIndex d) : List Nat :=
  let x:=nineRanks u
  [x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,
    x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2]

private def ninePairSum : List Nat → Nat
  | [] => 0
  | a::L => a*L.sum+ninePairSum L

private def nineM₂ (u : DGe4EndpointOctIndex d) : Nat :=
  (nineRankList u |>.map fun a => a*(a-1)).sum

private def nineP (u : DGe4EndpointOctIndex d) : Nat :=
  (nineRankList u).sum+ninePairSum (nineRankList u)

/-- Rank distribution with `s-9` zero blocks. -/
def dGe4NineEndpointDistribution (s d : Nat) (u : DGe4EndpointOctIndex d) : Fin (d+1) → Nat :=
  let x:=nineRanks u
  fun j => (if j.1=0 then s-9 else 0)+(if j.1=1 then 1 else 0)+
    (if j.1=x.1 then 1 else 0)+(if j.1=x.2.1 then 1 else 0)+
    (if j.1=x.2.2.1 then 1 else 0)+(if j.1=x.2.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2.2.1 then 1 else 0)+(if j.1=x.2.2.2.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2.2.2.2.1 then 1 else 0)+(if j.1=x.2.2.2.2.2.2.2 then 1 else 0)

 theorem moments_dGe4NineEndpointDistribution {s d : Nat} (hs : 9≤s) (hd : 1≤d)
    (u : DGe4EndpointOctIndex d) :
    (∑ j, dGe4NineEndpointDistribution s d u j)=s ∧
    dGe4RankFirstMoment d (dGe4NineEndpointDistribution s d u)=1+(nineRankList u).sum ∧
    dGe4RankSecondFallingMoment d (dGe4NineEndpointDistribution s d u)=nineM₂ u := by
  classical
  let x:=nineRanks u
  have hx:=nineRanks_spec u
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2.1 ∧
    x.2.2.2.1≤x.2.2.2.2.1 ∧ x.2.2.2.2.1≤x.2.2.2.2.2.1 ∧
    x.2.2.2.2.2.1≤x.2.2.2.2.2.2.1 ∧ x.2.2.2.2.2.2.1≤x.2.2.2.2.2.2.2 ∧
    x.2.2.2.2.2.2.2≤d at hx
  unfold dGe4NineEndpointDistribution dGe4RankFirstMoment dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  rw [← show x = nineRanks u from rfl]
  constructor
  · rw [nine_sum_ite_val_eq (by omega : 0<d+1),nine_sum_ite_val_eq (by omega : 1<d+1),
      nine_sum_ite_val_eq (by omega : x.1<d+1),nine_sum_ite_val_eq (by omega : x.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.2<d+1)]
    omega
  constructor <;> simp_rw [add_mul,ite_mul,one_mul,zero_mul] <;> simp only [Finset.sum_add_distrib]
  · rw [nine_sum_ite_val_eq (by omega : 0<d+1),nine_sum_ite_val_eq (by omega : 1<d+1),
      nine_sum_ite_val_eq (by omega : x.1<d+1),nine_sum_ite_val_eq (by omega : x.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.2<d+1)]
    simp [nineRankList,x]
    omega
  · rw [nine_sum_ite_val_eq (by omega : 0<d+1),nine_sum_ite_val_eq (by omega : 1<d+1),
      nine_sum_ite_val_eq (by omega : x.1<d+1),nine_sum_ite_val_eq (by omega : x.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.1<d+1),
      nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.1<d+1),nine_sum_ite_val_eq (by omega : x.2.2.2.2.2.2.2<d+1)]
    simp [nineM₂,nineRankList,x]
    omega

private theorem one_sum_square (L : List Nat) :
    (1+L.sum)^2 = (L.map (fun a => a*(a-1))).sum+(1+L.sum)+
      2*(L.sum+ninePairSum L) := by
  induction L with
  | nil => simp [ninePairSum]
  | cons a L ih =>
      have ha : a*(a-1)+a=a*a := by cases a <;> simp [Nat.succ_mul] <;> ring
      simp only [List.sum_cons,List.map_cons,ninePairSum]
      nlinarith [ih,ha]

 theorem differentMoment_dGe4NineEndpointDistribution {s d : Nat} (hs:9≤s) (hd:1≤d)
    (u:DGe4EndpointOctIndex d) :
    dGe4RankDifferentMoment d (dGe4NineEndpointDistribution s d u)=2*nineP u := by
  let L := nineRankList u
  rw [dGe4RankDifferentMoment,(moments_dGe4NineEndpointDistribution hs hd u).2.1,
    (moments_dGe4NineEndpointDistribution hs hd u).2.2]
  rw [← pow_two]
  have h := one_sum_square L
  have hle : (L.map (fun a => a*(a-1))).sum+(1+L.sum) ≤ (1+L.sum)^2 := by omega
  have hdifference : (1+L.sum)^2-
      ((L.map (fun a => a*(a-1))).sum+(1+L.sum))=2*(L.sum+ninePairSum L) :=
    (Nat.sub_eq_iff_eq_add hle).2 (by omega)
  simpa [L,nineM₂,nineP] using hdifference

 theorem nineEndpoint_nondegenerate_iff {s d:Nat} (hs:9≤s) (hd:1≤d)
    (u:DGe4EndpointOctIndex d) :
    DGe4RankMomentNondegenerate d s (dGe4NineEndpointDistribution s d u) ↔
      (s-1)*d*nineM₂ u ≠ 2*(d-1)*nineP u := by
  rw [DGe4RankMomentNondegenerate,(moments_dGe4NineEndpointDistribution hs hd u).2.2,
    differentMoment_dGe4NineEndpointDistribution hs hd u]
  constructor
  · intro h he; apply h
    calc _ = (s*d)*((s-1)*d*nineM₂ u) := by ring
         _ = (s*d)*(2*(d-1)*nineP u) := by rw [he]
         _ = _ := by ring
  · intro h he; apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<s*d)
    calc (s*d)*((s-1)*d*nineM₂ u) = _ := by ring
         _ = _ := he
         _ = (s*d)*(2*(d-1)*nineP u) := by ring

private theorem pairwise_eight {a b c e z w p q:Nat} (h1:a≤b) (h2:b≤c) (h3:c≤e)
    (h4:e≤z) (h5:z≤w) (h6:w≤p) (h7:p≤q) : List.Pairwise (·≤·) [a,b,c,e,z,w,p,q] := by simp; omega

 theorem dGe4NineEndpointDistribution_injective {s d:Nat} (hs:9≤s) (hd:1≤d) :
    Function.Injective (dGe4NineEndpointDistribution s d) := by
  intro u v huv
  let x:=nineRanks u; let y:=nineRanks v
  have hx:=nineRanks_spec u; have hy:=nineRanks_spec v
  rw [← show x=nineRanks u from rfl] at hx
  rw [← show y=nineRanks v from rfl] at hy
  have hm : x.1 ::ₘ x.2.1 ::ₘ x.2.2.1 ::ₘ x.2.2.2.1 ::ₘ x.2.2.2.2.1 ::ₘ x.2.2.2.2.2.1 ::ₘ x.2.2.2.2.2.2.1 ::ₘ x.2.2.2.2.2.2.2 ::ₘ 0 =
      y.1 ::ₘ y.2.1 ::ₘ y.2.2.1 ::ₘ y.2.2.2.1 ::ₘ y.2.2.2.2.1 ::ₘ y.2.2.2.2.2.1 ::ₘ y.2.2.2.2.2.2.1 ::ₘ y.2.2.2.2.2.2.2 ::ₘ 0 := by
    ext a
    simp only [Multiset.count_cons,Multiset.count_zero,if_true]
    by_cases ha:a≤d
    · have h:=congrFun huv (⟨a,by omega⟩:Fin (d+1))
      simp only [dGe4NineEndpointDistribution] at h
      rw [← show x=nineRanks u from rfl,← show y=nineRanks v from rfl] at h
      omega
    · have := hx; have := hy
      simp only [if_neg (by omega : ¬a=x.1),if_neg (by omega : ¬a=x.2.1),
        if_neg (by omega : ¬a=x.2.2.1),if_neg (by omega : ¬a=x.2.2.2.1),
        if_neg (by omega : ¬a=x.2.2.2.2.1),if_neg (by omega : ¬a=x.2.2.2.2.2.1),
        if_neg (by omega : ¬a=x.2.2.2.2.2.2.1),if_neg (by omega : ¬a=x.2.2.2.2.2.2.2),
        if_neg (by omega : ¬a=y.1),if_neg (by omega : ¬a=y.2.1),if_neg (by omega : ¬a=y.2.2.1),
        if_neg (by omega : ¬a=y.2.2.2.1),if_neg (by omega : ¬a=y.2.2.2.2.1),
        if_neg (by omega : ¬a=y.2.2.2.2.2.1),if_neg (by omega : ¬a=y.2.2.2.2.2.2.1),
        if_neg (by omega : ¬a=y.2.2.2.2.2.2.2)]
  have hp := Multiset.coe_eq_coe.mp hm
  have heq:=List.Perm.eq_of_pairwise (le:=(·≤·)) (fun _ _ _ _ h h' => Nat.le_antisymm h h')
    (pairwise_eight hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1)
    (pairwise_eight hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1) hp
  simp only [List.cons.injEq,and_true] at heq
  apply nineRanks_injective
  exact Prod.ext heq.1 (Prod.ext heq.2.1 (Prod.ext heq.2.2.1 (Prod.ext heq.2.2.2.1
    (Prod.ext heq.2.2.2.2.1 (Prod.ext heq.2.2.2.2.2.1 (Prod.ext heq.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2))))))

noncomputable def dGe4NineEndpointProfileIndex
    (G:Subgroup (Equiv.Perm (Fin n))) (himp:ImprimitiveOn G)
    (hs9:9≤blockCount G himp) (d:Nat) (u:DGe4EndpointOctIndex d) : DGe4ProfileIndex G himp d :=
  fun j => ⟨dGe4NineEndpointDistribution (blockCount G himp) d u j,by
    simp only [dGe4NineEndpointDistribution]
    split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega⟩

 theorem dGe4NineEndpointProfileIndex_injective (G:Subgroup (Equiv.Perm (Fin n))) (himp:ImprimitiveOn G)
    (hs9:9≤blockCount G himp) {d:Nat} (hd:1≤d) : Function.Injective (dGe4NineEndpointProfileIndex G himp hs9 d) := by
  intro u v h; apply dGe4NineEndpointDistribution_injective hs9 hd
  funext j; exact congrArg Fin.val (congrFun h j)

 theorem indexedDGe4Profile_nineEndpoint_nonempty (G:Subgroup (Equiv.Perm (Fin n))) (himp:ImprimitiveOn G)
    (hd:(minimalBlock G himp).ncard=d) (hs9:9≤blockCount G himp) (hd4:4≤d) (u:DGe4EndpointOctIndex d) :
    (indexedDGe4Profile G himp d (dGe4NineEndpointProfileIndex G himp hs9 d u)).Nonempty := by
  let m:=dGe4NineEndpointDistribution (blockCount G himp) d u
  have hm:∑j,m j=blockCount G himp := (moments_dGe4NineEndpointDistribution hs9 (by omega) u).1
  exact ⟨decodeDGe4RankDistribution G himp hd (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

 theorem indexedDGe4Profile_nineEndpoint_every_row_moved (G:Subgroup (Equiv.Perm (Fin n))) (himp:ImprimitiveOn G)
    (hd:(minimalBlock G himp).ncard=d) (hs9:9≤blockCount G himp) (hd4:4≤d) (u:DGe4EndpointOctIndex d) :
    ∀y∈indexedDGe4Profile G himp d (dGe4NineEndpointProfileIndex G himp hs9 d u),
      ∃σ:Equiv.Perm (Fin n),σ∈G∧σ≠1∧y.rightAct σ≠y := by
  classical
  intro y hy
  let k:Fin (d+1):=⟨1,by omega⟩
  have hk:0<dGe4NineEndpointDistribution (blockCount G himp) d u k := by simp [dGe4NineEndpointDistribution,k]
  have hcount:0<(Finset.univ.filter fun C:MinimalBlockIndex G himp => onesInBlock y C.1=k.1).card := by rw [hy k]; exact hk
  obtain ⟨C,hC⟩:=Finset.card_pos.mp hcount
  have hCrank:onesInBlock y C.1=1 := (Finset.mem_filter.mp hC).2
  have hCd:C.1.ncard=d:=minimalBlockIndex_ncard_eq_d G himp hd C
  have hone:∃j∈C.1,y j=true := by
    by_contra h; push_neg at h
    have hz:onesInBlock y C.1=0 := by
      rw [onesInBlock,Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    omega
  have hzero:∃i∈C.1,y i=false := by
    by_contra h; push_neg at h
    have hall:∀i∈C.1,y i=true := by
      intro i hi
      cases hi' : y i
      · exact False.elim (h i hi hi')
      · rfl
    have hf:onesInBlock y C.1=d := by
      unfold onesInBlock
      rw [show {i|i∈C.1∧y i=true}=C.1 by
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi,hall i hi⟩]
      exact hCd
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 y ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

 theorem indexedDGe4Profile_nineEndpoint_stabilizer_le (G:Subgroup (Equiv.Perm (Fin n))) (himp:ImprimitiveOn G)
    (hd:(minimalBlock G himp).ncard=d) (hs9:9≤blockCount G himp) (hd4:4≤d) (u:DGe4EndpointOctIndex d)
    (hu:(blockCount G himp-1)*d*nineM₂ u≠2*(d-1)*nineP u) :
    relationStabilizer (indexedDGe4Profile G himp d (dGe4NineEndpointProfileIndex G himp hs9 d u))≤blockSystemStabilizer G himp := by
  let m:=dGe4NineEndpointDistribution (blockCount G himp) d u
  have hm:∑j,m j=blockCount G himp := (moments_dGe4NineEndpointDistribution hs9 (by omega) u).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m)≤_
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  exact (nineEndpoint_nondegenerate_iff hs9 (by omega) u).2 hu

/-- At d=4 and s≥9, a fixed seven-rank prefix has at most one bad last rank. -/
theorem nineEndpoint_bad_last_unique {s a b c e z w p q₁ q₂:Nat} (hs:9≤s)
    (hchain:a≤b∧b≤c∧c≤e∧e≤z∧z≤w∧w≤p) (hpq₁:p≤q₁) (hpq₂:p≤q₂)
    (h₁:(s-1)*4*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w*(w-1)+p*(p-1)+q₁*(q₁-1))=
      6*(a+b+c+e+z+w+p+q₁+a*b+a*c+a*e+a*z+a*w+a*p+a*q₁+b*c+b*e+b*z+b*w+b*p+b*q₁+c*e+c*z+c*w+c*p+c*q₁+e*z+e*w+e*p+e*q₁+z*w+z*p+z*q₁+w*p+w*q₁+p*q₁))
    (h₂:(s-1)*4*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w*(w-1)+p*(p-1)+q₂*(q₂-1))=
      6*(a+b+c+e+z+w+p+q₂+a*b+a*c+a*e+a*z+a*w+a*p+a*q₂+b*c+b*e+b*z+b*w+b*p+b*q₂+c*e+c*z+c*w+c*p+c*q₂+e*z+e*w+e*p+e*q₂+z*w+z*p+z*q₂+w*p+w*q₂+p*q₂)) : q₁=q₂ := by
  rcases hchain with ⟨hab,hbc,hce,hez,hzw,hwp⟩
  have lt_false : ∀ {r₁ r₂ : Nat}, p≤r₁ → p≤r₂ →
      (s-1)*4*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w*(w-1)+p*(p-1)+r₁*(r₁-1))=
        6*(a+b+c+e+z+w+p+r₁+a*b+a*c+a*e+a*z+a*w+a*p+a*r₁+b*c+b*e+b*z+b*w+b*p+b*r₁+c*e+c*z+c*w+c*p+c*r₁+e*z+e*w+e*p+e*r₁+z*w+z*p+z*r₁+w*p+w*r₁+p*r₁) →
      (s-1)*4*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z*(z-1)+w*(w-1)+p*(p-1)+r₂*(r₂-1))=
        6*(a+b+c+e+z+w+p+r₂+a*b+a*c+a*e+a*z+a*w+a*p+a*r₂+b*c+b*e+b*z+b*w+b*p+b*r₂+c*e+c*z+c*w+c*p+c*r₂+e*z+e*w+e*p+e*r₂+z*w+z*p+z*r₂+w*p+w*r₂+p*r₂) →
      r₁<r₂ → False := by
    intro r₁ r₂ hpr₁ hpr₂ hr₁ hr₂ hlt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hr0 : r₁=0
    · subst r₁
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      have he : e=0 := by omega
      have hz : z=0 := by omega
      have hw : w=0 := by omega
      have hp : p=0 := by omega
      subst a; subst b; subst c; subst e; subst z; subst w; subst p
      simp only [zero_mul, Nat.zero_sub, add_zero, Nat.add_sub_cancel] at hr₂
      have hdiff : ((s-1)*4*k)*(k+1)=6*(k+1) := by
        linear_combination hr₂
      have hcanc : (s-1)*4*k=6 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) hdiff
      have hs' : 8≤s-1 := by omega
      have hcoef : 32≤(s-1)*4 := by omega
      have hkpos : 1≤k := by
        by_contra hk
        have : k=0 := by omega
        subst k
        norm_num at hcanc
      have hprod : 32*1≤((s-1)*4)*k := Nat.mul_le_mul hcoef hkpos
      omega
    · obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hr₁ hr₂
      have hsum : a+b+c+e+z+w+p ≤ 7*(T+1) := by omega
      have hdiff : ((s-1)*4*(2*(T+1)+k))*(k+1) =
          (6*(1+a+b+c+e+z+w+p))*(k+1) := by
        linear_combination hr₂-hr₁
      have hcanc : (s-1)*4*(2*(T+1)+k)=6*(1+a+b+c+e+z+w+p) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) hdiff
      have hL : 32*(2*(T+1)+k) ≤ (s-1)*4*(2*(T+1)+k) :=
        Nat.mul_le_mul_right _ (by omega)
      have hR : 6*(1+a+b+c+e+z+w+p) ≤ 6*(1+7*(T+1)) :=
        Nat.mul_le_mul_left 6 (by omega)
      omega
  have hng : ¬q₁<q₂ := lt_false hpq₁ hpq₂ h₁ h₂
  have hnl : ¬q₂<q₁ := lt_false hpq₂ hpq₁ h₂ h₁
  omega

private def DGe4EndpointSeptIndex9 (d : Nat) :=
  Σ a : Fin (d+1), Σ b : Fin (d+1-a.1),
  Σ c : Fin (d+1-(a.1+b.1)), Σ e : Fin (d+1-(a.1+b.1+c.1)),
  Σ z : Fin (d+1-(a.1+b.1+c.1+e.1)),
  Σ w : Fin (d+1-(a.1+b.1+c.1+e.1+z.1)),
    Fin (d+1-(a.1+b.1+c.1+e.1+z.1+w.1))

private def nineEndpointBadPrefix (u:DGe4EndpointOctIndex d) : DGe4EndpointSeptIndex9 d :=
  ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,u.2.2.2.2.2.1,u.2.2.2.2.2.2.1⟩

private def endpointSeptGapEquiv (d : Nat) :
    DGe4EndpointSeptIndex9 d ≃ Σ a : Fin (d+1), endpointGapIndex 6 d a.1 where
  toFun := fun ⟨a,b,c,e,z,w,p⟩ => ⟨a,b,c,e,z,w,p,PUnit.unit⟩
  invFun := fun ⟨a,b,c,e,z,w,p,_⟩ => ⟨a,b,c,e,z,w,p⟩
  left_inv := by rintro ⟨a,b,c,e,z,w,p⟩; rfl
  right_inv := by rintro ⟨a,b,c,e,z,w,p,u⟩; cases u; rfl

private noncomputable instance (d : Nat) : Fintype (DGe4EndpointSeptIndex9 d) := by
  unfold DGe4EndpointSeptIndex9
  repeat' first | letI (a : Fin _) : Fintype (Fin _) := Fin.fintype _
                  | letI (a : Fin _) (b : Fin _) : Fintype (Fin _) := Fin.fintype _
  infer_instance

@[simp] theorem card_DGe4EndpointSeptIndex9_four :
    Fintype.card (DGe4EndpointSeptIndex9 4) = 330 := by
  rw [Fintype.card_congr (endpointSeptGapEquiv 4), Fintype.card_sigma]
  apply Eq.trans (Finset.sum_congr rfl (fun a _ =>
    card_endpointGapIndex 6 4 a.1 (by have := a.2; omega)))
  simpa using sum_fin_choose_rev 4 6

private theorem nineEndpoint_bad_prefix_injective {s : Nat} (hs : 9≤s)
    {u v : DGe4EndpointOctIndex 4}
    (hu : (s-1)*4*nineM₂ u = 6*nineP u)
    (hv : (s-1)*4*nineM₂ v = 6*nineP v)
    (hp : nineEndpointBadPrefix u=nineEndpointBadPrefix v) : u=v := by
  rcases u with ⟨a,b,c,e,z,w,p,q⟩
  rcases v with ⟨a',b',c',e',z',w',p',q'⟩
  simp only [nineEndpointBadPrefix, Sigma.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hqval := nineEndpoint_bad_last_unique hs
    ⟨(nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).1,
      (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.1,
      (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.2.1,
      (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.2.2.1,
      (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.2.2.2.1,
      (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.2.2.2.2.1⟩
    (nineRanks_spec ⟨a,b,c,e,z,w,p,q⟩).2.2.2.2.2.2.1
    (nineRanks_spec ⟨a,b,c,e,z,w,p,q'⟩).2.2.2.2.2.2.1
    (by
      convert hu using 1 <;>
        simp only [nineM₂,nineP,nineRankList,ninePairSum,nineRanks,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> ring)
    (by
      convert hv using 1 <;>
        simp only [nineM₂,nineP,nineRankList,ninePairSum,nineRanks,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> ring)
  have hq : q=q' := Fin.ext (by simp only [nineRanks] at hqval; omega)
  subst q'
  rfl

/-- Among the 495 nine-rank profiles, at most 330 are bad; hence a selected
bank of at most 141 profiles omits a good one. -/
theorem exists_good_nineEndpointProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs9 : 9≤blockCount G himp)
    (S : Finset (DGe4ProfileIndex G himp 4)) (hcard : S.card≤141) :
    ∃ u : DGe4EndpointOctIndex 4,
      dGe4NineEndpointProfileIndex G himp hs9 4 u ∉ S ∧
      (blockCount G himp-1)*4*nineM₂ u ≠ 6*nineP u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointOctIndex 4 → S ⊕ DGe4EndpointSeptIndex9 4 := fun u =>
    if hu : (blockCount G himp-1)*4*nineM₂ u ≠ 6*nineP u then
      Sum.inl ⟨dGe4NineEndpointProfileIndex G himp hs9 4 u,by
        by_contra hm; exact hu (h u hm)⟩
    else Sum.inr (nineEndpointBadPrefix u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4NineEndpointProfileIndex_injective G himp hs9 (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · exact nineEndpoint_bad_prefix_injective hs9 (by omega) (by omega)
        (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_coe,card_DGe4EndpointOctIndex_four,
    card_DGe4EndpointSeptIndex9_four] at hc
  omega

/-- Greedy recovery, omission, and identity insertion, uniformly for 9--18 blocks at d=4. -/
theorem exists_selected_channels_and_nineEndpointD4_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4)
    (hs9 : 9≤blockCount G himp) (hs18 : blockCount G himp≤18)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp 4),
      S.card≤141 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp 4 base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointOctIndex 4,
        dGe4NineEndpointProfileIndex G himp hs9 4 u ∉ S ∧
        let v := dGe4NineEndpointProfileIndex G himp hs9 4 u
        let q := dGe4ProfileIdentityInsertion G himp 4 base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp 4 v) ∧
        (indexedDGe4Profile G himp 4 v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp 4 v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp 4 v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by omega) base hexact
  have hS141 : S.card≤141 := by omega
  obtain ⟨u,huS,huGood⟩ := exists_good_nineEndpointProfileIndex_not_mem
    G himp hs9 S hS141
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS141,hrecover,u,huS,?_,?_,
    indexedDGe4Profile_nineEndpoint_nonempty G himp hd hs9 (by omega) u,
    indexedDGe4Profile_nineEndpoint_every_row_moved G himp hd hs9 (by omega) u,
    indexedDGe4Profile_nineEndpoint_stabilizer_le G himp hd hs9 (by omega) u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal, uniformly for d=4 and 9--18 blocks. -/
theorem imprimitive_dGe4_nineToEighteenBlocks_endpoint_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4)
    (hs9 : 9≤blockCount G himp) (hs18 : blockCount G himp≤18)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_nineEndpointD4_identityInsertion
      HB G himp hd hs9 hs18 base hexact hfpf
  let v := dGe4NineEndpointProfileIndex G himp hs9 4 u
  let q := dGe4ProfileIdentityInsertion G himp 4 base v
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp 4 v) := by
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
    have hxP : x∈indexedDGe4Profile G himp 4 v := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := huMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable actual NoNo terminal for d=4 and 9--18 blocks. -/
theorem imprimitive_dGe4_nineToEighteenBlocks_endpoint_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4)
    (hs9 : 9≤blockCount G himp) (hs18 : blockCount G himp≤18)
    (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_nineToEighteenBlocks_endpoint_noNo_of_exact_fpf_base
      HB G himp hd hs9 hs18 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
