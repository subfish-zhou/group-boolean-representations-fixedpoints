import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FourRankEndpointAugmented

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-!
# Five-block endpoint-augmented multiset profiles

A member is the multiset `[1,a,b,c,e]`, where the first rank is a fixed
interior anchor and `0 ≤ a ≤ b ≤ c ≤ e ≤ d`.  Endpoints and repetitions are
allowed.  This file develops the actual-profile layer and closes the first
low-degree bank (`d=4`) without finite truth-table enumeration.
-/

/-- Nondecreasing quadruples of ranks in `0,...,d`, encoded by successive gaps. -/
def DGe4EndpointQuadIndex (d : Nat) :=
  Σ a : Fin (d+1), Σ b : Fin (d+1-a.1),
    Σ c : Fin (d+1-(a.1+b.1)), Fin (d+1-(a.1+b.1+c.1))

noncomputable instance (d : Nat) : Fintype (DGe4EndpointQuadIndex d) := by
  unfold DGe4EndpointQuadIndex
  letI (a : Fin (d+1)) : Fintype (Fin (d+1-a.1)) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1)) :
      Fintype (Fin (d+1-(a.1+b.1))) := Fin.fintype _
  letI (a : Fin (d+1)) (b : Fin (d+1-a.1))
      (c : Fin (d+1-(a.1+b.1))) :
      Fintype (Fin (d+1-(a.1+b.1+c.1))) := Fin.fintype _
  infer_instance

@[simp] theorem card_DGe4EndpointQuadIndex_four :
    Fintype.card (DGe4EndpointQuadIndex 4) = 70 := by
  simp only [DGe4EndpointQuadIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointQuadIndex_five :
    Fintype.card (DGe4EndpointQuadIndex 5) = 126 := by
  simp only [DGe4EndpointQuadIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointQuadIndex_six :
    Fintype.card (DGe4EndpointQuadIndex 6) = 210 := by
  simp only [DGe4EndpointQuadIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointQuadIndex_seven :
    Fintype.card (DGe4EndpointQuadIndex 7) = 330 := by
  simp only [DGe4EndpointQuadIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

private def dGe4EndpointQuad (u : DGe4EndpointQuadIndex d) :
    Nat × Nat × Nat × Nat :=
  (u.1.1, u.1.1+u.2.1.1, u.1.1+u.2.1.1+u.2.2.1.1,
    u.1.1+u.2.1.1+u.2.2.1.1+u.2.2.2.1)

private theorem dGe4EndpointQuad_spec (u : DGe4EndpointQuadIndex d) :
    (dGe4EndpointQuad u).1 ≤ (dGe4EndpointQuad u).2.1 ∧
    (dGe4EndpointQuad u).2.1 ≤ (dGe4EndpointQuad u).2.2.1 ∧
    (dGe4EndpointQuad u).2.2.1 ≤ (dGe4EndpointQuad u).2.2.2 ∧
    (dGe4EndpointQuad u).2.2.2 ≤ d := by
  have ha := u.1.2
  have hb := u.2.1.2
  have hc := u.2.2.1.2
  have he := u.2.2.2.2
  simp only [dGe4EndpointQuad]
  omega

private theorem dGe4EndpointQuad_injective :
    Function.Injective (dGe4EndpointQuad (d:=d)) := by
  rintro ⟨a,b,c,e⟩ ⟨a',b',c',e'⟩ h
  simp only [dGe4EndpointQuad, Prod.mk.injEq] at h
  have ha : a.1=a'.1 := h.1
  have hb : b.1=b'.1 := by omega
  have hc : c.1=c'.1 := by omega
  have he : e.1=e'.1 := by omega
  have haa : a=a' := Fin.ext ha
  subst a'
  have hbb : b=b' := Fin.ext hb
  subst b'
  have hcc : c=c' := Fin.ext hc
  subst c'
  have hee : e=e' := Fin.ext he
  subst e'
  rfl

private theorem five_sum_ite_val_eq {d a : Nat} (ha : a<d+1)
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

/-- Multiplicity-aware distribution of the five ranks `[1,a,b,c,e]`. -/
def dGe4FiveEndpointDistribution (d : Nat) (u : DGe4EndpointQuadIndex d) :
    Fin (d+1) → Nat :=
  let x := dGe4EndpointQuad u
  fun j => (if j.1=1 then 1 else 0)+(if j.1=x.1 then 1 else 0)+
    (if j.1=x.2.1 then 1 else 0)+(if j.1=x.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2 then 1 else 0)

/-- Exact total mass, first moment, and second falling moment. -/
theorem moments_dGe4FiveEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuadIndex d) :
    (∑ j, dGe4FiveEndpointDistribution d u j)=5 ∧
    dGe4RankFirstMoment d (dGe4FiveEndpointDistribution d u)=
      1+(dGe4EndpointQuad u).1+(dGe4EndpointQuad u).2.1+
        (dGe4EndpointQuad u).2.2.1+(dGe4EndpointQuad u).2.2.2 ∧
    dGe4RankSecondFallingMoment d (dGe4FiveEndpointDistribution d u)=
      (dGe4EndpointQuad u).1*((dGe4EndpointQuad u).1-1)+
      (dGe4EndpointQuad u).2.1*((dGe4EndpointQuad u).2.1-1)+
      (dGe4EndpointQuad u).2.2.1*((dGe4EndpointQuad u).2.2.1-1)+
      (dGe4EndpointQuad u).2.2.2*((dGe4EndpointQuad u).2.2.2-1) := by
  classical
  let x := dGe4EndpointQuad u
  have hx := dGe4EndpointQuad_spec u
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2 ∧ x.2.2.2≤d at hx
  unfold dGe4FiveEndpointDistribution dGe4RankFirstMoment
    dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  constructor
  · rw [five_sum_ite_val_eq (by omega : 1<d+1),
      five_sum_ite_val_eq (by omega : x.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.2<d+1)]
  constructor
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [five_sum_ite_val_eq (by omega : 1<d+1),
      five_sum_ite_val_eq (by omega : x.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.2<d+1)]
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [five_sum_ite_val_eq (by omega : 1<d+1),
      five_sum_ite_val_eq (by omega : x.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      five_sum_ite_val_eq (by omega : x.2.2.2<d+1)]
    simpa [x]

/-- The ordered different-block moment is twice the unordered pair-product sum. -/
theorem differentMoment_dGe4FiveEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuadIndex d) :
    dGe4RankDifferentMoment d (dGe4FiveEndpointDistribution d u)=
      2*((dGe4EndpointQuad u).1+(dGe4EndpointQuad u).2.1+
        (dGe4EndpointQuad u).2.2.1+(dGe4EndpointQuad u).2.2.2+
        (dGe4EndpointQuad u).1*(dGe4EndpointQuad u).2.1+
        (dGe4EndpointQuad u).1*(dGe4EndpointQuad u).2.2.1+
        (dGe4EndpointQuad u).1*(dGe4EndpointQuad u).2.2.2+
        (dGe4EndpointQuad u).2.1*(dGe4EndpointQuad u).2.2.1+
        (dGe4EndpointQuad u).2.1*(dGe4EndpointQuad u).2.2.2+
        (dGe4EndpointQuad u).2.2.1*(dGe4EndpointQuad u).2.2.2) := by
  let x := dGe4EndpointQuad u
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4FiveEndpointDistribution hd u).2.1,
    (moments_dGe4FiveEndpointDistribution hd u).2.2]
  have ha : x.1*(x.1-1)+x.1=x.1*x.1 := by cases x.1 <;> simp [Nat.succ_mul] <;> ring
  have hb : x.2.1*(x.2.1-1)+x.2.1=x.2.1*x.2.1 := by cases x.2.1 <;> simp [Nat.succ_mul] <;> ring
  have hc : x.2.2.1*(x.2.2.1-1)+x.2.2.1=x.2.2.1*x.2.2.1 := by cases x.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have he : x.2.2.2*(x.2.2.2-1)+x.2.2.2=x.2.2.2*x.2.2.2 := by cases x.2.2.2 <;> simp [Nat.succ_mul] <;> ring
  change (1+x.1+x.2.1+x.2.2.1+x.2.2.2)*(1+x.1+x.2.1+x.2.2.1+x.2.2.2) -
      (x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
        x.2.2.2*(x.2.2.2-1)+(1+x.1+x.2.1+x.2.2.1+x.2.2.2)) =
    2*(x.1+x.2.1+x.2.2.1+x.2.2.2+x.1*x.2.1+x.1*x.2.2.1+
      x.1*x.2.2.2+x.2.1*x.2.2.1+x.2.1*x.2.2.2+x.2.2.1*x.2.2.2)
  have hle : x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
      x.2.2.2*(x.2.2.2-1)+(1+x.1+x.2.1+x.2.2.1+x.2.2.2) ≤
      (1+x.1+x.2.1+x.2.2.1+x.2.2.2)*
        (1+x.1+x.2.1+x.2.2.1+x.2.2.2) := by nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

private def dGe4FiveEndpointM₂ (u : DGe4EndpointQuadIndex d) : Nat :=
  let x := dGe4EndpointQuad u
  x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
    x.2.2.2*(x.2.2.2-1)

private def dGe4FiveEndpointP (u : DGe4EndpointQuadIndex d) : Nat :=
  let x := dGe4EndpointQuad u
  x.1+x.2.1+x.2.2.1+x.2.2.2+x.1*x.2.1+x.1*x.2.2.1+
    x.1*x.2.2.2+x.2.1*x.2.2.1+x.2.1*x.2.2.2+x.2.2.1*x.2.2.2

/-- The exact authoritative criterion requested for five ranks. -/
theorem fiveEndpoint_nondegenerate_iff {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuadIndex d) :
    DGe4RankMomentNondegenerate d 5 (dGe4FiveEndpointDistribution d u) ↔
      2*d*dGe4FiveEndpointM₂ u ≠ (d-1)*dGe4FiveEndpointP u := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4FiveEndpointDistribution hd u).2.2,
    differentMoment_dGe4FiveEndpointDistribution hd u]
  change dGe4FiveEndpointM₂ u*(5*4*d^2) ≠
      (2*dGe4FiveEndpointP u)*(5*d*(d-1)) ↔ _
  constructor
  · intro h hsmall
    apply h
    calc
      _ = (10*d)*(2*d*dGe4FiveEndpointM₂ u) := by ring
      _ = (10*d)*((d-1)*dGe4FiveEndpointP u) := by rw [hsmall]
      _ = _ := by ring
  · intro h hbig
    apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<10*d)
    calc
      (10*d)*(2*d*dGe4FiveEndpointM₂ u) = _ := by ring
      _ = _ := hbig
      _ = (10*d)*((d-1)*dGe4FiveEndpointP u) := by ring

private theorem pairwise_four_endpoint {a b c e : Nat}
    (hab:a≤b) (hbc:b≤c) (hce:c≤e) : List.Pairwise (·≤·) [a,b,c,e] := by
  simp
  omega

/-- Distribution equality recovers the sorted multiplicity-aware index. -/
theorem dGe4FiveEndpointDistribution_injective {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4FiveEndpointDistribution d) := by
  intro u v huv
  let x := dGe4EndpointQuad u
  let y := dGe4EndpointQuad v
  have hx := dGe4EndpointQuad_spec u
  have hy := dGe4EndpointQuad_spec v
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2 ∧ x.2.2.2≤d at hx
  change y.1≤y.2.1 ∧ y.2.1≤y.2.2.1 ∧ y.2.2.1≤y.2.2.2 ∧ y.2.2.2≤d at hy
  have hm : x.1 ::ₘ x.2.1 ::ₘ x.2.2.1 ::ₘ x.2.2.2 ::ₘ 0 =
      y.1 ::ₘ y.2.1 ::ₘ y.2.2.1 ::ₘ y.2.2.2 ::ₘ 0 := by
    ext a
    simp only [Multiset.count_cons, Multiset.count_zero, if_true]
    by_cases ha : a≤d
    · have h := congrFun huv (⟨a,by omega⟩ : Fin (d+1))
      change (if a=1 then 1 else 0)+(if a=x.1 then 1 else 0)+
          (if a=x.2.1 then 1 else 0)+(if a=x.2.2.1 then 1 else 0)+
          (if a=x.2.2.2 then 1 else 0) =
        (if a=1 then 1 else 0)+(if a=y.1 then 1 else 0)+
          (if a=y.2.1 then 1 else 0)+(if a=y.2.2.1 then 1 else 0)+
          (if a=y.2.2.2 then 1 else 0) at h
      omega
    · have hxa : a≠x.1 := by omega
      have hxb : a≠x.2.1 := by omega
      have hxc : a≠x.2.2.1 := by omega
      have hxe : a≠x.2.2.2 := by omega
      have hya : a≠y.1 := by omega
      have hyb : a≠y.2.1 := by omega
      have hyc : a≠y.2.2.1 := by omega
      have hye : a≠y.2.2.2 := by omega
      simp [hxa,hxb,hxc,hxe,hya,hyb,hyc,hye]
  have hp : [x.1,x.2.1,x.2.2.1,x.2.2.2].Perm
      [y.1,y.2.1,y.2.2.1,y.2.2.2] := Multiset.coe_eq_coe.mp hm
  have heq : [x.1,x.2.1,x.2.2.1,x.2.2.2]=
      [y.1,y.2.1,y.2.2.1,y.2.2.2] := by
    apply List.Perm.eq_of_pairwise (le := (·≤·))
      (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    · exact pairwise_four_endpoint hx.1 hx.2.1 hx.2.2.1
    · exact pairwise_four_endpoint hy.1 hy.2.1 hy.2.2.1
    · exact hp
  apply dGe4EndpointQuad_injective
  change x=y
  ext <;> simp_all

/-- The actual five-block profile index. -/
noncomputable def dGe4FiveEndpointProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=5) (d : Nat) (u : DGe4EndpointQuadIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4FiveEndpointDistribution d u j, by
    simp only [dGe4FiveEndpointDistribution]
    split <;> split <;> split <;> split <;> split <;> omega⟩

theorem dGe4FiveEndpointProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=5) {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4FiveEndpointProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4FiveEndpointDistribution_injective hd
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every encoded five-rank distribution is realized by an actual Boolean row. -/
theorem indexedDGe4Profile_fiveEndpoint_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hd4 : 4≤d) (u : DGe4EndpointQuadIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4FiveEndpointProfileIndex G himp hs d u)).Nonempty := by
  let m := dGe4FiveEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FiveEndpointDistribution (by omega) u).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- The fixed rank-one anchor makes every actual row nonconstant and moved. -/
theorem indexedDGe4Profile_fiveEndpoint_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hd4 : 4≤d) (u : DGe4EndpointQuadIndex d) :
    ∀ y ∈ indexedDGe4Profile G himp d
      (dGe4FiveEndpointProfileIndex G himp hs d u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  let k : Fin (d+1) := ⟨1,by omega⟩
  have hk : 0<dGe4FiveEndpointDistribution d u k := by
    simp only [dGe4FiveEndpointDistribution]
    dsimp [k]
    simp
  have hcount : 0<(Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock y C.1=k.1).card := by rw [hy k]; exact hk
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, y j=true := by
    by_contra h; push_neg at h
    have hz : onesInBlock y C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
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

/-- A good five-rank profile recognizes the minimal block system. -/
theorem indexedDGe4Profile_fiveEndpoint_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hd4 : 4≤d) (u : DGe4EndpointQuadIndex d)
    (hu : 2*d*dGe4FiveEndpointM₂ u ≠ (d-1)*dGe4FiveEndpointP u) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4FiveEndpointProfileIndex G himp hs d u)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4FiveEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FiveEndpointDistribution (by omega) u).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact (fiveEndpoint_nondegenerate_iff (by omega) u).2 hu

/-- At `d=4` the bad moment equation forces the four free ranks all to vanish.
The proof uses the prime divisor 19 and moment inequalities, not enumeration. -/
theorem fiveEndpoint_bad_four_classify {a b c e : Nat}
    (ha:a≤b) (hb:b≤c) (hc:c≤e) (he:e≤4)
    (hbad : 2*4*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)) =
      (4-1)*(a+b+c+e+a*b+a*c+a*e+b*c+b*e+c*e)) :
    a=0 ∧ b=0 ∧ c=0 ∧ e=0 := by
  let S := 1+a+b+c+e
  let Q := 1+a*a+b*b+c*c+e*e
  have ha' : a*(a-1)+a=a*a := by cases a <;> simp [Nat.succ_mul] <;> ring
  have hb' : b*(b-1)+b=b*b := by cases b <;> simp [Nat.succ_mul] <;> ring
  have hc' : c*(c-1)+c=c*c := by cases c <;> simp [Nat.succ_mul] <;> ring
  have he' : e*(e-1)+e=e*e := by cases e <;> simp [Nat.succ_mul] <;> ring
  have heq : 19*Q=S*(3*S+16) := by
    dsimp [S,Q]
    norm_num at hbad
    nlinarith
  have hdvd : 19 ∣ S*(3*S+16) := ⟨Q,by omega⟩
  rcases (by norm_num : Nat.Prime 19).dvd_mul.mp hdvd with hS|hT
  · obtain ⟨k,hk⟩ := hS
    dsimp [S] at hk
    omega
  · obtain ⟨k,hk⟩ := hT
    have hs : S=1 := by dsimp [S] at hk ⊢; omega
    dsimp [S] at hs
    omega

private def fiveEndpointBadTag (u : DGe4EndpointQuadIndex 4) : Fin 1 := 0

private theorem fiveEndpoint_bad_tag_injective
    {u v : DGe4EndpointQuadIndex 4}
    (hu : 2*4*dGe4FiveEndpointM₂ u = (4-1)*dGe4FiveEndpointP u)
    (hv : 2*4*dGe4FiveEndpointM₂ v = (4-1)*dGe4FiveEndpointP v)
    (_htag : fiveEndpointBadTag u=fiveEndpointBadTag v) : u=v := by
  have xu := dGe4EndpointQuad_spec u
  have xv := dGe4EndpointQuad_spec v
  have cu := fiveEndpoint_bad_four_classify xu.1 xu.2.1 xu.2.2.1 xu.2.2.2
    (by simpa [dGe4FiveEndpointM₂,dGe4FiveEndpointP] using hu)
  have cv := fiveEndpoint_bad_four_classify xv.1 xv.2.1 xv.2.2.1 xv.2.2.2
    (by simpa [dGe4FiveEndpointM₂,dGe4FiveEndpointP] using hv)
  apply dGe4EndpointQuad_injective
  ext <;> simp_all

/-- The 70-member structural bank beats the five-block recovery budget 37,
even after reserving its unique bad profile. -/
theorem exists_good_fiveEndpointProfileIndex_four_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=5)
    (S : Finset (DGe4ProfileIndex G himp 4)) (hS : S.card≤37) :
    ∃ u : DGe4EndpointQuadIndex 4,
      dGe4FiveEndpointProfileIndex G himp hs 4 u ∉ S ∧
      2*4*dGe4FiveEndpointM₂ u ≠ (4-1)*dGe4FiveEndpointP u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointQuadIndex 4 → S ⊕ Fin 1 := fun u =>
    if hu : 2*4*dGe4FiveEndpointM₂ u ≠ (4-1)*dGe4FiveEndpointP u then
      Sum.inl ⟨dGe4FiveEndpointProfileIndex G himp hs 4 u,by
        by_contra hm
        exact hu (h u hm)⟩
    else Sum.inr (fiveEndpointBadTag u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4FiveEndpointProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · apply fiveEndpoint_bad_tag_injective (by omega) (by omega)
        (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,
    card_DGe4EndpointQuadIndex_four] at hc
  omega

/-! For the remaining low degrees, every bad quadruple is charged to its
first-three-rank prefix.  Subtracting two bad equations proves the charge is
injective, with no enumeration of the rank interval. -/

@[simp] theorem card_DGe4EndpointTripleIndex_six :
    Fintype.card (DGe4EndpointTripleIndex 6) = 84 := by
  simp only [DGe4EndpointTripleIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

@[simp] theorem card_DGe4EndpointTripleIndex_seven :
    Fintype.card (DGe4EndpointTripleIndex 7) = 120 := by
  simp only [DGe4EndpointTripleIndex, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

/-- For fixed first three nondecreasing free ranks, the bad equation has at
most one final-rank root. -/
theorem fiveEndpoint_bad_last_unique
    {d a b c e₁ e₂ : Nat} (hd : 1<d) (hab : a≤b) (hbc : b≤c)
    (hce₁ : c≤e₁) (hce₂ : c≤e₂)
    (h₁ : 2*d*(a*(a-1)+b*(b-1)+c*(c-1)+e₁*(e₁-1)) =
      (d-1)*(a+b+c+e₁+a*b+a*c+a*e₁+b*c+b*e₁+c*e₁))
    (h₂ : 2*d*(a*(a-1)+b*(b-1)+c*(c-1)+e₂*(e₂-1)) =
      (d-1)*(a+b+c+e₂+a*b+a*c+a*e₂+b*c+b*e₂+c*e₂)) : e₁=e₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hz : e₁=0
    · subst e₁
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      subst a; subst b; subst c
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
        Nat.add_sub_cancel] at h₂
      have hcanc : 2*d*k=d-1 := by
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1)
        convert h₂ using 1 <;> ring
      by_cases hk : k=0
      · subst k; omega
      · have hle : 2*d ≤ 2*d*k := by
          apply Nat.le_mul_of_pos_right
          omega
        omega
    · have hepos : 0<e₁ := Nat.pos_of_ne_zero hz
      obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h₁ h₂
      have hs : 1+a+b+c ≤ 1+3*(T+1) := by omega
      have heq : (2*d*(2*(T+1)+k))*(k+1) =
          ((d-1)*(1+a+b+c))*(k+1) := by
        linear_combination h₂ - h₁
      have hcanc : 2*d*(2*(T+1)+k)=(d-1)*(1+a+b+c) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) heq
      have hR : (d-1)*(1+a+b+c) ≤ (d-1)*(1+3*(T+1)) :=
        Nat.mul_le_mul_left (d-1) hs
      have hA : 1+3*(T+1) ≤ 4*(T+1) := by omega
      have hM : (d-1)*(1+3*(T+1)) < 4*d*(T+1) := by
        have hle := Nat.mul_le_mul_left (d-1) hA
        have hlt := (Nat.mul_lt_mul_right (by positivity : 0<4*(T+1))).2
          (by omega : d-1<d)
        nlinarith
      have hL : 4*d*(T+1) ≤ 2*d*(2*(T+1)+k) := by nlinarith
      omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hz : e₂=0
    · subst e₂
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      subst a; subst b; subst c
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
        Nat.add_sub_cancel] at h₁
      have hcanc : 2*d*k=d-1 := by
        apply Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1)
        convert h₁ using 1 <;> ring
      by_cases hk : k=0
      · subst k; omega
      · have hle : 2*d ≤ 2*d*k := by
          apply Nat.le_mul_of_pos_right
          omega
        omega
    · have hepos : 0<e₂ := Nat.pos_of_ne_zero hz
      obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h₁ h₂
      have hs : 1+a+b+c ≤ 1+3*(T+1) := by omega
      have heq : (2*d*(2*(T+1)+k))*(k+1) =
          ((d-1)*(1+a+b+c))*(k+1) := by
        linear_combination h₁ - h₂
      have hcanc : 2*d*(2*(T+1)+k)=(d-1)*(1+a+b+c) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) heq
      have hR : (d-1)*(1+a+b+c) ≤ (d-1)*(1+3*(T+1)) :=
        Nat.mul_le_mul_left (d-1) hs
      have hA : 1+3*(T+1) ≤ 4*(T+1) := by omega
      have hM : (d-1)*(1+3*(T+1)) < 4*d*(T+1) := by
        have hle := Nat.mul_le_mul_left (d-1) hA
        have hlt := (Nat.mul_lt_mul_right (by positivity : 0<4*(T+1))).2
          (by omega : d-1<d)
        nlinarith
      have hL : 4*d*(T+1) ≤ 2*d*(2*(T+1)+k) := by nlinarith
      omega

private def fiveEndpointBadPrefix (u : DGe4EndpointQuadIndex d) :
    DGe4EndpointTripleIndex d := ⟨u.1, u.2.1, u.2.2.1⟩

private theorem fiveEndpoint_bad_prefix_injective {d : Nat} (hd : 1<d)
    {u v : DGe4EndpointQuadIndex d}
    (hu : 2*d*dGe4FiveEndpointM₂ u = (d-1)*dGe4FiveEndpointP u)
    (hv : 2*d*dGe4FiveEndpointM₂ v = (d-1)*dGe4FiveEndpointP v)
    (hp : fiveEndpointBadPrefix u=fiveEndpointBadPrefix v) : u=v := by
  rcases u with ⟨a,b,c,e⟩
  rcases v with ⟨a',b',c',e'⟩
  simp only [fiveEndpointBadPrefix, Sigma.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl,rfl⟩
  have heval := fiveEndpoint_bad_last_unique hd
    (dGe4EndpointQuad_spec ⟨a,b,c,e⟩).1
    (dGe4EndpointQuad_spec ⟨a,b,c,e⟩).2.1
    (dGe4EndpointQuad_spec ⟨a,b,c,e⟩).2.2.1
    (dGe4EndpointQuad_spec ⟨a,b,c,e'⟩).2.2.1
    (by simpa [dGe4FiveEndpointM₂,dGe4FiveEndpointP,dGe4EndpointQuad] using hu)
    (by simpa [dGe4FiveEndpointM₂,dGe4FiveEndpointP,dGe4EndpointQuad] using hv)
  have he : e=e' := Fin.ext (by
    simp only [dGe4EndpointQuad] at heval
    omega)
  subst e'
  rfl

/-- Charging bad members to triple prefixes leaves an omitted good member. -/
theorem exists_good_fiveEndpointProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=5) {d : Nat} (hd : 1<d)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hcard : S.card + Fintype.card (DGe4EndpointTripleIndex d) <
      Fintype.card (DGe4EndpointQuadIndex d)) :
    ∃ u : DGe4EndpointQuadIndex d,
      dGe4FiveEndpointProfileIndex G himp hs d u ∉ S ∧
      2*d*dGe4FiveEndpointM₂ u ≠ (d-1)*dGe4FiveEndpointP u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointQuadIndex d → S ⊕ DGe4EndpointTripleIndex d := fun u =>
    if hu : 2*d*dGe4FiveEndpointM₂ u ≠ (d-1)*dGe4FiveEndpointP u then
      Sum.inl ⟨dGe4FiveEndpointProfileIndex G himp hs d u,by
        by_contra hm; exact hu (h u hm)⟩
    else Sum.inr (fiveEndpointBadPrefix u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4FiveEndpointProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · exact fiveEndpoint_bad_prefix_injective hd (by omega) (by omega)
        (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  omega

/-- Recovery, omitted good profile, and corrected identity insertion at `s=5,d=4`. -/
theorem exists_selected_channels_and_fiveEndpointFour_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4) (hs : blockCount G himp=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp 4),
      S.card≤37 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp 4 base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointQuadIndex 4,
        dGe4FiveEndpointProfileIndex G himp hs 4 u ∉ S ∧
        let v := dGe4FiveEndpointProfileIndex G himp hs 4 u
        let q := dGe4ProfileIdentityInsertion G himp 4 base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp 4 v) ∧
        (indexedDGe4Profile G himp 4 v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp 4 v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp 4 v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by omega) base hexact
  have hS37 : S.card≤37 := by rw [hs] at hS; omega
  obtain ⟨u,huS,huGood⟩ :=
    exists_good_fiveEndpointProfileIndex_four_not_mem G himp hs S hS37
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS37,hrecover,u,huS,?_,?_,
    indexedDGe4Profile_fiveEndpoint_nonempty G himp hd hs (by omega) u,
    indexedDGe4Profile_fiveEndpoint_every_row_moved G himp hd hs (by omega) u,
    indexedDGe4Profile_fiveEndpoint_stabilizer_le G himp hd hs (by omega) u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for five blocks at degree four. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_d4
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4) (hs : blockCount G himp=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_fiveEndpointFour_identityInsertion
      HB G himp hd hs base hexact hfpf
  let v := dGe4FiveEndpointProfileIndex G himp hs 4 u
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

/-- Representable wrapper closing the actual `s=5,d=4` branch. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_d4
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=4) (hs : blockCount G himp=5)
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
    exact imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_d4
      HB G himp hd hs base hexact hfpf
  · exact hNoNo

/-- Unified recovery and identity insertion for the structurally counted
`d=5,6,7` endpoint banks. -/
theorem exists_selected_channels_and_fiveEndpointLow_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hdlow : d=5 ∨ d=6 ∨ d=7)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*5-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointQuadIndex d,
        dGe4FiveEndpointProfileIndex G himp hs d u ∉ S ∧
        let v := dGe4FiveEndpointProfileIndex G himp hs d u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by rcases hdlow with rfl|rfl|rfl <;> omega) base hexact
  have hS' : S.card≤2*d*5-3 := by rw [hs] at hS; exact hS
  have hcard : S.card + Fintype.card (DGe4EndpointTripleIndex d) <
      Fintype.card (DGe4EndpointQuadIndex d) := by
    rcases hdlow with rfl|rfl|rfl <;> simp_all <;> omega
  obtain ⟨u,huS,huGood⟩ :=
    exists_good_fiveEndpointProfileIndex_not_mem G himp hs
      (by rcases hdlow with rfl|rfl|rfl <;> omega) S hcard
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS',hrecover,u,huS,?_,?_,
    indexedDGe4Profile_fiveEndpoint_nonempty G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl <;> omega) u,
    indexedDGe4Profile_fiveEndpoint_every_row_moved G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl <;> omega) u,
    indexedDGe4Profile_fiveEndpoint_stabilizer_le G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl <;> omega) u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for five blocks in degrees five through
seven. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hdlow : d=5 ∨ d=6 ∨ d=7)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_fiveEndpointLow_identityInsertion
      HB G himp hd hs hdlow base hexact hfpf
  let v := dGe4FiveEndpointProfileIndex G himp hs d u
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

/-- Representable actual NoNo terminal for five blocks in degrees five through
seven. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=5)
    (hdlow : d=5 ∨ d=6 ∨ d=7) (_hne : G≠⊥)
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
    exact imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_low
      HB G himp hd hs hdlow base hexact hfpf
  · exact hNoNo

/-- Degree-five exact-FPF terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_d5
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=5) (hs : blockCount G himp=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inl rfl) base hexact hfpf

/-- Degree-six exact-FPF terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_d6
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr (Or.inl rfl)) base hexact hfpf

/-- Degree-seven exact-FPF terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_d7
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=7) (hs : blockCount G himp=5)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr (Or.inr rfl)) base hexact hfpf

/-- Degree-five representable terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_d5
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=5) (hs : blockCount G himp=5)
    (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_low
    HB G himp hd hs (Or.inl rfl) hne hrep

/-- Degree-six representable terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_d6
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=5)
    (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_low
    HB G himp hd hs (Or.inr (Or.inl rfl)) hne hrep

/-- Degree-seven representable terminal. -/
theorem imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_d7
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=7) (hs : blockCount G himp=5)
    (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_dGe4_fiveBlocks_endpoint_noNo_HB_low
    HB G himp hd hs (Or.inr (Or.inr rfl)) hne hrep

end BooleanQ2.DanusTransitive
