import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4SixRankEndpointAugmented

set_option maxRecDepth 10000
set_option maxHeartbeats 0

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-!
# Seven-block endpoint-augmented multiset profiles

A member is the multiset `[1,1,a,b,c,e,z]`, with a doubled interior anchor and
`0 ≤ a ≤ b ≤ c ≤ e ≤ z ≤ d`.  Repetitions and both endpoints are allowed.
-/

private def sevenRanks (u : DGe4EndpointQuintIndex d) :
    Nat × Nat × Nat × Nat × Nat :=
  (u.1.1,
    u.1.1 + u.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1.1,
    u.1.1 + u.2.1.1 + u.2.2.1.1 + u.2.2.2.1.1 + u.2.2.2.2.1)

private theorem sevenRanks_spec (u : DGe4EndpointQuintIndex d) :
    (sevenRanks u).1 ≤ (sevenRanks u).2.1 ∧
    (sevenRanks u).2.1 ≤ (sevenRanks u).2.2.1 ∧
    (sevenRanks u).2.2.1 ≤ (sevenRanks u).2.2.2.1 ∧
    (sevenRanks u).2.2.2.1 ≤ (sevenRanks u).2.2.2.2 ∧
    (sevenRanks u).2.2.2.2 ≤ d := by
  rcases u with ⟨a,b,c,e,z⟩
  simp only [sevenRanks]
  have ha := a.2; have hb := b.2; have hc := c.2
  have he := e.2; have hz := z.2
  omega

private theorem sevenRanks_injective : Function.Injective (sevenRanks (d:=d)) := by
  rintro ⟨a,b,c,e,z⟩ ⟨a',b',c',e',z'⟩ h
  simp only [sevenRanks, Prod.mk.injEq] at h
  have ha : a.1=a'.1 := h.1
  have hb : b.1=b'.1 := by omega
  have hc : c.1=c'.1 := by omega
  have he : e.1=e'.1 := by omega
  have hz : z.1=z'.1 := by omega
  have haa : a=a' := Fin.ext ha; subst a'
  have hbb : b=b' := Fin.ext hb; subst b'
  have hcc : c=c' := Fin.ext hc; subst c'
  have hee : e=e' := Fin.ext he; subst e'
  have hzz : z=z' := Fin.ext hz; subst z'
  rfl

private theorem seven_sum_ite_val_eq {d a : Nat} (ha : a<d+1)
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

/-- Multiplicity-aware distribution of `[1,a,b,c,e,z]`. -/
def dGe4SevenEndpointDistribution (d : Nat) (u : DGe4EndpointQuintIndex d) :
    Fin (d+1) → Nat :=
  let x := sevenRanks u
  fun j => (if j.1=1 then 2 else 0)+(if j.1=x.1 then 1 else 0)+
    (if j.1=x.2.1 then 1 else 0)+(if j.1=x.2.2.1 then 1 else 0)+
    (if j.1=x.2.2.2.1 then 1 else 0)+(if j.1=x.2.2.2.2 then 1 else 0)

private def sevenM₂ (u : DGe4EndpointQuintIndex d) : Nat :=
  let x := sevenRanks u
  x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
    x.2.2.2.1*(x.2.2.2.1-1)+x.2.2.2.2*(x.2.2.2.2-1)

private def sevenP (u : DGe4EndpointQuintIndex d) : Nat :=
  let x := sevenRanks u
  1+2*(x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2)+
  x.1*x.2.1+x.1*x.2.2.1+x.1*x.2.2.2.1+x.1*x.2.2.2.2+
  x.2.1*x.2.2.1+x.2.1*x.2.2.2.1+x.2.1*x.2.2.2.2+
  x.2.2.1*x.2.2.2.1+x.2.2.1*x.2.2.2.2+x.2.2.2.1*x.2.2.2.2

/-- Exact mass and the two rank moments. -/
theorem moments_dGe4SevenEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuintIndex d) :
    (∑ j, dGe4SevenEndpointDistribution d u j)=7 ∧
    dGe4RankFirstMoment d (dGe4SevenEndpointDistribution d u)=
      2+(sevenRanks u).1+(sevenRanks u).2.1+(sevenRanks u).2.2.1+
        (sevenRanks u).2.2.2.1+(sevenRanks u).2.2.2.2 ∧
    dGe4RankSecondFallingMoment d (dGe4SevenEndpointDistribution d u)=sevenM₂ u := by
  classical
  let x := sevenRanks u
  have hx := sevenRanks_spec u
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2.1 ∧
    x.2.2.2.1≤x.2.2.2.2 ∧ x.2.2.2.2≤d at hx
  unfold dGe4SevenEndpointDistribution dGe4RankFirstMoment
    dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  constructor
  · rw [seven_sum_ite_val_eq (by omega : 1<d+1),
      seven_sum_ite_val_eq (by omega : x.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.2<d+1)]
  constructor
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [seven_sum_ite_val_eq (by omega : 1<d+1),
      seven_sum_ite_val_eq (by omega : x.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.2<d+1)]
    change 2*1+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2 =
      2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2
    omega
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [seven_sum_ite_val_eq (by omega : 1<d+1),
      seven_sum_ite_val_eq (by omega : x.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.1<d+1),
      seven_sum_ite_val_eq (by omega : x.2.2.2.2<d+1)]
    simp [sevenM₂, x]

/-- Ordered different-block moment. -/
theorem differentMoment_dGe4SevenEndpointDistribution {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuintIndex d) :
    dGe4RankDifferentMoment d (dGe4SevenEndpointDistribution d u)=2*sevenP u := by
  let x := sevenRanks u
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4SevenEndpointDistribution hd u).2.1,
    (moments_dGe4SevenEndpointDistribution hd u).2.2]
  have h1 : x.1*(x.1-1)+x.1=x.1*x.1 := by cases x.1 <;> simp [Nat.succ_mul] <;> ring
  have h2 : x.2.1*(x.2.1-1)+x.2.1=x.2.1*x.2.1 := by cases x.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h3 : x.2.2.1*(x.2.2.1-1)+x.2.2.1=x.2.2.1*x.2.2.1 := by cases x.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h4 : x.2.2.2.1*(x.2.2.2.1-1)+x.2.2.2.1=x.2.2.2.1*x.2.2.2.1 := by cases x.2.2.2.1 <;> simp [Nat.succ_mul] <;> ring
  have h5 : x.2.2.2.2*(x.2.2.2.2-1)+x.2.2.2.2=x.2.2.2.2*x.2.2.2.2 := by cases x.2.2.2.2 <;> simp [Nat.succ_mul] <;> ring
  change (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2)*
      (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2) -
      (sevenM₂ u+(2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2)) = 2*sevenP u
  have hle : sevenM₂ u+(2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2) ≤
      (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2)*
        (2+x.1+x.2.1+x.2.2.1+x.2.2.2.1+x.2.2.2.2) := by
    simp only [sevenM₂, x]
    nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  simp only [sevenM₂, sevenP, x]
  nlinarith

/-- Authoritative seven-rank criterion: `5 d M₂ ≠ 2(d-1)P`. -/
theorem sevenEndpoint_nondegenerate_iff {d : Nat} (hd : 1≤d)
    (u : DGe4EndpointQuintIndex d) :
    DGe4RankMomentNondegenerate d 7 (dGe4SevenEndpointDistribution d u) ↔
      6*d*sevenM₂ u ≠ 2*(d-1)*sevenP u := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4SevenEndpointDistribution hd u).2.2,
    differentMoment_dGe4SevenEndpointDistribution hd u]
  change sevenM₂ u*(7*6*d^2) ≠ (2*sevenP u)*(7*d*(d-1)) ↔ _
  constructor
  · intro h hs
    apply h
    calc
      _ = (7*d)*(6*d*sevenM₂ u) := by ring
      _ = (7*d)*(2*(d-1)*sevenP u) := by rw [hs]
      _ = _ := by ring
  · intro h hb
    apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<7*d)
    calc
      (7*d)*(6*d*sevenM₂ u) = _ := by ring
      _ = _ := hb
      _ = (7*d)*(2*(d-1)*sevenP u) := by ring

private theorem pairwise_five {a b c e z : Nat}
    (hab:a≤b) (hbc:b≤c) (hce:c≤e) (hez:e≤z) :
    List.Pairwise (·≤·) [a,b,c,e,z] := by simp; omega

/-- Distribution equality recovers the sorted multiplicity-aware index. -/
theorem dGe4SevenEndpointDistribution_injective {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4SevenEndpointDistribution d) := by
  intro u v huv
  let x := sevenRanks u
  let y := sevenRanks v
  have hx := sevenRanks_spec u
  have hy := sevenRanks_spec v
  change x.1≤x.2.1 ∧ x.2.1≤x.2.2.1 ∧ x.2.2.1≤x.2.2.2.1 ∧
    x.2.2.2.1≤x.2.2.2.2 ∧ x.2.2.2.2≤d at hx
  change y.1≤y.2.1 ∧ y.2.1≤y.2.2.1 ∧ y.2.2.1≤y.2.2.2.1 ∧
    y.2.2.2.1≤y.2.2.2.2 ∧ y.2.2.2.2≤d at hy
  have hm : x.1 ::ₘ x.2.1 ::ₘ x.2.2.1 ::ₘ x.2.2.2.1 ::ₘ x.2.2.2.2 ::ₘ 0 =
      y.1 ::ₘ y.2.1 ::ₘ y.2.2.1 ::ₘ y.2.2.2.1 ::ₘ y.2.2.2.2 ::ₘ 0 := by
    ext a
    simp only [Multiset.count_cons, Multiset.count_zero, if_true]
    by_cases ha : a≤d
    · have h := congrFun huv (⟨a,by omega⟩ : Fin (d+1))
      change (if a=1 then 2 else 0)+(if a=x.1 then 1 else 0)+
          (if a=x.2.1 then 1 else 0)+(if a=x.2.2.1 then 1 else 0)+
          (if a=x.2.2.2.1 then 1 else 0)+(if a=x.2.2.2.2 then 1 else 0) =
        (if a=1 then 2 else 0)+(if a=y.1 then 1 else 0)+
          (if a=y.2.1 then 1 else 0)+(if a=y.2.2.1 then 1 else 0)+
          (if a=y.2.2.2.1 then 1 else 0)+(if a=y.2.2.2.2 then 1 else 0) at h
      omega
    · have hx1 : a≠x.1 := by omega
      have hx2 : a≠x.2.1 := by omega
      have hx3 : a≠x.2.2.1 := by omega
      have hx4 : a≠x.2.2.2.1 := by omega
      have hx5 : a≠x.2.2.2.2 := by omega
      have hy1 : a≠y.1 := by omega
      have hy2 : a≠y.2.1 := by omega
      have hy3 : a≠y.2.2.1 := by omega
      have hy4 : a≠y.2.2.2.1 := by omega
      have hy5 : a≠y.2.2.2.2 := by omega
      simp [hx1,hx2,hx3,hx4,hx5,hy1,hy2,hy3,hy4,hy5]
  have hp : [x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2].Perm
      [y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2] := Multiset.coe_eq_coe.mp hm
  have heq := List.Perm.eq_of_pairwise
    (le := (·≤·)) (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (pairwise_five hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1)
    (pairwise_five hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1) hp
  simp only [List.cons.injEq, and_true] at heq
  apply sevenRanks_injective
  change x=y
  exact Prod.ext heq.1
    (Prod.ext heq.2.1
      (Prod.ext heq.2.2.1 (Prod.ext heq.2.2.2.1 heq.2.2.2.2)))

/-- Actual profile index for seven blocks. -/
noncomputable def dGe4SevenEndpointProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=7) (d : Nat) (u : DGe4EndpointQuintIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4SevenEndpointDistribution d u j, by
    simp only [dGe4SevenEndpointDistribution]
    split <;> split <;> split <;> split <;> split <;> split <;> omega⟩

theorem dGe4SevenEndpointProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=7) {d : Nat} (hd : 1≤d) :
    Function.Injective (dGe4SevenEndpointProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4SevenEndpointDistribution_injective hd
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- Every encoded distribution is realized by an actual row. -/
theorem indexedDGe4Profile_sevenEndpoint_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hd4 : 4≤d) (u : DGe4EndpointQuintIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4SevenEndpointProfileIndex G himp hs d u)).Nonempty := by
  let m := dGe4SevenEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4SevenEndpointDistribution (by omega) u).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- The rank-one anchor makes every row nonconstant and moved. -/
theorem indexedDGe4Profile_sevenEndpoint_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hd4 : 4≤d) (u : DGe4EndpointQuintIndex d) :
    ∀ y ∈ indexedDGe4Profile G himp d
      (dGe4SevenEndpointProfileIndex G himp hs d u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  let k : Fin (d+1) := ⟨1,by omega⟩
  have hk : 0<dGe4SevenEndpointDistribution d u k := by
    simp only [dGe4SevenEndpointDistribution]; dsimp [k]; simp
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

/-- Every good seven-rank profile recognizes the minimal block system. -/
theorem indexedDGe4Profile_sevenEndpoint_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hd4 : 4≤d) (u : DGe4EndpointQuintIndex d)
    (hu : 6*d*sevenM₂ u ≠ 2*(d-1)*sevenP u) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4SevenEndpointProfileIndex G himp hs d u)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4SevenEndpointDistribution d u
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4SevenEndpointDistribution (by omega) u).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  exact (sevenEndpoint_nondegenerate_iff (by omega) u).2 hu

/-! Bad profiles are charged to their fixed first-four-rank prefix. -/

/-- For fixed first four free ranks, the bad equation has at most one last root. -/
theorem sevenEndpoint_bad_last_unique
    {d a b c e z₁ z₂ : Nat} (hd : 1<d)
    (hab : a≤b) (hbc : b≤c) (hce : c≤e)
    (hez₁ : e≤z₁) (hez₂ : e≤z₂)
    (h₁ : 6*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z₁*(z₁-1)) =
      2*(d-1)*(1+2*(a+b+c+e+z₁)+a*b+a*c+a*e+b*c+b*e+c*e+
        z₁*(a+b+c+e)))
    (h₂ : 6*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+z₂*(z₂-1)) =
      2*(d-1)*(1+2*(a+b+c+e+z₂)+a*b+a*c+a*e+b*c+b*e+c*e+
        z₂*(a+b+c+e))) : z₁=z₂ := by
  have lt_false : ∀ {p q : Nat}, e≤p → e≤q →
      6*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+p*(p-1)) =
        2*(d-1)*(1+2*(a+b+c+e+p)+a*b+a*c+a*e+b*c+b*e+c*e+
          p*(a+b+c+e)) →
      6*d*(a*(a-1)+b*(b-1)+c*(c-1)+e*(e-1)+q*(q-1)) =
        2*(d-1)*(1+2*(a+b+c+e+q)+a*b+a*c+a*e+b*c+b*e+c*e+
          q*(a+b+c+e)) → p<q → False := by
    intro p q hep heq hp hq hpq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hpq
    by_cases hz : p=0
    · subst p
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      have he : e=0 := by omega
      subst a; subst b; subst c; subst e
      norm_num at hp
      omega
    · obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hp hq
      have hs : 2+a+b+c+e ≤ 2+4*(T+1) := by omega
      have hdiff : (6*d*(2*(T+1)+k))*(k+1) =
          (2*(d-1)*(2+a+b+c+e))*(k+1) := by
        linear_combination hq - hp
      have hcanc : 6*d*(2*(T+1)+k)=2*(d-1)*(2+a+b+c+e) :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) hdiff
      have hR : 2*(d-1)*(2+a+b+c+e) ≤
          2*(d-1)*(2+4*(T+1)) :=
        Nat.mul_le_mul_left (2*(d-1)) hs
      have hM : 2*(d-1)*(2+4*(T+1)) < 12*d*(T+1) := by
        calc
          _ = 4*(d-1)*(1+2*(T+1)) := by ring
          _ = (d-1)*(4*(1+2*(T+1))) := by ring
          _ < d*(4*(1+2*(T+1))) :=
            (Nat.mul_lt_mul_right (by positivity : 0<4*(1+2*(T+1)))).2 (by omega)
          _ = 4*d*(1+2*(T+1)) := by ring
          _ ≤ 12*d*(T+1) := by nlinarith
      have hL : 12*d*(T+1) ≤ 6*d*(2*(T+1)+k) := by nlinarith
      omega
  have hng : ¬z₁<z₂ := lt_false hez₁ hez₂ h₁ h₂
  have hnl : ¬z₂<z₁ := lt_false hez₂ hez₁ h₂ h₁
  omega

private def sevenEndpointBadPrefix (u : DGe4EndpointQuintIndex d) :
    DGe4EndpointQuadIndex d := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩

private theorem sevenEndpoint_bad_prefix_injective {d : Nat} (hd : 1<d)
    {u v : DGe4EndpointQuintIndex d}
    (hu : 6*d*sevenM₂ u = 2*(d-1)*sevenP u)
    (hv : 6*d*sevenM₂ v = 2*(d-1)*sevenP v)
    (hp : sevenEndpointBadPrefix u=sevenEndpointBadPrefix v) : u=v := by
  rcases u with ⟨a,b,c,e,z⟩
  rcases v with ⟨a',b',c',e',z'⟩
  simp only [sevenEndpointBadPrefix, Sigma.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩
  have hzval := sevenEndpoint_bad_last_unique hd
    (sevenRanks_spec ⟨a,b,c,e,z⟩).1
    (sevenRanks_spec ⟨a,b,c,e,z⟩).2.1
    (sevenRanks_spec ⟨a,b,c,e,z⟩).2.2.1
    (sevenRanks_spec ⟨a,b,c,e,z⟩).2.2.2.1
    (sevenRanks_spec ⟨a,b,c,e,z'⟩).2.2.2.1
    (by
      convert hu using 1 <;> simp only [sevenM₂,sevenP,sevenRanks] <;> ring)
    (by
      convert hv using 1 <;> simp only [sevenM₂,sevenP,sevenRanks] <;> ring)
  have hz : z=z' := Fin.ext (by simp only [sevenRanks] at hzval; omega)
  subst z'
  rfl

/-- Full bank minus the bad-prefix bank contains an omitted good profile. -/
theorem exists_good_sevenEndpointProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=7) {d : Nat} (hd : 1<d)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hcard : S.card + Fintype.card (DGe4EndpointQuadIndex d) <
      Fintype.card (DGe4EndpointQuintIndex d)) :
    ∃ u : DGe4EndpointQuintIndex d,
      dGe4SevenEndpointProfileIndex G himp hs d u ∉ S ∧
      6*d*sevenM₂ u ≠ 2*(d-1)*sevenP u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4EndpointQuintIndex d → S ⊕ DGe4EndpointQuadIndex d := fun u =>
    if hu : 6*d*sevenM₂ u ≠ 2*(d-1)*sevenP u then
      Sum.inl ⟨dGe4SevenEndpointProfileIndex G himp hs d u,by
        by_contra hm; exact hu (h u hm)⟩
    else Sum.inr (sevenEndpointBadPrefix u)
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4SevenEndpointProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · exact sevenEndpoint_bad_prefix_injective hd (by omega) (by omega)
        (Sum.inr.inj huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  omega

/-- Recovery, omission and identity insertion for all four low degrees. -/
theorem exists_selected_channels_and_sevenEndpointLow_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hdlow : d=4 ∨ d=5 ∨ d=6 ∨ d=7)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤14*d-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4EndpointQuintIndex d,
        dGe4SevenEndpointProfileIndex G himp hs d u ∉ S ∧
        let v := dGe4SevenEndpointProfileIndex G himp hs d u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by rcases hdlow with rfl|rfl|rfl|rfl <;> omega) base hexact
  have hS' : S.card≤14*d-3 := by rw [hs] at hS; omega
  have hcard : S.card + Fintype.card (DGe4EndpointQuadIndex d) <
      Fintype.card (DGe4EndpointQuintIndex d) := by
    rcases hdlow with rfl|rfl|rfl|rfl <;> simp_all <;> omega
  obtain ⟨u,huS,huGood⟩ := exists_good_sevenEndpointProfileIndex_not_mem
    G himp hs (by rcases hdlow with rfl|rfl|rfl|rfl <;> omega) S hcard
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS',hrecover,u,huS,?_,?_,
    indexedDGe4Profile_sevenEndpoint_nonempty G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl|rfl <;> omega) u,
    indexedDGe4Profile_sevenEndpoint_every_row_moved G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl|rfl <;> omega) u,
    indexedDGe4Profile_sevenEndpoint_stabilizer_le G himp hd hs
      (by rcases hdlow with rfl|rfl|rfl|rfl <;> omega) u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for seven blocks in degrees four through seven. -/
theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hdlow : d=4 ∨ d=5 ∨ d=6 ∨ d=7)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_sevenEndpointLow_identityInsertion
      HB G himp hd hs hdlow base hexact hfpf
  let v := dGe4SevenEndpointProfileIndex G himp hs d u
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

/-- Representable actual NoNo terminal for the low seven-block range. -/
theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=7)
    (hdlow : d=4 ∨ d=5 ∨ d=6 ∨ d=7) (_hne : G≠⊥)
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
    exact imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
      HB G himp hd hs hdlow base hexact hfpf
  · exact hNoNo

/-- Degree-specific exact-FPF terminals. -/
theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_d4
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=4)
    (hs : blockCount G himp=7) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inl rfl) base hexact hfpf

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_d5
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=5)
    (hs : blockCount G himp=7) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr (Or.inl rfl)) base hexact hfpf

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_d6
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=6)
    (hs : blockCount G himp=7) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr (Or.inr (Or.inl rfl))) base hexact hfpf

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_d7
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=7)
    (hs : blockCount G himp=7) (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_of_exact_fpf_base_low
    HB G himp hd hs (Or.inr (Or.inr (Or.inr rfl))) base hexact hfpf

/-- Degree-specific representable terminals. -/
theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_d4
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=4)
    (hs : blockCount G himp=7) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low HB G himp hd hs (Or.inl rfl) hne hrep

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_d5
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=5)
    (hs : blockCount G himp=7) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low HB G himp hd hs (Or.inr (Or.inl rfl)) hne hrep

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_d6
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=6)
    (hs : blockCount G himp=7) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low HB G himp hd hs
    (Or.inr (Or.inr (Or.inl rfl))) hne hrep

theorem imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_d7
    (HB : HelfgottBabaiSymmetricChainBound) (G : Subgroup (Equiv.Perm (Fin n)))
    (himp : ImprimitiveOn G) (hd : (minimalBlock G himp).ncard=7)
    (hs : blockCount G himp=7) (hne : G≠⊥) (hrep : Representable G) :
    NoNoRepresentable G :=
  imprimitive_dGe4_sevenBlocks_endpoint_noNo_HB_low HB G himp hd hs
    (Or.inr (Or.inr (Or.inr rfl))) hne hrep

end BooleanQ2.DanusTransitive
