import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4FourBlockEndpointFreeSharp

set_option maxRecDepth 10000

/-! # Four-rank interior multisets

Unlike the separated-rank boxes, this bank permits repeated ranks.  The first
three ranks are encoded by successive nonnegative gaps below five, and an
arbitrary fourth rank follows at or above the third.  The exact moment equation
is strictly increasing in that last rank, so at most one member over each
triple is bad.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Successive gaps encoding every nondecreasing triple in `{1,2,3,4}`. -/
def DGe4LowTripleIndex :=
  Σ a : Fin 4, Σ b : Fin (4 - a.1), Fin (4 - a.1 - b.1)

deriving instance Fintype for DGe4LowTripleIndex

@[simp] theorem card_DGe4LowTripleIndex :
    Fintype.card DGe4LowTripleIndex = 20 := by
  simp [DGe4LowTripleIndex, Fintype.card_sigma, Fin.sum_univ_succ]

/-- Recover the three ranks from their successive gaps. -/
def dGe4LowTriple (u : DGe4LowTripleIndex) : Nat × Nat × Nat :=
  (u.1.1 + 1, u.1.1 + u.2.1.1 + 1, u.1.1 + u.2.1.1 + u.2.2.1 + 1)

private theorem dGe4LowTriple_spec (u : DGe4LowTripleIndex) :
    0 < (dGe4LowTriple u).1 ∧
    (dGe4LowTriple u).1 ≤ (dGe4LowTriple u).2.1 ∧
    (dGe4LowTriple u).2.1 ≤ (dGe4LowTriple u).2.2 ∧
    (dGe4LowTriple u).2.2 ≤ 4 := by
  rcases u with ⟨a, b, c⟩
  simp only [dGe4LowTriple]
  omega

private theorem dGe4LowTriple_injective : Function.Injective dGe4LowTriple := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have haVal := congrArg (fun x => x.1) h
  simp only [dGe4LowTriple] at haVal
  have ha : a = a' := Fin.ext (by omega)
  subst a'
  have hbVal := congrArg (fun x => x.2.1) h
  simp only [dGe4LowTriple] at hbVal
  have hb : b = b' := Fin.ext (by omega)
  subst b'
  have hcVal := congrArg (fun x => x.2.2) h
  simp only [dGe4LowTriple] at hcVal
  have hc : c = c' := Fin.ext (by omega)
  subst c'
  rfl

/-- A low triple and an arbitrary fourth rank from its maximum through `d-1`. -/
def DGe4FourMultisetIndex (d : Nat) :=
  Σ u : DGe4LowTripleIndex, Fin (d - (dGe4LowTriple u).2.2)

noncomputable instance (d : Nat) : Fintype (DGe4FourMultisetIndex d) :=
  inferInstanceAs
    (Fintype (Σ u : DGe4LowTripleIndex, Fin (d - (dGe4LowTriple u).2.2)))

private def dGe4FourthCount (d : Nat) (u : DGe4LowTripleIndex) : Nat :=
  d - (dGe4LowTriple u).2.2

private def dGe4NestedFourthCount (d : Nat) (a : Fin 4) (b : Fin (4 - a.1))
    (c : Fin (4 - a.1 - b.1)) : Nat :=
  d - (a.1 + b.1 + c.1 + 1)

private theorem sigma_fin_ext {α : Type} {f : α → Nat} {u v : Σ a, Fin (f a)}
    (hfst : u.1 = v.1) (hval : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  dsimp at hfst hval
  subst v
  have h : hu = hv := Fin.ext hval
  subst hv
  rfl

private theorem pairwise_four_of_le {a b c e : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (hce : c ≤ e) : List.Pairwise (· ≤ ·) [a,b,c,e] := by
  simp
  omega

@[simp] theorem card_DGe4FourMultisetIndex {d : Nat} (hd : 4 ≤ d) :
    Fintype.card (DGe4FourMultisetIndex d) = 20*d-65 := by
  classical
  simp only [DGe4FourMultisetIndex, Fintype.card_sigma, Fintype.card_fin]
  change (∑ u, dGe4FourthCount d u) = 20 * d - 65
  rw [show (∑ u, dGe4FourthCount d u) =
      ∑ a, ∑ b, ∑ c, dGe4NestedFourthCount d a b c by
      simp only [dGe4FourthCount, dGe4NestedFourthCount, DGe4LowTripleIndex,
        dGe4LowTriple, Fintype.sum_sigma]]
  simp [dGe4NestedFourthCount, Fin.sum_univ_succ]
  omega

private def dGe4FourMultisetRanks (u : DGe4FourMultisetIndex d) :
    Nat × Nat × Nat × Nat :=
  ((dGe4LowTriple u.1).1, (dGe4LowTriple u.1).2.1,
    (dGe4LowTriple u.1).2.2, (dGe4LowTriple u.1).2.2 + u.2.1)

private theorem dGe4FourMultisetRanks_spec {d : Nat} (hd : 5 ≤ d)
    (u : DGe4FourMultisetIndex d) :
    0 < (dGe4FourMultisetRanks u).1 ∧
    (dGe4FourMultisetRanks u).1 ≤ (dGe4FourMultisetRanks u).2.1 ∧
    (dGe4FourMultisetRanks u).2.1 ≤ (dGe4FourMultisetRanks u).2.2.1 ∧
    (dGe4FourMultisetRanks u).2.2.1 ≤ (dGe4FourMultisetRanks u).2.2.2 ∧
    (dGe4FourMultisetRanks u).2.2.2 < d := by
  have h := dGe4LowTriple_spec u.1
  have hv := u.2.2
  simp only [dGe4FourMultisetRanks]
  omega

/-- Four blocks counted with multiplicity at four (not necessarily distinct)
interior ranks. -/
def dGe4FourMultisetDistribution (d p q r t : Nat) : Fin (d+1) → Nat :=
  fun j => (if j.1=p then 1 else 0) + (if j.1=q then 1 else 0) +
    (if j.1=r then 1 else 0) + (if j.1=t then 1 else 0)

private theorem multiset_sum_ite_val_eq {d a : Nat} (ha : a < d+1)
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

/-- Exact mass and falling moments, valid also when ranks coincide. -/
theorem moments_dGe4FourMultisetDistribution
    {d p q r t : Nat} (hpd : p<d) (hqd : q<d) (hrd : r<d) (htd : t<d) :
    (∑ j, dGe4FourMultisetDistribution d p q r t j) = 4 ∧
    dGe4RankFirstMoment d (dGe4FourMultisetDistribution d p q r t) = p+q+r+t ∧
    dGe4RankSecondFallingMoment d (dGe4FourMultisetDistribution d p q r t) =
      p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1) := by
  classical
  unfold dGe4FourMultisetDistribution dGe4RankFirstMoment
    dGe4RankSecondFallingMoment
  simp_rw [Finset.sum_add_distrib]
  constructor
  · rw [multiset_sum_ite_val_eq (by omega : p<d+1),
      multiset_sum_ite_val_eq (by omega : q<d+1),
      multiset_sum_ite_val_eq (by omega : r<d+1),
      multiset_sum_ite_val_eq (by omega : t<d+1)]
  constructor
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [multiset_sum_ite_val_eq (by omega : p<d+1),
      multiset_sum_ite_val_eq (by omega : q<d+1),
      multiset_sum_ite_val_eq (by omega : r<d+1),
      multiset_sum_ite_val_eq (by omega : t<d+1)]
  · simp_rw [add_mul, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_add_distrib]
    rw [multiset_sum_ite_val_eq (by omega : p<d+1),
      multiset_sum_ite_val_eq (by omega : q<d+1),
      multiset_sum_ite_val_eq (by omega : r<d+1),
      multiset_sum_ite_val_eq (by omega : t<d+1)]

/-- Exact ordered different-block moment, including repeated-rank blocks. -/
theorem differentMoment_dGe4FourMultisetDistribution
    {d p q r t : Nat} (hpd : p<d) (hqd : q<d) (hrd : r<d) (htd : t<d) :
    dGe4RankDifferentMoment d (dGe4FourMultisetDistribution d p q r t) =
      2*(p*q+p*r+p*t+q*r+q*t+r*t) := by
  unfold dGe4RankDifferentMoment
  rw [(moments_dGe4FourMultisetDistribution hpd hqd hrd htd).2.1,
    (moments_dGe4FourMultisetDistribution hpd hqd hrd htd).2.2]
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q*(q-1)+q=q*q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hr : r*(r-1)+r=r*r := by cases r <;> simp [Nat.succ_mul] <;> ring
  have ht : t*(t-1)+t=t*t := by cases t <;> simp [Nat.succ_mul] <;> ring
  have hle : p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1)+(p+q+r+t) ≤
      (p+q+r+t)*(p+q+r+t) := by nlinarith
  apply (Nat.sub_eq_iff_eq_add hle).2
  nlinarith

/-- The authoritative moment predicate is exactly the advertised arithmetic
criterion for an interior four-rank multiset. -/
theorem fourMultiset_nondegenerate_iff
    {d p q r t : Nat} (hd : 0<d) (hpd : p<d) (hqd : q<d) (hrd : r<d) (htd : t<d) :
    DGe4RankMomentNondegenerate d 4 (dGe4FourMultisetDistribution d p q r t) ↔
      3*d*(p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1)) ≠
        2*(d-1)*(p*q+p*r+p*t+q*r+q*t+r*t) := by
  rw [DGe4RankMomentNondegenerate,
    (moments_dGe4FourMultisetDistribution hpd hqd hrd htd).2.2,
    differentMoment_dGe4FourMultisetDistribution hpd hqd hrd htd]
  constructor
  · intro h hsmall
    apply h
    calc
      _ = (4*d) * (3*d*(p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1))) := by ring
      _ = (4*d) * (2*(d-1)*(p*q+p*r+p*t+q*r+q*t+r*t)) := by rw [hsmall]
      _ = _ := by ring
  · intro h hbig
    apply h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*d)
    calc
      (4*d) * (3*d*(p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1))) = _ := by ring
      _ = _ := hbig
      _ = (4*d) * (2*(d-1)*(p*q+p*r+p*t+q*r+q*t+r*t)) := by ring

/-- For a fixed nondecreasing first triple, the exact bad equation has at most
one solution in the fourth rank once that rank is at least the third. -/
theorem fourMultiset_bad_last_unique
    {d p q r t₁ t₂ : Nat} (hd : 0<d) (hp : 0<p) (hpq : p≤q) (hqr : q≤r)
    (hrt₁ : r≤t₁) (hrt₂ : r≤t₂)
    (h₁ : 3*d*(p*(p-1)+q*(q-1)+r*(r-1)+t₁*(t₁-1)) =
      2*(d-1)*(p*q+p*r+p*t₁+q*r+q*t₁+r*t₁))
    (h₂ : 3*d*(p*(p-1)+q*(q-1)+r*(r-1)+t₂*(t₂-1)) =
      2*(d-1)*(p*q+p*r+p*t₂+q*r+q*t₂+r*t₂)) : t₁=t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₁≠0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h₁ h₂
    have hs : p+q+r ≤ 3*(T+1) := by omega
    have heq : (3*d*(2*(T+1)+k))*(k+1) =
        (2*(d-1)*(p+q+r))*(k+1) := by
      linear_combination h₂ - h₁
    have hc : 3*d*(2*(T+1)+k) = 2*(d-1)*(p+q+r) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) heq
    have hR : 2*(d-1)*(p+q+r) ≤ 6*(d-1)*(T+1) := by
      convert Nat.mul_le_mul_left (2*(d-1)) hs using 1 <;> ring
    have hM : 6*(d-1)*(T+1) < 6*d*(T+1) := by
      have := (Nat.mul_lt_mul_right (by positivity : 0<6*(T+1))).2
        (by omega : d-1<d)
      nlinarith
    have hL : 6*d*(T+1) ≤ 3*d*(2*(T+1)+k) := by nlinarith
    omega
  · obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂≠0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h₁ h₂
    have hs : p+q+r ≤ 3*(T+1) := by omega
    have heq : (3*d*(2*(T+1)+k))*(k+1) =
        (2*(d-1)*(p+q+r))*(k+1) := by
      linear_combination h₁ - h₂
    have hc : 3*d*(2*(T+1)+k) = 2*(d-1)*(p+q+r) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0<k+1) heq
    have hR : 2*(d-1)*(p+q+r) ≤ 6*(d-1)*(T+1) := by
      convert Nat.mul_le_mul_left (2*(d-1)) hs using 1 <;> ring
    have hM : 6*(d-1)*(T+1) < 6*d*(T+1) := by
      have := (Nat.mul_lt_mul_right (by positivity : 0<6*(T+1))).2
        (by omega : d-1<d)
      nlinarith
    have hL : 6*d*(T+1) ≤ 3*d*(2*(T+1)+k) := by nlinarith
    omega

/-- The multiset bank distribution. -/
def dGe4FourMultisetBankDistribution (d : Nat) (u : DGe4FourMultisetIndex d) :
    Fin (d+1) → Nat :=
  let x := dGe4FourMultisetRanks u
  dGe4FourMultisetDistribution d x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem dGe4FourMultisetBankDistribution_injective {d : Nat} (hd : 5≤d) :
    Function.Injective (dGe4FourMultisetBankDistribution d) := by
  intro u v huv
  let xu := dGe4FourMultisetRanks u
  let xv := dGe4FourMultisetRanks v
  have hu := dGe4FourMultisetRanks_spec hd u
  have hv := dGe4FourMultisetRanks_spec hd v
  change 0 < xu.1 ∧ xu.1 ≤ xu.2.1 ∧ xu.2.1 ≤ xu.2.2.1 ∧
    xu.2.2.1 ≤ xu.2.2.2 ∧ xu.2.2.2 < d at hu
  change 0 < xv.1 ∧ xv.1 ≤ xv.2.1 ∧ xv.2.1 ≤ xv.2.2.1 ∧
    xv.2.2.1 ≤ xv.2.2.2 ∧ xv.2.2.2 < d at hv
  have hm : xu.1 ::ₘ xu.2.1 ::ₘ xu.2.2.1 ::ₘ xu.2.2.2 ::ₘ 0 =
      xv.1 ::ₘ xv.2.1 ::ₘ xv.2.2.1 ::ₘ xv.2.2.2 ::ₘ 0 := by
    ext a
    by_cases ha : a<d
    · have h := congrFun huv (⟨a,by omega⟩ : Fin (d+1))
      change (if a = xu.1 then 1 else 0) + (if a = xu.2.1 then 1 else 0) +
          (if a = xu.2.2.1 then 1 else 0) + (if a = xu.2.2.2 then 1 else 0) =
        (if a = xv.1 then 1 else 0) + (if a = xv.2.1 then 1 else 0) +
          (if a = xv.2.2.1 then 1 else 0) + (if a = xv.2.2.2 then 1 else 0) at h
      simp only [Multiset.count_cons, Multiset.count_zero, if_true]
      omega
    · have hu1 : a≠xu.1 := by omega
      have hu2 : a≠xu.2.1 := by omega
      have hu3 : a≠xu.2.2.1 := by omega
      have hu4 : a≠xu.2.2.2 := by omega
      have hv1 : a≠xv.1 := by omega
      have hv2 : a≠xv.2.1 := by omega
      have hv3 : a≠xv.2.2.1 := by omega
      have hv4 : a≠xv.2.2.2 := by omega
      simp [List.count_cons, hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  have hp : [xu.1,xu.2.1,xu.2.2.1,xu.2.2.2].Perm
      [xv.1,xv.2.1,xv.2.2.1,xv.2.2.2] := Multiset.coe_eq_coe.mp hm

  have heq : [xu.1,xu.2.1,xu.2.2.1,xu.2.2.2] =
      [xv.1,xv.2.1,xv.2.2.1,xv.2.2.2] := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    · exact pairwise_four_of_le hu.2.1 hu.2.2.1 hu.2.2.2.1
    · exact pairwise_four_of_le hv.2.1 hv.2.2.1 hv.2.2.2.1
    · exact hp
  have hx : xu=xv := by
    apply Prod.ext
    · exact (List.cons.inj heq).1
    · apply Prod.ext
      · exact (List.cons.inj (List.cons.inj heq).2).1
      · apply Prod.ext
        · exact (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
        · exact (List.cons.inj (List.cons.inj (List.cons.inj
            (List.cons.inj heq).2).2).2).1
  have hlow : dGe4LowTriple u.1=dGe4LowTriple v.1 := by
    apply Prod.ext
    · exact congrArg (fun x => x.1) hx
    · apply Prod.ext
      · exact congrArg (fun x => x.2.1) hx
      · exact congrArg (fun x => x.2.2.1) hx
  have huv1 : u.1=v.1 := dGe4LowTriple_injective hlow
  have hb : (dGe4LowTriple u.1).2.2 = (dGe4LowTriple v.1).2.2 :=
    congrArg (fun x => x.2.2) hlow
  have ht := congrArg (fun x => x.2.2.2) hx
  simp only [xu, xv, dGe4FourMultisetRanks] at ht
  apply sigma_fin_ext huv1
  omega

/-- Actual profile index associated to the multiset bank. -/
noncomputable def dGe4FourMultisetProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) (d : Nat) (u : DGe4FourMultisetIndex d) :
    DGe4ProfileIndex G himp d := fun j =>
  ⟨dGe4FourMultisetBankDistribution d u j, by
    simp only [dGe4FourMultisetBankDistribution, dGe4FourMultisetDistribution]
    split <;> split <;> split <;> split <;> omega⟩

private theorem dGe4FourMultisetProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) {d : Nat} (hd : 5≤d) :
    Function.Injective (dGe4FourMultisetProfileIndex G himp hs d) := by
  intro u v h
  apply dGe4FourMultisetBankDistribution_injective hd
  funext j
  exact congrArg Fin.val (congrFun h j)

private def dGe4FourMultisetGood (d : Nat) (u : DGe4FourMultisetIndex d) : Prop :=
  let x := dGe4FourMultisetRanks u
  3*d*(x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
      x.2.2.2*(x.2.2.2-1)) ≠
    2*(d-1)*(x.1*x.2.1+x.1*x.2.2.1+x.1*x.2.2.2+x.2.1*x.2.2.1+
      x.2.1*x.2.2.2+x.2.2.1*x.2.2.2)

/-! For `d=6` the preceding bank misses the multisets whose third rank is five.
The following fifteen-element triangular family supplies exactly those.  Its
uniform goodness is proved by divisibility, not case enumeration. -/

private def DGe4SixTopPairIndex :=
  Σ a : Fin 5, Fin (5 - a.1)

deriving instance Fintype for DGe4SixTopPairIndex

private def dGe4SixTopPair (u : DGe4SixTopPairIndex) : Nat × Nat :=
  (u.1.1 + 1, u.1.1 + u.2.1 + 1)

private theorem dGe4SixTopPair_spec (u : DGe4SixTopPairIndex) :
    0 < (dGe4SixTopPair u).1 ∧ (dGe4SixTopPair u).1 ≤ (dGe4SixTopPair u).2 ∧
    (dGe4SixTopPair u).2 ≤ 5 := by
  rcases u with ⟨a, b⟩
  simp only [dGe4SixTopPair]
  omega

private theorem dGe4SixTopPair_injective : Function.Injective dGe4SixTopPair := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have haVal := congrArg (fun x => x.1) h
  simp only [dGe4SixTopPair] at haVal
  have ha : a = a' := Fin.ext (by omega)
  subst a'
  have hbVal := congrArg (fun x => x.2) h
  simp only [dGe4SixTopPair] at hbVal
  have hb : b = b' := Fin.ext (by omega)
  subst b'
  rfl

@[simp] private theorem card_DGe4SixTopPairIndex :
    Fintype.card DGe4SixTopPairIndex = 15 := by
  simp [DGe4SixTopPairIndex, Fintype.card_sigma, Fin.sum_univ_succ]

/-- The full nondecreasing interior four-multisets at `d=6`: the 55 old
low-triple members and the 15 members ending in two rank-fives. -/
def DGe4FourMultisetSixIndex :=
  DGe4FourMultisetIndex 6 ⊕ DGe4SixTopPairIndex

noncomputable instance : Fintype DGe4FourMultisetSixIndex :=
  inferInstanceAs (Fintype (DGe4FourMultisetIndex 6 ⊕ DGe4SixTopPairIndex))

@[simp] theorem card_DGe4FourMultisetSixIndex :
    Fintype.card DGe4FourMultisetSixIndex = 70 := by
  simp [DGe4FourMultisetSixIndex, card_DGe4FourMultisetIndex (d:=6) (by omega)]

private def dGe4FourMultisetSixRanks (u : DGe4FourMultisetSixIndex) :
    Nat × Nat × Nat × Nat :=
  match u with
  | Sum.inl v => dGe4FourMultisetRanks v
  | Sum.inr v => ((dGe4SixTopPair v).1, (dGe4SixTopPair v).2, 5, 5)

private theorem dGe4FourMultisetSixRanks_spec (u : DGe4FourMultisetSixIndex) :
    0 < (dGe4FourMultisetSixRanks u).1 ∧
    (dGe4FourMultisetSixRanks u).1 ≤ (dGe4FourMultisetSixRanks u).2.1 ∧
    (dGe4FourMultisetSixRanks u).2.1 ≤ (dGe4FourMultisetSixRanks u).2.2.1 ∧
    (dGe4FourMultisetSixRanks u).2.2.1 ≤ (dGe4FourMultisetSixRanks u).2.2.2 ∧
    (dGe4FourMultisetSixRanks u).2.2.2 < 6 := by
  rcases u with u | u
  · exact dGe4FourMultisetRanks_spec (d:=6) (by omega) u
  · have h := dGe4SixTopPair_spec u
    simp only [dGe4FourMultisetSixRanks]
    omega

/-- Uniform arithmetic obstruction at `d=6`.  Writing `S` for the sum of the
four ranks and `Q` for their square-sum, the bad equation gives
`23 Q = S(5S+18)`.  Since `4 ≤ S ≤ 20`, primality of 23 rules this out. -/
theorem fourMultiset_good_d6 {p q r t : Nat}
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t)
    (hpd : p<6) (hqd : q<6) (hrd : r<6) (htd : t<6) :
    3*6*(p*(p-1)+q*(q-1)+r*(r-1)+t*(t-1)) ≠
      2*(6-1)*(p*q+p*r+p*t+q*r+q*t+r*t) := by
  intro hbad
  have hp' : p-1+1=p := by omega
  have hq' : q-1+1=q := by omega
  have hr' : r-1+1=r := by omega
  have ht' : t-1+1=t := by omega
  let S := p+q+r+t
  let Q := p*p+q*q+r*r+t*t
  have heq : 23*Q = S*(5*S+18) := by
    dsimp [S,Q]
    norm_num at hbad
    nlinarith
  have hdvd : 23 ∣ S*(5*S+18) := ⟨Q, by omega⟩
  rcases (by norm_num : Nat.Prime 23).dvd_mul.mp hdvd with hS | hT
  · obtain ⟨k,hk⟩ := hS
    dsimp [S] at hk
    omega
  · obtain ⟨k,hk⟩ := hT
    dsimp [S] at hk
    omega

private def dGe4FourMultisetSixBankDistribution (u : DGe4FourMultisetSixIndex) :
    Fin 7 → Nat :=
  let x := dGe4FourMultisetSixRanks u
  dGe4FourMultisetDistribution 6 x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem sorted_four_ranks_eq_of_distribution_eq
    {p q r t p' q' r' t' d : Nat}
    (h : dGe4FourMultisetDistribution d p q r t =
      dGe4FourMultisetDistribution d p' q' r' t')
    (hp : p≤q) (hq : q≤r) (hr : r≤t) (ht : t<d)
    (hp' : p'≤q') (hq' : q'≤r') (hr' : r'≤t') (ht' : t'<d) :
    (p,q,r,t)=(p',q',r',t') := by
  have hm : p ::ₘ q ::ₘ r ::ₘ t ::ₘ 0 = p' ::ₘ q' ::ₘ r' ::ₘ t' ::ₘ 0 := by
    ext a
    by_cases ha : a<d
    · have hx := congrFun h (⟨a,by omega⟩ : Fin (d+1))
      change (if a=p then 1 else 0)+(if a=q then 1 else 0)+
          (if a=r then 1 else 0)+(if a=t then 1 else 0) =
        (if a=p' then 1 else 0)+(if a=q' then 1 else 0)+
          (if a=r' then 1 else 0)+(if a=t' then 1 else 0) at hx
      simp only [Multiset.count_cons, Multiset.count_zero, if_true]
      omega
    · have hp0 : a≠p := by omega
      have hq0 : a≠q := by omega
      have hr0 : a≠r := by omega
      have ht0 : a≠t := by omega
      have hp0' : a≠p' := by omega
      have hq0' : a≠q' := by omega
      have hr0' : a≠r' := by omega
      have ht0' : a≠t' := by omega
      simp [List.count_cons, hp0, hq0, hr0, ht0, hp0', hq0', hr0', ht0']
  have hperm : [p,q,r,t].Perm [p',q',r',t'] := Multiset.coe_eq_coe.mp hm
  have heq : [p,q,r,t]=[p',q',r',t'] := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    · exact pairwise_four_of_le hp hq hr
    · exact pairwise_four_of_le hp' hq' hr'
    · exact hperm
  simp_all

private theorem dGe4FourMultisetSixBankDistribution_injective :
    Function.Injective dGe4FourMultisetSixBankDistribution := by
  intro u v huv
  let x := dGe4FourMultisetSixRanks u
  let y := dGe4FourMultisetSixRanks v
  have hx := dGe4FourMultisetSixRanks_spec u
  have hy := dGe4FourMultisetSixRanks_spec v
  have hxy : x=y := sorted_four_ranks_eq_of_distribution_eq huv
    hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
  rcases u with u | u <;> rcases v with v | v
  · change dGe4FourMultisetRanks u = dGe4FourMultisetRanks v at hxy
    have hlow : dGe4LowTriple u.1=dGe4LowTriple v.1 := by
      apply Prod.ext
      · exact congrArg (fun z => z.1) hxy
      · apply Prod.ext
        · exact congrArg (fun z => z.2.1) hxy
        · exact congrArg (fun z => z.2.2.1) hxy
    have huv1 := dGe4LowTriple_injective hlow
    apply congrArg Sum.inl
    apply sigma_fin_ext huv1
    have hb : (dGe4LowTriple u.1).2.2=(dGe4LowTriple v.1).2.2 :=
      congrArg (fun z => z.2.2) hlow
    have ht := congrArg (fun z => z.2.2.2) hxy
    simp only [dGe4FourMultisetRanks] at ht
    omega
  · change dGe4FourMultisetRanks u =
      ((dGe4SixTopPair v).1,(dGe4SixTopPair v).2,5,5) at hxy
    have hu := dGe4LowTriple_spec u.1
    have hc := congrArg (fun z => z.2.2.1) hxy
    simp only [dGe4FourMultisetRanks] at hc
    omega
  · change ((dGe4SixTopPair u).1,(dGe4SixTopPair u).2,5,5) =
      dGe4FourMultisetRanks v at hxy
    have hv := dGe4LowTriple_spec v.1
    have hc := congrArg (fun z => z.2.2.1) hxy
    simp only [dGe4FourMultisetRanks] at hc
    omega
  · apply congrArg Sum.inr
    apply dGe4SixTopPair_injective
    change ((dGe4SixTopPair u).1,(dGe4SixTopPair u).2,5,5) =
      ((dGe4SixTopPair v).1,(dGe4SixTopPair v).2,5,5) at hxy
    apply Prod.ext
    · exact congrArg (fun z => z.1) hxy
    · exact congrArg (fun z => z.2.1) hxy

noncomputable def dGe4FourMultisetSixProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) (u : DGe4FourMultisetSixIndex) :
    DGe4ProfileIndex G himp 6 := fun j =>
  ⟨dGe4FourMultisetSixBankDistribution u j, by
    simp only [dGe4FourMultisetSixBankDistribution, dGe4FourMultisetDistribution]
    split <;> split <;> split <;> split <;> omega⟩

private theorem dGe4FourMultisetSixProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) :
    Function.Injective (dGe4FourMultisetSixProfileIndex G himp hs) := by
  intro u v h
  apply dGe4FourMultisetSixBankDistribution_injective
  funext j
  exact congrArg Fin.val (congrFun h j)

/-- The full 70-element interior bank is uniformly good, so a set of budget
45 omits one profile. -/
theorem exists_good_fourMultisetSixProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4)
    (S : Finset (DGe4ProfileIndex G himp 6)) (hS : S.card≤45) :
    ∃ u : DGe4FourMultisetSixIndex,
      dGe4FourMultisetSixProfileIndex G himp hs u ∉ S := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4FourMultisetSixIndex → S := fun u =>
    ⟨dGe4FourMultisetSixProfileIndex G himp hs u, h u⟩
  have hf : Function.Injective f := fun u v huv =>
    dGe4FourMultisetSixProfileIndex_injective G himp hs
      (congrArg Subtype.val huv)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, card_DGe4FourMultisetSixIndex] at hc
  omega

private theorem multiset_bank_size_beats_budget {d : Nat} (hd : 7≤d) :
    8*d-3+20 < Fintype.card (DGe4FourMultisetIndex d) := by
  rw [card_DGe4FourMultisetIndex (by omega)]
  omega

/-- A budget-sized set omits a good multiset profile. -/
theorem exists_good_fourMultisetProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=4) (hd : 7≤d)
    (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ u : DGe4FourMultisetIndex d,
      dGe4FourMultisetProfileIndex G himp hs d u ∉ S ∧ dGe4FourMultisetGood d u := by
  classical
  by_contra h
  push_neg at h
  let f : DGe4FourMultisetIndex d → S ⊕ DGe4LowTripleIndex := fun u =>
    if hu : dGe4FourMultisetGood d u then
      Sum.inl ⟨dGe4FourMultisetProfileIndex G himp hs d u, by
        by_contra hmem
        exact (h u hmem) hu⟩
    else Sum.inr u.1
  have hf : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split at huv <;> split at huv
    · exact dGe4FourMultisetProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val (Sum.inl.inj huv))
    · contradiction
    · contradiction
    · have huv1 : u.1=v.1 := Sum.inr.inj huv
      have ht : (dGe4LowTriple u.1).2.2 + u.2.1 =
          (dGe4LowTriple v.1).2.2 + v.2.1 := by
        apply fourMultiset_bad_last_unique (d:=d)
          (p:=(dGe4LowTriple u.1).1) (q:=(dGe4LowTriple u.1).2.1)
          (r:=(dGe4LowTriple u.1).2.2)
          (t₁:=(dGe4LowTriple u.1).2.2 + u.2.1)
          (t₂:=(dGe4LowTriple v.1).2.2 + v.2.1) (by omega)
          (dGe4LowTriple_spec u.1).1 (dGe4LowTriple_spec u.1).2.1
          (dGe4LowTriple_spec u.1).2.2.1 <;>
          simp_all [dGe4FourMultisetGood, dGe4FourMultisetRanks]
      apply sigma_fin_ext huv1
      have hb : (dGe4LowTriple u.1).2.2 = (dGe4LowTriple v.1).2.2 := by
        rw [huv1]
      omega
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_coe, card_DGe4LowTripleIndex] at hc
  rw [hs] at hS
  have hb : S.card≤8*d-3 := by omega
  have := multiset_bank_size_beats_budget hd
  omega

/-- Every four-multiset profile is realized by an actual Boolean row. -/
theorem indexedDGe4Profile_fourMultiset_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (u : DGe4FourMultisetIndex d) :
    (indexedDGe4Profile G himp d
      (dGe4FourMultisetProfileIndex G himp hs d u)).Nonempty := by
  let m := dGe4FourMultisetBankDistribution d u
  let x := dGe4FourMultisetRanks u
  have hx := dGe4FourMultisetRanks_spec (by omega) u
  have hp : x.1<d := by dsimp [x]; omega
  have hq : x.2.1<d := by dsimp [x]; omega
  have hr : x.2.2.1<d := by dsimp [x]; omega
  have ht : x.2.2.2<d := by dsimp [x]; omega
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FourMultisetDistribution hp hq hr ht).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- Every row in a four-multiset profile is nonconstant, hence a nonidentity
 element of the transitive group moves it. -/
theorem indexedDGe4Profile_fourMultiset_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (u : DGe4FourMultisetIndex d) :
    ∀ y ∈ indexedDGe4Profile G himp d
      (dGe4FourMultisetProfileIndex G himp hs d u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  let r := (dGe4FourMultisetRanks u).1
  let k : Fin (d+1) := ⟨r, by
    have hx := dGe4FourMultisetRanks_spec (by omega) u
    dsimp [r]
    omega⟩
  have hx := dGe4FourMultisetRanks_spec (by omega) u
  have hk : 0 < dGe4FourMultisetBankDistribution d u k := by
    simp only [dGe4FourMultisetBankDistribution, dGe4FourMultisetDistribution]
    dsimp [k, r]
    simp
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock y C.1=k.1).card := by
    rw [hy k]
    exact hk
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard=d := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, y j=true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock y C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    dsimp [k, r] at hCrank
    omega
  have hzero : ∃ i∈C.1, y i=false := by
    by_contra h
    push_neg at h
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
    dsimp [k, r] at hCrank
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 y
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

/-- The exact good-moment equation recognizes the minimal block system from
 the actual four-multiset profile. -/
theorem indexedDGe4Profile_fourMultiset_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (u : DGe4FourMultisetIndex d)
    (hu : dGe4FourMultisetGood d u) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4FourMultisetProfileIndex G himp hs d u)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4FourMultisetBankDistribution d u
  let x := dGe4FourMultisetRanks u
  have hx := dGe4FourMultisetRanks_spec (by omega) u
  have hp : x.1<d := by dsimp [x]; omega
  have hq : x.2.1<d := by dsimp [x]; omega
  have hr : x.2.2.1<d := by dsimp [x]; omega
  have ht : x.2.2.2<d := by dsimp [x]; omega
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FourMultisetDistribution hp hq hr ht).1
  change relationStabilizer (DGe4RankDistributionProfile G himp d m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  have hgood :
      3*d*(x.1*(x.1-1)+x.2.1*(x.2.1-1)+x.2.2.1*(x.2.2.1-1)+
        x.2.2.2*(x.2.2.2-1)) ≠
      2*(d-1)*(x.1*x.2.1+x.1*x.2.2.1+x.1*x.2.2.2+x.2.1*x.2.2.1+
        x.2.1*x.2.2.2+x.2.2.1*x.2.2.2) := by
    simpa [dGe4FourMultisetGood, x] using hu
  have hnon := (fourMultiset_nondegenerate_iff (by omega) hp hq hr ht).2 hgood
  simpa [m, dGe4FourMultisetBankDistribution, x] using hnon

/-- Every full-bank `d=6` profile is realized by an actual Boolean row. -/
theorem indexedDGe4Profile_fourMultisetSix_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
    (u : DGe4FourMultisetSixIndex) :
    (indexedDGe4Profile G himp 6
      (dGe4FourMultisetSixProfileIndex G himp hs u)).Nonempty := by
  let m := dGe4FourMultisetSixBankDistribution u
  let x := dGe4FourMultisetSixRanks u
  have hx := dGe4FourMultisetSixRanks_spec u
  have hp : x.1<6 := by dsimp [x]; omega
  have hq : x.2.1<6 := by dsimp [x]; omega
  have hr : x.2.2.1<6 := by dsimp [x]; omega
  have ht : x.2.2.2<6 := by dsimp [x]; omega
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FourMultisetDistribution hp hq hr ht).1
  exact ⟨decodeDGe4RankDistribution G himp hd
    (dGe4StateOfDistribution G himp hd m hm),
    decodeDGe4RankDistribution_mem G himp hd _⟩

/-- Every row in a full-bank `d=6` profile is nonconstant and is moved by a
nonidentity element of the transitive group. -/
theorem indexedDGe4Profile_fourMultisetSix_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
    (u : DGe4FourMultisetSixIndex) :
    ∀ y ∈ indexedDGe4Profile G himp 6
      (dGe4FourMultisetSixProfileIndex G himp hs u),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ y.rightAct σ≠y := by
  classical
  intro y hy
  let r := (dGe4FourMultisetSixRanks u).1
  let k : Fin 7 := ⟨r, by
    have hx := dGe4FourMultisetSixRanks_spec u
    dsimp [r]
    omega⟩
  have hx := dGe4FourMultisetSixRanks_spec u
  have hk : 0 < dGe4FourMultisetSixBankDistribution u k := by
    simp only [dGe4FourMultisetSixBankDistribution, dGe4FourMultisetDistribution]
    dsimp [k, r]
    simp
  have hcount : 0 < (Finset.univ.filter fun C : MinimalBlockIndex G himp =>
      onesInBlock y C.1=k.1).card := by
    rw [hy k]
    exact hk
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hcount
  have hCrank := (Finset.mem_filter.mp hC).2
  have hCd : C.1.ncard=6 := minimalBlockIndex_ncard_eq_d G himp hd C
  have hone : ∃ j∈C.1, y j=true := by
    by_contra h
    push_neg at h
    have hz : onesInBlock y C.1=0 := by
      rw [onesInBlock, Set.ncard_eq_zero]
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => h j hj.1 hj.2
    dsimp [k, r] at hCrank
    omega
  have hzero : ∃ i∈C.1, y i=false := by
    by_contra h
    push_neg at h
    have hall : ∀ i∈C.1, y i=true := by
      intro i hi
      cases hyi : y i
      · exact False.elim (h i hi hyi)
      · rfl
    have hf : onesInBlock y C.1=6 := by
      unfold onesInBlock
      rw [show {i | i∈C.1 ∧ y i=true}=C.1 by
        ext i
        constructor
        · exact fun hi => hi.1
        · exact fun hi => ⟨hi,hall i hi⟩]
      exact hCd
    dsimp [k, r] at hCrank
    omega
  exact exists_mover_of_transitive_of_nonconstant G himp.1 y
    ⟨hzero.choose,hzero.choose_spec.2⟩ ⟨hone.choose,hone.choose_spec.2⟩

/-- The structural `d=6` divisibility obstruction makes every full-bank
profile recognize the minimal block system. -/
theorem indexedDGe4Profile_fourMultisetSix_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
    (u : DGe4FourMultisetSixIndex) :
    relationStabilizer (indexedDGe4Profile G himp 6
      (dGe4FourMultisetSixProfileIndex G himp hs u)) ≤
      blockSystemStabilizer G himp := by
  let m := dGe4FourMultisetSixBankDistribution u
  let x := dGe4FourMultisetSixRanks u
  have hx := dGe4FourMultisetSixRanks_spec u
  have hp : x.1<6 := by dsimp [x]; omega
  have hq : x.2.1<6 := by dsimp [x]; omega
  have hr : x.2.2.1<6 := by dsimp [x]; omega
  have ht : x.2.2.2<6 := by dsimp [x]; omega
  have hm : ∑ j, m j=blockCount G himp := by
    rw [hs]
    exact (moments_dGe4FourMultisetDistribution hp hq hr ht).1
  change relationStabilizer (DGe4RankDistributionProfile G himp 6 m) ≤ _
  apply relationStabilizer_DGe4RankDistributionProfile_le_of_moment
    G himp hd (by omega) m (dGe4StateOfDistribution G himp hd m hm)
  rw [hs]
  have hp0 : 0<x.1 := by dsimp [x]; exact hx.1
  have hq0 : 0<x.2.1 := by dsimp [x]; omega
  have hr0 : 0<x.2.2.1 := by dsimp [x]; omega
  have ht0 : 0<x.2.2.2 := by dsimp [x]; omega
  have hgood := fourMultiset_good_d6 hp0 hq0 hr0 ht0 hp hq hr ht
  have hnon := (fourMultiset_nondegenerate_iff (d:=6) (by omega)
    hp hq hr ht).2 hgood
  simpa [m, dGe4FourMultisetSixBankDistribution, x] using hnon

/-- Greedy channel recovery and identity insertion for the full `d=6` bank. -/
theorem exists_selected_channels_and_fourMultisetSix_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp 6),
      S.card≤45 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp 6 base v)) → τ∈G) ∧
      ∃ u : DGe4FourMultisetSixIndex,
        dGe4FourMultisetSixProfileIndex G himp hs u ∉ S ∧
        let v := dGe4FourMultisetSixProfileIndex G himp hs u
        let q := dGe4ProfileIdentityInsertion G himp 6 base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp 6 v) ∧
        (indexedDGe4Profile G himp 6 v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp 6 v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp 6 v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by omega) base hexact
  have hS45 : S.card≤45 := by rw [hs] at hS; omega
  obtain ⟨u,huS⟩ :=
    exists_good_fourMultisetSixProfileIndex_not_mem G himp hs S hS45
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS45,hrecover,u,huS,?_,?_,
    indexedDGe4Profile_fourMultisetSix_nonempty G himp hd hs u,
    indexedDGe4Profile_fourMultisetSix_every_row_moved G himp hd hs u,
    indexedDGe4Profile_fourMultisetSix_stabilizer_le G himp hd hs u⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Greedy channel recovery plus an omitted good multiset profile, wired to
 the corrected identity insertion. -/
theorem exists_selected_channels_and_fourMultiset_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ v∈S, τ∈Sym (dGe4ProfileChannel G himp d base v)) → τ∈G) ∧
      ∃ u : DGe4FourMultisetIndex d,
        dGe4FourMultisetProfileIndex G himp hs d u ∉ S ∧
        let v := dGe4FourMultisetProfileIndex G himp hs d u
        let q := dGe4ProfileIdentityInsertion G himp d base v
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d v) ∧
        (indexedDGe4Profile G himp d v).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d v,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d v)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hd (by omega) base hexact
  obtain ⟨u,huS,huGood⟩ :=
    exists_good_fourMultisetProfileIndex_not_mem G himp hs hd8 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,u,huS,?_,?_,
    indexedDGe4Profile_fourMultiset_nonempty G himp hd hs hd8 u,
    indexedDGe4Profile_fourMultiset_every_row_moved G himp hd hs hd8 u,
    indexedDGe4Profile_fourMultiset_stabilizer_le G himp hd hs hd8 u huGood⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for four blocks already at `d ≥ 8`. -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d8
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_fourMultiset_identityInsertion
      HB G himp hd hs hd8 base hexact hfpf
  let v := dGe4FourMultisetProfileIndex G himp hs d u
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

/-- Representable Q2 wrapper for the `s=4`, `d ≥ 8` multiset terminal. -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d8
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd8 : 7≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d8
      HB G himp hd hs hd8 base hexact hfpf
  · exact hNoNo

/-- Exact-FPF actual NoNo terminal for the full `d=6` multiset bank. -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d6
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
    (base : BoolSeq n→BoolSeq n) (hexact : Sym base=G)
    (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,u,huS,hqG,hfix,huNonempty,huMoved,huStab⟩ :=
    exists_selected_channels_and_fourMultisetSix_identityInsertion
      HB G himp hd hs base hexact hfpf
  let v := dGe4FourMultisetSixProfileIndex G himp hs u
  let q := dGe4ProfileIdentityInsertion G himp 6 base v
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp 6 v) := by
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
    have hxP : x∈indexedDGe4Profile G himp 6 v := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := huMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable Q2 wrapper for the `s=4`, `d=6` multiset terminal. -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d6
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=6) (hs : blockCount G himp=4)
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
    exact imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d6
      HB G himp hd hs base hexact hfpf
  · exact hNoNo

/-- Explicitly named `d≥7` exact-FPF terminal (the historical `_d8` theorem
now has the stronger hypothesis already). -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d7
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd7 : 7≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G :=
  imprimitive_dGe4_fourBlocks_fourMultiset_noNo_of_exact_fpf_base_d8
    HB G himp hd hs hd7 base hexact hfpf

/-- Representable Q2 wrapper for the `s=4`, `d≥7` multiset terminal. -/
theorem imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d7
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hd : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=4)
    (hd7 : 7≤d) (hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G :=
  imprimitive_dGe4_fourBlocks_fourMultiset_noNo_HB_d8
    HB G himp hd hs hd7 hne hrep

end BooleanQ2.DanusTransitive
