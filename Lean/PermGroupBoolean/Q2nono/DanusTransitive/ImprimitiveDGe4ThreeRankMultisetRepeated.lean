import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultiset

/-! # The repeated-rank bank for three blocks -/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- Increasing interior ranks: `a ≤ b` encode `(a+1,b+2)`. -/
def DGe4InteriorRankPair (d : Nat) := Σ b : Fin (d - 2), Fin (b.1 + 1)

noncomputable instance (d : Nat) : Fintype (DGe4InteriorRankPair d) :=
  inferInstanceAs (Fintype (Σ b : Fin (d - 2), Fin (b.1 + 1)))

/-- Diagonals and the two orientations of every increasing pair. -/
def DGe4RepeatedRankIndex (d : Nat) :=
  Fin (d - 1) ⊕ (Bool × DGe4InteriorRankPair d)

noncomputable instance (d : Nat) : Fintype (DGe4RepeatedRankIndex d) :=
  inferInstanceAs (Fintype (Fin (d - 1) ⊕ (Bool × DGe4InteriorRankPair d)))

def dGe4RepeatedRankToMultiset {d : Nat} (hd : 2 ≤ d)
    (t : DGe4RepeatedRankIndex d) : DGe4ThreeRankMultisetIndex d := by
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
  have hd2 : d - 2 + 2 = d := Nat.sub_add_cancel (by omega)
  rcases t with a | ⟨o, b, a⟩
  · have ha : a.1 + 1 < d + 1 := by omega
    refine {
      p := ⟨a.1 + 1, ha⟩
      q := ⟨a.1 + 1, ha⟩
      r := ⟨a.1 + 1, ha⟩
      p_pos := by simp
      p_le_q := le_rfl
      q_le_r := le_rfl
      r_lt := by change a.1 + 1 < d; omega
    }
  · have ha : a.1 + 1 < d + 1 := by
      have := a.isLt
      have := b.isLt
      omega
    have hb : b.1 + 2 < d + 1 := by omega
    cases o
    · refine {
        p := ⟨a.1 + 1, ha⟩
        q := ⟨a.1 + 1, ha⟩
        r := ⟨b.1 + 2, hb⟩
        p_pos := by simp
        p_le_q := le_rfl
        q_le_r := by change a.1 + 1 ≤ b.1 + 2; have := a.isLt; omega
        r_lt := by change b.1 + 2 < d; omega
      }
    · refine {
        p := ⟨a.1 + 1, ha⟩
        q := ⟨b.1 + 2, hb⟩
        r := ⟨b.1 + 2, hb⟩
        p_pos := by simp
        p_le_q := by change a.1 + 1 ≤ b.1 + 2; have := a.isLt; omega
        q_le_r := le_rfl
        r_lt := by change b.1 + 2 < d; omega
      }

theorem dGe4RepeatedRankToMultiset_injective {d : Nat} (hd : 2 ≤ d) :
    Function.Injective (dGe4RepeatedRankToMultiset hd) := by
  intro u v h
  rcases u with a | ⟨o,b,a⟩ <;> rcases v with c | ⟨o',e,c⟩
  · simp only [dGe4RepeatedRankToMultiset] at h
    exact congrArg Sum.inl (Fin.ext (by simpa using congrArg (fun t => t.p.1) h))
  · cases o' <;> simp only [dGe4RepeatedRankToMultiset] at h <;>
      have hp := congrArg (fun t => t.p.1) h <;>
      have hr := congrArg (fun t => t.r.1) h <;> simp at hp hr <;> omega
  · cases o <;> simp only [dGe4RepeatedRankToMultiset] at h <;>
      have hp := congrArg (fun t => t.p.1) h <;>
      have hr := congrArg (fun t => t.r.1) h <;> simp at hp hr <;> omega
  · cases o <;> cases o' <;> simp only [dGe4RepeatedRankToMultiset] at h
    all_goals
      have hp := congrArg (fun t => t.p.1) h
      have hq := congrArg (fun t => t.q.1) h
      have hr := congrArg (fun t => t.r.1) h
      simp at hp hq hr
    · have hb : b=e := Fin.ext (by omega); subst e
      have ha : a=c := Fin.ext (by omega); subst c; rfl
    · omega
    · omega
    · have hb : b=e := Fin.ext (by omega); subst e
      have ha : a=c := Fin.ext (by omega); subst c; rfl

private theorem twice_card_interiorRankPair (d : Nat) (hd : 2 ≤ d) :
    2 * Fintype.card (DGe4InteriorRankPair d) = (d-2)*(d-1) := by
  change 2 * Fintype.card (Σ b : Fin (d-2), Fin (b.1+1)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change 2 * (∑ b : Fin (d-2), (b.1+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => i+1) (d-2)]
  let n := d-2
  have hn1 : d-1=n+1 := by dsimp [n]; omega
  rw [hn1]
  change 2 * (∑ i ∈ Finset.range n, (i+1)) = n*(n+1)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

@[simp] theorem card_DGe4RepeatedRankIndex {d : Nat} (hd : 2 ≤ d) :
    Fintype.card (DGe4RepeatedRankIndex d) = (d-1)^2 := by
  simp only [DGe4RepeatedRankIndex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool]
  rw [twice_card_interiorRankPair d hd]
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
  simp
  ring

theorem dGe4RepeatedRank_diagonal_nondegenerate {d : Nat} (hd : 2 ≤ d)
    (a : Fin (d-1)) :
    let t := dGe4RepeatedRankToMultiset hd (Sum.inl a)
    d*(t.p.1*(t.p.1-1)+t.q.1*(t.q.1-1)+t.r.1*(t.r.1-1)) ≠
      (d-1)*(t.p.1*t.q.1+t.p.1*t.r.1+t.q.1*t.r.1) := by
  dsimp [dGe4RepeatedRankToMultiset]
  intro h
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
  simp at h ⊢
  have ha := a.isLt
  have hp : 0<a.1+1 := by omega
  have hlt : a.1+1<2+D := by omega
  have hcancel : (2+D)*((a.1+1)-1) = (1+D)*(a.1+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3*(a.1+1) by positivity)
    calc
      3*(a.1+1)*((2+D)*((a.1+1)-1)) =
          (2+D)*((a.1+1)*((a.1+1)-1)+(a.1+1)*((a.1+1)-1)+
            (a.1+1)*((a.1+1)-1)) := by ring
      _ = (1+D)*((a.1+1)*(a.1+1)+(a.1+1)*(a.1+1)+
            (a.1+1)*(a.1+1)) := h
      _ = 3*(a.1+1)*((1+D)*(a.1+1)) := by ring
  have hpred : a.1 + 1 - 1 = a.1 := by omega
  rw [hpred] at hcancel
  nlinarith

/-- The left-repeat degeneracy equation has at most one upper rank. -/
theorem dGe4RepeatedRank_left_unique {d a b c : Nat}
    (hd : 2≤d) (ha : 0<a) (hab : a<b) (hbd : b<d)
    (hac : a<c) (hcd : c<d)
    (hb : d*(2*(a*(a-1))+b*(b-1))=(d-1)*(a*a+2*(a*b)))
    (hc : d*(2*(a*(a-1))+c*(c-1))=(d-1)*(a*a+2*(a*c))) : b=c := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨A,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨C,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  simp at hb hc ⊢
  have hbz := congrArg (fun x : Nat => (x : Int)) hb
  have hcz := congrArg (fun x : Nat => (x : Int)) hc
  push_cast at hbz hcz
  have hpos : 2*(A+1)*(D+1) < (D+2)*((B+1)+(C+1)-1) := by
    have hs : 2*(A+1)+1 ≤ (B+1)+(C+1)-1 := by omega
    calc
      2*(A+1)*(D+1) < (2*(A+1)+1)*(D+2) := by nlinarith
      _ ≤ ((B+1)+(C+1)-1)*(D+2) := Nat.mul_le_mul_right _ hs
      _ = (D+2)*((B+1)+(C+1)-1) := by ring
  have hf : ((C:Int)-(B:Int)) *
      (((D:Int)+2)*((B:Int)+(C:Int)+1)-2*((A:Int)+1)*((D:Int)+1)) = 0 := by
    linear_combination hcz - hbz
  have hsum : (B+1)+(C+1)-1 = B+C+1 := by omega
  rw [hsum] at hpos
  have hpos' : 2*(A+1)*(D+1) < (D+2)*(B+C+1) := hpos
  have h2 : (0:Int)<((D:Int)+2)*((B:Int)+(C:Int)+1)-
      2*((A:Int)+1)*((D:Int)+1) := sub_pos.mpr (by exact_mod_cast hpos')
  rcases mul_eq_zero.mp hf with hcb | hz
  · exact_mod_cast (sub_eq_zero.mp hcb).symm
  · exact (ne_of_gt h2 hz).elim

/-- The right-repeat degeneracy equation has at most one lower rank. -/
theorem dGe4RepeatedRank_right_unique {d a b c : Nat}
    (hd : 2≤d) (ha : 0<a) (hab : a<b) (hbd : b<d)
    (hc0 : 0<c) (hcb : c<b)
    (hb : d*(a*(a-1)+2*(b*(b-1)))=(d-1)*(2*(a*b)+b*b))
    (hc : d*(c*(c-1)+2*(b*(b-1)))=(d-1)*(2*(c*b)+b*b)) : a=c := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨A,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨C,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0.ne'
  simp at hb hc ⊢
  have hbz := congrArg (fun x : Nat => (x : Int)) hb
  have hcz := congrArg (fun x : Nat => (x : Int)) hc
  push_cast at hbz hcz
  have hneg : (D+2)*((A+1)+(C+1)-1) < 2*(B+1)*(D+1) := by
    have hs : (A+1)+(C+1)-1 ≤ 2*B-1 := by omega
    calc
      (D+2)*((A+1)+(C+1)-1) ≤ (D+2)*(2*B-1) := Nat.mul_le_mul_left _ hs
      _ < 2*(B+1)*(D+1) := by
        have hBD : B≤D := by omega
        calc
          (D+2)*(2*B-1) < (D+2)*(2*B) := by
            apply Nat.mul_lt_mul_of_pos_left (by omega)
            omega
          _ ≤ 2*(B+1)*(D+1) := by nlinarith
  have hf : ((C:Int)-(A:Int)) *
      (((D:Int)+2)*((A:Int)+(C:Int)+1)-2*((B:Int)+1)*((D:Int)+1)) = 0 := by
    linear_combination hcz - hbz
  have hsum : (A+1)+(C+1)-1 = A+C+1 := by omega
  rw [hsum] at hneg
  have hneg' : (D+2)*(A+C+1) < 2*(B+1)*(D+1) := hneg
  have h2 : ((D:Int)+2)*((A:Int)+(C:Int)+1)-
      2*((B:Int)+1)*((D:Int)+1) < 0 := sub_neg.mpr (by exact_mod_cast hneg')
  rcases mul_eq_zero.mp hf with hca | hz
  · exact_mod_cast (sub_eq_zero.mp hca).symm
  · exact (ne_of_lt h2 hz).elim

noncomputable def DGe4RepeatedRankBad (d : Nat) (hd : 2≤d) :
    Finset (DGe4RepeatedRankIndex d) :=
  Finset.univ.filter fun x =>
    let t := dGe4RepeatedRankToMultiset hd x
    d*(t.p.1*(t.p.1-1)+t.q.1*(t.q.1-1)+t.r.1*(t.r.1-1)) =
      (d-1)*(t.p.1*t.q.1+t.p.1*t.r.1+t.q.1*t.r.1)

def dGe4RepeatedRankBadCharge {d : Nat} {hd : 2≤d}
    (x : ↥(DGe4RepeatedRankBad d hd)) : Bool × Fin (d-1) := by
  have hd1 : d-1+1=d := Nat.sub_add_cancel (by omega)
  rcases x.1 with a | ⟨o,b,a⟩
  · exact ⟨false,a⟩
  · cases o
    · exact ⟨false,⟨a.1,by have ha:=a.isLt; have hb:=b.isLt; omega⟩⟩
    · exact ⟨true,⟨b.1+1,by omega⟩⟩

theorem dGe4RepeatedRankBadCharge_injective {d : Nat} (hd : 2≤d) :
    Function.Injective (@dGe4RepeatedRankBadCharge d hd) := by
  intro x y h
  apply Subtype.ext
  rcases x with ⟨x,hx⟩; rcases y with ⟨y,hy⟩
  simp only [DGe4RepeatedRankBad, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rcases x with a | ⟨o,b,a⟩
  · exact (dGe4RepeatedRank_diagonal_nondegenerate hd a hx).elim
  · rcases y with c | ⟨o',e,c⟩
    · exact (dGe4RepeatedRank_diagonal_nondegenerate hd c hy).elim
    · cases o <;> cases o'
      · simp only [dGe4RepeatedRankBadCharge, Prod.mk.injEq] at h
        have hav : a.1=c.1 := congrArg Fin.val h.2
        simp only [dGe4RepeatedRankToMultiset] at hx hy
        rw [← hav] at hy
        have hd2 : d-2+2=d := Nat.sub_add_cancel (by omega)
        have hab : a.1+1 < b.1+2 := by have := a.isLt; omega
        have hbd : b.1+2 < d := by have := b.isLt; omega
        have hac : a.1+1 < e.1+2 := by have := a.isLt; omega
        have hcd : e.1+2 < d := by have := e.isLt; omega
        have hx' : d*(2*((a.1+1)*((a.1+1)-1))+(b.1+2)*((b.1+2)-1)) =
            (d-1)*((a.1+1)*(a.1+1)+2*((a.1+1)*(b.1+2))) := by
          simpa [two_mul, Nat.add_assoc] using hx
        have hy' : d*(2*((a.1+1)*((a.1+1)-1))+(e.1+2)*((e.1+2)-1)) =
            (d-1)*((a.1+1)*(a.1+1)+2*((a.1+1)*(e.1+2))) := by
          simpa [two_mul, Nat.add_assoc] using hy
        have hbe : b.1+2=e.1+2 :=
          dGe4RepeatedRank_left_unique (d:=d) (a:=a.1+1) (b:=b.1+2) (c:=e.1+2)
            hd (by omega) hab hbd hac hcd hx' hy'
        have hb : b=e := Fin.ext (by omega); subst e
        have ha : a=c := Fin.ext hav; subst c; rfl
      · simp [dGe4RepeatedRankBadCharge] at h
      · simp [dGe4RepeatedRankBadCharge] at h
      · simp only [dGe4RepeatedRankBadCharge, Prod.mk.injEq] at h
        have hbval := congrArg Fin.val h.2
        have hb : b=e := Fin.ext (by simpa using hbval); subst e
        simp only [dGe4RepeatedRankToMultiset] at hx hy
        have hd2 : d-2+2=d := Nat.sub_add_cancel (by omega)
        have hab : a.1+1 < b.1+2 := by have := a.isLt; omega
        have hbd : b.1+2 < d := by have := b.isLt; omega
        have hc0 : 0 < c.1+1 := by omega
        have hcb : c.1+1 < b.1+2 := by have := c.isLt; omega
        have hx' : d*((a.1+1)*((a.1+1)-1)+2*((b.1+2)*((b.1+2)-1))) =
            (d-1)*(2*((a.1+1)*(b.1+2))+(b.1+2)*(b.1+2)) := by
          simpa [two_mul, Nat.add_assoc] using hx
        have hy' : d*((c.1+1)*((c.1+1)-1)+2*((b.1+2)*((b.1+2)-1))) =
            (d-1)*(2*((c.1+1)*(b.1+2))+(b.1+2)*(b.1+2)) := by
          simpa [two_mul, Nat.add_assoc] using hy
        have hac : a.1+1=c.1+1 :=
          dGe4RepeatedRank_right_unique (d:=d) (a:=a.1+1) (b:=b.1+2) (c:=c.1+1)
            hd (by omega) hab hbd hc0 hcb hx' hy'
        have ha : a=c := Fin.ext (by omega); subst c; rfl

theorem card_DGe4RepeatedRankBad_le {d : Nat} (hd : 2≤d) :
    (DGe4RepeatedRankBad d hd).card ≤ 2*(d-1) := by
  have h := Fintype.card_le_of_injective (@dGe4RepeatedRankBadCharge d hd)
    (dGe4RepeatedRankBadCharge_injective hd)
  simpa [Fintype.card_coe] using h

noncomputable def DGe4RepeatedRankGood (d : Nat) (hd : 2≤d) := by
  classical
  exact ↥((Finset.univ : Finset (DGe4RepeatedRankIndex d)).filter
    fun x => x ∉ DGe4RepeatedRankBad d hd)

noncomputable instance (d : Nat) (hd : 2≤d) : Fintype (DGe4RepeatedRankGood d hd) := by
  classical
  exact inferInstanceAs (Fintype ↥((Finset.univ : Finset (DGe4RepeatedRankIndex d)).filter
    fun x => x ∉ DGe4RepeatedRankBad d hd))

theorem card_DGe4RepeatedRankGood_ge {d : Nat} (hd : 3≤d) :
    (d-1)*(d-3) ≤ Fintype.card (DGe4RepeatedRankGood d (by omega)) := by
  classical
  rw [show Fintype.card (DGe4RepeatedRankGood d (by omega)) =
      Fintype.card (DGe4RepeatedRankIndex d) - (DGe4RepeatedRankBad d (by omega)).card by
    simp [DGe4RepeatedRankGood]]
  rw [card_DGe4RepeatedRankIndex (by omega)]
  have hb := card_DGe4RepeatedRankBad_le (d:=d) (by omega)
  apply Nat.le_sub_of_add_le
  calc
    (d-1)*(d-3) + (DGe4RepeatedRankBad d (by omega)).card ≤
        (d-1)*(d-3)+2*(d-1) := Nat.add_le_add_left hb _
    _ = (d-1)^2 := by
      obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
      simp
      ring

theorem six_mul_d_sub_three_lt_card_repeatedGood {d : Nat} (hd : 10≤d) :
    6*d-3 < Fintype.card (DGe4RepeatedRankGood d (by omega)) := by
  apply lt_of_lt_of_le _ (card_DGe4RepeatedRankGood_ge (d:=d) (by omega))
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hsub3 : 10+D-3=7+D := by omega
  have hsub1 : 10+D-1=9+D := by omega
  rw [hsub3,hsub1]
  have hrhs : 6*(10+D)-3 = 57+6*D := by omega
  rw [hrhs]
  nlinarith [Nat.zero_le (D*D)]

/-! ## Actual profiles and the NoNo assembly -/

/-- A good repeated-rank parameter, viewed as a sorted rank multiset. -/
noncomputable def dGe4RepeatedRankGoodToMultiset {d : Nat} (hd : 2≤d)
    (t : DGe4RepeatedRankGood d hd) : DGe4ThreeRankMultisetIndex d :=
  dGe4RepeatedRankToMultiset hd t.1

/-- Distinct good parameters remain distinct as rank multisets. -/
theorem dGe4RepeatedRankGoodToMultiset_injective {d : Nat} (hd : 2≤d) :
    Function.Injective (dGe4RepeatedRankGoodToMultiset hd) := by
  intro u v h
  apply Subtype.ext
  exact dGe4RepeatedRankToMultiset_injective hd h

/-- Membership in the good bank is exactly the reduced moment
nondegeneracy needed by the actual-profile layer. -/
theorem dGe4RepeatedRankGoodToMultiset_nondegenerate {d : Nat} (hd : 2≤d)
    (t : DGe4RepeatedRankGood d hd) :
    let u := dGe4RepeatedRankGoodToMultiset hd t
    d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
      (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1) := by
  have ht := t.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  simp only [DGe4RepeatedRankBad, Finset.mem_filter, Finset.mem_univ,
    true_and] at ht
  exact ht

/-- The good repeated-rank bank as actual bounded profile indices. -/
noncomputable def dGe4RepeatedRankGoodProfileIndex
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) (d : Nat) (hd : 2≤d)
    (t : DGe4RepeatedRankGood d hd) : DGe4ProfileIndex G himp d :=
  dGe4ThreeRankMultisetProfileIndex G himp hs d
    (dGe4RepeatedRankGoodToMultiset hd t)

/-- The actual-profile family is injective. -/
theorem dGe4RepeatedRankGoodProfileIndex_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hs : blockCount G himp=3) {d : Nat} (hd : 2≤d) :
    Function.Injective (dGe4RepeatedRankGoodProfileIndex G himp hs d hd) := by
  intro u v h
  apply dGe4RepeatedRankGoodToMultiset_injective hd
  exact dGe4ThreeRankMultisetProfileIndex_injective G himp hs d h

/-- Every good repeated-rank actual profile is inhabited. -/
theorem indexedDGe4Profile_repeatedRankGood_nonempty
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd : 2≤d) (t : DGe4RepeatedRankGood d hd) :
    (indexedDGe4Profile G himp d
      (dGe4RepeatedRankGoodProfileIndex G himp hs d hd t)).Nonempty :=
  indexedDGe4Profile_threeRankMultiset_nonempty G himp hdcard hs
    (dGe4RepeatedRankGoodToMultiset hd t)

/-- Every row of every good repeated-rank actual profile has a nonidentity
mover in `G`. -/
theorem indexedDGe4Profile_repeatedRankGood_every_row_moved
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd : 2≤d) (t : DGe4RepeatedRankGood d hd) :
    ∀ x ∈ indexedDGe4Profile G himp d
      (dGe4RepeatedRankGoodProfileIndex G himp hs d hd t),
      ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x :=
  indexedDGe4Profile_threeRankMultiset_every_row_moved G himp hdcard hs
    (dGe4RepeatedRankGoodToMultiset hd t)

/-- A good repeated-rank profile recognizes the actual minimal block system. -/
theorem indexedDGe4Profile_repeatedRankGood_stabilizer_le
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hd4 : 4≤d)
    (hs : blockCount G himp=3) (hd : 2≤d)
    (t : DGe4RepeatedRankGood d hd) :
    relationStabilizer (indexedDGe4Profile G himp d
      (dGe4RepeatedRankGoodProfileIndex G himp hs d hd t)) ≤
        blockSystemStabilizer G himp :=
  indexedDGe4Profile_threeRankMultiset_stabilizer_le G himp hdcard hd4 hs
    (dGe4RepeatedRankGoodToMultiset hd t)
    (dGe4RepeatedRankGoodToMultiset_nondegenerate hd t)

/-- Greedy omission from the good repeated-rank actual-profile bank. -/
theorem exists_repeatedRankGoodProfileIndex_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd10 : 10≤d) (S : Finset (DGe4ProfileIndex G himp d))
    (hS : S.card≤2*d*blockCount G himp-3) :
    ∃ t : DGe4RepeatedRankGood d (by omega),
      dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t ∉ S ∧
      (indexedDGe4Profile G himp d
        (dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t)).Nonempty ∧
      relationStabilizer (indexedDGe4Profile G himp d
        (dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t)) ≤
          blockSystemStabilizer G himp := by
  classical
  have hbudget : S.card < Fintype.card (DGe4RepeatedRankGood d (by omega)) := by
    rw [hs] at hS
    have heq : 2*d*3=6*d := by ring
    rw [heq] at hS
    exact hS.trans_lt (six_mul_d_sub_three_lt_card_repeatedGood hd10)
  obtain ⟨t,ht⟩ : ∃ t : DGe4RepeatedRankGood d (by omega),
      dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t ∉ S := by
    by_contra h
    push_neg at h
    let f : DGe4RepeatedRankGood d (by omega) → S := fun t =>
      ⟨dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t,h t⟩
    have hc := Fintype.card_le_of_injective f (fun u v huv =>
      dGe4RepeatedRankGoodProfileIndex_injective G himp hs (by omega)
        (congrArg Subtype.val huv))
    simp only [Fintype.card_coe] at hc
    omega
  exact ⟨t,ht,
    indexedDGe4Profile_repeatedRankGood_nonempty G himp hdcard hs (by omega) t,
    indexedDGe4Profile_repeatedRankGood_stabilizer_le G himp hdcard (by omega)
      hs (by omega) t⟩

/-- Greedy channels together with corrected identity insertion into an omitted
inhabited actual profile. -/
theorem exists_selected_channels_and_repeatedRankGood_identityInsertion
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd10 : 10≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) :
    ∃ S : Finset (DGe4ProfileIndex G himp d),
      S.card≤2*d*blockCount G himp-3 ∧
      (∀ τ : Equiv.Perm (Fin n), τ∈blockSystemStabilizer G himp →
        (∀ u∈S, τ∈Sym (dGe4ProfileChannel G himp d base u)) → τ∈G) ∧
      ∃ t : DGe4RepeatedRankGood d (by omega),
        dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t ∉ S ∧
        let u := dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t
        let q := dGe4ProfileIdentityInsertion G himp d base u
        IsGMap G q ∧ (∀ x, q x=x ↔ x∈indexedDGe4Profile G himp d u) ∧
        (indexedDGe4Profile G himp d u).Nonempty ∧
        (∀ x∈indexedDGe4Profile G himp d u,
          ∃ σ : Equiv.Perm (Fin n), σ∈G ∧ σ≠1 ∧ x.rightAct σ≠x) ∧
        relationStabilizer (indexedDGe4Profile G himp d u)≤
          blockSystemStabilizer G himp := by
  obtain ⟨S,hS,hrecover⟩ := exists_selected_dGe4ProfileChannels_card_le_budget
    HB G himp hdcard (by omega) base hexact
  obtain ⟨t,htS,htNonempty,htStab⟩ :=
    exists_repeatedRankGoodProfileIndex_not_mem G himp hdcard hs hd10 S hS
  have hbase : IsGMap G base := by
    intro σ hσ x
    exact (show σ∈Sym base by simpa [hexact] using hσ) x
  refine ⟨S,hS,hrecover,t,htS,?_,?_,htNonempty,
    indexedDGe4Profile_repeatedRankGood_every_row_moved G himp hdcard hs
      (by omega) t,htStab⟩
  · exact dGe4ProfileIdentityInsertion_isGMap G himp base hbase _
  · intro x
    exact dGe4ProfileIdentityInsertion_fixed_iff G himp base hfpf _ x

/-- Exact-FPF actual NoNo terminal for three blocks and `d ≥ 10`. -/
theorem imprimitive_dGe4_threeBlocks_repeatedRank_noNo_of_exact_fpf_base
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd10 : 10≤d) (base : BoolSeq n→BoolSeq n)
    (hexact : Sym base=G) (hfpf : FixedPointFree base) : NoNoRepresentable G := by
  classical
  obtain ⟨S,_hScard,hrecover,t,htS,hqG,hfix,htNonempty,htMoved,htStab⟩ :=
    exists_selected_channels_and_repeatedRankGood_identityInsertion
      HB G himp hdcard hs hd10 base hexact hfpf
  let u := dGe4RepeatedRankGoodProfileIndex G himp hs d (by omega) t
  let q := dGe4ProfileIdentityInsertion G himp d base u
  have hSymLe : Sym q≤G := by
    intro τ hτq
    have hτFix : τ∈relationStabilizer (indexedDGe4Profile G himp d u) := by
      have h := mem_relationStabilizer_fixSet_of_mem_Sym q τ hτq
      intro x
      rw [←hfix (x.rightAct τ),←hfix x]
      exact h x
    have hτW : τ∈blockSystemStabilizer G himp := htStab hτFix
    apply hrecover τ hτW
    intro v hvS
    apply mem_Sym_dGe4ProfileChannel_of_insertion G himp base u v
    · intro heq
      apply htS
      simpa [u,heq] using hvS
    · exact hτW
    · exact hτq
  have hSym : Sym q=G := le_antisymm hSymLe hqG.le_Sym
  refine ⟨q,hSym,?_⟩
  constructor
  · obtain ⟨x,hx⟩ := htNonempty
    exact ⟨x,(hfix x).2 hx⟩
  · intro x hx
    have hxP : x∈indexedDGe4Profile G himp d u := (hfix x).1 hx
    obtain ⟨σ,hσG,hσne,hσmove⟩ := htMoved x hxP
    exact ⟨σ,by simpa [hSym] using hσG,hσne,hσmove⟩

/-- Representable wrapper for the repeated-rank actual three-block terminal. -/
theorem imprimitive_dGe4_threeBlocks_repeatedRank_noNo_HB
    (HB : HelfgottBabaiSymmetricChainBound)
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hdcard : (minimalBlock G himp).ncard=d) (hs : blockCount G himp=3)
    (hd10 : 10≤d) (_hne : G≠⊥) (hrep : Representable G) : NoNoRepresentable G := by
  classical
  have hnpos : 0<n := by
    obtain ⟨i,hi⟩ := (minimalBlock_spec G himp).1
    exact Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : Fintype G := Fintype.ofFinite G
  rcases BooleanQ2.TailFSurgery.representable_imp_fpf_or_nono_representable
      (G:=G) hrep with hFPF|hNoNo
  · obtain ⟨base,hexact,hfpf⟩ := hFPF
    exact imprimitive_dGe4_threeBlocks_repeatedRank_noNo_of_exact_fpf_base
      HB G himp hdcard hs hd10 base hexact hfpf
  · exact hNoNo

end BooleanQ2.DanusTransitive
