import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetRepeated

/-! Structural strict-rank supplements in degrees 6--9. -/
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

def DGe4StrictRankIndex (d : Nat) :=
  Σ c : Fin (d-3), Σ b : Fin (c.1+1), Fin (b.1+1)

noncomputable instance (d : Nat) : Fintype (DGe4StrictRankIndex d) :=
  inferInstanceAs (Fintype (Σ c : Fin (d-3), Σ b : Fin (c.1+1), Fin (b.1+1)))

def dGe4StrictRankToMultiset {d : Nat} (hd : 3≤d)
    (t : DGe4StrictRankIndex d) : DGe4ThreeRankMultisetIndex d := by
  rcases t with ⟨c,b,a⟩
  have hp : a.1+1 < d+1 := by omega
  have hq : b.1+2 < d+1 := by omega
  have hr : c.1+3 < d+1 := by omega
  refine {
    p := ⟨a.1+1,hp⟩
    q := ⟨b.1+2,hq⟩
    r := ⟨c.1+3,hr⟩
    p_pos := by change 0 < a.1+1; omega
    p_le_q := by change a.1+1 ≤ b.1+2; omega
    q_le_r := by change b.1+2 ≤ c.1+3; omega
    r_lt := by change c.1+3 < d; omega
  }

theorem dGe4StrictRankToMultiset_injective {d : Nat} (hd : 3≤d) :
    Function.Injective (dGe4StrictRankToMultiset hd) := by
  rintro ⟨c,b,a⟩ ⟨c',b',a'⟩ h
  have hp := congrArg (fun t => t.p.1) h
  have hq := congrArg (fun t => t.q.1) h
  have hr := congrArg (fun t => t.r.1) h
  simp only [dGe4StrictRankToMultiset] at hp hq hr
  have hc : c=c' := Fin.ext (by omega)
  subst c'
  have hb : b=b' := Fin.ext (by omega)
  subst b'
  have ha : a=a' := Fin.ext (by omega)
  subst a'
  rfl

private theorem twice_sum_fin_succ (n : Nat) :
    2 * (∑ b : Fin n, (b.1+1)) = n*(n+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : Nat => i+1) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

@[simp] theorem card_DGe4StrictRankIndex_six :
    Fintype.card (DGe4StrictRankIndex 6) = 10 := by
  change Fintype.card (Σ c : Fin 3, Σ b : Fin (c.1+1), Fin (b.1+1)) = 10
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0<2)
  rw [Finset.mul_sum]
  simp_rw [twice_sum_fin_succ]
  norm_num [Fin.sum_univ_succ]
@[simp] theorem card_DGe4StrictRankIndex_seven :
    Fintype.card (DGe4StrictRankIndex 7) = 20 := by
  change Fintype.card (Σ c : Fin 4, Σ b : Fin (c.1+1), Fin (b.1+1)) = 20
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0<2)
  rw [Finset.mul_sum]
  simp_rw [twice_sum_fin_succ]
  norm_num [Fin.sum_univ_succ]
@[simp] theorem card_DGe4StrictRankIndex_eight :
    Fintype.card (DGe4StrictRankIndex 8) = 35 := by
  change Fintype.card (Σ c : Fin 5, Σ b : Fin (c.1+1), Fin (b.1+1)) = 35
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0<2)
  rw [Finset.mul_sum]
  simp_rw [twice_sum_fin_succ]
  norm_num [Fin.sum_univ_succ]

private theorem degenerate_sum_dvd {d p q r : Nat} (hd : 2≤d)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (h : d*(p*(p-1)+q*(q-1)+r*(r-1)) =
      (d-1)*(p*q+p*r+q*r)) :
    3*d-1 ∣ (p+q+r)*(p+q+r-1) := by
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨Q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h
  have hm : 3*d-1=(d-1)+2*d := by omega
  have hs : (P+1)+(Q+1)+(R+1)-1=P+Q+R+2 := by omega
  have heq : d*((P+1+ (Q+1) + (R+1))*((P+1)+(Q+1)+(R+1)-1)) =
      (3*d-1)*((P+1)*(Q+1)+(P+1)*(R+1)+(Q+1)*(R+1)) := by
    calc
      _ = d*((P+1)*P+(Q+1)*Q+(R+1)*R) +
          2*d*((P+1)*(Q+1)+(P+1)*(R+1)+(Q+1)*(R+1)) := by rw [hs]; ring
      _ = (d-1)*((P+1)*(Q+1)+(P+1)*(R+1)+(Q+1)*(R+1)) +
          2*d*((P+1)*(Q+1)+(P+1)*(R+1)+(Q+1)*(R+1)) := by rw [h]
      _ = (3*d-1)*((P+1)*(Q+1)+(P+1)*(R+1)+(Q+1)*(R+1)) := by rw [hm]; ring
  have hcop : Nat.Coprime (3*d-1) d := by
    have hf : 3*d-1=(d-1)+d*2 := by omega
    rw [hf, Nat.coprime_add_mul_left_left]
    rw [Nat.coprime_self_sub_left (by omega : 1≤d)]
    exact Nat.coprime_one_left d
  apply hcop.dvd_of_dvd_mul_left
  simpa only [Nat.succ_eq_add_one] using (show 3*d-1 ∣
      d*((P+1+ (Q+1) + (R+1))*((P+1)+(Q+1)+(R+1)-1)) from ⟨_,heq⟩)

private theorem no_degenerate_sum_six {p q r : Nat}
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : p+q+r<17)
    (h : 6*(p*(p-1)+q*(q-1)+r*(r-1)) =
      5*(p*q+p*r+q*r)) : False := by
  have hd := degenerate_sum_dvd (d:=6) (by omega) hp hq hr h
  norm_num at hd
  have hprime : Nat.Prime 17 := by norm_num
  rcases hprime.dvd_mul.mp hd with hd | hd
  · obtain ⟨k,hk⟩ := hd
    omega
  · obtain ⟨k,hk⟩ := hd
    omega

private theorem no_degenerate_sum_seven {p q r : Nat}
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hlo : 6≤p+q+r) (hhi : p+q+r≤15)
    (h : 7*(p*(p-1)+q*(q-1)+r*(r-1)) =
      6*(p*q+p*r+q*r)) : False := by
  have hd := degenerate_sum_dvd (d:=7) (by omega) hp hq hr h
  norm_num at hd
  have hd5 : 5 ∣ (p+q+r)*(p+q+r-1) := dvd_trans (by norm_num) hd
  have hd4 : 4 ∣ (p+q+r)*(p+q+r-1) := dvd_trans (by norm_num) hd
  have hprime : Nat.Prime 5 := by norm_num
  rcases hprime.dvd_mul.mp hd5 with hs | hs
  · obtain ⟨k,hk⟩ := hs
    have hk' : k=2 ∨ k=3 := by omega
    rcases hk' with rfl | rfl <;> norm_num [hk] at hd4
  · obtain ⟨k,hk⟩ := hs
    have hk' : k=1 ∨ k=2 := by omega
    rcases hk' with rfl | rfl
    · have hsval : p+q+r=6 := by omega
      norm_num [hsval] at hd4
    · have hsval : p+q+r=11 := by omega
      norm_num [hsval] at hd4

private theorem no_degenerate_sum_eight {p q r : Nat}
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hlo : 6≤p+q+r) (hhi : p+q+r<23)
    (h : 8*(p*(p-1)+q*(q-1)+r*(r-1)) =
      7*(p*q+p*r+q*r)) : False := by
  have hd := degenerate_sum_dvd (d:=8) (by omega) hp hq hr h
  norm_num at hd
  have hprime : Nat.Prime 23 := by norm_num
  rcases hprime.dvd_mul.mp hd with hd | hd
  · obtain ⟨k,hk⟩ := hd
    omega
  · obtain ⟨k,hk⟩ := hd
    omega

/-- The entire strict-rank simplex is nondegenerate in degrees 6--8. -/
theorem dGe4StrictRankToMultiset_nondegenerate_low
    {d : Nat} (hd : d=6 ∨ d=7 ∨ d=8) (t : DGe4StrictRankIndex d) :
    let u := dGe4StrictRankToMultiset (by omega : 3≤d) t
    d*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
      (d-1)*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1) := by
  rcases hd with rfl | rfl | rfl <;> rcases t with ⟨c,b,a⟩ <;>
    have hc := c.isLt <;> have hb := b.isLt <;> have ha := a.isLt <;>
    simp only [dGe4StrictRankToMultiset] <;> intro h
  · exact no_degenerate_sum_six (by omega) (by omega) (by omega) (by omega) h
  · exact no_degenerate_sum_seven (by omega) (by omega) (by omega)
      (by omega) (by omega) h
  · exact no_degenerate_sum_eight (by omega) (by omega) (by omega)
      (by omega) (by omega) h

/-- Degree six has no bad repeated-rank profile. -/
theorem DGe4RepeatedRankBad_six_eq_empty :
    DGe4RepeatedRankBad 6 (by omega) = ∅ := by
  classical
  ext x
  simp only [DGe4RepeatedRankBad, Finset.mem_filter, Finset.mem_univ, true_and]
  simp
  intro hx
  rcases x with a | ⟨o,b,a⟩
  · exact dGe4RepeatedRank_diagonal_nondegenerate (d:=6) (by omega) a hx
  ·
    have hb := b.isLt
    have ha := a.isLt
    cases o <;> simp only [dGe4RepeatedRankToMultiset] at hx
    · exact no_degenerate_sum_six (by omega) (by omega) (by omega) (by omega) hx
    · exact no_degenerate_sum_six (by omega) (by omega) (by omega) (by omega) hx

@[simp] theorem card_DGe4RepeatedRankGood_six :
    Fintype.card (DGe4RepeatedRankGood 6 (by omega)) = 25 := by
  classical
  rw [show Fintype.card (DGe4RepeatedRankGood 6 (by omega)) =
      Fintype.card (DGe4RepeatedRankIndex 6) -
        (DGe4RepeatedRankBad 6 (by omega)).card by
    simp [DGe4RepeatedRankGood]]
  rw [DGe4RepeatedRankBad_six_eq_empty]
  norm_num

/-- Four profiles `(1,2,r)`, `3≤r≤6`, form the degree-nine supplement. -/
def dGe4NineExtraToMultiset (i : Fin 4) : DGe4ThreeRankMultisetIndex 9 := by
  have hp : 1 < 10 := by omega
  have hq : 2 < 10 := by omega
  have hr : i.1+3 < 10 := by have := i.isLt; omega
  refine {
    p := ⟨1,hp⟩
    q := ⟨2,hq⟩
    r := ⟨i.1+3,hr⟩
    p_pos := by change 0 < 1; omega
    p_le_q := by change 1 ≤ 2; omega
    q_le_r := by change 2 ≤ i.1 + 3; omega
    r_lt := by change i.1 + 3 < 9; have := i.isLt; omega
  }

theorem dGe4NineExtraToMultiset_injective :
    Function.Injective dGe4NineExtraToMultiset := by
  intro i j h
  apply Fin.ext
  have hr := congrArg (fun t => t.r.1) h
  simpa [dGe4NineExtraToMultiset] using hr

theorem dGe4NineExtraToMultiset_nondegenerate (i : Fin 4) :
    let u := dGe4NineExtraToMultiset i
    9*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
      8*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1) := by
  simp only [dGe4NineExtraToMultiset]
  intro h
  omega

/-- Repeated and strict triples are disjoint, since the latter have three
pairwise distinct ranks. -/
theorem repeated_ne_strict {d : Nat} (hd : 3≤d)
    (x : DGe4RepeatedRankGood d (by omega)) (y : DGe4StrictRankIndex d) :
    dGe4RepeatedRankGoodToMultiset (by omega) x ≠ dGe4StrictRankToMultiset hd y := by
  intro h
  rcases x with ⟨x,hx⟩
  rcases x with a | ⟨o,b,a⟩ <;> rcases y with ⟨c,e,f⟩
  · have hp := congrArg (fun t => t.p.1) h
    have hq := congrArg (fun t => t.q.1) h
    simp [dGe4RepeatedRankGoodToMultiset, dGe4RepeatedRankToMultiset,
      dGe4StrictRankToMultiset] at hp hq
    omega
  · cases o
    · have hp := congrArg (fun t => t.p.1) h
      have hq := congrArg (fun t => t.q.1) h
      simp [dGe4RepeatedRankGoodToMultiset, dGe4RepeatedRankToMultiset,
        dGe4StrictRankToMultiset] at hp hq
      omega
    · have hq := congrArg (fun t => t.q.1) h
      have hr := congrArg (fun t => t.r.1) h
      simp [dGe4RepeatedRankGoodToMultiset, dGe4RepeatedRankToMultiset,
        dGe4StrictRankToMultiset] at hq hr
      omega

/-- The degree-nine supplement is also disjoint from the repeated bank. -/
theorem repeated_ne_nineExtra
    (x : DGe4RepeatedRankGood 9 (by omega)) (y : Fin 4) :
    dGe4RepeatedRankGoodToMultiset (by omega) x ≠ dGe4NineExtraToMultiset y := by
  intro h
  rcases x with ⟨x,hx⟩
  rcases x with a | ⟨o,b,a⟩
  · have hp := congrArg (fun t => t.p.1) h
    have hq := congrArg (fun t => t.q.1) h
    simp [dGe4RepeatedRankGoodToMultiset, dGe4RepeatedRankToMultiset,
      dGe4NineExtraToMultiset] at hp hq
    omega
  · cases o
    · have hp := congrArg (fun t => t.p.1) h
      have hq := congrArg (fun t => t.q.1) h
      change a.1+1=1 at hp
      change a.1+1=2 at hq
      omega
    · have hq := congrArg (fun t => t.q.1) h
      have hr := congrArg (fun t => t.r.1) h
      simp [dGe4RepeatedRankGoodToMultiset, dGe4RepeatedRankToMultiset,
        dGe4NineExtraToMultiset] at hq hr
      omega

end BooleanQ2.DanusTransitive
