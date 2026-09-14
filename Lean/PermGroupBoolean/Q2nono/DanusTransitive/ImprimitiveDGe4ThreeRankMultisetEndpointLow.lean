import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4ThreeRankMultisetEndpoint

/-! Structural endpoint-augmented banks for block degrees four and five. -/
open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BoolSeq
open BooleanQ2.DanusIntransitive

/-- The authoritative reduced moment equation forces a divisibility condition
on the sum of the three ranks. -/
theorem endpoint_degenerate_sum_dvd {d p q r : Nat} (hd : 1 ≤ d)
    (hspos : 0 < p + q + r)
    (h : d * (p*(p-1)+q*(q-1)+r*(r-1)) =
      (d-1)*(p*q+p*r+q*r)) :
    3*d-1 ∣ (p+q+r)*(p+q+r-1) := by
  have hp : p*(p-1)+p=p*p := by cases p <;> simp [Nat.succ_mul] <;> ring
  have hq : q*(q-1)+q=q*q := by cases q <;> simp [Nat.succ_mul] <;> ring
  have hr : r*(r-1)+r=r*r := by cases r <;> simp [Nat.succ_mul] <;> ring
  have hs : (p+q+r)*(p+q+r-1) =
      (p*(p-1)+q*(q-1)+r*(r-1)) + 2*(p*q+p*r+q*r) := by
    obtain ⟨S,hS⟩ := Nat.exists_eq_succ_of_ne_zero hspos.ne'
    rw [hS]
    simp only [Nat.succ_sub_one]
    nlinarith
  have heq : d*((p+q+r)*(p+q+r-1)) =
      (3*d-1)*(p*q+p*r+q*r) := by
    rw [hs, Nat.mul_add, h]
    have hm : 3*d-1=(d-1)+2*d := by omega
    rw [hm]
    ring
  have hcop : Nat.Coprime (3*d-1) d := by
    have hf : 3*d-1=(d-1)+d*2 := by omega
    rw [hf, Nat.coprime_add_mul_left_left]
    rw [Nat.coprime_self_sub_left hd]
    exact Nat.coprime_one_left d
  apply hcop.dvd_of_dvd_mul_left
  exact ⟨_, heq⟩

/-- Full middle-interior simplex in degree four. -/
def DGe4EndpointBankFour := Σ q : Fin 3, Fin (q.1+2) × Fin (4-q.1)
noncomputable instance : Fintype DGe4EndpointBankFour :=
  inferInstanceAs (Fintype (Σ q : Fin 3, Fin (q.1+2) × Fin (4-q.1)))

def dGe4EndpointBankFourToIndex (t : DGe4EndpointBankFour) :
    DGe4EndpointThreeRankIndex 4 := by
  rcases t with ⟨q,p,r⟩
  refine {
    p := ⟨p.1,by omega⟩
    q := ⟨q.1+1,by omega⟩
    r := ⟨q.1+1+r.1,by omega⟩
    p_le_q := by change p.1 ≤ q.1+1; omega
    q_le_r := by change q.1+1 ≤ q.1+1+r.1; omega
    q_pos := by change 0<q.1+1; omega
    q_lt := by change q.1+1<4; omega }

theorem dGe4EndpointBankFourToIndex_injective :
    Function.Injective dGe4EndpointBankFourToIndex := by
  rintro ⟨q,p,r⟩ ⟨q',p',r'⟩ h
  have hq := congrArg (fun t => t.q.1) h
  have hp := congrArg (fun t => t.p.1) h
  have hr := congrArg (fun t => t.r.1) h
  simp only [dGe4EndpointBankFourToIndex] at hq hp hr
  have eqq : q=q' := Fin.ext (by omega)
  subst q'
  have eqp : p=p' := Fin.ext (by omega)
  subst p'
  have eqr : r=r' := Fin.ext (by omega)
  subst r'
  rfl

@[simp] theorem card_DGe4EndpointBankFour : Fintype.card DGe4EndpointBankFour = 25 := by
  unfold DGe4EndpointBankFour
  change Fintype.card (Σ q : Fin 3, Fin (q.1+2) × Fin (4-q.1)) = 25
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num [Fin.sum_univ_succ]

theorem dGe4EndpointBankFour_nondegenerate (t : DGe4EndpointBankFour) :
    let u := dGe4EndpointBankFourToIndex t
    4*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
      3*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1) := by
  rcases t with ⟨q,p,r⟩
  have hq := q.isLt
  have hp := p.isLt
  have hr := r.isLt
  simp only [dGe4EndpointBankFourToIndex]
  intro h
  have hd := endpoint_degenerate_sum_dvd (d:=4) (by omega)
    (p:=p.1) (q:=q.1+1) (r:=q.1+1+r.1) (by omega) h
  norm_num at hd
  have hprime : Nat.Prime 11 := by norm_num
  have hslow : 2 ≤ p.1+(q.1+1)+(q.1+1+r.1) := by omega
  have hshi : p.1+(q.1+1)+(q.1+1+r.1) ≤ 10 := by omega
  rcases hprime.dvd_mul.mp hd with hd | hd
  · obtain ⟨k,hk⟩ := hd; clear hd h; omega
  · obtain ⟨k,hk⟩ := hd; clear hd h; omega

/-- Three disjoint anchor/tag rectangles in degree five, of sizes 10, 10, 8. -/
def DGe4EndpointBankFive :=
  (Fin 2 × Fin 5) ⊕ ((Fin 5 × Fin 2) ⊕ (Fin 2 × Fin 4))
noncomputable instance : Fintype DGe4EndpointBankFive :=
  inferInstanceAs (Fintype ((Fin 2 × Fin 5) ⊕ ((Fin 5 × Fin 2) ⊕ (Fin 2 × Fin 4))))

def dGe4EndpointBankFiveToIndex (t : DGe4EndpointBankFive) :
    DGe4EndpointThreeRankIndex 5 := by
  rcases t with a | b
  · refine {
      p := ⟨a.1.val,by omega⟩
      q := ⟨1,by omega⟩
      r := ⟨a.2.val+1,by omega⟩
      p_le_q := by change a.1.val≤1; omega
      q_le_r := by change 1≤a.2.val+1; omega
      q_pos := by norm_num
      q_lt := by norm_num }
  · rcases b with b | c
    · refine {
        p := ⟨b.1.val,by omega⟩
        q := ⟨4,by omega⟩
        r := ⟨b.2.val+4,by omega⟩
        p_le_q := by change b.1.val≤4; omega
        q_le_r := by change 4≤b.2.val+4; omega
        q_pos := by norm_num
        q_lt := by norm_num }
    · refine {
        p := ⟨c.1.val,by omega⟩
        q := ⟨2,by omega⟩
        r := ⟨c.2.val+2,by omega⟩
        p_le_q := by change c.1.val≤2; omega
        q_le_r := by change 2≤c.2.val+2; omega
        q_pos := by norm_num
        q_lt := by norm_num }

theorem dGe4EndpointBankFiveToIndex_injective :
    Function.Injective dGe4EndpointBankFiveToIndex := by
  intro x y h
  rcases x with a | b <;> rcases y with a' | b'
  · apply congrArg Sum.inl
    apply Prod.ext
    · apply Fin.ext
      have hp := congrArg (fun t => t.p.1) h
      simpa [dGe4EndpointBankFiveToIndex] using hp
    · apply Fin.ext
      have hr := congrArg (fun t => t.r.1) h
      simp only [dGe4EndpointBankFiveToIndex] at hr
      omega
  · rcases b' with b' | c'
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
  · rcases b with b | c
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
  · rcases b with b | c <;> rcases b' with b' | c'
    · apply congrArg (fun z => Sum.inr (Sum.inl z))
      apply Prod.ext
      · apply Fin.ext
        have hp := congrArg (fun t => t.p.1) h
        simpa [dGe4EndpointBankFiveToIndex] using hp
      · apply Fin.ext
        have hr := congrArg (fun t => t.r.1) h
        simp only [dGe4EndpointBankFiveToIndex] at hr
        omega
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
    · have hq := congrArg (fun t => t.q.1) h
      norm_num [dGe4EndpointBankFiveToIndex] at hq
    · apply congrArg (fun z => Sum.inr (Sum.inr z))
      apply Prod.ext
      · apply Fin.ext
        have hp := congrArg (fun t => t.p.1) h
        simpa [dGe4EndpointBankFiveToIndex] using hp
      · apply Fin.ext
        have hr := congrArg (fun t => t.r.1) h
        simp only [dGe4EndpointBankFiveToIndex] at hr
        omega

@[simp] theorem card_DGe4EndpointBankFive : Fintype.card DGe4EndpointBankFive = 28 := by
  unfold DGe4EndpointBankFive
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

private theorem seven_dvd_sum_factor {s : Nat} (hd : 14 ∣ s*(s-1)) :
    7 ∣ s ∨ 7 ∣ s-1 := by
  have h7 : 7 ∣ s*(s-1) := dvd_trans (by norm_num) hd
  exact (show Nat.Prime 7 by norm_num).dvd_mul.mp h7

theorem dGe4EndpointBankFive_nondegenerate (t : DGe4EndpointBankFive) :
    let u := dGe4EndpointBankFiveToIndex t
    5*(u.p.1*(u.p.1-1)+u.q.1*(u.q.1-1)+u.r.1*(u.r.1-1)) ≠
      4*(u.p.1*u.q.1+u.p.1*u.r.1+u.q.1*u.r.1) := by
  rcases t with a | b
  · rcases a with ⟨p,r⟩
    have hp := p.isLt; have hr := r.isLt
    simp only [dGe4EndpointBankFiveToIndex]
    intro h
    have hd := endpoint_degenerate_sum_dvd (d:=5) (by omega)
      (p:=p.1) (q:=1) (r:=r.1+1) (by omega) h
    rcases seven_dvd_sum_factor hd with hs | hs
    · obtain ⟨k,hk⟩ := hs
      have hsum : p.1+1+(r.1+1)=7 := by omega
      have hpv : p.1=1 := by omega
      have hrv : r.1=4 := by omega
      norm_num [hpv,hrv] at h
    · obtain ⟨k,hk⟩ := hs
      omega
  · rcases b with b | c
    · rcases b with ⟨p,r⟩
      have hp := p.isLt; have hr := r.isLt
      simp only [dGe4EndpointBankFiveToIndex]
      intro h
      have hd := endpoint_degenerate_sum_dvd (d:=5) (by omega)
        (p:=p.1) (q:=4) (r:=r.1+4) (by omega) h
      rcases seven_dvd_sum_factor hd with hs | hs
      · obtain ⟨k,hk⟩ := hs
        omega
      · obtain ⟨k,hk⟩ := hs
        have hsum : p.1+4+(r.1+4)=8 := by omega
        have hpv : p.1=0 := by omega
        have hrv : r.1=0 := by omega
        norm_num [hpv,hrv] at h
    · rcases c with ⟨p,r⟩
      have hp := p.isLt; have hr := r.isLt
      simp only [dGe4EndpointBankFiveToIndex]
      intro h
      have hd := endpoint_degenerate_sum_dvd (d:=5) (by omega)
        (p:=p.1) (q:=2) (r:=r.1+2) (by omega) h
      rcases seven_dvd_sum_factor hd with hs | hs
      · obtain ⟨k,hk⟩ := hs
        have hsum : p.1+2+(r.1+2)=7 := by omega
        have hpv : p.1=0 ∨ p.1=1 := by omega
        rcases hpv with hpv | hpv
        · have hrv : r.1=3 := by omega
          norm_num [hpv,hrv] at h
        · have hrv : r.1=2 := by omega
          norm_num [hpv,hrv] at h
      · obtain ⟨k,hk⟩ := hs
        have hsum : p.1+2+(r.1+2)=8 := by omega
        have hpv : p.1=1 := by omega
        have hrv : r.1=3 := by omega
        norm_num [hpv,hrv] at h

end BooleanQ2.DanusTransitive
