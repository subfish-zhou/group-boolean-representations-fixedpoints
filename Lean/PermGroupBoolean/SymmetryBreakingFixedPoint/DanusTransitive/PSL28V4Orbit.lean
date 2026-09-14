import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PSL28Stabilizer

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section
local instance v4OrbitFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance v4OrbitDecidableEqF8 : DecidableEq F8 := Classical.decEq _

private theorem card_F8_probe : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem char2_probe : (2 : F8) = 0 := CharP.cast_eq_zero F8 2

private theorem sq_eq_self_iff_probe (x : F8) : x^2 = x ↔ x=0 ∨ x=1 := by
  rw [pow_two]
  constructor
  · intro h
    have : x * (x-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp this with h|h
    · exact Or.inl h
    · right
      exact sub_eq_zero.mp h
  · rintro (rfl|rfl) <;> simp

private theorem sq_eq_one_probe (x : F8) (h : x^2=1) : x=1 := by
  rcases sq_eq_one_iff.mp h with h|h
  · exact h
  · have hneg : (-1:F8)=1 := neg_eq_of_add_eq_zero_left (by
      simpa only [one_add_one_eq_two] using char2_probe)
    exact h.trans hneg

private theorem b_facts_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    (a:F8)^2 ≠ 0 ∧ (a:F8)^2 ≠ 1 ∧ (a:F8)^2 ≠ (a:F8) ∧
      (a:F8)^2 ≠ (a:F8)^4 := by
  have ha0 : (a:F8) ≠ 0 := Units.ne_zero a
  refine ⟨pow_ne_zero 2 ha0, ?_, ?_, ?_⟩
  · exact fun h => ha1 (sq_eq_one_probe (a:F8) h)
  · intro h
    exact (sq_eq_self_iff_probe (a:F8)).mp h |>.elim ha0 ha1
  · intro h
    have hs : ((a:F8)^2)^2 = (a:F8)^2 := by
      calc
        ((a:F8)^2)^2 = (a:F8)^4 := by ring
        _ = (a:F8)^2 := h.symm
    rcases (sq_eq_self_iff_probe ((a:F8)^2)).mp hs with h0|h1
    · exact pow_ne_zero 2 ha0 h0
    · exact ha1 (sq_eq_one_probe (a:F8) h1)

private theorem swapZero_apply_probe (a : F8ˣ) (z : F8) (hz : z ≠ 0) :
    psl28WeightFourSwapZero a (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some ((a:F8) * z⁻¹)) := by
  simp [psl28WeightFourSwapZero, psl28Relabel, psl28Dilation,
    psl28Inversion_some_of_ne_zero, hz]

private theorem swapOne_apply_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1)
    (z : F8) (hz : z+1 ≠ 0) :
    psl28WeightFourSwapOne a ha1 (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some (((a:F8)+1)*(z+1)⁻¹+1)) := by
  simp [psl28WeightFourSwapOne, psl28Relabel, psl28Translation,
    psl28Dilation, psl28Inversion_some_of_ne_zero, hz]



private theorem PSL28_eq_of_agree_standard_three_probe
    (g h : Equiv.Perm (Fin 9)) (hg : g ∈ PSL28Natural) (hh : h ∈ PSL28Natural)
    (hinf : g (psl28LineEquivFin9 none) = h (psl28LineEquivFin9 none))
    (hzero : g (psl28LineEquivFin9 (some 0)) = h (psl28LineEquivFin9 (some 0)))
    (hone : g (psl28LineEquivFin9 (some 1)) = h (psl28LineEquivFin9 (some 1))) :
    g=h := by
  have hq : g⁻¹*h ∈ PSL28Natural := PSL28Natural.mul_mem (PSL28Natural.inv_mem hg) hh
  have hqi : (g⁻¹*h) (psl28LineEquivFin9 none) = psl28LineEquivFin9 none := by
    simp only [Equiv.Perm.mul_apply]
    rw [← hinf]
    simp
  have hqz : (g⁻¹*h) (psl28LineEquivFin9 (some 0)) = psl28LineEquivFin9 (some 0) := by
    simp only [Equiv.Perm.mul_apply]
    rw [← hzero]
    simp
  have hqo : (g⁻¹*h) (psl28LineEquivFin9 (some 1)) = psl28LineEquivFin9 (some 1) := by
    simp only [Equiv.Perm.mul_apply]
    rw [← hone]
    simp
  have := PSL28Natural_fixing_three_points_eq_one (g⁻¹*h) hq hqi hqz hqo
  apply inv_mul_eq_one.mp
  exact this

private theorem swapZero_sq_probe (a : F8ˣ) :
    psl28WeightFourSwapZero a * psl28WeightFourSwapZero a = 1 := by
  apply PSL28Natural_fixing_three_points_eq_one
  · exact PSL28Natural.mul_mem (psl28WeightFourSwapZero_mem a)
      (psl28WeightFourSwapZero_mem a)
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapZero_on_fourSet a).1,
      (psl28WeightFourSwapZero_on_fourSet a).2.1]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapZero_on_fourSet a).2.1,
      (psl28WeightFourSwapZero_on_fourSet a).1]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.1,
      (psl28WeightFourSwapZero_on_fourSet a).2.2.2]

private theorem swapOne_sq_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    psl28WeightFourSwapOne a ha1 * psl28WeightFourSwapOne a ha1 = 1 := by
  apply PSL28Natural_fixing_three_points_eq_one
  · exact PSL28Natural.mul_mem (psl28WeightFourSwapOne_mem a ha1)
      (psl28WeightFourSwapOne_mem a ha1)
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).2.1]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).1]

private theorem swaps_comm_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    psl28WeightFourSwapZero a * psl28WeightFourSwapOne a ha1 =
      psl28WeightFourSwapOne a ha1 * psl28WeightFourSwapZero a := by
  apply PSL28_eq_of_agree_standard_three_probe
  · exact PSL28Natural.mul_mem (psl28WeightFourSwapZero_mem a)
      (psl28WeightFourSwapOne_mem a ha1)
  · exact PSL28Natural.mul_mem (psl28WeightFourSwapOne_mem a ha1)
      (psl28WeightFourSwapZero_mem a)
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1,
      (psl28WeightFourSwapZero_on_fourSet a).2.2.1,
      (psl28WeightFourSwapZero_on_fourSet a).1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1,
      (psl28WeightFourSwapZero_on_fourSet a).2.2.2,
      (psl28WeightFourSwapZero_on_fourSet a).2.1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).1]
  · simp only [Equiv.Perm.mul_apply]
    rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1,
      (psl28WeightFourSwapZero_on_fourSet a).1,
      (psl28WeightFourSwapZero_on_fourSet a).2.2.1,
      (psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]



private theorem swapZero_not_fix_b_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    psl28WeightFourSwapZero a (psl28LineEquivFin9 (some ((a:F8)^2))) ≠
      psl28LineEquivFin9 (some ((a:F8)^2)) := by
  intro h
  have hb0 := (b_facts_probe a ha1).1
  rw [swapZero_apply_probe a _ hb0] at h
  have he : (a:F8)*((a:F8)^2)⁻¹ = (a:F8)^2 := by
    simpa using psl28LineEquivFin9.injective h
  have ha0 : (a:F8) ≠ 0 := Units.ne_zero a
  field_simp at he
  have ha8 : (a:F8)^8=(a:F8) := by rw [← card_F8_probe, FiniteField.pow_card]
  have he6 : (a:F8)^6=1 := by
    calc
      (a:F8)^6 = ((a:F8)^3)^2 := by ring
      _ = 1^2 := by rw [← he]
      _ = 1 := by simp
  have ha2 : (a:F8)^2=(a:F8) := by
    calc
      (a:F8)^2 = (a:F8)^6 * (a:F8)^2 := by rw [he6]; simp
      _ = (a:F8)^8 := by ring
      _ = (a:F8) := ha8
  exact (b_facts_probe a ha1).2.2.1 ha2

private theorem swapOne_not_fix_b_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    psl28WeightFourSwapOne a ha1 (psl28LineEquivFin9 (some ((a:F8)^2))) ≠
      psl28LineEquivFin9 (some ((a:F8)^2)) := by
  intro h
  have hb1 : (a:F8)^2+1 ≠ 0 := by
    intro e
    have : (a:F8)^2=1 := by
      linear_combination e - char2_probe
    exact (b_facts_probe a ha1).2.1 this
  rw [swapOne_apply_probe a ha1 _ hb1] at h
  have he : ((a:F8)+1)*((a:F8)^2+1)⁻¹+1 = (a:F8)^2 := by
    simpa using psl28LineEquivFin9.injective h
  have ha0 : (a:F8) ≠ 0 := Units.ne_zero a
  have ha4 : (a:F8)^4=(a:F8) := by
    field_simp at he
    have htwo : (2:F8)=0 := char2_probe
    linear_combination he - htwo - ((a:F8)^2) * htwo +
      (-(a:F8)+(a:F8)^2+(a:F8)^4) * htwo
  have ha8 : (a:F8)^8=(a:F8) := by rw [← card_F8_probe, FiniteField.pow_card]
  have ha2 : (a:F8)^2=(a:F8) := by
    calc
      (a:F8)^2 = ((a:F8)^4)^2 := by rw [ha4]
      _ = (a:F8)^8 := by ring
      _ = (a:F8) := ha8
  exact (b_facts_probe a ha1).2.2.1 ha2



private theorem swapProduct_not_fix_b_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    (psl28WeightFourSwapZero a * psl28WeightFourSwapOne a ha1)
        (psl28LineEquivFin9 (some ((a:F8)^2))) ≠
      psl28LineEquivFin9 (some ((a:F8)^2)) := by
  intro h
  have hb1 : (a:F8)^2+1 ≠ 0 := by
    intro e
    have hs : (a:F8)^2=1 := by linear_combination e - char2_probe
    exact (b_facts_probe a ha1).2.1 hs
  have ha01 : (a:F8)+1 ≠ 0 := by
    intro e
    apply ha1
    have := eq_neg_of_add_eq_zero_left e
    have hneg : (-1:F8)=1 := neg_eq_of_add_eq_zero_left (by
      simpa only [one_add_one_eq_two] using char2_probe)
    exact this.trans hneg
  let w : F8 := ((a:F8)+1)*((a:F8)^2+1)⁻¹+1
  have hw : w=(a:F8)*((a:F8)+1)⁻¹ := by
    dsimp [w]
    field_simp
    have htwo : (2:F8)=0 := char2_probe
    linear_combination ((a:F8)+1) * htwo + ((a:F8)^2) * htwo
  have hw0 : w ≠ 0 := by rw [hw]; exact mul_ne_zero (Units.ne_zero a) (inv_ne_zero ha01)
  simp only [Equiv.Perm.mul_apply] at h
  rw [swapOne_apply_probe a ha1 _ hb1, swapZero_apply_probe a w hw0] at h
  have he : (a:F8)*w⁻¹=(a:F8)^2 := by
    simpa using psl28LineEquivFin9.injective h
  have hout : (a:F8)*w⁻¹=(a:F8)+1 := by
    rw [hw]
    field_simp
  have ha2add : (a:F8)^2=(a:F8)+1 := he.symm.trans hout
  have ha3 : (a:F8)^3=1 := by
    have htwo : (2:F8)=0 := char2_probe
    calc
      (a:F8)^3 = (a:F8)*((a:F8)^2) := by ring
      _ = (a:F8)*((a:F8)+1) := by rw [ha2add]
      _ = (a:F8)^2+(a:F8) := by ring
      _ = 1 := by
        rw [ha2add]
        linear_combination htwo + ((a:F8)-1) * htwo
  have ha8 : (a:F8)^8=(a:F8) := by rw [← card_F8_probe, FiniteField.pow_card]
  have ha6 : (a:F8)^6=1 := by rw [show (a:F8)^6=((a:F8)^3)^2 by ring, ha3]; simp
  have ha2 : (a:F8)^2=(a:F8) := by
    calc
      (a:F8)^2 = (a:F8)^6*(a:F8)^2 := by rw [ha6]; simp
      _ = (a:F8)^8 := by ring
      _ = (a:F8) := ha8
  exact (b_facts_probe a ha1).2.2.1 ha2



def psl28NormalizedFourFin (a : F8) : Finset (Fin 9) :=
  {psl28LineEquivFin9 none, psl28LineEquivFin9 (some 0),
    psl28LineEquivFin9 (some 1), psl28LineEquivFin9 (some a)}

def psl28WeightFourV4Fin (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    Finset (Equiv.Perm (Fin 9)) :=
  {1, psl28WeightFourSwapZero a, psl28WeightFourSwapOne a ha1,
    psl28WeightFourSwapZero a * psl28WeightFourSwapOne a ha1}

def psl28WeightFourV4Orbit (a : F8ˣ) (ha1 : (a:F8) ≠ 1) : Finset (Fin 9) :=
  (psl28WeightFourV4Fin a ha1).image
    (fun g => g (psl28LineEquivFin9 (some ((a:F8)^2))))

private theorem nucleus_facts_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    (a:F8)^4 ≠ 0 ∧ (a:F8)^4 ≠ 1 ∧ (a:F8)^4 ≠ (a:F8) := by
  have ha0 : (a:F8) ≠ 0 := Units.ne_zero a
  refine ⟨pow_ne_zero 4 ha0, ?_, ?_⟩
  · intro h
    apply ha1
    have ha8 : (a:F8)^8=(a:F8) := by rw [← card_F8_probe, FiniteField.pow_card]
    calc
      (a:F8) = (a:F8)^8 := ha8.symm
      _ = ((a:F8)^4)^2 := by ring
      _ = 1 := by rw [h]; simp
  · intro h
    have ha8 : (a:F8)^8=(a:F8) := by rw [← card_F8_probe, FiniteField.pow_card]
    have ha2 : (a:F8)^2=(a:F8) := by
      calc
        (a:F8)^2 = ((a:F8)^4)^2 := by rw [h]
        _ = (a:F8)^8 := by ring
        _ = (a:F8) := ha8
    exact (b_facts_probe a ha1).2.2.1 ha2

private theorem fourFin_card_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    (psl28NormalizedFourFin (a:F8)).card=4 := by
  have ha0 : (0:F8) ≠ (a:F8) := (Units.ne_zero a).symm
  have ha1' : (1:F8) ≠ (a:F8) := ha1.symm
  simp [psl28NormalizedFourFin, ha0, ha1']

private theorem residual_card_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    ((Finset.univ \ psl28NormalizedFourFin (a:F8)) \
      {psl28LineEquivFin9 (some ((a:F8)^4))}).card=4 := by
  have hn := nucleus_facts_probe a ha1
  have hnmem : psl28LineEquivFin9 (some ((a:F8)^4)) ∉ psl28NormalizedFourFin (a:F8) := by
    simp [psl28NormalizedFourFin, hn.1, hn.2.1, hn.2.2]
  have hncomp : psl28LineEquivFin9 (some ((a:F8)^4)) ∈
      Finset.univ \ psl28NormalizedFourFin (a:F8) := by simp [hnmem]
  rw [Finset.card_sdiff_of_subset
    (s := {psl28LineEquivFin9 (some ((a:F8)^4))})
    (t := Finset.univ \ psl28NormalizedFourFin (a:F8))
    (by exact Finset.singleton_subset_iff.mpr hncomp)]
  rw [Finset.card_sdiff_of_subset (s := psl28NormalizedFourFin (a:F8))
    (t := Finset.univ) (by exact Finset.subset_univ _), Finset.card_univ]
  rw [show Fintype.card (Fin 9)=9 by simp, fourFin_card_probe a ha1]
  simp

private theorem v4Orbit_card_probe (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    (psl28WeightFourV4Orbit a ha1).card=4 := by
  let p := psl28LineEquivFin9 (some ((a:F8)^2))
  let s := psl28WeightFourSwapZero a
  let t := psl28WeightFourSwapOne a ha1
  have hs (x : Fin 9) : s (s x)=x := by
    have h := Equiv.congr_fun (swapZero_sq_probe a) x
    simpa [s, Equiv.Perm.mul_apply] using h
  have ht (x : Fin 9) : t (t x)=x := by
    have h := Equiv.congr_fun (swapOne_sq_probe a ha1) x
    simpa [t, Equiv.Perm.mul_apply] using h
  have hcomm (x : Fin 9) : s (t x)=t (s x) := by
    have h := Equiv.congr_fun (swaps_comm_probe a ha1) x
    simpa [s,t,Equiv.Perm.mul_apply] using h
  have h01 : p ≠ s p := by
    intro h
    exact swapZero_not_fix_b_probe a ha1 (by simpa [p,s] using h.symm)
  have h02 : p ≠ t p := by
    intro h
    exact swapOne_not_fix_b_probe a ha1 (by simpa [p,t] using h.symm)
  have h03 : p ≠ s (t p) := by
    intro h
    exact swapProduct_not_fix_b_probe a ha1
      (by simpa [p,s,t,Equiv.Perm.mul_apply] using h.symm)
  have h12 : s p ≠ t p := by
    intro h
    apply h03
    have := congrArg s h
    simpa [hs] using this
  have h13 : s p ≠ s (t p) := s.injective.ne h02
  have h23 : t p ≠ s (t p) := by
    intro h
    apply h01
    have hh := congrArg t h
    rw [ht, hcomm, ht] at hh
    exact hh
  simp [psl28WeightFourV4Orbit, psl28WeightFourV4Fin, p, s, t, Equiv.Perm.mul_apply,
    h01, h02, h03, h12, h13, h23]



theorem PSL28Natural_v4Orbit_eq_normalized_residual
    (a : F8ˣ) (ha1 : (a:F8) ≠ 1) :
    psl28WeightFourV4Orbit a ha1 =
      (Finset.univ \ psl28NormalizedFourFin (a:F8)) \
        {psl28LineEquivFin9 (some ((a:F8)^4))} := by
  let p := psl28LineEquivFin9 (some ((a:F8)^2))
  let n := psl28LineEquivFin9 (some ((a:F8)^4))
  let s := psl28WeightFourSwapZero a
  let t := psl28WeightFourSwapOne a ha1
  have hs (x : Fin 9) : s (s x)=x := by
    have h := Equiv.congr_fun (swapZero_sq_probe a) x
    simpa [s, Equiv.Perm.mul_apply] using h
  have ht (x : Fin 9) : t (t x)=x := by
    have h := Equiv.congr_fun (swapOne_sq_probe a ha1) x
    simpa [t, Equiv.Perm.mul_apply] using h
  have hsforward : ∀ x, x ∈ psl28NormalizedFourFin (a:F8) →
      s x ∈ psl28NormalizedFourFin (a:F8) := by
    intro x hx
    simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl|rfl
    · rw [(psl28WeightFourSwapZero_on_fourSet a).1]; simp
    · rw [(psl28WeightFourSwapZero_on_fourSet a).2.1]; simp
    · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
    · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
  have hsp : ∀ x, x ∈ psl28NormalizedFourFin (a:F8) ↔ s x ∈ psl28NormalizedFourFin (a:F8) := by
    intro x
    constructor
    · exact hsforward x
    · intro hx
      rw [← hs x]
      exact hsforward (s x) hx
  have htforward : ∀ x, x ∈ psl28NormalizedFourFin (a:F8) →
      t x ∈ psl28NormalizedFourFin (a:F8) := by
    intro x hx
    simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl|rfl
    · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1]; simp
    · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1]; simp
    · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1]; simp
    · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]; simp
  have htp : ∀ x, x ∈ psl28NormalizedFourFin (a:F8) ↔ t x ∈ psl28NormalizedFourFin (a:F8) := by
    intro x
    constructor
    · exact htforward x
    · intro hx
      rw [← ht x]
      exact htforward (t x) hx
  have hp : p ∉ psl28NormalizedFourFin (a:F8) := by
    have hb := b_facts_probe a ha1
    simp [p, psl28NormalizedFourFin, hb.1, hb.2.1, hb.2.2.1]
  have hpn : p ≠ n := by
    simpa [p,n] using (b_facts_probe a ha1).2.2.2
  have hsn : s n=n := by
    simpa [s,n] using (psl28WeightFour_klein_generators_fix_nucleus a ha1).1
  have htn : t n=n := by
    simpa [t,n] using (psl28WeightFour_klein_generators_fix_nucleus a ha1).2
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [psl28WeightFourV4Orbit, Finset.mem_image] at hx
    obtain ⟨g,hg,rfl⟩ := hx
    simp only [psl28WeightFourV4Fin, Finset.mem_insert, Finset.mem_singleton] at hg
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rcases hg with rfl|rfl|rfl|rfl
    · simpa [p,n] using And.intro hp hpn
    · refine ⟨fun h => hp ((hsp p).mpr h), ?_⟩
      intro h
      apply hpn
      exact s.injective (h.trans hsn.symm)
    · refine ⟨fun h => hp ((htp p).mpr h), ?_⟩
      intro h
      apply hpn
      exact t.injective (h.trans htn.symm)
    · simp only [Equiv.Perm.mul_apply]
      refine ⟨fun h => hp ((htp p).mpr ((hsp (t p)).mpr h)), ?_⟩
      intro h
      apply hpn
      have htp' : t p = n := s.injective (h.trans hsn.symm)
      exact t.injective (htp'.trans htn.symm)
  · rw [residual_card_probe a ha1, v4Orbit_card_probe a ha1]

/-- Every displayed Klein element preserves the normalized four-set. -/
private theorem v4Fin_preserves_normalized_fourFin
    (a : F8ˣ) (ha1 : (a:F8) ≠ 1) (g : Equiv.Perm (Fin 9))
    (hg : g ∈ psl28WeightFourV4Fin a ha1) (z : Fin 9) :
    z ∈ psl28NormalizedFourFin (a:F8) ↔
      g z ∈ psl28NormalizedFourFin (a:F8) := by
  simp only [psl28WeightFourV4Fin, Finset.mem_insert,
    Finset.mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · simp
  · let s := psl28WeightFourSwapZero a
    have hs (w : Fin 9) : s (s w) = w := by
      simpa [s, Equiv.Perm.mul_apply] using
        Equiv.congr_fun (swapZero_sq_probe a) w
    have hforward (w : Fin 9)
        (hw : w ∈ psl28NormalizedFourFin (a:F8)) :
        s w ∈ psl28NormalizedFourFin (a:F8) := by
      simp only [psl28NormalizedFourFin, Finset.mem_insert,
        Finset.mem_singleton] at hw ⊢
      rcases hw with rfl|rfl|rfl|rfl
      · rw [(psl28WeightFourSwapZero_on_fourSet a).1]; simp
      · rw [(psl28WeightFourSwapZero_on_fourSet a).2.1]; simp
      · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
      · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
    constructor
    · exact hforward z
    · intro hz
      rw [← hs z]
      exact hforward (s z) hz
  · let t := psl28WeightFourSwapOne a ha1
    have ht (w : Fin 9) : t (t w) = w := by
      simpa [t, Equiv.Perm.mul_apply] using
        Equiv.congr_fun (swapOne_sq_probe a ha1) w
    have hforward (w : Fin 9)
        (hw : w ∈ psl28NormalizedFourFin (a:F8)) :
        t w ∈ psl28NormalizedFourFin (a:F8) := by
      simp only [psl28NormalizedFourFin, Finset.mem_insert,
        Finset.mem_singleton] at hw ⊢
      rcases hw with rfl|rfl|rfl|rfl
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]; simp
    constructor
    · exact hforward z
    · intro hz
      rw [← ht z]
      exact hforward (t z) hz
  · constructor
    · intro hz
      simp only [Equiv.Perm.mul_apply, psl28NormalizedFourFin,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl|rfl|rfl|rfl
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1,
          (psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1,
          (psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1,
          (psl28WeightFourSwapZero_on_fourSet a).1]; simp
      · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2,
          (psl28WeightFourSwapZero_on_fourSet a).2.1]; simp
    · intro hz
      have hsq : (psl28WeightFourSwapZero a *
          psl28WeightFourSwapOne a ha1)
          ((psl28WeightFourSwapZero a *
            psl28WeightFourSwapOne a ha1) z) = z := by
        let s := psl28WeightFourSwapZero a
        let t := psl28WeightFourSwapOne a ha1
        have hp : (s*t)*(s*t) = 1 := by
          calc
            (s*t)*(s*t) = s*(t*s)*t := by group
            _ = s*(s*t)*t := by rw [swaps_comm_probe a ha1]
            _ = (s*s)*(t*t) := by group
            _ = 1 := by
              rw [show s*s=1 by exact swapZero_sq_probe a,
                show t*t=1 by exact swapOne_sq_probe a ha1]
              simp
        simpa [s, t, Equiv.Perm.mul_apply] using Equiv.congr_fun hp z
      rw [← hsq]
      apply (show _ from ?_)
      simp only [Equiv.Perm.mul_apply, psl28NormalizedFourFin,
        Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h|h|h|h
      · rw [h, (psl28WeightFourSwapOne_on_fourSet a ha1).1,
          (psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
      · rw [h, (psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1,
          (psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
      · rw [h, (psl28WeightFourSwapOne_on_fourSet a ha1).2.1,
          (psl28WeightFourSwapZero_on_fourSet a).1]; simp
      · rw [h, (psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2,
          (psl28WeightFourSwapZero_on_fourSet a).2.1]; simp

/-- The four displayed Klein elements act transitively on the four points left
once the normalized four-set and its nucleus have been removed.  The returned
transporter is explicitly recorded as preserving the source block. -/
theorem PSL28Natural_v4_transitive_on_normalized_residual
    (a : F8ˣ) (ha1 : (a:F8) ≠ 1) (x y : Fin 9)
    (hx : x ∈ (Finset.univ \ psl28NormalizedFourFin (a:F8)) \
      {psl28LineEquivFin9 (some ((a:F8)^4))})
    (hy : y ∈ (Finset.univ \ psl28NormalizedFourFin (a:F8)) \
      {psl28LineEquivFin9 (some ((a:F8)^4))}) :
    ∃ v : Equiv.Perm (Fin 9), v ∈ PSL28Natural ∧ v x = y ∧
      ∀ z, z ∈ psl28NormalizedFourFin (a:F8) ↔
        v z ∈ psl28NormalizedFourFin (a:F8) := by
  have hxo : x ∈ psl28WeightFourV4Orbit a ha1 := by
    rw [PSL28Natural_v4Orbit_eq_normalized_residual a ha1]
    exact hx
  have hyo : y ∈ psl28WeightFourV4Orbit a ha1 := by
    rw [PSL28Natural_v4Orbit_eq_normalized_residual a ha1]
    exact hy
  simp only [psl28WeightFourV4Orbit, Finset.mem_image] at hxo hyo
  obtain ⟨gx, hgx, hxp⟩ := hxo
  obtain ⟨gy, hgy, hyp⟩ := hyo
  let v := gy * gx⁻¹
  have hmem (g : Equiv.Perm (Fin 9))
      (hg : g ∈ psl28WeightFourV4Fin a ha1) : g ∈ PSL28Natural := by
    simp only [psl28WeightFourV4Fin, Finset.mem_insert,
      Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact PSL28Natural.one_mem
    · exact psl28WeightFourSwapZero_mem a
    · exact psl28WeightFourSwapOne_mem a ha1
    · exact PSL28Natural.mul_mem (psl28WeightFourSwapZero_mem a)
        (psl28WeightFourSwapOne_mem a ha1)
  refine ⟨v, PSL28Natural.mul_mem (hmem gy hgy)
    (PSL28Natural.inv_mem (hmem gx hgx)), ?_, ?_⟩
  · rw [← hyp, ← hxp]
    simp [v]
  · intro z
    have hxinv : gx⁻¹ z ∈ psl28NormalizedFourFin (a:F8) ↔
        z ∈ psl28NormalizedFourFin (a:F8) := by
      simpa using v4Fin_preserves_normalized_fourFin a ha1 gx hgx (gx⁻¹ z)
    simp only [v, Equiv.Perm.mul_apply]
    exact hxinv.symm.trans
      (v4Fin_preserves_normalized_fourFin a ha1 gy hgy (gx⁻¹ z))

/-- The same two displayed Klein generators are also transitive on the
normalized four-set itself; the witness preserves that four-set. -/
theorem PSL28Natural_v4_transitive_on_normalized_fourFin
    (a : F8ˣ) (ha1 : (a:F8) ≠ 1) (x y : Fin 9)
    (hx : x ∈ psl28NormalizedFourFin (a:F8))
    (hy : y ∈ psl28NormalizedFourFin (a:F8)) :
    ∃ v : Equiv.Perm (Fin 9), v ∈ PSL28Natural ∧ v x = y ∧
      ∀ z, z ∈ psl28NormalizedFourFin (a:F8) ↔
        v z ∈ psl28NormalizedFourFin (a:F8) := by
  let s := psl28WeightFourSwapZero a
  let t := psl28WeightFourSwapOne a ha1
  have hs : s ∈ PSL28Natural := psl28WeightFourSwapZero_mem a
  have ht : t ∈ PSL28Natural := psl28WeightFourSwapOne_mem a ha1
  have hst : s * t ∈ PSL28Natural := PSL28Natural.mul_mem hs ht
  have hsS := v4Fin_preserves_normalized_fourFin a ha1 s
    (by simp [s, psl28WeightFourV4Fin])
  have htS := v4Fin_preserves_normalized_fourFin a ha1 t
    (by simp [t, psl28WeightFourV4Fin])
  have hstS := v4Fin_preserves_normalized_fourFin a ha1 (s*t)
    (by simp [s, t, psl28WeightFourV4Fin])
  simp only [psl28NormalizedFourFin, Finset.mem_insert,
    Finset.mem_singleton] at hx hy
  let inf := psl28LineEquivFin9 none
  obtain ⟨ux, huxG, hux, huxS⟩ : ∃ u : Equiv.Perm (Fin 9),
      u ∈ PSL28Natural ∧ u x = inf ∧ ∀ z,
        z ∈ psl28NormalizedFourFin (a:F8) ↔
          u z ∈ psl28NormalizedFourFin (a:F8) := by
    rcases hx with hx|hx|hx|hx
    · exact ⟨1, PSL28Natural.one_mem, by simpa [inf, hx], by simp⟩
    · refine ⟨s, hs, ?_, hsS⟩
      rw [hx]
      exact (psl28WeightFourSwapZero_on_fourSet a).2.1
    · refine ⟨t, ht, ?_, htS⟩
      rw [hx]
      exact (psl28WeightFourSwapOne_on_fourSet a ha1).2.1
    · refine ⟨s*t, hst, ?_, hstS⟩
      rw [hx]
      simp only [s,t,Equiv.Perm.mul_apply]
      rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2,
        (psl28WeightFourSwapZero_on_fourSet a).2.1]
  obtain ⟨uy, huyG, huy, huyS⟩ : ∃ u : Equiv.Perm (Fin 9),
      u ∈ PSL28Natural ∧ u y = inf ∧ ∀ z,
        z ∈ psl28NormalizedFourFin (a:F8) ↔
          u z ∈ psl28NormalizedFourFin (a:F8) := by
    rcases hy with hy|hy|hy|hy
    · exact ⟨1, PSL28Natural.one_mem, by simpa [inf, hy], by simp⟩
    · refine ⟨s, hs, ?_, hsS⟩
      rw [hy]
      exact (psl28WeightFourSwapZero_on_fourSet a).2.1
    · refine ⟨t, ht, ?_, htS⟩
      rw [hy]
      exact (psl28WeightFourSwapOne_on_fourSet a ha1).2.1
    · refine ⟨s*t, hst, ?_, hstS⟩
      rw [hy]
      simp only [s,t,Equiv.Perm.mul_apply]
      rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2,
        (psl28WeightFourSwapZero_on_fourSet a).2.1]
  refine ⟨uy⁻¹ * ux, PSL28Natural.mul_mem (PSL28Natural.inv_mem huyG) huxG,
    ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hux, ← huy]
    simp
  · intro z
    have hyinv : uy⁻¹ (ux z) ∈ psl28NormalizedFourFin (a:F8) ↔
        ux z ∈ psl28NormalizedFourFin (a:F8) := by
      simpa using huyS (uy⁻¹ (ux z))
    simp only [Equiv.Perm.mul_apply]
    exact (huxS z).trans hyinv.symm

end
end BooleanFixedPointSymmetry.DanusTransitive
