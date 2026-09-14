import PermGroupBoolean.Q2fpf.L03PSL28Frobenius


open PermGroupBoolean
namespace Q2CloseoutPSL28Internal
noncomputable section
local instance stabilizerFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance stabilizerDecidableEqF8 : DecidableEq F8 := Classical.decEq _

private theorem pairSum_eq_of_triple_finset_eq
    {x y z X Y Z : F8} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hset : ({X,Y,Z} : Finset F8) = {x,y,z}) :
    X*Y+X*Z+Y*Z = x*y+x*z+y*z := by
  let p (t : F8) : Polynomial F8 := Polynomial.X + Polynomial.C t
  have hp : p X * p Y * p Z = p x * p y * p z := by
    have := congrArg (fun S : Finset F8 => ∏ t ∈ S, p t) hset
    simpa [p, hXY, hXZ, hYZ, hxy, hxz, hyz, mul_assoc] using this
  have hexpand (A B C : F8) :
      p A * p B * p C = Polynomial.X ^ 3 +
        Polynomial.C A * Polynomial.X ^ 2 +
        Polynomial.C B * Polynomial.X ^ 2 +
        Polynomial.C C * Polynomial.X ^ 2 +
        Polynomial.C A * Polynomial.C B * Polynomial.X +
        Polynomial.C A * Polynomial.C C * Polynomial.X +
        Polynomial.C B * Polynomial.C C * Polynomial.X +
        Polynomial.C A * Polynomial.C B * Polynomial.C C := by
    dsimp [p]
    ring
  rw [hexpand, hexpand] at hp
  have hc := congrArg (fun q : Polynomial F8 => q.coeff 1) hp
  simpa using hc

private def normalizedFourSet (a : F8) : Finset PSL28ProjectiveLine :=
  {none, some 0, some 1, some a}

private theorem card_F8_stabilizer : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

theorem PSL28Natural_normalized_fourSet_stabilizer_fixes_nucleus
    (a : F8ˣ) (ha1 : (a : F8) ≠ 1)
    (g : Equiv.Perm (Fin 9)) (hg : g ∈ PSL28Natural)
    (hstab : ∀ z : PSL28ProjectiveLine,
      z ∈ normalizedFourSet (a : F8) ↔
      psl28LineEquivFin9.symm (g (psl28LineEquivFin9 z)) ∈
        normalizedFourSet (a : F8)) :
    g (psl28LineEquivFin9 (some ((a : F8)^4))) =
      psl28LineEquivFin9 (some ((a : F8)^4)) := by
  let inf := psl28LineEquivFin9 none
  let zero := psl28LineEquivFin9 (some 0)
  let one := psl28LineEquivFin9 (some 1)
  let aa := psl28LineEquivFin9 (some (a : F8))
  let nuc := psl28LineEquivFin9 (some ((a : F8)^4))
  have hgin : g inf = inf ∨ g inf = zero ∨ g inf = one ∨ g inf = aa := by
    have h := (hstab none).mp (by simp [normalizedFourSet])
    simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · left
      calc g inf = psl28LineEquivFin9 (psl28LineEquivFin9.symm (g inf)) := by simp
        _ = inf := by simpa [inf] using congrArg psl28LineEquivFin9 h
    · right; left
      calc g inf = psl28LineEquivFin9 (psl28LineEquivFin9.symm (g inf)) := by simp
        _ = zero := by simpa [zero] using congrArg psl28LineEquivFin9 h
    · right; right; left
      calc g inf = psl28LineEquivFin9 (psl28LineEquivFin9.symm (g inf)) := by simp
        _ = one := by simpa [one] using congrArg psl28LineEquivFin9 h
    · right; right; right
      calc g inf = psl28LineEquivFin9 (psl28LineEquivFin9.symm (g inf)) := by simp
        _ = aa := by simpa [aa] using congrArg psl28LineEquivFin9 h
  obtain ⟨v, hvG, hvinf, hvnuc, hvfour⟩ :
      ∃ v : Equiv.Perm (Fin 9), v ∈ PSL28Natural ∧ v (g inf) = inf ∧
        v nuc = nuc ∧
        ∀ z : PSL28ProjectiveLine, z ∈ normalizedFourSet (a : F8) →
          psl28LineEquivFin9.symm (v (psl28LineEquivFin9 z)) ∈
            normalizedFourSet (a : F8) := by
    rcases hgin with hi|h0|h1|ha
    · refine ⟨1, PSL28Natural.one_mem, by simpa [hi], by simp, ?_⟩
      intro z hz; simpa using hz
    · let v := psl28WeightFourSwapZero a
      refine ⟨v, psl28WeightFourSwapZero_mem a, ?_, ?_, ?_⟩
      · rw [h0]
        exact (psl28WeightFourSwapZero_on_fourSet a).2.1
      · exact (psl28WeightFour_klein_generators_fix_nucleus a ha1).1
      · intro z hz
        simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl|rfl|rfl|rfl
        · rw [(psl28WeightFourSwapZero_on_fourSet a).1]; simp
        · rw [(psl28WeightFourSwapZero_on_fourSet a).2.1]; simp
        · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
        · rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
    · let v := psl28WeightFourSwapOne a ha1
      refine ⟨v, psl28WeightFourSwapOne_mem a ha1, ?_, ?_, ?_⟩
      · rw [h1]
        exact (psl28WeightFourSwapOne_on_fourSet a ha1).2.1
      · exact (psl28WeightFour_klein_generators_fix_nucleus a ha1).2
      · intro z hz
        simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl|rfl|rfl|rfl
        · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1]; simp
        · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1]; simp
        · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1]; simp
        · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]; simp
    · let vz := psl28WeightFourSwapZero a
      let vo := psl28WeightFourSwapOne a ha1
      let v := vz * vo
      refine ⟨v, PSL28Natural.mul_mem (psl28WeightFourSwapZero_mem a)
        (psl28WeightFourSwapOne_mem a ha1), ?_, ?_, ?_⟩
      · rw [ha]
        simp only [v, vz, vo, Equiv.Perm.mul_apply]
        rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2,
          (psl28WeightFourSwapZero_on_fourSet a).2.1]
      · simp only [v, vz, vo, Equiv.Perm.mul_apply]
        rw [(psl28WeightFour_klein_generators_fix_nucleus a ha1).2,
          (psl28WeightFour_klein_generators_fix_nucleus a ha1).1]
      · intro z hz
        have hvo : psl28LineEquivFin9.symm (vo (psl28LineEquivFin9 z)) ∈
            normalizedFourSet (a : F8) := by
          simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl|rfl|rfl|rfl
          · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).1]; simp
          · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.1]; simp
          · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.1]; simp
          · rw [(psl28WeightFourSwapOne_on_fourSet a ha1).2.2.2]; simp
        simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at hvo ⊢
        rcases hvo with h|h|h|h
        · have he : vo (psl28LineEquivFin9 z) = psl28LineEquivFin9 none := by
            simpa using congrArg psl28LineEquivFin9 h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet a).1]; simp
        · have he : vo (psl28LineEquivFin9 z) = psl28LineEquivFin9 (some 0) := by
            simpa using congrArg psl28LineEquivFin9 h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet a).2.1]; simp
        · have he : vo (psl28LineEquivFin9 z) = psl28LineEquivFin9 (some 1) := by
            simpa using congrArg psl28LineEquivFin9 h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.1]; simp
        · have he : vo (psl28LineEquivFin9 z) = psl28LineEquivFin9 (some (a:F8)) := by
            simpa using congrArg psl28LineEquivFin9 h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet a).2.2.2]; simp
  let q := v * g
  have hqG : q ∈ PSL28Natural := PSL28Natural.mul_mem hvG hg
  have hqinf : q inf = inf := by simpa [q] using hvinf
  obtain ⟨u, hu0, b, hqaff⟩ := PSL28Natural_fixing_infinity_affine q hqG hqinf
  let Q (z : F8) := u*z+b
  have hqz (z : F8) : q (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some (Q z)) := hqaff z
  have hQmem (z : F8) (hz : z ∈ ({0,1,(a:F8)} : Finset F8)) :
      Q z ∈ ({0,1,(a:F8)} : Finset F8) := by
    have hz4 : (some z : PSL28ProjectiveLine) ∈ normalizedFourSet (a:F8) := by
      simp only [normalizedFourSet, Finset.mem_insert, Finset.mem_singleton] at ⊢ hz
      rcases hz with h|h|h <;> simp [h]
    have hg4 := (hstab (some z)).mp hz4
    have hv4 := hvfour _ hg4
    have hq4 : (some (Q z) : PSL28ProjectiveLine) ∈ normalizedFourSet (a:F8) := by
      rw [← show psl28LineEquivFin9.symm
        (q (psl28LineEquivFin9 (some z))) = some (Q z) by
          simpa using congrArg psl28LineEquivFin9.symm (hqz z)]
      simpa [q] using hv4
    simpa [normalizedFourSet] using hq4
  have hQinj : Function.Injective Q := by
    intro x y h
    apply mul_left_cancel₀ hu0
    dsimp [Q] at h
    linear_combination h
  have h01 : Q 0 ≠ Q 1 := hQinj.ne zero_ne_one
  have h0a : Q 0 ≠ Q (a:F8) := hQinj.ne (Units.ne_zero a).symm
  have h1a : Q 1 ≠ Q (a:F8) := hQinj.ne ha1.symm
  have hQset : ({Q 0,Q 1,Q (a:F8)} : Finset F8) = {0,1,(a:F8)} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact hQmem 0 (by simp)
      · exact hQmem 1 (by simp)
      · exact hQmem (a:F8) (by simp)
    · have hc : ({Q 0,Q 1,Q (a:F8)} : Finset F8).card = 3 := by
        simp [h01, h0a, h1a]
      rw [hc]
      exact (Finset.card_le_three : ({0,1,(a:F8)} : Finset F8).card ≤ 3)
  have hpairs : Q 0*Q 1+Q 0*Q (a:F8)+Q 1*Q (a:F8) = (a:F8) := by
    simpa using pairSum_eq_of_triple_finset_eq (x:=0) (y:=1) (z:=(a:F8))
      (X:=Q 0) (Y:=Q 1) (Z:=Q (a:F8)) zero_ne_one (Units.ne_zero a).symm
      ha1.symm h01 h0a h1a hQset
  have hchar : (2:F8)=0 := CharP.cast_eq_zero F8 2
  have hroot : Q ((a:F8)^4) =
      (Q 0*Q 1+Q 0*Q (a:F8)+Q 1*Q (a:F8))^4 := by
    dsimp [Q]
    have hu8 : u^8=u := by rw [← card_F8_stabilizer, FiniteField.pow_card]
    have hb8 : b^8=b := by rw [← card_F8_stabilizer, FiniteField.pow_card]
    have hpair : (u*0+b)*(u*1+b)+(u*0+b)*(u*(a:F8)+b)+
        (u*1+b)*(u*(a:F8)+b) = u^2*(a:F8)+b^2 := by
      ring_nf
      have hthree : (3:F8)=1 := by
        linear_combination hchar
      rw [hthree, hchar]
      simp
    rw [hpair]
    symm
    have hsquare (x y : F8) : (x+y)^2=x^2+y^2 := by
      ring_nf
      linear_combination (x*y) * hchar
    calc
      (u ^ 2 * (a:F8) + b ^ 2) ^ 4 =
          ((u^2*(a:F8)+b^2)^2)^2 := by ring
      _ = (((u^2*(a:F8))^2+(b^2)^2)^2) := by rw [hsquare]
      _ = ((u^2*(a:F8))^2)^2+((b^2)^2)^2 := hsquare _ _
      _ = u^8*(a:F8)^4+b^8 := by ring
      _ = u*(a:F8)^4+b := by rw [hu8, hb8]
  have hqnuc : q nuc = nuc := by
    rw [show nuc=psl28LineEquivFin9 (some ((a:F8)^4)) by rfl, hqz, hroot, hpairs]
  have : v (g nuc) = v nuc := by simpa [q] using hqnuc.trans hvnuc.symm
  exact v.injective this

end
end Q2CloseoutPSL28Internal


open PermGroupBoolean
namespace Q2CloseoutPSL28Internal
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
end Q2CloseoutPSL28Internal


/-!
# Weight-four normal form for the natural `PSL(2,8)` action

This file isolates the structural normalization of an arbitrary four-element
Boolean support.  It uses ordered three-transitivity and does not enumerate
`Fin 9` or `F8`.
-/

open PermGroupBoolean
namespace Q2CloseoutPSL28Internal
noncomputable section

/-- Data exhibiting a weight-four Boolean row in the standard projective
normal form `{∞,0,1,a}`. -/
structure PSL28FourSetNormalForm (x : BoolSeq 9) where
  a : F8
  ha0 : a ≠ 0
  ha1 : a ≠ 1
  q : Equiv.Perm (Fin 9)
  hq : q ∈ PSL28Natural
  support_eq : (x.rightAct q).lambda = psl28NormalizedFourFin a

/-- Every Boolean row of weight four can be carried by `PSL(2,8)` to a
standard projective four-set. -/
theorem PSL28FourSetNormalForm.exists (x : BoolSeq 9)
    (hx : x.lambda.card = 4) : Nonempty (PSL28FourSetNormalForm x) := by
  classical
  obtain ⟨p0, p1, p2, p3, h01, h02, h03, h12, h13, h23, hs⟩ :=
    Finset.card_eq_four.mp hx
  let z0 := psl28LineEquivFin9.symm p0
  let z1 := psl28LineEquivFin9.symm p1
  let z2 := psl28LineEquivFin9.symm p2
  have hz01 : z0 ≠ z1 := by
    intro h
    exact h01 (by simpa [z0, z1] using congrArg psl28LineEquivFin9 h)
  have hz02 : z0 ≠ z2 := by
    intro h
    exact h02 (by simpa [z0, z2] using congrArg psl28LineEquivFin9 h)
  have hz12 : z1 ≠ z2 := by
    intro h
    exact h12 (by simpa [z1, z2] using congrArg psl28LineEquivFin9 h)
  obtain ⟨g, hg0, hg1, hg2⟩ :=
    PSL28Natural_normalizes_projective_triple z0 z1 z2 hz01 hz02 hz12
  have gp0 : g.1 p0 = psl28LineEquivFin9 none := by simpa [z0] using hg0
  have gp1 : g.1 p1 = psl28LineEquivFin9 (some 0) := by simpa [z1] using hg1
  have gp2 : g.1 p2 = psl28LineEquivFin9 (some 1) := by simpa [z2] using hg2
  have hgp30 : g.1 p3 ≠ psl28LineEquivFin9 none := by
    intro h
    exact h03 (g.1.injective (gp0.trans h.symm))
  obtain ⟨a, hga⟩ : ∃ a : F8, g.1 p3 = psl28LineEquivFin9 (some a) := by
    cases hline : psl28LineEquivFin9.symm (g.1 p3) with
    | none =>
        exact (hgp30 (calc
          g.1 p3 = psl28LineEquivFin9
              (psl28LineEquivFin9.symm (g.1 p3)) := by simp
          _ = psl28LineEquivFin9 none := by rw [hline])).elim
    | some a => exact ⟨a, calc
        g.1 p3 = psl28LineEquivFin9
            (psl28LineEquivFin9.symm (g.1 p3)) := by simp
        _ = psl28LineEquivFin9 (some a) := by rw [hline]⟩
  have ha0 : a ≠ 0 := by
    intro ha
    apply h13
    apply g.1.injective
    rw [gp1, hga, ha]
  have ha1 : a ≠ 1 := by
    intro ha
    apply h23
    apply g.1.injective
    rw [gp2, hga, ha]
  refine ⟨⟨a, ha0, ha1, g.1⁻¹, PSL28Natural.inv_mem g.2, ?_⟩⟩
  rw [BoolSeq.lambda_rightAct, hs]
  simp only [Finset.map_insert, Finset.map_singleton]
  change {g.1 p0, g.1 p1, g.1 p2, g.1 p3} = psl28NormalizedFourFin a
  rw [gp0, gp1, gp2, hga]
  rfl

/-- Existential interface to the weight-four normal form, convenient when a
caller does not need to retain the bundled structure. -/
theorem PSL28Natural_weight_four_normalForm (x : BoolSeq 9)
    (hx : x.lambda.card = 4) :
    ∃ (a : F8) (q : Equiv.Perm (Fin 9)),
      a ≠ 0 ∧ a ≠ 1 ∧ q ∈ PSL28Natural ∧
        (x.rightAct q).lambda = psl28NormalizedFourFin a := by
  obtain ⟨N⟩ := PSL28FourSetNormalForm.exists x hx
  exact ⟨N.a, N.q, N.ha0, N.ha1, N.hq, N.support_eq⟩

/-- Conjugation by a normalizing element transports the source stabilizer to
that of the normalized source.  The equivalence is stated elementwise, which
is the directly useful setwise-stabilizer form. -/
theorem PSL28_source_stabilizer_conjugate_iff
    (source standard : BoolSeq 9) (q τ : Equiv.Perm (Fin 9))
    (hstandard : source.rightAct q = standard) :
    source.rightAct (q * τ * q⁻¹) = source ↔
      standard.rightAct τ = standard := by
  constructor
  · intro h
    have hh := congrArg (fun z : BoolSeq 9 => z.rightAct q) h
    change (source.rightAct (q * τ * q⁻¹)).rightAct q =
      source.rightAct q at hh
    simp only [← BoolSeq.rightAct_mul] at hh
    have he : q * τ * q⁻¹ * q = q * τ := by group
    rw [he, BoolSeq.rightAct_mul, hstandard] at hh
    exact hh
  · intro h
    have hh := congrArg (fun z : BoolSeq 9 => z.rightAct q⁻¹) h
    change (standard.rightAct τ).rightAct q⁻¹ =
      standard.rightAct q⁻¹ at hh
    simp only [← BoolSeq.rightAct_mul] at hh
    rw [← hstandard, ← BoolSeq.rightAct_mul] at hh
    have he : q * (τ * q⁻¹) = q * τ * q⁻¹ := by group
    rw [he] at hh
    calc
      source.rightAct (q * τ * q⁻¹) = (source.rightAct q).rightAct q⁻¹ := hh
      _ = source := by
        rw [← BoolSeq.rightAct_mul]
        simp

/-- A target fixed by the source stabilizer remains fixed after transport to
normal form.  Membership of the conjugate stays inside `PSL28Natural` because
both the transporter and the standard stabilizer element lie there. -/
theorem PSL28_fixedTarget_transport_to_normalForm
    (source standard target : BoolSeq 9) (q : Equiv.Perm (Fin 9))
    (hq : q ∈ PSL28Natural) (hstandard : source.rightAct q = standard)
    (htarget : ∀ σ : Equiv.Perm (Fin 9), σ ∈ PSL28Natural →
      source.rightAct σ = source → target.rightAct σ = target) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      standard.rightAct τ = standard →
      (target.rightAct q).rightAct τ = target.rightAct q := by
  intro τ hτ hτstandard
  let σ := q * τ * q⁻¹
  have hσ : σ ∈ PSL28Natural :=
    PSL28Natural.mul_mem (PSL28Natural.mul_mem hq hτ)
      (PSL28Natural.inv_mem hq)
  have hσsource : source.rightAct σ = source :=
    (PSL28_source_stabilizer_conjugate_iff source standard q τ hstandard).mpr
      hτstandard
  have hσtarget := htarget σ hσ hσsource
  have h := congrArg (fun z : BoolSeq 9 => z.rightAct q) hσtarget
  simpa [σ, ← BoolSeq.rightAct_mul, mul_assoc] using h

end
end Q2CloseoutPSL28Internal


/-!
# Low and high source layers for the natural `PSL(2,8)` action

This file contains the part of fixed-target Frobenius transport which does not
involve the two middle layers (weights four and five).  All arguments use the
structural triply transitive action; no permutation group is enumerated.
-/

open PermGroupBoolean
namespace Q2CloseoutPSL28Internal
noncomputable section
open BoolSeq

local instance lowHighDecidableEqFin9 : DecidableEq (Fin 9) := Classical.decEq _
local instance lowHighFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance lowHighDecidableEqF8 : DecidableEq F8 := Classical.decEq _

/-- `F₈` contains no primitive cube root of unity: such a root would give a
unit whose order divides both `3` and `|F₈ˣ| = 7`. -/
private theorem F8_no_quadratic_unity_root (a : F8)
    (h : a ^ 2 + a + 1 = 0) : False := by
  have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hneg : (-1 : F8) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa only [one_add_one_eq_two] using hchar
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
  have ha1 : a ≠ 1 := by
    intro ha
    subst a
    norm_num at h
    rw [show (3 : F8) = 1 by linear_combination hchar] at h
    exact one_ne_zero h
  let u : F8ˣ := Units.mk0 a ha0
  have hnegall (x : F8) : -x = x := by
    calc
      -x = (-1) * x := by simp
      _ = 1 * x := by rw [hneg]
      _ = x := one_mul x
  have h2 : a ^ 2 = a + 1 := by
    have hh : a ^ 2 + a = 1 := by
      have ht := eq_neg_of_add_eq_zero_left h
      simpa only [hnegall] using ht
    calc
      a ^ 2 = (a ^ 2 + a) + a := by
        have haa : a + a = 0 := by
          calc
            a + a = (2 : F8) * a := by ring
            _ = 0 := by rw [hchar]; simp
        rw [add_assoc, haa, add_zero]
      _ = a + 1 := by rw [hh]; exact add_comm 1 a
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    change a ^ 3 = 1
    calc
      a ^ 3 = a * a ^ 2 := by ring
      _ = a * (a + 1) := by rw [h2]
      _ = a ^ 2 + a := by ring
      _ = 1 := by
        rw [h2]
        have haa : a + a = 0 := by
          calc
            a + a = (2 : F8) * a := by ring
            _ = 0 := by rw [hchar]; simp
        calc
          (a + 1) + a = (a + a) + 1 := by ac_rfl
          _ = 1 := by rw [haa, zero_add]
  have hd3 : orderOf u ∣ 3 := (orderOf_dvd_iff_pow_eq_one).mpr hu3
  have hc : Fintype.card F8ˣ = 7 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 3 (by decide)]
    norm_num
  have hd7 : orderOf u ∣ 7 := by rw [← hc]; exact orderOf_dvd_card
  have huord : orderOf u = 1 := by
    have hp3 := (Nat.dvd_prime (by decide)).mp hd3
    have hp7 := (Nat.dvd_prime (by decide)).mp hd7
    omega
  have hu : u = 1 := (orderOf_eq_one_iff).mp huord
  exact ha1 (congrArg Units.val hu)

/-- The ordered-triple action, in a convenient pointwise form. -/
theorem PSL28Natural_three_transitive
    (a b c A B C : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      g a = A ∧ g b = B ∧ g c = C := by
  let s : PSL28OrderedTriple := ⟨(a,b,c), hab, hac, hbc⟩
  let t : PSL28OrderedTriple := ⟨(A,B,C), hAB, hAC, hBC⟩
  obtain ⟨g, hg⟩ :=
    (inferInstance : MulAction.IsPretransitive PSL28Natural PSL28OrderedTriple).exists_smul_eq s t
  refine ⟨g.1, g.2, ?_⟩
  have hv := congrArg Subtype.val hg
  exact ⟨congrArg Prod.fst hv,
    congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩

/-- A `PSL(2,8)` element can be made to agree with an arbitrary permutation on
any set of at most three points.  This is the subset-transport form of triple
transitivity used below. -/
theorem PSL28Natural_agrees_on_small_subset
    (u : Finset (Fin 9)) (hu : u.card ≤ 3) (π : Equiv.Perm (Fin 9)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧ ∀ i ∈ u, g i = π i := by
  classical
  obtain ⟨t, hut, ht⟩ := Finset.exists_superset_card_eq hu (by norm_num : 3 ≤ Fintype.card (Fin 9))
  let e : Fin 3 ≃ ↥t := Fintype.equivOfCardEq (by simpa using ht.symm)
  let a : Fin 9 := (e 0).1
  let b : Fin 9 := (e 1).1
  let c : Fin 9 := (e 2).1
  have hab : a ≠ b := by
    intro h
    have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h)
    omega
  have hac : a ≠ c := by
    intro h
    have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  have hbc : b ≠ c := by
    intro h
    have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  obtain ⟨g, hg, hga, hgb, hgc⟩ := PSL28Natural_three_transitive
    a b c (π a) (π b) (π c) hab hac hbc
    (π.injective.ne hab) (π.injective.ne hac) (π.injective.ne hbc)
  refine ⟨g, hg, ?_⟩
  intro i hi
  have hit : i ∈ t := hut hi
  let q : Fin 3 := e.symm ⟨i, hit⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
    have : q.val < 3 := q.isLt
    omega
  rcases hq with hq | hq | hq
  · have hi' : i = a := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, a] using this
    simpa [hi'] using hga
  · have hi' : i = b := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, b] using this
    simpa [hi'] using hgb
  · have hi' : i = c := by
      have := congrArg (fun z : Fin 3 => (e z).1) hq
      simpa [q, c] using this
    simpa [hi'] using hgc

/-- Except for the still-special case of two points outside a three-set, triple
transitivity already gives transitivity of the setwise stabilizer on each
membership block. -/
theorem PSL28Natural_small_stabilizer_moves
    (s : Finset (Fin 9)) (i j : Fin 9)
    (hsame : (i ∈ s ↔ j ∈ s))
    (hsize : s.card ≤ 2 ∨ (s.card ≤ 3 ∧ i ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  let π : Equiv.Perm (Fin 9) := Equiv.swap i j
  let u := insert i s
  have hu : u.card ≤ 3 := by
    rcases hsize with hs | ⟨hs, hi⟩
    · exact (Finset.card_insert_le i s).trans (by omega)
    · simpa [u, Finset.insert_eq_of_mem hi] using hs
  obtain ⟨g, hg, hagree⟩ := PSL28Natural_agrees_on_small_subset u hu π
  have hgi : g i = j := by
    rw [hagree i (by simp [u])]
    simp [π]
  have hmaps : ∀ z ∈ s, g z ∈ s := by
    intro z hz
    rw [hagree z (by simp [u, hz])]
    by_cases hzi : z = i
    · subst z
      simpa [π] using hsame.mp hz
    · by_cases hzj : z = j
      · subst z
        simpa [π] using hsame.mpr hz
      · simpa [π, Equiv.swap_apply_def, hzi, hzj] using hz
  refine ⟨g, hg, ?_, hgi⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rw [Finset.mem_map_equiv] at hz
    have := hmaps (g.symm z) hz
    simpa using this
  · simp

/-! ### The six-point block complementary to the standard triple

The following is the free-action argument for the only block which does not
follow immediately from three-transitivity.  It uses the five fixed-point
conditions for the nonidentity elements of the projective `S₃`; no list of
fifteen pairwise inequalities is formed. -/

private noncomputable def stdR : Equiv.Perm (Fin 9) :=
  psl28Relabel (psl28Translation 1)
private noncomputable def stdS : Equiv.Perm (Fin 9) :=
  psl28Relabel psl28Inversion

private theorem stdR_mem : stdR ∈ PSL28Natural := PSL28Natural_translation_mem 1
private theorem stdS_mem : stdS ∈ PSL28Natural := PSL28Natural_inversion_mem

private theorem std_six_mem (q : Equiv.Perm (Fin 9))
    (hq : q = 1 ∨ q = stdR ∨ q = stdS ∨ q = stdR * stdS ∨
      q = stdS * stdR ∨ q = stdR * stdS * stdR) : q ∈ PSL28Natural := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PSL28Natural.one_mem
  · exact stdR_mem
  · exact stdS_mem
  · exact PSL28Natural.mul_mem stdR_mem stdS_mem
  · exact PSL28Natural.mul_mem stdS_mem stdR_mem
  · exact PSL28Natural.mul_mem (PSL28Natural.mul_mem stdR_mem stdS_mem) stdR_mem

theorem PSL28StandardS3_nonidentity_fixedPointFree_on_complement (x : F8) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (q : Equiv.Perm (Fin 9))
    (hq : q = stdR ∨ q = stdS ∨ q = stdR * stdS ∨
      q = stdS * stdR ∨ q = stdR * stdS * stdR) :
    q (psl28LineEquivFin9 (some x)) ≠ psl28LineEquivFin9 (some x) := by
  have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hneg (z : F8) : -z = z := by
    have hm : (-1 : F8) = 1 := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa only [one_add_one_eq_two] using hchar
    calc -z = (-1) * z := by ring
         _ = z := by rw [hm, one_mul]
  have hadd (z : F8) : z + z = 0 := by
    calc z + z = (2 : F8) * z := by ring
         _ = 0 := by rw [hchar, zero_mul]
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · intro h
    have he : x + 1 = x := by
      simpa [stdR, psl28Relabel, psl28Translation] using
        congrArg psl28LineEquivFin9.symm h
    have : (1 : F8) = 0 := by linear_combination he
    exact one_ne_zero this
  · intro h
    have he : x⁻¹ = x := by
      simpa [stdS, psl28Relabel, psl28Inversion_some_of_ne_zero x hx0] using
        congrArg psl28LineEquivFin9.symm h
    apply hx1
    have hs : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [he]
           _ = 1 := mul_inv_cancel₀ hx0
    have : (x + 1) ^ 2 = 0 := by
      rw [pow_two]
      calc
        (x + 1) * (x + 1) = x*x + (x+x) + 1 := by ring
        _ = 0 := by rw [hs, hadd]; norm_num; exact hchar
    have hz := sq_eq_zero_iff.mp this
    have heq : x = -1 := eq_neg_of_add_eq_zero_left hz
    simpa [hneg] using heq
  · intro h
    have he : x⁻¹ + 1 = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero x hx0] using
          congrArg psl28LineEquivFin9.symm h
    apply F8_no_quadratic_unity_root x
    field_simp [hx0] at he
    calc
      x ^ 2 + x + 1 = (1 + x) + x + 1 := by rw [← he]
      _ = 0 := by linear_combination hadd x + hchar
  · intro h
    have hxadd : x + 1 ≠ 0 := by
      intro hz
      apply hx1
      have he : x = -1 := eq_neg_of_add_eq_zero_left hz
      simpa [hneg] using he
    have he : (x + 1)⁻¹ = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero (x + 1) hxadd] using
          congrArg psl28LineEquivFin9.symm h
    apply F8_no_quadratic_unity_root x
    field_simp [hxadd] at he
    calc
      x ^ 2 + x + 1 = x * (x + 1) + 1 := by ring
      _ = 1 + 1 := by rw [← he]
      _ = 0 := by norm_num; exact hchar
  · intro h
    have hxadd : x + 1 ≠ 0 := by
      intro hz
      apply hx1
      have he : x = -1 := eq_neg_of_add_eq_zero_left hz
      simpa [hneg] using he
    have he : (x + 1)⁻¹ + 1 = x := by
      simpa [stdR, stdS, psl28Relabel, psl28Translation,
        psl28Inversion_some_of_ne_zero (x + 1) hxadd] using
          congrArg psl28LineEquivFin9.symm h
    apply hx0
    field_simp [hxadd] at he
    apply sq_eq_zero_iff.mp
    calc
      x ^ 2 = x * (x + 1) + x := by
        calc x ^ 2 = x ^ 2 + 0 := by rw [add_zero]
             _ = x * (x + 1) + x := by rw [← hadd x]; ring
      _ = (1 + (x + 1)) + x := by rw [← he]
      _ = 0 := by linear_combination hadd x + hchar

private noncomputable def stdSix : Finset (Equiv.Perm (Fin 9)) :=
  {1, stdR, stdS, stdR * stdS, stdS * stdR, stdR * stdS * stdR}

private noncomputable def stdTriple : Finset (Fin 9) :=
  {psl28LineEquivFin9 none, psl28LineEquivFin9 (some 0),
    psl28LineEquivFin9 (some 1)}

private inductive StdS3
  | one | r | s | rs | sr | rsr
  deriving DecidableEq

private instance : Fintype StdS3 where
  elems := {.one, .r, .s, .rs, .sr, .rsr}
  complete := by intro u; cases u <;> simp

private noncomputable def StdS3.toPerm : StdS3 → Equiv.Perm (Fin 9)
  | .one => 1
  | .r => stdR
  | .s => stdS
  | .rs => stdR * stdS
  | .sr => stdS * stdR
  | .rsr => stdR * stdS * stdR

private noncomputable def StdS3.rel : StdS3 → StdS3 → StdS3
  | .one, u => u
  | .r, .one => .r | .r, .r => .one | .r, .s => .rs
  | .r, .rs => .s | .r, .sr => .rsr | .r, .rsr => .sr
  | .s, .one => .s | .s, .r => .sr | .s, .s => .one
  | .s, .rs => .rsr | .s, .sr => .r | .s, .rsr => .rs
  | .rs, .one => .sr | .rs, .r => .s | .rs, .s => .rsr
  | .rs, .rs => .one | .rs, .sr => .rs | .rs, .rsr => .r
  | .sr, .one => .rs | .sr, .r => .rsr | .sr, .s => .r
  | .sr, .rs => .sr | .sr, .sr => .one | .sr, .rsr => .s
  | .rsr, .one => .rsr | .rsr, .r => .rs | .rsr, .s => .sr
  | .rsr, .rs => .r | .rsr, .sr => .s | .rsr, .rsr => .one

private theorem stdR_sq : stdR * stdR = 1 := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdR, psl28Relabel, psl28Translation]
  generalize psl28LineEquivFin9.symm i = z
  rcases z with _ | z
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    linear_combination CharP.cast_eq_zero F8 2

private theorem stdS_sq : stdS * stdS = 1 := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdS, psl28Relabel]
  exact psl28Inversion.left_inv (psl28LineEquivFin9.symm i)

private theorem std_braid : stdR * stdS * stdR = stdS * stdR * stdS := by
  apply Equiv.ext
  intro i
  apply psl28LineEquivFin9.symm.injective
  simp [stdR, stdS, psl28Relabel, psl28Translation]
  generalize psl28LineEquivFin9.symm i = z
  rcases z with _ | z
  · simp only [Option.map_none, psl28Inversion_none, Option.map_some, zero_add]
    simpa using (psl28Inversion_some_of_ne_zero 1 one_ne_zero).symm
  · by_cases hz : z = 0
    · subst z
      simp only [Option.map_some, zero_add, psl28Inversion_zero,
        Option.map_none, psl28Inversion_none]
      rw [psl28Inversion_some_of_ne_zero 1 one_ne_zero]
      simp only [inv_one, Option.map_some, Option.some.injEq]
      simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
    · by_cases hz1 : z = 1
      · subst z
        simp only [Option.map_some]
        have hc : (1 : F8) + 1 = 0 := by
          simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
        rw [hc, psl28Inversion_zero, Option.map_none]
        rw [psl28Inversion_some_of_ne_zero 1 one_ne_zero]
        simp only [inv_one, Option.map_some]
        rw [hc]
        exact psl28Inversion_zero.symm
      · have hza : z + 1 ≠ 0 := by
          intro h
          apply hz1
          have hm : (-1 : F8) = 1 := by
            apply neg_eq_iff_add_eq_zero.mpr
            simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
          simpa [hm] using eq_neg_of_add_eq_zero_left h
        simp only [Option.map_some]
        rw [psl28Inversion_some_of_ne_zero _ hza,
          psl28Inversion_some_of_ne_zero _ hz]
        have hfrac : z⁻¹ + 1 ≠ 0 := by
          intro h
          have hi : z⁻¹ = 1 := by
            have hm : (-1 : F8) = 1 := by
              apply neg_eq_iff_add_eq_zero.mpr
              simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
            simpa [hm] using eq_neg_of_add_eq_zero_left h
          apply hz1
          calc z = (z⁻¹)⁻¹ := by simp
               _ = 1 := by rw [hi, inv_one]
        simp only [Option.map_some]
        rw [psl28Inversion_some_of_ne_zero _ hfrac]
        simp
        field_simp [hz, hza]
        rw [show (1 : F8) + z = z + 1 by ac_rfl]
        field_simp [hza]
        linear_combination CharP.cast_eq_zero F8 2

private theorem StdS3.rel_toPerm (v u : StdS3) :
    (StdS3.toPerm v)⁻¹ * StdS3.toPerm u = StdS3.toPerm (StdS3.rel v u) := by
  have hrinv : stdR⁻¹ = stdR := inv_eq_of_mul_eq_one_left stdR_sq
  have hsinv : stdS⁻¹ = stdS := inv_eq_of_mul_eq_one_left stdS_sq
  have hrr (a : Equiv.Perm (Fin 9)) : a * stdR * stdR = a := by
    rw [mul_assoc, stdR_sq, mul_one]
  have hss (a : Equiv.Perm (Fin 9)) : a * stdS * stdS = a := by
    rw [mul_assoc, stdS_sq, mul_one]
  have hbraidR : stdS * stdR * stdS * stdR = stdR * stdS := by
    rw [← std_braid, hrr]
  have hbraidRS : stdS * stdR * stdS * stdR * stdS = stdR := by
    rw [hbraidR, hss]
  cases v <;> cases u <;>
    simp [StdS3.toPerm, StdS3.rel, hrinv, hsinv, std_braid,
      hrr, hss, hbraidR, hbraidRS, ← mul_assoc, stdR_sq, stdS_sq]

private theorem StdS3.rel_eq_one_iff (v u : StdS3) :
    StdS3.rel v u = .one ↔ u = v := by
  cases v <;> cases u <;> simp [StdS3.rel]

private theorem StdS3.nontrivial_toPerm (u : StdS3) (hu : u ≠ .one) :
    StdS3.toPerm u = stdR ∨ StdS3.toPerm u = stdS ∨
      StdS3.toPerm u = stdR * stdS ∨ StdS3.toPerm u = stdS * stdR ∨
      StdS3.toPerm u = stdR * stdS * stdR := by
  cases u <;> simp_all [StdS3.toPerm]

private noncomputable def stdOrbit (a : Fin 9) : Finset (Fin 9) :=
  Finset.univ.image (fun u : StdS3 => StdS3.toPerm u a)

private theorem stdOrbit_card_on_complement (x : F8) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (stdOrbit (psl28LineEquivFin9 (some x))).card = 6 := by
  rw [stdOrbit, Finset.card_image_iff.mpr]
  · rfl
  · intro u _ v _ h
    have hfix : (StdS3.toPerm (StdS3.rel v u))
        (psl28LineEquivFin9 (some x)) = psl28LineEquivFin9 (some x) := by
      rw [← StdS3.rel_toPerm]
      simp [h]
    by_contra huv
    have hn : StdS3.rel v u ≠ .one := by
      simpa [StdS3.rel_eq_one_iff] using huv
    exact PSL28StandardS3_nonidentity_fixedPointFree_on_complement x hx0 hx1 _
      (StdS3.nontrivial_toPerm _ hn) hfix

private theorem StdS3.preserves_stdTriple (u : StdS3) :
    Finset.map (StdS3.toPerm u).toEmbedding stdTriple = stdTriple := by
  have hchar : (1 : F8) + 1 = 0 := by
    simpa only [one_add_one_eq_two] using CharP.cast_eq_zero F8 2
  have hr : Finset.map stdR.toEmbedding stdTriple = stdTriple := by
    ext z
    simp [stdTriple, stdR, psl28Relabel, psl28Translation, hchar,
      or_comm, or_left_comm]
  have hs : Finset.map stdS.toEmbedding stdTriple = stdTriple := by
    ext z
    simp [stdTriple, stdS, psl28Relabel,
      psl28Inversion_some_of_ne_zero 1 one_ne_zero, or_comm, or_left_comm]
  have hcomp (a b : Equiv.Perm (Fin 9))
      (ha : Finset.map a.toEmbedding stdTriple = stdTriple)
      (hb : Finset.map b.toEmbedding stdTriple = stdTriple) :
      Finset.map (a * b).toEmbedding stdTriple = stdTriple := by
    calc
      Finset.map (a * b).toEmbedding stdTriple =
          Finset.map a.toEmbedding (Finset.map b.toEmbedding stdTriple) := by
            rw [Finset.map_map]
            rfl
      _ = stdTriple := by rw [hb, ha]
  cases u with
  | one =>
      change Finset.map (Equiv.refl _).toEmbedding stdTriple = stdTriple
      exact Finset.map_refl
  | r => exact hr
  | s => exact hs
  | rs => exact hcomp stdR stdS hr hs
  | sr => exact hcomp stdS stdR hs hr
  | rsr => exact hcomp (stdR * stdS) stdR (hcomp stdR stdS hr hs) hr

private theorem StdS3.toPerm_mem (u : StdS3) : StdS3.toPerm u ∈ PSL28Natural := by
  apply std_six_mem
  cases u <;> simp [StdS3.toPerm]

/-- The setwise stabilizer of the standard projective triple is transitive on
its six-point complement.  The proof counts a free orbit of the six abstract
`S₃` constructors; it does not compare the six field expressions pairwise. -/
theorem PSL28Natural_standardTriple_stabilizer_transitive_on_complement
    (i j : Fin 9) (hi : i ∉ stdTriple) (hj : j ∉ stdTriple) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding stdTriple = stdTriple ∧ g i = j := by
  let oi := psl28LineEquivFin9.symm i
  have hoi : oi ≠ none ∧ oi ≠ some 0 ∧ oi ≠ some 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 none := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 none := by simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 (some 0) := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 (some 0) := by
            simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
    · intro h
      apply hi
      have he : i = psl28LineEquivFin9 (some 1) := by
        calc
          i = psl28LineEquivFin9 (psl28LineEquivFin9.symm i) := by simp
          _ = psl28LineEquivFin9 (some 1) := by
            simpa [oi] using congrArg psl28LineEquivFin9 h
      simp [stdTriple, he]
  obtain ⟨x, hx⟩ : ∃ x : F8, oi = some x := by
    cases h : oi with
    | none => exact False.elim (hoi.1 h)
    | some x => exact ⟨x, rfl⟩
  have hi_eq : i = psl28LineEquivFin9 (some x) := by
    rw [← hx]
    simp [oi]
  have hx0 : x ≠ 0 := by
    intro h
    apply hoi.2.1
    simpa [h] using hx
  have hx1 : x ≠ 1 := by
    intro h
    apply hoi.2.2
    simpa [h] using hx
  have horbit : (stdOrbit i).card = 6 := by
    rw [hi_eq]
    exact stdOrbit_card_on_complement x hx0 hx1
  have hsub : stdOrbit i ⊆ Finset.univ \ stdTriple := by
    intro y hy
    simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨u, rfl⟩ := hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hmem
    have hback :
        Finset.map (StdS3.toPerm u).symm.toEmbedding stdTriple = stdTriple := by
      calc
        Finset.map (StdS3.toPerm u).symm.toEmbedding stdTriple =
            Finset.map (StdS3.toPerm u).symm.toEmbedding
              (Finset.map (StdS3.toPerm u).toEmbedding stdTriple) := by
                rw [StdS3.preserves_stdTriple]
        _ = stdTriple := by simp [Finset.map_map]
    have hi' := Finset.mem_map_of_mem (StdS3.toPerm u).symm.toEmbedding hmem
    rw [hback] at hi'
    apply hi
    simpa using hi'
  have hcompcard : (Finset.univ \ stdTriple).card = 6 := by
    rw [Finset.card_sdiff]
    simp [stdTriple]
  have heq : stdOrbit i = Finset.univ \ stdTriple :=
    Finset.Subset.antisymm hsub (Finset.eq_of_subset_of_card_le hsub (by
      rw [horbit, hcompcard])).symm.subset
  have hjorbit : j ∈ stdOrbit i := by
    rw [heq]
    simp [hj]
  simp only [stdOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hjorbit
  obtain ⟨u, hu⟩ := hjorbit
  exact ⟨StdS3.toPerm u, StdS3.toPerm_mem u, StdS3.preserves_stdTriple u, hu⟩

/-! ### Arbitrary small and cosmall sources -/

/-- Two equicardinal finsets can be carried to one another by an ambient
permutation. -/
private theorem exists_perm_map_finset_of_card_eq
    (s t : Finset (Fin 9)) (hcard : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin 9), Finset.map p.toEmbedding s = t := by
  classical
  let es : ↥s ≃ ↥t := Finset.equivOfCardEq hcard
  have hc : Fintype.card {z : Fin 9 // z ∉ s} =
      Fintype.card {z : Fin 9 // z ∉ t} := by
    simp only [Fintype.card_subtype_compl]
    simpa using congrArg (fun k => 9 - k) hcard
  let ec : {z : Fin 9 // z ∉ s} ≃ {z : Fin 9 // z ∉ t} := Fintype.equivOfCardEq hc
  let p : Equiv.Perm (Fin 9) :=
    (Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
      ((Equiv.sumCongr es ec).trans (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))
  refine ⟨p, ?_⟩
  ext z
  simp only [Finset.mem_map_equiv]
  change (p.symm z ∈ s ↔ z ∈ t)
  by_cases hz : z ∈ t
  · have : p.symm z ∈ s := by
      change (((Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))).symm z) ∈ s
      simp [hz]
    simp [hz, this]
  · have : p.symm z ∉ s := by
      change (((Equiv.sumCompl (fun z : Fin 9 => z ∈ s)).symm.trans
        ((Equiv.sumCongr es ec).trans
          (Equiv.sumCompl (fun z : Fin 9 => z ∈ t)))).symm z) ∉ s
      simpa [hz] using (ec.symm ⟨z, hz⟩).property
    simp [hz, this]

/-- Every three-set stabilizer is transitive on its six-point complement,
obtained by conjugating the standard-triple result. -/
theorem PSL28Natural_card_three_stabilizer_transitive_on_complement
    (s : Finset (Fin 9)) (hs : s.card = 3)
    (i j : Fin 9) (hi : i ∉ s) (hj : j ∉ s) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  have hstd : stdTriple.card = 3 := by simp [stdTriple]
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq s stdTriple (hs.trans hstd.symm)
  obtain ⟨p, hp, hagree⟩ := PSL28Natural_agrees_on_small_subset s (by omega) π
  have hpmap : Finset.map p.toEmbedding s = stdTriple := by
    calc
      Finset.map p.toEmbedding s = Finset.map π.toEmbedding s := by
        ext z
        simp only [Finset.mem_map_equiv]
        constructor
        · intro hz
          have he := hagree (p.symm z) hz
          have he' : π (p.symm z) = z := by simpa using he.symm
          have := hz
          rw [← he', π.symm_apply_apply]
          exact this
        · intro hz
          have he := hagree (π.symm z) hz
          have he' : p (π.symm z) = z := by simpa using he
          have := hz
          rw [← he', p.symm_apply_apply]
          exact this
      _ = stdTriple := hπ
  have hpi : p i ∉ stdTriple := by
    rw [← hpmap, Finset.mem_map_equiv]
    simpa using hi
  have hpj : p j ∉ stdTriple := by
    rw [← hpmap, Finset.mem_map_equiv]
    simpa using hj
  obtain ⟨h, hh, hhmap, hhij⟩ :=
    PSL28Natural_standardTriple_stabilizer_transitive_on_complement (p i) (p j) hpi hpj
  let g := p.symm * h * p
  refine ⟨g, PSL28Natural.mul_mem (PSL28Natural.mul_mem (PSL28Natural.inv_mem hp) hh) hp,
    ?_, ?_⟩
  · calc
      Finset.map g.toEmbedding s = Finset.map p.symm.toEmbedding
          (Finset.map h.toEmbedding (Finset.map p.toEmbedding s)) := by
            rw [Finset.map_map, Finset.map_map]
            rfl
      _ = s := by
        rw [hpmap, hhmap]
        have hb := congrArg (Finset.map p.symm.toEmbedding) hpmap
        simpa [Finset.map_map] using hb.symm
  · simp [g, hhij]

/-- For every source of size at most three the setwise stabilizer is transitive
on each of its two membership blocks. -/
theorem PSL28Natural_small_finset_stabilizer_moves
    (s : Finset (Fin 9)) (hs : s.card ≤ 3) (i j : Fin 9)
    (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  by_cases hle : s.card ≤ 2
  · exact PSL28Natural_small_stabilizer_moves s i j hsame (Or.inl hle)
  have hc : s.card = 3 := by omega
  by_cases hi : i ∈ s
  · exact PSL28Natural_small_stabilizer_moves s i j hsame
      (Or.inr ⟨hs, hi⟩)
  · exact PSL28Natural_card_three_stabilizer_transitive_on_complement s hc i j hi
      (by simpa [hsame] using hi)

/-- The same two-block transitivity holds for small or cosmall sources. -/
theorem PSL28Natural_low_high_finset_stabilizer_moves
    (s : Finset (Fin 9)) (hsize : s.card ≤ 3 ∨ sᶜ.card ≤ 3)
    (i j : Fin 9) (hsame : (i ∈ s ↔ j ∈ s)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      Finset.map g.toEmbedding s = s ∧ g i = j := by
  classical
  rcases hsize with hs | hs
  · exact PSL28Natural_small_finset_stabilizer_moves s hs i j hsame
  · obtain ⟨g, hg, hgc, hij⟩ := PSL28Natural_small_finset_stabilizer_moves sᶜ hs i j (by
      simpa only [Finset.mem_compl, not_congr] using not_congr hsame)
    refine ⟨g, hg, ?_, hij⟩
    ext z
    have hc : (g.symm z ∈ sᶜ ↔ z ∈ sᶜ) := by
      have he := congrArg (fun u => z ∈ u) hgc
      simp only [Finset.mem_map_equiv] at he
      exact iff_of_eq he
    simp only [Finset.mem_map_equiv, Finset.mem_compl] at hc ⊢
    tauto

/-- A small or cosmall Boolean source has a PSL element with the same action as
any ambient permutation.  The agreement set is the inverse image of the small
membership block, so bijectivity forces agreement of block membership
coordinatewise. -/
theorem PSL28Natural_low_high_source_transport
    (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9))
    (hsize : x.lambda.card ≤ 3 ∨ x.lambdaᶜ.card ≤ 3) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧ x.rightAct σ = x.rightAct g := by
  classical
  let b : Finset (Fin 9) := if x.lambda.card ≤ 3 then x.lambda else x.lambdaᶜ
  have hb : b.card ≤ 3 := by
    dsimp [b]
    split
    · assumption
    · exact hsize.resolve_left (by assumption)
  let u := Finset.map σ.symm.toEmbedding b
  have hu : u.card ≤ 3 := by simpa [u] using hb
  obtain ⟨g, hg, hagree⟩ := PSL28Natural_agrees_on_small_subset u hu σ
  refine ⟨g, hg, ?_⟩
  funext i
  have hblock : (σ i ∈ b ↔ g i ∈ b) := by
    have hmap : Finset.map g.toEmbedding u = b := by
      calc
        Finset.map g.toEmbedding u = Finset.map σ.toEmbedding u := by
          ext z
          simp only [Finset.mem_map_equiv]
          constructor
          · intro hz
            have he := hagree (g.symm z) hz
            have he' : σ (g.symm z) = z := by simpa using he.symm
            have := hz
            rw [← he', σ.symm_apply_apply]
            exact this
          · intro hz
            have he := hagree (σ.symm z) hz
            have he' : g (σ.symm z) = z := by simpa using he
            have := hz
            rw [← he', g.symm_apply_apply]
            exact this
        _ = b := by simp [u, Finset.map_map]
    have he := congrArg (fun v => g i ∈ v) hmap
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at he
    have hiu : (i ∈ u ↔ σ i ∈ b) := by
      simp [u, Finset.mem_map_equiv]
    exact hiu.symm.trans (iff_of_eq he)
  apply Bool.eq_iff_iff.mpr
  simp only [BoolSeq.rightAct_apply, ← BoolSeq.mem_lambda]
  dsimp [b] at hblock
  split at hblock
  · exact hblock
  · simpa only [Finset.mem_compl, not_iff_not] using hblock

/-- Boolean rows are determined by their true-coordinate finsets. -/
private theorem boolSeq_eq_of_lambda_eq {n : Nat} {x z : BoolSeq n}
    (h : x.lambda = z.lambda) : x = z := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa only [← BoolSeq.mem_lambda, h]

/-- Setwise transport of the true-coordinate finset is exactly right-action
stability of the corresponding Boolean row. -/
private theorem rightAct_eq_of_map_lambda_eq
    (x : BoolSeq 9) (g : Equiv.Perm (Fin 9))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct]
  have h' := congrArg (Finset.map g.symm.toEmbedding) h
  simpa [Finset.map_map] using h'.symm

/-- Genuine same-`g` incidence on all small and cosmall source layers: the
single subgroup element chosen to reproduce the source transport also reproduces
the transport of every stabilizer-fixed target. -/
theorem PSL28Natural_low_high_same_g_incidence
    (x : BoolSeq 9) (σ : Equiv.Perm (Fin 9))
    (hsize : x.lambda.card ≤ 3 ∨ x.lambdaᶜ.card ≤ 3) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g := by
  obtain ⟨g, hg, hxg⟩ := PSL28Natural_low_high_source_transport x σ hsize
  refine ⟨g, hg, hxg, ?_⟩
  intro y hy
  funext i
  have hsame : (x (σ i) = true ↔ x (g i) = true) := by
    have he := congrFun hxg i
    simpa only [BoolSeq.rightAct_apply] using Bool.eq_iff_iff.mp he
  obtain ⟨τ, hτ, hτx, hmove⟩ :=
    PSL28Natural_low_high_finset_stabilizer_moves x.lambda hsize (σ i) (g i) (by
      simpa only [BoolSeq.mem_lambda] using hsame)
  have hxτ : x.rightAct τ = x := rightAct_eq_of_map_lambda_eq x τ hτx
  have hyτ := congrFun (hy τ hτ hxτ) (σ i)
  simpa only [BoolSeq.rightAct_apply, hmove] using hyτ.symm

/-- Frobenius same-`g` incidence for precisely weights `0,1,2,3,6,7,8,9`
(written as the equivalent low/high cardinal inequalities). -/
theorem PSL28Natural_low_high_frobenius_same_g_incidence
    (x : BoolSeq 9) (hweight : x.lambda.card ≤ 3 ∨ 6 ≤ x.lambda.card) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  apply PSL28Natural_low_high_same_g_incidence x pgammaL28Frobenius
  rcases hweight with h | h
  · exact Or.inl h
  · right
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega

/-- Stabilizer transitivity on both Boolean blocks for sources of size at most
two, and on the true block also for sources of size three. -/
theorem PSL28Natural_small_source_stabilizer_moves
    (x : BoolSeq 9) (i j : Fin 9)
    (hsame : (x i = true ↔ x j = true))
    (hsize : x.lambda.card ≤ 2 ∨ (x.lambda.card ≤ 3 ∧ x i = true)) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct g = x ∧ g i = j := by
  have hsame' : (i ∈ x.lambda ↔ j ∈ x.lambda) := by
    simpa only [BoolSeq.mem_lambda] using hsame
  have hsize' : x.lambda.card ≤ 2 ∨ (x.lambda.card ≤ 3 ∧ i ∈ x.lambda) := by
    simpa only [BoolSeq.mem_lambda] using hsize
  obtain ⟨g, hg, hmap, hij⟩ :=
    PSL28Natural_small_stabilizer_moves x.lambda i j hsame' hsize'
  exact ⟨g, hg, rightAct_eq_of_map_lambda_eq x g hmap, hij⟩

end
end Q2CloseoutPSL28Internal


/-!
# Frobenius transport of fixed targets in weights four and five

The field Frobenius normalizes the literal natural `PSL(2,8)` action.  Hence
conjugation carries the setwise stabilizer of a Boolean source to the setwise
stabilizer of its Frobenius translate.  The two public specializations below
record this without any caller-supplied orbit or incidence hypothesis.
-/

open PermGroupBoolean
namespace Q2CloseoutPSL28Internal
noncomputable section

local instance weightFourFintypeF8 : Fintype F8 := Fintype.ofFinite _
local instance weightFourDecidableEqF8 : DecidableEq F8 := Classical.decEq _

private theorem card_F8_weight_four : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem char2_weight_four : (2 : F8) = 0 := CharP.cast_eq_zero F8 2

/-- The absolute trace, retained as an `F8` value. -/
def psl28AbsoluteTrace (a : F8) : F8 := a + a ^ 2 + a ^ 4

theorem psl28AbsoluteTrace_eq_zero_or_one (a : F8) :
    psl28AbsoluteTrace a = 0 ∨ psl28AbsoluteTrace a = 1 := by
  have ha8 : a ^ 8 = a := by
    rw [← card_F8_weight_four, FiniteField.pow_card]
  have ht : (psl28AbsoluteTrace a) ^ 2 = psl28AbsoluteTrace a := by
    dsimp [psl28AbsoluteTrace]
    have htwo := char2_weight_four
    rw [pow_two]
    linear_combination htwo * (a*a^2 + a*a^4 + a^2*a^4) + ha8
  rw [pow_two] at ht
  have hz : psl28AbsoluteTrace a * (psl28AbsoluteTrace a - 1) = 0 := by
    linear_combination ht
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- Trace-zero transporter, the projective matrix `[[1,1],[1,0]]`. -/
def psl28TraceZeroTransporter : Equiv.Perm (Fin 9) :=
  psl28Relabel (psl28Translation 1) * psl28Relabel psl28Inversion

/-- Trace-one transporter, the projective matrix `[[0,1],[1,1]]`. -/
def psl28TraceOneTransporter : Equiv.Perm (Fin 9) :=
  psl28Relabel psl28Inversion * psl28Relabel (psl28Translation 1)

theorem psl28TraceZeroTransporter_mem :
    psl28TraceZeroTransporter ∈ PSL28Natural :=
  PSL28Natural.mul_mem (PSL28Natural_translation_mem 1)
    PSL28Natural_inversion_mem

theorem psl28TraceOneTransporter_mem :
    psl28TraceOneTransporter ∈ PSL28Natural :=
  PSL28Natural.mul_mem PSL28Natural_inversion_mem
    (PSL28Natural_translation_mem 1)

private theorem trace_zero_transporter_on_infinity :
    psl28TraceZeroTransporter (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 (some 1) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_none]

private theorem trace_zero_transporter_on_zero :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 none := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_zero]

private theorem trace_zero_transporter_on_one :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 (some 0) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero]
  simpa only [one_add_one_eq_two] using char2_weight_four

private theorem trace_one_transporter_on_infinity :
    psl28TraceOneTransporter (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 (some 0) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_zero]

private theorem trace_one_transporter_on_zero :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 (some 1) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero]

private theorem trace_one_transporter_on_one :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 none := by
  have htwo : (1 : F8) + 1 = 0 := by
    simpa only [one_add_one_eq_two] using char2_weight_four
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation, htwo,
    psl28Inversion_zero]

private theorem trace_zero_formula (z : F8) (hz : z ≠ 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some ((z + 1) * z⁻¹)) := by
  simp [psl28TraceZeroTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero, hz]
  field_simp
  exact add_comm 1 z

private theorem trace_one_formula (z : F8) (hz : z + 1 ≠ 0) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some z)) =
      psl28LineEquivFin9 (some ((z + 1)⁻¹)) := by
  simp [psl28TraceOneTransporter, psl28Relabel, psl28Translation,
    psl28Inversion_some_of_ne_zero, hz]

private theorem neg_one_eq_one_weight_four : (-1 : F8) = 1 := by
  exact neg_eq_of_add_eq_zero_left (by
    simpa only [one_add_one_eq_two] using char2_weight_four)

private theorem pow8_eq_self_weight_four (a : F8) : a ^ 8 = a := by
  rw [← card_F8_weight_four, FiniteField.pow_card]

private theorem neg_self_weight_four (x : F8) : -x = x := by
  apply neg_eq_of_add_eq_zero_left
  calc x + x = (2 : F8) * x := by ring
    _ = 0 := by rw [char2_weight_four]; simp

private theorem trace_zero_parameter_identity (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) : (a + 1) * a⁻¹ = a ^ 2 := by
  dsimp [psl28AbsoluteTrace] at ht
  have hm : a * (1 + a + a ^ 3) = 0 := by linear_combination ht
  have ht' : 1 + a + a ^ 3 = 0 := (mul_eq_zero.mp hm).resolve_left ha0
  field_simp
  calc
    a + 1 = -(a ^ 3) := by
      apply eq_neg_of_add_eq_zero_left
      linear_combination ht'
    _ = a ^ 3 := neg_self_weight_four _

private theorem trace_zero_transporter_on_parameter (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some a)) =
      psl28LineEquivFin9 (some (a ^ 2)) := by
  rw [trace_zero_formula a ha0, trace_zero_parameter_identity a ha0 ht]

private theorem trace_zero_transporter_on_nucleus (a : F8) (ha0 : a ≠ 0)
    (ht : psl28AbsoluteTrace a = 0) :
    psl28TraceZeroTransporter (psl28LineEquivFin9 (some (a ^ 4))) =
      psl28LineEquivFin9 (some a) := by
  rw [trace_zero_formula (a ^ 4) (pow_ne_zero 4 ha0)]
  congr 2
  dsimp [psl28AbsoluteTrace] at ht
  have hm : a * (1 + a + a ^ 3) = 0 := by linear_combination ht
  have ht' : 1 + a + a ^ 3 = 0 := (mul_eq_zero.mp hm).resolve_left ha0
  field_simp
  have ha4 : a ^ 4 = a + a ^ 2 := by
    have h : a ^ 4 + (a + a ^ 2) = 0 := by linear_combination ht
    calc
      a ^ 4 = -(a + a ^ 2) := eq_neg_of_add_eq_zero_left h
      _ = a + a ^ 2 := neg_self_weight_four _
  have ha3 : a ^ 3 = a + 1 := by
    have h : a ^ 3 + (1 + a) = 0 := by linear_combination ht'
    calc
      a ^ 3 = -(1 + a) := eq_neg_of_add_eq_zero_left h
      _ = 1 + a := neg_self_weight_four _
      _ = a + 1 := add_comm _ _
  have hamul : a ^ 2 + a ^ 3 + a ^ 5 = 0 := by
    linear_combination a * ht
  have ha5 : a ^ 5 = a ^ 2 + a ^ 3 := by
    have h : a ^ 5 + (a ^ 2 + a ^ 3) = 0 := by linear_combination hamul
    calc
      a ^ 5 = -(a ^ 2 + a ^ 3) := eq_neg_of_add_eq_zero_left h
      _ = a ^ 2 + a ^ 3 := neg_self_weight_four _
  calc
    a ^ 4 + 1 = (a + a ^ 2) + 1 := by rw [ha4]
    _ = a ^ 2 + (a + 1) := by ring
    _ = a ^ 2 + a ^ 3 := by rw [ha3]
    _ = a ^ 5 := ha5.symm

private theorem trace_one_parameter_identity (a : F8) (ha1 : a ≠ 1)
    (ht : psl28AbsoluteTrace a = 1) : (a + 1)⁻¹ = a ^ 2 := by
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  dsimp [psl28AbsoluteTrace] at ht
  have htwo := char2_weight_four
  have hfactor : (a + 1) * (a ^ 3 + a ^ 2 + 1) = 0 := by
    linear_combination ht + (a ^ 3 + 1) * htwo
  have hparam : a ^ 3 + a ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left haadd
  field_simp
  calc
    1 = -(a ^ 3 + a ^ 2) := by
      apply eq_neg_of_add_eq_zero_left
      linear_combination hparam
    _ = a ^ 3 + a ^ 2 := neg_self_weight_four _
    _ = a ^ 2 * (a + 1) := by ring

private theorem trace_one_transporter_on_parameter (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) (ht : psl28AbsoluteTrace a = 1) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some a)) =
      psl28LineEquivFin9 (some (a ^ 2)) := by
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  rw [trace_one_formula a haadd, trace_one_parameter_identity a ha1 ht]

private theorem trace_one_transporter_on_nucleus (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) (ht : psl28AbsoluteTrace a = 1) :
    psl28TraceOneTransporter (psl28LineEquivFin9 (some (a ^ 4))) =
      psl28LineEquivFin9 (some a) := by
  have ha4add : a ^ 4 + 1 ≠ 0 := by
    intro h
    have ha4 : a ^ 4 = 1 := by
      linear_combination h - char2_weight_four
    have ha8 := pow8_eq_self_weight_four a
    apply ha1
    calc a = a ^ 8 := ha8.symm
      _ = (a ^ 4) ^ 2 := by ring
      _ = 1 := by rw [ha4]; simp
  rw [trace_one_formula (a ^ 4) ha4add]
  congr 2
  dsimp [psl28AbsoluteTrace] at ht
  have htwo := char2_weight_four
  have haadd : a + 1 ≠ 0 := by
    intro h
    apply ha1
    exact (eq_neg_of_add_eq_zero_left h).trans neg_one_eq_one_weight_four
  have hfactor : (a + 1) * (a ^ 3 + a ^ 2 + 1) = 0 := by
    linear_combination ht + (a ^ 3 + 1) * htwo
  have hparam : a ^ 3 + a ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left haadd
  field_simp
  have ha4add : a ^ 4 + a ^ 2 = a + 1 := by
    have h : a + a ^ 2 + a ^ 4 + 1 = 0 := by
      linear_combination ht + htwo
    calc
      a ^ 4 + a ^ 2 = -(a + 1) := by
        apply eq_neg_of_add_eq_zero_left
        linear_combination h
      _ = a + 1 := neg_self_weight_four _
  have hmul : a ^ 5 + a ^ 4 + a ^ 2 = 0 := by
    linear_combination a ^ 2 * hparam
  have ha5 : a ^ 5 = a ^ 4 + a ^ 2 := by
    have h : a ^ 5 + (a ^ 4 + a ^ 2) = 0 := by linear_combination hmul
    calc
      a ^ 5 = -(a ^ 4 + a ^ 2) := eq_neg_of_add_eq_zero_left h
      _ = a ^ 4 + a ^ 2 := neg_self_weight_four _
  have htarget : a * (a ^ 4 + 1) = 1 := by
    calc
      a * (a ^ 4 + 1) = a ^ 5 + a := by ring
      _ = (a ^ 4 + a ^ 2) + a := by rw [ha5]
      _ = (a + 1) + a := by rw [ha4add]
      _ = 1 := by
        calc
          (a + 1) + a = (2 : F8) * a + 1 := by ring
          _ = 1 := by rw [char2_weight_four]; simp
  exact htarget.symm

/-- The trace-selected projective element simultaneously transports the
normalized four-set and its distinguished nucleus.  This is the block-level
`same-g` statement; no enumeration of `F8` is used. -/
theorem PSL28_normalized_four_same_g_blocks (a : F8) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      (psl28NormalizedFourFin a).image g = psl28NormalizedFourFin (a ^ 2) ∧
      g (psl28LineEquivFin9 (some (a ^ 4))) =
        psl28LineEquivFin9 (some a) := by
  rcases psl28AbsoluteTrace_eq_zero_or_one a with ht | ht
  · refine ⟨psl28TraceZeroTransporter, psl28TraceZeroTransporter_mem, ?_,
      trace_zero_transporter_on_nucleus a ha0 ht⟩
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, psl28NormalizedFourFin, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · rw [trace_zero_transporter_on_infinity]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [trace_zero_transporter_on_zero]
        exact Or.inl rfl
      · rw [trace_zero_transporter_on_one]
        exact Or.inr (Or.inl rfl)
      · rw [trace_zero_transporter_on_parameter a ha0 ht]
        exact Or.inr (Or.inr (Or.inr rfl))
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨psl28LineEquivFin9 (some 0), Or.inr (Or.inl rfl),
          trace_zero_transporter_on_zero⟩
      · exact ⟨psl28LineEquivFin9 (some 1), Or.inr (Or.inr (Or.inl rfl)),
          trace_zero_transporter_on_one⟩
      · exact ⟨psl28LineEquivFin9 none, Or.inl rfl,
          trace_zero_transporter_on_infinity⟩
      · exact ⟨psl28LineEquivFin9 (some a), Or.inr (Or.inr (Or.inr rfl)),
          trace_zero_transporter_on_parameter a ha0 ht⟩
  · refine ⟨psl28TraceOneTransporter, psl28TraceOneTransporter_mem, ?_,
      trace_one_transporter_on_nucleus a ha0 ha1 ht⟩
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, psl28NormalizedFourFin, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl
      · rw [trace_one_transporter_on_infinity]
        exact Or.inr (Or.inl rfl)
      · rw [trace_one_transporter_on_zero]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [trace_one_transporter_on_one]
        exact Or.inl rfl
      · rw [trace_one_transporter_on_parameter a ha0 ha1 ht]
        exact Or.inr (Or.inr (Or.inr rfl))
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨psl28LineEquivFin9 (some 1), Or.inr (Or.inr (Or.inl rfl)),
          trace_one_transporter_on_one⟩
      · exact ⟨psl28LineEquivFin9 none, Or.inl rfl,
          trace_one_transporter_on_infinity⟩
      · exact ⟨psl28LineEquivFin9 (some 0), Or.inr (Or.inl rfl),
          trace_one_transporter_on_zero⟩
      · exact ⟨psl28LineEquivFin9 (some a), Or.inr (Or.inr (Or.inr rfl)),
          trace_one_transporter_on_parameter a ha0 ha1 ht⟩

private theorem normalized_four_source_stabilizer_fixed_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x y : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y)
    (u v : Fin 9) (hu : u ∈ psl28NormalizedFourFin a)
    (hv : v ∈ psl28NormalizedFourFin a) : y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_fourFin A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ : x.rightAct τ = x := by
    funext z
    have hm : x z = true ↔ x (τ z) = true := by
      rw [← BoolSeq.mem_lambda, ← BoolSeq.mem_lambda, hx]
      simpa [A] using hτS z
    change x (τ z) = x z
    cases h1 : x z <;> cases h2 : x (τ z) <;> simp_all
  have he := congrFun (hy τ hτ hxτ) u
  simpa [huv] using he.symm

private theorem normalized_four_residual_stabilizer_fixed_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x y : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y)
    (u v : Fin 9)
    (hu : u ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a^4))})
    (hv : v ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a^4))}) : y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_residual A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ : x.rightAct τ = x := by
    funext z
    have hm : x z = true ↔ x (τ z) = true := by
      rw [← BoolSeq.mem_lambda, ← BoolSeq.mem_lambda, hx]
      simpa [A] using hτS z
    change x (τ z) = x z
    cases h1 : x z <;> cases h2 : x (τ z) <;> simp_all
  have he := congrFun (hy τ hτ hxτ) u
  simpa [huv] using he.symm

private theorem frobenius_point_infinity :
    pgammaL28Frobenius (psl28LineEquivFin9 none) =
      psl28LineEquivFin9 none := by
  simp [pgammaL28Frobenius, pgammaL28FrobeniusLine, psl28Relabel,
    frobeniusF8]

private theorem frobenius_point_some (t : F8) :
    pgammaL28Frobenius (psl28LineEquivFin9 (some t)) =
      psl28LineEquivFin9 (some (t^2)) := by
  simp [pgammaL28Frobenius, pgammaL28FrobeniusLine, psl28Relabel,
    frobeniusF8]

private theorem frobenius_point_zero :
    pgammaL28Frobenius (psl28LineEquivFin9 (some 0)) =
      psl28LineEquivFin9 (some 0) := by
  simpa using frobenius_point_some 0

private theorem frobenius_point_one :
    pgammaL28Frobenius (psl28LineEquivFin9 (some 1)) =
      psl28LineEquivFin9 (some 1) := by
  simpa using frobenius_point_some 1

private theorem frobenius_normalized_four_map (t : F8) :
    (psl28NormalizedFourFin t).image pgammaL28Frobenius =
      psl28NormalizedFourFin (t^2) := by
  rw [psl28NormalizedFourFin, psl28NormalizedFourFin,
    Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton, frobenius_point_infinity, frobenius_point_zero,
    frobenius_point_one, frobenius_point_some]

private theorem frobenius_normalized_four_map_to_base (a : F8)
    (ha8 : a^8 = a) :
    (psl28NormalizedFourFin (a^4)).image pgammaL28Frobenius =
      psl28NormalizedFourFin a := by
  rw [frobenius_normalized_four_map]
  congr 1
  rw [show (a^4)^2 = a^8 by ring, ha8]

private theorem frobenius_normalized_four_nucleus (a : F8)
    (_ha8 : a^8 = a) :
    pgammaL28Frobenius (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)) := by
  rw [frobenius_point_some]
  congr 2
  ring

private theorem frobenius_normalized_four_blocks (a : F8) (ha8 : a^8 = a) :
    (psl28NormalizedFourFin (a^4)).image pgammaL28Frobenius =
        psl28NormalizedFourFin a ∧
      pgammaL28Frobenius (psl28LineEquivFin9 (some (a^2))) =
        psl28LineEquivFin9 (some (a^4)) := by
  exact ⟨frobenius_normalized_four_map_to_base a ha8,
    frobenius_normalized_four_nucleus a ha8⟩

private theorem normalized_four_same_partition
    (a : F8) (q r : Equiv.Perm (Fin 9))
    (hqS : (psl28NormalizedFourFin (a^4)).image q = psl28NormalizedFourFin a)
    (hrS : (psl28NormalizedFourFin (a^4)).image r = psl28NormalizedFourFin a)
    (hqN : q (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)))
    (hrN : r (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4))) (z : Fin 9) :
    (q z ∈ psl28NormalizedFourFin a ∧ r z ∈ psl28NormalizedFourFin a) ∨
    (q z = psl28LineEquivFin9 (some (a^4)) ∧
      r z = psl28LineEquivFin9 (some (a^4))) ∨
    (q z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
        {psl28LineEquivFin9 (some (a^4))} ∧
      r z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
        {psl28LineEquivFin9 (some (a^4))}) := by
  by_cases hzS : z ∈ psl28NormalizedFourFin (a^4)
  · left
    exact ⟨by rw [← hqS]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩,
      by rw [← hrS]; exact Finset.mem_image.mpr ⟨z, hzS, rfl⟩⟩
  · by_cases hzN : z = psl28LineEquivFin9 (some (a^2))
    · right; left; simpa [hzN] using And.intro hqN hrN
    · right; right
      have outside (s : Equiv.Perm (Fin 9))
          (hsS : (psl28NormalizedFourFin (a^4)).image s =
            psl28NormalizedFourFin a)
          (hsN : s (psl28LineEquivFin9 (some (a^2))) =
            psl28LineEquivFin9 (some (a^4))) :
          s z ∈ (Finset.univ \ psl28NormalizedFourFin a) \
            {psl28LineEquivFin9 (some (a^4))} := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hm
          rw [← hsS] at hm
          obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hm
          exact hzS (s.injective he ▸ hw)
        · intro he
          exact hzN (s.injective (he.trans hsN.symm))
      exact ⟨outside q hqS hqN, outside r hrS hrN⟩

/-- Frobenius and one element of `PSL(2,8)` have the same incidence on a
standard four-set and on every target fixed by its stabilizer. -/
theorem PSL28_normalized_four_frobenius_same_g_incidence
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x : BoolSeq 9)
    (hx : x.lambda = psl28NormalizedFourFin a) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  classical
  have ha8 : a^8 = a := pow8_eq_self_weight_four a
  have ha4one : a^4 ≠ 1 := by
    intro h
    apply ha1
    calc a = a^8 := ha8.symm
      _ = (a^4)^2 := by ring
      _ = 1 := by rw [h]; simp
  obtain ⟨g, hg, hgS0, hgN0⟩ :=
    PSL28_normalized_four_same_g_blocks (a^4) (pow_ne_zero 4 ha0) ha4one
  have hp8 : (a^4)^2 = a := by rw [show (a^4)^2=a^8 by ring, ha8]
  have hp16 : (a^4)^4 = a^2 := by
    calc (a^4)^4 = (a^8)^2 := by ring
      _ = a^2 := by rw [ha8]
  have hgS : (psl28NormalizedFourFin (a^4)).image g =
      psl28NormalizedFourFin a := by simpa [hp8] using hgS0
  have hgN : g (psl28LineEquivFin9 (some (a^2))) =
      psl28LineEquivFin9 (some (a^4)) := by simpa [hp16] using hgN0
  obtain ⟨hFS, hFN⟩ := frobenius_normalized_four_blocks a ha8
  have sameBlock (z : Fin 9) :=
    normalized_four_same_partition a pgammaL28Frobenius g hFS hgS hFN hgN z
  refine ⟨g, hg, ?_, ?_⟩
  · funext z
    change x (pgammaL28Frobenius z) = x (g z)
    rcases sameBlock z with hS | hN | hR
    · have h1 : x (pgammaL28Frobenius z) = true := by
        rw [← BoolSeq.mem_lambda, hx]; exact hS.1
      have h2 : x (g z) = true := by rw [← BoolSeq.mem_lambda, hx]; exact hS.2
      simp [h1, h2]
    · rw [hN.1, hN.2]
    · have h1 : x (pgammaL28Frobenius z) = false := by
        cases h : x (pgammaL28Frobenius z) <;>
          simp_all [← BoolSeq.mem_lambda, hx, Finset.mem_sdiff]
      have h2 : x (g z) = false := by
        cases h : x (g z) <;>
          simp_all [← BoolSeq.mem_lambda, hx, Finset.mem_sdiff]
      simp [h1, h2]
  · intro y hy
    funext z
    change y (pgammaL28Frobenius z) = y (g z)
    rcases sameBlock z with hS | hN | hR
    · exact normalized_four_source_stabilizer_fixed_constant
        a ha0 ha1 x y hx hy _ _ hS.1 hS.2
    · rw [hN.1, hN.2]
    · exact normalized_four_residual_stabilizer_fixed_constant
        a ha0 ha1 x y hx hy _ _ hR.1 hR.2

private theorem frobenius_conjugate_PSL28_factor
    (q : Equiv.Perm (Fin 9)) (hq : q ∈ PSL28Natural) :
    ∃ p : Equiv.Perm (Fin 9), p ∈ PSL28Natural ∧
      q⁻¹ * pgammaL28Frobenius * q = pgammaL28Frobenius * p := by
  let p := pgammaL28Frobenius⁻¹ * q⁻¹ * pgammaL28Frobenius * q
  have hFinv : pgammaL28Frobenius⁻¹ ∈ PSL28Natural.normalizer :=
    PSL28Natural.normalizer.inv_mem pgammaL28Frobenius_mem_normalizer
  have hc : pgammaL28Frobenius⁻¹ * q⁻¹ *
      (pgammaL28Frobenius⁻¹)⁻¹ ∈ PSL28Natural :=
    (Subgroup.mem_normalizer_iff.mp hFinv q⁻¹).mp (PSL28Natural.inv_mem hq)
  have hp : p ∈ PSL28Natural := by
    simpa only [p, inv_inv, mul_assoc] using PSL28Natural.mul_mem hc hq
  refine ⟨p, hp, ?_⟩
  dsimp [p]
  group

private theorem conjugate_frobenius_same_g_incidence
    (x : BoolSeq 9) (q p g₀ : Equiv.Perm (Fin 9))
    (hq : q ∈ PSL28Natural) (hp : p ∈ PSL28Natural)
    (hg₀ : g₀ ∈ PSL28Natural)
    (hconj : q⁻¹ * pgammaL28Frobenius * q = pgammaL28Frobenius * p)
    (hx₀ : (x.rightAct q).rightAct pgammaL28Frobenius =
      (x.rightAct q).rightAct g₀)
    (htargets : ∀ y : BoolSeq 9,
      (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
        x.rightAct τ = x → y.rightAct τ = y) →
      (y.rightAct q).rightAct pgammaL28Frobenius =
        (y.rightAct q).rightAct g₀) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  let g := q * (g₀ * p) * q⁻¹
  have hg : g ∈ PSL28Natural :=
    PSL28Natural.mul_mem
      (PSL28Natural.mul_mem hq (PSL28Natural.mul_mem hg₀ hp))
      (PSL28Natural.inv_mem hq)
  have hleft : q * (q⁻¹ * pgammaL28Frobenius * q) * q⁻¹ =
      pgammaL28Frobenius := by group
  have hright : q * (g₀ * p) * q⁻¹ = g := rfl
  refine ⟨g, hg, ?_, ?_⟩
  · have h := congrArg (fun z : BoolSeq 9 => z.rightAct p) hx₀
    have ht : (x.rightAct q).rightAct
          (q⁻¹ * pgammaL28Frobenius * q) =
        (x.rightAct q).rightAct (g₀ * p) := by
      rw [hconj]
      simpa only [← BoolSeq.rightAct_mul] using h
    have hb := congrArg (fun z : BoolSeq 9 => z.rightAct q⁻¹) ht
    simpa only [← BoolSeq.rightAct_mul, hleft, hright] using hb
  · intro y hy
    have hy₀ := htargets y hy
    have h := congrArg (fun z : BoolSeq 9 => z.rightAct p) hy₀
    have ht : (y.rightAct q).rightAct
          (q⁻¹ * pgammaL28Frobenius * q) =
        (y.rightAct q).rightAct (g₀ * p) := by
      rw [hconj]
      simpa only [← BoolSeq.rightAct_mul] using h
    have hb := congrArg (fun z : BoolSeq 9 => z.rightAct q⁻¹) ht
    simpa only [← BoolSeq.rightAct_mul, hleft, hright] using hb

/-- Frobenius and one element of `PSL(2,8)` have the same incidence on every
weight-four source and every target fixed by its setwise stabilizer. -/
theorem PSL28Natural_weight_four_frobenius_same_g_incidence
    (x : BoolSeq 9) (hx : x.lambda.card = 4) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  classical
  obtain ⟨N⟩ := PSL28FourSetNormalForm.exists x hx
  let standard : BoolSeq 9 := x.rightAct N.q
  have hstandard : x.rightAct N.q = standard := rfl
  obtain ⟨g₀, hg₀, hx₀, hy₀⟩ :=
    PSL28_normalized_four_frobenius_same_g_incidence N.a N.ha0 N.ha1
      standard (by simpa [standard] using N.support_eq)
  obtain ⟨p, hp, hconj⟩ := frobenius_conjugate_PSL28_factor N.q N.hq
  apply conjugate_frobenius_same_g_incidence x N.q p g₀ N.hq hp hg₀ hconj
    (by simpa [standard] using hx₀)
  intro y hy
  apply hy₀ (y.rightAct N.q)
  exact PSL28_fixedTarget_transport_to_normalForm x standard y N.q N.hq hstandard hy

private theorem complement_rightAct_weight_five (z : BoolSeq 9)
    (σ : Equiv.Perm (Fin 9)) :
    z.complement.rightAct σ = (z.rightAct σ).complement := by
  rfl

private theorem complement_stabilizer_iff_weight_five (z : BoolSeq 9)
    (σ : Equiv.Perm (Fin 9)) :
    z.complement.rightAct σ = z.complement ↔ z.rightAct σ = z := by
  constructor
  · intro h
    have hc := congrArg BoolSeq.complement h
    simpa only [complement_rightAct_weight_five,
      BoolSeq.complement_complement] using hc
  · intro h
    rw [complement_rightAct_weight_five, h]

/-- The complementary weight-five layer inherits the simultaneous Frobenius
incidence statement from weight four. -/
theorem PSL28Natural_weight_five_frobenius_same_g_incidence
    (x : BoolSeq 9) (hx : x.lambda.card = 5) :
    ∃ g : Equiv.Perm (Fin 9), g ∈ PSL28Natural ∧
      x.rightAct pgammaL28Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 9,
        (∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL28Frobenius = y.rightAct g := by
  let xc := x.complement
  have hxc : xc.lambda.card = 4 := by
    dsimp [xc]
    rw [BoolSeq.lambda_complement, Finset.card_compl, Fintype.card_fin, hx]
  obtain ⟨g, hg, hxcg, hyg⟩ :=
    PSL28Natural_weight_four_frobenius_same_g_incidence xc hxc
  refine ⟨g, hg, ?_, ?_⟩
  · have hc := congrArg BoolSeq.complement hxcg
    simpa only [xc, complement_rightAct_weight_five,
      BoolSeq.complement_complement] using hc
  · intro y hy
    apply hyg y
    intro τ hτ hτx
    exact hy τ hτ ((complement_stabilizer_iff_weight_five x τ).mp hτx)

private theorem PSL28_fixedTarget_frobenius
    (x y : BoolSeq 9)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  intro τ hτ hxτ
  let q := pgammaL28Frobenius * τ * pgammaL28Frobenius⁻¹
  have hq : q ∈ PSL28Natural := by
    exact (Subgroup.mem_normalizer_iff.mp pgammaL28Frobenius_mem_normalizer τ).mp hτ
  have hxq : x.rightAct q = x := by
    have h := congrArg (fun z : BoolSeq 9 =>
      z.rightAct pgammaL28Frobenius⁻¹) hxτ
    simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h
  have hyq := hy q hq hxq
  have h := congrArg (fun z : BoolSeq 9 =>
    z.rightAct pgammaL28Frobenius) hyq
  simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h

/-- A stabilizer-fixed target for an arbitrary weight-four source remains
stabilizer-fixed after transporting both rows by Frobenius.  No orbit,
incidence, or normal-form premise is exposed to the caller. -/
theorem PSL28_fixedTarget_frobenius_of_card_four
    (x y : BoolSeq 9) (hx : x.lambda.card = 4)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  exact PSL28_fixedTarget_frobenius x y hy

/-- The complementary weight-five layer has the same unconditional Frobenius
fixed-target transport statement. -/
theorem PSL28_fixedTarget_frobenius_of_card_five
    (x y : BoolSeq 9) (hx : x.lambda.card = 5)
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      x.rightAct τ = x → y.rightAct τ = y) :
    ∀ τ : Equiv.Perm (Fin 9), τ ∈ PSL28Natural →
      (x.rightAct pgammaL28Frobenius).rightAct τ =
        x.rightAct pgammaL28Frobenius →
      (y.rightAct pgammaL28Frobenius).rightAct τ =
        y.rightAct pgammaL28Frobenius := by
  exact PSL28_fixedTarget_frobenius x y hy

end
end Q2CloseoutPSL28Internal

namespace Q2CloseoutPSL28Internal
noncomputable section
open BoolSeq

/-- The same-`g` fixed-target property for one ambient permutation. -/
def FixedTargetGood {n : Nat} (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : BoolSeq n,
    ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ x.rightAct σ = x.rightAct g ∧
      ∀ y : BoolSeq n,
        (∀ τ : Equiv.Perm (Fin n), τ ∈ G → x.rightAct τ = x →
          y.rightAct τ = y) →
        y.rightAct σ = y.rightAct g

/-- All ten weights `0,...,9` satisfy the Frobenius same-`g` statement. -/
theorem PSL28Natural_frobenius_fixedTargetGood :
    FixedTargetGood PSL28Natural pgammaL28Frobenius := by
  intro x
  have hcard : x.lambda.card ≤ 9 := by
    calc
      x.lambda.card ≤ (Finset.univ : Finset (Fin 9)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 9 := by simp
  have hweight : x.lambda.card = 0 ∨ x.lambda.card = 1 ∨
      x.lambda.card = 2 ∨ x.lambda.card = 3 ∨ x.lambda.card = 4 ∨
      x.lambda.card = 5 ∨ x.lambda.card = 6 ∨ x.lambda.card = 7 ∨
      x.lambda.card = 8 ∨ x.lambda.card = 9 := by
    omega
  rcases hweight with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · exact PSL28Natural_weight_four_frobenius_same_g_incidence x h4
  · exact PSL28Natural_weight_five_frobenius_same_g_incidence x h5
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega
  · apply PSL28Natural_low_high_frobenius_same_g_incidence x
    omega

end
end Q2CloseoutPSL28Internal
