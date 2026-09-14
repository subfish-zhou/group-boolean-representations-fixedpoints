import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePGammaL28

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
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
end BooleanFixedPointSymmetry.DanusTransitive
