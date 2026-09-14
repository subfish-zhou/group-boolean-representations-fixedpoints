import PermGroupBoolean.Q2fpf.L10PGL29MiddleIncidence

/-! The genuine fractional-transporter certificate for the 72-element
weight-five orbit of `PGL(2,9)`. -/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29

noncomputable section
set_option maxHeartbeats 1000000

local instance orbit72CertificateFintypeF9 : Fintype F9 := Fintype.ofFinite _

private abbrev ω : F9 := pgl29Omega

private theorem omega_sq : ω ^ 2 = -1 := pgl29Omega_sq

private theorem omega_ne_zero : ω ≠ 0 := by
  intro h
  have := omega_sq
  rw [h] at this
  norm_num at this

private theorem three_eq_zero : (3 : F9) = 0 := by
  exact CharP.cast_eq_zero F9 3

private theorem two_eq_neg_one : (2 : F9) = -1 := by
  rw [show (2 : F9) = 3 - 1 by norm_num, three_eq_zero]
  simp

private theorem four_eq_one : (4 : F9) = 1 := by
  rw [show (4 : F9) = 3 + 1 by norm_num, three_eq_zero]
  simp

private theorem five_eq_two : (5 : F9) = 2 := by
  rw [show (5 : F9) = 3 + 2 by norm_num, three_eq_zero]
  simp

private theorem one_ne_neg_one : (1 : F9) ≠ -1 := by
  intro h
  have htwo : (2 : F9) = 0 := by
    calc
      (2 : F9) = 1 + 1 := by norm_num
      _ = 1 + -1 := congrArg (fun x : F9 => 1 + x) h
      _ = 0 := by simp
  have : (3 : Nat) ∣ 2 := (CharP.cast_eq_zero_iff F9 3 2).mp htwo
  norm_num at this

private theorem omega_ne_one : ω ≠ 1 := by
  intro h
  have hs := omega_sq
  rw [h] at hs
  exact one_ne_neg_one (by simpa using hs)

private theorem omega_ne_neg_one : ω ≠ -1 := by
  intro h
  have hs := omega_sq
  rw [h] at hs
  exact one_ne_neg_one (by simpa using hs)

private theorem one_add_two_omega_ne_zero : (1 + 2 * ω : F9) ≠ 0 := by
  intro h
  have hw : ω = 1 := by
    rw [two_eq_neg_one] at h
    have h' : 1 - ω = 0 := by simpa [sub_eq_add_neg] using h
    exact (sub_eq_zero.mp h').symm
  have := omega_sq
  rw [hw] at this
  have : (1 : F9) = -1 := by simpa using this
  exact one_ne_neg_one this

private theorem omega_inv : ω⁻¹ = -ω := by
  field_simp [omega_ne_zero]
  simp [omega_sq]

private theorem omega_cube : ω ^ 3 = -ω := by
  rw [show ω ^ 3 = ω ^ 2 * ω by ring, omega_sq]
  ring

private theorem omega_four : ω ^ 4 = 1 := by
  rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring, omega_sq]
  ring

private theorem omega_six : ω ^ 6 = -1 := by
  rw [show ω ^ 6 = (ω ^ 2) ^ 3 by ring, omega_sq]
  ring

private theorem inv_one_sub_omega : (1 - ω)⁻¹ = -1 - ω := by
  have h : (1 - ω : F9) ≠ 0 := sub_ne_zero.mpr omega_ne_one.symm
  apply (mul_left_cancel₀ h)
  rw [mul_inv_cancel₀ h]
  symm
  calc
    (1 - ω) * (-1 - ω) = -1 + ω ^ 2 := by ring
    _ = -2 := by rw [omega_sq]; ring
    _ = 1 := by rw [two_eq_neg_one]; ring

private theorem inv_neg_omega_neg_one : (-ω + -1)⁻¹ = 1 - ω := by
  have h : (-ω + -1 : F9) ≠ 0 := by
    intro hz
    apply omega_ne_neg_one
    calc
      ω = -(-ω) := by ring
      _ = -1 := by rw [show -ω = 1 by linear_combination hz]
  apply (mul_left_cancel₀ h)
  rw [mul_inv_cancel₀ h]
  symm
  calc
    (-ω + -1) * (1 - ω) = ω ^ 2 - 1 := by ring
    _ = -2 := by rw [omega_sq]; ring
    _ = 1 := by rw [two_eq_neg_one]; ring

private noncomputable def orbit72Source : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none,
   pgl29LineEquivFin10 (some 0),
   pgl29LineEquivFin10 (some 1),
   pgl29LineEquivFin10 (some ω),
   pgl29LineEquivFin10 (some (1 + 2 * ω))}

private noncomputable def orbit72Transporter : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Dilation (Units.mk0 (1 + 2 * ω)
    one_add_two_omega_ne_zero)⁻¹) *
  pgl29Relabel (pgl29Translation ω)

-- The order-five stabilizer used on both point orbits.  On affine points it is
-- `z ↦ 1 / (ω z + 2ω)`.
private noncomputable def orbit72Stabilizer : Equiv.Perm (Fin 10) :=
  pgl29Relabel pgl29Inversion *
  pgl29Relabel (pgl29Dilation (Units.mk0 ω omega_ne_zero)) *
  pgl29Relabel (pgl29Translation 2)

private theorem orbit72Transporter_mem : orbit72Transporter ∈ PGL29Natural := by
  exact PGL29Natural.mul_mem
    (PGL29Natural_dilation_mem _)
    (PGL29Natural_translation_mem _)

private theorem orbit72Stabilizer_mem : orbit72Stabilizer ∈ PGL29Natural := by
  exact PGL29Natural.mul_mem
    (PGL29Natural.mul_mem PGL29Natural_inversion_mem
      (PGL29Natural_dilation_mem _))
    (PGL29Natural_translation_mem _)

private theorem f9_cases (x : F9) :
    x = 0 ∨ x = ω ∨ x = 2 * ω ∨ x = 1 ∨ x = 1 + ω ∨
    x = 1 + 2 * ω ∨ x = 2 ∨ x = 2 + ω ∨ x = 2 + 2 * ω := by
  have hcard : Fintype.card F9 = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hp : x ^ 9 = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hprod :
      x * (x - ω) * (x - 2 * ω) * (x - 1) * (x - (1 + ω)) *
        (x - (1 + 2 * ω)) * (x - 2) * (x - (2 + ω)) *
        (x - (2 + 2 * ω)) = 0 := by
    rw [show x * (x - ω) * (x - 2 * ω) * (x - 1) * (x - (1 + ω)) *
        (x - (1 + 2 * ω)) * (x - 2) * (x - (2 + ω)) *
        (x - (2 + 2 * ω)) = x ^ 9 - x by
      rw [two_eq_neg_one]
      have hs := omega_sq
      ring_nf
      simp [hs, omega_four, omega_six, three_eq_zero]
      rw [two_eq_neg_one]
      ring]
    rw [hp]
    simp
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · rcases mul_eq_zero.mp h with h | h
              · rcases mul_eq_zero.mp h with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (sub_eq_zero.mp h))
              · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h))))))))

private theorem T_none :
    orbit72Stabilizer (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 (some 0) := by
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation]

private theorem T_zero :
    orbit72Stabilizer (pgl29LineEquivFin10 (some 0)) =
      pgl29LineEquivFin10 (some ω) := by
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one, omega_ne_zero, omega_inv, omega_sq]

private theorem T_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some ω)) =
      pgl29LineEquivFin10 (some (1 + 2 * ω)) := by
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]
  have harg : ω * (ω + -1) = -ω + -1 := by
    calc
      ω * (ω + -1) = ω ^ 2 - ω := by ring
      _ = -1 - ω := by rw [omega_sq]
      _ = -ω + -1 := by ring
  rw [harg]
  have hn : (-ω + -1 : F9) ≠ 0 := by
    intro hz
    apply omega_ne_neg_one
    calc
      ω = -(-ω) := by ring
      _ = -1 := by rw [show -ω = 1 by linear_combination hz]
  rw [pgl29Inversion_some _ hn, inv_neg_omega_neg_one]
  congr 2
  ring

private theorem T_one_two_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some (1 + 2 * ω))) =
      pgl29LineEquivFin10 (some 1) := by
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one, omega_ne_zero, omega_sq, omega_inv]
  rw [show ω * ω = -1 by simpa [pow_two] using omega_sq]
  simp

private theorem T_one :
    orbit72Stabilizer (pgl29LineEquivFin10 (some 1)) =
      pgl29LineEquivFin10 none := by
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]

private theorem T_affine_of_mul (x y : F9)
    (h : (ω * (x + 2)) * y = 1) :
    orbit72Stabilizer (pgl29LineEquivFin10 (some x)) =
      pgl29LineEquivFin10 (some y) := by
  have hn : (ω * (x + 2) : F9) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hi : (ω * (x + 2))⁻¹ = y := by
    apply (mul_left_cancel₀ hn)
    rw [mul_inv_cancel₀ hn]
    exact h.symm
  simp [orbit72Stabilizer, pgl29Relabel, pgl29Translation, pgl29Dilation]
  rw [pgl29Inversion_some _ hn, hi]

private theorem T_two_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some (2 * ω))) =
      pgl29LineEquivFin10 (some (2 + 2 * ω)) := by
  apply T_affine_of_mul
  rw [two_eq_neg_one]
  ring_nf
  rw [omega_sq, omega_cube, two_eq_neg_one]
  ring

private theorem T_one_add_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some (1 + ω))) =
      pgl29LineEquivFin10 (some 2) := by
  apply T_affine_of_mul
  rw [two_eq_neg_one]
  ring_nf
  rw [omega_sq]
  ring

private theorem T_two :
    orbit72Stabilizer (pgl29LineEquivFin10 (some 2)) =
      pgl29LineEquivFin10 (some (2 * ω)) := by
  apply T_affine_of_mul
  rw [two_eq_neg_one]
  ring_nf
  rw [omega_sq, two_eq_neg_one]
  ring

private theorem T_two_add_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some (2 + ω))) =
      pgl29LineEquivFin10 (some (1 + ω)) := by
  apply T_affine_of_mul
  rw [two_eq_neg_one]
  ring_nf
  simp [omega_sq, omega_cube, two_eq_neg_one]

private theorem T_two_add_two_omega :
    orbit72Stabilizer (pgl29LineEquivFin10 (some (2 + 2 * ω))) =
      pgl29LineEquivFin10 (some (2 + ω)) := by
  apply T_affine_of_mul
  rw [two_eq_neg_one]
  ring_nf
  simp [omega_sq, omega_cube, two_eq_neg_one]

private theorem stabilizer_preserves_source :
    Finset.map orbit72Stabilizer.toEmbedding orbit72Source = orbit72Source := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    simp only [orbit72Source, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp [T_none]
    · simp [T_zero]
    · simp [T_one]
    · simp [T_omega]
    · simp [T_one_two_omega]
  · simp

private theorem source_transport_forward :
    Finset.map pgammaL29Frobenius.symm.toEmbedding orbit72Source =
      {pgl29LineEquivFin10 none,
       pgl29LineEquivFin10 (some 0),
       pgl29LineEquivFin10 (some 1),
       pgl29LineEquivFin10 (some (2 * ω)),
       pgl29LineEquivFin10 (some (1 + ω))} := by
  have hnone :
      pgammaL29Frobenius.symm (pgl29LineEquivFin10 none) =
        pgl29LineEquivFin10 none := by
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, Equiv.symm_apply_eq]
  have hzero :
      pgammaL29Frobenius.symm (pgl29LineEquivFin10 (some 0)) =
        pgl29LineEquivFin10 (some 0) := by
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, Equiv.symm_apply_eq]
  have hone :
      pgammaL29Frobenius.symm (pgl29LineEquivFin10 (some 1)) =
        pgl29LineEquivFin10 (some 1) := by
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, Equiv.symm_apply_eq]
  have homega :
      pgammaL29Frobenius.symm (pgl29LineEquivFin10 (some ω)) =
        pgl29LineEquivFin10 (some (2 * ω)) := by
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, Equiv.symm_apply_eq, two_eq_neg_one]
    ring_nf
    rw [omega_cube]
    ring
  have honeTwoOmega :
      pgammaL29Frobenius.symm (pgl29LineEquivFin10 (some (1 + 2 * ω))) =
        pgl29LineEquivFin10 (some (1 + ω)) := by
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
      pgl29Relabel, Equiv.symm_apply_eq, two_eq_neg_one]
    ring_nf
    rw [omega_cube, three_eq_zero]
    ring
  simp [orbit72Source, Finset.map_insert, Finset.map_singleton, hnone, hzero, hone, homega,
    honeTwoOmega]

private theorem Transporter_symm_none :
    orbit72Transporter.symm (pgl29LineEquivFin10 none) =
      pgl29LineEquivFin10 none := by
  rw [Equiv.symm_apply_eq]
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation]

private theorem Transporter_symm_zero :
    orbit72Transporter.symm (pgl29LineEquivFin10 (some 0)) =
      pgl29LineEquivFin10 (some (2 * ω)) := by
  rw [Equiv.symm_apply_eq]
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]

private theorem Transporter_symm_one :
    orbit72Transporter.symm (pgl29LineEquivFin10 (some 1)) =
      pgl29LineEquivFin10 (some (1 + ω)) := by
  rw [Equiv.symm_apply_eq]
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]
  rw [show (1 + -ω : F9) = 1 - ω by ring, inv_one_sub_omega]
  ring_nf
  rw [omega_sq, three_eq_zero]
  ring

private theorem Transporter_symm_omega :
    orbit72Transporter.symm (pgl29LineEquivFin10 (some ω)) =
      pgl29LineEquivFin10 (some 1) := by
  rw [Equiv.symm_apply_eq]
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]
  rw [show (1 + -ω : F9) = 1 - ω by ring, inv_one_sub_omega]
  ring_nf
  rw [omega_sq, two_eq_neg_one]
  ring

private theorem Transporter_symm_one_two_omega :
    orbit72Transporter.symm (pgl29LineEquivFin10 (some (1 + 2 * ω))) =
      pgl29LineEquivFin10 (some 0) := by
  rw [Equiv.symm_apply_eq]
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one]
  rw [show (1 + -ω : F9) = 1 - ω by ring, inv_one_sub_omega]
  ring_nf
  rw [omega_sq]
  ring

private theorem source_transport :
    Finset.map pgammaL29Frobenius.symm.toEmbedding orbit72Source =
      Finset.map orbit72Transporter.symm.toEmbedding orbit72Source := by
  rw [source_transport_forward]
  simp only [orbit72Source, Finset.map_insert, Finset.map_singleton]
  simp only [Equiv.coe_toEmbedding, Transporter_symm_none,
    Transporter_symm_zero, Transporter_symm_one, Transporter_symm_omega,
    Transporter_symm_one_two_omega]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem T_pow_two (x : Fin 10) :
    (orbit72Stabilizer ^ 2) x = orbit72Stabilizer (orbit72Stabilizer x) := by
  simp [pow_two, Equiv.Perm.mul_apply]

private theorem T_pow_three (x : Fin 10) :
    (orbit72Stabilizer ^ 3) x =
      orbit72Stabilizer (orbit72Stabilizer (orbit72Stabilizer x)) := by
  simp [pow_succ, pow_two, Equiv.Perm.mul_apply]

private theorem T_pow_four (x : Fin 10) :
    (orbit72Stabilizer ^ 4) x =
      orbit72Stabilizer (orbit72Stabilizer
        (orbit72Stabilizer (orbit72Stabilizer x))) := by
  simp [pow_succ, pow_two, Equiv.Perm.mul_apply]

attribute [local simp] T_pow_two T_pow_three T_pow_four
  T_none T_zero T_omega T_one_two_omega T_one T_two_omega
  T_one_add_omega T_two T_two_add_omega T_two_add_two_omega

private theorem Frob_point (x : F9) :
    pgammaL29Frobenius (pgl29LineEquivFin10 (some x)) =
      pgl29LineEquivFin10 (some (x ^ 3)) := by
  simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
    pgl29Relabel]

private theorem Transporter_point (x : F9) :
    orbit72Transporter (pgl29LineEquivFin10 (some x)) =
      pgl29LineEquivFin10 (some ((1 - ω)⁻¹ * (x + ω))) := by
  simp [orbit72Transporter, pgl29Relabel, pgl29Translation, pgl29Dilation,
    two_eq_neg_one, Equiv.symm_apply_apply]
  left
  ring

private theorem stabilizer_power_preserves (n : Nat) :
    Finset.map (orbit72Stabilizer ^ n).toEmbedding orbit72Source = orbit72Source := by
  induction n with
  | zero =>
      change Finset.map (Equiv.refl _).toEmbedding orbit72Source = orbit72Source
      rw [Equiv.refl_toEmbedding, Finset.map_refl]
  | succ n ih =>
      rw [pow_succ]
      simpa [Finset.map_map, ih] using congrArg
        (Finset.map (orbit72Stabilizer ^ n).toEmbedding) stabilizer_preserves_source

/-- The standard source `{∞,0,1,ω,1+2ω}` in the weight-five orbit of size 72
has the genuine transporter `g(z)=(z+ω)/(1+2ω)`. -/
theorem PGL29_weightFive_orbit72_source_certificate :
    PGL29SourceOrbitCertificate orbit72Source pgammaL29Frobenius
      orbit72Transporter := by
  refine ⟨orbit72Transporter_mem, source_transport, ?_⟩
  intro i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · refine ⟨orbit72Stabilizer ^ 0, PGL29Natural.pow_mem orbit72Stabilizer_mem 0,
      stabilizer_power_preserves 0, ?_⟩
    simp [orbit72Stabilizer, orbit72Transporter, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel, pgl29Translation,
        pgl29Dilation, omega_sq, omega_inv, omega_ne_zero, two_eq_neg_one,
        one_add_two_omega_ne_zero]
  · rcases f9_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨orbit72Stabilizer ^ 2, PGL29Natural.pow_mem orbit72Stabilizer_mem 2, stabilizer_power_preserves 2, ?_⟩
      rw [Frob_point, Transporter_point]
      simp only [zero_pow (by norm_num : 3 ≠ 0), T_pow_two]
      rw [T_zero, T_omega, inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 2, PGL29Natural.pow_mem orbit72Stabilizer_mem 2, stabilizer_power_preserves 2, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [omega_cube]
      have harg : (-ω : F9) = 2 * ω := by rw [two_eq_neg_one]; ring
      rw [harg, T_pow_two, T_two_omega, T_two_add_two_omega,
        inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 4, PGL29Natural.pow_mem orbit72Stabilizer_mem 4, stabilizer_power_preserves 4, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (2 * ω : F9) ^ 3 = ω by
        calc
          (2 * ω : F9) ^ 3 = -(ω ^ 3) := by rw [two_eq_neg_one]; ring
          _ = ω := by rw [omega_cube]; ring]
      rw [T_pow_four, T_omega, T_one_two_omega, T_one, T_none,
        inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 3, PGL29Natural.pow_mem orbit72Stabilizer_mem 3, stabilizer_power_preserves 3, ?_⟩
      rw [Frob_point, Transporter_point]
      simp only [one_pow, T_pow_three]
      rw [T_one, T_none, T_zero, inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 1, PGL29Natural.pow_mem orbit72Stabilizer_mem 1, stabilizer_power_preserves 1, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (1 + ω : F9) ^ 3 = 1 - ω by
        rw [add_pow_expChar (1 : F9) ω 3, one_pow, omega_cube]; ring]
      rw [show (1 - ω : F9) = 1 + 2 * ω by rw [two_eq_neg_one]; ring]
      simp only [pow_one]
      rw [T_one_two_omega]
      rw [show (1 + 2 * ω : F9) = 1 - ω by rw [two_eq_neg_one]; ring,
        inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 3, PGL29Natural.pow_mem orbit72Stabilizer_mem 3, stabilizer_power_preserves 3, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (1 + 2 * ω : F9) ^ 3 = 1 + ω by
        rw [add_pow_expChar (1 : F9) (2 * ω) 3, one_pow]
        rw [show (2 * ω : F9) ^ 3 = ω by
          calc
            (2 * ω : F9) ^ 3 = -(ω ^ 3) := by rw [two_eq_neg_one]; ring
            _ = ω := by rw [omega_cube]; ring]]
      rw [T_pow_three, T_one_add_omega, T_two, T_two_omega,
        inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 0, PGL29Natural.pow_mem orbit72Stabilizer_mem 0, stabilizer_power_preserves 0, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (2 : F9) ^ 3 = 2 by rw [two_eq_neg_one]; ring]
      simp only [pow_zero, Equiv.Perm.one_apply]
      rw [inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals exact two_eq_neg_one.symm
    · refine ⟨orbit72Stabilizer ^ 4, PGL29Natural.pow_mem orbit72Stabilizer_mem 4, stabilizer_power_preserves 4, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (2 + ω : F9) ^ 3 = 2 - ω by
        rw [add_pow_expChar (2 : F9) ω 3, omega_cube, two_eq_neg_one]
        ring]
      rw [show (2 - ω : F9) = 2 + 2 * ω by rw [two_eq_neg_one]; ring]
      rw [T_pow_four, T_two_add_two_omega, T_two_add_omega,
        T_one_add_omega, T_two, inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]
    · refine ⟨orbit72Stabilizer ^ 1, PGL29Natural.pow_mem orbit72Stabilizer_mem 1, stabilizer_power_preserves 1, ?_⟩
      rw [Frob_point, Transporter_point]
      rw [show (2 + 2 * ω : F9) ^ 3 = 2 + ω by
        rw [add_pow_expChar (2 : F9) (2 * ω) 3]
        rw [show (2 * ω : F9) ^ 3 = ω by
          calc
            (2 * ω : F9) ^ 3 = -(ω ^ 3) := by rw [two_eq_neg_one]; ring
            _ = ω := by rw [omega_cube]; ring]
        rw [two_eq_neg_one]
        ring]
      simp only [pow_one]
      rw [T_two_add_omega, inv_one_sub_omega]
      congr 2
      all_goals try simp only [two_eq_neg_one]
      all_goals ring_nf
      all_goals simp only [omega_sq]
      all_goals ring_nf
      all_goals try simp [three_eq_zero]
      all_goals try rw [three_eq_zero]
      all_goals try simp
      all_goals first
        | linear_combination three_eq_zero
        | linear_combination ω * three_eq_zero
        | linear_combination (ω - 1) * three_eq_zero
      all_goals simp [three_eq_zero]

end
end L10PGL29
