import PermGroupBoolean.Q2fpf.L10PGL29MiddleIncidence

/-!
# Identity middle-layer certificates for PGL(2,9)

The harmonic weight-four and size-180 weight-five standard sources are fixed
by Frobenius.  This module supplies their genuine point-orbit certificates,
separately from the middle-layer classification.
-/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section

local instance identityCertificatesFintypeF9 : Fintype F9 := Fintype.ofFinite _
local instance identityCertificatesFintypeF9Units : Fintype F9ˣ := Fintype.ofFinite _
local instance identityCertificatesDecidableEqF9 : DecidableEq F9 := Classical.decEq _

private theorem card_F9_middle : Fintype.card F9 = 9 := by
  have h := card_PGL29ProjectiveLine
  rw [Fintype.card_option] at h
  omega

/- The source used in the original computation writes the fourth harmonic
coordinate as `-1`; the classification writes it as `2`. -/
private noncomputable def pgl29HarmonicFourSource : Finset (Fin 10) :=
  {pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
    pgl29LineEquivFin10 (some 1), pgl29LineEquivFin10 (some (-1))}

private theorem pgl29Omega_ne_zero : pgl29Omega ≠ 0 := by
  intro h
  have hs := pgl29Omega_sq
  rw [h] at hs
  norm_num at hs

private theorem pgl29Omega_cube : pgl29Omega ^ 3 = -pgl29Omega := by
  calc
    pgl29Omega ^ 3 = pgl29Omega * pgl29Omega ^ 2 := by ring
    _ = -pgl29Omega := by rw [pgl29Omega_sq]; ring

private theorem neg_pgl29Omega_cube : (-pgl29Omega) ^ 3 = pgl29Omega := by
  rw [neg_pow, pgl29Omega_cube]
  norm_num

private theorem one_ne_zero_F9 : (1 : F9) ≠ 0 := by
  intro h
  exact zero_ne_one h.symm

private theorem one_add_pgl29Omega_ne_zero : (1 : F9) + pgl29Omega ≠ 0 := by
  intro h
  have hw : pgl29Omega = -1 := by linear_combination h
  have hs := pgl29Omega_sq
  rw [hw] at hs
  have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  have hzero : (1 : F9) = 0 := by linear_combination hthree - hs
  exact one_ne_zero_F9 hzero

private theorem one_sub_pgl29Omega_ne_zero : (1 : F9) - pgl29Omega ≠ 0 := by
  intro h
  have hw : pgl29Omega = 1 := by
    rw [sub_eq_zero] at h
    exact h.symm
  have hs := pgl29Omega_sq
  rw [hw] at hs
  have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  have hzero : (1 : F9) = 0 := by linear_combination hthree - hs
  exact one_ne_zero_F9 hzero

private theorem one_add_pgl29Omega_inv :
    ((1 : F9) + pgl29Omega)⁻¹ = pgl29Omega - 1 := by
  apply (mul_left_cancel₀ one_add_pgl29Omega_ne_zero)
  rw [mul_inv_cancel₀ one_add_pgl29Omega_ne_zero]
  ring_nf
  rw [pgl29Omega_sq]
  have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination hthree

private theorem one_sub_pgl29Omega_inv :
    ((1 : F9) - pgl29Omega)⁻¹ = -pgl29Omega - 1 := by
  apply (mul_left_cancel₀ one_sub_pgl29Omega_ne_zero)
  rw [mul_inv_cancel₀ one_sub_pgl29Omega_ne_zero]
  ring_nf
  rw [pgl29Omega_sq]
  have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  linear_combination hthree

private theorem frobeniusF9_symm : frobeniusF9.symm = frobeniusF9 := rfl

private theorem F9_pow_eight_of_ne_zero (x : F9) (hx : x ≠ 0) : x ^ 8 = 1 := by
  have h := FiniteField.pow_card x
  rw [show Fintype.card F9 = 9 from card_F9_middle] at h
  apply mul_left_cancel₀ hx
  simpa [show x ^ 9 = x * x ^ 8 by ring] using h

private theorem F9_cube_cube (x : F9) : (x ^ 3) ^ 3 = x := by
  rw [← pow_mul]
  norm_num
  rw [← card_F9_middle, FiniteField.pow_card]

private noncomputable def pgl29NegOneUnit : F9ˣ := Units.mk0 (-1) (by norm_num)

private theorem harmonic_inversion_stabilizes :
    Finset.map (pgl29Relabel pgl29Inversion).toEmbedding pgl29HarmonicFourSource =
      pgl29HarmonicFourSource := by
  ext i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgl29HarmonicFourSource, pgl29Relabel]
  · by_cases hx : x = 0
    · subst x; simp [pgl29HarmonicFourSource, pgl29Relabel]
    · simp [pgl29HarmonicFourSource, pgl29Relabel, hx]

private theorem harmonic_neg_inv_stabilizes :
    Finset.map
        (pgl29Relabel (pgl29Dilation pgl29NegOneUnit) *
          pgl29Relabel pgl29Inversion).toEmbedding pgl29HarmonicFourSource =
      pgl29HarmonicFourSource := by
  ext i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgl29HarmonicFourSource, pgl29Relabel, pgl29Dilation, pgl29NegOneUnit]
  · by_cases hx : x = 0
    · subst x; simp [pgl29HarmonicFourSource, pgl29Relabel, pgl29Dilation,
        pgl29NegOneUnit]
    · simp [pgl29HarmonicFourSource, pgl29Relabel, pgl29Dilation,
        pgl29NegOneUnit, hx, or_comm]

private theorem five_inversion_stabilizes :
    Finset.map (pgl29Relabel pgl29Inversion).toEmbedding pgl29Orbit180FiveSource =
      pgl29Orbit180FiveSource := by
  have hwInv : pgl29Omega⁻¹ = -pgl29Omega := by
    apply (mul_left_cancel₀ pgl29Omega_ne_zero)
    rw [mul_inv_cancel₀ pgl29Omega_ne_zero]
    rw [mul_neg, ← pow_two, pgl29Omega_sq]
    ring
  ext i
  let z := pgl29LineEquivFin10.symm i
  have hi : pgl29LineEquivFin10 z = i := by simp [z]
  rw [← hi]
  rcases z with _ | x
  · simp [pgl29Orbit180FiveSource, pgl29Relabel]
  · by_cases hx : x = 0
    · subst x; simp [pgl29Orbit180FiveSource, pgl29Relabel]
    · simp [pgl29Orbit180FiveSource, pgl29Relabel, hx, pgl29Omega_ne_zero, hwInv,
        or_left_comm, or_comm]

private noncomputable def pgl29MobiusOmega (a : F9) : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Translation (-a)) *
    pgl29Relabel (pgl29Dilation pgl29NegOneUnit) *
    pgl29Relabel pgl29Inversion * pgl29Relabel (pgl29Translation (-a))

private theorem pgl29MobiusOmega_mem (a : F9) : pgl29MobiusOmega a ∈ PGL29Natural := by
  exact PGL29Natural.mul_mem
    (PGL29Natural.mul_mem
      (PGL29Natural.mul_mem (PGL29Natural_translation_mem (-a))
        (PGL29Natural_dilation_mem pgl29NegOneUnit))
      PGL29Natural_inversion_mem)
    (PGL29Natural_translation_mem (-a))

private theorem pgl29MobiusOmega_stabilizes (a : F9) (ha : a ^ 2 = -1) :
    Finset.map (pgl29MobiusOmega a).toEmbedding pgl29Orbit180FiveSource =
      pgl29Orbit180FiveSource := by
  have haEq : a = pgl29Omega ∨ a = -pgl29Omega := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    simpa [pow_two] using ha.trans pgl29Omega_sq.symm
  rcases haEq with rfl | rfl
  · have hwInv : pgl29Omega⁻¹ = -pgl29Omega := by
      apply (mul_left_cancel₀ pgl29Omega_ne_zero)
      rw [mul_inv_cancel₀ pgl29Omega_ne_zero, mul_neg, ← pow_two, pgl29Omega_sq]
      ring
    have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    have hnone : pgl29MobiusOmega pgl29Omega (pgl29LineEquivFin10 none) =
        pgl29LineEquivFin10 (some (-pgl29Omega)) := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    have hzero : pgl29MobiusOmega pgl29Omega (pgl29LineEquivFin10 (some 0)) =
        pgl29LineEquivFin10 (some pgl29Omega) := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
      linear_combination -pgl29Omega * hthree
    have hone : pgl29MobiusOmega pgl29Omega (pgl29LineEquivFin10 (some 1)) =
        pgl29LineEquivFin10 (some 1) := by
      have hne : (1 : F9) + -pgl29Omega ≠ 0 := by
        simpa [sub_eq_add_neg] using one_sub_pgl29Omega_ne_zero
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_add_pgl29Omega_inv,
        one_sub_pgl29Omega_inv, hne]
      rw [show (1 : F9) + -pgl29Omega = 1 - pgl29Omega by ring,
        one_sub_pgl29Omega_inv]
      ring
    have homega : pgl29MobiusOmega pgl29Omega
        (pgl29LineEquivFin10 (some pgl29Omega)) = pgl29LineEquivFin10 none := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    have hneg : pgl29MobiusOmega pgl29Omega
        (pgl29LineEquivFin10 (some (-pgl29Omega))) =
          pgl29LineEquivFin10 (some 0) := by
      have hsum : -pgl29Omega + -pgl29Omega = pgl29Omega := by
        linear_combination -pgl29Omega * hthree
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv, hsum,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    simp only [pgl29Orbit180FiveSource, Finset.map_insert, Finset.map_singleton,
      hnone, hzero, hone, homega, hneg]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    aesop
  · have hwInv : pgl29Omega⁻¹ = -pgl29Omega := by
      apply (mul_left_cancel₀ pgl29Omega_ne_zero)
      rw [mul_inv_cancel₀ pgl29Omega_ne_zero, mul_neg, ← pow_two, pgl29Omega_sq]
      ring
    have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
    have hnone : pgl29MobiusOmega (-pgl29Omega) (pgl29LineEquivFin10 none) =
        pgl29LineEquivFin10 (some pgl29Omega) := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    have hzero : pgl29MobiusOmega (-pgl29Omega) (pgl29LineEquivFin10 (some 0)) =
        pgl29LineEquivFin10 (some (-pgl29Omega)) := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
      linear_combination pgl29Omega * hthree
    have hone : pgl29MobiusOmega (-pgl29Omega) (pgl29LineEquivFin10 (some 1)) =
        pgl29LineEquivFin10 (some 1) := by
      have hne : (1 : F9) + pgl29Omega ≠ 0 := one_add_pgl29Omega_ne_zero
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_sub_pgl29Omega_ne_zero, one_sub_pgl29Omega_inv,
        one_add_pgl29Omega_inv, hne]

    have homega : pgl29MobiusOmega (-pgl29Omega)
        (pgl29LineEquivFin10 (some pgl29Omega)) =
          pgl29LineEquivFin10 (some 0) := by
      have hsum : pgl29Omega + pgl29Omega = -pgl29Omega := by
        linear_combination pgl29Omega * hthree
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv, hsum,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    have hneg : pgl29MobiusOmega (-pgl29Omega)
        (pgl29LineEquivFin10 (some (-pgl29Omega))) = pgl29LineEquivFin10 none := by
      simp [pgl29MobiusOmega, pgl29Relabel, pgl29Translation, pgl29Dilation,
        pgl29NegOneUnit, pgl29Inversion_some,
        pgl29Omega_ne_zero, pgl29Omega_sq, hwInv,
        one_add_pgl29Omega_ne_zero, one_sub_pgl29Omega_ne_zero,
        one_add_pgl29Omega_inv, one_sub_pgl29Omega_inv]
    simp only [pgl29Orbit180FiveSource, Finset.map_insert, Finset.map_singleton,
      hnone, hzero, hone, homega, hneg]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    aesop

private theorem pgl29MobiusOmega_moves (a x : F9) (ha : a ^ 2 = -1)
    (hxa : x - a ≠ 0) :
    pgl29MobiusOmega a (pgl29LineEquivFin10 (some x)) =
      pgl29LineEquivFin10 (some (-((x - a)⁻¹) - a)) := by
  simp only [pgl29MobiusOmega, Equiv.Perm.mul_apply, pgl29Relabel,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  change pgl29LineEquivFin10
      (pgl29Translation (-a)
        (pgl29Dilation pgl29NegOneUnit
          (pgl29Inversion (pgl29Translation (-a) (some x))))) = _
  change pgl29LineEquivFin10
      (pgl29Translation (-a)
        (pgl29Dilation pgl29NegOneUnit
          (pgl29Inversion (some (x + (-a)))))) = _
  rw [show x + (-a) = x - a by ring]
  rw [pgl29Inversion_some _ hxa]
  simp only [pgl29Dilation, Equiv.optionCongr_apply, Option.map_some,
    Equiv.coe_fn_mk, pgl29NegOneUnit, pgl29Translation]
  simp only [Units.val_mk0]
  change pgl29LineEquivFin10 (some ((Equiv.addRight (-a))
      ((-1 : F9) * (x - a)⁻¹))) = _
  rw [show (Equiv.addRight (-a)) ((-1 : F9) * (x - a)⁻¹) =
      (-1 : F9) * (x - a)⁻¹ + (-a) by rfl]
  congr 2
  ring

private theorem pgl29HarmonicFourSource_frobenius_orbit_certificate_raw :
    PGL29SourceOrbitCertificate pgl29HarmonicFourSource pgammaL29Frobenius 1 := by
  refine ⟨PGL29Natural.one_mem, ?_, ?_⟩
  · ext i
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, inv_one, Equiv.Perm.one_apply]
    let z := pgl29LineEquivFin10.symm i
    have hi : pgl29LineEquivFin10 z = i := by simp [z]
    rw [← hi]
    rcases z with _ | x
    · simp [pgl29HarmonicFourSource, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel]
    · simp [pgl29HarmonicFourSource, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inl rfl
        · right; left
          have hc := congrArg (fun y : F9 => y ^ 3) h
          simpa [F9_cube_cube] using hc
        · right; right
          have hc := congrArg (fun y : F9 => y ^ 3) h
          norm_num at hc
          simpa [F9_cube_cube] using hc
      · rintro (rfl | rfl | rfl) <;> norm_num
  · intro i
    let z := pgl29LineEquivFin10.symm i
    have hi : pgl29LineEquivFin10 z = i := by simp [z]
    rw [← hi]
    rcases z with _ | x
    · exact ⟨1, PGL29Natural.one_mem, by
        change Finset.map (Equiv.refl (Fin 10)).toEmbedding pgl29HarmonicFourSource = _
        rw [Equiv.refl_toEmbedding, Finset.map_refl], by
        simp only [Equiv.Perm.one_apply]
        simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel]⟩
    · by_cases hx : x = 0
      · subst x
        exact ⟨1, PGL29Natural.one_mem, by
          change Finset.map (Equiv.refl (Fin 10)).toEmbedding pgl29HarmonicFourSource = _
          rw [Equiv.refl_toEmbedding, Finset.map_refl], by
          simp only [Equiv.Perm.one_apply]
          simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
            pgl29Relabel]⟩
      · have hx8 := F9_pow_eight_of_ne_zero x hx
        have hx4 : (x ^ 4) ^ 2 = 1 := by simpa [← pow_mul] using hx8
        rcases (sq_eq_one_iff).mp hx4 with h4 | h4
        · refine ⟨pgl29Relabel pgl29Inversion, PGL29Natural_inversion_mem,
            harmonic_inversion_stabilizes, ?_⟩
          simp only [Equiv.Perm.one_apply]
          rw [show pgammaL29Frobenius (pgl29LineEquivFin10 (some x)) =
              pgl29LineEquivFin10 (some (x ^ 3)) by
            simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
              pgl29Relabel]]
          simp only [pgl29Relabel, Equiv.trans_apply, Equiv.symm_apply_apply]
          change pgl29LineEquivFin10 (pgl29Inversion (some (x ^ 3))) =
            pgl29LineEquivFin10 (some x)
          rw [pgl29Inversion_some _ (pow_ne_zero 3 hx)]
          congr 2
          apply (mul_left_cancel₀ hx)
          field_simp
          simpa [← pow_succ] using h4.symm
        · refine ⟨pgl29Relabel (pgl29Dilation pgl29NegOneUnit) *
              pgl29Relabel pgl29Inversion,
            PGL29Natural.mul_mem (PGL29Natural_dilation_mem _) PGL29Natural_inversion_mem,
            harmonic_neg_inv_stabilizes, ?_⟩
          simp only [Equiv.Perm.one_apply]
          rw [show pgammaL29Frobenius (pgl29LineEquivFin10 (some x)) =
              pgl29LineEquivFin10 (some (x ^ 3)) by
            simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
              pgl29Relabel]]
          simp only [Equiv.Perm.mul_apply, pgl29Relabel, Equiv.trans_apply,
            Equiv.symm_apply_apply]
          change pgl29LineEquivFin10
              (pgl29Dilation pgl29NegOneUnit (pgl29Inversion (some (x ^ 3)))) =
            pgl29LineEquivFin10 (some x)
          rw [pgl29Inversion_some _ (pow_ne_zero 3 hx)]
          simp only [pgl29Dilation, Equiv.optionCongr_apply, Option.map_some,
            Equiv.coe_fn_mk]
          change pgl29LineEquivFin10 (some ((-1 : F9) * (x ^ 3)⁻¹)) = _
          rw [neg_one_mul]
          congr 2
          apply (mul_left_cancel₀ hx)
          field_simp
          simpa [← pow_succ] using h4.symm

/-- Harmonic weight four, with the identity transporter, on the standard source
used by the classification module. -/
theorem PGL29HarmonicFour_frobenius_orbit_certificate :
    PGL29SourceOrbitCertificate PGL29HarmonicFour pgammaL29Frobenius 1 := by
  have hsource : PGL29HarmonicFour = pgl29HarmonicFourSource := by
    have htwo : (2 : F9) = -1 := by
      have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
      linear_combination hthree
    simp [PGL29HarmonicFour, pgl29HarmonicFourSource, htwo]
  rw [hsource]
  exact pgl29HarmonicFourSource_frobenius_orbit_certificate_raw

/-- The size-180 weight-five standard source, with the identity transporter. -/
theorem pgl29Orbit180FiveSource_frobenius_orbit_certificate :
    PGL29SourceOrbitCertificate pgl29Orbit180FiveSource pgammaL29Frobenius 1 := by
  refine ⟨PGL29Natural.one_mem, ?_, ?_⟩
  have pow_three_injective_F9 : Function.Injective (fun x : F9 => x ^ 3) := by
    intro x y h
    have h9 : x ^ 9 = y ^ 9 := by
      rw [show x ^ 9 = (x ^ 3) ^ 3 by ring,
        show y ^ 9 = (y ^ 3) ^ 3 by ring]
      exact congrArg (fun z => z ^ 3) h
    have hx9 : x ^ 9 = x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [show x ^ 9 = x * x ^ 8 by ring, F9_pow_eight_of_ne_zero x hx, mul_one]
    have hy9 : y ^ 9 = y := by
      by_cases hy : y = 0
      · simp [hy]
      · rw [show y ^ 9 = y * y ^ 8 by ring, F9_pow_eight_of_ne_zero y hy, mul_one]
    simpa [hx9, hy9] using h9
  · ext i
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, inv_one, Equiv.Perm.one_apply]
    let z := pgl29LineEquivFin10.symm i
    have hi : pgl29LineEquivFin10 z = i := by simp [z]
    rw [← hi]
    rcases z with _ | x
    · simp [pgl29Orbit180FiveSource, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, frobeniusF9_symm, pgl29Relabel]
    · simp [pgl29Orbit180FiveSource, pgammaL29Frobenius,
        pgammaL29FrobeniusLine, frobeniusF9, pgl29Relabel]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (pow_three_injective_F9 (by simpa using h)))
        · exact Or.inr (Or.inr (Or.inr
            (pow_three_injective_F9 (h.trans neg_pgl29Omega_cube.symm))))
        · exact Or.inr (Or.inr (Or.inl
            (pow_three_injective_F9 (h.trans pgl29Omega_cube.symm))))
      · rintro (rfl | rfl | rfl | rfl) <;>
          simp [pgl29Omega_cube, neg_pgl29Omega_cube]
  · intro i
    let z := pgl29LineEquivFin10.symm i
    have hi : pgl29LineEquivFin10 z = i := by simp [z]
    rw [← hi]
    rcases z with _ | x
    · exact ⟨1, PGL29Natural.one_mem, by
        change Finset.map (Equiv.refl (Fin 10)).toEmbedding pgl29Orbit180FiveSource = _
        rw [Equiv.refl_toEmbedding, Finset.map_refl], by
        simp only [Equiv.Perm.one_apply]
        simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel]⟩
    · by_cases hx : x = 0
      · subst x
        exact ⟨1, PGL29Natural.one_mem, by
          change Finset.map (Equiv.refl (Fin 10)).toEmbedding pgl29Orbit180FiveSource = _
          rw [Equiv.refl_toEmbedding, Finset.map_refl], by
          simp only [Equiv.Perm.one_apply]
          simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
            pgl29Relabel]⟩
      · have hx8 := F9_pow_eight_of_ne_zero x hx
        have hx4 : (x ^ 4) ^ 2 = 1 := by simpa [← pow_mul] using hx8
        rcases (sq_eq_one_iff).mp hx4 with h4 | h4
        · refine ⟨pgl29Relabel pgl29Inversion, PGL29Natural_inversion_mem,
            five_inversion_stabilizes, ?_⟩
          simp only [Equiv.Perm.one_apply]
          rw [show pgammaL29Frobenius (pgl29LineEquivFin10 (some x)) =
              pgl29LineEquivFin10 (some (x ^ 3)) by
            simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
              pgl29Relabel]]
          simp only [pgl29Relabel, Equiv.trans_apply, Equiv.symm_apply_apply]
          change pgl29LineEquivFin10 (pgl29Inversion (some (x ^ 3))) =
            pgl29LineEquivFin10 (some x)
          rw [pgl29Inversion_some _ (pow_ne_zero 3 hx)]
          congr 2
          apply (mul_left_cancel₀ hx)
          field_simp
          simpa [← pow_succ] using h4.symm
        · let a : F9 := x ^ 3 - x
          have ha : a ^ 2 = -1 := by
            dsimp [a]
            have h6 : x ^ 6 = -(x ^ 2) := by
              calc x ^ 6 = x ^ 2 * x ^ 4 := by ring
                _ = -(x ^ 2) := by rw [h4]; ring
            have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
            have htwo : (2 : F9) = -1 := by linear_combination hthree
            rw [show (x ^ 3 - x) ^ 2 = x ^ 6 - 2 * x ^ 4 + x ^ 2 by ring,
              htwo, h6, h4]
            ring
          have hxa : x ^ 3 - a ≠ 0 := by
            dsimp [a]
            simpa using hx
          refine ⟨pgl29MobiusOmega a, pgl29MobiusOmega_mem a,
            pgl29MobiusOmega_stabilizes a ha, ?_⟩
          rw [show pgammaL29Frobenius (pgl29LineEquivFin10 (some x)) =
              pgl29LineEquivFin10 (some (x ^ 3)) by
            simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, frobeniusF9,
              pgl29Relabel]]
          rw [pgl29MobiusOmega_moves a (x ^ 3) ha hxa]
          simp only [Equiv.Perm.one_apply]
          apply congrArg pgl29LineEquivFin10
          apply congrArg some
          dsimp [a]
          have hthree : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
          have htwo : (2 : F9) = -1 := by linear_combination hthree
          have hx4poly : x ^ 2 * x ^ 2 = -1 := by
            calc
              x ^ 2 * x ^ 2 = x ^ 4 := by ring
              _ = -1 := h4
          field_simp
          ring_nf
          rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, hx4poly]
          ring

end
end L10PGL29
