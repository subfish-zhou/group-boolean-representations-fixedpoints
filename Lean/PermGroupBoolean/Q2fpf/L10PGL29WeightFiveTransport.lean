import PermGroupBoolean.Q2fpf.L10PGL29WeightFourSixIncidence
import PermGroupBoolean.Q2fpf.L10PGL29WeightFiveOrbit72Certificate

/-!
# Transport of the PGL(2,9) weight-five Frobenius certificates

A normal-form map is retained as an actual projectivity.  Conjugating the
standard certificate by that map therefore gives one common projectivity on
an arbitrary source; no orbit-size hypothesis remains in the final theorem.
-/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section
open BoolSeq

/-- Frobenius is its own inverse on the ten-point projective line. -/
theorem pgammaL29Frobenius_inv_eq_self :
    pgammaL29Frobenius⁻¹ = pgammaL29Frobenius := by
  have hsq : pgammaL29Frobenius * pgammaL29Frobenius = 1 := by
    have h := pow_orderOf_eq_one pgammaL29Frobenius
    rw [pgammaL29Frobenius_order] at h
    simpa [pow_two] using h
  calc
    pgammaL29Frobenius⁻¹ = pgammaL29Frobenius⁻¹ * 1 := by simp
    _ = pgammaL29Frobenius⁻¹ *
        (pgammaL29Frobenius * pgammaL29Frobenius) := by rw [hsq]
    _ = pgammaL29Frobenius := by simp

/-- Frobenius specialization of `transport_normalForm`, written in the
conjugation orientation `F q F⁻¹` dictated by the right action. -/
theorem PGL29SourceOrbitCertificate.transport_frobenius_normalForm
    {s standard : Finset (Fin 10)} {g₀ : Equiv.Perm (Fin 10)}
    (nf : PGL29MiddleNormalForm s standard)
    (h : PGL29SourceOrbitCertificate standard pgammaL29Frobenius g₀) :
    PGL29SourceOrbitCertificate s pgammaL29Frobenius
      (nf.transporter⁻¹ * g₀ *
        (pgammaL29Frobenius * nf.transporter * pgammaL29Frobenius⁻¹)) := by
  simpa only [pgammaL29Frobenius_inv_eq_self] using
    h.transport_normalForm pgammaL29Frobenius_mem_PGL29Natural_normalizer nf

private theorem pgl29Orbit72_source_eq :
    ({pgl29LineEquivFin10 none,
      pgl29LineEquivFin10 (some 0),
      pgl29LineEquivFin10 (some 1),
      pgl29LineEquivFin10 (some pgl29Omega),
      pgl29LineEquivFin10 (some (1 + 2 * pgl29Omega))} : Finset (Fin 10)) =
      pgl29Orbit72FiveSource := by
  have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  have htwo : (2 : F9) = -1 := by linear_combination hc
  rw [show (1 + 2 * pgl29Omega : F9) = 1 - pgl29Omega by rw [htwo]; ring]
  rfl

/-- Every weight-five Boolean source for the natural `PGL(2,9)` action has a
single fractional-linear transporter which simultaneously transports the
source row and every row fixed by its PGL stabilizer under field Frobenius. -/
theorem PGL29Natural_frobenius_weightFive_same_g_incidence
    (x : BoolSeq 10) (hx : x.lambda.card = 5) :
    ∃ g : Equiv.Perm (Fin 10),
      g ∈ PGL29Natural ∧ x.rightAct pgammaL29Frobenius = x.rightAct g ∧
        ∀ y : BoolSeq 10,
          (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
            x.rightAct τ = x → y.rightAct τ = y) →
          y.rightAct pgammaL29Frobenius = y.rightAct g := by
  rcases PGL29Natural_card_five_normalForm x.lambda hx with h180 | h72
  · obtain ⟨nf⟩ := h180
    let g := nf.transporter⁻¹ * 1 *
      (pgammaL29Frobenius * nf.transporter * pgammaL29Frobenius⁻¹)
    have hc := PGL29SourceOrbitCertificate.transport_frobenius_normalForm nf
      pgl29Orbit180FiveSource_frobenius_orbit_certificate
    have hi := PGL29Natural_same_g_incidence_of_orbit_certificate
      x pgammaL29Frobenius g hc
    exact ⟨g, hi⟩
  · obtain ⟨nf⟩ := h72
    have hstd : PGL29SourceOrbitCertificate pgl29Orbit72FiveSource
        pgammaL29Frobenius
        (pgl29Relabel (pgl29Dilation (Units.mk0 (1 + 2 * pgl29Omega)
          (by
            intro hz
            have hw : pgl29Omega = 1 := by
              have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
              have htwo : (2 : F9) = -1 := by linear_combination hc
              rw [htwo] at hz
              exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)).symm
            have hs := pgl29Omega_sq
            rw [hw] at hs
            have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
            have : (1 : F9) = 0 := by linear_combination hc - hs
            exact zero_ne_one this.symm))⁻¹) *
          pgl29Relabel (pgl29Translation pgl29Omega)) := by
      rw [← pgl29Orbit72_source_eq]
      exact PGL29_weightFive_orbit72_source_certificate
    let g₀ := pgl29Relabel (pgl29Dilation (Units.mk0 (1 + 2 * pgl29Omega)
          (by
            intro hz
            have hc : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
            have htwo : (2 : F9) = -1 := by linear_combination hc
            rw [htwo] at hz
            have hw : pgl29Omega = 1 :=
              (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)).symm
            have hs := pgl29Omega_sq
            rw [hw] at hs
            have : (1 : F9) = 0 := by linear_combination hc - hs
            exact zero_ne_one this.symm))⁻¹) *
          pgl29Relabel (pgl29Translation pgl29Omega)
    let g := nf.transporter⁻¹ * g₀ *
      (pgammaL29Frobenius * nf.transporter * pgammaL29Frobenius⁻¹)
    have hc := hstd.transport_frobenius_normalForm nf
    have hi := PGL29Natural_same_g_incidence_of_orbit_certificate
      x pgammaL29Frobenius g hc
    exact ⟨g, hi⟩

end
end L10PGL29
