import PermGroupBoolean.Q2fpf.L10PGL29IdentityMiddleCertificates
import PermGroupBoolean.Q2fpf.L10PGL29WeightFourGenericCertificate
import PermGroupBoolean.Q2fpf.L10PGL29FrobeniusNormalizer

/-!
# Unconditional weight-four and weight-six incidence for PGL(2,9)

Orbit certificates are transported back from the two weight-four normal forms.
The conjugated transporter is important: a normal-form map need not commute with
field Frobenius.
-/

open PermGroupBoolean
namespace PermGroupBoolean.Q2fpf.L10PGL29
noncomputable section
open BoolSeq

/-- Transport a source-orbit certificate backwards along an actual normal-form
transporter.  If `q` sends `s` to `standard`, the new same-source transporter is
`q⁻¹ g₀ (σ⁻¹ q σ)`.  The last factor is in `PGL(2,9)` because `σ` normalizes it.
The point-orbit witness is transported by the same conjugation. -/
theorem PGL29SourceOrbitCertificate.transport_normalForm
    {s standard : Finset (Fin 10)} {σ g₀ : Equiv.Perm (Fin 10)}
    (hσ : σ ∈ PGL29Natural.normalizer)
    (nf : PGL29MiddleNormalForm s standard)
    (h : PGL29SourceOrbitCertificate standard σ g₀) :
    PGL29SourceOrbitCertificate s σ
      (nf.transporter⁻¹ * g₀ * (σ⁻¹ * nf.transporter * σ)) := by
  let q := nf.transporter
  let r := σ⁻¹ * q * σ
  let g := q⁻¹ * g₀ * r
  have hq : q ∈ PGL29Natural := nf.transporter_mem
  have hr : r ∈ PGL29Natural := by
    have hσinv : σ⁻¹ ∈ PGL29Natural.normalizer :=
      PGL29Natural.normalizer.inv_mem hσ
    rw [Subgroup.mem_normalizer_iff] at hσinv
    simpa [r] using (hσinv q).mp hq
  have hs : Finset.map (q⁻¹).toEmbedding standard = s := by
    rw [← nf.image_eq]
    ext z
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    change q⁻¹ (q z) ∈ s ↔ z ∈ s
    simp
  have map_mul (a b : Equiv.Perm (Fin 10)) (u : Finset (Fin 10)) :
      Finset.map (a * b).toEmbedding u =
        Finset.map a.toEmbedding (Finset.map b.toEmbedding u) := by
    rw [Finset.map_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp [g]
    exact PGL29Natural.mul_mem
      (PGL29Natural.mul_mem (PGL29Natural.inv_mem hq) h.transporter_mem) hr
  · change Finset.map (σ⁻¹).toEmbedding s = Finset.map (g⁻¹).toEmbedding s
    calc
      Finset.map (σ⁻¹).toEmbedding s =
          Finset.map (σ⁻¹).toEmbedding
            (Finset.map (q⁻¹).toEmbedding standard) := by rw [hs]
      _ = Finset.map (σ⁻¹ * q⁻¹).toEmbedding standard := by
        rw [map_mul]
      _ = Finset.map (r⁻¹ * σ⁻¹).toEmbedding standard := by
        congr 2
        dsimp [r]
        group
      _ = Finset.map (r⁻¹).toEmbedding
          (Finset.map (σ⁻¹).toEmbedding standard) := by rw [map_mul]
      _ = Finset.map (r⁻¹).toEmbedding
          (Finset.map (g₀⁻¹).toEmbedding standard) := by
        have hsource : Finset.map (σ⁻¹).toEmbedding standard =
            Finset.map (g₀⁻¹).toEmbedding standard := h.source_transport
        rw [hsource]
      _ = Finset.map (r⁻¹ * g₀⁻¹).toEmbedding standard := by rw [map_mul]
      _ = Finset.map (g⁻¹ * q⁻¹).toEmbedding standard := by
        congr 2
        dsimp [g]
        group
      _ = Finset.map (g⁻¹).toEmbedding
          (Finset.map (q⁻¹).toEmbedding standard) := by rw [map_mul]
      _ = Finset.map (g⁻¹).toEmbedding s := by rw [hs]
  · intro i
    obtain ⟨τ₀, hτ₀, hτ₀std, hmove⟩ := h.point_orbit (r i)
    let τ := q⁻¹ * τ₀ * q
    refine ⟨τ, ?_, ?_, ?_⟩
    · dsimp [τ]
      exact PGL29Natural.mul_mem
        (PGL29Natural.mul_mem (PGL29Natural.inv_mem hq) hτ₀) hq
    · calc
        Finset.map τ.toEmbedding s =
            Finset.map τ.toEmbedding
              (Finset.map (q⁻¹).toEmbedding standard) := by rw [hs]
        _ = Finset.map (τ * q⁻¹).toEmbedding standard :=
          (map_mul τ q⁻¹ standard).symm
        _ = Finset.map (q⁻¹ * τ₀).toEmbedding standard := by
          congr 2
          dsimp [τ]
          group
        _ = Finset.map (q⁻¹).toEmbedding
              (Finset.map τ₀.toEmbedding standard) := map_mul q⁻¹ τ₀ standard
        _ = Finset.map (q⁻¹).toEmbedding standard := by rw [hτ₀std]
        _ = s := hs
    · change q⁻¹ (τ₀ (q (σ i))) = q⁻¹ (g₀ (r i))
      have hcomm : q * σ = σ * r := by
        dsimp [r]
        group
      rw [show q (σ i) = σ (r i) by
        simpa only [Equiv.Perm.mul_apply] using
          congrArg (fun p : Equiv.Perm (Fin 10) => p i) hcomm]
      rw [hmove]

/-- Every weight-four source has a transported Frobenius orbit certificate. -/
theorem PGL29Natural_frobenius_weightFour_orbit_certificate
    (x : BoolSeq 10) (hweight : x.lambda.card = 4) :
    ∃ g : Equiv.Perm (Fin 10),
      PGL29SourceOrbitCertificate x.lambda pgammaL29Frobenius g := by
  rcases PGL29Natural_card_four_normalForm x.lambda hweight with hnf | hnf
  · obtain ⟨nf⟩ := hnf
    let hc := PGL29HarmonicFour_frobenius_orbit_certificate.transport_normalForm
      pgammaL29Frobenius_mem_PGL29Natural_normalizer nf
    exact ⟨_, hc⟩
  · obtain ⟨nf⟩ := hnf
    let hc := PGL29_weightFour_generic_source_orbit_certificate.transport_normalForm
      pgammaL29Frobenius_mem_PGL29Natural_normalizer nf
    exact ⟨_, hc⟩

/-- Unconditional same-`g` Frobenius incidence on source weight four. -/
theorem PGL29Natural_frobenius_weightFour_same_g_incidence
    (x : BoolSeq 10) (hweight : x.lambda.card = 4) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct pgammaL29Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL29Frobenius = y.rightAct g := by
  obtain ⟨g, hg⟩ := PGL29Natural_frobenius_weightFour_orbit_certificate x hweight
  exact ⟨g, PGL29Natural_same_g_incidence_of_orbit_certificate x
    pgammaL29Frobenius g hg⟩

/-- Unconditional same-`g` Frobenius incidence on source weight six, obtained by
complementing the source before applying the weight-four classification. -/
theorem PGL29Natural_frobenius_weightSix_same_g_incidence
    (x : BoolSeq 10) (hweight : x.lambda.card = 6) :
    ∃ g : Equiv.Perm (Fin 10), g ∈ PGL29Natural ∧
      x.rightAct pgammaL29Frobenius = x.rightAct g ∧
      ∀ y : BoolSeq 10,
        (∀ τ : Equiv.Perm (Fin 10), τ ∈ PGL29Natural →
          x.rightAct τ = x → y.rightAct τ = y) →
        y.rightAct pgammaL29Frobenius = y.rightAct g := by
  have hc : x.lambdaᶜ.card = 4 := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  let xc : BoolSeq 10 := fun i => !x i
  have hlambda : xc.lambda = x.lambdaᶜ := by
    ext i
    simp [xc, BoolSeq.mem_lambda]
  obtain ⟨g, hg⟩ := PGL29Natural_frobenius_weightFour_orbit_certificate
    xc (by rw [hlambda]; exact hc)
  rw [hlambda] at hg
  have hg' := hg.compl
  have hcc : x.lambdaᶜᶜ = x.lambda := by ext i; simp
  rw [hcc] at hg'
  exact ⟨g, PGL29Natural_same_g_incidence_of_orbit_certificate x
    pgammaL29Frobenius g hg'⟩

end
end L10PGL29
