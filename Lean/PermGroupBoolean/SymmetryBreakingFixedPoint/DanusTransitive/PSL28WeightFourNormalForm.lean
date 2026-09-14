import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PSL28V4Orbit

/-!
# Weight-four normal form for the natural `PSL(2,8)` action

This file isolates the structural normalization of an arbitrary four-element
Boolean support.  It uses ordered three-transitivity and does not enumerate
`Fin 9` or `F8`.
-/

open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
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
end BooleanFixedPointSymmetry.DanusTransitive
