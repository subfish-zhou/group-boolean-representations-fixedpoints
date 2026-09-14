import PermGroupBoolean.Q2fpf.L10PGL29EndCl
import PermGroupBoolean.Q2fpf.L10PGL29AllWeights

open PermGroupBoolean
open scoped Matrix

namespace PermGroupBoolean.Q2fpf

namespace L10PGL29EndCl

noncomputable section
open BoolSeq

local instance : DecidableEq F9 := Classical.decEq _

private noncomputable def gl2 (a b c d : F9) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) F9 :=
  Matrix.GeneralLinearGroup.mk'' !![a, b; c, d] <|
    isUnit_iff_ne_zero.mpr <| by
      simpa [Matrix.det_fin_two] using hdet

private noncomputable def Tgl (a : F9) : GL (Fin 2) F9 :=
  gl2 1 a 0 1 (by simpa using (one_ne_zero : (1 : F9) ≠ 0))

private noncomputable def Dgl (u : F9ˣ) : GL (Fin 2) F9 :=
  gl2 (u : F9) 0 0 1 (by simpa using u.ne_zero)

private noncomputable def Jgl : GL (Fin 2) F9 :=
  gl2 0 1 1 0 (by
    have h : (0 * (0 : F9) - (1 : F9) * 1) = (-1 : F9) := by ring
    have h10 : (1 : F9) ≠ (0 : F9) := (zero_ne_one (α := F9)).symm
    rw [h]
    exact neg_ne_zero.mpr h10)

private theorem pglActionHomP1_Tgl (a : F9) :
    pglActionHomP1 (Tgl a) = L10PGL29.pgl29Translation a := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [Tgl, gl2, L10PGL29.pgl29Translation] using
        (OnePoint.smul_infty_eq_ite (g := Tgl a))
  | some z =>
      rw [pglActionHomP1_apply]
      simpa [Tgl, gl2, L10PGL29.pgl29Translation] using
        (OnePoint.smul_some_eq_ite (g := Tgl a) (k := z))

private theorem pglActionHomP1_Dgl (u : F9ˣ) :
    pglActionHomP1 (Dgl u) = L10PGL29.pgl29Dilation u := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [Dgl, gl2, L10PGL29.pgl29Dilation] using
        (OnePoint.smul_infty_eq_ite (g := Dgl u))
  | some z =>
      rw [pglActionHomP1_apply]
      simpa [Dgl, gl2, L10PGL29.pgl29Dilation] using
        (OnePoint.smul_some_eq_ite (g := Dgl u) (k := z))

private theorem pglActionHomP1_Jgl :
    pglActionHomP1 Jgl = L10PGL29.pgl29Inversion := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [Jgl, gl2] using (OnePoint.smul_infty_eq_ite (g := Jgl))
  | some z =>
      by_cases hz : z = 0
      · subst z
        rw [pglActionHomP1_apply]
        have hsmul : Jgl • ((0 : F9) : P1) = (none : P1) := by
          simpa [Jgl, gl2] using
            (OnePoint.smul_some_eq_ite (g := Jgl) (k := (0 : F9)))
        have hInv : L10PGL29.pgl29Inversion ((0 : F9) : P1) = (none : P1) := by
          change L10PGL29.pgl29Inversion (some (0 : F9)) = (none : P1)
          simpa using L10PGL29.pgl29Inversion_zero
        calc
          Jgl • ((0 : F9) : P1) = (none : P1) := hsmul
          _ = L10PGL29.pgl29Inversion ((0 : F9) : P1) := hInv.symm
      · rw [pglActionHomP1_apply]
        have hsmul : Jgl • ((z : F9) : P1) = (some z⁻¹ : P1) := by
          simpa [Jgl, gl2, hz] using
            (OnePoint.smul_some_eq_ite (g := Jgl) (k := z))
        have hInv : L10PGL29.pgl29Inversion ((z : F9) : P1) = (some z⁻¹ : P1) := by
          change L10PGL29.pgl29Inversion (some z) = (some z⁻¹ : P1)
          simpa using L10PGL29.pgl29Inversion_some_of_ne_zero z hz
        calc
          Jgl • ((z : F9) : P1) = (some z⁻¹ : P1) := hsmul
          _ = L10PGL29.pgl29Inversion ((z : F9) : P1) := hInv.symm

private theorem pglActionHom_Tgl (a : F9) :
    pglActionHom (Tgl a) = L10PGL29.pgl29Relabel (L10PGL29.pgl29Translation a) := by
  apply Equiv.ext
  intro i
  exact fin10EquivP1.injective <| by
    rw [fin10EquivP1_pglActionHom_apply, pglActionHomP1_Tgl]
    let x0 : P1 := (L10PGL29.pgl29Translation a) (fin10EquivP1 i)
    change x0 = fin10EquivP1 (fin10EquivP1.symm x0)
    simpa [x0] using (fin10EquivP1.apply_symm_apply x0).symm

private theorem pglActionHom_Dgl (u : F9ˣ) :
    pglActionHom (Dgl u) = L10PGL29.pgl29Relabel (L10PGL29.pgl29Dilation u) := by
  apply Equiv.ext
  intro i
  exact fin10EquivP1.injective <| by
    rw [fin10EquivP1_pglActionHom_apply, pglActionHomP1_Dgl]
    let x0 : P1 := (L10PGL29.pgl29Dilation u) (fin10EquivP1 i)
    change x0 = fin10EquivP1 (fin10EquivP1.symm x0)
    simpa [x0] using (fin10EquivP1.apply_symm_apply x0).symm

private theorem pglActionHom_Jgl :
    pglActionHom Jgl = L10PGL29.pgl29Relabel L10PGL29.pgl29Inversion := by
  apply Equiv.ext
  intro i
  exact fin10EquivP1.injective <| by
    rw [fin10EquivP1_pglActionHom_apply, pglActionHomP1_Jgl]
    let x0 : P1 := L10PGL29.pgl29Inversion (fin10EquivP1 i)
    change x0 = fin10EquivP1 (fin10EquivP1.symm x0)
    simpa [x0] using (fin10EquivP1.apply_symm_apply x0).symm

private theorem pgl29Translation_mem_G (a : F9) :
    L10PGL29.pgl29Relabel (L10PGL29.pgl29Translation a) ∈ G := by
  exact (mem_G_iff).2 ⟨Tgl a, pglActionHom_Tgl a⟩

private theorem pgl29Dilation_mem_G (u : F9ˣ) :
    L10PGL29.pgl29Relabel (L10PGL29.pgl29Dilation u) ∈ G := by
  exact (mem_G_iff).2 ⟨Dgl u, pglActionHom_Dgl u⟩

private theorem pgl29Inversion_mem_G :
    L10PGL29.pgl29Relabel L10PGL29.pgl29Inversion ∈ G := by
  exact (mem_G_iff).2 ⟨Jgl, pglActionHom_Jgl⟩

/-- The migrated `L10PGL29` natural action sits in the production
`L10PGL29EndCl.G` by matching generators through explicit `GL₂(F₉)` matrices. -/
theorem PGL29Natural_le_G : L10PGL29.PGL29Natural ≤ G := by
  intro σ hσ
  refine Subgroup.closure_induction (p := fun ρ _ => ρ ∈ G) ?_ G.one_mem ?_ ?_ hσ
  intro τ hτ
  rcases hτ with (⟨a, rfl⟩ | ⟨u, rfl⟩) | hτ
  · exact pgl29Translation_mem_G a
  · exact pgl29Dilation_mem_G u
  · simpa [Set.mem_singleton_iff] using (hτ ▸ pgl29Inversion_mem_G)
  · intro a b _ _ ha hb
    exact G.mul_mem ha hb
  · intro a _ ha
    exact G.inv_mem ha

theorem pgammaL29Frobenius_eq_frobenius :
    L10PGL29.pgammaL29Frobenius = frobenius := by
  have hline :
      L10PGL29.pgammaL29FrobeniusLine = frobeniusP1 := by
    ext x
    cases x with
    | none =>
        simp [L10PGL29.pgammaL29FrobeniusLine, L10PGL29.frobeniusF9, frobeniusP1]
    | some z =>
        simp [L10PGL29.pgammaL29FrobeniusLine, L10PGL29.frobeniusF9, frobeniusP1, frobeniusField_apply]
  apply Equiv.ext
  intro i
  exact fin10EquivP1.injective <| by
    calc
      fin10EquivP1 (L10PGL29.pgammaL29Frobenius i)
          = L10PGL29.pgammaL29FrobeniusLine (fin10EquivP1 i) := by
              let x0 : P1 := L10PGL29.pgammaL29FrobeniusLine (fin10EquivP1 i)
              change fin10EquivP1 (fin10EquivP1.symm x0) = x0
              simpa [x0] using (fin10EquivP1.apply_symm_apply x0)
      _ = frobeniusP1 (fin10EquivP1 i) := by
            have hEq := congrArg (fun τ : Equiv.Perm P1 => τ (fin10EquivP1 i)) hline
            change L10PGL29.pgammaL29FrobeniusLine (fin10EquivP1 i) =
              frobeniusP1 (fin10EquivP1 i) at hEq
            exact hEq
      _ = fin10EquivP1 (frobenius i) := by
            simpa using (fin10EquivP1_frobenius_apply i).symm

private theorem l10_transport_data :
    ∀ A : BoolSeq 10,
      ∃ γ : Equiv.Perm (Fin 10), γ ∈ G ∧
        (A.rightAct frobenius).rightAct γ = A ∧
        ∀ B : BoolSeq 10, BoolSeq.le G A B →
          B.rightAct (frobenius * γ) = B := by
  intro A
  obtain ⟨g, hgNat, hAg, htargets⟩ :=
    L10PGL29.PGL29Natural_frobenius_fixedTargetGood A
  have hgG : g ∈ G := PGL29Natural_le_G hgNat
  have hAg' : A.rightAct frobenius = A.rightAct g := by
    simpa [pgammaL29Frobenius_eq_frobenius] using hAg
  refine ⟨g⁻¹, G.inv_mem hgG, ?_, ?_⟩
  · calc
      (A.rightAct frobenius).rightAct g⁻¹ = (A.rightAct g).rightAct g⁻¹ := by rw [hAg']
      _ = A := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  · intro B hAB
    have hfixB_pgamma : B.rightAct L10PGL29.pgammaL29Frobenius = B.rightAct g := by
      apply htargets B
      intro τ hτ hAτ
      exact (BoolSeq.le_iff_rightAct G A B).1 hAB ⟨τ, PGL29Natural_le_G hτ⟩ hAτ
    have hfixB : B.rightAct frobenius = B.rightAct g := by
      simpa [pgammaL29Frobenius_eq_frobenius] using hfixB_pgamma
    calc
      B.rightAct (frobenius * g⁻¹) = (B.rightAct frobenius).rightAct g⁻¹ := by
        rw [BoolSeq.rightAct_mul]
      _ = (B.rightAct g).rightAct g⁻¹ := by rw [hfixB]
      _ = B := by
            rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]

/-- Frobenius belongs to `EndCl G` by transporting every source back through a
same-`g` witness coming from the migrated all-weight incidence chain. -/
theorem frobenius_mem_EndCl : frobenius ∈ EndCl G := by
  exact mem_EndCl_of_stabilizerFixed_transport l10_transport_data

/-- Literal degree-ten `PGL(2,9)` non-representability in production namespace.
-/
theorem l10_pgl29_not_representable : ¬ Representable G := by
  exact outsider_EndCl_implies_not_representable frobenius_mem_EndCl frobenius_not_mem_G

end

end L10PGL29EndCl

end PermGroupBoolean.Q2fpf
