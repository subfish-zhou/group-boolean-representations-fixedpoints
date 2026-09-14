import PermGroupBoolean.Next.RegularNormalCoordinates

namespace RegularNormal

universe u

variable {X : Type u} (H : Subgroup (Equiv.Perm X)) (R : Subgroup H)
  [R.Normal] (hreg : Regular H R) (x0 : X)

theorem coordinate_action (r v : R) (a : stabilizer H x0) :
    coordinates H R hreg x0 ((r.val * a.val).val
      ((coordinates H R hreg x0).symm v)) = r * slope H R x0 a v := by
  apply (coordinates H R hreg x0).symm.injective
  rw [Equiv.symm_apply_apply, coordinates_symm, coordinates_symm]
  change r.val.val (a.val.val (v.val.val x0)) =
    r.val.val ((slope H R x0 a v).val.val x0)
  rw [slope_evaluation]

def regularCommGroup (hcomm : ∀ r s : R, r * s = s * r) : CommGroup R :=
  { inferInstanceAs (Group R) with mul_comm := hcomm }

def stabilizerCommGroup (hquot : ∀ a b : H ⧸ R, a * b = b * a) :
    CommGroup (stabilizer H x0) :=
  { inferInstanceAs (Group (stabilizer H x0)) with
    mul_comm := stabilizer_comm H R hreg x0 hquot }

theorem chart_eq (hcomm : ∀ r s : R, r * s = s * r) :
    letI := regularCommGroup H R hcomm
    AffineConjugacy.image (coordinates H R hreg x0) H =
      CoprimeAffine.Gamma (slope H R x0) := by
  letI := regularCommGroup H R hcomm
  apply le_antisymm
  · rintro σ ⟨h, hh, rfl⟩
    apply (CoprimeAffine.mem_Gamma_iff _ _).mpr
    let t : H := ⟨h, hh⟩
    refine ⟨translationPart H R hreg x0 t, stabilizerPart H R hreg x0 t, ?_⟩
    intro v
    change coordinates H R hreg x0 (t.val
      ((coordinates H R hreg x0).symm v)) = _
    conv_lhs => rw [decomposition H R hreg x0 t]
    exact coordinate_action H R hreg x0 _ v _
  · intro σ hσ
    obtain ⟨r, a, ha⟩ := (CoprimeAffine.mem_Gamma_iff _ _).mp hσ
    refine ⟨(r.val * a.val).val, (r.val * a.val).property, ?_⟩
    apply Equiv.ext
    intro v
    change coordinates H R hreg x0 ((r.val * a.val).val
      ((coordinates H R hreg x0).symm v)) = σ v
    rw [coordinate_action, ha v]

include hreg in
theorem stabilizer_coprime
    (hcop : Nat.Coprime (Nat.card R) (Nat.card (H ⧸ R))) :
    Nat.Coprime (Nat.card (stabilizer H x0)) (Nat.card R) := by
  rw [stabilizer_card H R hreg x0]
  exact hcop.symm

end RegularNormal
