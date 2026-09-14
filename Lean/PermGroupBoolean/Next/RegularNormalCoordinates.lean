import PermGroupBoolean.Next.AffineConjugacy
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace RegularNormal

universe u

variable {X : Type u} (H : Subgroup (Equiv.Perm X)) (R : Subgroup H)

def Regular : Prop :=
  ∀ x y : X, ∃! r : R, r.val.val x = y

def stabilizer (x0 : X) : Subgroup H :=
  MulAction.stabilizer H x0

@[simp] theorem stabilizer_fixed (x0 : X) (a : stabilizer H x0) :
    a.val.val x0 = x0 := a.property

theorem evaluation_bijective (hreg : Regular H R) (x0 : X) :
    Function.Bijective (fun r : R => r.val.val x0) := by
  constructor
  · intro r s hrs
    obtain ⟨t, ht, hu⟩ := hreg x0 (s.val.val x0)
    exact (hu r hrs).trans (hu s rfl).symm
  · intro x
    obtain ⟨r, hr, _⟩ := hreg x0 x
    exact ⟨r, hr⟩

noncomputable def coordinates (hreg : Regular H R) (x0 : X) : X ≃ R :=
  (Equiv.ofBijective (fun r : R => r.val.val x0)
    (evaluation_bijective H R hreg x0)).symm

@[simp] theorem coordinates_symm (hreg : Regular H R) (x0 : X) (r : R) :
    (coordinates H R hreg x0).symm r = r.val.val x0 := rfl

@[simp] theorem evaluation_coordinates (hreg : Regular H R) (x0 x : X) :
    (coordinates H R hreg x0 x).val.val x0 = x :=
  (coordinates H R hreg x0).symm_apply_apply x

theorem regular_fixed_eq_one (hreg : Regular H R) (x0 : X)
    (r : R) (hr : r.val.val x0 = x0) : r = 1 :=
  (evaluation_bijective H R hreg x0).1 (hr.trans rfl)

variable [R.Normal]

def slope (x0 : X) : stabilizer H x0 →* MulAut R :=
  MulAut.conjNormal.comp (stabilizer H x0).subtype

@[simp] theorem slope_val (x0 : X) (a : stabilizer H x0) (r : R) :
    (slope H R x0 a r).val = a.val * r.val * a.val⁻¹ := rfl

theorem slope_evaluation (x0 : X) (a : stabilizer H x0) (r : R) :
    (slope H R x0 a r).val.val x0 = a.val.val (r.val.val x0) := by
  change a.val.val (r.val.val (a.val.val⁻¹ x0)) = _
  have hi : a.val.val⁻¹ x0 = x0 := (stabilizer_fixed H x0 a⁻¹)
  rw [hi]

theorem slope_injective (hreg : Regular H R) (x0 : X) :
    Function.Injective (slope H R x0) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨r, rfl⟩ := (evaluation_bijective H R hreg x0).2 x
  have he := congrArg (fun f : MulAut R => (f r).val.val x0) hab
  simpa only [slope_evaluation] using he

noncomputable def translationPart (hreg : Regular H R) (x0 : X) (h : H) : R :=
  coordinates H R hreg x0 (h.val x0)

noncomputable def stabilizerPart (hreg : Regular H R) (x0 : X) (h : H) :
    stabilizer H x0 :=
  ⟨(translationPart H R hreg x0 h).val⁻¹ * h, by
    change (translationPart H R hreg x0 h).val.val⁻¹ (h.val x0) = x0
    have he := evaluation_coordinates H R hreg x0 (h.val x0)
    exact (Equiv.symm_apply_eq _).mpr he.symm⟩

omit [R.Normal] in
theorem decomposition (hreg : Regular H R) (x0 : X) (h : H) :
    h = (translationPart H R hreg x0 h).val *
      (stabilizerPart H R hreg x0 h).val := by
  simp [stabilizerPart]

def quotientMap (x0 : X) : stabilizer H x0 →* H ⧸ R :=
  (QuotientGroup.mk' R).comp (stabilizer H x0).subtype

theorem quotientMap_injective (hreg : Regular H R) (x0 : X) :
    Function.Injective (quotientMap H R x0) := by
  apply (injective_iff_map_eq_one (quotientMap H R x0)).mpr
  intro a ha
  have hm : a.val ∈ R := (QuotientGroup.eq_one_iff a.val).mp ha
  have he := regular_fixed_eq_one H R hreg x0 ⟨a.val, hm⟩
    (stabilizer_fixed H x0 a)
  exact Subtype.ext (congrArg (fun r : R => r.val) he)

theorem quotientMap_surjective (hreg : Regular H R) (x0 : X) :
    Function.Surjective (quotientMap H R x0) := by
  intro q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective R q
  refine ⟨stabilizerPart H R hreg x0 h, ?_⟩
  change (QuotientGroup.mk' R)
    ((translationPart H R hreg x0 h).val⁻¹ * h) = _
  have hr : (QuotientGroup.mk' R) (translationPart H R hreg x0 h).val = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (translationPart H R hreg x0 h).property
  simp only [map_mul, map_inv, hr, inv_one, one_mul]

noncomputable def stabilizerQuotientEquiv (hreg : Regular H R) (x0 : X) :
    stabilizer H x0 ≃* H ⧸ R :=
  MulEquiv.ofBijective (quotientMap H R x0)
    ⟨quotientMap_injective H R hreg x0, quotientMap_surjective H R hreg x0⟩

theorem stabilizer_comm (hreg : Regular H R) (x0 : X)
    (hquot : ∀ a b : H ⧸ R, a * b = b * a) (a b : stabilizer H x0) :
    a * b = b * a := by
  apply quotientMap_injective H R hreg x0
  simp only [map_mul, hquot]

theorem stabilizer_card (hreg : Regular H R) (x0 : X) :
    Nat.card (stabilizer H x0) = Nat.card (H ⧸ R) :=
  Nat.card_congr (stabilizerQuotientEquiv H R hreg x0).toEquiv

end RegularNormal
