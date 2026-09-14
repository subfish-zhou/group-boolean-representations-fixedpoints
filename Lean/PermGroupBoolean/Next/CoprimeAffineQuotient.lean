import PermGroupBoolean.Next.CoprimeAffineAverage

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V)

def quotientLinear (U : Subgroup V) (B : Subgroup A)
    (hp : ∀ a ∈ B, ∀ x ∈ U, φ a x ∈ U) :
    B →* MulAut (V ⧸ U) where
  toFun a :=
    { QuotientGroup.map U U (φ a).toMonoidHom (hp a a.property) with
      invFun := QuotientGroup.map U U (φ (a⁻¹ : B)).toMonoidHom
        (hp (a⁻¹ : B) (a⁻¹).property)
      left_inv := by
        intro x
        induction x using QuotientGroup.induction_on with | H x => simp
      right_inv := by
        intro x
        induction x using QuotientGroup.induction_on with | H x => simp }
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with | H x => simp
  map_mul' a b := by
    ext x
    induction x using QuotientGroup.induction_on with | H x => simp

@[simp] theorem quotientLinear_mk (U : Subgroup V) (B : Subgroup A)
    (hp : ∀ a ∈ B, ∀ x ∈ U, φ a x ∈ U) (a : B) (x : V) :
    quotientLinear φ U B hp a (QuotientGroup.mk' U x) =
      QuotientGroup.mk' U (φ a x) := rfl

variable (K : Subgroup (Aff φ))

noncomputable def slopeLift (b : slopes φ K) : Aff φ :=
  Classical.choose b.property

theorem slopeLift_mem (b : slopes φ K) : slopeLift φ K b ∈ K :=
  (Classical.choose_spec b.property).1

@[simp] theorem slopeLift_right (b : slopes φ K) : (slopeLift φ K b).right = b :=
  (Classical.choose_spec b.property).2

abbrev quotientSlopes : slopes φ K →* MulAut (V ⧸ translations φ K) :=
  quotientLinear φ (translations φ K) (slopes φ K)
    (fun _ ha _ hx => slopes_preserve φ K ha hx)

noncomputable def quotientCocycle (b : slopes φ K) : V ⧸ translations φ K :=
  QuotientGroup.mk' _ (slopeLift φ K b).left

theorem quotient_left_eq {g h : Aff φ} (hg : g ∈ K) (hh : h ∈ K)
    (he : g.right = h.right) :
    QuotientGroup.mk' (translations φ K) g.left =
      QuotientGroup.mk' (translations φ K) h.left := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  simpa [div_eq_mul_inv] using same_slope_translation φ K hg hh he

theorem quotientCocycle_of_mem {g : Aff φ} (hg : g ∈ K) :
    quotientCocycle φ K ⟨g.right, ⟨g, hg, rfl⟩⟩ =
      QuotientGroup.mk' (translations φ K) g.left :=
  quotient_left_eq φ K (slopeLift_mem φ K _) hg (slopeLift_right φ K _)

theorem quotientCocycle_mul (b d : slopes φ K) :
    quotientCocycle φ K (b * d) =
      quotientCocycle φ K b * quotientSlopes φ K b (quotientCocycle φ K d) := by
  unfold quotientCocycle
  rw [quotientLinear_mk, ← map_mul]
  simpa only [SemidirectProduct.mul_left, slopeLift_right] using
    quotient_left_eq φ K (slopeLift_mem φ K (b * d)) (K.mul_mem
      (slopeLift_mem φ K b) (slopeLift_mem φ K d)) (by simp)

theorem quotientCocycle_one : quotientCocycle φ K 1 = 1 := by
  have h := quotientCocycle_mul φ K 1 1
  simpa using (mul_left_cancel (a := quotientCocycle φ K 1)
    (by simpa using h.symm) : quotientCocycle φ K 1 = 1)

noncomputable def quotientAffineAct (b : slopes φ K) (x : V ⧸ translations φ K) :
    V ⧸ translations φ K :=
  quotientCocycle φ K b * quotientSlopes φ K b x

@[simp] theorem quotientAffineAct_one (x : V ⧸ translations φ K) :
    quotientAffineAct φ K 1 x = x := by
  simp [quotientAffineAct, quotientCocycle_one]

@[simp] theorem quotientAffineAct_mul (b d : slopes φ K) (x : V ⧸ translations φ K) :
    quotientAffineAct φ K (b * d) x =
      quotientAffineAct φ K b (quotientAffineAct φ K d x) := by
  simp [quotientAffineAct, quotientCocycle_mul, mul_assoc]

/-- The actual affine action of B on V/U, independent of the choice of a lift. -/
noncomputable def quotientAffine : slopes φ K →* Equiv.Perm (V ⧸ translations φ K) where
  toFun b :=
    { toFun := quotientAffineAct φ K b
      invFun := quotientAffineAct φ K b⁻¹
      left_inv x := by rw [← quotientAffineAct_mul]; simp
      right_inv x := by rw [← quotientAffineAct_mul]; simp }
  map_one' := by ext x; exact quotientAffineAct_one φ K x
  map_mul' b d := by ext x; exact quotientAffineAct_mul φ K b d x

theorem quotientAffine_of_mem {g : Aff φ} (hg : g ∈ K) (x : V) :
    quotientAffine φ K ⟨g.right, ⟨g, hg, rfl⟩⟩
        (QuotientGroup.mk' (translations φ K) x) =
      QuotientGroup.mk' (translations φ K) (act φ g x) := by
  change quotientAffineAct φ K ⟨g.right, ⟨g, hg, rfl⟩⟩
    (QuotientGroup.mk' (translations φ K) x) = _
  unfold quotientAffineAct
  rw [quotientCocycle_of_mem φ K hg, quotientLinear_mk, ← map_mul]
  rfl

theorem quotient_coprime [Finite V] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V)) :
    Nat.Coprime (Nat.card (slopes φ K)) (Nat.card (V ⧸ translations φ K)) :=
  (hcop.of_dvd_left (slopes φ K).card_subgroup_dvd_card).of_dvd_right
    (translations φ K).card_quotient_dvd_card

theorem quotientAffine_fixed_point [Finite V] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V)) :
    ∃ w : V ⧸ translations φ K, ∀ b : slopes φ K, quotientAffine φ K b w = w := by
  letI : Fintype (slopes φ K) := Fintype.ofFinite _
  exact cocycle_fixed_point (quotientSlopes φ K) (quotientCocycle φ K)
    (quotientCocycle_mul φ K) (quotient_coprime φ K hcop)

/-- The affine action modulo the actual translations has a common fixed coset. -/
theorem exists_fixed_coset [Finite V] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card V)) :
    ∃ v : V, ∀ g ∈ K,
      QuotientGroup.mk' (translations φ K) (act φ g v) =
        QuotientGroup.mk' (translations φ K) v := by
  obtain ⟨w, hw⟩ := quotientAffine_fixed_point φ K hcop
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (translations φ K) w
  refine ⟨v, fun g hg => ?_⟩
  have h := hw ⟨g.right, ⟨g, hg, rfl⟩⟩
  rw [quotientAffine_of_mem φ K hg] at h
  exact h

end CoprimeAffine
