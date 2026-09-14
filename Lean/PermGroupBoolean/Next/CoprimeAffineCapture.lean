import PermGroupBoolean.Next.CoprimeAffineSplit

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V) (U : Subgroup V)

def linearStabilizer : Subgroup A where
  carrier := {a | ∀ x, φ a x ∈ U ↔ x ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    simpa using (ha (φ b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have h := ha (φ a⁻¹ x)
    simpa using h.symm

def setStabilizer : Subgroup (Aff φ) where
  carrier := {g | ∀ x, act φ g x ∈ U ↔ x ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    simpa using (hg (act φ h x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    have h := hg (act φ g⁻¹ x)
    simpa only [← act_mul, mul_inv_cancel, act_one] using h.symm

theorem mem_setStabilizer_iff (g : Aff φ) :
    g ∈ setStabilizer φ U ↔ g.left ∈ U ∧ g.right ∈ linearStabilizer φ U := by
  constructor
  · intro hg
    have hl : g.left ∈ U := by simpa [act] using (hg 1).mpr U.one_mem
    refine ⟨hl, fun x => ?_⟩
    exact (U.mul_mem_cancel_left hl).symm.trans (hg x)
  · rintro ⟨hl, hr⟩ x
    exact (U.mul_mem_cancel_left hl).trans (hr x)

theorem mem_actual_setStabilizer_iff (σ : Equiv.Perm V) :
    σ ∈ (setStabilizer φ U).map (toPerm φ) ↔
      σ ∈ Gamma φ ∧ ∀ x, σ x ∈ U ↔ x ∈ U := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, hg⟩
  · rintro ⟨⟨g, rfl⟩, hg⟩
    exact ⟨g, hg, rfl⟩

theorem split_le_setStabilizer (K : Subgroup (Aff φ))
    (hs : ∀ g ∈ K, g.left ∈ translations φ K) :
    K ≤ setStabilizer φ (translations φ K) := by
  intro g hg
  apply (mem_setStabilizer_iff _ _ _).mpr
  refine ⟨hs g hg, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := slopes_preserve φ K (show g.right⁻¹ ∈ slopes φ K from
      ⟨g⁻¹, K.inv_mem hg, rfl⟩) hx
    simpa using this
  · exact slopes_preserve φ K ⟨g, hg, rfl⟩ hx

def stabilizerProjection : setStabilizer φ U →* linearStabilizer φ U where
  toFun g := ⟨g.val.right, ((mem_setStabilizer_iff φ U g.val).mp g.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def quotientRepresentation : setStabilizer φ U →* MulAut (V ⧸ U) :=
  (quotientLinear φ U (linearStabilizer φ U)
    (fun _ ha x hx => (ha x).mpr hx)).comp (stabilizerProjection φ U)

@[simp] theorem quotientRepresentation_mk (g : setStabilizer φ U) (x : V) :
    quotientRepresentation φ U g (QuotientGroup.mk' U x) =
      QuotientGroup.mk' U (φ g.val.right x) := rfl

/-- This quotient action exists only on the set stabilizer, not on all affine maps. -/
theorem quotientRepresentation_act (g : setStabilizer φ U) (x : V) :
    quotientRepresentation φ U g (QuotientGroup.mk' U x) =
      QuotientGroup.mk' U (act φ g.val x) := by
  have hl := ((mem_setStabilizer_iff φ U g.val).mp g.property).1
  rw [quotientRepresentation_mk]
  simp [act, map_mul, (QuotientGroup.eq_one_iff g.val.left).mpr hl]

def quotientPerm : setStabilizer φ U →* Equiv.Perm (V ⧸ U) where
  toFun g := (quotientRepresentation φ U g).toEquiv
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem quotientPerm_apply (g : setStabilizer φ U) (x : V ⧸ U) :
    quotientPerm φ U g x = quotientRepresentation φ U g x := rfl

def quotientImage : Subgroup (Equiv.Perm (V ⧸ U)) := (quotientPerm φ U).range

theorem quotientImage_fixes_origin (q : quotientImage φ U) : q.val 1 = 1 := by
  rcases q.property with ⟨g, hg⟩
  rw [← hg]
  exact map_one (quotientRepresentation φ U g)

def removeOrigin :
    quotientImage φ U →* Equiv.Perm {x : V ⧸ U // x ≠ 1} where
  toFun q := q.val.subtypePerm (fun x => by
    have h := quotientImage_fixes_origin φ U q
    apply not_congr
    constructor
    · intro hx
      exact q.val.injective (hx.trans h.symm)
    · intro hx
      rw [hx, h])
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp] theorem removeOrigin_apply (q : quotientImage φ U) (x : {x : V ⧸ U // x ≠ 1}) :
    (removeOrigin φ U q x).val = q.val x.val := rfl

theorem removeOrigin_injective : Function.Injective (removeOrigin φ U) := by
  intro q r h
  apply Subtype.ext
  ext x
  by_cases hx : x = 1
  · subst x
    rw [quotientImage_fixes_origin, quotientImage_fixes_origin]
  · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)

def awayRepresentation :
    setStabilizer φ U →* Equiv.Perm {x : V ⧸ U // x ≠ 1} :=
  (removeOrigin φ U).comp (quotientPerm φ U).rangeRestrict

@[simp] theorem awayRepresentation_apply (g : setStabilizer φ U)
    (x : {x : V ⧸ U // x ≠ 1}) :
    (awayRepresentation φ U g x).val = quotientRepresentation φ U g x.val := rfl

section Abelian

variable [IsMulCommutative A]

theorem quotientRepresentation_comm (g h : setStabilizer φ U) :
    quotientRepresentation φ U g * quotientRepresentation φ U h =
      quotientRepresentation φ U h * quotientRepresentation φ U g := by
  rw [← map_mul, ← map_mul]
  unfold quotientRepresentation
  simp only [MonoidHom.comp_apply]
  congr 1
  apply Subtype.ext
  exact mul_comm g.val.right h.val.right

theorem quotientImage_comm (q r : quotientImage φ U) : q * r = r * q := by
  rcases q.property with ⟨g, hg⟩
  rcases r.property with ⟨h, hh⟩
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hg, ← hh]
  ext x
  exact DFunLike.congr_fun (quotientRepresentation_comm φ U g h) x

theorem awayImage_comm (q r : (awayRepresentation φ U).range) : q * r = r * q := by
  rcases q.property with ⟨g, hg⟩
  rcases r.property with ⟨h, hh⟩
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hg, ← hh]
  change removeOrigin φ U ((quotientPerm φ U).rangeRestrict g) *
      removeOrigin φ U ((quotientPerm φ U).rangeRestrict h) =
    removeOrigin φ U ((quotientPerm φ U).rangeRestrict h) *
      removeOrigin φ U ((quotientPerm φ U).rangeRestrict g)
  rw [← map_mul, ← map_mul, quotientImage_comm]

end Abelian

end CoprimeAffine
