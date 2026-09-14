import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The genuine affine permutation group, in multiplicative notation. -/

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V)

abbrev Aff := V ⋊[φ] A

def act (g : Aff φ) (x : V) : V := g.left * φ g.right x

@[simp] theorem act_one (x : V) : act φ 1 x = x := by
  simp [act]

@[simp] theorem act_mul (g h : Aff φ) (x : V) :
    act φ (g * h) x = act φ g (act φ h x) := by
  simp [act, mul_assoc]

@[simp] theorem act_inl (v x : V) :
    act φ (SemidirectProduct.inl v) x = v * x := by
  simp [act]

@[simp] theorem act_inr (a : A) (x : V) :
    act φ (SemidirectProduct.inr a) x = φ a x := by
  simp [act]

def toPerm : Aff φ →* Equiv.Perm V where
  toFun g :=
    { toFun := act φ g
      invFun := act φ g⁻¹
      left_inv x := by rw [← act_mul]; simp
      right_inv x := by rw [← act_mul]; simp }
  map_one' := by ext x; exact act_one φ x
  map_mul' g h := by ext x; exact act_mul φ g h x

@[simp] theorem toPerm_apply (g : Aff φ) (x : V) :
    toPerm φ g x = act φ g x := rfl

theorem toPerm_injective (hφ : Function.Injective φ) :
    Function.Injective (toPerm φ) := by
  intro g h he
  have hx : ∀ x, act φ g x = act φ h x := fun x => Equiv.congr_fun he x
  have hl : g.left = h.left := by simpa [act] using hx 1
  have hr : g.right = h.right := hφ (by
    ext x
    have := hx x
    simpa only [act, hl, mul_left_cancel_iff] using this)
  exact SemidirectProduct.ext hl hr

def Gamma : Subgroup (Equiv.Perm V) := (toPerm φ).range

theorem mem_Gamma_iff (σ : Equiv.Perm V) :
    σ ∈ Gamma φ ↔ ∃ v a, ∀ x, σ x = v * φ a x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.left, g.right, fun _ => rfl⟩
  · rintro ⟨v, a, h⟩
    exact ⟨⟨v, a⟩, Equiv.ext (fun x => (h x).symm)⟩

def translations (K : Subgroup (Aff φ)) : Subgroup V :=
  K.comap SemidirectProduct.inl

def slopes (K : Subgroup (Aff φ)) : Subgroup A :=
  K.map SemidirectProduct.rightHom

@[simp] theorem mem_translations (K : Subgroup (Aff φ)) (v : V) :
    v ∈ translations φ K ↔ SemidirectProduct.inl v ∈ K := Iff.rfl

theorem conjugate_translation (g : Aff φ) (v : V) :
    g * SemidirectProduct.inl v * g⁻¹ =
      SemidirectProduct.inl (φ g.right v) := by
  ext <;> simp [mul_comm, mul_assoc]

theorem slopes_preserve (K : Subgroup (Aff φ)) {a : A} (ha : a ∈ slopes φ K)
    {v : V} (hv : v ∈ translations φ K) :
    φ a v ∈ translations φ K := by
  rcases ha with ⟨g, hg, rfl⟩
  change SemidirectProduct.inl (φ g.right v) ∈ K
  rw [← conjugate_translation]
  exact K.mul_mem (K.mul_mem hg hv) (K.inv_mem hg)

theorem same_slope_translation (K : Subgroup (Aff φ)) {g h : Aff φ}
    (hg : g ∈ K) (hh : h ∈ K) (he : g.right = h.right) :
    g.left * h.left⁻¹ ∈ translations φ K := by
  have hm : g * h⁻¹ = SemidirectProduct.inl (g.left * h.left⁻¹) := by
    ext <;> simp [he]
  change SemidirectProduct.inl (g.left * h.left⁻¹) ∈ K
  rw [← hm]
  exact K.mul_mem hg (K.inv_mem hh)

def translatedSubgroup (K : Subgroup (Aff φ)) (v : V) : Subgroup (Aff φ) :=
  K.comap (MulAut.conj (SemidirectProduct.inl v)).toMonoidHom

@[simp] theorem mem_translatedSubgroup (K : Subgroup (Aff φ)) (v : V) (g : Aff φ) :
    g ∈ translatedSubgroup φ K v ↔
      SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹ ∈ K := Iff.rfl

theorem translations_translated (K : Subgroup (Aff φ)) (v : V) :
    translations φ (translatedSubgroup φ K v) = translations φ K := by
  ext x
  simp [mem_translatedSubgroup, ← map_inv, ← map_mul]

theorem translated_act (v : V) (g : Aff φ) (x : V) :
    act φ (SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹) (v * x) =
      v * act φ g x := by
  simp [act, mul_assoc, mul_comm, mul_left_comm]

end CoprimeAffine
