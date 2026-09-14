import PermGroupBoolean.Next.RelativeColouringBasic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Quotient

namespace RelativeColouring

universe u v

variable {A : Type u} [Group A] {X : Type v}

def ActionOrbitClosed (ρ : A →* Equiv.Perm X) (B : Subgroup A) : Prop :=
  ∀ a, (∀ x, ∃ b ∈ B, ρ b x = ρ a x) → a ∈ B

def ActionExactColouring (k : ℕ) (ρ : A →* Equiv.Perm X) (B : Subgroup A) : Prop :=
  ∃ c : X → Fin k, ∀ a, (∀ x, c (ρ a x) = c x) ↔ a ∈ B

theorem action_kernel_le {ρ : A →* Equiv.Perm X} {B : Subgroup A}
    (hclosed : ActionOrbitClosed ρ B) : ρ.ker ≤ B := by
  intro a ha
  apply hclosed a
  intro x
  refine ⟨1, B.one_mem, ?_⟩
  have h : ρ a = 1 := ha
  simp [h]

theorem mem_image_iff {ρ : A →* Equiv.Perm X} {B : Subgroup A}
    (hker : ρ.ker ≤ B) (a : A) : ρ a ∈ B.map ρ ↔ a ∈ B := by
  constructor
  · rintro ⟨b, hb, heq⟩
    have hk : b⁻¹ * a ∈ ρ.ker := by
      change ρ (b⁻¹ * a) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have := B.mul_mem hb (hker hk)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using this
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem action_image_orbitClosed [Fintype X] {ρ : A →* Equiv.Perm X}
    {B : Subgroup A} (hclosed : ActionOrbitClosed ρ B) :
    OrbitClosed ρ.range (B.map ρ) := by
  rintro _ ⟨a, rfl⟩ h
  refine ⟨a, hclosed a ?_, rfl⟩
  intro x
  obtain ⟨_, ⟨b, hb, rfl⟩, heq⟩ := h x
  exact ⟨b, hb, heq⟩

theorem action_exact_iff_image [Fintype X] (k : ℕ)
    {ρ : A →* Equiv.Perm X} {B : Subgroup A} (hker : ρ.ker ≤ B) :
    ActionExactColouring k ρ B ↔ ExactColouring k ρ.range (B.map ρ) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (hc a).trans (mem_image_iff hker a).symm
  · rintro ⟨c, hc⟩
    exact ⟨c, fun a => (hc (ρ a) ⟨a, rfl⟩).trans (mem_image_iff hker a)⟩

theorem exact_implies_orbitClosed [Fintype X]
    {H G : Subgroup (Equiv.Perm X)} (hGH : G ≤ H) {k : ℕ}
    (h : ExactColouring k H G) : OrbitClosed H G := by
  obtain ⟨c, hc⟩ := h
  intro σ hσ horb
  apply (hc σ hσ).mp
  intro x
  obtain ⟨τ, hτ, heq⟩ := horb x
  rw [← heq]
  exact (hc τ (hGH hτ)).mpr hτ x

def orbitSetoid (ρ : A →* Equiv.Perm X) (B : Subgroup A) : Setoid X where
  r x y := ∃ b ∈ B, ρ b x = y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨1, B.one_mem, by simp⟩
    · rintro x y ⟨b, hb, rfl⟩
      refine ⟨b⁻¹, B.inv_mem hb, ?_⟩
      simp
    · rintro x y z ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨c * b, B.mul_mem hc hb, by simp⟩

abbrev OrbitQuotient (ρ : A →* Equiv.Perm X) (B : Subgroup A) :=
  Quotient (orbitSetoid ρ B)

noncomputable instance orbitQuotientFintype [Fintype X]
    (ρ : A →* Equiv.Perm X) (B : Subgroup A) : Fintype (OrbitQuotient ρ B) := by
  classical
  exact Quotient.fintype _

def orbitClass (ρ : A →* Equiv.Perm X) (B : Subgroup A) (x : X) :
    OrbitQuotient ρ B := Quotient.mk _ x

theorem orbitClass_eq_iff (ρ : A →* Equiv.Perm X) (B : Subgroup A) (x y : X) :
    orbitClass ρ B x = orbitClass ρ B y ↔ ∃ b ∈ B, ρ b x = y :=
  ⟨Quotient.exact, Quotient.sound (s := orbitSetoid ρ B)⟩

theorem perm_action_closed_iff [Fintype X] (H G : Subgroup (Equiv.Perm X))
    (hGH : G ≤ H) :
    ActionOrbitClosed H.subtype (G.subgroupOf H) ↔ OrbitClosed H G := by
  constructor
  · intro h σ hσ horb
    exact h ⟨σ, hσ⟩ (fun x => by
      obtain ⟨τ, hτ, heq⟩ := horb x
      exact ⟨⟨τ, hGH hτ⟩, hτ, heq⟩)
  · intro h a horb
    exact h a.val a.property (fun x => by
      obtain ⟨b, hb, heq⟩ := horb x
      exact ⟨b.val, hb, heq⟩)

theorem perm_action_exact_iff [Fintype X] (k : ℕ)
    (H G : Subgroup (Equiv.Perm X)) :
    ActionExactColouring k H.subtype (G.subgroupOf H) ↔ ExactColouring k H G := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun σ hσ => hc ⟨σ, hσ⟩⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun σ => hc σ.val σ.property⟩

end RelativeColouring
