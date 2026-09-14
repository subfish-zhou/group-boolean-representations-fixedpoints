import PermGroupBoolean.Next.CoprimeAffineThree

namespace AffineConjugacy

universe u v w

variable {X : Type u} {Y : Type v}

def conjugate (e : X ≃ Y) : Equiv.Perm X ≃* Equiv.Perm Y where
  toFun σ := e.symm.trans (σ.trans e)
  invFun τ := e.trans (τ.trans e.symm)
  left_inv σ := by ext x; simp
  right_inv τ := by ext y; simp
  map_mul' σ τ := by ext y; simp

@[simp] theorem conjugate_apply (e : X ≃ Y) (σ : Equiv.Perm X) (x : X) :
    conjugate e σ (e x) = e (σ x) := by simp [conjugate]

@[simp] theorem conjugate_inverse (e : X ≃ Y) (σ : Equiv.Perm X) :
    conjugate e.symm (conjugate e σ) = σ := by
  ext x
  simp [conjugate]

def image (e : X ≃ Y) (H : Subgroup (Equiv.Perm X)) :
    Subgroup (Equiv.Perm Y) :=
  H.map (conjugate e).toMonoidHom

@[simp] theorem mem_image (e : X ≃ Y) (H : Subgroup (Equiv.Perm X))
    (σ : Equiv.Perm X) : conjugate e σ ∈ image e H ↔ σ ∈ H := by
  constructor
  · rintro ⟨τ, hτ, he⟩
    exact (conjugate e).injective he ▸ hτ
  · intro hσ
    exact ⟨σ, hσ, rfl⟩

theorem image_le (e : X ≃ Y) {H G : Subgroup (Equiv.Perm X)}
    (h : G ≤ H) : image e G ≤ image e H := Subgroup.map_mono h

theorem image_le_iff (e : X ≃ Y) (H G : Subgroup (Equiv.Perm X)) :
    image e G ≤ image e H ↔ G ≤ H := by
  constructor
  · intro h σ hσ
    exact (mem_image e H σ).mp (h ((mem_image e G σ).mpr hσ))
  · exact image_le e

@[simp] theorem image_inverse (e : X ≃ Y) (H : Subgroup (Equiv.Perm X)) :
    image e.symm (image e H) = H := by
  apply le_antisymm
  · rintro σ ⟨τ, ⟨ρ, hρ, rfl⟩, rfl⟩
    simpa using hρ
  · intro σ hσ
    exact ⟨conjugate e σ, (mem_image e H σ).mpr hσ, conjugate_inverse e σ⟩

theorem orbitClosed_iff (e : X ≃ Y) (H G : Subgroup (Equiv.Perm X)) :
    RelativeColouring.OrbitClosed (image e H) (image e G) ↔
      RelativeColouring.OrbitClosed H G := by
  constructor
  · intro hc σ hσ h
    apply (mem_image e G σ).mp
    apply hc _ ((mem_image e H σ).mpr hσ)
    intro y
    obtain ⟨τ, hτ, he⟩ := h (e.symm y)
    refine ⟨conjugate e τ, (mem_image e G τ).mpr hτ, ?_⟩
    simpa [conjugate] using congrArg e he
  · intro hc τ hτ h
    obtain ⟨σ, hσ, rfl⟩ := hτ
    apply (mem_image e G σ).mpr
    apply hc σ hσ
    intro x
    obtain ⟨υ, ⟨ρ, hρ, rfl⟩, he⟩ := h (e x)
    exact ⟨ρ, hρ, e.injective (by simpa using he)⟩

theorem exactColouring_iff (e : X ≃ Y) (k : ℕ)
    (H G : Subgroup (Equiv.Perm X)) :
    RelativeColouring.ExactColouring k (image e H) (image e G) ↔
      RelativeColouring.ExactColouring k H G := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c (e x), fun σ hσ => ?_⟩
    rw [← mem_image e G σ, ← hc _ ((mem_image e H σ).mpr hσ)]
    constructor
    · intro h y
      simpa [conjugate] using h (e.symm y)
    · intro h x
      simpa using h (e x)
  · rintro ⟨c, hc⟩
    refine ⟨fun y => c (e.symm y), ?_⟩
    rintro τ ⟨σ, hσ, rfl⟩
    change (∀ y, c (e.symm (conjugate e σ y)) = c (e.symm y)) ↔
      conjugate e σ ∈ image e G
    rw [mem_image, ← hc σ hσ]
    constructor
    · intro h x
      simpa [conjugate] using h (e x)
    · intro h y
      simpa [conjugate] using h (e.symm y)

variable {V : Type v} {A : Type w} [CommGroup V] [CommGroup A]
  [Fintype V] [Finite A]

theorem exists_three (e : X ≃ V) (φ : A →* MulAut V)
    (hφ : Function.Injective φ) (hcop : Nat.Coprime (Nat.card A) (Nat.card V))
    (H G : Subgroup (Equiv.Perm X)) (hGH : G ≤ H)
    (hclosed : RelativeColouring.OrbitClosed H G)
    (hchart : image e H = CoprimeAffine.Gamma φ) :
    RelativeColouring.ExactColouring 3 H G := by
  apply (exactColouring_iff e 3 H G).mp
  have hle := image_le e hGH
  have hc := (orbitClosed_iff e H G).mpr hclosed
  rw [hchart] at hle hc ⊢
  exact CoprimeAffine.exists_three φ hφ hcop (image e G) hle hc

end AffineConjugacy
