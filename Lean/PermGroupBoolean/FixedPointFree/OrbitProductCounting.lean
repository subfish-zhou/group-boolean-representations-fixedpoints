/-
# Equivariant maps on a transitive orbit

The elementary core behind the orbit-product formula: an equivariant self-map
of a transitive `G`-set which fixes one point is the identity.  Consequently
there is at most one equivariant map on that orbit having a fixed point.
-/

import PermGroupBoolean.Basic

namespace PermGroupBoolean.FixedPointFree.OrbitProduct

variable {G X : Type*} [Group G] [MulAction G X]

/-- An equivariant self-map of a transitive action that fixes one point is the
identity.  This is the pointwise fact responsible for replacing every orbit
factor `|X^{Gₓ}|` by `|X^{Gₓ}| - 1` in the fixed-point-free count. -/
theorem eq_id_of_equivariant_of_fixed
    [MulAction.IsPretransitive G X]
    (f : X → X)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    {x : X} (hx : f x = x) :
    f = id := by
  funext y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  simp only [hf, hx, id_eq]

/-- Two equivariant self-maps of a transitive action which each have a fixed
point coincide (indeed, both are the identity). -/
theorem eq_of_equivariant_of_exists_fixed
    [MulAction.IsPretransitive G X]
    (f₁ f₂ : X → X)
    (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = g • f₁ x)
    (hf₂ : ∀ (g : G) (x : X), f₂ (g • x) = g • f₂ x)
    (hfix₁ : ∃ x, f₁ x = x)
    (hfix₂ : ∃ x, f₂ x = x) :
    f₁ = f₂ := by
  obtain ⟨x₁, hx₁⟩ := hfix₁
  obtain ⟨x₂, hx₂⟩ := hfix₂
  rw [eq_id_of_equivariant_of_fixed f₁ hf₁ hx₁,
    eq_id_of_equivariant_of_fixed f₂ hf₂ hx₂]

/-- Evaluation at one point is injective on equivariant maps when the source
is transitive.  Thus the possible restrictions to an orbit are parametrized
by their value at a representative. -/
theorem eq_of_equivariant_of_eq_at
    [MulAction.IsPretransitive G X]
    (f₁ f₂ : X → X)
    (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = g • f₁ x)
    (hf₂ : ∀ (g : G) (x : X), f₂ (g • x) = g • f₂ x)
    (x : X) (hx : f₁ x = f₂ x) :
    f₁ = f₂ := by
  funext y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [hf₁, hf₂, hx]

end PermGroupBoolean.FixedPointFree.OrbitProduct
