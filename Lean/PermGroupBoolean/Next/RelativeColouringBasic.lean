import Mathlib.GroupTheory.GroupAction.Basic

namespace RelativeColouring

universe u

variable {X : Type u} [Fintype X]

def OrbitClosed (H G : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ σ ∈ H, (∀ x, ∃ τ ∈ G, τ x = σ x) → σ ∈ G

def ExactColouring (k : ℕ) (H G : Subgroup (Equiv.Perm X)) : Prop :=
  ∃ c : X → Fin k, ∀ σ ∈ H, (∀ x, c (σ x) = c x) ↔ σ ∈ G

end RelativeColouring
