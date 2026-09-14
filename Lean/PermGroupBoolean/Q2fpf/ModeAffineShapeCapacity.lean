import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Mode acceptance as an affine fibre over `𝔽₂`

A `ModeConstraintSystem` packages a finite system of linear equations.  Its one
linear map may contain both covariance equations and coordinate projections for
fixed outside rows; `rhs` records the requested covariance values and outside
row values.  Thus mode acceptance is exactly one fibre of a linear map.

The file deliberately uses a translate-of-kernel set equality instead of
Mathlib's heavier affine-subspace API.  The final theorem records the honest
capacity hypothesis needed for two owners: each fibre has at most one quarter
of the ambient configurations.  Mere properness would not suffice over `𝔽₂`,
since two complementary affine hyperplanes can cover the whole space.
-/

namespace PermGroupBoolean.Q2fpf

noncomputable section

/-- A finite linear equation system over `𝔽₂`.  `equations` may jointly encode
covariance constraints and fixed-outside-row coordinate constraints. -/
structure ModeConstraintSystem (Config Target : Type*)
    [AddCommGroup Config] [Module (ZMod 2) Config]
    [AddCommGroup Target] [Module (ZMod 2) Target] where
  equations : Config →ₗ[ZMod 2] Target
  rhs : Target

namespace ModeConstraintSystem

variable {Config Target : Type*}
variable [AddCommGroup Config] [Module (ZMod 2) Config]
variable [AddCommGroup Target] [Module (ZMod 2) Target]

/-- The accepted configurations for a mode. -/
def solutionFibre (M : ModeConstraintSystem Config Target) : Set Config :=
  {x | M.equations x = M.rhs}

/-- If `x₀` is accepted, the accepted mode is exactly `x₀ + ker equations`. -/
theorem solutionFibre_eq_translate_ker_of_mem
    (M : ModeConstraintSystem Config Target) {x₀ : Config}
    (hx₀ : x₀ ∈ M.solutionFibre) :
    M.solutionFibre =
      {x | ∃ k : Config, k ∈ M.equations.ker ∧ x = x₀ + k} := by
  ext x
  constructor
  · intro hx
    refine ⟨x - x₀, ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      simp only [map_sub]
      rw [show M.equations x = M.rhs from hx,
        show M.equations x₀ = M.rhs from hx₀]
      exact sub_self M.rhs
    · simp
  · rintro ⟨k, hk, rfl⟩
    change M.equations (x₀ + k) = M.rhs
    rw [map_add, show M.equations x₀ = M.rhs from hx₀,
      show M.equations k = 0 from (LinearMap.mem_ker.mp hk)]
    exact add_zero M.rhs

/-- Every mode fibre is empty or a translate of the homogeneous kernel. -/
theorem solutionFibre_empty_or_affineTranslate
    (M : ModeConstraintSystem Config Target) :
    M.solutionFibre = ∅ ∨
      ∃ x₀ : Config, x₀ ∈ M.solutionFibre ∧
        M.solutionFibre =
          {x | ∃ k : Config, k ∈ M.equations.ker ∧ x = x₀ + k} := by
  by_cases h : ∃ x₀, x₀ ∈ M.solutionFibre
  · right
    obtain ⟨x₀, hx₀⟩ := h
    exact ⟨x₀, hx₀, M.solutionFibre_eq_translate_ker_of_mem hx₀⟩
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨x, hx⟩

/-- In the saturated homogeneous case, acceptance is the literal kernel
submodule (viewed through its carrier set). -/
theorem homogeneous_solutionFibre_eq_ker
    (A : Config →ₗ[ZMod 2] Target) :
    (ModeConstraintSystem.mk A 0).solutionFibre = (A.ker : Set Config) := by
  ext x
  simp [solutionFibre, LinearMap.mem_ker]

/-- Translation by one accepted point gives a concrete equivalence between a
nonempty affine fibre and the homogeneous kernel. -/
def solutionFibreEquivKer
    (M : ModeConstraintSystem Config Target) (x₀ : Config)
    (hx₀ : x₀ ∈ M.solutionFibre) :
    {x : Config // M.equations x = M.rhs} ≃
      {k : Config // M.equations k = 0} where
  toFun x := ⟨x.1 - x₀, by
    simp only [map_sub]
    rw [show M.equations x.1 = M.rhs from x.2,
      show M.equations x₀ = M.rhs from hx₀]
    exact sub_self M.rhs⟩
  invFun k := ⟨x₀ + k.1, by
    rw [map_add, show M.equations x₀ = M.rhs from hx₀,
      show M.equations k.1 = 0 from (LinearMap.mem_ker.mp k.2)]
    exact add_zero M.rhs⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv k := by
    apply Subtype.ext
    simp

section Finite

variable [Fintype Config] [DecidableEq Config]
variable [Fintype Target] [DecidableEq Target]

/-- Every nonempty mode fibre has exactly the cardinality of the kernel. -/
theorem card_solutionFibre_eq_card_ker_of_mem
    (M : ModeConstraintSystem Config Target) {x₀ : Config}
    (hx₀ : x₀ ∈ M.solutionFibre) :
    Fintype.card {x : Config // M.equations x = M.rhs} =
      Fintype.card {k : Config // M.equations k = 0} :=
  Fintype.card_congr (M.solutionFibreEquivKer x₀ hx₀)

/-- Finset form of the same cardinality identity. -/
theorem card_filter_solution_eq_card_ker_filter_of_mem
    (M : ModeConstraintSystem Config Target) {x₀ : Config}
    (hx₀ : x₀ ∈ M.solutionFibre) :
    (Finset.univ.filter fun x => M.equations x = M.rhs).card =
      (Finset.univ.filter fun x => M.equations x = 0).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact M.card_solutionFibre_eq_card_ker_of_mem hx₀

/-- Two-owner high-dimensional capacity noncover.  The quarter bounds are
stated without division, so there are no rounding side conditions. -/
theorem exists_outside_two_solutionFibres_of_quarter_capacity
    (M₁ M₂ : ModeConstraintSystem Config Target)
    (h₁ : 4 * (Finset.univ.filter fun x => M₁.equations x = M₁.rhs).card ≤
      Fintype.card Config)
    (h₂ : 4 * (Finset.univ.filter fun x => M₂.equations x = M₂.rhs).card ≤
      Fintype.card Config) :
    ∃ x : Config, x ∉ M₁.solutionFibre ∧ x ∉ M₂.solutionFibre := by
  let E₁ := Finset.univ.filter fun x => M₁.equations x = M₁.rhs
  let E₂ := Finset.univ.filter fun x => M₂.equations x = M₂.rhs
  have hpos : 0 < Fintype.card Config := Fintype.card_pos
  have hsum : 2 * (E₁.card + E₂.card) ≤ Fintype.card Config := by
    dsimp [E₁, E₂]
    omega
  have hsmall : E₁.card + E₂.card < Fintype.card Config := by omega
  have hunion : (E₁ ∪ E₂).card < Fintype.card Config :=
    lt_of_le_of_lt (Finset.card_union_le E₁ E₂) hsmall
  by_contra hnone
  push_neg at hnone
  have hsub : Finset.univ ⊆ E₁ ∪ E₂ := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      E₁, E₂]
    by_cases hx₁ : M₁.equations x = M₁.rhs
    · exact Or.inl hx₁
    · exact Or.inr (hnone x hx₁)
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_univ] using (not_le_of_gt hunion hcard)

end Finite
end ModeConstraintSystem
end

end PermGroupBoolean.Q2fpf
