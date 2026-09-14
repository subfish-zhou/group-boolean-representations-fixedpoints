import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseCardBound

/-!
# Main reverse reduction for the `M_11` Witt-block stabilizer

This file contains the clean final reduction: once the displayed Mathieu
generators are known to be transitive on ordered distinct 4-tuples, the reverse
Witt-block stabilizer inclusion follows from the upper-bound rigidity proved in
`Mathieu_M11_ReverseCardBound`.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-- The remaining finite generator certificate needed by the clean route. -/
def M11Mathieu_four_transitive_statement : Prop :=
  ∀ t : M11Tuple4, t.distinct →
    ∃ τ : S11Perm, τ ∈ Mathieu_M11_subgroup ∧ M11Tuple4.ofPerm τ = t

theorem M11WittOrbit_stabilizer_reverse_of_four_transitive
    (h4 : M11Mathieu_four_transitive_statement) :
    M11WittOrbit_stabilizer_reverse_statement := by
  intro σ hσ
  rcases h4 (M11Tuple4.ofPerm σ) (M11Tuple4_distinct_of_perm σ) with
    ⟨τ, hτ, hτtuple⟩
  have h0eq : τ (0 : Fin 11) = σ (0 : Fin 11) :=
    congrArg M11Tuple4.a hτtuple
  have h1eq : τ (1 : Fin 11) = σ (1 : Fin 11) :=
    congrArg M11Tuple4.b hτtuple
  have h2eq : τ (2 : Fin 11) = σ (2 : Fin 11) :=
    congrArg M11Tuple4.c hτtuple
  have h3eq : τ (3 : Fin 11) = σ (3 : Fin 11) :=
    congrArg M11Tuple4.d hτtuple
  have hτstab : τ ∈ M11WittOrbitStabilizer :=
    Mathieu_M11_le_M11WittOrbitStabilizer hτ
  have hσstab : σ ∈ M11WittOrbitStabilizer := hσ
  have hδstab :
      rightActImage (τ⁻¹ * σ) M11WittOrbit = M11WittOrbit := by
    change τ⁻¹ * σ ∈ M11WittOrbitStabilizer
    exact M11WittOrbitStabilizer.mul_mem
      (M11WittOrbitStabilizer.inv_mem hτstab) hσstab
  have hδ0 : (τ⁻¹ * σ) (0 : Fin 11) = 0 := by
    rw [Equiv.Perm.mul_apply, ← h0eq, Equiv.Perm.inv_apply_self]
  have hδ1 : (τ⁻¹ * σ) (1 : Fin 11) = 1 := by
    rw [Equiv.Perm.mul_apply, ← h1eq, Equiv.Perm.inv_apply_self]
  have hδ2 : (τ⁻¹ * σ) (2 : Fin 11) = 2 := by
    rw [Equiv.Perm.mul_apply, ← h2eq, Equiv.Perm.inv_apply_self]
  have hδ3 : (τ⁻¹ * σ) (3 : Fin 11) = 3 := by
    rw [Equiv.Perm.mul_apply, ← h3eq, Equiv.Perm.inv_apply_self]
  have hδ : τ⁻¹ * σ = 1 :=
    M11WittOrbitStabilizer_fix_seed4_eq_one
      (τ⁻¹ * σ) hδstab hδ0 hδ1 hδ2 hδ3
  have hσ_eq_τ : σ = τ := by
    apply Equiv.ext
    intro i
    have hi := congrArg (fun f : S11Perm => f i) hδ
    change (τ⁻¹ * σ) i = i at hi
    rw [Equiv.Perm.mul_apply] at hi
    simpa [Equiv.Perm.apply_inv_self] using congrArg τ hi
  rw [hσ_eq_τ]
  exact hτ

theorem M11WittOrbit_stabilizer_exact_of_four_transitive
    (h4 : M11Mathieu_four_transitive_statement) :
    M11WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact M11WittOrbit_stabilizer_reverse_of_four_transitive h4 σ
  · exact M11WittOrbit_stabilized_by_Mathieu_M11 σ

theorem NoNoRepresentable_Mathieu_M11_of_four_transitive
    (h4 : M11Mathieu_four_transitive_statement) :
    NoNoRepresentable Mathieu_M11_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M11_of_exact_moved_reserve
      M11WittOrbit
      (M11WittOrbit_stabilizer_exact_of_four_transitive h4)
      ⟨M11_Witt_candidate_base, M11_Witt_candidate_base_mem⟩
      M11WittOrbit_moved_by_Mathieu_M11

end PermGroupBoolean.Q2nono
