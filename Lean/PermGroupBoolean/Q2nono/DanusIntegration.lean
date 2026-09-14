import PermGroupBoolean.Q2nono.DanusTransitive
import PermGroupBoolean.Q2nono.DanusIntransitive
import PermGroupBoolean.Q2nono.Statement

/-!
# Top-level corrected Danus integration

This file joins the same-ground transitive branch to the concrete finite-profile
intransitive branch.  The intransitive input produces `ProfileRecoveryData`, not
the already-assembled `FormalProfileRecovery` endpoint.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntegration

open DanusIntransitive
open DanusTransitive

variable {n : Nat}

/-- The two transitivity predicates used by the corrected branches express the
same action on the original ground. -/
theorem transitiveOn_iff_isPretransitive
    (G : Subgroup (Equiv.Perm (Fin n))) :
    TransitiveOn G ↔ MulAction.IsPretransitive G (Fin n) := by
  constructor
  · intro h
    constructor
    intro i j
    obtain ⟨σ, hσG, hij⟩ := h i j
    exact ⟨⟨σ, hσG⟩, hij⟩
  · intro h i j
    obtain ⟨σ, hij⟩ := h.exists_smul_eq i j
    exact ⟨σ, σ.property, hij⟩

/-- The exact remaining producer on the intransitive side: concrete finite
point-orbit profile data, from which recovery and the no-no map are constructed
in project code. -/
abbrev IntransitiveProfileCompiler :=
  ∀ {m : Nat} [NeZero m] (H : Subgroup (Equiv.Perm (Fin m))),
    H ≠ ⊥ → ActionIntransitive H → Representable H →
    ProfileRecoveryData H (PointOrbitProfile m)

/-- Corrected Danus aggregation for one group.  Both branches conclude the
actual Lean `NoNoRepresentable`; no moved-to-empty surrogate occurs. -/
theorem noNoRepresentable_of_corrected_danus
    (dvs : DallaVoltaSiemonsInput)
    (primitiveCompiler : PrimitiveCompiler)
    (imprimitiveCompiler : ImprimitiveCompiler)
    (intransitiveCompiler : IntransitiveProfileCompiler)
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hNontrivial : G ≠ ⊥) (hRepresentable : Representable G) :
    NoNoRepresentable G := by
  by_cases htrans : TransitiveOn G
  · exact noNoRepresentable_of_transitive dvs primitiveCompiler
      imprimitiveCompiler htrans hNontrivial hRepresentable
  · have hintrans : ActionIntransitive G := by
      exact fun hpre => htrans ((transitiveOn_iff_isPretransitive G).mpr hpre)
    exact intransitive_noNoRepresentable_of_pointOrbitProfileData
      hNontrivial hintrans hRepresentable
      (intransitiveCompiler G hNontrivial hintrans hRepresentable)

/-- Uniform corrected Danus branch producers imply the project top-level Q2
no-no conjecture. -/
theorem q2NonoConjecture_of_corrected_danus
    (dvs : DallaVoltaSiemonsInput)
    (primitiveCompiler : PrimitiveCompiler)
    (imprimitiveCompiler : ImprimitiveCompiler)
    (intransitiveCompiler : IntransitiveProfileCompiler) :
    PermGroupBoolean.Q2nono.Q2NonoConjecture := by
  intro n _ G hNontrivial hRepresentable
  exact noNoRepresentable_of_corrected_danus dvs primitiveCompiler
    imprimitiveCompiler intransitiveCompiler hNontrivial hRepresentable

end DanusIntegration
end BooleanQ2
