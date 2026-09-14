import PermGroupBoolean.Q2nono.DanusIntegration
import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveCompilerConcrete
import PermGroupBoolean.Q2nono.DanusTransitive.AlternatingBoundaryConcrete

/-!
# Conditional top-level Q2nono assembly

This is the faithful top-level endpoint of the corrected Danus argument.  The
intransitive branch and the complete imprimitive dispatcher are project
theorems.  The remaining mathematical inputs are exposed as parameters: the
Dalla Volta--Siemons classification, the single Helfgott--Babai numerical chain
bound used by the concrete profile arguments, and the primitive terminal
compiler.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusQ2NonoConditional

open DanusIntransitive
open DanusTransitive

variable {n : Nat}

/-- Conditional actual-`NoNoRepresentable` assembly for one permutation group.
The transitive branch uses the DVS primitive dispatcher and the concrete total
imprimitive compiler; the nontransitive branch is the corrected direct
intransitive theorem. -/
theorem noNoRepresentable_of_primitiveCompiler
    (HB : HelfgottBabaiSymmetricChainBound)
    (dvs : DallaVoltaSiemonsInput)
    (primitive : PrimitiveCompiler)
    {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    (hne : G ≠ ⊥) (hrep : Representable G) : NoNoRepresentable G := by
  by_cases htrans : TransitiveOn G
  · exact noNoRepresentable_of_transitive dvs primitive
      (ImprimitiveCompilerConcrete HB) htrans hne hrep
  · have hintrans : ActionIntransitive G := by
      intro hpre
      exact htrans
        ((DanusIntegration.transitiveOn_iff_isPretransitive G).mpr hpre)
    exact intransitive_q2nono_of_HB HB hne hintrans hrep

/-- The project `Q2NonoConjecture`, conditional only on the explicitly listed
literature inputs and the primitive terminal compiler. -/
theorem q2nono_of_primitiveCompiler
    (HB : HelfgottBabaiSymmetricChainBound)
    (dvs : DallaVoltaSiemonsInput)
    (primitive : PrimitiveCompiler) :
    PermGroupBoolean.Q2nono.Q2NonoConjecture := by
  intro n _ G hne hrep
  exact noNoRepresentable_of_primitiveCompiler HB dvs primitive hne hrep

/-- Faithful top-level endpoint with all primitive compiler terminals,
including the alternating boundary, proved internally. -/
theorem q2nono_of_literatureInputs
    (HB : HelfgottBabaiSymmetricChainBound)
    (dvs : DallaVoltaSiemonsInput) :
    PermGroupBoolean.Q2nono.Q2NonoConjecture :=
  q2nono_of_primitiveCompiler HB dvs
    PrimitiveCompilerOfLiteratureInputs

end BooleanQ2.DanusQ2NonoConditional
