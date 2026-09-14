import PermGroupBoolean.Q2nono.DanusTransitive.Interfaces
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveDVSExceptions
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveAffine8
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitivePGLSmall
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open PermGroupBoolean.Q2nono

/-- Representability transports in the forward direction of a coordinate
relabeling.  This is the representability half of the already proved symmetry
calculation used by `NoNoRepresentable_permCongr`. -/
theorem Representable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Representable G) :
    Representable
      (G.map (Equiv.permCongrHom e : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))) := by
  rcases hG with ⟨f, hf⟩
  exact ⟨relabelFunction e f, Sym_relabelFunction_eq_map_permCongrHom e f ▸
    congrArg (fun L => L.map
      (Equiv.permCongrHom e : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))) hf⟩

/-- Move representability from the classified action to its named same-ground
model. -/
theorem SameGroundConjugacy.representable_named {m : Nat}
    {H K : Subgroup (Equiv.Perm (Fin m))} (c : SameGroundConjugacy H K)
    (hH : Representable H) : Representable K := by
  rw [c.named_eq]
  exact Representable_permCongr c.relabel H hH

/-- Move a no-no terminal for the named model back to the classified action. -/
theorem SameGroundConjugacy.noNo_actual {m : Nat}
    {H K : Subgroup (Equiv.Perm (Fin m))} (c : SameGroundConjugacy H K)
    (hK : NoNoRepresentable K) : NoNoRepresentable H := by
  rw [c.actual_eq]
  exact NoNoRepresentable_permCongr c.relabel.symm K hK

/-- Compile one named terminal through a same-ground conjugacy certificate. -/
theorem SameGroundConjugacy.compile {m : Nat}
    {H K : Subgroup (Equiv.Perm (Fin m))} (c : SameGroundConjugacy H K)
    (terminal : Representable K → NoNoRepresentable K)
    (hH : Representable H) : NoNoRepresentable H :=
  c.noNo_actual (terminal (c.representable_named hH))

/-- Concrete dispatcher for exactly one of the ten DVS exceptions. -/
theorem noNoRepresentable_of_dvsExceptionCase
    {m : Nat} {H : Subgroup (Equiv.Perm (Fin m))} (hc : DVSExceptionCase H)
    (hrep : Representable H) : NoNoRepresentable H := by
  cases hc with
  | f20 c => exact c.compile DVSF20_actual_exception_terminal hrep
  | c5 c => exact c.compile DVSC5_actual_exception_terminal hrep
  | l2_5_2 c => exact c.compile PGL25_actual_listed_terminal hrep
  | affine8 c => exact c.compile DVSAGL18_actual_exception_terminal hrep
  | affineSemilinear8 c =>
      exact c.compile DVSAGammaL18_actual_exception_terminal hrep
  | l2_8 c => exact c.compile PSL28_actual_listed_terminal hrep
  | l2_8_3 c => exact c.compile PGammaL28_actual_listed_terminal hrep
  | affine9 c => exact c.compile DVSAGL19_actual_exception_terminal hrep
  | asl23 c => exact c.compile DVSASL23_actual_exception_terminal hrep
  | l2_9_2 c => exact c.compile PGL29_actual_listed_terminal hrep

/-- The exact alternating-containing boundary interface.  Its structural
reduction to a narrow published input lives in `AlternatingBoundaryConcrete`,
separately from the DVS classifier. -/
def AlternatingBoundaryLiteratureHypothesis : Prop :=
  ∀ {m} (H : Subgroup (Equiv.Perm (Fin m))), Nonempty (Fin m) →
    PrimitiveOn H → H ≠ ⊥ → Representable H →
    Subgroup.closure {σ : Equiv.Perm (Fin m) | Equiv.Perm.sign σ = 1} ≤ H →
    NoNoRepresentable H

end BooleanQ2.DanusTransitive
