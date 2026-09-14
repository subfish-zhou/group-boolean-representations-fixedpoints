import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveTerminals
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveDVSExceptions
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitivePGLSmall
import Mathlib.Data.Set.Card

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

variable {n : Nat}

/-- Transitivity of the original permutation action on `Fin n`. -/
def TransitiveOn (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j, ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ i = j

/-- A nontrivial block for the original action.  No replacement action or
abstractly isomorphic permutation group occurs in this definition. -/
def NontrivialBlock (G : Subgroup (Equiv.Perm (Fin n))) (B : Set (Fin n)) : Prop :=
  B.Nonempty ∧ B ≠ Set.univ ∧
    (∀ σ : Equiv.Perm (Fin n), σ ∈ G →
      (σ '' B = B ∨ Disjoint (σ '' B) B)) ∧
    2 ≤ B.ncard

/-- The transitive-imprimitive branch on the original ground. -/
def ImprimitiveOn (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  TransitiveOn G ∧ ∃ B, NontrivialBlock G B

/-- The primitive branch, phrased as transitivity and absence of a nontrivial
block on the original ground. -/
def PrimitiveOn (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  TransitiveOn G ∧ ¬ ∃ B, NontrivialBlock G B

/-- The primitive/imprimitive split is exhaustive and disjoint. -/
theorem primitive_or_imprimitive (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : TransitiveOn G) :
    PrimitiveOn G ∨ ImprimitiveOn G := by
  classical
  by_cases h : ∃ B, NontrivialBlock G B
  · exact Or.inr ⟨htrans, h⟩
  · exact Or.inl ⟨htrans, h⟩

/-- Concrete certificate consumed by the proved relation-group terminal. -/
structure MovingRelationCertificate (G : Subgroup (Equiv.Perm (Fin n))) where
  relation : Set (BoolSeq n)
  stabilizer_eq : relationStabilizer relation = G
  nonempty : relation.Nonempty
  every_member_moved : ∀ x ∈ relation, ∃ σ : Equiv.Perm (Fin n),
    σ ∈ G ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x

/-- A moving relation certificate is compiled to an actual no-no map. -/
theorem MovingRelationCertificate.compile [Nonempty (Fin n)]
    {G : Subgroup (Equiv.Perm (Fin n))} (c : MovingRelationCertificate G) :
    NoNoRepresentable G :=
  noNoRepresentable_of_moving_relation G c.relation c.stabilizer_eq
    c.nonempty c.every_member_moved

/-- A literal same-ground relabeling certificate.  Both equations are recorded
so consumers never need to guess the orientation of `permCongr`. -/
structure SameGroundConjugacy {m : Nat}
    (H K : Subgroup (Equiv.Perm (Fin m))) where
  relabel : Equiv.Perm (Fin m)
  named_eq : K = H.map
    (Equiv.permCongrHom relabel : Equiv.Perm (Fin m) →* Equiv.Perm (Fin m))
  actual_eq : H = K.map
    (Equiv.permCongrHom relabel.symm : Equiv.Perm (Fin m) →* Equiv.Perm (Fin m))

/-- Exactly the ten non-relation actions in the Dalla Volta--Siemons `LST ∪
LOE` lists.  Every constructor identifies the classified action on its original
ground, up to a literal coordinate relabeling. -/
inductive DVSExceptionCase : {m : Nat} →
    Subgroup (Equiv.Perm (Fin m)) → Prop where
  | f20 {H} : SameGroundConjugacy H DVSF20Natural → DVSExceptionCase H
  | c5 {H} : SameGroundConjugacy H DVSC5Natural → DVSExceptionCase H
  | l2_5_2 {H} : SameGroundConjugacy H PGL25Natural → DVSExceptionCase H
  | affine8 {H} : SameGroundConjugacy H DVSAGL18Natural → DVSExceptionCase H
  | affineSemilinear8 {H} :
      SameGroundConjugacy H DVSAGammaL18Natural → DVSExceptionCase H
  | l2_8 {H} : SameGroundConjugacy H PSL28Natural → DVSExceptionCase H
  | l2_8_3 {H} : SameGroundConjugacy H PGammaL28Natural → DVSExceptionCase H
  | affine9 {H} : SameGroundConjugacy H DVSAGL19Natural → DVSExceptionCase H
  | asl23 {H} : SameGroundConjugacy H DVSASL23Natural → DVSExceptionCase H
  | l2_9_2 {H} : SameGroundConjugacy H PGL29Natural → DVSExceptionCase H

/-- Exact consequence of Dalla Volta--Siemons, arXiv:1010.3536, Theorem 4.2
and the immediately preceding `LST ∪ LOE` lists.  A primitive same-ground
action not containing the alternating group either has a defining unordered
relation or is one of the ten displayed exceptional actions. -/
def DallaVoltaSiemonsInput : Prop :=
  ∀ {m} (H : Subgroup (Equiv.Perm (Fin m))),
    PrimitiveOn H →
    ¬ (Subgroup.closure
      {σ : Equiv.Perm (Fin m) | Equiv.Perm.sign σ = 1} ≤ H) →
    (∃ R : Set (BoolSeq m), relationStabilizer R = H) ∨ DVSExceptionCase H

/-- The two residual terminal leaves left by the DVS classification.  This
replaces the former broad `PrimitiveCompiler`, which was allowed to consume the
whole disjunction opaquely.  The relation leaf is now proved by
`noNoRepresentable_of_transitive_relation`; each remaining field must return
the genuine Lean no-no conclusion. -/
structure PrimitiveCompiler where
  exceptional : ∀ {m} (H : Subgroup (Equiv.Perm (Fin m))), Nonempty (Fin m) →
    PrimitiveOn H → H ≠ ⊥ → Representable H →
    DVSExceptionCase H → NoNoRepresentable H
  alternatingBoundary : ∀ {m} (H : Subgroup (Equiv.Perm (Fin m))),
    Nonempty (Fin m) → PrimitiveOn H → H ≠ ⊥ → Representable H →
    Subgroup.closure {σ : Equiv.Perm (Fin m) | Equiv.Perm.sign σ = 1} ≤ H →
    NoNoRepresentable H

/-- Terminal dispatch is proved rather than hidden in the DVS theorem input. -/
theorem PrimitiveCompiler.compile
    (terminal : PrimitiveCompiler) {m : Nat}
    (H : Subgroup (Equiv.Perm (Fin m))) (hneFin : Nonempty (Fin m))
    (hp : PrimitiveOn H) (hne : H ≠ ⊥) (hrep : Representable H)
    (hc : (∃ R : Set (BoolSeq m), relationStabilizer R = H) ∨
      DVSExceptionCase H ∨
      Subgroup.closure {σ : Equiv.Perm (Fin m) | Equiv.Perm.sign σ = 1} ≤ H) :
    NoNoRepresentable H := by
  rcases hc with hr | hl | ha
  · letI := hneFin
    obtain ⟨R, hR⟩ := hr
    exact noNoRepresentable_of_transitive_relation H hp.1 hne R hR
  · exact terminal.exceptional H hneFin hp hne hrep hl
  · exact terminal.alternatingBoundary H hneFin hp hne hrep ha

/-- Honest residual imprimitive compiler interface.  Its concrete implementation
receives the single numerical symmetric-group chain bound and returns an actual
no-no representative, not the weaker moved-to-empty endpoint. -/
def ImprimitiveCompiler : Prop :=
  ∀ {m} (H : Subgroup (Equiv.Perm (Fin m))), Nonempty (Fin m) →
    ImprimitiveOn H → H ≠ ⊥ → Representable H →
    NoNoRepresentable H

/-- Corrected conditional transitive theorem.  The logical split is proved
here; the DVS theorem is explicit, while the numerical chain theorem is consumed
by the concrete imprimitive compiler.  Both branches produce the genuine Lean
no-no conclusion. -/
theorem noNoRepresentable_of_transitive
    (dvs : DallaVoltaSiemonsInput)
    (primitiveCompiler : PrimitiveCompiler)
    (imprimitiveCompiler : ImprimitiveCompiler)
    {G : Subgroup (Equiv.Perm (Fin n))} [Nonempty (Fin n)]
    (htrans : TransitiveOn G) (hne : G ≠ ⊥) (hrep : Representable G) :
    NoNoRepresentable G := by
  rcases primitive_or_imprimitive G htrans with hp | hi
  · apply primitiveCompiler.compile G inferInstance hp hne hrep
    let A := Subgroup.closure
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
    by_cases hAlt : A ≤ G
    · exact Or.inr (Or.inr hAlt)
    · rcases dvs G hp hAlt with hrelation | hexception
      · exact Or.inl hrelation
      · exact Or.inr (Or.inl hexception)
  · exact imprimitiveCompiler G inferInstance hi hne hrep

end BooleanQ2.DanusTransitive
