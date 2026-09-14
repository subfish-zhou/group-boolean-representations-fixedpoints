import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.Statement

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- An ordinary Boolean relation group is literally the stabilizer of some
Boolean relation on the same `Fin n` carrier. -/
def IsBooleanRelationGroup {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ R : Set (BoolSeq n), relationStabilizer R = G

/-- Every ordinary Boolean relation group inherits the direct primitive-relation
fixed-point-free witness `relationDirectFPF R`. -/
theorem booleanRelationGroup_fpfRepresentable [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRelation : IsBooleanRelationGroup G) : FPFRepresentable G := by
  rcases hRelation with ⟨R, hR⟩
  exact FPFRepresentable_of_relationStabilizer_eq hR

private theorem neZero_of_subgroup_ne_bot
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) : NeZero n := by
  refine ⟨fun hn => ?_⟩
  subst n
  exact hG (Subsingleton.elim G ⊥)

/-- Publication-facing ordinary-relation branch of the Q2 contract.  As in the
cyclic branch, the public nontrivial/representable premise is accepted but only
nontriviality is needed to discharge the direct route. -/
theorem booleanRelationGroup_q2fpf
    {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (hRelation : IsBooleanRelationGroup G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro hQ2
  letI : NeZero n := neZero_of_subgroup_ne_bot hQ2.1
  exact booleanRelationGroup_fpfRepresentable hRelation

end PermGroupBoolean.Q2fpf

namespace PermGroupBoolean

open BooleanQ2

/-- Backward-compatible project-facing certificate name. -/
def OrdinaryRelationCertificate {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ R : Set (BoolSeq n), Q2fpf.relationStabilizer R = G

/-- Backward-compatible ordinary-relation consumer. -/
theorem fpfRepresentable_of_ordinaryRelationCertificate [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hCert : OrdinaryRelationCertificate G) :
    FPFRepresentable G := by
  exact Q2fpf.booleanRelationGroup_fpfRepresentable hCert

end PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- Q2fpf-routing hypothesis: every nontrivial representable group comes with
an ordinary Boolean relation witness. -/
def OrdinaryRelationQ2fpfRoutingHypothesis : Prop :=
  ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
    G ≠ ⊥ → Representable G → PermGroupBoolean.OrdinaryRelationCertificate G

/-- Route Q2fpf through ordinary Boolean relation witnesses only. -/
theorem q2fpf_of_ordinaryRelationRouting
    (hRoute : OrdinaryRelationQ2fpfRoutingHypothesis) :
    Q2FpfConjecture := by
  intro n _ G hG_nontrivial hRep
  exact PermGroupBoolean.fpfRepresentable_of_ordinaryRelationCertificate
    (hRoute G hG_nontrivial hRep)

end PermGroupBoolean.Q2fpf
