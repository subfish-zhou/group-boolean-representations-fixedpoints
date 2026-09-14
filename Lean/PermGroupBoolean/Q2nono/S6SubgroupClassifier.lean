import PermGroupBoolean.Q2nono.Q2NonoDirect_n6
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import Mathlib.Data.SetLike.Fintype

set_option linter.unusedTactic false

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace S6SubgroupClassifier

/-!
# `S₆` conjugacy-class bridge for the direct n = 6 surface

This module packages the existing `Q2NonoDirect_n6` representative predicate
behind a conjugacy-coverage hypothesis.  It deliberately does not use
the existing open global marker; the unrestricted conclusion below is
conditional on the separate finite coverage certificate.
-/

/-- Mathlib's generic finite-subtype machinery supplies finite subgroups of
the finite group `S₆`. -/
noncomputable def s6SubgroupFintypeInstance : Fintype (Subgroup S6Perm) :=
  inferInstance

noncomputable instance s6SubgroupDecidableEq : DecidableEq (Subgroup S6Perm) :=
  Classical.decEq _

/-- A covered `S₆` conjugacy representative from the current direct library
surface. -/
abbrev S6ConjugacyRepresentative :=
  { H : Subgroup S6Perm // InLibraryConjugacyRepresentative H }

namespace S6ConjugacyRepresentative

/-- The subgroup carried by a representative package. -/
def toSubgroup (w : S6ConjugacyRepresentative) : Subgroup S6Perm :=
  w.1

theorem covered (w : S6ConjugacyRepresentative) :
    InLibraryConjugacyRepresentative w.toSubgroup :=
  w.2

end S6ConjugacyRepresentative

/-- Right-action conjugacy orientation: `G` is the `π⁻¹ * H * π` conjugate of
`H`. -/
def IsConjugate (G H : Subgroup S6Perm) : Prop :=
  ∃ π : S6Perm,
    G = H.map ((MulAut.conj π⁻¹ : MulAut S6Perm) : S6Perm →* S6Perm)

/-- Degree-six spelling of subgroup conjugacy. -/
abbrev IsConjugate_S6 (G H : Subgroup S6Perm) : Prop :=
  IsConjugate G H

theorem isConjugate_refl (G : Subgroup S6Perm) : IsConjugate_S6 G G := by
  refine ⟨1, ?_⟩
  ext σ
  simp

/-! ## Representability transport across conjugacy -/

theorem representable_permCongr {n m : Nat} (e : Fin n ≃ Fin m)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Representable G) :
    Representable
      (G.map (Equiv.permCongrHom e :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))) := by
  rcases hG with ⟨f, hSym⟩
  refine ⟨relabelFunction e f, ?_⟩
  rw [Sym_relabelFunction_eq_map_permCongrHom, hSym]

theorem representable_conjMap {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : Representable G) :
    Representable
      (G.map ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) := by
  simpa [permCongrHom_eq_conj] using representable_permCongr σ G hG

theorem conjugate_map_conj_cancel {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
      Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))).map
      ((MulAut.conj σ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)) = G := by
  ext τ
  constructor
  · intro h
    rcases h with ⟨a, ha, rfl⟩
    rcases ha with ⟨b, hb, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hb
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, ?_, ?_⟩
    · exact ⟨τ, hτ, rfl⟩
    · simp [MulAut.conj_apply, mul_assoc]

theorem representable_of_rightConjugate {n : Nat}
    (G : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hG : Representable
      (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n)))) :
    Representable G := by
  have hback := representable_conjMap
    (G.map ((MulAut.conj σ⁻¹ : MulAut (Equiv.Perm (Fin n))) :
      Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) σ hG
  rw [conjugate_map_conj_cancel G σ] at hback
  exact hback

/-! ## Covered representative bridge -/

theorem NoNoRepresentable_of_conjugate_subgroup_of_representative
    {G : Subgroup S6Perm} (w : S6ConjugacyRepresentative)
    (hconj : IsConjugate_S6 G w.toSubgroup)
    (hGne : G ≠ ⊥) (hRep : Representable G) :
    NoNoRepresentable G := by
  rcases hconj with ⟨π, hπ⟩
  rw [hπ] at hGne hRep ⊢
  have hw_ne : w.toSubgroup ≠ ⊥ := by
    intro hw_bot
    apply hGne
    rw [hw_bot]
    ext σ
    simp
  have hw_rep : Representable w.toSubgroup :=
    representable_of_rightConjugate w.toSubgroup π hRep
  exact NoNoRepresentable_of_conjugate w.toSubgroup π
    (Q2NonoConjecture_at_n_eq_6_for_library_conjugacy_representatives
      w.toSubgroup w.covered hw_ne hw_rep)

/-- Short alias for the round-27c conjugacy closure specialized to covered
`S₆` representatives. -/
theorem NoNoRepresentable_conjugate_closure_S6
    {G : Subgroup S6Perm} (w : S6ConjugacyRepresentative)
    (hconj : IsConjugate_S6 G w.toSubgroup)
    (hGne : G ≠ ⊥) (hRep : Representable G) :
    NoNoRepresentable G :=
  NoNoRepresentable_of_conjugate_subgroup_of_representative w hconj hGne hRep

/-- The finite conjugacy-coverage certificate still needed for the unrestricted
`n = 6` theorem. -/
def S6ConjugacyCoverage : Prop :=
  ∀ G : Subgroup S6Perm,
    ∃ w : S6ConjugacyRepresentative, IsConjugate_S6 G w.toSubgroup

/-- A concrete finite classifier suffices if it returns, for every subgroup, a
covered representative and the conjugator witnessing equality. -/
structure S6ConcreteConjugacyClassifier where
  representative : Subgroup S6Perm → S6ConjugacyRepresentative
  conjugator : Subgroup S6Perm → S6Perm
  correct :
    ∀ G : Subgroup S6Perm,
      G = (representative G).toSubgroup.map
        ((MulAut.conj (conjugator G)⁻¹ : MulAut S6Perm) : S6Perm →* S6Perm)

theorem s6ConjugacyCoverage_of_concreteClassifier
    (C : S6ConcreteConjugacyClassifier) : S6ConjugacyCoverage := by
  intro G
  exact ⟨C.representative G, C.conjugator G, C.correct G⟩

theorem Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered
    (hcovered : S6ConjugacyCoverage) :
    ∀ G : Subgroup S6Perm, G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro G hGne hRep
  rcases hcovered G with ⟨w, hconj⟩
  exact NoNoRepresentable_of_conjugate_subgroup_of_representative
    w hconj hGne hRep

theorem Q2NonoConjecture_at_n_eq_6_true_full_of_s6_conjugacy_covered
    (hcovered : ∀ G : Subgroup S6Perm,
      ∃ w : S6ConjugacyRepresentative, IsConjugate_S6 G w.toSubgroup) :
    ∀ G : Subgroup S6Perm, G ≠ ⊥ → Representable G → NoNoRepresentable G :=
  Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered hcovered

theorem Q2NonoConjecture_at_n_eq_6_true_full_of_s6_subgroup_covered
    (hcovered : S6ConjugacyCoverage) :
    ∀ G : Subgroup S6Perm, G ≠ ⊥ → Representable G → NoNoRepresentable G :=
  Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered hcovered

end S6SubgroupClassifier

export S6SubgroupClassifier
  (S6ConjugacyRepresentative
   IsConjugate
   IsConjugate_S6
   S6ConjugacyCoverage
   S6ConcreteConjugacyClassifier
   NoNoRepresentable_of_conjugate_subgroup_of_representative
   NoNoRepresentable_conjugate_closure_S6
   s6ConjugacyCoverage_of_concreteClassifier
   Q2NonoConjecture_at_n_eq_6_true_full_of_conjugacy_covered
   Q2NonoConjecture_at_n_eq_6_true_full_of_s6_conjugacy_covered
   Q2NonoConjecture_at_n_eq_6_true_full_of_s6_subgroup_covered)

end PermGroupBoolean.Q2nono
