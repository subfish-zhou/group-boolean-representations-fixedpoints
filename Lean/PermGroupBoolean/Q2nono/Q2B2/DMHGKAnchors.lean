/-
# Q2B2.DMHGKAnchors

Conditional anchors for the opaque DMH and Grech--Kisielewicz exception
predicates used by the Q2B2 certificate layer.
-/

import PermGroupBoolean.Q2nono.Q2B2.Certificates
import PermGroupBoolean.Q2nono.ConcreteBaseCases_SimpleGroups
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

set_option maxHeartbeats 0

namespace PermGroupBoolean.Q2nono.Q2B2.Cert

universe u

/-! ## Concrete positive anchor groups -/

/-- Translation `x ↦ x + 1` on `Fin 5`, used in the concrete affine
`AGL(1,5)` carrier. -/
def DMH_AGL_1_5_translation : Equiv.Perm (Fin 5) :=
  Equiv.swap (0 : Fin 5) 1 *
    Equiv.swap (1 : Fin 5) 2 *
    Equiv.swap (2 : Fin 5) 3 *
    Equiv.swap (3 : Fin 5) 4

/-- Multiplication `x ↦ 2x` on `Fin 5`, a generator of `F_5^*`. -/
def DMH_AGL_1_5_mul2 : Equiv.Perm (Fin 5) :=
  Equiv.swap (1 : Fin 5) 2 *
    Equiv.swap (2 : Fin 5) 4 *
    Equiv.swap (4 : Fin 5) 3

/-- The twenty affine maps `x ↦ 2^a x + b` on `F_5`. -/
def DMH_AGL_1_5_list : List (Equiv.Perm (Fin 5)) :=
  (List.range 5).flatMap (fun b =>
    (List.range 4).map (fun a =>
      DMH_AGL_1_5_translation ^ b * DMH_AGL_1_5_mul2 ^ a))

/-- The concrete `AGL(1,5)` carrier, audited as a finite subgroup. -/
def DMH_AGL_1_5_set : Finset (Equiv.Perm (Fin 5)) :=
  DMH_AGL_1_5_list.toFinset

/-- Concrete `AGL(1,5) ≤ Sym(Fin 5)`. -/
def DMH_AGL_1_5_concrete : Subgroup (Equiv.Perm (Fin 5)) :=
  BooleanQ2.concreteSubgroupOfFinset DMH_AGL_1_5_set
    (by native_decide)
    (BooleanQ2.concrete_mul_mem_of_list_audit
      DMH_AGL_1_5_list (by native_decide))
    (BooleanQ2.concrete_inv_mem_of_list_audit
      DMH_AGL_1_5_list (by native_decide))

instance DMH_AGL_1_5_fintype : Fintype DMH_AGL_1_5_concrete :=
  Fintype.ofFinset DMH_AGL_1_5_set (by intro x; rfl)

theorem DMH_AGL_1_5_set_card :
    DMH_AGL_1_5_set.card = 20 := by
  native_decide

theorem DMH_AGL_1_5_card :
    @Fintype.card DMH_AGL_1_5_concrete DMH_AGL_1_5_fintype = 20 := by
  exact
    (Fintype.card_ofFinset DMH_AGL_1_5_set
      (by intro x; rfl)).trans DMH_AGL_1_5_set_card

theorem DMH_AGL_1_5_pretransitive :
    MulAction.IsPretransitive DMH_AGL_1_5_concrete (Fin 5) := by
  constructor
  intro x y
  change ∃ g : DMH_AGL_1_5_concrete,
    (g : Equiv.Perm (Fin 5)) x = y
  revert x y
  native_decide

theorem DMH_AGL_1_5_preprimitive :
    MulAction.IsPreprimitive DMH_AGL_1_5_concrete (Fin 5) := by
  letI := DMH_AGL_1_5_pretransitive
  exact
    MulAction.IsPreprimitive.of_prime_card
      (G := DMH_AGL_1_5_concrete) (X := Fin 5)
      (by
        simpa [Nat.card_eq_fintype_card] using
          (by decide : Nat.Prime 5))

/-- The only irreducible part of the `AGL(1,5)` DMH anchor after the
concrete finite-group construction: membership in the opaque published
DMH/Seress finite exception predicate. -/
def DMH_AGL_1_5_exception_membership : Prop :=
  InDMHFiniteExceptionList DMH_AGL_1_5_concrete

/-- Repository alias for the concrete six-point projective-line action of
`PSL(2,5) ≃ A_5`. -/
abbrev GK_PSL_2_5_concrete : Subgroup (Equiv.Perm (Fin 6)) :=
  BooleanQ2.PSL_2_5_subgroup

instance GK_PSL_2_5_fintype : Fintype GK_PSL_2_5_concrete :=
  Fintype.ofFinset BooleanQ2.PSL_2_5_set (by intro x; rfl)

theorem GK_PSL_2_5_card :
    @Fintype.card GK_PSL_2_5_concrete GK_PSL_2_5_fintype = 60 := by
  exact
    (Fintype.card_ofFinset BooleanQ2.PSL_2_5_set
      (by intro x; rfl)).trans BooleanQ2.PSL_2_5_set_card

theorem GK_PSL_2_5_two_pretransitive :
    MulAction.IsMultiplyPretransitive GK_PSL_2_5_concrete (Fin 6) 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  change ∃ g : GK_PSL_2_5_concrete,
    (g : Equiv.Perm (Fin 6)) a = c ∧
      (g : Equiv.Perm (Fin 6)) b = d
  revert a b c d
  native_decide

theorem GK_PSL_2_5_preprimitive :
    MulAction.IsPreprimitive GK_PSL_2_5_concrete (Fin 6) := by
  exact
    MulAction.isPreprimitive_of_is_two_pretransitive
      GK_PSL_2_5_two_pretransitive

/-- The only irreducible part of the `PSL(2,5)` GK anchor after the
concrete finite-group construction: membership in the opaque published
GK/DVS Boolean-relation exception predicate. -/
def GK_PSL_2_5_exception_membership : Prop :=
  InGKBooleanRelationExceptionList GK_PSL_2_5_concrete

/-! ## Conditional positive exception anchors -/

/-- Non-degeneracy for the DMH/Seress finite exception list, reduced to
the one remaining opaque membership fact: the concrete affine group
`AGL(1, 5)` acting on five points is assumed to be in the published
exception predicate.

Reference: Devillers, Morgan, Harper, "The distinguishing number of
quasiprimitive and semiprimitive groups", arXiv:1808.08705v2 (2019),
Theorem 1 and the primitive finite exception tables, based on Seress'
primitive regular-set classification. -/
theorem DMH_AGL_1_5_in_exception
    (hException : DMH_AGL_1_5_exception_membership) :
    ∃ (Q : Subgroup (Equiv.Perm (Fin 5))) (hQfin : Fintype Q),
      @Fintype.card Q hQfin = 20 ∧
      MulAction.IsPreprimitive Q (Fin 5) ∧
      InDMHFiniteExceptionList Q := by
  exact
    ⟨DMH_AGL_1_5_concrete, DMH_AGL_1_5_fintype,
      DMH_AGL_1_5_card, DMH_AGL_1_5_preprimitive, hException⟩

/-- Non-degeneracy consequence: the DMH/Seress finite exception list is
not empty.

Reference: this is witnessed by `DMH_AGL_1_5_in_exception`, anchored in
Devillers--Morgan--Harper (2019), Theorem 1 and the finite primitive
exception tables, based on Seress' primitive regular-set classification. -/
theorem DMH_InDMHFiniteExceptionList_nonempty :
    DMH_AGL_1_5_exception_membership →
    ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : DecidableEq Ω₀)
      (Q : Subgroup (Equiv.Perm Ω₀)),
      InDMHFiniteExceptionList Q := by
  intro hException
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    DMH_AGL_1_5_in_exception hException
  exact ⟨Fin 5, inferInstance, inferInstance, Q, hQ⟩

/-- Non-degeneracy consequence: the published DMH/Seress finite exception
list is not empty.

Reference: this is witnessed by `DMH_AGL_1_5_in_exception`, anchored in
Devillers--Morgan--Harper (2019), Theorem 1 and the finite primitive
exception tables, based on Seress' primitive regular-set classification. -/
theorem DMH_InPublishedDMH_nonempty :
    DMH_AGL_1_5_exception_membership →
    ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : DecidableEq Ω₀)
      (Q : Subgroup (Equiv.Perm Ω₀)),
      InPublishedDMHFiniteExceptionList Q := by
  intro hException
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    DMH_AGL_1_5_in_exception hException
  exact ⟨Fin 5, inferInstance, inferInstance, Q, hQ⟩

/-! ## Conditional negative exception anchors -/

/-- Explicit hypothesis shape for the published negative facts about the
DMH/Seress finite exception list. The list predicate is opaque in Lean, so
these exclusions are caller-supplied data rather than project-local axioms. -/
structure DMHExceptionListNegativeHypothesis : Prop where
  top_not_exception :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀],
      ¬ InDMHFiniteExceptionList (⊤ : Subgroup (Equiv.Perm Ω₀))
  alt_not_exception :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀],
      ¬ InDMHFiniteExceptionList (alternatingGroup Ω₀)
  degree_bound :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
      (Q : Subgroup (Equiv.Perm Ω₀)),
        Fintype.card Ω₀ > 32 → ¬ InDMHFiniteExceptionList Q

/-- The full symmetric group is not a DMH/Seress finite-list exception:
it is the first named branch of the primitive distinguishing trichotomy,
not a member of the finite exceptional branch.

Reference: Devillers--Morgan--Harper (2019), Theorem 1, whose primitive
trichotomy separates the symmetric case from the finite exception list
coming from Seress' classification. -/
theorem DMH_top_not_exception
    (hNeg : DMHExceptionListNegativeHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀] :
    ¬ InDMHFiniteExceptionList (⊤ : Subgroup (Equiv.Perm Ω₀)) := by
  exact hNeg.top_not_exception (Ω₀ := Ω₀)

/-- The natural alternating group is not a DMH/Seress finite-list
exception: it is the second named branch of the primitive distinguishing
trichotomy, not a member of the finite exceptional branch.

Reference: Devillers--Morgan--Harper (2019), Theorem 1, whose primitive
trichotomy separates the alternating case from the finite exception list
coming from Seress' classification. -/
theorem DMH_alt_not_exception
    (hNeg : DMHExceptionListNegativeHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀] :
    ¬ InDMHFiniteExceptionList (alternatingGroup Ω₀) := by
  exact hNeg.alt_not_exception (Ω₀ := Ω₀)

/-- The DMH/Seress published finite exception list has no entries above
degree 32.

Reference: Devillers--Morgan--Harper (2019), Theorem 1 and its finite
primitive exception tables, quoting Seress' primitive regular-set
classification; the listed exceptional primitive groups have degree at
most 32. -/
theorem DMH_degree_bound
    (hNeg : DMHExceptionListNegativeHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀]
    (Q : Subgroup (Equiv.Perm Ω₀)) :
    Fintype.card Ω₀ > 32 → ¬ InDMHFiniteExceptionList Q := by
  exact hNeg.degree_bound Q

/-- The explicit DMH primitive-trichotomy hypothesis specializes to the
concrete `AGL(1, 5)` anchor action.  This records that Round 55a's demoted
theorem shape still reaches the same anchored finite primitive example, without
adding a new axiom. -/
theorem DMH_AGL_1_5_trichotomy_of_hypothesis
    (hDMH : DMHPrimitiveTrichotomyHypothesis.{0}) :
    ∃ (Q : Subgroup (Equiv.Perm (Fin 5))) (hQfin : Fintype Q),
      @Fintype.card Q hQfin = 20 ∧
      MulAction.IsPreprimitive Q (Fin 5) ∧
      DMHPrimitiveTrichotomyConclusion (Ω₀ := Fin 5) Q := by
  exact
    ⟨DMH_AGL_1_5_concrete, DMH_AGL_1_5_fintype,
      DMH_AGL_1_5_card, DMH_AGL_1_5_preprimitive,
      hDMH (Ω₀ := Fin 5) DMH_AGL_1_5_concrete
        DMH_AGL_1_5_preprimitive⟩

/-- Non-degeneracy for the Grech--Kisielewicz Boolean-relation exception
list, reduced to the one remaining opaque membership fact: the concrete
`PSL(2, 5)` projective-line action on six points is assumed to be in the
published exception predicate.

Reference: Grech--Kisielewicz, "Subgroups of simple primitive
permutation groups defined by unordered relations", arXiv:1907.06549v3
(2019), Theorem 6.1 / main classification, together with the
Dalla Volta--Siemons Boolean-relation orbit-closure formulation used in
the Q2B2 certificate layer. -/
theorem GK_PSL_2_5_in_exception
    (hException : GK_PSL_2_5_exception_membership) :
    ∃ (Q : Subgroup (Equiv.Perm (Fin 6))) (hQfin : Fintype Q),
      @Fintype.card Q hQfin = 60 ∧
      MulAction.IsPreprimitive Q (Fin 6) ∧
      InGKBooleanRelationExceptionList Q := by
  exact
    ⟨GK_PSL_2_5_concrete, GK_PSL_2_5_fintype,
      GK_PSL_2_5_card, GK_PSL_2_5_preprimitive, hException⟩

/-- Non-degeneracy consequence: the GK Boolean-relation exception list is
not empty.

Reference: this is witnessed by `GK_PSL_2_5_in_exception`, anchored in
Grech--Kisielewicz (2019), Theorem 6.1 / main classification, with the
Dalla Volta--Siemons Boolean-relation orbit-closure formulation. -/
theorem GK_InGKBooleanRelationExceptionList_nonempty :
    GK_PSL_2_5_exception_membership →
    ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : DecidableEq Ω₀)
      (Q : Subgroup (Equiv.Perm Ω₀)),
      InGKBooleanRelationExceptionList Q := by
  intro hException
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    GK_PSL_2_5_in_exception hException
  exact ⟨Fin 6, inferInstance, inferInstance, Q, hQ⟩

/-- Non-degeneracy consequence: the published GK Boolean-relation
exception list is not empty.

Reference: this follows from `GK_PSL_2_5_in_exception` and the existing
`GK_exception_B2_external` identification, anchored in
Grech--Kisielewicz (2019), Theorem 6.1 / main classification, together
with Dalla Volta--Siemons. -/
theorem GK_InPublishedGK_nonempty :
    GK_PSL_2_5_exception_membership →
    ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : DecidableEq Ω₀)
      (Q : Subgroup (Equiv.Perm Ω₀)),
      InPublishedGKBooleanRelationExceptionList Q := by
  intro hException
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    GK_PSL_2_5_in_exception hException
  exact ⟨Fin 6, inferInstance, inferInstance, Q,
    GK_exception_B2_external (Ω₀ := Fin 6) Q hQ⟩

/-- Explicit hypothesis shape for the published negative fact about the
Grech--Kisielewicz / Dalla Volta--Siemons exception list. The list predicate
is opaque in Lean, so this exclusion is caller-supplied data rather than a
project-local axiom. -/
structure GKExceptionListNegativeHypothesis : Prop where
  top_not_exception :
    ∀ {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀],
      ¬ InGKBooleanRelationExceptionList (⊤ : Subgroup (Equiv.Perm Ω₀))

/-- The full symmetric group is not a Grech--Kisielewicz Boolean-relation
exception: it is realized as the automorphism group of the trivial
Boolean set-family `{emptyset, universe}`.

Reference: Grech--Kisielewicz (2019), Theorem 6.1 / main classification,
with the Dalla Volta--Siemons Boolean-relation orbit-closure
formulation separating Boolean-relation groups from the exceptional
case. -/
theorem GK_top_not_exception
    (hNeg : GKExceptionListNegativeHypothesis.{u})
    {Ω₀ : Type u} [Fintype Ω₀] [DecidableEq Ω₀] :
    ¬ InGKBooleanRelationExceptionList (⊤ : Subgroup (Equiv.Perm Ω₀)) := by
  exact hNeg.top_not_exception (Ω₀ := Ω₀)

/-- Sanity check: the DMH/Seress exception-list predicate has both a
witness and a non-witness, so it is neither constantly false nor
constantly true on degree five. -/
theorem DMH_exception_list_nontrivial :
    DMHExceptionListNegativeHypothesis.{0} →
    DMH_AGL_1_5_exception_membership →
    (∃ Q : Subgroup (Equiv.Perm (Fin 5)), InDMHFiniteExceptionList Q) ∧
    ¬ InDMHFiniteExceptionList (⊤ : Subgroup (Equiv.Perm (Fin 5))) := by
  intro hNeg hException
  refine ⟨?_, DMH_top_not_exception hNeg⟩
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    DMH_AGL_1_5_in_exception hException
  exact ⟨Q, hQ⟩

/-- Sanity check: the GK Boolean-relation exception-list predicate has
both a witness and a non-witness, so it is neither constantly false nor
constantly true on degree six. -/
theorem GK_exception_list_nontrivial :
    GKExceptionListNegativeHypothesis.{0} →
    GK_PSL_2_5_exception_membership →
    (∃ Q : Subgroup (Equiv.Perm (Fin 6)), InGKBooleanRelationExceptionList Q) ∧
    ¬ InGKBooleanRelationExceptionList (⊤ : Subgroup (Equiv.Perm (Fin 6))) := by
  intro hNeg hException
  refine ⟨?_, GK_top_not_exception hNeg⟩
  obtain ⟨Q, _hQfin, _hcard, _hprim, hQ⟩ :=
    GK_PSL_2_5_in_exception hException
  exact ⟨Q, hQ⟩

end PermGroupBoolean.Q2nono.Q2B2.Cert
