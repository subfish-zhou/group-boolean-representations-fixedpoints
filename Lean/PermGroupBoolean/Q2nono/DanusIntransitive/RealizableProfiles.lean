/-
Copyright (c) 2026. Released under Apache 2.0.
-/
import PermGroupBoolean.Q2nono.DanusIntransitive.ProfileLabelRefutation

/-!
# Realizable point-orbit profiles

This file replaces the ambient function space used in the rejected counting
argument by the actual range of `pointOrbitIntersectionProfile`.  A moved
profile additionally carries a realizing row which is moved by the group.
-/

open PermGroupBoolean

namespace BooleanQ2
namespace DanusIntransitive

open BoolSeq

variable {n : Nat}

/-- The finite set of coordinates in the `G`-orbit of `i`. -/
noncomputable def pointOrbitFinset (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (SamePointOrbit G i)

/-- The *actual* finite profile type: the range of the profile map on Boolean
rows.  In particular, every inhabitant carries a realizing row. -/
def RealizablePointOrbitProfile (G : Subgroup (Equiv.Perm (Fin n))) :=
  {p : PointOrbitProfile n // ∃ x : BoolSeq n,
    pointOrbitIntersectionProfile G x = p}

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (RealizablePointOrbitProfile G) := by
  letI : Finite (PointOrbitProfile n) := pointOrbitProfile_finite
  letI : Finite (RealizablePointOrbitProfile G) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    DecidableEq (RealizablePointOrbitProfile G) := Classical.decEq _

/-- A realizable profile is moved when at least one row in its fibre is moved
by an element of `G`. -/
def MovedProfile (G : Subgroup (Equiv.Perm (Fin n))) :=
  {p : RealizablePointOrbitProfile G //
    ∃ (x : BoolSeq n) (κ : G),
      pointOrbitIntersectionProfile G x = p.1 ∧
      x.rightAct (κ : Equiv.Perm (Fin n)) ≠ x}

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (MovedProfile G) := by
  letI : Finite (MovedProfile G) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    DecidableEq (MovedProfile G) := Classical.decEq _

/-- The corrected pigeonhole step.  Selected labels are first mapped to moved
actual profiles; a strict cardinality inequality then gives an omitted moved
profile, rather than an arbitrary value of the ambient function space. -/
theorem exists_movedProfile_not_selected
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Label : Type} [DecidableEq Label]
    (selected : Finset Label) (profileOf : Label → MovedProfile G)
    (hcard : (selected.image profileOf).card < Fintype.card (MovedProfile G)) :
    ∃ p : MovedProfile G, p ∉ selected.image profileOf := by
  have hne : selected.image profileOf ≠ Finset.univ :=
    (Finset.card_lt_iff_ne_univ _).mp hcard
  by_contra h
  push_neg at h
  exact hne (Finset.eq_univ_of_forall h)

/-- A bound on the number of selected labels is enough to choose an omitted
*moved actual* profile; injectivity of the label-to-profile map is not needed. -/
theorem exists_movedProfile_not_selected_of_card_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Label : Type} [DecidableEq Label]
    (selected : Finset Label) (profileOf : Label → MovedProfile G)
    (hcard : selected.card < Fintype.card (MovedProfile G)) :
    ∃ p : MovedProfile G, p ∉ selected.image profileOf := by
  apply exists_movedProfile_not_selected selected profileOf
  exact lt_of_le_of_lt (Finset.card_image_le) hcard

/-- The value of a profile is bounded by the size of the relevant actual point
orbit, not merely by `n`. -/
theorem pointOrbitIntersectionProfile_le_orbitCard
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) (i : Fin n) :
    (pointOrbitIntersectionProfile G x i).val ≤ (pointOrbitFinset G i).card := by
  classical
  change (Finset.univ.filter
      (fun j => SamePointOrbit G i j ∧ x j = true)).card ≤
    (Finset.univ.filter (SamePointOrbit G i)).card
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩

/-- Every nonboundary actual orbit count (strictly between zero and its actual
orbit size) supplies a genuinely moved row. -/
theorem exists_mover_of_profile_count_between
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) (i : Fin n)
    (hpos : 0 < (pointOrbitIntersectionProfile G x i).val)
    (hlt : (pointOrbitIntersectionProfile G x i).val <
      (pointOrbitFinset G i).card) :
    ∃ κ : G, x.rightAct (κ : Equiv.Perm (Fin n)) ≠ x := by
  classical
  let A := Finset.univ.filter
    (fun j => SamePointOrbit G i j ∧ x j = true)
  let O := pointOrbitFinset G i
  have hpval : (pointOrbitIntersectionProfile G x i).val = A.card := rfl
  have hAO : A ⊆ O := by
    intro j hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [O, pointOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj.1
  have hAne : A.Nonempty := Finset.card_pos.mp (hpval ▸ hpos)
  obtain ⟨j, hjA⟩ := hAne
  have hcardAO : A.card < O.card := by simpa [hpval] using hlt
  have hnsub : ¬ O ⊆ A := by
    intro hsub
    exact (Nat.not_lt_of_ge (Finset.card_le_card hsub)) hcardAO
  obtain ⟨k, hkO, hkA⟩ := Finset.not_subset.mp hnsub
  have hj : SamePointOrbit G i j ∧ x j = true := by
    simpa [A] using hjA
  have hkOrbit : SamePointOrbit G i k := by
    simpa [O, pointOrbitFinset] using hkO
  have hxk : x k = false := by
    cases hx : x k with
    | false => rfl
    | true =>
        exfalso
        apply hkA
        simp [A, hkOrbit, hx]
  have hjk : SamePointOrbit G j k :=
    SamePointOrbit.trans G (SamePointOrbit.symm G hj.1) hkOrbit
  obtain ⟨κ, hκ⟩ := hjk
  refine ⟨κ, ?_⟩
  intro hfixed
  have hatj := congrFun hfixed j
  simp only [BoolSeq.rightAct_apply, hκ, hxk, hj.2] at hatj
  cases hatj

/-- Boundary profiles have, on each actual point orbit, either no true entry or
all entries true.  This definition uses the individual orbit sizes. -/
def IsBoundaryProfile (G : Subgroup (Equiv.Perm (Fin n)))
    (p : RealizablePointOrbitProfile G) : Prop :=
  ∀ i, (p.1 i).val = 0 ∨ (p.1 i).val = (pointOrbitFinset G i).card

/-- Every nonboundary realizable profile has a moved realizing row.  This is
the profile-level form needed before the corrected pigeonhole argument. -/
theorem realizableProfile_has_moved_row_of_not_boundary
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : RealizablePointOrbitProfile G) (hp : ¬ IsBoundaryProfile G p) :
    ∃ (x : BoolSeq n) (κ : G),
      pointOrbitIntersectionProfile G x = p.1 ∧
      x.rightAct (κ : Equiv.Perm (Fin n)) ≠ x := by
  classical
  obtain ⟨x, hx⟩ := p.property
  unfold IsBoundaryProfile at hp
  push_neg at hp
  obtain ⟨i, hzero, hfull⟩ := hp
  have hpos : 0 < (pointOrbitIntersectionProfile G x i).val := by
    rw [hx]
    exact Nat.pos_of_ne_zero hzero
  have hle : (pointOrbitIntersectionProfile G x i).val ≤
      (pointOrbitFinset G i).card :=
    pointOrbitIntersectionProfile_le_orbitCard G x i
  have hne : (pointOrbitIntersectionProfile G x i).val ≠
      (pointOrbitFinset G i).card := by
    rw [hx]
    exact hfull
  have hlt : (pointOrbitIntersectionProfile G x i).val <
      (pointOrbitFinset G i).card := Nat.lt_of_le_of_ne hle hne
  obtain ⟨κ, hκ⟩ := exists_mover_of_profile_count_between G x i hpos hlt
  exact ⟨x, κ, hx, hκ⟩

/-- A nonboundary actual profile canonically determines an inhabitant of
`MovedProfile`; no empty fibre can be selected here. -/
noncomputable def movedProfileOfRealizableNonboundary
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : RealizablePointOrbitProfile G) (hp : ¬ IsBoundaryProfile G p) :
    MovedProfile G := by
  let hex := realizableProfile_has_moved_row_of_not_boundary G p hp
  let x := Classical.choose hex
  let hex' := Classical.choose_spec hex
  let κ := Classical.choose hex'
  have hrest := Classical.choose_spec hex'
  exact ⟨p, x, κ, hrest⟩

/-- Hence each realizable profile with a nonboundary coordinate belongs to the
finite moved-profile type. -/
noncomputable def movedProfileOfNonboundary
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) (i : Fin n)
    (hpos : 0 < (pointOrbitIntersectionProfile G x i).val)
    (hlt : (pointOrbitIntersectionProfile G x i).val <
      (pointOrbitFinset G i).card) : MovedProfile G := by
  let p : RealizablePointOrbitProfile G :=
    ⟨pointOrbitIntersectionProfile G x, ⟨x, rfl⟩⟩
  let hex := exists_mover_of_profile_count_between G x i hpos hlt
  let κ := Classical.choose hex
  have hκ := Classical.choose_spec hex
  exact ⟨p, x, κ, rfl, hκ⟩

end DanusIntransitive
end BooleanQ2
