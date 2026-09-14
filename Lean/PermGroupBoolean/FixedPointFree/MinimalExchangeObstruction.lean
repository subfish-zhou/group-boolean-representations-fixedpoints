/-
# MinimalExchangeObstruction — source-conflict exchange has no abstract descent

`KActExact` gives, for each bad permutation, some active label which it does
not preserve.  The following two-by-two model isolates exactly that quantifier
pattern.  Both labels have the same source orbit; each is the unique witness
against one of two bad permutations.  Thus the full family separates all bad
permutations, but every source-compatible family loses coverage.

This is not claimed to be a Boolean-action counterexample.  It is a sharp
obstruction to deriving the requested exchange step from compactness,
source-orbit data, and preservation coverage alone: a Boolean proof must add a
new label-supply theorem correlating witnesses on a colliding source orbit.
-/

import PermGroupBoolean.FixedPointFree.KActFiniteCompactness

namespace PermGroupBoolean.FixedPointFree

namespace MinimalExchangeObstruction

/-- Two abstract active labels and two abstract bad permutations. -/
abbrev ToyLabel := Fin 2
abbrev ToyBad := Fin 2
abbrev ToySource := Fin 1

/-- The labels collide on their (single) source orbit. -/
def source (_ : ToyLabel) : ToySource := 0

/-- Label `i` excludes exactly bad permutation `i`.  This is the direct
abstract analogue of `¬ preservesLabel α σ`. -/
def excludes (label : ToyLabel) (bad : ToyBad) : Prop := label = bad

/-- A bad permutation preserves the actual selected union exactly when no
selected component excludes it.  This makes actual-union automorphisms
explicit rather than adding an `exact` field. -/
def preservesSelectedUnion (family : Finset ToyLabel) (bad : ToyBad) : Prop :=
  ∀ label ∈ family, ¬ excludes label bad

/-- Source compatibility says that a selected family has at most one label on
any source orbit. -/
def SourceCompatible (family : Finset ToyLabel) : Prop :=
  ∀ a ∈ family, ∀ b ∈ family, source a = source b → a = b

/-- The full label reservoir has the `KActExact` quantifier pattern: every bad
permutation is excluded by an available label. -/
theorem reservoir_separates_every_bad :
    ∀ bad : ToyBad, ∃ label : ToyLabel, excludes label bad := by
  intro bad
  exact ⟨bad, rfl⟩

/-- The finite compactness family also covers every bad permutation. -/
theorem full_family_has_no_bad_union_preserver :
    ∀ bad : ToyBad, ¬ preservesSelectedUnion Finset.univ bad := by
  intro bad h
  exact h bad (Finset.mem_univ bad) rfl

/-- The compactness family has a genuine source collision. -/
theorem full_family_not_sourceCompatible :
    ¬ SourceCompatible (Finset.univ : Finset ToyLabel) := by
  intro h
  have h01 : (0 : ToyLabel) = 1 :=
    h 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) rfl
  exact Fin.zero_ne_one h01

/-- Sharp obstruction: every source-compatible selected family leaves an
actual-union automorphism among the two bad permutations.  Hence no
augmentation/replacement descent based only on these data can both remove the
source collision and retain coverage of all bad permutations. -/
theorem sourceCompatible_has_bad_union_preserver
    (family : Finset ToyLabel) (hCompatible : SourceCompatible family) :
    ∃ bad : ToyBad, preservesSelectedUnion family bad := by
  by_cases h0 : (0 : ToyLabel) ∈ family
  · refine ⟨1, ?_⟩
    intro label hlabel hexcludes
    have hlabel0 : label = 0 :=
      hCompatible label hlabel 0 h0 rfl
    have hlabel1 : label = 1 := hexcludes
    exact Fin.zero_ne_one (hlabel0.symm.trans hlabel1)
  · refine ⟨0, ?_⟩
    intro label hlabel hexcludes
    exact h0 (hexcludes ▸ hlabel)

/-- In particular, deleting either colliding label destroys the unique
coverage of its corresponding bad permutation.  This is the local failure
mode that a valid Boolean exchange lemma must rule out. -/
theorem erase_loses_coverage (label : ToyLabel) :
    preservesSelectedUnion (Finset.univ.erase label) label := by
  intro other hother hexcludes
  exact (Finset.mem_erase.mp hother).1 hexcludes

end MinimalExchangeObstruction

end PermGroupBoolean.FixedPointFree
