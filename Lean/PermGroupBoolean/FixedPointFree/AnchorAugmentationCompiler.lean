/-
# AnchorAugmentationCompiler — honest fresh-anchor and replacement compilers

The caller supplies only source-orbit and computable relational-incidence
conditions.  In particular, no field says that the union is exact, that every
component is preserved, or that an anchor "breaks all swaps".
-/

import PermGroupBoolean.FixedPointFree.PairwiseIncidenceCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-- Checkable data for adjoining one genuinely fresh label.  Freshness is
literal list freshness; orbit separation and the 16-cell relational colors are
properties of the resulting finite edge family. -/
def FreshIncidenceAnchor
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (anchor : ActiveFixedPointFreeLabel G) : Prop :=
  anchor ∉ labels ∧
  sourceOrbitSeparated (anchor :: labels) ∧
  PairwiseIncidenceSeparated (anchor :: labels)

/-- Augmentation retains the raw cover.  Hence its finite separation property
is monotone, while incidence separation converts preservation of the actual
augmented union into preservation of each label. -/
theorem orbitSeparatedSelectedExact_of_freshIncidenceAnchor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (anchor : ActiveFixedPointFreeLabel G)
    (hFinite : FiniteSeparatingActiveLabelFamily G labels)
    (hAnchor : FreshIncidenceAnchor labels anchor) :
    OrbitSeparatedSelectedExact G := by
  exact orbitSeparatedSelectedExact_of_pairwiseIncidence G (anchor :: labels)
    (by simp) hAnchor.2.1
    (finiteSeparatingActiveLabelFamily_cons G anchor hFinite) hAnchor.2.2

/-- End-to-end augmentation consumer. -/
theorem recoverableActiveBaseSelection_of_freshIncidenceAnchor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (anchor : ActiveFixedPointFreeLabel G)
    (hFinite : FiniteSeparatingActiveLabelFamily G labels)
    (hAnchor : FreshIncidenceAnchor labels anchor) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_freshIncidenceAnchor G labels anchor
      hFinite hAnchor)

/-- Replacement is deliberately distinct from augmentation: coverage must be
re-established for the replacement family rather than inherited by monotonicity.
All four fields are finite/checkable family properties and none asserts the
conclusion about the actual union stabilizer. -/
def IncidenceReplacement
    {G : Subgroup (Equiv.Perm (Fin n))}
    (replacement : List (ActiveFixedPointFreeLabel G)) : Prop :=
  replacement ≠ [] ∧
  sourceOrbitSeparated replacement ∧
  FiniteSeparatingActiveLabelFamily G replacement ∧
  PairwiseIncidenceSeparated replacement

/-- Honest replacement compiler. -/
theorem orbitSeparatedSelectedExact_of_incidenceReplacement
    (G : Subgroup (Equiv.Perm (Fin n)))
    (replacement : List (ActiveFixedPointFreeLabel G))
    (h : IncidenceReplacement replacement) :
    OrbitSeparatedSelectedExact G :=
  orbitSeparatedSelectedExact_of_pairwiseIncidence G replacement
    h.1 h.2.1 h.2.2.1 h.2.2.2

/-- End-to-end replacement consumer. -/
theorem recoverableActiveBaseSelection_of_incidenceReplacement
    (G : Subgroup (Equiv.Perm (Fin n)))
    (replacement : List (ActiveFixedPointFreeLabel G))
    (h : IncidenceReplacement replacement) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_incidenceReplacement G replacement h)

/-- A structure-level compiler from a raw separating family.  Its output is
allowed to choose augmentation or replacement, and the two cases retain their
logically different coverage obligations. -/
inductive AnchorOrReplacementCompilation
    {G : Subgroup (Equiv.Perm (Fin n))}
    (raw : List (ActiveFixedPointFreeLabel G)) : Prop
  | augment (anchor : ActiveFixedPointFreeLabel G)
      (fresh : FreshIncidenceAnchor raw anchor)
  | replace (replacement : List (ActiveFixedPointFreeLabel G))
      (valid : IncidenceReplacement replacement)

/-- The common compiler theorem.  In the augmentation branch raw coverage is
retained; in the replacement branch it is part of the recomputed finite
separation condition. -/
theorem recoverableActiveBaseSelection_of_anchorOrReplacement
    (G : Subgroup (Equiv.Perm (Fin n)))
    (raw : List (ActiveFixedPointFreeLabel G))
    (hRawFinite : FiniteSeparatingActiveLabelFamily G raw)
    (compiled : AnchorOrReplacementCompilation raw) :
    RecoverableActiveBaseSelection G := by
  cases compiled with
  | augment anchor fresh =>
      exact recoverableActiveBaseSelection_of_freshIncidenceAnchor G raw anchor
        hRawFinite fresh
  | replace replacement valid =>
      exact recoverableActiveBaseSelection_of_incidenceReplacement G replacement valid

end PermGroupBoolean.FixedPointFree
