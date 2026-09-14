/-
# KActExactAdaptiveMarkers

`KActExact` eliminates a universal internal label preserver and supplies a
rejecting label for each particular bad permutation.  It does not say that the
rejecting label is source-compatible or preserves component identity after
insertion.  Those are isolated below as the remaining exchange/selection
conditions; no graph-stabilizer conclusion is used as a field.
-/
import PermGroupBoolean.FixedPointFree.AdaptiveMarkerCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-- `KActExact` directly excludes an outside nonmember preserving every active
label.  This is the formal contradiction behind all restricted-audit failures. -/
theorem KActExact.not_exists_universal_label_preserver
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) :
    ¬ ∃ σ : Equiv.Perm (Fin n),
      σ ∈ outsideStab G ∧ σ ∉ G ∧
      ∀ α : ActiveFixedPointFreeLabel G, preservesLabel α σ := by
  rintro ⟨σ, hOutside, hNotG, hAll⟩
  exact hNotG (hK σ hOutside hAll)

/-- Pointwise form: every bad permutation has an actual label rejecting it. -/
theorem KActExact.exists_label_not_preserved
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (σ : Equiv.Perm (Fin n)) (hOutside : σ ∈ outsideStab G)
    (hNotG : σ ∉ G) :
    ∃ α : ActiveFixedPointFreeLabel G, ¬ preservesLabel α σ := by
  by_contra h
  push_neg at h
  exact hNotG (hK σ hOutside h)

/-- The honest local insertion geometry: fresh/source-separated actual labels
and one-round component identity must both survive insertion. -/
def GuidedInsertionCompatible
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (α : ActiveFixedPointFreeLabel G) : Prop :=
  sourceOrbitSeparated (α :: labels) ∧
  PairwiseIncidenceSeparated (α :: labels)

/-- Remaining *local exchange* condition.  It asks that whenever some actual
label rejects the current bad preserver, one can choose such a label without
losing source separation or component identity.  `KActExact` supplies only the
antecedent witness, not this compatibility choice. -/
def BadPreserverGuidedExchange
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (labels : List (ActiveFixedPointFreeLabel G))
    (σ : Equiv.Perm (Fin n)),
    sourceOrbitSeparated labels → PairwiseIncidenceSeparated labels →
    σ ∈ outsideStab G → σ ∉ G →
    (∃ α : ActiveFixedPointFreeLabel G, ¬ preservesLabel α σ) →
    ∃ α : ActiveFixedPointFreeLabel G,
      ¬ preservesLabel α σ ∧ GuidedInsertionCompatible labels α

/-- Under the explicit exchange condition, the KAct witness can be inserted
while retaining both geometries and eliminating the chosen preserver. -/
theorem KActExact.guided_insertion
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (hExchange : BadPreserverGuidedExchange G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (σ : Equiv.Perm (Fin n))
    (hSource : sourceOrbitSeparated labels)
    (hIdentity : PairwiseIncidenceSeparated labels)
    (hOutside : σ ∈ outsideStab G) (hNotG : σ ∉ G) :
    ∃ α : ActiveFixedPointFreeLabel G,
      ¬ preservesLabel α σ ∧ GuidedInsertionCompatible labels α := by
  apply hExchange labels σ hSource hIdentity hOutside hNotG
  exact hK.exists_label_not_preserved G σ hOutside hNotG

/-- Remaining *global selection* condition.  A compact finite separating list
must be selectable/replacable by one simultaneously retaining finite
separation, source separation, and incidence-based component identity.  This
is stronger than making a separately chosen label reject each bad element. -/
def SourceIdentityGlobalSelection
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] → FiniteSeparatingActiveLabelFamily G labels →
    ∃ selected : List (ActiveFixedPointFreeLabel G),
      selected ≠ [] ∧
      sourceOrbitSeparated selected ∧
      PairwiseIncidenceSeparated selected ∧
      FiniteSeparatingActiveLabelFamily G selected

/-- Finite compactness from `KActExact`, plus exactly the global source/identity
selection condition above, compiles an actual recoverable union. -/
theorem KActExact.recoverable_of_sourceIdentityGlobalSelection
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hK : KActExact G)
    (hSelect : SourceIdentityGlobalSelection G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hNonempty, hFinite⟩ :=
    hK.exists_nonempty_finiteSeparatingActiveLabelFamily G hG
  obtain ⟨selected, hSelectedNonempty, hSource, hIdentity, hSelectedFinite⟩ :=
    hSelect labels hNonempty hFinite
  exact recoverableActiveBaseSelection_of_pairwiseIncidence G selected
    hSelectedNonempty hSource hSelectedFinite hIdentity

end PermGroupBoolean.FixedPointFree
