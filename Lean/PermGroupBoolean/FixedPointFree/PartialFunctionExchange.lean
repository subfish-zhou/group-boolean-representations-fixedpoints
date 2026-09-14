/-
# PartialFunctionExchange

A direct global encoding of a selected family as one finite partial function.
There is at most one deterministic value on each source orbit.  We minimize the
*whole graph* stabilizer, not named-label coverage and not a component tag.
-/

import PermGroupBoolean.FixedPointFree.NormalizerOrbitRawCover

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

noncomputable instance activeFixedPointFreeLabelDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n))) : DecidableEq (ActiveFixedPointFreeLabel G) :=
  Classical.decEq _

/-- A finite deterministic `G`-equivariant partial function, represented by its
transitive source-orbit restrictions. -/
abbrev ActivePartialFunction (G : Subgroup (Equiv.Perm (Fin n))) :=
  Finset (ActiveFixedPointFreeLabel G)

/-- Functionality: two selected restrictions cannot use the same source orbit. -/
def PartialFunctionCompatible
    {G : Subgroup (Equiv.Perm (Fin n))} (F : ActivePartialFunction G) : Prop :=
  ∀ α ∈ F, ∀ β ∈ F, α ≠ β → α.source ≠ β.source

/-- The actual whole-graph potential.  It counts bad permutations preserving
both directions of the uncoloured selected graph. -/
noncomputable def partialFunctionStabilizerPotential
    (G : Subgroup (Equiv.Perm (Fin n))) (F : ActivePartialFunction G) : ℕ :=
  (badSelectedUnionAutomorphisms G F.toList).card

private theorem compatible_toList
    {G : Subgroup (Equiv.Perm (Fin n))} {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F) :
    sourceOrbitSeparated F.toList := by
  intro α hα β hβ hne
  exact hF α (by simpa using hα) β (by simpa using hβ) hne

/-- Active labels form a finite type: all data live on the finite Boolean cube;
the remaining structure fields are propositions. -/
noncomputable instance activeFixedPointFreeLabelFinite
    (G : Subgroup (Equiv.Perm (Fin n))) : Finite (ActiveFixedPointFreeLabel G) := by
  let encode : ActiveFixedPointFreeLabel G →
      Set (BoolSeq n) × (BoolSeq n → BoolSeq n) := fun α => (α.source, α.label)
  apply Finite.of_injective encode
  intro α β h
  cases α with
  | mk as al aso asi ast ae af aa =>
    cases β with
    | mk bs bl bso bsi bst be bf ba =>
      change (as, al) = (bs, bl) at h
      have hs : as = bs := congrArg Prod.fst h
      have hl : al = bl := congrArg Prod.snd h
      cases hs
      cases hl
      rfl

/-- A globally minimal nonempty compatible partial function exists.  This is
the promised minimum-stabilizer object; no source/tag supply is assumed. -/
theorem exists_minimal_activePartialFunction
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) :
    ∃ F : ActivePartialFunction G,
      F.Nonempty ∧ PartialFunctionCompatible F ∧
      ∀ E : ActivePartialFunction G, E.Nonempty → PartialFunctionCompatible E →
        partialFunctionStabilizerPotential G F ≤
          partialFunctionStabilizerPotential G E := by
  classical
  letI : Fintype (ActiveFixedPointFreeLabel G) := Fintype.ofFinite _
  let candidates : Finset (ActivePartialFunction G) :=
    Finset.univ.filter fun F => F.Nonempty ∧ PartialFunctionCompatible F
  obtain ⟨α⟩ := nonempty_activeFixedPointFreeLabel_of_ne_bot G hG
  have hcandidates : candidates.Nonempty := by
    refine ⟨{α}, ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.singleton_nonempty, true_and]
    intro a ha b hb hne
    simp only [Finset.mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  obtain ⟨F, hFcand, hmin⟩ := Finset.exists_min_image candidates
    (partialFunctionStabilizerPotential G) hcandidates
  have hFdata : F.Nonempty ∧ PartialFunctionCompatible F := by
    simpa [candidates] using hFcand
  refine ⟨F, hFdata.1, hFdata.2, ?_⟩
  intro E hE hcompat
  exact hmin E (by simp [candidates, hE, hcompat])

/-- Inserting a restriction on a genuinely unused source orbit preserves
functionality.  This is an orbit statement, not a tag/fresh-profile premise. -/
theorem partialFunctionCompatible_insert_of_source_unused
    {G : Subgroup (Equiv.Perm (Fin n))} {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F) (α : ActiveFixedPointFreeLabel G)
    (hUnused : ∀ β ∈ F, α.source ≠ β.source) :
    PartialFunctionCompatible (insert α F) := by
  classical
  intro a ha b hb hab
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hUnused b hb
  · exact fun h => hUnused a ha h.symm
  · exact hF a ha b hb hab

/-- **Minimum partial-function exchange lemma (unused-source case).**  At a
minimum, adjoining any legal active orbit restriction cannot strictly decrease
the whole stabilizer potential. -/
theorem minimal_partialFunction_insert_exchange
    (G : Subgroup (Equiv.Perm (Fin n)))
    {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F)
    (hmin : ∀ E : ActivePartialFunction G, E.Nonempty → PartialFunctionCompatible E →
      partialFunctionStabilizerPotential G F ≤
        partialFunctionStabilizerPotential G E)
    (α : ActiveFixedPointFreeLabel G)
    (hUnused : ∀ β ∈ F, α.source ≠ β.source) :
    partialFunctionStabilizerPotential G F ≤
      partialFunctionStabilizerPotential G (insert α F) := by
  apply hmin
  · exact ⟨α, Finset.mem_insert_self α F⟩
  · exact partialFunctionCompatible_insert_of_source_unused hF α hUnused

/-- Replacing the entire value on one occupied source orbit preserves
functionality provided the replacement conflicts with no other orbit.  The old
orbit is erased as a unit: there is no edge-wise hard deduplication. -/
theorem partialFunctionCompatible_insert_erase
    {G : Subgroup (Equiv.Perm (Fin n))} {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F)
    (old fresh : ActiveFixedPointFreeLabel G)
    (hFresh : ∀ γ ∈ F, γ ≠ old → fresh.source ≠ γ.source) :
    PartialFunctionCompatible (insert fresh (F.erase old)) := by
  intro a ha b hb hab
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hFresh b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  · exact fun h => hFresh a (Finset.mem_of_mem_erase ha)
      (Finset.ne_of_mem_erase ha) h.symm
  · exact hF a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab

/-- **Minimum partial-function exchange lemma (occupied-source case).**  Every
target-consistent whole-orbit replacement has potential at least that of a
global minimum. -/
theorem minimal_partialFunction_replace_exchange
    (G : Subgroup (Equiv.Perm (Fin n)))
    {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F)
    (hmin : ∀ E : ActivePartialFunction G, E.Nonempty → PartialFunctionCompatible E →
      partialFunctionStabilizerPotential G F ≤
        partialFunctionStabilizerPotential G E)
    (old fresh : ActiveFixedPointFreeLabel G)
    (hFresh : ∀ γ ∈ F, γ ≠ old → fresh.source ≠ γ.source) :
    partialFunctionStabilizerPotential G F ≤
      partialFunctionStabilizerPotential G (insert fresh (F.erase old)) := by
  apply hmin
  · exact ⟨fresh, Finset.mem_insert_self fresh _⟩
  · exact partialFunctionCompatible_insert_erase hF old fresh hFresh

/-! ## Unconditional one-source transversal extension

The following update is the genuine exchange operation missing from a raw
`∀ bad, ∃ label` cover.  It never asks whether the witness source is fresh:
it deletes the old value (if any) on exactly that source orbit and inserts the
new witness.  Thus every single bad permutation can be rejected after one
legal source-local edit.  What remains for a full transversal theorem is
precisely simultaneous retention of earlier rejections, not functionality.
-/

/-- Replace the value of a partial function on `α`'s source orbit, leaving all
other source-orbit values untouched. -/
noncomputable def replaceSourceValue
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : ActivePartialFunction G) (α : ActiveFixedPointFreeLabel G) :
    ActivePartialFunction G := by
  classical
  exact insert α (F.filter fun β => β.source ≠ α.source)

/-- Source replacement is always a legal transversal edit. -/
theorem partialFunctionCompatible_replaceSourceValue
    {G : Subgroup (Equiv.Perm (Fin n))} {F : ActivePartialFunction G}
    (hF : PartialFunctionCompatible F) (α : ActiveFixedPointFreeLabel G) :
    PartialFunctionCompatible (replaceSourceValue F α) := by
  classical
  intro a ha b hb hab
  simp only [replaceSourceValue, Finset.mem_insert, Finset.mem_filter] at ha hb
  rcases ha with rfl | ⟨haF, haSource⟩ <;>
    rcases hb with rfl | ⟨hbF, hbSource⟩
  · exact (hab rfl).elim
  · exact fun h => hbSource h.symm
  · exact haSource
  · exact hF a haF b hbF hab

/-- Away from the edited source orbit, replacement changes no membership. -/
theorem mem_replaceSourceValue_iff_of_source_ne
    {G : Subgroup (Equiv.Perm (Fin n))} (F : ActivePartialFunction G)
    (α β : ActiveFixedPointFreeLabel G) (hSource : β.source ≠ α.source) :
    β ∈ replaceSourceValue F α ↔ β ∈ F := by
  classical
  simp only [replaceSourceValue, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | hβ)
    · exact (hSource rfl).elim
    · exact hβ.1
  · intro hβ
    exact Or.inr ⟨hβ, hSource⟩

/-- **One-step source-transversal extension from `KActExact`.**  From every
compatible partial function and every actual bad permutation, one obtains a
nonempty compatible partial function by editing exactly one source orbit, and
the inserted value rejects that bad permutation.  There is no fresh-source,
Hall, exactness, regular-orbit, or minimum-potential premise. -/
theorem KActExact.exists_legal_singleSource_update_cover
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (F : ActivePartialFunction G) (hF : PartialFunctionCompatible F)
    (b : BadPermutation G) :
    ∃ (E : ActivePartialFunction G) (α : ActiveFixedPointFreeLabel G),
      E.Nonempty ∧ PartialFunctionCompatible E ∧ α ∈ E ∧
      ActualLabelCovers α b ∧
      (∀ β : ActiveFixedPointFreeLabel G, β.source ≠ α.source →
        (β ∈ E ↔ β ∈ F)) := by
  obtain ⟨α, hαcovers⟩ := hK.exists_actualLabelCandidate G b
  refine ⟨replaceSourceValue F α, α, ?_,
    partialFunctionCompatible_replaceSourceValue hF α, ?_, hαcovers, ?_⟩
  · exact ⟨α, Finset.mem_insert_self α _⟩
  · exact Finset.mem_insert_self α _
  · intro β hSource
    exact mem_replaceSourceValue_iff_of_source_ne F α β hSource

/-- Zero whole-stabilizer potential is already the unconditional endpoint: the
single deterministic partial function has selected-graph stabilizer `G`, hence
the standard zero-background completion is recoverable. -/
theorem recoverableActiveBaseSelection_of_partialFunctionPotential_eq_zero
    (G : Subgroup (Equiv.Perm (Fin n)))
    (F : ActivePartialFunction G) (hFne : F.Nonempty)
    (hF : PartialFunctionCompatible F)
    (hzero : partialFunctionStabilizerPotential G F = 0) :
    RecoverableActiveBaseSelection G := by
  apply recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
  refine ⟨F.toList, ?_, compatible_toList hF, ?_⟩
  · intro hnil
    exact (Finset.nonempty_iff_ne_empty.mp hFne) (Finset.toList_eq_nil.mp hnil)
  · intro σ hσ
    by_contra hnot
    let b : BadPermutation G := ⟨σ, hσ.1, hnot⟩
    have hb : b ∈ badSelectedUnionAutomorphisms G F.toList := by
      rw [mem_badSelectedUnionAutomorphisms]
      exact ⟨hσ.2.1, hσ.2.2⟩
    have hempty : badSelectedUnionAutomorphisms G F.toList = ∅ :=
      Finset.card_eq_zero.mp hzero
    simpa [hempty] using hb

/-- The direct route is reduced to the sharp statement that the global minimum
has zero potential.  Unlike earlier compilers, the premise mentions neither
caller exactness, conflict freedom, source supply, nor tags. -/
theorem KActExact.recoverable_of_minimalPartialFunction_zero
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (_hK : KActExact G)
    (hMinZero : ∀ F : ActivePartialFunction G,
      F.Nonempty → PartialFunctionCompatible F →
      (∀ E : ActivePartialFunction G, E.Nonempty → PartialFunctionCompatible E →
        partialFunctionStabilizerPotential G F ≤
          partialFunctionStabilizerPotential G E) →
      partialFunctionStabilizerPotential G F = 0) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨F, hFne, hF, hmin⟩ := exists_minimal_activePartialFunction G hG
  exact recoverableActiveBaseSelection_of_partialFunctionPotential_eq_zero
    G F hFne hF (hMinZero F hFne hF hmin)

end PermGroupBoolean.FixedPointFree
