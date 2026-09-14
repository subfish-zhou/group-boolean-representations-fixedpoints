/-
# VennActualMatching — conflict-free actual-label set covers

A profile SDR alone forgets which active label realizes a profile and may reuse
one source orbit.  This module keeps the actual label, its source orbit, and its
Venn profile.  Its strengthened matching witness chooses a legal label for
every bad permutation (plus one anchor), injectively in both resource
projections.  That matching is only sufficient: one label may cover several bad
permutations, so the exact object is a conflict-free set cover.
-/

import PermGroupBoolean.FixedPointFree.VennProfileCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- A permutation in `outsideStab G` but not in `G`: exactly a finite-separation
requirement. -/
abbrev BadPermutation (G : Subgroup (Equiv.Perm (Fin n))) :=
  {σ : Equiv.Perm (Fin n) // σ ∈ outsideStab G ∧ σ ∉ G}

/-- `none` is an anchor forcing a nonempty family; `some b` asks that the
chosen actual label exclude the bad permutation `b`. -/
abbrev ActualLabelRequirement (G : Subgroup (Equiv.Perm (Fin n))) :=
  Option (BadPermutation G)

/-- Legality is stated directly on an actual active label.  In particular, it
does not mention a compiled family or any graph exactness predicate. -/
def ActualLabelCandidate (G : Subgroup (Equiv.Perm (Fin n)))
    (r : ActualLabelRequirement G) (α : ActiveFixedPointFreeLabel G) : Prop :=
  match r with
  | none => True
  | some b => ¬ preservesLabel α b.1

/-- The set-cover incidence relation: one actual label may cover any number of
bad permutations. -/
def ActualLabelCovers {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (b : BadPermutation G) : Prop :=
  ¬ preservesLabel α b.1

/-- Two actual candidates conflict precisely when they consume the same source
orbit or the same Venn-profile resource. -/
def ActualLabelResourceConflict {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) : Prop :=
  α.source = β.source ∨ labelVennProfile α = labelVennProfile β

/-- Pairwise independence in the two resource projections.  Equal occurrences
are harmless; the predicate concerns distinct selected actual labels. -/
def ActualLabelResourceConflictFree {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β →
    ¬ ActualLabelResourceConflict α β

/-- The exact finite combinatorial witness needed by the Venn compiler: a
nonempty independent set of actual labels whose coverage union contains every
bad permutation. -/
def ActualVennLabelSetCover (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  labels ≠ [] ∧ ActualLabelResourceConflictFree labels ∧
    ∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b

def ActualVennLabelCover (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ labels, ActualVennLabelSetCover G labels

/-- `KActExact` guarantees local availability for every genuine bad
requirement.  What it does *not* guarantee is a globally compatible choice in
the two resource projections. -/
theorem KActExact.exists_actualLabelCandidate
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (b : BadPermutation G) :
    ∃ α : ActiveFixedPointFreeLabel G, ActualLabelCandidate G (some b) α := by
  by_contra h
  simp [ActualLabelCandidate] at h
  exact b.2.2 (hK b.1 b.2.1 h)

/-- Compactness advances `KActExact` to a genuine finite nonempty coverage
union.  It deliberately does not claim that this raw cover is resource
independent. -/
theorem KActExact.exists_nonempty_actualLabelRawCover
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (hK : KActExact G) :
    ∃ labels : List (ActiveFixedPointFreeLabel G),
      labels ≠ [] ∧
      ∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b := by
  obtain ⟨labels, hne, hsep⟩ :=
    hK.exists_nonempty_finiteSeparatingActiveLabelFamily G hG
  refine ⟨labels, hne, ?_⟩
  intro b
  by_contra h
  push_neg at h
  simp only [ActualLabelCovers, not_not] at h
  exact b.2.2 (hsep b.1 b.2.1 h)

/-- Correct strengthened matching condition.  Candidate membership supplies
coverage, while the two injectivity clauses reserve source orbits and Venn
profiles independently.  This is a three-partite/rainbow matching witness, not
an ordinary SDR on profiles. -/
def ActualVennLabelMatching (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G,
    (∀ r, ActualLabelCandidate G r (choose r)) ∧
    Function.Injective (fun r => (choose r).source) ∧
    Function.Injective (fun r => labelVennProfile (choose r))

/-- The finite family selected by an actual matching witness. -/
noncomputable def actualMatchingLabels
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G) :
    List (ActiveFixedPointFreeLabel G) := by
  letI : Fintype (ActualLabelRequirement G) := Fintype.ofFinite _
  exact Finset.univ.toList.map choose

@[simp] theorem choose_mem_actualMatchingLabels
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G)
    (r : ActualLabelRequirement G) :
    choose r ∈ actualMatchingLabels G choose := by
  classical
  simp [actualMatchingLabels]

/-- Candidate coverage of every bad permutation yields finite separation of the
selected actual labels. -/
theorem finiteSeparating_actualMatchingLabels
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G)
    (hCandidate : ∀ r, ActualLabelCandidate G r (choose r)) :
    FiniteSeparatingActiveLabelFamily G (actualMatchingLabels G choose) := by
  intro σ hσU hPres
  by_contra hσG
  let b : BadPermutation G := ⟨σ, hσU, hσG⟩
  exact hCandidate (some b)
    (hPres (choose (some b)) (choose_mem_actualMatchingLabels G choose (some b)))

/-- Injectivity of the actual source-orbit projection gives source-orbit
separation; it is not inferred from profile injectivity. -/
theorem sourceOrbitSeparated_actualMatchingLabels
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G)
    (hSource : Function.Injective (fun r => (choose r).source)) :
    sourceOrbitSeparated (actualMatchingLabels G choose) := by
  classical
  intro α hα β hβ hne hEq
  simp only [actualMatchingLabels, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and] at hα hβ
  obtain ⟨r, hr⟩ := hα
  obtain ⟨s, hs⟩ := hβ
  subst α
  subst β
  exact hne (congrArg choose (hSource hEq))

/-- Injectivity of the actual profile projection gives the edge-signature
separation needed by the Venn union compiler. -/
theorem vennProfileSeparated_actualMatchingLabels
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G)
    (hProfile : Function.Injective (fun r => labelVennProfile (choose r))) :
    VennProfileSeparated (actualMatchingLabels G choose) := by
  rw [vennProfileSeparated_iff_labelProfiles]
  intro α hα β hβ hEq
  classical
  simp only [actualMatchingLabels, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and] at hα hβ
  obtain ⟨r, hr⟩ := hα
  obtain ⟨s, hs⟩ := hβ
  subst α
  subst β
  exact congrArg choose (hProfile hEq)

/-- The anchor requirement makes the selected family genuinely nonempty. -/
theorem actualMatchingLabels_ne_nil
    (G : Subgroup (Equiv.Perm (Fin n)))
    (choose : ActualLabelRequirement G → ActiveFixedPointFreeLabel G) :
    actualMatchingLabels G choose ≠ [] := by
  intro h
  have hm := choose_mem_actualMatchingLabels G choose none
  rw [h] at hm
  simp at hm

/-- Set-cover coverage, without any exactness premise, is exactly finite
separation. -/
theorem finiteSeparating_of_actualVennLabelSetCover
    (G : Subgroup (Equiv.Perm (Fin n)))
    {labels : List (ActiveFixedPointFreeLabel G)}
    (h : ActualVennLabelSetCover G labels) :
    FiniteSeparatingActiveLabelFamily G labels := by
  intro σ hσU hPres
  by_contra hσG
  let b : BadPermutation G := ⟨σ, hσU, hσG⟩
  obtain ⟨α, hα, hcover⟩ := h.2.2 b
  exact hcover (hPres α hα)

/-- Resource independence gives source-orbit separation. -/
theorem sourceOrbitSeparated_of_resourceConflictFree
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (h : ActualLabelResourceConflictFree labels) :
    sourceOrbitSeparated labels := by
  intro α hα β hβ hne heq
  exact h α hα β hβ hne (Or.inl heq)

/-- Resource independence separately gives Venn-profile separation. -/
theorem vennProfileSeparated_of_resourceConflictFree
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (h : ActualLabelResourceConflictFree labels) :
    VennProfileSeparated labels := by
  rw [vennProfileSeparated_iff_labelProfiles]
  intro α hα β hβ heq
  by_contra hne
  exact h α hα β hβ hne (Or.inr heq)

/-- Exact end-to-end chain from the conflict-free set cover to the genuine
recoverability object. -/
theorem recoverableActiveBaseSelection_of_actualVennLabelCover
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : ActualVennLabelCover G) : RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hne, hfree, hcover⟩ := h
  exact recoverableActiveBaseSelection_of_vennProfile G labels hne
    (sourceOrbitSeparated_of_resourceConflictFree hfree)
    (finiteSeparating_of_actualVennLabelSetCover G ⟨hne, hfree, hcover⟩)
    (vennProfileSeparated_of_resourceConflictFree hfree)

/-- The old per-requirement matching does imply the exact set-cover object. -/
theorem actualVennLabelCover_of_actualVennLabelMatching
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : ActualVennLabelMatching G) : ActualVennLabelCover G := by
  obtain ⟨choose, hCandidate, hSource, hProfile⟩ := h
  let labels := actualMatchingLabels G choose
  have hOrbit := sourceOrbitSeparated_actualMatchingLabels G choose hSource
  have hVenn := vennProfileSeparated_actualMatchingLabels G choose hProfile
  refine ⟨labels, actualMatchingLabels_ne_nil G choose, ?_, ?_⟩
  · intro α hα β hβ hne hconflict
    rcases hconflict with hs | hp
    · exact hOrbit α hα β hβ hne hs
    · exact hne ((vennProfileSeparated_iff_labelProfiles labels).mp hVenn
        α hα β hβ hp)
  · intro b
    exact ⟨choose (some b), choose_mem_actualMatchingLabels G choose (some b),
      hCandidate (some b)⟩

/-- Complete formal chain: an actual legal two-resource matching constructs a
nonempty, finite-separating, source-disjoint, profile-separated label family and
therefore the genuine recoverability object. -/
theorem recoverableActiveBaseSelection_of_actualVennLabelMatching
    (G : Subgroup (Equiv.Perm (Fin n)))
    (h : ActualVennLabelMatching G) : RecoverableActiveBaseSelection G := by
  obtain ⟨choose, hCandidate, hSource, hProfile⟩ := h
  exact recoverableActiveBaseSelection_of_vennProfile G
    (actualMatchingLabels G choose)
    (actualMatchingLabels_ne_nil G choose)
    (sourceOrbitSeparated_actualMatchingLabels G choose hSource)
    (finiteSeparating_actualMatchingLabels G choose hCandidate)
    (vennProfileSeparated_actualMatchingLabels G choose hProfile)

/-! ## A two-requirement obstruction to ordinary Hall -/

/-- Generic simultaneous SDR with two resource projections. -/
def TwoResourceSDR {ι γ ρ κ : Type*} [DecidableEq γ]
    (available : ι → Finset γ) (source : γ → ρ) (profile : γ → κ) : Prop :=
  ∃ choose : ι → γ, (∀ i, choose i ∈ available i) ∧
    Function.Injective (source ∘ choose) ∧
    Function.Injective (profile ∘ choose)

/-- Requirement `false` gets the diagonal pairs; requirement `true` gets the
off-diagonal pairs. -/
def rainbowCounterAvailable : Bool → Finset (Bool × Bool)
  | false => {(false, false), (true, true)}
  | true => {(false, true), (true, false)}

/-- Each requirement separately sees both source resources. -/
def rainbowCounterSources (r : Bool) : Finset Bool :=
  (rainbowCounterAvailable r).image Prod.fst

/-- Each requirement separately sees both profile resources. -/
def rainbowCounterProfiles (r : Bool) : Finset Bool :=
  (rainbowCounterAvailable r).image Prod.snd

/-- Ordinary Hall holds after projecting to source resources. -/
theorem rainbowCounter_sourceHall : ProfileHall rainbowCounterSources := by
  rw [profileHall_iff_profileSDR]
  refine ⟨id, Function.injective_id, ?_⟩
  intro r
  cases r <;> simp [rainbowCounterSources, rainbowCounterAvailable]

/-- Ordinary Hall also holds after projecting to profiles. -/
theorem rainbowCounter_profileHall : ProfileHall rainbowCounterProfiles := by
  rw [profileHall_iff_profileSDR]
  refine ⟨id, Function.injective_id, ?_⟩
  intro r
  cases r <;> simp [rainbowCounterProfiles, rainbowCounterAvailable]

/-- Nevertheless there is no choice injective in both projections.  This
minimal two-requirement parity square is the concrete 3-dimensional/rainbow
matching obstruction missed by either ordinary Hall condition. -/
theorem not_twoResourceSDR_rainbowCounter :
    ¬ TwoResourceSDR rainbowCounterAvailable Prod.fst Prod.snd := by
  rintro ⟨choose, hmem, hSource, hProfile⟩
  have hs : (choose false).1 ≠ (choose true).1 := by
    intro h
    have : false = true := hSource h
    cases this
  have hp : (choose false).2 ≠ (choose true).2 := by
    intro h
    have : false = true := hProfile h
    cases this
  have hfalse := hmem false
  have htrue := hmem true
  simp only [rainbowCounterAvailable, Finset.mem_insert,
    Finset.mem_singleton] at hfalse htrue
  rcases hfalse with hf | hf <;> rcases htrue with ht | ht
  all_goals rw [hf, ht] at hs hp
  all_goals simp at hs hp

/-! ## Why matching is strictly stronger, and why local coverage is insufficient -/

/-- Abstract version of the independent set-cover problem, used only to state
small structural counterexamples without importing graph exactness or a desired
Boolean object. -/
def ResourceSetCover {ι γ ρ κ : Type*}
    (covers : γ → ι → Prop) (source : γ → ρ) (profile : γ → κ) : Prop :=
  ∃ selected : List γ, selected ≠ [] ∧
    (∀ a ∈ selected, ∀ b ∈ selected, a ≠ b →
      source a ≠ source b ∧ profile a ≠ profile b) ∧
    ∀ i, ∃ a ∈ selected, covers a i

/-- The stronger per-requirement choice asks for a fresh pair of resources for
*each* requirement, even when one candidate covers several requirements. -/
def PerRequirementResourceMatching {ι γ ρ κ : Type*}
    (covers : γ → ι → Prop) (source : γ → ρ) (profile : γ → κ) : Prop :=
  ∃ choose : ι → γ, (∀ i, covers (choose i) i) ∧
    Function.Injective (source ∘ choose) ∧
    Function.Injective (profile ∘ choose)

/-- One candidate covers both Boolean requirements. -/
def oneCoversTwo (_ : Unit) (_ : Bool) : Prop := True

/-- Minimal strictness witness: selecting the sole candidate is a resource-free
cover. -/
theorem resourceSetCover_oneCoversTwo :
    ResourceSetCover oneCoversTwo (fun _ : Unit => ()) (fun _ : Unit => ()) := by
  refine ⟨[()], by simp, ?_, ?_⟩
  · intro a ha b hb hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro i
    exact ⟨(), by simp, trivial⟩

/-- But no source-injective per-requirement matching can serve the two distinct
requirements.  Thus matching implies cover, while the converse already fails
with two requirements and one candidate. -/
theorem not_perRequirementResourceMatching_oneCoversTwo :
    ¬ PerRequirementResourceMatching oneCoversTwo
      (fun _ : Unit => ()) (fun _ : Unit => ()) := by
  rintro ⟨choose, _, hSource, _⟩
  have h := hSource (show
    ((fun _ : Unit => ()) ∘ choose) false =
      ((fun _ : Unit => ()) ∘ choose) true by rfl)
  cases h

/-- The smallest conflict-hypergraph obstruction to deriving an independent
cover merely from local nonempty coverage: the two candidates cover disjoint
requirements but consume the same resources. -/
def diagonalCoverage (candidate requirement : Bool) : Prop :=
  candidate = requirement

 theorem diagonalCoverage_locally_nonempty :
    ∀ requirement : Bool, ∃ candidate : Bool,
      diagonalCoverage candidate requirement := by
  intro requirement
  exact ⟨requirement, rfl⟩

 theorem not_resourceSetCover_diagonalCoverage :
    ¬ ResourceSetCover diagonalCoverage
      (fun _ : Bool => ()) (fun _ : Bool => ()) := by
  rintro ⟨selected, _, hfree, hcover⟩
  obtain ⟨a, ha, haCover⟩ := hcover false
  obtain ⟨b, hb, hbCover⟩ := hcover true
  have hab : a ≠ b := by
    intro hab
    exact Bool.noConfusion (haCover.symm.trans (hab.trans hbCover))
  exact (hfree a ha b hb hab).1 rfl

end PermGroupBoolean.FixedPointFree
