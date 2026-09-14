/-
# NormalizerOrbitRawCover

`KActExact` chooses one rejecting label on each conjugacy class of actual bad
permutations.  The complete raw cover is then obtained by transporting that
one witness around its class.  Thus neither a one-label finite-separation
hypothesis nor a caller-supplied transitivity hypothesis occurs.
-/

import PermGroupBoolean.FixedPointFree.SourceChangingCoverageClones
import PermGroupBoolean.FixedPointFree.SourceChangingStructuralCounterexample
import PermGroupBoolean.FixedPointFree.ActualComponentSwap
import PermGroupBoolean.FixedPointFree.FixedTargetActiveRichObstruction

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- Conjugacy by the coordinate normalizer, on actual bad permutations. -/
def BadNormalizerConjugate
    (G : Subgroup (Equiv.Perm (Fin n))) (b c : BadPermutation G) : Prop :=
  ∃ (τ : Equiv.Perm (Fin n)) (hτ : CoordinateNormalizer G τ),
    c = conjugateBad G τ hτ b

private theorem conjugateBad_one
    (G : Subgroup (Equiv.Perm (Fin n))) (b : BadPermutation G) :
    conjugateBad G 1 (coordinateNormalizer_one G) b = b := by
  apply Subtype.ext
  simp [conjugateBad]

private theorem conjugateBad_mul
    (G : Subgroup (Equiv.Perm (Fin n)))
    (τ υ : Equiv.Perm (Fin n))
    (hτ : CoordinateNormalizer G τ) (hυ : CoordinateNormalizer G υ)
    (b : BadPermutation G) :
    conjugateBad G τ hτ (conjugateBad G υ hυ b) =
      conjugateBad G (τ * υ) (coordinateNormalizer_mul G τ υ hτ hυ) b := by
  apply Subtype.ext
  simp [conjugateBad, mul_assoc]

private theorem conjugateBad_inv
    (G : Subgroup (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (hτ : CoordinateNormalizer G τ)
    (b : BadPermutation G) :
    conjugateBad G τ⁻¹ (coordinateNormalizer_inv G τ hτ)
        (conjugateBad G τ hτ b) = b := by
  apply Subtype.ext
  simp [conjugateBad, mul_assoc]

/-- Normalizer conjugacy is an equivalence relation. -/
theorem badNormalizerConjugate_equivalence
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Equivalence (BadNormalizerConjugate G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact ⟨1, coordinateNormalizer_one G, (conjugateBad_one G b).symm⟩
  · rintro b c ⟨τ, hτ, rfl⟩
    exact ⟨τ⁻¹, coordinateNormalizer_inv G τ hτ,
      (conjugateBad_inv G τ hτ b).symm⟩
  · rintro b c d ⟨τ, hτ, rfl⟩ ⟨υ, hυ, rfl⟩
    exact ⟨υ * τ, coordinateNormalizer_mul G υ τ hυ hτ,
      (conjugateBad_mul G υ τ hυ hτ b).symm⟩

/-- The finite quotient of bad permutations by normalizer conjugacy. -/
def BadNormalizerOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient ⟨BadNormalizerConjugate G,
    badNormalizerConjugate_equivalence G⟩

noncomputable instance badNormalizerOrbitFinite
    (G : Subgroup (Equiv.Perm (Fin n))) : Finite (BadNormalizerOrbit G) :=
  Quotient.finite _

/-- A canonical (choice-based) bad permutation in an orbit. -/
noncomputable def BadNormalizerOrbit.representative
    {G : Subgroup (Equiv.Perm (Fin n))}
    (q : BadNormalizerOrbit G) : BadPermutation G :=
  Quotient.out q

private theorem representative_related
    {G : Subgroup (Equiv.Perm (Fin n))} (b : BadPermutation G) :
    BadNormalizerConjugate G
      (BadNormalizerOrbit.representative (Quotient.mk _ b)) b := by
  let s : Setoid (BadPermutation G) :=
    ⟨BadNormalizerConjugate G, badNormalizerConjugate_equivalence G⟩
  exact @Quotient.mk_out _ s b

/-- The normalizer carrying the chosen representative of `b`'s orbit to `b`.
Existence is automatic from quotient membership; no transitivity field is
passed by the caller. -/
noncomputable def badOrbitTransporter
    (G : Subgroup (Equiv.Perm (Fin n))) (b : BadPermutation G) :
    Equiv.Perm (Fin n) :=
  Classical.choose (representative_related b)

private theorem badOrbitTransporter_isNormalizer
    (G : Subgroup (Equiv.Perm (Fin n))) (b : BadPermutation G) :
    CoordinateNormalizer G (badOrbitTransporter G b) :=
  Classical.choose (Classical.choose_spec (representative_related b))

private theorem conjugateBad_badOrbitTransporter
    (G : Subgroup (Equiv.Perm (Fin n))) (b : BadPermutation G) :
    b = conjugateBad G (badOrbitTransporter G b)
      (badOrbitTransporter_isNormalizer G b)
      (BadNormalizerOrbit.representative (Quotient.mk _ b)) :=
  Classical.choose_spec (Classical.choose_spec (representative_related b))

/-- `KActExact` chooses one base label per bad conjugacy orbit. -/
noncomputable def BadNormalizerOrbit.baseLabel
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (q : BadNormalizerOrbit G) : ActiveFixedPointFreeLabel G :=
  Classical.choose (hK.exists_actualLabelCandidate G q.representative)

private theorem baseLabel_covers
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (q : BadNormalizerOrbit G) :
    ActualLabelCovers (q.baseLabel G hK) q.representative := by
  exact Classical.choose_spec (hK.exists_actualLabelCandidate G q.representative)

/-- The matched replica assigned to `b`: pull the base label of its conjugacy
orbit back along the inverse of the representative-to-`b` transporter. -/
noncomputable def orbitGroupedMatchedReplica
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (b : BadPermutation G) : ActiveFixedPointFreeLabel G :=
  let τ := badOrbitTransporter G b
  let hτ := badOrbitTransporter_isNormalizer G b
  coordinateConjugateReplica
    (BadNormalizerOrbit.baseLabel G hK
      (Quotient.mk _ b : BadNormalizerOrbit G))
    τ⁻¹ (coordinateNormalizer_inv G τ hτ)

/-- One matched replica for every actual bad permutation.  Orbit grouping is in
its definition: all members of one quotient class use the same base label. -/
noncomputable def orbitGroupedRawCover
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) :
    List (ActiveFixedPointFreeLabel G) := by
  classical
  letI : Fintype (BadPermutation G) := Fintype.ofFinite _
  exact (Finset.univ : Finset (BadPermutation G)).toList.map
    (orbitGroupedMatchedReplica G hK)

/-- Every index is covered by its assigned transported replica. -/
theorem orbitGroupedMatchedReplica_covers
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (b : BadPermutation G) :
    ActualLabelCovers (orbitGroupedMatchedReplica G hK b) b := by
  let τ := badOrbitTransporter G b
  let hτ := badOrbitTransporter_isNormalizer G b
  rw [orbitGroupedMatchedReplica,
    actualLabelCovers_replica_iff_conjugateBad]
  convert baseLabel_covers G hK (Quotient.mk _ b) using 1
  apply Subtype.ext
  have hb := conjugateBad_badOrbitTransporter G b
  have hbval : b.1 = τ *
      (BadNormalizerOrbit.representative (Quotient.mk _ b)).1 * τ⁻¹ :=
    congrArg Subtype.val hb
  change τ⁻¹ * b.1 * (τ⁻¹)⁻¹ = _
  rw [hbval]
  simp [mul_assoc]

/-- The orbit-grouped construction is the finite raw cover promised directly
by `KActExact`; no finite-separating input is used. -/
theorem orbitGroupedRawCover_covers
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) :
    ∀ b : BadPermutation G, ∃ α ∈ orbitGroupedRawCover G hK,
      ActualLabelCovers α b := by
  classical
  intro b
  refine ⟨orbitGroupedMatchedReplica G hK b, ?_,
    orbitGroupedMatchedReplica_covers G hK b⟩
  simp [orbitGroupedRawCover]

/-! ## Profile-tagged augmentation and a strict union potential

Adding an edge component is not monotone for graph automorphisms: a new edge
could be the image of an old edge.  A genuinely fresh Venn profile is an
intrinsic tag which prevents exactly this phenomenon.  The following lemmas do
not assume that the old components have distinct profiles; in particular they
apply at a `unionCrossing`.
-/

/-- The profile of `fresh` is absent from every old component. -/
def FreshVennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (fresh : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, labelVennProfile fresh ≠ labelVennProfile α

/-- A fresh profile makes the old selected union structurally recognizable
inside the augmented union.  This is the missing monotonicity guard: no old
edge can acquire the fresh component as its image. -/
theorem preservesPairwise_selectedGraph_of_cons_of_freshVennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (fresh : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (hFresh : FreshVennProfile fresh labels)
    (σ : Equiv.Perm (Fin n))
    (hAug : preservesPairwise (selectedGraph (fresh :: labels)) σ) :
    preservesPairwise (selectedGraph labels) σ := by
  rintro ⟨x, y⟩ ⟨α, hα, hx, hy⟩
  have hOldInAug : (x, y) ∈ selectedGraph (fresh :: labels) :=
    ⟨α, by simp [hα], hx, hy⟩
  obtain ⟨β, hβ, hxβ, hyβ⟩ := hAug (x, y) hOldInAug
  dsimp at hx hxβ hy hyβ
  have hβne : β ≠ fresh := by
    intro hEq
    subst β
    apply hFresh α hα
    rw [← edgeVennProfile_eq_labelVennProfile fresh (x.rightAct σ) hxβ,
      ← edgeVennProfile_eq_labelVennProfile α x hx]
    have hEdge := edgeVennProfile_rightAct x y σ
    calc
      edgeVennProfile (x.rightAct σ, fresh.label (x.rightAct σ)) =
          edgeVennProfile (x.rightAct σ, y.rightAct σ) := by rw [hyβ]
      _ = edgeVennProfile (x, y) := hEdge
      _ = edgeVennProfile (x, α.label x) := by rw [hy]
  exact ⟨β, by simpa [hβne] using hβ, hxβ, hyβ⟩

/-- Conversely, an automorphism of the augmented union must preserve the
freshly tagged component itself.  Only forward preservation is needed here. -/
theorem preservesLabel_of_preservesPairwise_cons_of_freshVennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (fresh : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (hFresh : FreshVennProfile fresh labels)
    (σ : Equiv.Perm (Fin n))
    (hAug : preservesPairwise (selectedGraph (fresh :: labels)) σ) :
    preservesLabel fresh σ := by
  constructor
  · intro x hx
    have hEdge : (x, fresh.label x) ∈ selectedGraph (fresh :: labels) :=
      ⟨fresh, by simp, hx, rfl⟩
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hAug _ hEdge
    dsimp at hxβ hyβ
    have hβeq : β = fresh := by
      by_contra hne
      have hβold : β ∈ labels := by simpa [hne] using hβ
      apply hFresh β hβold
      rw [← edgeVennProfile_eq_labelVennProfile fresh x hx,
        ← edgeVennProfile_eq_labelVennProfile β (x.rightAct σ) hxβ]
      have hp := edgeVennProfile_rightAct x (fresh.label x) σ
      simpa [hyβ] using hp.symm
    simpa [hβeq] using hxβ
  · intro x hx
    have hEdge : (x, fresh.label x) ∈ selectedGraph (fresh :: labels) :=
      ⟨fresh, by simp, hx, rfl⟩
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hAug _ hEdge
    dsimp at hxβ hyβ
    have hβeq : β = fresh := by
      by_contra hne
      have hβold : β ∈ labels := by simpa [hne] using hβ
      apply hFresh β hβold
      rw [← edgeVennProfile_eq_labelVennProfile fresh x hx,
        ← edgeVennProfile_eq_labelVennProfile β (x.rightAct σ) hxβ]
      have hp := edgeVennProfile_rightAct x (fresh.label x) σ
      simpa [hyβ] using hp.symm
    subst β
    exact hyβ.symm

/-- Actual bad permutations which are automorphisms of the selected union. -/
noncomputable def badSelectedUnionAutomorphisms
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : Finset (BadPermutation G) := by
  classical
  exact Finset.univ.filter (fun b =>
    preservesPairwise (selectedGraph labels) b.1 ∧
    preservesPairwise (selectedGraph labels) b.1⁻¹)

@[simp] theorem mem_badSelectedUnionAutomorphisms
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) (b : BadPermutation G) :
    b ∈ badSelectedUnionAutomorphisms G labels ↔
      preservesPairwise (selectedGraph labels) b.1 ∧
      preservesPairwise (selectedGraph labels) b.1⁻¹ := by
  classical
  simp [badSelectedUnionAutomorphisms]

/-- **Strict tagged descent.**  If `fresh` rejects one current bad union
automorphism and has a new Venn profile, augmentation strictly decreases the
finite set of bad union automorphisms. -/
theorem badSelectedUnionAutomorphisms_cons_card_lt
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (fresh : ActiveFixedPointFreeLabel G)
    (hFresh : FreshVennProfile fresh labels)
    (b : BadPermutation G)
    (hbOld : b ∈ badSelectedUnionAutomorphisms G labels)
    (hbReject : ActualLabelCovers fresh b) :
    (badSelectedUnionAutomorphisms G (fresh :: labels)).card <
      (badSelectedUnionAutomorphisms G labels).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro c hc
    rw [mem_badSelectedUnionAutomorphisms] at hc ⊢
    exact ⟨
      preservesPairwise_selectedGraph_of_cons_of_freshVennProfile
        fresh labels hFresh c.1 hc.1,
      preservesPairwise_selectedGraph_of_cons_of_freshVennProfile
        fresh labels hFresh c.1⁻¹ hc.2⟩
  · intro heq
    have hbNew : b ∈ badSelectedUnionAutomorphisms G (fresh :: labels) :=
      heq.symm ▸ hbOld
    have hpres := preservesLabel_of_preservesPairwise_cons_of_freshVennProfile
      fresh labels hFresh b.1
      ((mem_badSelectedUnionAutomorphisms G (fresh :: labels) b).mp hbNew).1
    exact hbReject hpres

/-- `KActExact` either supplies a profile-fresh strict descent for a given bad
union automorphism, or every label rejecting it is forced into an already used
profile.  This replaces the crossing branch by a finite descent with one
explicit profile-saturation boundary. -/
theorem KActExact.freshVennProfile_descent_or_profileSaturated
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (labels : List (ActiveFixedPointFreeLabel G)) (b : BadPermutation G)
    (hbOld : b ∈ badSelectedUnionAutomorphisms G labels) :
    (∃ fresh : ActiveFixedPointFreeLabel G,
      FreshVennProfile fresh labels ∧
      (badSelectedUnionAutomorphisms G (fresh :: labels)).card <
        (badSelectedUnionAutomorphisms G labels).card) ∨
    ((∃ rejecting : ActiveFixedPointFreeLabel G, ActualLabelCovers rejecting b) ∧
      ∀ fresh : ActiveFixedPointFreeLabel G, ActualLabelCovers fresh b →
        ∃ α ∈ labels, labelVennProfile fresh = labelVennProfile α) := by
  obtain ⟨rejecting, hReject⟩ := hK.exists_actualLabelCandidate G b
  by_cases hex : ∃ fresh : ActiveFixedPointFreeLabel G,
      ActualLabelCovers fresh b ∧ FreshVennProfile fresh labels
  · left
    obtain ⟨fresh, hfreshReject, hfreshProfile⟩ := hex
    exact ⟨fresh, hfreshProfile,
      badSelectedUnionAutomorphisms_cons_card_lt G labels fresh hfreshProfile b
        hbOld hfreshReject⟩
  · right
    refine ⟨⟨rejecting, hReject⟩, ?_⟩
    intro fresh hfresh
    by_contra hnone
    push_neg at hnone
    exact hex ⟨fresh, hfresh, hnone⟩

/-- A source-quotient selection keeps representatives from the raw cover,
uses each source orbit at most once, and retains coverage.  This is the precise
exchange problem left by deduplicating equal-source replicas; no freeness of the
normalizer action is imposed. -/
def RawCoverSourceSelection
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  (∀ α ∈ labels, α ∈ orbitGroupedRawCover G hK) ∧
  sourceOrbitSeparated labels ∧
  (∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b)

/-- The remaining positive obstruction after the universal source-migration
route has been closed negatively by
`v4_no_sourceChangingLabel_X2_to_Y1`: it is false, for an actual Boolean
coordinate action, that an arbitrary target can always be moved to a requested
source.  Consequently `sourceExchange` below is a global coverage-selection
problem, not a missing orbit-extension lemma.  The V4 counterexample does not
refute the total bridge (`v4_sourceChangingFailure_still_recoverable`).

`sourceExchange` says that every source-deduplicated subfamily loses a concrete
bad permutation.  `unionCrossing` gives an actual bad automorphism of a covered,
source-deduplicated union, together with the edge crossing that hides its
failure to preserve one named component. -/
inductive OrbitGroupedRawCoverObstruction
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) : Prop
  | sourceExchange :
      (∀ labels : List (ActiveFixedPointFreeLabel G),
        (∀ α ∈ labels, α ∈ orbitGroupedRawCover G hK) →
        sourceOrbitSeparated labels →
        ∃ b : BadPermutation G,
          ∀ α ∈ labels, ¬ ActualLabelCovers α b) →
      OrbitGroupedRawCoverObstruction G hK
  | unionCrossing
      (labels : List (ActiveFixedPointFreeLabel G))
      (hselection : RawCoverSourceSelection G hK labels)
      (α β : ActiveFixedPointFreeLabel G)
      (hα : α ∈ labels) (hβ : β ∈ labels) (hne : α ≠ β)
      (σ : Equiv.Perm (Fin n))
      (houtside : σ ∈ outsideStab G) (hnotG : σ ∉ G)
      (hσ : preservesPairwise (selectedGraph labels) σ)
      (hσinv : preservesPairwise (selectedGraph labels) σ⁻¹)
      (x : BoolSeq n) (hx : x ∈ α.source)
      (hxβ : x.rightAct σ ∈ β.source)
      (hedge : (α.label x).rightAct σ = β.label (x.rightAct σ)) :
      OrbitGroupedRawCoverObstruction G hK

/-- A `unionCrossing` is not terminal: its concrete permutation is an element of
the finite bad-union-automorphism set, so the profile-tagged theorem either
strictly lowers that set or proves the precise remaining profile saturation.
In particular, no further crossing analysis is needed in the descent case. -/
theorem unionCrossing_profileTaggedDescent_or_profileSaturated
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (α β : ActiveFixedPointFreeLabel G)
    (hα : α ∈ labels) (hβ : β ∈ labels) (hne : α ≠ β)
    (σ : Equiv.Perm (Fin n))
    (houtside : σ ∈ outsideStab G) (hnotG : σ ∉ G)
    (hσ : preservesPairwise (selectedGraph labels) σ)
    (hσinv : preservesPairwise (selectedGraph labels) σ⁻¹)
    (x : BoolSeq n) (hx : x ∈ α.source)
    (hxβ : x.rightAct σ ∈ β.source)
    (hedge : (α.label x).rightAct σ = β.label (x.rightAct σ)) :
    (∃ fresh : ActiveFixedPointFreeLabel G,
      FreshVennProfile fresh labels ∧
      (badSelectedUnionAutomorphisms G (fresh :: labels)).card <
        (badSelectedUnionAutomorphisms G labels).card) ∨
    ((∃ rejecting : ActiveFixedPointFreeLabel G,
        ActualLabelCovers rejecting ⟨σ, houtside, hnotG⟩) ∧
      ∀ fresh : ActiveFixedPointFreeLabel G,
        ActualLabelCovers fresh ⟨σ, houtside, hnotG⟩ →
        ∃ γ ∈ labels,
          labelVennProfile fresh = labelVennProfile γ) := by
  let b : BadPermutation G := ⟨σ, houtside, hnotG⟩
  have hb : b ∈ badSelectedUnionAutomorphisms G labels := by
    rw [mem_badSelectedUnionAutomorphisms]
    exact ⟨hσ, hσinv⟩
  exact hK.freshVennProfile_descent_or_profileSaturated G labels b hb

/-- If profile saturation is ruled out, the old `unionCrossing` branch always
produces strict progress in the finite potential. -/
theorem unionCrossing_strict_descent
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (σ : Equiv.Perm (Fin n))
    (houtside : σ ∈ outsideStab G) (hnotG : σ ∉ G)
    (hσ : preservesPairwise (selectedGraph labels) σ)
    (hσinv : preservesPairwise (selectedGraph labels) σ⁻¹)
    (hNotSaturated : ¬ (∀ fresh : ActiveFixedPointFreeLabel G,
      ActualLabelCovers fresh ⟨σ, houtside, hnotG⟩ →
      ∃ γ ∈ labels, labelVennProfile fresh = labelVennProfile γ)) :
    ∃ fresh : ActiveFixedPointFreeLabel G,
      FreshVennProfile fresh labels ∧
      (badSelectedUnionAutomorphisms G (fresh :: labels)).card <
        (badSelectedUnionAutomorphisms G labels).card := by
  let b : BadPermutation G := ⟨σ, houtside, hnotG⟩
  have hb : b ∈ badSelectedUnionAutomorphisms G labels := by
    rw [mem_badSelectedUnionAutomorphisms]
    exact ⟨hσ, hσinv⟩
  rcases hK.freshVennProfile_descent_or_profileSaturated G labels b hb with
    hdesc | hsat
  · exact hdesc
  · exact (hNotSaturated hsat.2).elim

/-- If there are no bad permutations, any active label supplied by `G ≠ ⊥`
is already recoverable.  Thus nonemptiness of `BadPermutation G` is not an
entry hypothesis. -/
theorem recoverable_of_isEmpty_badPermutation
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥)
    [IsEmpty (BadPermutation G)] : RecoverableActiveBaseSelection G := by
  obtain ⟨α⟩ := nonempty_activeFixedPointFreeLabel_of_ne_bot G hG
  apply recoverableActiveBaseSelection_of_actualComponentCover G [α]
  refine ⟨by simp, ?_, ?_⟩
  · intro γ hγ δ hδ hne
    simp only [List.mem_singleton] at hγ hδ
    exact (hne (hγ.trans hδ.symm)).elim
  · intro b
    exact isEmptyElim b

/-- **Terminal dichotomy.**  From `G ≠ ⊥ + KActExact` alone one either obtains
recoverability, or a positive structural obstruction.  Equal-source duplicates
are handled by selecting representatives; contextual crossings are restricted
to `outsideStab G`, and their permutation is proved to be genuinely outside
`G`.  No source-freeness, crossing-freeness, or nonempty-bad premise remains. -/
theorem KActExact.recoverable_or_orbitGroupedRawCoverObstruction
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (hK : KActExact G) :
    RecoverableActiveBaseSelection G ∨ OrbitGroupedRawCoverObstruction G hK := by
  classical
  cases isEmpty_or_nonempty (BadPermutation G) with
  | inl hempty =>
      letI : IsEmpty (BadPermutation G) := hempty
      exact Or.inl (recoverable_of_isEmpty_badPermutation G hG)
  | inr hbad =>
      by_cases hsel : ∃ labels, RawCoverSourceSelection G hK labels
      · obtain ⟨labels, hraw, hsource, hcover⟩ := hsel
        by_cases hfree : ActualComponentResourceConflictFree labels
        · left
          apply recoverableActiveBaseSelection_of_actualComponentCover G labels
          refine ⟨?_, hfree, hcover⟩
          obtain ⟨b⟩ := hbad
          obtain ⟨α, hα, _⟩ := hcover b
          exact fun he => by simpa [he] using hα
        · right
          simp only [ActualComponentResourceConflictFree] at hfree
          push_neg at hfree
          obtain ⟨α, hα, β, hβ, hne, hfail⟩ := hfree
          have hsne : α.source ≠ β.source := hsource α hα β hβ hne
          have hcross := hfail hsne
          let σ : Equiv.Perm (Fin n) := Classical.choose hcross
          have hcrossData := Classical.choose_spec hcross
          have hout : σ ∈ outsideStab G := hcrossData.1
          have hσ : preservesPairwise (selectedGraph labels) σ := hcrossData.2.1
          have hσinv : preservesPairwise (selectedGraph labels) σ⁻¹ :=
            hcrossData.2.2.1
          have hwitness := hcrossData.2.2.2
          let x : BoolSeq n := Classical.choose hwitness
          have hxdata := Classical.choose_spec hwitness
          have hx : x ∈ α.source := hxdata.1
          have hxβ : x.rightAct σ ∈ β.source := hxdata.2.1
          have hedge : (α.label x).rightAct σ = β.label (x.rightAct σ) :=
            hxdata.2.2
          have hnotG : σ ∉ G := by
            intro hσG
            have hxα : x.rightAct σ ∈ α.source :=
              α.source_invariant x hx σ hσG
            have hsources := activeFixedPointFreeLabel_source_eq_of_mem_mem
              α β hxα hxβ
            exact hsne hsources
          exact OrbitGroupedRawCoverObstruction.unionCrossing labels
            ⟨hraw, hsource, hcover⟩ α β hα hβ hne σ hout hnotG
            hσ hσinv x hx hxβ hedge
      · right
        apply OrbitGroupedRawCoverObstruction.sourceExchange
        intro labels hraw hsource
        by_contra hlose
        push_neg at hlose
        exact hsel ⟨labels, hraw, hsource, hlose⟩

end PermGroupBoolean.FixedPointFree
