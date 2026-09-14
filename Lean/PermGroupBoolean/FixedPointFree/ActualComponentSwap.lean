/-
# ActualComponentSwap — transport of whole label components

A Venn collision transports one edge.  This file records the strictly finer
notion which transports the complete graph of an actual label.
-/

import PermGroupBoolean.FixedPointFree.VennActualMatching

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- `σ` transports the complete directed graph of `α` onto that of `β`.
Both implications are included: this is equality of components, not the image
of one distinguished edge. -/
def TransportsLabelComponent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, (x, y) ∈ labelGraph α ↔
    (x.rightAct σ, y.rightAct σ) ∈ labelGraph β

/-- **Whole-component transport iff.**  Transporting a label component is
exactly transport of its entire source orbit together with the intertwining
equation at every source point. -/
theorem transportsLabelComponent_iff_source_intertwining
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n)) :
    TransportsLabelComponent α β σ ↔
      (∀ x, x ∈ α.source ↔ x.rightAct σ ∈ β.source) ∧
      (∀ x ∈ α.source,
        (α.label x).rightAct σ = β.label (x.rightAct σ)) := by
  constructor
  · intro h
    constructor
    · intro x
      constructor
      · intro hx
        exact (h x (α.label x)).mp ⟨hx, rfl⟩ |>.1
      · intro hx
        let y := (β.label (x.rightAct σ)).rightAct σ⁻¹
        have hy : y.rightAct σ = β.label (x.rightAct σ) := by
          ext i
          simp [y, BoolSeq.rightAct]
        have hi := (h x y).mpr ⟨hx, hy⟩
        exact hi.1
    · intro x hx
      exact (h x (α.label x)).mp ⟨hx, rfl⟩ |>.2
  · rintro ⟨hsource, hintertwine⟩ x y
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨(hsource x).mp hx, ?_⟩
      dsimp at hy ⊢
      rw [hy]
      exact hintertwine x hx
    · rintro ⟨hx, hy⟩
      have hxα := (hsource x).mpr hx
      refine ⟨hxα, ?_⟩
      have hz : y.rightAct σ = (α.label x).rightAct σ :=
        hy.trans (hintertwine x hxα).symm
      ext i
      have hzi := congrFun hz (σ⁻¹ i)
      simpa [BoolSeq.rightAct] using hzi

/-- Self-transport of a complete component is stronger than the one-sided
`preservesLabel` predicate used by `KActExact`.  In particular a label which
rejects `σ` cannot be transported to itself by `σ`. -/
theorem preservesLabel_of_transportsLabelComponent_self
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n))
    (h : TransportsLabelComponent α α σ) :
    preservesLabel α σ := by
  have hs := (transportsLabelComponent_iff_source_intertwining α α σ).mp h
  exact ⟨fun x hx => (hs.1 x).mp hx,
    fun x hx => (hs.2 x hx).symm⟩

/-- What augmentation of the actual selected union gives *without* a freshness
or normalizer assumption.  If the new label rejects `σ`, but `σ` still
preserves the augmented union, then at least one edge of the new component is
sent into an old component.

This is deliberately pointwise.  Preservation of a union does not say that
all points of a `G`-orbit choose the same old component: an arbitrary
coordinate permutation need not normalize `G`.  Thus this lemma is the exact
unconditional replacement for the invalid inference from union preservation
to whole-component transport. -/
theorem oldComponentEdge_of_rejecting_augmentedUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    (γ : ActiveFixedPointFreeLabel G)
    (labels : List (ActiveFixedPointFreeLabel G))
    (σ : Equiv.Perm (Fin n))
    (hAug : preservesPairwise (selectedGraph (γ :: labels)) σ)
    (hReject : ¬ preservesLabel γ σ) :
    ∃ β ∈ labels, ∃ x ∈ γ.source,
      x.rightAct σ ∈ β.source ∧
      (γ.label x).rightAct σ = β.label (x.rightAct σ) := by
  classical
  by_contra hnone
  push_neg at hnone
  have stay (x : BoolSeq n) (hx : x ∈ γ.source) :
      x.rightAct σ ∈ γ.source ∧
      γ.label (x.rightAct σ) = (γ.label x).rightAct σ := by
    have hedge : (x, γ.label x) ∈ selectedGraph (γ :: labels) :=
      ⟨γ, by simp, hx, rfl⟩
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hAug _ hedge
    by_cases hβγ : β = γ
    · subst β
      exact ⟨hxβ, hyβ.symm⟩
    · have hβold : β ∈ labels := by simpa [hβγ] using hβ
      exact (hnone β hβold x hx hxβ (by simpa using hyβ)).elim
  apply hReject
  exact ⟨fun x hx => (stay x hx).1, fun x hx => (stay x hx).2⟩

/-- A whole-component transporter necessarily transports every chosen edge;
therefore actual component conflict implies Venn-profile collision, but not
conversely. -/
theorem labelVennProfile_eq_of_transportsLabelComponent
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n))
    (h : TransportsLabelComponent α β σ) :
    labelVennProfile α = labelVennProfile β := by
  obtain ⟨x, hx, _⟩ := α.active
  have hs := (transportsLabelComponent_iff_source_intertwining α β σ).mp h
  rw [← edgeVennProfile_eq_labelVennProfile α x hx,
    ← edgeVennProfile_eq_labelVennProfile β (x.rightAct σ) ((hs.1 x).mp hx)]
  exact (edgeVennProfile_rightAct x (α.label x) σ).symm.trans
    (congrArg (fun y => edgeVennProfile (x.rightAct σ, y)) (hs.2 x hx))

/-- Under the normalizer condition, a whole-component transporter conjugates the
`G`-stabilizer of a source point into the `G`-stabilizer of its transported
point.  This is a necessary group-theoretic filter beyond a one-edge Venn
collision. -/
theorem source_stabilizer_conjugacy_of_component_transport
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n))
    (h : TransportsLabelComponent α β σ)
    (hNormalize : ∀ g : Equiv.Perm (Fin n), g ∈ G → σ⁻¹ * g * σ ∈ G)
    (x : BoolSeq n) (hx : x ∈ α.source) :
    x.rightAct σ ∈ β.source ∧
    ∀ g : Equiv.Perm (Fin n), g ∈ G → x.rightAct g = x →
      σ⁻¹ * g * σ ∈ G ∧
      (x.rightAct σ).rightAct (σ⁻¹ * g * σ) = x.rightAct σ := by
  refine ⟨((transportsLabelComponent_iff_source_intertwining α β σ).mp h).1 x |>.mp hx, ?_⟩
  intro g hg hfix
  refine ⟨hNormalize g hg, ?_⟩
  ext i
  simpa [BoolSeq.rightAct] using congrFun hfix (σ i)

/-- A strict obstruction invisible to the Venn profile.  If `α` contains a
2-cycle in its source while `β` contains no source 2-cycle, then equal edge
profiles still do not permit a whole-component swap. -/
theorem sameProfile_not_componentSwap_of_twoCycle_mismatch
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G)
    (_hProfile : labelVennProfile α = labelVennProfile β)
    (x : BoolSeq n) (hx : x ∈ α.source)
    (hαsource : α.label x ∈ α.source)
    (hαtwo : α.label (α.label x) = x)
    (hβnoTwo : ∀ y ∈ β.source, β.label y ∈ β.source →
      β.label (β.label y) ≠ y) :
    ¬ ∃ σ : Equiv.Perm (Fin n), TransportsLabelComponent α β σ := by
  rintro ⟨σ, hσ⟩
  have h := (transportsLabelComponent_iff_source_intertwining α β σ).mp hσ
  let y := x.rightAct σ
  have hy : y ∈ β.source := (h.1 x).mp hx
  have hi₁ := h.2 x hx
  have hy' : β.label y ∈ β.source := by
    rw [← hi₁]
    exact (h.1 (α.label x)).mp hαsource
  apply hβnoTwo y hy hy'
  rw [← hi₁, ← h.2 (α.label x) hαsource, hαtwo]

/-- The true conflict relation: source reuse, or existence of a permutation
transporting the complete component.  Equal Venn profiles alone are not a
conflict. -/
def ActualComponentResourceConflict
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G) : Prop :=
  α.source = β.source ∨
    ∃ σ : Equiv.Perm (Fin n), TransportsLabelComponent α β σ

/-- The finite, genuine whole-component collision signature of a selected
family.  Unlike `labelVennProfile`, membership records an actual complete
source-intertwining witness. -/
noncomputable def badWholeComponentTransporters
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) :
    Finset (BadPermutation G) := by
  classical
  exact Finset.univ.filter fun b =>
    ∃ α ∈ labels, ∃ β ∈ labels,
      TransportsLabelComponent α β b.1

@[simp] theorem mem_badWholeComponentTransporters
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (b : BadPermutation G) :
    b ∈ badWholeComponentTransporters G labels ↔
      ∃ α ∈ labels, ∃ β ∈ labels,
        TransportsLabelComponent α β b.1 := by
  classical
  simp [badWholeComponentTransporters]

/-- The secondary finite potential requested by complete component transport:
its value is the number of bad coordinate permutations which transport at
least one whole selected component to another. -/
noncomputable def wholeComponentTransporterPotential
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : ℕ :=
  (badWholeComponentTransporters G labels).card

/-- A rejecting label contributes no self-collision to the complete transport
signature.  This is the valid part of the proposed saturation argument. -/
theorem rejecting_not_selfComponentTransport
    {G : Subgroup (Equiv.Perm (Fin n))}
    (γ : ActiveFixedPointFreeLabel G) (b : BadPermutation G)
    (hReject : ActualLabelCovers γ b) :
    ¬ TransportsLabelComponent γ γ b.1 := by
  intro hself
  exact hReject (preservesLabel_of_transportsLabelComponent_self γ b.1 hself)

/-- A *contextual* component crossing is what an automorphism of the actual
selected union can really expose: one edge of `α` is carried to an edge whose
source belongs to `β`.  Requiring a pre-existing permutation of whole source
orbits is too strong: an arbitrary coordinate permutation need not normalize
`G`, and can split a `G`-orbit pointwise. -/
def ActualSelectedUnionCrossing
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G))
    (α β : ActiveFixedPointFreeLabel G) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    σ ∈ outsideStab G ∧
    preservesPairwise (selectedGraph labels) σ ∧
    preservesPairwise (selectedGraph labels) σ⁻¹ ∧
    ∃ x, x ∈ α.source ∧ x.rightAct σ ∈ β.source ∧
      (α.label x).rightAct σ = β.label (x.rightAct σ)

/-- Conflict freedom is stated in terms of the actual selected graph.  It
forbids source reuse and precisely the cross-label edge movement that an
automorphism could perform.  In particular, it does not assume that the
caller has already proved that whole `G`-orbits are permuted. -/
def ActualComponentResourceConflictFree
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β →
    α.source ≠ β.source ∧ ¬ ActualSelectedUnionCrossing labels α β

/-- A whole-component collision always causes an old Venn-resource conflict. -/
theorem oldResourceConflict_of_actualComponentResourceConflict
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G)
    (h : ActualComponentResourceConflict α β) :
    ActualLabelResourceConflict α β := by
  rcases h with hsource | ⟨σ, hσ⟩
  · exact Or.inl hsource
  · exact Or.inr (labelVennProfile_eq_of_transportsLabelComponent α β σ hσ)

/-- A contextual crossing also forces equality of the one-edge Venn profiles.
Thus the older profile criterion remains a sufficient (but not necessary)
method for constructing a contextual-conflict-free family. -/
theorem oldResourceConflict_of_actualSelectedUnionCrossing
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (α β : ActiveFixedPointFreeLabel G)
    (h : ActualSelectedUnionCrossing labels α β) :
    ActualLabelResourceConflict α β := by
  rcases h with ⟨σ, _hOutside, _hσ, _hσinv, x, hx, hxβ, hintertwine⟩
  right
  rw [← edgeVennProfile_eq_labelVennProfile α x hx,
    ← edgeVennProfile_eq_labelVennProfile β (x.rightAct σ) hxβ]
  exact (edgeVennProfile_rightAct x (α.label x) σ).symm.trans
    (congrArg (fun y => edgeVennProfile (x.rightAct σ, y)) hintertwine)

/-- The exact set-cover problem using the actual selected-union crossing
relation rather than a caller-supplied component-permutation hypothesis. -/
def ActualComponentLabelSetCover
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  labels ≠ [] ∧ ActualComponentResourceConflictFree labels ∧
    ∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b

/-- Every old Venn-conflict-free cover is contextual-component-conflict-free. -/
theorem actualComponentCover_of_actualVennLabelSetCover
    (G : Subgroup (Equiv.Perm (Fin n)))
    {labels : List (ActiveFixedPointFreeLabel G)}
    (h : ActualVennLabelSetCover G labels) :
    ActualComponentLabelSetCover G labels := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro α hα β hβ hne
  constructor
  · intro heq
    exact h.2.1 α hα β hβ hne (Or.inl heq)
  · intro hcross
    exact h.2.1 α hα β hβ hne
      (oldResourceConflict_of_actualSelectedUnionCrossing α β hcross)

/-- **Automatic whole-component transport.**  The source of truth is the
actual selected graph: preservation supplies, for each source point, some
selected target edge.  Contextual conflict freedom forces that edge to remain
in the same label.  Applying the same argument to `σ⁻¹` gives the reverse
source inclusion.  No assumption that `σ` permutes `G`-orbits is needed. -/
theorem componentTransport_of_selectedGraph_automorphism
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hFree : ActualComponentResourceConflictFree labels)
    {σ : Equiv.Perm (Fin n)}
    (hOutside : σ ∈ outsideStab G)
    (hσ : preservesPairwise (selectedGraph labels) σ)
    (hσinv : preservesPairwise (selectedGraph labels) σ⁻¹)
    (α : ActiveFixedPointFreeLabel G) (hα : α ∈ labels) :
    TransportsLabelComponent α α σ := by
  have forward (τ : Equiv.Perm (Fin n))
      (hτOutside : τ ∈ outsideStab G)
      (hτ : preservesPairwise (selectedGraph labels) τ)
      (hτinv : preservesPairwise (selectedGraph labels) τ⁻¹)
      (x : BoolSeq n) (hx : x ∈ α.source) :
      x.rightAct τ ∈ α.source ∧
        (α.label x).rightAct τ = α.label (x.rightAct τ) := by
    have hedge : (x, α.label x) ∈ selectedGraph labels := ⟨α, hα, hx, rfl⟩
    obtain ⟨β, hβ, hxβ, hyβ⟩ := hτ (x, α.label x) hedge
    have hβα : β = α := by
      by_contra hne
      have hαβ : α ≠ β := fun h => hne h.symm
      have hfree := hFree α hα β hβ hαβ
      exact hfree.2 ⟨τ, hτOutside, hτ, hτinv, x, hx, hxβ, by simpa using hyβ⟩
    subst β
    exact ⟨hxβ, by simpa using hyβ⟩
  apply (transportsLabelComponent_iff_source_intertwining α α σ).mpr
  constructor
  · intro x
    constructor
    · exact fun hx => (forward σ hOutside hσ hσinv x hx).1
    · intro hx
      have hback := forward σ⁻¹ ((outsideStab G).inv_mem hOutside)
        hσinv (by simpa using hσ) (x.rightAct σ) hx
      have heq : (x.rightAct σ).rightAct σ⁻¹ = x := by
        ext i
        simp [BoolSeq.rightAct]
      rw [heq] at hback
      exact hback.1
  · intro x hx
    exact (forward σ hOutside hσ hσinv x hx).2

/-- End-to-end compiler with no component-permutation input.  Whole-component
transport is derived above from the selected graph and the contextual conflict
relation itself. -/
theorem recoverableActiveBaseSelection_of_actualComponentCover
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hCover : ActualComponentLabelSetCover G labels) :
    RecoverableActiveBaseSelection G := by
  rcases hCover with ⟨hNonempty, hConflictFree, hCoverage⟩
  have hFinite : FiniteSeparatingActiveLabelFamily G labels := by
    intro σ hσOutside hPres
    by_contra hσG
    let b : BadPermutation G := ⟨σ, hσOutside, hσG⟩
    obtain ⟨α, hα, hReject⟩ := hCoverage b
    exact hReject (hPres α hα)
  apply recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
  refine ⟨labels, hNonempty, ?_, ?_⟩
  · intro α hα β hβ hne
    exact (hConflictFree α hα β hβ hne).1
  · intro σ hσ
    apply hFinite σ hσ.1
    intro α hα
    have htransport := componentTransport_of_selectedGraph_automorphism
      hConflictFree hσ.1 hσ.2.1 hσ.2.2 α hα
    have ht := (transportsLabelComponent_iff_source_intertwining α α σ).mp htransport
    exact ⟨fun x hx => (ht.1 x).mp hx,
      fun x hx => (ht.2 x hx).symm⟩

end PermGroupBoolean.FixedPointFree
