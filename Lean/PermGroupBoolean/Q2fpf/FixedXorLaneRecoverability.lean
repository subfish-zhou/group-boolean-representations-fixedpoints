import PermGroupBoolean.Q2fpf.XorOffsetVennClassifier

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BoolSeq
open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- The actual fixed-XOR lane map `X ↦ X ⊕ Z` on Boolean sequences. -/
abbrev fixedXorLaneMap (z : BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => BoolSeq.xor x z

@[simp] theorem fixedXorLaneMap_apply
    (x z : BoolSeq n) :
    fixedXorLaneMap z x = BoolSeq.xor x z := rfl

/-- XOR by a fixed offset is an involution. -/
theorem fixedXorLaneMap_involutive
    (z : BoolSeq n) :
    Function.Involutive (fixedXorLaneMap z) := by
  intro x
  exact BoolSeq.xor_involutive_right x z

/-- Hence the fixed-XOR lane map is bijective. -/
theorem fixedXorLaneMap_bijective
    (z : BoolSeq n) :
    Function.Bijective (fixedXorLaneMap z) := by
  exact BoolSeq.xor_right_bijective z

/-- On `outsideStab G`, a fully-fixed XOR lane commutes with the project action. -/
theorem fixedXorLaneMap_rightAct_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (x z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    (fixedXorLaneMap z x).rightAct σ = fixedXorLaneMap z (x.rightAct σ) := by
  simpa [fixedXorLaneMap] using
    BoolSeq.xor_rightAct_of_mem_outsideStab x z hz hσ

/-- Transport one active label along the fully-fixed XOR lane `X ↦ X ⊕ Z`. -/
abbrev fixedXorLaneTransport
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    ActiveFPFLabel G :=
  xorOffsetActiveLabel α z hz

@[simp] theorem fixedXorLaneTransport_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    (fixedXorLaneTransport α z hz).source = xorOffsetSource α z := rfl

@[simp] theorem fixedXorLaneTransport_label_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z x : BoolSeq n) (hz : z ∈ fullyFixed G) :
    (fixedXorLaneTransport α z hz).label x =
      BoolSeq.xor (α.label (BoolSeq.xor x z)) z := rfl

/-- Transported label-graph edges are exactly the pairwise XOR-images of the
original label graph. -/
theorem labelGraph_fixedXorLaneTransport_eq_pairXorOffsetImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    labelGraph (fixedXorLaneTransport α z hz) =
      pairXorOffsetImage (labelGraph α) z :=
  labelGraph_xorOffsetActiveLabel_eq_pairXorOffsetImage α z hz

/-- Transport does not change the attached graph stabilizer. -/
theorem activeLabelStab_fixedXorLaneTransport_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    activeLabelStab (fixedXorLaneTransport α z hz) = activeLabelStab α :=
  activeLabelStab_xorOffsetActiveLabel_eq α z hz

/-- A concrete finite family of fixed-XOR lane transports of one base label. -/
abbrev fixedXorLaneLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G}) :
    List (ActiveFPFLabel G) :=
  xorOffsetRelocatedLabels α offsets

@[simp] theorem fixedXorLaneLabels_nil
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    fixedXorLaneLabels α [] = [] := rfl

@[simp] theorem fixedXorLaneLabels_cons
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (z : {z : BoolSeq n // z ∈ fullyFixed G})
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G}) :
    fixedXorLaneLabels α (z :: offsets) =
      fixedXorLaneTransport α z.1 z.2 :: fixedXorLaneLabels α offsets := rfl

theorem fixedXorLaneLabels_ne_nil_of_offsets_ne_nil
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {offsets : List {z : BoolSeq n // z ∈ fullyFixed G}}
    (hOffsets : offsets ≠ []) :
    fixedXorLaneLabels α offsets ≠ [] := by
  cases offsets with
  | nil =>
      contradiction
  | cons z zs =>
      simp [fixedXorLaneLabels]

/-- The selected part of a fixed-XOR lane family is first-order definable
inside its residual graph via the existing "target outside `fullyFixed`"
criterion. -/
theorem selectedGraph_fixedXorLaneLabels_eq_residual_target_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G}) :
    selectedGraph (fixedXorLaneLabels α offsets) =
      { p : BoolSeq n × BoolSeq n |
          p ∈ residualGraphOf (fixedXorLaneLabels α offsets) ∧
            p.2 ∉ fullyFixed G } :=
  selectedGraph_eq_residual_target_outside (fixedXorLaneLabels α offsets)

/-- Consumable source-disjointness criterion: if every transported source point
reads back the offset that produced it, then distinct transported labels have
disjoint sources. -/
theorem sourcePairwiseDisjoint_fixedXorLaneLabels_of_componentReadout
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (readout : BoolSeq n → {z : BoolSeq n // z ∈ fullyFixed G})
    (hReadout :
      ∀ z ∈ offsets, ∀ x ∈ (fixedXorLaneTransport α z.1 z.2).source,
        readout x = z) :
    sourcePairwiseDisjoint (fixedXorLaneLabels α offsets) := by
  intro β hβ γ hγ hβγ
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hβ
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hγ
  rw [Set.disjoint_left]
  intro x hxz hxw
  apply hβγ
  have hzw : z = w := by
    calc
      z = readout x := (hReadout z hz x hxz).symm
      _ = w := hReadout w hw x hxw
  cases hzw
  rfl

/-- The transported family's named meet is preserved: every translated label
has exactly the same graph stabilizer as the base label. -/
theorem listNamedMeet_fixedXorLaneLabels_eq_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    {offsets : List {z : BoolSeq n // z ∈ fullyFixed G}}
    (hOffsets : offsets ≠ []) :
    listNamedMeet (fixedXorLaneLabels α offsets) = activeLabelStab α := by
  cases offsets with
  | nil =>
      contradiction
  | cons z₀ zs =>
      apply le_antisymm
      · intro σ hσ
        rw [listNamedMeet, Subgroup.mem_iInf] at hσ
        have hσ₀ :
            σ ∈ activeLabelStab (fixedXorLaneTransport α z₀.1 z₀.2) :=
          hσ ⟨fixedXorLaneTransport α z₀.1 z₀.2, by
            exact List.mem_map.mpr ⟨z₀, by simp, rfl⟩⟩
        simpa [activeLabelStab_fixedXorLaneTransport_eq
          (α := α) (z := z₀.1) (hz := z₀.2)] using hσ₀
      · intro σ hσ
        rw [listNamedMeet, Subgroup.mem_iInf]
        rintro ⟨β, hβ⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hβ
        simpa [activeLabelStab_fixedXorLaneTransport_eq (α := α) (z := z.1) (hz := z.2)]
          using hσ

/-- Explicit Hall-style witness surface: one fully-fixed XOR offset for each
label index, together with injectivity of the assignment. -/
structure FixedXorLaneOffsetAssignment
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) where
  offset : Fin labels.length → {z : BoolSeq n // z ∈ fullyFixed G}
  injective : Function.Injective offset

/-- Transport one label in a finite list along its assigned fixed-XOR lane. -/
abbrev assignedFixedXorLaneLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (i : Fin labels.length) :
    ActiveFPFLabel G :=
  fixedXorLaneTransport (labels.get i) (assignment.offset i).1 (assignment.offset i).2

/-- The transported family attached to an injective offset assignment. -/
def assignedFixedXorLaneLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels) :
    List (ActiveFPFLabel G) :=
  List.ofFn (fun i => assignedFixedXorLaneLabel labels assignment i)

@[simp] theorem length_assignedFixedXorLaneLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels) :
    (assignedFixedXorLaneLabels labels assignment).length = labels.length := by
  simp [assignedFixedXorLaneLabels]

theorem mem_assignedFixedXorLaneLabels_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (β : ActiveFPFLabel G) :
    β ∈ assignedFixedXorLaneLabels labels assignment ↔
      ∃ i : Fin labels.length, β = assignedFixedXorLaneLabel labels assignment i := by
  constructor
  · intro hβ
    rcases (List.mem_ofFn.mp hβ) with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem assignedFixedXorLaneLabels_ne_nil_of_labels_ne_nil
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFPFLabel G)}
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (hLabels : labels ≠ []) :
    assignedFixedXorLaneLabels labels assignment ≠ [] := by
  cases labels with
  | nil =>
      contradiction
  | cons α labels =>
      simp [assignedFixedXorLaneLabels]

/-- The selected part of an assigned fixed-XOR lane family is first-order
definable inside its residual graph by the usual target-outside criterion. -/
theorem selectedGraph_assignedFixedXorLaneLabels_eq_residual_target_outside
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels) :
    selectedGraph (assignedFixedXorLaneLabels labels assignment) =
      { p : BoolSeq n × BoolSeq n |
          p ∈ residualGraphOf (assignedFixedXorLaneLabels labels assignment) ∧
            p.2 ∉ fullyFixed G } :=
  selectedGraph_eq_residual_target_outside (assignedFixedXorLaneLabels labels assignment)

/-- Re-index `listNamedMeet` along the actual list order of a finite label
family. This is the bridge from list membership to `Fin labels.length`. -/
theorem listNamedMeet_eq_iInf_get
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) :
    listNamedMeet labels = ⨅ i : Fin labels.length, activeLabelStab (labels.get i) := by
  ext σ
  constructor
  · intro hσ
    rw [listNamedMeet, Subgroup.mem_iInf] at hσ
    rw [Subgroup.mem_iInf]
    intro i
    exact hσ ⟨labels.get i, List.get_mem _ _⟩
  · intro hσ
    rw [Subgroup.mem_iInf] at hσ
    rw [listNamedMeet, Subgroup.mem_iInf]
    rintro ⟨α, hα⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hα
    exact hσ i

/-- Consumable source-disjointness criterion for an assigned finite family:
readout equality gives equal offsets, and assignment injectivity upgrades this
to equal label indices. -/
theorem sourcePairwiseDisjoint_assignedFixedXorLaneLabels_of_componentReadout
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (readout : BoolSeq n → {z : BoolSeq n // z ∈ fullyFixed G})
    (hReadout :
      ∀ i : Fin labels.length, ∀ x ∈ (assignedFixedXorLaneLabel labels assignment i).source,
        readout x = assignment.offset i) :
    sourcePairwiseDisjoint (assignedFixedXorLaneLabels labels assignment) := by
  intro β hβ γ hγ hβγ
  obtain ⟨i, rfl⟩ := (mem_assignedFixedXorLaneLabels_iff labels assignment β).1 hβ
  obtain ⟨j, rfl⟩ := (mem_assignedFixedXorLaneLabels_iff labels assignment γ).1 hγ
  rw [Set.disjoint_left]
  intro x hix hjx
  apply hβγ
  have hOffsetEq : assignment.offset i = assignment.offset j := by
    calc
      assignment.offset i = readout x := (hReadout i x hix).symm
      _ = assignment.offset j := hReadout j x hjx
  have hij : i = j := assignment.injective hOffsetEq
  cases hij
  rfl

/-- Distinct Venn profiles provide literal no-splicing for the assigned
transported family. -/
theorem literalUnionSeparation_assignedFixedXorLaneLabels_of_distinctVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
        ∀ γ ∈ assignedFixedXorLaneLabels labels assignment,
          β ≠ γ → profile β ≠ profile γ) :
    LiteralUnionSeparation (assignedFixedXorLaneLabels labels assignment) := by
  exact
    (classifiedLabelBankOfConstantProfiles
      (labels := assignedFixedXorLaneLabels labels assignment)
      (classifier := xorOffsetVennClassifier G)
      (profile := profile)
      (hInvariant := by
        intro σ hσU p
        exact xorOffsetVennClassifier_pairRightAct_invariant
          (G := G) (p := p) hσU)
      hConst hDistinct).literalUnionSeparation

/-- Assigned fixed-XOR lane transport preserves the original finite family's
named stabilizer meet. -/
theorem listNamedMeet_assignedFixedXorLaneLabels_eq_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels) :
    listNamedMeet (assignedFixedXorLaneLabels labels assignment) =
      listNamedMeet labels := by
  apply le_antisymm
  · intro σ hσ
    rw [listNamedMeet, Subgroup.mem_iInf] at hσ ⊢
    rintro ⟨α, hα⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hα
    have hσi :
        σ ∈ activeLabelStab (assignedFixedXorLaneLabel labels assignment i) :=
      hσ ⟨assignedFixedXorLaneLabel labels assignment i,
        (mem_assignedFixedXorLaneLabels_iff labels assignment _).2 ⟨i, rfl⟩⟩
    change σ ∈ activeLabelStab
      (fixedXorLaneTransport (labels.get i) (assignment.offset i).1 (assignment.offset i).2) at hσi
    rw [activeLabelStab_fixedXorLaneTransport_eq
      (α := labels.get i) (z := (assignment.offset i).1)
      (hz := (assignment.offset i).2)] at hσi
    exact hσi
  · intro σ hσ
    rw [listNamedMeet, Subgroup.mem_iInf] at hσ ⊢
    rintro ⟨β, hβ⟩
    obtain ⟨i, rfl⟩ :=
      (mem_assignedFixedXorLaneLabels_iff labels assignment β).1 hβ
    have hσi : σ ∈ activeLabelStab (labels.get i) :=
      hσ ⟨labels.get i, List.get_mem _ _⟩
    change σ ∈ activeLabelStab
      (fixedXorLaneTransport (labels.get i) (assignment.offset i).1 (assignment.offset i).2)
    rw [activeLabelStab_fixedXorLaneTransport_eq
      (α := labels.get i) (z := (assignment.offset i).1)
      (hz := (assignment.offset i).2)]
    exact hσi

/-- Main selected-graph exactness theorem for an injectively assigned finite
label family. The transported family is source-disjoint and no-splicing, and
its selected-graph stabilizer is exactly the original finite meet. -/
theorem graphStabIn_selectedGraph_assignedFixedXorLaneLabels_eq_listNamedMeet
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (assignment : FixedXorLaneOffsetAssignment (n := n) labels)
    (hLabels : labels ≠ [])
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
        ∀ γ ∈ assignedFixedXorLaneLabels labels assignment,
          β ≠ γ → profile β ≠ profile γ) :
    graphStabIn (outsideStab G)
      (selectedGraph (assignedFixedXorLaneLabels labels assignment)) =
        listNamedMeet labels := by
  have hAssigned :
      assignedFixedXorLaneLabels labels assignment ≠ [] :=
    assignedFixedXorLaneLabels_ne_nil_of_labels_ne_nil assignment hLabels
  rw [graphStabIn_selectedGraph_eq_listNamedMeet
      (G := G) (assignedFixedXorLaneLabels labels assignment) hAssigned
      (literalUnionSeparation_assignedFixedXorLaneLabels_of_distinctVennProfiles
        (G := G) labels assignment profile hConst hDistinct)]
  exact listNamedMeet_assignedFixedXorLaneLabels_eq_listNamedMeet labels assignment

/-- Honest finite-label compiler data for the general assigned fixed-XOR lane
construction. The Hall witness is the injective offset assignment. -/
structure AssignedFixedXorLaneRecoverabilityData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G)) where
  assignment : FixedXorLaneOffsetAssignment (n := n) labels
  sourceReadout : BoolSeq n → {z : BoolSeq n // z ∈ fullyFixed G}
  sourceReadout_spec :
    ∀ i : Fin labels.length,
      ∀ x ∈ (assignedFixedXorLaneLabel labels assignment i).source,
        sourceReadout x = assignment.offset i
  profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts
  profile_const :
    ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
      ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β
  profile_separated :
    ∀ β ∈ assignedFixedXorLaneLabels labels assignment,
      ∀ γ ∈ assignedFixedXorLaneLabels labels assignment,
        β ≠ γ → profile β ≠ profile γ

namespace AssignedFixedXorLaneRecoverabilityData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {labels : List (ActiveFPFLabel G)}

/-- The transported list compiled from the original finite family. -/
abbrev transportedLabels
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels) :
    List (ActiveFPFLabel G) :=
  assignedFixedXorLaneLabels labels d.assignment

/-- Source disjointness of the transported family derived from local readout
and the injective Hall witness. -/
theorem transported_sourcePairwiseDisjoint
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels) :
    sourcePairwiseDisjoint d.transportedLabels :=
  sourcePairwiseDisjoint_assignedFixedXorLaneLabels_of_componentReadout
    labels d.assignment d.sourceReadout d.sourceReadout_spec

/-- No-splicing of the transported selected graph from explicit Venn-profile
separation. -/
theorem transported_literalUnionSeparation
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels) :
    LiteralUnionSeparation d.transportedLabels := by
  simpa [transportedLabels] using
    literalUnionSeparation_assignedFixedXorLaneLabels_of_distinctVennProfiles
      (G := G) labels d.assignment d.profile d.profile_const d.profile_separated

/-- The transported finite family preserves the original named stabilizer meet.
-/
theorem transported_listNamedMeet_eq
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels) :
    listNamedMeet d.transportedLabels = listNamedMeet labels := by
  simpa [transportedLabels] using
    listNamedMeet_assignedFixedXorLaneLabels_eq_listNamedMeet labels d.assignment

/-- Selected-graph stabilizer of the transported family equals the original
finite family's named meet. -/
theorem transported_selectedGraph_stabilizer_eq_listNamedMeet
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels)
    (hLabels : labels ≠ []) :
    graphStabIn (outsideStab G) (selectedGraph d.transportedLabels) =
      listNamedMeet labels := by
  simpa [transportedLabels] using
    graphStabIn_selectedGraph_assignedFixedXorLaneLabels_eq_listNamedMeet
      (G := G) labels d.assignment hLabels d.profile d.profile_const d.profile_separated

/-- General finite-label compiler surface demanded by the fixed-XOR lane
recoverability task. -/
theorem compile
    (d : AssignedFixedXorLaneRecoverabilityData (n := n) (G := G) labels)
    (hLabels : labels ≠ []) :
    sourcePairwiseDisjoint d.transportedLabels ∧
      LiteralUnionSeparation d.transportedLabels ∧
      graphStabIn (outsideStab G) (selectedGraph d.transportedLabels) =
        listNamedMeet labels := by
  exact ⟨d.transported_sourcePairwiseDisjoint,
    d.transported_literalUnionSeparation,
    d.transported_selectedGraph_stabilizer_eq_listNamedMeet hLabels⟩

end AssignedFixedXorLaneRecoverabilityData

 /-- Honest finite fixed-XOR lane compiler data:
1. a finite list of fully-fixed offsets;
2. a source readout recovering each offset on its transported source orbit;
3. a no-splicing classifier realized by distinct Venn profiles on transported
   label graphs. -/
structure FixedXorLaneRecoverabilityData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) where
  offsets : List {z : BoolSeq n // z ∈ fullyFixed G}
  sourceReadout : BoolSeq n → {z : BoolSeq n // z ∈ fullyFixed G}
  sourceReadout_spec :
    ∀ z ∈ offsets, ∀ x ∈ (fixedXorLaneTransport α z.1 z.2).source,
      sourceReadout x = z
  profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts
  profile_const :
    ∀ β ∈ fixedXorLaneLabels α offsets,
      ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β
  profile_separated :
    ∀ β ∈ fixedXorLaneLabels α offsets,
      ∀ γ ∈ fixedXorLaneLabels α offsets,
        β ≠ γ → profile β ≠ profile γ

namespace FixedXorLaneRecoverabilityData

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The active-label family compiled from the assigned fixed-XOR lanes. -/
abbrev labels
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α) :
    List (ActiveFPFLabel G) :=
  fixedXorLaneLabels α d.offsets

/-- Source readout gives a directly consumable `sourcePairwiseDisjoint`
certificate for the compiled family. -/
theorem labels_sourcePairwiseDisjoint
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α) :
    sourcePairwiseDisjoint d.labels :=
  sourcePairwiseDisjoint_fixedXorLaneLabels_of_componentReadout
    α d.offsets d.sourceReadout d.sourceReadout_spec

/-- Distinct transported Venn profiles yield literal no-splicing. -/
theorem literalUnionSeparation
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α) :
    LiteralUnionSeparation d.labels := by
  simpa [labels] using
    literalUnionSeparation_of_distinctXorOffsetVennProfiles
      (G := G) α d.offsets d.profile d.profile_const d.profile_separated

/-- The selected-graph stabilizer of the compiled family is exactly its named
meet inside `outsideStab G`. -/
theorem selectedGraph_stabilizer_eq_listNamedMeet
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α)
    (hOffsets : d.offsets ≠ []) :
    graphStabIn (outsideStab G) (selectedGraph d.labels) =
      listNamedMeet d.labels := by
  have hLabels : d.labels ≠ [] :=
    fixedXorLaneLabels_ne_nil_of_offsets_ne_nil α hOffsets
  exact
    graphStabIn_selectedGraph_eq_listNamedMeet
      (G := G) d.labels hLabels d.literalUnionSeparation

/-- The compiled fixed-XOR lane family's meet is the base active-label
stabilizer; transport only changes coordinates, not the underlying stabilizer.
-/
theorem listNamedMeet_eq_activeLabelStab
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α)
    (hOffsets : d.offsets ≠ []) :
    listNamedMeet d.labels = activeLabelStab α := by
  simpa [labels] using
    listNamedMeet_fixedXorLaneLabels_eq_activeLabelStab α hOffsets

/-- Main meet-preservation surface: once the no-splicing classifier is
available, the selected-graph stabilizer of the compiled family is still the
base label stabilizer. -/
theorem selectedGraph_stabilizer_eq_activeLabelStab
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α)
    (hOffsets : d.offsets ≠ []) :
    graphStabIn (outsideStab G) (selectedGraph d.labels) =
      activeLabelStab α := by
  rw [d.selectedGraph_stabilizer_eq_listNamedMeet hOffsets,
    d.listNamedMeet_eq_activeLabelStab hOffsets]

/-- Finite-family compiler surface:
the assigned fixed-XOR lanes produce a source-disjoint family with explicit
literal no-splicing and the expected selected-graph stabilizer. -/
theorem compile
    (d : FixedXorLaneRecoverabilityData (n := n) (G := G) α)
    (hOffsets : d.offsets ≠ []) :
    sourcePairwiseDisjoint d.labels ∧
      LiteralUnionSeparation d.labels ∧
      graphStabIn (outsideStab G) (selectedGraph d.labels) =
        activeLabelStab α := by
  exact ⟨d.labels_sourcePairwiseDisjoint, d.literalUnionSeparation,
    d.selectedGraph_stabilizer_eq_activeLabelStab hOffsets⟩

end FixedXorLaneRecoverabilityData

/-- Top-level selected-graph stabilizer preservation for a nonempty transported
fixed-XOR lane family with explicit no-splicing witnesses. -/
theorem graphStabIn_selectedGraph_fixedXorLaneLabels_eq_activeLabelStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (hOffsets : offsets ≠ [])
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ fixedXorLaneLabels α offsets,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ fixedXorLaneLabels α offsets,
        ∀ γ ∈ fixedXorLaneLabels α offsets,
          β ≠ γ → profile β ≠ profile γ) :
    graphStabIn (outsideStab G) (selectedGraph (fixedXorLaneLabels α offsets)) =
      activeLabelStab α := by
  have hLabels : fixedXorLaneLabels α offsets ≠ [] :=
    fixedXorLaneLabels_ne_nil_of_offsets_ne_nil α hOffsets
  rw [graphStabIn_selectedGraph_eq_listNamedMeet
      (G := G) (fixedXorLaneLabels α offsets) hLabels
      (literalUnionSeparation_of_distinctXorOffsetVennProfiles
        (G := G) α offsets profile hConst hDistinct)]
  exact listNamedMeet_fixedXorLaneLabels_eq_activeLabelStab α hOffsets

end

end PermGroupBoolean.Q2fpf
