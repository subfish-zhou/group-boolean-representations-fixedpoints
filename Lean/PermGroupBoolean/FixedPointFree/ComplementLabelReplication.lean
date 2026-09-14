/-
# ComplementLabelReplication — coverage-preserving active-label replicas

The replica sends an edge `(x, α x)` to `(x̄, (α x)̄)`.  It is constructed
locally from complement/right-action lemmas, preserves exactly the same ambient
permutations, and reverses the four Venn cells.
-/

import PermGroupBoolean.FixedPointFree.VennActualMatching

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry

variable {n : ℕ}

/-- Fully-fixedness is invariant under bitwise complement. -/
theorem complement_mem_fullyFixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x.complement ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hx σ hσ
    have h := hx σ hσ
    rw [complement_rightAct] at h
    have hc := congrArg BoolSeq.complement h
    simpa using hc
  · intro hx σ hσ
    rw [complement_rightAct, hx σ hσ]

/-- The source orbit obtained by complementing every point of `α.source`. -/
def complementSource {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Set (BoolSeq n) :=
  {x | x.complement ∈ α.source}

@[simp] theorem mem_complementSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (x : BoolSeq n) :
    x ∈ complementSource α ↔ x.complement ∈ α.source := Iff.rfl

/-- Complement both endpoints of every edge of an active label. -/
def complementReplica {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : ActiveFixedPointFreeLabel G where
  source := complementSource α
  label x := (α.label x.complement).complement
  source_outside := by
    intro x hx
    rw [Set.mem_compl_iff]
    intro hxFixed
    exact α.source_outside hx
      ((complement_mem_fullyFixed_iff G x).mpr hxFixed)
  source_invariant := by
    intro x hx σ hσ
    change (x.rightAct σ).complement ∈ α.source
    rw [← complement_rightAct]
    exact α.source_invariant x.complement hx σ hσ
  source_transitive := by
    intro x hx y hy
    obtain ⟨σ, hσ⟩ := α.source_transitive x.complement hx y.complement hy
    refine ⟨σ, ?_⟩
    have hc := congrArg BoolSeq.complement hσ
    simpa using hc
  equivariant := by
    intro σ hσ x hx
    rw [complement_rightAct]
    congr 1
    rw [← complement_rightAct]
    exact α.equivariant σ hσ x.complement hx
  fixedPointFree := by
    intro x hx heq
    have hc := congrArg BoolSeq.complement heq
    exact α.fixedPointFree x.complement hx (by simpa using hc)
  active := by
    obtain ⟨x, hx, htarget⟩ := α.active
    refine ⟨x.complement, ?_, ?_⟩
    · simpa [complementSource]
    · simp only [BoolSeq.complement_complement]
      exact fun hfixed => htarget
        ((complement_mem_fullyFixed_iff G (α.label x)).mp hfixed)

@[simp] theorem complementReplica_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    (complementReplica α).source = complementSource α := rfl

@[simp] theorem complementReplica_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (x : BoolSeq n) :
    (complementReplica α).label x =
      (α.label x.complement).complement := rfl

/-- Complement replication does not merely preserve coverage: it has exactly
    the same ambient label stabilizer. -/
theorem preservesLabel_complementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (complementReplica α) σ ↔ preservesLabel α σ := by
  constructor
  · rintro ⟨hsource, heq⟩
    constructor
    · intro x hx
      have h := hsource x.complement (by simpa [complementSource])
      change (x.complement.rightAct σ).complement ∈ α.source at h
      simpa [complement_rightAct] using h
    · intro x hx
      have h := heq x.complement (by simpa [complementSource])
      have hc := congrArg BoolSeq.complement h
      simpa [complement_rightAct] using hc
  · rintro ⟨hsource, heq⟩
    constructor
    · intro x hx
      change (x.rightAct σ).complement ∈ α.source
      rw [← complement_rightAct]
      exact hsource x.complement hx
    · intro x hx
      change (α.label (x.rightAct σ).complement).complement =
        (α.label x.complement).complement.rightAct σ
      rw [complement_rightAct]
      congr 1
      rw [← complement_rightAct]
      exact heq x.complement hx

/-- Set-cover incidence is unchanged by the replica. -/
@[simp] theorem actualLabelCovers_complementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (b : BadPermutation G) :
    ActualLabelCovers (complementReplica α) b ↔ ActualLabelCovers α b := by
  simp only [ActualLabelCovers, preservesLabel_complementReplica_iff]

/-- The involution `(11,10,01,00) ↦ (00,01,10,11)` on Venn profiles. -/
def complementVennProfile (p : EdgeVennProfile) : EdgeVennProfile where
  both := p.neither
  leftOnly := p.rightOnly
  rightOnly := p.leftOnly
  neither := p.both

@[simp] theorem complementVennProfile_involutive (p : EdgeVennProfile) :
    complementVennProfile (complementVennProfile p) = p := by
  ext <;> rfl

@[simp] theorem edgeVennProfile_complement (x y : BoolSeq n) :
    edgeVennProfile (x.complement, y.complement) =
      complementVennProfile (edgeVennProfile (x, y)) := by
  ext <;> simp only [edgeVennProfile, complementVennProfile]
  all_goals
    unfold vennCellCount BoolSeq.complement
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> rfl

/-- Canonical label profiles transform by the same four-cell involution. -/
@[simp] theorem labelVennProfile_complementReplica
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    labelVennProfile (complementReplica α) =
      complementVennProfile (labelVennProfile α) := by
  let x := Classical.choose α.active
  have hx : x ∈ α.source := (Classical.choose_spec α.active).1
  have hxc : x.complement ∈ (complementReplica α).source := by
    simpa [complementSource]
  rw [← edgeVennProfile_eq_labelVennProfile (complementReplica α) x.complement hxc]
  simp only [complementReplica_label, BoolSeq.complement_complement,
    edgeVennProfile_complement]
  rw [edgeVennProfile_eq_labelVennProfile α x hx]

/-- The original source and its complement orbit coincide exactly when the
    original orbit contains one complementary pair. -/
theorem complementReplica_source_eq_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    (complementReplica α).source = α.source ↔
      ∃ x ∈ α.source, x.complement ∈ α.source := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := activeFixedPointFreeLabel_source_nonempty α
    exact ⟨x, hx, by rw [← h]; simpa [complementSource]⟩
  · rintro ⟨x, hx, hxc⟩
    apply activeFixedPointFreeLabel_source_eq_of_mem_mem (complementReplica α) α
      (x := x.complement)
    · simpa [complementSource]
    · exact hxc

/-- Otherwise the two transitive source orbits are disjoint. -/
theorem complementReplica_source_disjoint_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) :
    Disjoint (complementReplica α).source α.source ↔
      ∀ x ∈ α.source, x.complement ∉ α.source := by
  constructor
  · intro hd x hx hxc
    exact (Set.disjoint_left.mp hd) (by simpa [complementSource]) hxc
  · intro h
    rw [Set.disjoint_left]
    intro z hzComp hz
    have hzc : z.complement ∈ α.source := hzComp
    exact h z.complement hzc (by simpa using hz)

/-- `false` selects the original label and `true` its complement replica. -/
def taggedComplementReplica {G : Subgroup (Equiv.Perm (Fin n))}
    (tag : Bool) (α : ActiveFixedPointFreeLabel G) :
    ActiveFixedPointFreeLabel G :=
  if tag then complementReplica α else α

@[simp] theorem preservesLabel_taggedComplementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (tag : Bool) (α : ActiveFixedPointFreeLabel G)
    (σ : Equiv.Perm (Fin n)) :
    preservesLabel (taggedComplementReplica tag α) σ ↔ preservesLabel α σ := by
  cases tag <;> simp [taggedComplementReplica, preservesLabel_complementReplica_iff]

/-- Explicit, finite two-colouring condition.  It is falsifiable directly on
    each pair: choose one original/complement bit per actual label and demand
    that both source and profile resources become injective. -/
def ComplementTagSatisfiable {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∃ tag : ActiveFixedPointFreeLabel G → Bool,
    ActualLabelResourceConflictFree
      (labels.map (fun α => taggedComplementReplica (tag α) α))

/-- Any finite raw cover satisfying the two-colour condition compiles, by an
    actual original/complement choice, to a conflict-free actual-label cover.
    Coverage is transported rather than supplied by the caller. -/
theorem actualVennLabelCover_of_rawCover_of_complementTagSatisfiable
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hne : labels ≠ [])
    (hcover : ∀ b : BadPermutation G,
      ∃ α ∈ labels, ActualLabelCovers α b)
    (htags : ComplementTagSatisfiable labels) :
    ActualVennLabelCover G := by
  obtain ⟨tag, hfree⟩ := htags
  let tagged := labels.map (fun α => taggedComplementReplica (tag α) α)
  refine ⟨tagged, ?_, hfree, ?_⟩
  · simpa [tagged] using hne
  · intro b
    obtain ⟨α, hα, hαcover⟩ := hcover b
    refine ⟨taggedComplementReplica (tag α) α, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨α, hα, rfl⟩
    · exact (by
        unfold ActualLabelCovers at hαcover ⊢
        simpa only [preservesLabel_taggedComplementReplica_iff] using hαcover)

/-- Consequently, `KActExact` closes recoverability under the concrete
    complement two-colouring condition on the raw cover it constructs. -/
theorem KActExact.recoverable_of_complementTaggableRawCover
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (hK : KActExact G)
    (htags : ∀ labels : List (ActiveFixedPointFreeLabel G),
      labels ≠ [] →
      (∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b) →
      ComplementTagSatisfiable labels) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hne, hcover⟩ :=
    hK.exists_nonempty_actualLabelRawCover G hG
  exact recoverableActiveBaseSelection_of_actualVennLabelCover G
    (actualVennLabelCover_of_rawCover_of_complementTagSatisfiable
      G labels hne hcover (htags labels hne hcover))

/-- Minimal two-label obstruction: if all four original/complement pairings
    remain distinct and conflict, no complement tagging can retain both labels.
    Thus complement is not a universal replica supply. -/
theorem not_complementTagSatisfiable_of_four_conflicts
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFixedPointFreeLabel G)
    (hallDistinct : ∀ a b : Bool,
      taggedComplementReplica a α ≠ taggedComplementReplica b β)
    (hallConflict : ∀ a b : Bool,
      ActualLabelResourceConflict
        (taggedComplementReplica a α) (taggedComplementReplica b β)) :
    ¬ ComplementTagSatisfiable [α, β] := by
  rintro ⟨tag, hfree⟩
  apply hfree
    (taggedComplementReplica (tag α) α) (by simp)
    (taggedComplementReplica (tag β) β) (by simp)
    (hallDistinct (tag α) (tag β))
    (hallConflict (tag α) (tag β))

end PermGroupBoolean.FixedPointFree
