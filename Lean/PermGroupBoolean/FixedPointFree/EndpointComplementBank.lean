/-
# EndpointComplementBank — legal four-way endpoint complement replicas

The off-diagonal transforms are fixed-point-free exactly under the explicit
`EndpointNonComplementary` condition.  Diagonal (neither/both) transforms are
always legal.  Every legal transform has exactly the original label stabilizer.
-/
import PermGroupBoolean.FixedPointFree.ComplementLabelReplication

open PermGroupBoolean
namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry
variable {n : ℕ}

/-- No edge of the label joins a Boolean point to its complement.  This is the
exact additional FPF condition for either one-endpoint complement transform. -/
def EndpointNonComplementary {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Prop :=
  ∀ x ∈ α.source, α.label x ≠ x.complement

/-- Keep the source and complement only the target. -/
def targetComplementReplica {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (hnc : EndpointNonComplementary α) :
    ActiveFixedPointFreeLabel G where
  source := α.source
  label x := (α.label x).complement
  source_outside := α.source_outside
  source_invariant := α.source_invariant
  source_transitive := α.source_transitive
  equivariant := by
    intro σ hσ x hx
    rw [complement_rightAct]
    congr 1
    exact α.equivariant σ hσ x hx
  fixedPointFree := by
    intro x hx heq
    apply hnc x hx
    have hc := congrArg BoolSeq.complement heq
    simpa using hc
  active := by
    obtain ⟨x, hx, hout⟩ := α.active
    refine ⟨x, hx, ?_⟩
    intro hfixed
    exact hout ((complement_mem_fullyFixed_iff G (α.label x)).mp hfixed)

/-- Complement only the source, keeping the target. -/
def sourceComplementReplica {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (hnc : EndpointNonComplementary α) :
    ActiveFixedPointFreeLabel G where
  source := complementSource α
  label x := α.label x.complement
  source_outside := by
    intro x hx
    rw [Set.mem_compl_iff]
    intro hfixed
    exact α.source_outside hx ((complement_mem_fullyFixed_iff G x).mpr hfixed)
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
    rw [← complement_rightAct]
    exact α.equivariant σ hσ x.complement hx
  fixedPointFree := by
    intro x hx heq
    exact hnc x.complement hx (by simpa using heq)
  active := by
    obtain ⟨x, hx, hout⟩ := α.active
    exact ⟨x.complement, by simpa [complementSource], by simpa using hout⟩

/-- Off-diagonal endpoint complementation fails FPF when a complementary edge
exists; together with the constructors above, this proves exact legality. -/
theorem targetComplement_fixedPointFree_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G) :
    (∀ x ∈ α.source, (α.label x).complement ≠ x) ↔
      EndpointNonComplementary α := by
  constructor
  · intro h x hx heq
    exact h x hx (by rw [heq, BoolSeq.complement_complement])
  · intro h x hx heq
    apply h x hx
    have hc := congrArg BoolSeq.complement heq
    simpa using hc

 theorem sourceComplement_fixedPointFree_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G) :
    (∀ x, x.complement ∈ α.source → α.label x.complement ≠ x) ↔
      EndpointNonComplementary α := by
  constructor
  · intro h x hx heq
    exact h x.complement (by simpa using hx) (by simpa using heq)
  · intro h x hx heq
    exact h x.complement hx (by simpa using heq)

/-- Target-only complementation preserves exactly the same ambient permutations. -/
theorem preservesLabel_targetComplementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (targetComplementReplica α hnc) σ ↔ preservesLabel α σ := by
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    intro x hx
    have h := he x hx
    change (α.label (x.rightAct σ)).complement =
      (α.label x).complement.rightAct σ at h
    have hc := congrArg BoolSeq.complement h
    simpa [complement_rightAct] using hc
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    intro x hx
    change (α.label (x.rightAct σ)).complement =
      (α.label x).complement.rightAct σ
    rw [complement_rightAct]
    congr 1
    exact he x hx

/-- Source-only complementation also preserves exactly the same ambient permutations. -/
theorem preservesLabel_sourceComplementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (sourceComplementReplica α hnc) σ ↔ preservesLabel α σ := by
  constructor
  · rintro ⟨hs, he⟩
    constructor
    · intro x hx
      have h := hs x.complement (by
        change x.complement.complement ∈ α.source
        simpa)
      change (x.complement.rightAct σ).complement ∈ α.source at h
      simpa [complement_rightAct] using h
    · intro x hx
      have h := he x.complement (by
        change x.complement.complement ∈ α.source
        simpa)
      change α.label (x.complement.rightAct σ).complement =
        (α.label x.complement.complement).rightAct σ at h
      simpa [complement_rightAct] using h
  · rintro ⟨hs, he⟩
    constructor
    · intro x hx
      change (x.rightAct σ).complement ∈ α.source
      rw [← complement_rightAct]
      exact hs x.complement hx
    · intro x hx
      change α.label (x.rightAct σ).complement =
        (α.label x.complement).rightAct σ
      rw [← complement_rightAct]
      exact he x.complement hx

@[simp] theorem actualLabelCovers_targetComplementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) (b : BadPermutation G) :
    ActualLabelCovers (targetComplementReplica α hnc) b ↔ ActualLabelCovers α b := by
  simp only [ActualLabelCovers, preservesLabel_targetComplementReplica_iff]

@[simp] theorem actualLabelCovers_sourceComplementReplica_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) (b : BadPermutation G) :
    ActualLabelCovers (sourceComplementReplica α hnc) b ↔ ActualLabelCovers α b := by
  simp only [ActualLabelCovers, preservesLabel_sourceComplementReplica_iff]

/-- Four cell permutations, indexed by source and target complement bits. -/
def endpointComplementVennProfile (source target : Bool)
    (p : EdgeVennProfile) : EdgeVennProfile :=
  match source, target with
  | false, false => p
  | false, true => ⟨p.leftOnly, p.both, p.neither, p.rightOnly⟩
  | true, false => ⟨p.rightOnly, p.neither, p.both, p.leftOnly⟩
  | true, true => complementVennProfile p

@[simp] theorem edgeVennProfile_targetComplement (x y : BoolSeq n) :
    edgeVennProfile (x, y.complement) =
      endpointComplementVennProfile false true (edgeVennProfile (x,y)) := by
  ext <;> simp only [edgeVennProfile, endpointComplementVennProfile]
  all_goals
    unfold vennCellCount BoolSeq.complement
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> rfl

@[simp] theorem edgeVennProfile_sourceComplement (x y : BoolSeq n) :
    edgeVennProfile (x.complement, y) =
      endpointComplementVennProfile true false (edgeVennProfile (x,y)) := by
  ext <;> simp only [edgeVennProfile, endpointComplementVennProfile]
  all_goals
    unfold vennCellCount BoolSeq.complement
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> rfl

@[simp] theorem labelVennProfile_targetComplementReplica
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) :
    labelVennProfile (targetComplementReplica α hnc) =
      endpointComplementVennProfile false true (labelVennProfile α) := by
  let x := Classical.choose α.active
  have hx : x ∈ α.source := (Classical.choose_spec α.active).1
  rw [← edgeVennProfile_eq_labelVennProfile (targetComplementReplica α hnc) x hx]
  change edgeVennProfile (x, (α.label x).complement) = _
  rw [edgeVennProfile_targetComplement, edgeVennProfile_eq_labelVennProfile α x hx]

@[simp] theorem labelVennProfile_sourceComplementReplica
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (hnc : EndpointNonComplementary α) :
    labelVennProfile (sourceComplementReplica α hnc) =
      endpointComplementVennProfile true false (labelVennProfile α) := by
  let x := Classical.choose α.active
  have hx : x ∈ α.source := (Classical.choose_spec α.active).1
  have hxc : x.complement ∈ (sourceComplementReplica α hnc).source := by
    simpa [sourceComplementReplica, complementSource]
  rw [← edgeVennProfile_eq_labelVennProfile (sourceComplementReplica α hnc) x.complement hxc]
  simp only [sourceComplementReplica, BoolSeq.complement_complement, edgeVennProfile_sourceComplement]
  rw [edgeVennProfile_eq_labelVennProfile α x hx]

/-- A tag is legal iff it is diagonal, or the original has no complementary edge. -/
structure EndpointComplementTag where
  source : Bool
  target : Bool
  deriving DecidableEq

def EndpointComplementTag.Legal {G : Subgroup (Equiv.Perm (Fin n))}
    (tag : EndpointComplementTag) (α : ActiveFixedPointFreeLabel G) : Prop :=
  tag.source = tag.target ∨ EndpointNonComplementary α

structure LegalEndpointTag {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) where
  tag : EndpointComplementTag
  legal : tag.Legal α

/-- Realize a legal tag; impossible off-diagonal FPF candidates cannot enter. -/
def realizeEndpointTag {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (choice : LegalEndpointTag α) :
    ActiveFixedPointFreeLabel G := by
  rcases choice with ⟨⟨s,t⟩, h⟩
  cases s <;> cases t
  · exact α
  · exact targetComplementReplica α (h.resolve_left (by decide))
  · exact sourceComplementReplica α (h.resolve_left (by decide))
  · exact complementReplica α

@[simp] theorem preservesLabel_realizeEndpointTag_iff
    {G : Subgroup (Equiv.Perm (Fin n))} (α : ActiveFixedPointFreeLabel G)
    (choice : LegalEndpointTag α) (σ : Equiv.Perm (Fin n)) :
    preservesLabel (realizeEndpointTag α choice) σ ↔ preservesLabel α σ := by
  rcases choice with ⟨⟨s,t⟩, h⟩
  cases s <;> cases t
  · rfl
  · exact preservesLabel_targetComplementReplica_iff α (h.resolve_left (by decide)) σ
  · exact preservesLabel_sourceComplementReplica_iff α (h.resolve_left (by decide)) σ
  · exact preservesLabel_complementReplica_iff α σ

/-- Explicit legal endpoint-tag assignment plus source/profile conflict freedom. -/
def EndpointComplementBankSatisfiable {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  ∃ choose : ∀ α : ActiveFixedPointFreeLabel G, LegalEndpointTag α,
    ActualLabelResourceConflictFree
      (labels.map (fun α => realizeEndpointTag α (choose α)))

/-- Raw coverage compiles using only legal endpoint tags; coverage is derived
from stabilizer equivalence and is not supplied as compiled exactness. -/
theorem actualVennLabelCover_of_rawCover_of_endpointComplementBankSatisfiable
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G)) (hne : labels ≠ [])
    (hcover : ∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b)
    (htags : EndpointComplementBankSatisfiable labels) : ActualVennLabelCover G := by
  obtain ⟨choose, hfree⟩ := htags
  let tagged := labels.map (fun α => realizeEndpointTag α (choose α))
  refine ⟨tagged, by simpa [tagged] using hne, hfree, ?_⟩
  intro b
  obtain ⟨α, hα, hc⟩ := hcover b
  refine ⟨realizeEndpointTag α (choose α), List.mem_map.mpr ⟨α,hα,rfl⟩, ?_⟩
  unfold ActualLabelCovers at hc ⊢
  simpa only [preservesLabel_realizeEndpointTag_iff] using hc

/-- `KActExact` therefore yields recoverability whenever its compactness raw
cover admits a legal endpoint-bank assignment. -/
theorem KActExact.recoverable_of_endpointComplementBankRawCover
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G ≠ ⊥) (hK : KActExact G)
    (htags : ∀ labels : List (ActiveFixedPointFreeLabel G),
      labels ≠ [] →
      (∀ b : BadPermutation G, ∃ α ∈ labels, ActualLabelCovers α b) →
      EndpointComplementBankSatisfiable labels) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hne, hcover⟩ := hK.exists_nonempty_actualLabelRawCover G hG
  exact recoverableActiveBaseSelection_of_actualVennLabelCover G
    (actualVennLabelCover_of_rawCover_of_endpointComplementBankSatisfiable
      G labels hne hcover (htags labels hne hcover))

end PermGroupBoolean.FixedPointFree
