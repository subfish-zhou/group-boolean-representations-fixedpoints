import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice
import Mathlib.Logic.Function.Basic

open Set

namespace PermGroupBoolean.Q2fpf

universe u v w

/-- The graph of a local matching map, realized as a set of palette pairs. -/
def matchingGraphSet {P_U : Type v} {P_V : Type w} (φ : P_U → P_V) :
    Set (P_U × P_V) :=
  {p | p.2 = φ p.1}

/-- Honest owner-indexed local parallel matching data: every owner relation is
contained in the graph of an injective matching map, and every matching map
sends the distinguished left endpoint `Ω_U` to the distinguished right endpoint
`Ω_V`. -/
structure ParallelMatchingOwnerModel (Owner : Type u) (P_U : Type v) (P_V : Type w) where
  omegaU : P_U
  omegaV : P_V
  ownerRelation : Owner → Set (P_U × P_V)
  matchingGraph : Owner → P_U → P_V
  ownerRelation_subset_matchingGraph :
    ∀ o : Owner, ownerRelation o ⊆ matchingGraphSet (matchingGraph o)
  matchingGraph_injective : ∀ o : Owner, Function.Injective (matchingGraph o)
  matchingGraph_omega : ∀ o : Owner, matchingGraph o omegaU = omegaV

namespace ParallelMatchingOwnerModel

variable {Owner : Type u} {P_U : Type v} {P_V : Type w}

/-- The union of all owner-local relations.  The owner type may be infinite. -/
def ownerRelation_iUnion (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    Set (P_U × P_V) :=
  ⋃ o : Owner, model.ownerRelation o

@[simp] theorem mem_ownerRelation_iUnion
    (model : ParallelMatchingOwnerModel Owner P_U P_V) (p : P_U × P_V) :
    p ∈ model.ownerRelation_iUnion ↔ ∃ o : Owner, p ∈ model.ownerRelation o := by
  simp [ownerRelation_iUnion]

/-- Any pair with distinguished left endpoint and non-distinguished right
endpoint is omitted from the union of all owner relations. -/
theorem omega_left_pair_not_mem_ownerRelation_iUnion
    (model : ParallelMatchingOwnerModel Owner P_U P_V)
    {b : P_V} (hb : b ≠ model.omegaV) :
    (model.omegaU, b) ∉ model.ownerRelation_iUnion := by
  intro hMem
  rcases (mem_ownerRelation_iUnion (model := model) (p := (model.omegaU, b))).1 hMem with
    ⟨o, ho⟩
  have hGraph :
      (model.omegaU, b) ∈ matchingGraphSet (model.matchingGraph o) :=
    model.ownerRelation_subset_matchingGraph o ho
  have hbEq : b = model.omegaV := by
    simpa [matchingGraphSet, model.matchingGraph_omega o] using hGraph
  exact hb hbEq

/-- Any pair with non-distinguished left endpoint and distinguished right
endpoint is omitted from the union of all owner relations. -/
theorem omega_right_pair_not_mem_ownerRelation_iUnion
    (model : ParallelMatchingOwnerModel Owner P_U P_V)
    {a : P_U} (ha : a ≠ model.omegaU) :
    (a, model.omegaV) ∉ model.ownerRelation_iUnion := by
  intro hMem
  rcases (mem_ownerRelation_iUnion (model := model) (p := (a, model.omegaV))).1 hMem with
    ⟨o, ho⟩
  have hGraph :
      (a, model.omegaV) ∈ matchingGraphSet (model.matchingGraph o) :=
    model.ownerRelation_subset_matchingGraph o ho
  have hEq : model.matchingGraph o a = model.matchingGraph o model.omegaU := by
    calc
      model.matchingGraph o a = model.omegaV := by
        simpa [matchingGraphSet] using hGraph.symm
      _ = model.matchingGraph o model.omegaU := (model.matchingGraph_omega o).symm
  have haEq : a = model.omegaU := model.matchingGraph_injective o hEq
  exact ha haEq

section EndpointWitnesses

/-- A concrete right-palette endpoint different from `Ω_V`. -/
noncomputable def leftNonOmegaEndpoint
    [Nontrivial P_V] (model : ParallelMatchingOwnerModel Owner P_U P_V) : P_V :=
  Classical.choose (exists_ne model.omegaV)

theorem leftNonOmegaEndpoint_ne
    [Nontrivial P_V] (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    leftNonOmegaEndpoint model ≠ model.omegaV :=
  Classical.choose_spec (exists_ne model.omegaV)

/-- A concrete left-palette endpoint different from `Ω_U`. -/
noncomputable def rightNonOmegaEndpoint
    [Nontrivial P_U] (model : ParallelMatchingOwnerModel Owner P_U P_V) : P_U :=
  Classical.choose (exists_ne model.omegaU)

theorem rightNonOmegaEndpoint_ne
    [Nontrivial P_U] (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    rightNonOmegaEndpoint model ≠ model.omegaU :=
  Classical.choose_spec (exists_ne model.omegaU)

/-- Concrete omitted endpoint pair on the distinguished-left side. -/
noncomputable def leftEndpointPair
    [Nontrivial P_V] (model : ParallelMatchingOwnerModel Owner P_U P_V) : P_U × P_V :=
  (model.omegaU, leftNonOmegaEndpoint model)

/-- Concrete omitted endpoint pair on the distinguished-right side. -/
noncomputable def rightEndpointPair
    [Nontrivial P_U] (model : ParallelMatchingOwnerModel Owner P_U P_V) : P_U × P_V :=
  (rightNonOmegaEndpoint model, model.omegaV)

theorem leftEndpointPair_not_mem_ownerRelation_iUnion
    [Nontrivial P_V] (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    leftEndpointPair model ∉ model.ownerRelation_iUnion := by
  exact omega_left_pair_not_mem_ownerRelation_iUnion
    (model := model) (leftNonOmegaEndpoint_ne model)

theorem rightEndpointPair_not_mem_ownerRelation_iUnion
    [Nontrivial P_U] (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    rightEndpointPair model ∉ model.ownerRelation_iUnion := by
  exact omega_right_pair_not_mem_ownerRelation_iUnion
    (model := model) (rightNonOmegaEndpoint_ne model)

/-- Left-sided concrete endpoint-pair construction avoiding all owner
relations. -/
theorem exists_left_endpointPair_avoiding_all_ownerRelations
    [Nontrivial P_V]
    (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    ∃ p : P_U × P_V,
      p.1 = model.omegaU ∧ p.2 ≠ model.omegaV ∧ p ∉ model.ownerRelation_iUnion := by
  refine ⟨leftEndpointPair model, ?_⟩
  refine ⟨rfl, leftNonOmegaEndpoint_ne model, ?_⟩
  exact leftEndpointPair_not_mem_ownerRelation_iUnion model

/-- Right-sided concrete endpoint-pair construction avoiding all owner
relations. -/
theorem exists_right_endpointPair_avoiding_all_ownerRelations
    [Nontrivial P_U]
    (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    ∃ p : P_U × P_V,
      p.1 ≠ model.omegaU ∧ p.2 = model.omegaV ∧ p ∉ model.ownerRelation_iUnion := by
  refine ⟨rightEndpointPair model, ?_⟩
  refine ⟨rightNonOmegaEndpoint_ne model, rfl, ?_⟩
  exact rightEndpointPair_not_mem_ownerRelation_iUnion model

/-- At least one actual endpoint pair avoids all owner relations. -/
theorem exists_endpointPair_avoiding_all_ownerRelations
    [Fintype P_U] [Nontrivial P_U] [Fintype P_V] [Nontrivial P_V]
    (model : ParallelMatchingOwnerModel Owner P_U P_V) :
    ∃ p : P_U × P_V, p ∉ model.ownerRelation_iUnion := by
  let _ := Fintype.card P_U
  let _ := Fintype.card P_V
  have hLeft : leftEndpointPair model ∉ model.ownerRelation_iUnion :=
    leftEndpointPair_not_mem_ownerRelation_iUnion model
  have _hRight : rightEndpointPair model ∉ model.ownerRelation_iUnion :=
    rightEndpointPair_not_mem_ownerRelation_iUnion model
  exact ⟨leftEndpointPair model, hLeft⟩

end EndpointWitnesses

end ParallelMatchingOwnerModel

/-- Conditional ledger for consuming named local owner traces at the special
same-depth-one fusion-pair boundary.  This is only an adapter: it records the
depth-`1` hypotheses, the global/local coverage data, and the local-to-matching
containment data, but it does not claim those fields are automatically produced
by any existing upstream construction. -/
structure SameDepthOneFusionPairTraceLedger
    (Owner : Type u) (P_U : Type v) (P_V : Type w) where
  omegaU : P_U
  omegaV : P_V
  leftDepth : Owner → ℕ
  rightDepth : Owner → ℕ
  ownerTrace : Owner → Set (P_U × P_V)
  globalTrace : Set (P_U × P_V)
  localRelation : Owner → Set (P_U × P_V)
  matchingGraph : Owner → P_U → P_V
  leftDepth_eq_one : ∀ o : Owner, leftDepth o = 1
  rightDepth_eq_one : ∀ o : Owner, rightDepth o = 1
  globalTrace_eq_iUnion_ownerTrace : globalTrace = ⋃ o : Owner, ownerTrace o
  ownerTrace_subset_localRelation :
    ∀ o : Owner, ownerTrace o ⊆ localRelation o
  localRelation_subset_matchingGraph :
    ∀ o : Owner, localRelation o ⊆ matchingGraphSet (matchingGraph o)
  matchingGraph_injective : ∀ o : Owner, Function.Injective (matchingGraph o)
  matchingGraph_omega : ∀ o : Owner, matchingGraph o omegaU = omegaV

namespace SameDepthOneFusionPairTraceLedger

variable {Owner : Type u} {P_U : Type v} {P_V : Type w}

/-- Forget the trace-cover fields and retain only the local matching model. -/
def toParallelMatchingOwnerModel
    (ledger : SameDepthOneFusionPairTraceLedger Owner P_U P_V) :
    ParallelMatchingOwnerModel Owner P_U P_V where
  omegaU := ledger.omegaU
  omegaV := ledger.omegaV
  ownerRelation := ledger.localRelation
  matchingGraph := ledger.matchingGraph
  ownerRelation_subset_matchingGraph := ledger.localRelation_subset_matchingGraph
  matchingGraph_injective := ledger.matchingGraph_injective
  matchingGraph_omega := ledger.matchingGraph_omega

theorem ownerTrace_iUnion_subset_ownerRelation_iUnion
    (ledger : SameDepthOneFusionPairTraceLedger Owner P_U P_V) :
    (⋃ o : Owner, ledger.ownerTrace o) ⊆
      (toParallelMatchingOwnerModel ledger).ownerRelation_iUnion := by
  intro p hp
  rcases Set.mem_iUnion.1 hp with ⟨o, ho⟩
  exact Set.mem_iUnion.2 ⟨o, ledger.ownerTrace_subset_localRelation o ho⟩

section EndpointWitnesses

variable [Fintype P_U] [Nontrivial P_U] [Fintype P_V] [Nontrivial P_V]

/-- Conditional consumer theorem: if the named owner traces really are
same-depth-one, cover the global trace, and each feed into an injective local
matching fixed at the distinguished endpoints, then some endpoint pair avoids
the entire global trace. -/
theorem exists_endpointPair_avoiding_sameDepthOneFusionPair_globalTrace
    (ledger : SameDepthOneFusionPairTraceLedger Owner P_U P_V) :
    ∃ p : P_U × P_V, p ∉ ledger.globalTrace := by
  obtain ⟨p, hp⟩ :=
    ParallelMatchingOwnerModel.exists_endpointPair_avoiding_all_ownerRelations
      (model := toParallelMatchingOwnerModel ledger)
  refine ⟨p, ?_⟩
  rw [ledger.globalTrace_eq_iUnion_ownerTrace]
  intro hpTrace
  exact hp (ownerTrace_iUnion_subset_ownerRelation_iUnion ledger hpTrace)

end EndpointWitnesses

end SameDepthOneFusionPairTraceLedger

end PermGroupBoolean.Q2fpf
