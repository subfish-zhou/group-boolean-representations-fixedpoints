import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.CriticalFrontierHunterNoncover

namespace PermGroupBoolean.Q2fpf

open scoped BigOperators

/-- A local fusion transport is an honest equivalence between two mode factors
with distinguished endpoints `Ω_U`,`Ω_V`, and it is required to fix those
endpoints literally.  This file stays local and conditional: it packages only
transport-graph facts and Hunter-style noncover adapters, and it does not
duplicate the owner-weight/global frontier theorems from
`CriticalFrontierHunterNoncover` or claim any automatic connection to
`Q2fpfMain`. -/
structure FixedOmegaTransport (U : Type*) (V : Type*) where
  omegaU : U
  omegaV : V
  toEquiv : U ≃ V
  map_omega : toEquiv omegaU = omegaV

namespace FixedOmegaTransport

variable {U V : Type*} (τ : FixedOmegaTransport U V)

/-- The literal graph of a local fixed-`Ω` transport. -/
noncomputable def graph [Fintype U] [DecidableEq U] [DecidableEq V] :
    Finset (U × V) :=
  Finset.univ.image fun u => (u, τ.toEquiv u)

/-- The punctured source factor `U \ {Ω_U}`. -/
noncomputable def puncturedSource [Fintype U] [DecidableEq U] : Finset U :=
  Finset.univ.erase τ.omegaU

/-- The punctured target factor `V \ {Ω_V}`. -/
noncomputable def puncturedTarget [Fintype V] [DecidableEq V] : Finset V :=
  Finset.univ.erase τ.omegaV

/-- The punctured product `(U \ {Ω_U}) × (V \ {Ω_V})`. -/
noncomputable def puncturedProduct
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    Finset (U × V) :=
  (τ.puncturedSource).product (τ.puncturedTarget)

/-- The graph restricted by puncturing the source literally. -/
noncomputable def sourcePuncturedGraph
    [Fintype U] [DecidableEq U] [DecidableEq V] :
    Finset (U × V) :=
  (τ.puncturedSource).image fun u => (u, τ.toEquiv u)

/-- The graph restricted to the punctured product. -/
noncomputable def puncturedGraph
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    Finset (U × V) :=
  (τ.graph).filter fun p => p ∈ τ.puncturedProduct

@[simp] theorem mem_graph
    [Fintype U] [DecidableEq U] [DecidableEq V] {u : U} {v : V} :
    (u, v) ∈ τ.graph ↔ v = τ.toEquiv u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨u', -, hp⟩
    cases hp
    rfl
  · intro hv
    refine Finset.mem_image.mpr ?_
    refine ⟨u, Finset.mem_univ _, ?_⟩
    simp [hv]

@[simp] theorem mem_puncturedSource
    [Fintype U] [DecidableEq U] {u : U} :
    u ∈ τ.puncturedSource ↔ u ≠ τ.omegaU := by
  simp [puncturedSource]

@[simp] theorem mem_puncturedTarget
    [Fintype V] [DecidableEq V] {v : V} :
    v ∈ τ.puncturedTarget ↔ v ≠ τ.omegaV := by
  simp [puncturedTarget]

@[simp] theorem mem_sourcePuncturedGraph
    [Fintype U] [DecidableEq U] [DecidableEq V] {u : U} {v : V} :
    (u, v) ∈ τ.sourcePuncturedGraph ↔
      u ≠ τ.omegaU ∧ v = τ.toEquiv u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨u', hu', hp⟩
    cases hp
    exact ⟨by simpa using hu', rfl⟩
  · rintro ⟨hu, hv⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨u, by simpa using hu, ?_⟩
    simp [hv]

theorem apply_eq_omega_iff {u : U} :
    τ.toEquiv u = τ.omegaV ↔ u = τ.omegaU := by
  constructor
  · intro hu
    exact τ.toEquiv.injective (hu.trans τ.map_omega.symm)
  · intro hu
    simpa [hu] using τ.map_omega

theorem apply_ne_omega_of_ne_omega {u : U} (hu : u ≠ τ.omegaU) :
    τ.toEquiv u ≠ τ.omegaV := by
  intro huv
  exact hu ((τ.apply_eq_omega_iff).1 huv)

theorem symm_apply_eq_omega_iff {v : V} :
    τ.toEquiv.symm v = τ.omegaU ↔ v = τ.omegaV := by
  constructor
  · intro hv
    calc
      v = τ.toEquiv (τ.toEquiv.symm v) := by simp
      _ = τ.toEquiv τ.omegaU := by simp [hv]
      _ = τ.omegaV := τ.map_omega
  · intro hv
    calc
      τ.toEquiv.symm v = τ.toEquiv.symm τ.omegaV := by simp [hv]
      _ = τ.omegaU := by
        simpa using (congrArg τ.toEquiv.symm τ.map_omega).symm

theorem symm_apply_ne_omega_of_ne_omega {v : V} (hv : v ≠ τ.omegaV) :
    τ.toEquiv.symm v ≠ τ.omegaU := by
  intro hvu
  exact hv ((τ.symm_apply_eq_omega_iff).1 hvu)

@[simp] theorem omegaPair_mem_graph
    [Fintype U] [DecidableEq U] [DecidableEq V] :
    (τ.omegaU, τ.omegaV) ∈ τ.graph := by
  simp [τ.map_omega]

theorem puncturedGraph_eq_sourcePuncturedGraph
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    τ.puncturedGraph = τ.sourcePuncturedGraph := by
  ext p
  rcases p with ⟨u, v⟩
  constructor
  · intro hp
    rw [puncturedGraph, Finset.mem_filter] at hp
    rcases hp with ⟨hGraph, hProd⟩
    have hv : v = τ.toEquiv u := (τ.mem_graph).1 hGraph
    have hu : u ≠ τ.omegaU := by
      exact (τ.mem_puncturedSource).1 (Finset.mem_product.mp hProd).1
    exact (τ.mem_sourcePuncturedGraph).2 ⟨hu, hv⟩
  · intro hp
    rcases (τ.mem_sourcePuncturedGraph).1 hp with ⟨hu, hv⟩
    rw [puncturedGraph, Finset.mem_filter]
    refine ⟨(τ.mem_graph).2 hv, ?_⟩
    refine Finset.mem_product.mpr ?_
    refine ⟨(τ.mem_puncturedSource).2 hu, ?_⟩
    exact (τ.mem_puncturedTarget).2 <| by
      simpa [hv] using τ.apply_ne_omega_of_ne_omega hu

@[simp] theorem card_puncturedSource
    [Fintype U] [DecidableEq U] :
    (τ.puncturedSource).card = Fintype.card U - 1 := by
  rw [puncturedSource, Finset.card_erase_of_mem, Finset.card_univ]
  simp

@[simp] theorem card_puncturedTarget
    [Fintype V] [DecidableEq V] :
    (τ.puncturedTarget).card = Fintype.card V - 1 := by
  rw [puncturedTarget, Finset.card_erase_of_mem, Finset.card_univ]
  simp

@[simp] theorem card_sourcePuncturedGraph
    [Fintype U] [DecidableEq U] [DecidableEq V] :
    (τ.sourcePuncturedGraph).card = (τ.puncturedSource).card := by
  unfold sourcePuncturedGraph
  exact Finset.card_image_of_injective _ <| by
    intro a b hab
    exact congrArg Prod.fst hab

theorem card_puncturedSource_eq_card_puncturedTarget
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    (τ.puncturedSource).card = (τ.puncturedTarget).card := by
  have hCard : Fintype.card U = Fintype.card V := Fintype.card_congr τ.toEquiv
  rw [τ.card_puncturedSource, τ.card_puncturedTarget]
  omega

@[simp] theorem card_puncturedGraph
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    (τ.puncturedGraph).card = (τ.puncturedSource).card := by
  rw [τ.puncturedGraph_eq_sourcePuncturedGraph, τ.card_sourcePuncturedGraph]

theorem card_puncturedGraph_eq_card_puncturedTarget
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    (τ.puncturedGraph).card = (τ.puncturedTarget).card := by
  rw [τ.card_puncturedGraph, τ.card_puncturedSource_eq_card_puncturedTarget]

@[simp] theorem card_graph
    [Fintype U] [DecidableEq U] [DecidableEq V] :
    (τ.graph).card = Fintype.card U := by
  unfold graph
  calc
    (Finset.univ.image fun u => (u, τ.toEquiv u)).card = (Finset.univ : Finset U).card := by
      exact Finset.card_image_of_injective _ <| by
        intro a b hab
        exact congrArg Prod.fst hab
    _ = Fintype.card U := Finset.card_univ

theorem card_graph_eq_card_target
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    (τ.graph).card = Fintype.card V := by
  rw [τ.card_graph]
  simpa using (Fintype.card_congr τ.toEquiv)

end FixedOmegaTransport

/-- Owner-indexed local fixed-`Ω` transport data.  This is again a local graph
adapter only: each owner carries an honest equivalence fixing the common
endpoints, and the resulting graph theorems are purely conditional on that
data. -/
structure FixedOmegaTransportFamily (Owner : Type*) (U : Type*) (V : Type*) where
  omegaU : U
  omegaV : V
  transport : Owner → U ≃ V
  map_omega : ∀ o : Owner, transport o omegaU = omegaV

namespace FixedOmegaTransportFamily

variable {Owner U V : Type*} (F : FixedOmegaTransportFamily Owner U V)

/-- View one owner's local transport as a standalone fixed-`Ω` equivalence. -/
def transportAt (o : Owner) : FixedOmegaTransport U V where
  omegaU := F.omegaU
  omegaV := F.omegaV
  toEquiv := F.transport o
  map_omega := F.map_omega o

/-- The literal graph for a chosen owner. -/
noncomputable def graph [Fintype U] [DecidableEq U] [DecidableEq V]
    (o : Owner) : Finset (U × V) :=
  (F.transportAt o).graph

@[simp] theorem omegaPair_mem_graph
    [Fintype U] [DecidableEq U] [DecidableEq V] (o : Owner) :
    (F.omegaU, F.omegaV) ∈ F.graph o := by
  simpa [graph, transportAt] using (F.transportAt o).omegaPair_mem_graph

private theorem univ_biUnion_pair_graph_eq_union
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {o₁ o₂ : Owner} :
    (Finset.univ.biUnion fun i : Fin 2 =>
      if i = 0 then F.graph o₁ else F.graph o₂) =
        F.graph o₁ ∪ F.graph o₂ := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    fin_cases i
    · simpa using Or.inl hpi
    · simpa using Or.inr hpi
  · intro hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact Finset.mem_biUnion.mpr ⟨0, by simp, by simp [hp1]⟩
    · exact Finset.mem_biUnion.mpr ⟨1, by simp, by simp [hp2]⟩

/-- Any two owner-designated graphs in a fixed-`Ω` family have the literal
common point `(Ω_U, Ω_V)`. -/
theorem pair_graphs_common_point
    [Fintype U] [DecidableEq U] [DecidableEq V]
    {o₁ o₂ : Owner} :
    (F.omegaU, F.omegaV) ∈ F.graph o₁ ∩ F.graph o₂ := by
  simp [F.omegaPair_mem_graph o₁, F.omegaPair_mem_graph o₂]

/-- Two owner-designated graphs cannot cover the full product once the common
fixed-`Ω` point is fed into the existing Hunter common-point theorem and the
factor size is nondegenerate.  This statement is intentionally honest: it uses
only the two local graphs themselves, and it does not assume the owner labels
or transport functions are distinct. -/
theorem card_union_graph_lt_card_univ_of_two_le
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {o₁ o₂ : Owner}
    (hCardU : 2 ≤ Fintype.card U) :
    (F.graph o₁ ∪ F.graph o₂).card < Fintype.card (U × V) := by
  let S : Finset (Fin 2) := Finset.univ
  let E : Fin 2 → Finset (U × V) := fun i =>
    if i = 0 then F.graph o₁ else F.graph o₂
  have hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
    refine ⟨0, by simp [S], 1, by simp [S], by decide⟩
  have hx : ∀ i ∈ S, (F.omegaU, F.omegaV) ∈ E i := by
    intro i hi
    fin_cases i
    · simp [E, F.omegaPair_mem_graph o₁]
    · simp [E, F.omegaPair_mem_graph o₂]
  have hCardProd : Fintype.card (U × V) = Fintype.card U * Fintype.card U := by
    rw [Fintype.card_prod, Fintype.card_congr (F.transport o₁)]
  have hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card (U × V) := by
    have hCard1 : (F.graph o₁).card = Fintype.card U := by
      simp [FixedOmegaTransportFamily.graph]
    have hCard2 : (F.graph o₂).card = Fintype.card U := by
      simp [FixedOmegaTransportFamily.graph]
    calc
      (∑ i ∈ S, (E i).card) = (F.graph o₁).card + (F.graph o₂).card := by
        simp [S, E]
      _ = 2 * Fintype.card U := by
        rw [hCard1, hCard2]
        omega
      _ ≤ Fintype.card (U × V) := by
        rw [hCardProd]
        calc
          2 * Fintype.card U = Fintype.card U * 2 := by rw [Nat.mul_comm]
          _ ≤ Fintype.card U * Fintype.card U := Nat.mul_le_mul_left _ hCardU
  have hStrict :=
    strict_hunter_card_biUnion_lt_card_of_commonPoint_of_sum_card_le
      (X := U × V) (S := S) E hTwo hx hSum
  rw [F.univ_biUnion_pair_graph_eq_union] at hStrict
  exact hStrict

/-- Hunter-style escape witness for two owner-designated graphs. -/
theorem exists_escape_pair_of_two_le
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {o₁ o₂ : Owner}
    (hCardU : 2 ≤ Fintype.card U) :
    ∃ p : U × V, p ∉ F.graph o₁ ∪ F.graph o₂ := by
  let S : Finset (Fin 2) := Finset.univ
  let E : Fin 2 → Finset (U × V) := fun i =>
    if i = 0 then F.graph o₁ else F.graph o₂
  have hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
    refine ⟨0, by simp [S], 1, by simp [S], by decide⟩
  have hx : ∀ i ∈ S, (F.omegaU, F.omegaV) ∈ E i := by
    intro i hi
    fin_cases i
    · simp [E, F.omegaPair_mem_graph o₁]
    · simp [E, F.omegaPair_mem_graph o₂]
  have hCardProd : Fintype.card (U × V) = Fintype.card U * Fintype.card U := by
    rw [Fintype.card_prod, Fintype.card_congr (F.transport o₁)]
  have hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card (U × V) := by
    have hCard1 : (F.graph o₁).card = Fintype.card U := by
      simp [FixedOmegaTransportFamily.graph]
    have hCard2 : (F.graph o₂).card = Fintype.card U := by
      simp [FixedOmegaTransportFamily.graph]
    calc
      (∑ i ∈ S, (E i).card) = (F.graph o₁).card + (F.graph o₂).card := by
        simp [S, E]
      _ = 2 * Fintype.card U := by
        rw [hCard1, hCard2]
        omega
      _ ≤ Fintype.card (U × V) := by
        rw [hCardProd]
        calc
          2 * Fintype.card U = Fintype.card U * 2 := by rw [Nat.mul_comm]
          _ ≤ Fintype.card U * Fintype.card U := Nat.mul_le_mul_left _ hCardU
  obtain ⟨p, hp⟩ :=
    exists_escape_point_of_sum_card_le_of_commonPoint
      (X := U × V) (S := S) E hTwo hx hSum
  refine ⟨p, ?_⟩
  intro hpUnion
  have hpBiUnion : p ∈ (Finset.univ.biUnion fun i : Fin 2 =>
      if i = 0 then F.graph o₁ else F.graph o₂) := by
    rw [F.univ_biUnion_pair_graph_eq_union]
    exact hpUnion
  rcases Finset.mem_biUnion.mp hpBiUnion with ⟨i, hi, hpi⟩
  exact hp i hi hpi

private theorem univ_biUnion_graph_eq_three_union
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F3 : FixedOmegaTransportFamily (Fin 3) U V) :
    (Finset.univ.biUnion fun i : Fin 3 => F3.graph i) =
      F3.graph 0 ∪ F3.graph 1 ∪ F3.graph 2 := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    fin_cases i
    · simpa using Or.inl hpi
    · simpa using Or.inr (Or.inl hpi)
    · simpa using Or.inr (Or.inr hpi)
  · intro hp
    rw [Finset.mem_union] at hp
    rcases hp with hp01 | hp2
    · rw [Finset.mem_union] at hp01
      rcases hp01 with hp0 | hp1
      · exact Finset.mem_biUnion.mpr ⟨0, by simp, hp0⟩
      · exact Finset.mem_biUnion.mpr ⟨1, by simp, hp1⟩
    · exact Finset.mem_biUnion.mpr ⟨2, by simp, hp2⟩

/-- Three owner graphs over a `Fin 3` owner family still form only a local
graph theorem: in the exact `3 × 3` situation they do not cover the full
product, because the shared fixed-`Ω` point lets the imported Hunter theorem
force strict loss. -/
theorem three_graphs_union_lt_card_univ_of_card_three
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F3 : FixedOmegaTransportFamily (Fin 3) U V)
    (hCardU : Fintype.card U = 3) :
    (F3.graph 0 ∪ F3.graph 1 ∪ F3.graph 2).card < Fintype.card (U × V) := by
  let S : Finset (Fin 3) := Finset.univ
  let E : Fin 3 → Finset (U × V) := fun i => F3.graph i
  have hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
    refine ⟨0, by simp [S], 1, by simp [S], by decide⟩
  have hx : ∀ i ∈ S, (F3.omegaU, F3.omegaV) ∈ E i := by
    intro i hi
    simp [E]
  have hCardV : Fintype.card V = 3 := by
    calc
      Fintype.card V = Fintype.card U := by
        symm
        exact Fintype.card_congr (F3.transport 0)
      _ = 3 := hCardU
  have hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card (U × V) := by
    calc
      (∑ i ∈ S, (E i).card) = 9 := by
        simp [S, E, FixedOmegaTransportFamily.graph, FixedOmegaTransport.card_graph, hCardU]
      _ ≤ Fintype.card (U × V) := by
        rw [Fintype.card_prod, hCardU, hCardV]
  have hStrict :=
    strict_hunter_card_biUnion_lt_card_of_commonPoint_of_sum_card_le
      (X := U × V) (S := S) E hTwo hx hSum
  simpa [S, E, univ_biUnion_graph_eq_three_union F3] using hStrict

/-- Explicit escape witness for the local `Fin 3` mixed-owner frontier:
three fixed-`Ω` transport graphs on `3 × 3` leave a point outside their union. -/
theorem exists_escape_three_graphs_of_card_three
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F3 : FixedOmegaTransportFamily (Fin 3) U V)
    (hCardU : Fintype.card U = 3) :
    ∃ p : U × V, p ∉ F3.graph 0 ∪ F3.graph 1 ∪ F3.graph 2 := by
  let S : Finset (Fin 3) := Finset.univ
  let E : Fin 3 → Finset (U × V) := fun i => F3.graph i
  have hTwo : ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
    refine ⟨0, by simp [S], 1, by simp [S], by decide⟩
  have hx : ∀ i ∈ S, (F3.omegaU, F3.omegaV) ∈ E i := by
    intro i hi
    simp [E]
  have hCardV : Fintype.card V = 3 := by
    calc
      Fintype.card V = Fintype.card U := by
        symm
        exact Fintype.card_congr (F3.transport 0)
      _ = 3 := hCardU
  have hSum : (∑ i ∈ S, (E i).card) ≤ Fintype.card (U × V) := by
    calc
      (∑ i ∈ S, (E i).card) = 9 := by
        simp [S, E, FixedOmegaTransportFamily.graph, FixedOmegaTransport.card_graph, hCardU]
      _ ≤ Fintype.card (U × V) := by
        rw [Fintype.card_prod, hCardU, hCardV]
  obtain ⟨p, hp⟩ :=
    exists_escape_point_of_sum_card_le_of_commonPoint
      (X := U × V) (S := S) E hTwo hx hSum
  refine ⟨p, ?_⟩
  intro hpUnion
  have hpBiUnion : p ∈ S.biUnion E := by
    simpa [S, E, univ_biUnion_graph_eq_three_union F3] using hpUnion
  rcases Finset.mem_biUnion.mp hpBiUnion with ⟨i, hi, hpi⟩
  exact hp i hi hpi

end FixedOmegaTransportFamily

end PermGroupBoolean.Q2fpf
