import Mathlib.Combinatorics.SimpleGraph.Basic
import PermGroupBoolean.Q2fpf.ActiveLabelMeet
import PermGroupBoolean.Q2fpf.Bridge2Helpers
import PermGroupBoolean.Q2fpf.HomPairDischarge
import PermGroupBoolean.Q2fpf.SourceDisjointUnionBridge

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable section

/-- The Boolean row of the singleton subset `{v}`. -/
def singletonRow (v : Fin n) : BoolSeq n := fun w => decide (w = v)

/-- The Boolean row of the neighborhood of `v`. -/
def neighborRow (Γ : SimpleGraph (Fin n)) (v : Fin n) : BoolSeq n :=
  fun w => by
    classical
    exact decide (Γ.Adj v w)

/-- The source consisting of all singleton Boolean rows. -/
def singletonSource : Set (BoolSeq n) := {x | ∃ v : Fin n, x = singletonRow v}

@[simp] theorem singletonRow_apply (v w : Fin n) :
    singletonRow v w = decide (w = v) := rfl

@[simp] theorem singletonRow_apply_self (v : Fin n) :
    singletonRow v v = true := by
  simp [singletonRow]

theorem singletonRow_injective : Function.Injective (@singletonRow n) := by
  intro v w hvw
  have h := congrFun hvw v
  simp [singletonRow] at h
  exact h

@[simp] theorem singletonRow_mem_singletonSource (v : Fin n) :
    singletonRow v ∈ singletonSource := by
  exact ⟨v, rfl⟩

@[simp] theorem neighborRow_apply (Γ : SimpleGraph (Fin n)) (v w : Fin n) :
    neighborRow Γ v w = by
      classical
      exact decide (Γ.Adj v w) := rfl

@[simp] theorem neighborRow_self (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    neighborRow Γ v v = false := by
  classical
  simp [neighborRow]

theorem singletonRow_ne_zero (v : Fin n) :
    singletonRow v ≠ (BoolSeq.zero : BoolSeq n) := by
  intro h
  have hval := congrFun h v
  simp [singletonRow, BoolSeq.zero] at hval

theorem singletonRow_ne_one_of_adj
    (Γ : SimpleGraph (Fin n)) {v w : Fin n} (hvw : Γ.Adj v w) :
    singletonRow v ≠ (BoolSeq.one : BoolSeq n) := by
  intro h
  have hneq : w ≠ v := by
    intro hwv
    exact (Γ.ne_of_adj hvw) hwv.symm
  have hval := congrFun h w
  simp [singletonRow, BoolSeq.one, hneq] at hval

theorem neighborRow_ne_zero_of_adj
    (Γ : SimpleGraph (Fin n)) {v w : Fin n} (hvw : Γ.Adj v w) :
    neighborRow Γ v ≠ (BoolSeq.zero : BoolSeq n) := by
  intro h
  have hval := congrFun h w
  classical
  simp [neighborRow, BoolSeq.zero, hvw] at hval

theorem neighborRow_ne_one (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    neighborRow Γ v ≠ (BoolSeq.one : BoolSeq n) := by
  intro h
  have hval := congrFun h v
  classical
  simp [neighborRow, BoolSeq.one] at hval

/-- The automorphism subgroup of `Γ`, expressed directly by adjacency
preservation iff. -/
def graphAutSubgroup (Γ : SimpleGraph (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ v w, Γ.Adj (σ v) (σ w) ↔ Γ.Adj v w}
  one_mem' := by
    intro v w
    simp
  mul_mem' := by
    intro σ τ hσ hτ v w
    simpa [Equiv.Perm.mul_apply] using Iff.trans (hσ (τ v) (τ w)) (hτ v w)
  inv_mem' := by
    intro σ hσ v w
    simpa using (hσ (σ⁻¹ v) (σ⁻¹ w)).symm

@[simp] theorem mem_graphAutSubgroup_iff
    (Γ : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ graphAutSubgroup Γ ↔ ∀ v w, Γ.Adj (σ v) (σ w) ↔ Γ.Adj v w :=
  Iff.rfl

theorem singletonRow_rightAct (v : Fin n) (σ : Equiv.Perm (Fin n)) :
    (singletonRow v).rightAct σ = singletonRow (σ⁻¹ v) := by
  funext w
  simp only [BoolSeq.rightAct_apply, singletonRow_apply]
  congr 1
  exact propext
    ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
     fun h => by rw [h]; exact σ.apply_symm_apply v⟩

theorem neighborRow_rightAct
    (Γ : SimpleGraph (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphAutSubgroup Γ) (v : Fin n) :
    (neighborRow Γ v).rightAct σ = neighborRow Γ (σ⁻¹ v) := by
  funext w
  classical
  change decide (Γ.Adj v (σ w)) = decide (Γ.Adj (σ⁻¹ v) w)
  have hadd :
      Γ.Adj v (σ w) ↔ Γ.Adj (σ⁻¹ v) w := by
    simpa using (hσ (σ⁻¹ v) w)
  by_cases h₂ : Γ.Adj (σ⁻¹ v) w
  · have h₁ : Γ.Adj v (σ w) := hadd.mpr h₂
    simp [h₁]
    exact h₂
  · have h₁ : ¬ Γ.Adj v (σ w) := fun hv => h₂ (hadd.mp hv)
    simp [h₁]
    exact h₂

theorem one_in_fullyFixed (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  funext i
  simp [BoolSeq.one, BoolSeq.rightAct]

theorem eq_zero_or_eq_one_of_constant
    {x : BoolSeq n} (hconst : ∀ v w : Fin n, x v = x w) :
    x = (BoolSeq.zero : BoolSeq n) ∨ x = BoolSeq.one := by
  cases n with
  | zero =>
      left
      funext i
      exact Fin.elim0 i
  | succ m =>
      by_cases h0 : x 0 = false
      · left
        funext i
        calc
          x i = x 0 := hconst i 0
          _ = false := h0
      · right
        have h0' : x 0 = true := by
          cases hx0 : x 0 <;> simp_all
        funext i
        calc
          x i = x 0 := hconst i 0
          _ = true := h0'

theorem mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
    (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ v w : Fin n, ∃ g : G, (g : Equiv.Perm (Fin n)) v = w)
    {x : BoolSeq n} :
    x ∈ fullyFixed G ↔ x = (BoolSeq.zero : BoolSeq n) ∨ x = BoolSeq.one := by
  constructor
  · intro hx
    apply eq_zero_or_eq_one_of_constant
    intro v w
    obtain ⟨g, hg⟩ := htrans w v
    have hfix := congrFun (hx g g.property) w
    simpa [BoolSeq.rightAct, hg] using hfix
  · rintro (rfl | rfl)
    · exact zero_in_fullyFixed G
    · exact one_in_fullyFixed G

theorem outsideStab_eq_top_of_transitive
    (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ v w : Fin n, ∃ g : G, (g : Equiv.Perm (Fin n)) v = w) :
    outsideStab G = ⊤ := by
  apply eq_top_iff.mpr
  intro σ hσ
  change ∀ x ∈ fullyFixed G, x.rightAct σ = x
  intro x hx
  rcases (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive G htrans).mp hx with h | h
  · rw [h]
    funext i
    simp [BoolSeq.zero, BoolSeq.rightAct]
  · rw [h]
    funext i
    simp [BoolSeq.one, BoolSeq.rightAct]

theorem exists_neighbor_of_transitive_edge
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) (v : Fin n) :
    ∃ w : Fin n, Γ.Adj v w := by
  rcases hEdge with ⟨a, b, hab⟩
  rcases htrans a v with ⟨g, hg⟩
  refine ⟨(g : Equiv.Perm (Fin n)) b, ?_⟩
  have himage : Γ.Adj ((g : Equiv.Perm (Fin n)) a) ((g : Equiv.Perm (Fin n)) b) :=
    (g.property a b).2 hab
  simpa [hg] using himage

/-- Choice-free total label whose restriction to `singletonSource` is
`v ↦ neighborRow Γ v`. -/
def singletonNeighborhoodLabel (Γ : SimpleGraph (Fin n)) : BoolSeq n → BoolSeq n :=
  fun x w => by
    classical
    exact decide (∃ v : Fin n, x = singletonRow v ∧ Γ.Adj v w)

theorem singletonNeighborhoodLabel_apply_singleton
    (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    singletonNeighborhoodLabel Γ (singletonRow v) = neighborRow Γ v := by
  funext w
  classical
  have hiff :
      (∃ u : Fin n, singletonRow v = singletonRow u ∧ Γ.Adj u w) ↔ Γ.Adj v w := by
    constructor
    · rintro ⟨u, hu, huw⟩
      simpa [singletonRow_injective hu] using huw
    · intro hvw
      exact ⟨v, rfl, hvw⟩
  by_cases h : Γ.Adj v w
  · have h' : ∃ u : Fin n, singletonRow v = singletonRow u ∧ Γ.Adj u w := hiff.mpr h
    simp [singletonNeighborhoodLabel, neighborRow, h, h']
  · have h' : ¬ ∃ u : Fin n, singletonRow v = singletonRow u ∧ Γ.Adj u w :=
      fun hx => h (hiff.mp hx)
    simp [singletonNeighborhoodLabel, neighborRow, h, h']

/-- The explicit singleton-source / neighborhood-label graph. -/
def singletonNeighborhoodGraph (Γ : SimpleGraph (Fin n)) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | ∃ v : Fin n, p.1 = singletonRow v ∧ p.2 = neighborRow Γ v}

theorem mem_singletonNeighborhoodGraph_iff
    (Γ : SimpleGraph (Fin n)) (p : BoolSeq n × BoolSeq n) :
    p ∈ singletonNeighborhoodGraph Γ ↔
      ∃ v : Fin n, p.1 = singletonRow v ∧ p.2 = neighborRow Γ v :=
  Iff.rfl

@[simp] theorem singletonNeighborhoodGraph_mk_mem
    (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    (singletonRow v, neighborRow Γ v) ∈ singletonNeighborhoodGraph Γ := by
  exact ⟨v, rfl, rfl⟩

/-- The singleton-source neighborhood label attached to a vertex-transitive
graph with at least one edge. -/
def singletonNeighborhoodActiveFPFLabel
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) :
    ActiveFPFLabel (graphAutSubgroup Γ) where
  source := singletonSource
  label := singletonNeighborhoodLabel Γ
  source_outside := by
    intro x hx hxFixed
    rcases hx with ⟨v, rfl⟩
    rcases exists_neighbor_of_transitive_edge Γ htrans hEdge v with ⟨w, hvw⟩
    rcases (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (graphAutSubgroup Γ) htrans).mp hxFixed with hzero | hone
    · exact singletonRow_ne_zero v hzero
    · exact singletonRow_ne_one_of_adj Γ hvw hone
  source_invariant := by
    intro x hx σ hσ
    rcases hx with ⟨v, rfl⟩
    exact ⟨σ⁻¹ v, singletonRow_rightAct v σ⟩
  source_transitive := by
    intro x hx y hy
    rcases hx with ⟨v, rfl⟩
    rcases hy with ⟨w, rfl⟩
    rcases htrans w v with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hginv : ((g : Equiv.Perm (Fin n))⁻¹) v = w := by
      simpa using ((g : Equiv.Perm (Fin n)).symm_apply_eq.mpr hg.symm)
    simp [singletonRow_rightAct, hginv]
  equivariant := by
    intro σ hσ x hx
    rcases hx with ⟨v, rfl⟩
    rw [singletonRow_rightAct,
      singletonNeighborhoodLabel_apply_singleton,
      singletonNeighborhoodLabel_apply_singleton,
      neighborRow_rightAct Γ hσ]
  fpf := by
    intro x hx hEq
    rcases hx with ⟨v, rfl⟩
    have hval := congrFun hEq v
    rw [singletonNeighborhoodLabel_apply_singleton, neighborRow_self] at hval
    simp [singletonRow] at hval
  active := by
    rcases hEdge with ⟨v, w, hvw⟩
    refine ⟨singletonRow v, singletonRow_mem_singletonSource v, ?_⟩
    rw [singletonNeighborhoodLabel_apply_singleton]
    intro hFixed
    rcases (mem_fullyFixed_iff_eq_zero_or_eq_one_of_transitive
      (graphAutSubgroup Γ) htrans).mp hFixed with hzero | hone
    · exact neighborRow_ne_zero_of_adj Γ hvw hzero
    · exact neighborRow_ne_one Γ v hone

theorem labelGraph_singletonNeighborhoodActiveFPFLabel_eq_singletonNeighborhoodGraph
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) :
    labelGraph (singletonNeighborhoodActiveFPFLabel Γ htrans hEdge) =
      singletonNeighborhoodGraph Γ := by
  ext p
  cases p with
  | mk x y =>
      constructor
      · rintro ⟨hpSrc, hpLbl⟩
        rcases hpSrc with ⟨v, rfl⟩
        exact ⟨v, rfl, by
          simpa [singletonNeighborhoodActiveFPFLabel, singletonNeighborhoodLabel_apply_singleton] using hpLbl⟩
      · rintro ⟨v, hv₁, hv₂⟩
        refine ⟨⟨v, hv₁⟩, ?_⟩
        rw [hv₁]
        change y = singletonNeighborhoodLabel Γ (singletonRow v)
        rw [singletonNeighborhoodLabel_apply_singleton]
        exact hv₂

theorem graphAutSubgroup_le_graphStabIn_top_singletonNeighborhoodGraph
    (Γ : SimpleGraph (Fin n)) :
    graphAutSubgroup Γ ≤ graphStabIn ⊤ (singletonNeighborhoodGraph Γ) := by
  intro σ hσ
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨v, hv₁, hv₂⟩
    refine ⟨σ⁻¹ v, ?_, ?_⟩
    · rw [hv₁, singletonRow_rightAct]
    · rw [hv₂, neighborRow_rightAct Γ hσ]
  · have hσinv : σ⁻¹ ∈ graphAutSubgroup Γ := (graphAutSubgroup Γ).inv_mem hσ
    intro p hp
    rcases hp with ⟨v, hv₁, hv₂⟩
    refine ⟨σ v, ?_, ?_⟩
    · rw [hv₁, singletonRow_rightAct]
      simp
    · rw [hv₂, neighborRow_rightAct Γ hσinv]
      simp

theorem graphStabIn_top_singletonNeighborhoodGraph_le_graphAutSubgroup
    (Γ : SimpleGraph (Fin n)) :
    graphStabIn ⊤ (singletonNeighborhoodGraph Γ) ≤ graphAutSubgroup Γ := by
  intro σ hσ
  classical
  intro a b
  have hbase :
      (singletonRow (σ a), neighborRow Γ (σ a)) ∈ singletonNeighborhoodGraph Γ :=
    singletonNeighborhoodGraph_mk_mem Γ (σ a)
  have himage := hσ.2.1 _ hbase
  rcases himage with ⟨u, hu₁, hu₂⟩
  have hu : u = a := by
    apply singletonRow_injective
    simpa [singletonRow_rightAct] using hu₁.symm
  subst u
  have hrows : (neighborRow Γ (σ a)).rightAct σ = neighborRow Γ a := by
    simpa [singletonRow_rightAct] using hu₂
  have hdecEq : decide (Γ.Adj (σ a) (σ b)) = decide (Γ.Adj a b) := by
    simpa [neighborRow, BoolSeq.rightAct] using congrFun hrows b
  constructor
  · intro hab
    have hdec : decide (Γ.Adj (σ a) (σ b)) = true := by
      simpa using hab
    rw [hdecEq] at hdec
    exact (decide_eq_true_iff).mp hdec
  · intro hab
    have hdec : decide (Γ.Adj a b) = true := by
      simpa using hab
    rw [← hdecEq] at hdec
    exact (decide_eq_true_iff).mp hdec

theorem graphStabIn_top_singletonNeighborhoodGraph_eq_graphAutSubgroup
    (Γ : SimpleGraph (Fin n)) :
    graphStabIn ⊤ (singletonNeighborhoodGraph Γ) = graphAutSubgroup Γ := by
  apply le_antisymm
  · exact graphStabIn_top_singletonNeighborhoodGraph_le_graphAutSubgroup Γ
  · exact graphAutSubgroup_le_graphStabIn_top_singletonNeighborhoodGraph Γ

theorem singletonNeighborhood_labelGraph_exact
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) :
    graphStabIn ⊤
        (labelGraph (singletonNeighborhoodActiveFPFLabel Γ htrans hEdge)) =
      graphAutSubgroup Γ := by
  rw [labelGraph_singletonNeighborhoodActiveFPFLabel_eq_singletonNeighborhoodGraph Γ htrans hEdge]
  exact graphStabIn_top_singletonNeighborhoodGraph_eq_graphAutSubgroup Γ

theorem singletonNeighborhood_residualGraph_exact
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) :
    graphStabIn (outsideStab (graphAutSubgroup Γ))
        (residualGraphOf [singletonNeighborhoodActiveFPFLabel Γ htrans hEdge]) =
      graphAutSubgroup Γ := by
  let α := singletonNeighborhoodActiveFPFLabel Γ htrans hEdge
  have hOutside :
      outsideStab (graphAutSubgroup Γ) = ⊤ :=
    outsideStab_eq_top_of_transitive (graphAutSubgroup Γ) htrans
  have hSel :
      graphStabIn (outsideStab (graphAutSubgroup Γ)) (selectedGraph [α]) =
        graphAutSubgroup Γ := by
    rw [hOutside, selectedGraph_singleton_eq_labelGraph α]
    simpa [α] using singletonNeighborhood_labelGraph_exact Γ htrans hEdge
  exact graphStab_residual_eq_G_of_selected_le [α] (le_of_eq hSel)

theorem singletonNeighborhood_recoverable
    (Γ : SimpleGraph (Fin n))
    (htrans : ∀ v w : Fin n, ∃ g : graphAutSubgroup Γ, (g : Equiv.Perm (Fin n)) v = w)
    (hEdge : ∃ v w : Fin n, Γ.Adj v w) :
    RecoverableActiveBaseSelection (graphAutSubgroup Γ) := by
  let α := singletonNeighborhoodActiveFPFLabel Γ htrans hEdge
  refine ⟨[α], by simp [α], singleton_sourcePairwiseDisjoint α, ?_⟩
  simpa [α] using singletonNeighborhood_residualGraph_exact Γ htrans hEdge

end

end PermGroupBoolean.Q2fpf
