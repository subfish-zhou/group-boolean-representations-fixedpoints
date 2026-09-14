import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import PermGroupBoolean.Q2fpf.VariableZeroPatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open SimpleGraph

universe u v w

section GraphPinnedEvents

variable {V : Type u} (Γ : SimpleGraph V)

/-- The bad event on literal endpoints `u`,`v`: they receive the same color, and
that common color equals the prescribed pin. -/
def PinnedLiteralEvent
    (c : V → Fin 3) (u v : V) (pin : Fin 3) : Prop :=
  c u = c v ∧ c u = pin

/-- The same bad event, but attached to an actual edge of `Γ`. -/
noncomputable def PinnedEdgeEvent
    (pin : Γ.edgeSet → Fin 3) (c : V → Fin 3) (e : Γ.edgeSet) : Prop :=
  Sym2.lift
    ⟨fun u v => PinnedLiteralEvent c u v (pin e), by
      intro u v
      apply propext
      constructor <;> rintro ⟨hEq, hPin⟩
      · exact ⟨hEq.symm, by simpa [PinnedLiteralEvent, hEq] using hPin⟩
      · exact ⟨hEq.symm, by simpa [PinnedLiteralEvent, hEq] using hPin⟩⟩
    e.1

@[simp] theorem pinnedEdgeEvent_mk
    (pin : Γ.edgeSet → Fin 3) (c : V → Fin 3)
    {u v : V} (h : Γ.Adj u v) :
    PinnedEdgeEvent (Γ := Γ) pin c ⟨s(u, v), h⟩ ↔
      PinnedLiteralEvent c u v (pin ⟨s(u, v), h⟩) := by
  simp [PinnedEdgeEvent, PinnedLiteralEvent]

/-- Honest edge-criticality for `Fin 3`-coloring: deleting any one edge leaves
the graph properly `3`-colorable. -/
def EdgeCriticalForThreeColoring : Prop :=
  ∀ e : Γ.edgeSet, (Γ.deleteEdges ({e.1} : Set (Sym2 V))).Colorable 3

/-- Honest `4`-critical packaging for the present application. -/
def FourCriticalForThreeColoring : Prop :=
  ¬ Γ.Colorable 3 ∧ EdgeCriticalForThreeColoring Γ

private def alternateColor (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else 0

private theorem alternateColor_ne (i : Fin 3) : alternateColor i ≠ i := by
  by_cases hi : i = 0
  · simp [alternateColor, hi]
  · have h0 : (0 : Fin 3) ≠ i := by
      intro h
      exact hi h.symm
    simp [alternateColor, hi, h0]

private def relabelAwayFrom (common pin : Fin 3) : Fin 3 ≃ Fin 3 :=
  if _h : common = pin then Equiv.swap common (alternateColor common) else Equiv.refl _

private theorem relabelAwayFrom_apply_common_ne_pin (common pin : Fin 3) :
    relabelAwayFrom common pin common ≠ pin := by
  by_cases h : common = pin
  · subst h
    simp [relabelAwayFrom, alternateColor_ne]
  · simp [relabelAwayFrom, h]

/-- Core pinned-edge noncover theorem: an edge-critical `Fin 3`-graph admits a
global three-color assignment that avoids the pinned monochromatic event on
every edge.  The edgeless case is handled directly. -/
theorem exists_assignment_avoiding_all_pinnedEdgeEvents_of_edgeCriticalForThreeColoring
    (pin : Γ.edgeSet → Fin 3)
    (hcritical : EdgeCriticalForThreeColoring Γ) :
    ∃ c : V → Fin 3, ∀ e : Γ.edgeSet, ¬ PinnedEdgeEvent (Γ := Γ) pin c e := by
  classical
  by_cases hEdges : Γ.edgeSet.Nonempty
  · obtain ⟨e₀, he₀mem⟩ := hEdges
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
        have he₀ : Γ.Adj u₀ v₀ := by
          simpa using he₀mem
        let e₀sub : Γ.edgeSet := ⟨s(u₀, v₀), he₀⟩
        obtain ⟨C₀⟩ := hcritical e₀sub
        let ρ : Fin 3 ≃ Fin 3 :=
          if hMono : C₀ u₀ = C₀ v₀ then
            relabelAwayFrom (C₀ u₀) (pin e₀sub)
          else
            Equiv.refl _
        let c : V → Fin 3 := fun x => ρ (C₀ x)
        refine ⟨c, ?_⟩
        intro e
        rcases e with ⟨e, heMem⟩
        induction e using Sym2.ind with
        | _ u v =>
            have he : Γ.Adj u v := by
              simpa using heMem
            let esub : Γ.edgeSet := ⟨s(u, v), he⟩
            by_cases hpair : s(u, v) = s(u₀, v₀)
            · have hesub : esub = e₀sub := by
                apply Subtype.ext
                exact hpair
              intro hEvent
              have hEvent₀ : PinnedEdgeEvent (Γ := Γ) pin c e₀sub := by
                rwa [← hesub]
              have hLit₀ : PinnedLiteralEvent c u₀ v₀ (pin e₀sub) :=
                (pinnedEdgeEvent_mk (Γ := Γ) pin c he₀).1 hEvent₀
              by_cases hMono : C₀ u₀ = C₀ v₀
              · have hPin : ρ (C₀ u₀) ≠ pin e₀sub := by
                  simpa [ρ, hMono] using
                    relabelAwayFrom_apply_common_ne_pin (C₀ u₀) (pin e₀sub)
                exact hPin hLit₀.2
              · exact hMono (ρ.injective hLit₀.1)
            · intro hEvent
              have hadjDel :
                  (Γ.deleteEdges ({s(u₀, v₀)} : Set (Sym2 V))).Adj u v := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨he, ?_⟩
                simp [hpair]
              have hneq : C₀ u ≠ C₀ v :=
                C₀.valid hadjDel
              have hLit : PinnedLiteralEvent c u v (pin esub) :=
                (pinnedEdgeEvent_mk (Γ := Γ) pin c he).1 hEvent
              exact hneq (ρ.injective hLit.1)
  · refine ⟨fun _ => 0, ?_⟩
    intro e
    exact False.elim (hEdges ⟨e.1, e.2⟩)

/-- Literal-endpoint version of the pinned-edge noncover theorem. -/
theorem exists_assignment_avoiding_all_pinnedLiteralEvents_of_edgeCriticalForThreeColoring
    (pin : Γ.edgeSet → Fin 3)
    (hcritical : EdgeCriticalForThreeColoring Γ) :
    ∃ c : V → Fin 3,
      ∀ ⦃u v : V⦄ (h : Γ.Adj u v),
        ¬ PinnedLiteralEvent c u v (pin ⟨s(u, v), h⟩) := by
  obtain ⟨c, hc⟩ :=
    exists_assignment_avoiding_all_pinnedEdgeEvents_of_edgeCriticalForThreeColoring
      (Γ := Γ) pin hcritical
  refine ⟨c, ?_⟩
  intro u v h
  simpa [PinnedEdgeEvent, PinnedLiteralEvent] using hc ⟨s(u, v), h⟩

/-- The same avoiding assignment under the bundled honest `4`-critical
hypothesis. -/
theorem exists_assignment_avoiding_all_pinnedEdgeEvents_of_fourCritical
    (pin : Γ.edgeSet → Fin 3)
    (hfour : FourCriticalForThreeColoring Γ) :
    ∃ c : V → Fin 3, ∀ e : Γ.edgeSet, ¬ PinnedEdgeEvent (Γ := Γ) pin c e :=
  exists_assignment_avoiding_all_pinnedEdgeEvents_of_edgeCriticalForThreeColoring
    (Γ := Γ) pin hfour.2

/-- Literal-endpoint version under the bundled honest `4`-critical
hypothesis. -/
theorem exists_assignment_avoiding_all_pinnedLiteralEvents_of_fourCritical
    (pin : Γ.edgeSet → Fin 3)
    (hfour : FourCriticalForThreeColoring Γ) :
    ∃ c : V → Fin 3,
      ∀ ⦃u v : V⦄ (h : Γ.Adj u v),
        ¬ PinnedLiteralEvent c u v (pin ⟨s(u, v), h⟩) :=
  exists_assignment_avoiding_all_pinnedLiteralEvents_of_edgeCriticalForThreeColoring
    (Γ := Γ) pin hfour.2

end GraphPinnedEvents

section OwnerAdapter

variable {V : Type u} {Owner : Type v} {Config : Type w}

/-- A graph-model adapter for an owner-indexed bad-event family.  The owner-edge
correspondence is an explicit equivalence, so every graph edge carries exactly
one owner event and distinct owners cannot be silently collapsed onto the same
simple-graph edge. -/
structure PinnedGraphOwnerEventModel where
  graph : SimpleGraph V
  pin : graph.edgeSet → Fin 3
  edgeOfOwner : Owner ≃ graph.edgeSet
  configEquivAssignment : Config ≃ (V → Fin 3)
  ownerEvent : Owner → Set Config
  ownerEvent_iff_pinned :
    ∀ (o : Owner) (x : Config),
      x ∈ ownerEvent o ↔
        PinnedEdgeEvent (Γ := graph) pin (configEquivAssignment x) (edgeOfOwner o)

/-- Transport the graph avoiding-coloring theorem across an explicit one-owner /
one-edge event model. -/
theorem exists_config_avoiding_ownerEvents_of_edgeCriticalForThreeColoring
    (model : PinnedGraphOwnerEventModel
      (V := V) (Owner := Owner) (Config := Config))
    (hcritical : EdgeCriticalForThreeColoring model.graph) :
    ∃ x : Config, ∀ o : Owner, x ∉ model.ownerEvent o := by
  obtain ⟨c, hc⟩ :=
    exists_assignment_avoiding_all_pinnedEdgeEvents_of_edgeCriticalForThreeColoring
      (Γ := model.graph) model.pin hcritical
  refine ⟨model.configEquivAssignment.symm c, ?_⟩
  intro o
  rw [model.ownerEvent_iff_pinned]
  simpa using hc (model.edgeOfOwner o)

/-- Bundled `4`-critical version of the abstract owner-event adapter. -/
theorem exists_config_avoiding_ownerEvents_of_fourCritical
    (model : PinnedGraphOwnerEventModel
      (V := V) (Owner := Owner) (Config := Config))
    (hfour : FourCriticalForThreeColoring model.graph) :
    ∃ x : Config, ∀ o : Owner, x ∉ model.ownerEvent o :=
  exists_config_avoiding_ownerEvents_of_edgeCriticalForThreeColoring model hfour.2

end OwnerAdapter

section VariableZeroPatchAdapter

variable {n : ℕ} {V : Type u}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable (S : Finset (Subgroup (Equiv.Perm (Fin n))))

/-- Explicit owner family for a chosen finite ZZ trace inventory. -/
abbrev VariableZeroPatchZZOwnerFamily :=
  { H : Subgroup (Equiv.Perm (Fin n)) // H ∈ S }

/-- A specialization of the abstract pinned-graph adapter to
`VariableZeroPatchData` and the concrete `variableZeroPatchEventTrace` family,
with an explicit equivalence between named ZZ owners and graph edges. -/
structure VariableZeroPatchZZTracePinnedGraphAdapter where
  graph : SimpleGraph V
  pin : graph.edgeSet → Fin 3
  edgeOfOwner :
    VariableZeroPatchZZOwnerFamily (n := n) S ≃ graph.edgeSet
  configEquivAssignment :
    VariableZeroPatchData (n := n) G t ≃ (V → Fin 3)
  event_iff_pinned :
    ∀ (H : VariableZeroPatchZZOwnerFamily (n := n) S)
      (D : VariableZeroPatchData (n := n) G t),
      D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H.1 ↔
        PinnedEdgeEvent (Γ := graph) pin (configEquivAssignment D) (edgeOfOwner H)

/-- Forget the concrete ZZ trace interpretation and view the data as an abstract
owner-event model. -/
def VariableZeroPatchZZTracePinnedGraphAdapter.toPinnedGraphOwnerEventModel
    (adapter : VariableZeroPatchZZTracePinnedGraphAdapter
      (V := V) (n := n) (G := G) (t := t) S) :
    PinnedGraphOwnerEventModel
      (V := V)
      (Owner := VariableZeroPatchZZOwnerFamily (n := n) S)
      (Config := VariableZeroPatchData (n := n) G t) where
  graph := adapter.graph
  pin := adapter.pin
  edgeOfOwner := adapter.edgeOfOwner
  configEquivAssignment := adapter.configEquivAssignment
  ownerEvent := fun H => variableZeroPatchEventTrace (n := n) (G := G) t H.1
  ownerEvent_iff_pinned := adapter.event_iff_pinned

/-- Concrete ZZ-trace endpoint: from a supplied graph model of the owner traces
and edge-criticality of that graph, obtain an actual variable-zero-patch datum
avoiding every named owner trace in the supplied family. -/
theorem exists_variableZeroPatchData_avoiding_ZZOwnerTraces_of_edgeCriticalForThreeColoring
    (adapter : VariableZeroPatchZZTracePinnedGraphAdapter
      (V := V) (n := n) (G := G) (t := t) S)
    (hcritical : EdgeCriticalForThreeColoring adapter.graph) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H : VariableZeroPatchZZOwnerFamily (n := n) S,
        D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H.1 := by
  obtain ⟨D, hD⟩ :=
    exists_config_avoiding_ownerEvents_of_edgeCriticalForThreeColoring
      (model := adapter.toPinnedGraphOwnerEventModel) hcritical
  refine ⟨D, ?_⟩
  intro H
  simpa [VariableZeroPatchZZTracePinnedGraphAdapter.toPinnedGraphOwnerEventModel] using hD H

/-- Bundled `4`-critical version of the concrete variable-zero-patch ZZ-trace
adapter. -/
theorem exists_variableZeroPatchData_avoiding_ZZOwnerTraces_of_fourCritical
    (adapter : VariableZeroPatchZZTracePinnedGraphAdapter
      (V := V) (n := n) (G := G) (t := t) S)
    (hfour : FourCriticalForThreeColoring adapter.graph) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H : VariableZeroPatchZZOwnerFamily (n := n) S,
        D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H.1 :=
  exists_variableZeroPatchData_avoiding_ZZOwnerTraces_of_edgeCriticalForThreeColoring
    (S := S) adapter hfour.2

end VariableZeroPatchAdapter

end PermGroupBoolean.Q2fpf
