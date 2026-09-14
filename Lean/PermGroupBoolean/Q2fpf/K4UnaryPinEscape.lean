import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ActualK4ListCore
import PermGroupBoolean.Q2fpf.OrdinaryK4PrivateFibreNoncover

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

/-- Endpoint equality on a `K4` edge for a ternary code. -/
def EdgeMonochromatic (c : Fin 4 → Fin 3) (e : K4Edge) : Prop :=
  c (K4Edge.endpoints e).1 = c (K4Edge.endpoints e).2

/-- A fixed ternary coloring whose unique monochromatic edge is the chosen `e`. -/
def code_for_edge : K4Edge → Fin 4 → Fin 3
  | .e01 => fun v =>
      match v with
      | 0 => 0
      | 1 => 0
      | 2 => 1
      | 3 => 2
  | .e02 => fun v =>
      match v with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 2
  | .e03 => fun v =>
      match v with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 0
  | .e12 => fun v =>
      match v with
      | 0 => 1
      | 1 => 0
      | 2 => 0
      | 3 => 2
  | .e13 => fun v =>
      match v with
      | 0 => 1
      | 1 => 0
      | 2 => 2
      | 3 => 0
  | .e23 => fun v =>
      match v with
      | 0 => 1
      | 1 => 2
      | 2 => 0
      | 3 => 0

/-- The chosen edge is the only monochromatic one for `code_for_edge`. -/
theorem code_for_edge_unique_iff (e e' : K4Edge) :
    EdgeMonochromatic (code_for_edge e) e' ↔ e' = e := by
  fin_cases e <;> fin_cases e' <;>
    simp [EdgeMonochromatic, code_for_edge, K4Edge.endpoints]

/-- The chosen edge is monochromatic for `code_for_edge`. -/
theorem code_for_edge_monochrome (e : K4Edge) :
    EdgeMonochromatic (code_for_edge e) e := by
  exact (code_for_edge_unique_iff e e).2 rfl

/-- Any monochromatic edge for `code_for_edge e` must equal `e`. -/
theorem code_for_edge_unique (e e' : K4Edge) :
    EdgeMonochromatic (code_for_edge e) e' → e' = e :=
  (code_for_edge_unique_iff e e').1

/-- Relabel a ternary code by an honest permutation of `Fin 3`. -/
def relabel_code (rho : Equiv.Perm (Fin 3)) (c : Fin 4 → Fin 3) : Fin 4 → Fin 3 :=
  fun v => rho (c v)

/-- Relabeling preserves and reflects endpoint equality on every edge. -/
theorem relabel_preserves_edge_eq
    {rho : Equiv.Perm (Fin 3)} {c : Fin 4 → Fin 3} (e : K4Edge) :
    EdgeMonochromatic (relabel_code rho c) e ↔ EdgeMonochromatic c e := by
  show rho (c (K4Edge.endpoints e).1) = rho (c (K4Edge.endpoints e).2) ↔
      c (K4Edge.endpoints e).1 = c (K4Edge.endpoints e).2
  constructor
  · intro h
    exact rho.injective h
  · intro h
    exact congrArg rho h

private def alternateColor (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else 0

private theorem alternateColor_ne (i : Fin 3) : alternateColor i ≠ i := by
  by_cases hi : i = 0
  · simp [alternateColor, hi]
  · have h0 : (0 : Fin 3) ≠ i := by
      intro h
      exact hi h.symm
    simp [alternateColor, hi, h0]

private def relabelAwayFrom (common pin : Fin 3) : Equiv.Perm (Fin 3) :=
  if _ : common = pin then Equiv.swap common (alternateColor common) else Equiv.refl _

private theorem relabelAwayFrom_apply_common_ne_pin (common pin : Fin 3) :
    relabelAwayFrom common pin common ≠ pin := by
  by_cases h : common = pin
  · subst h
    simp [relabelAwayFrom, alternateColor_ne]
  · simp [relabelAwayFrom, h]

/-- For any edge/root/pin, there is a ternary coloring with `e` as its unique
monochromatic edge and whose root color avoids the prescribed pin. The
avoidance is obtained by relabeling the base coloring by an `S3` permutation. -/
theorem exists_code_unique_avoiding_root_pin
    (e : K4Edge) (root : Fin 4) (pin : Fin 3) :
    ∃ c : Fin 4 → Fin 3,
      (∀ e' : K4Edge, EdgeMonochromatic c e' ↔ e' = e) ∧
      c root ≠ pin := by
  let c0 := code_for_edge e
  let rho := relabelAwayFrom (c0 root) pin
  refine ⟨relabel_code rho c0, ?_, ?_⟩
  · intro e'
    rw [relabel_preserves_edge_eq (rho := rho) (c := c0) (e := e')]
    exact code_for_edge_unique_iff e e'
  · change rho (c0 root) ≠ pin
    simpa [rho] using relabelAwayFrom_apply_common_ne_pin (c0 root) pin

section ActualAdapter

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {baseMap : BoolSeq n → BoolSeq n}
variable {patchedMap : NowhereZeroGMap G}

/-- Honest actual pair equality on an edge: both endpoints pick the same slot
label in their respective concrete three-point palettes. -/
def PairEqOnEdge
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment)
    (e : K4Edge) : Prop :=
  ∃ label : Fin 3,
    d.memberOfSlot (K4Edge.endpoints e).1 label = a (K4Edge.endpoints e).1 ∧
    d.memberOfSlot (K4Edge.endpoints e).2 label = a (K4Edge.endpoints e).2

/-- Honest actual unary pin: the concrete palette member at `root` is the
member sitting in slot `pin`. -/
def UnaryPin
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment)
    (root : Fin 4)
    (pin : Fin 3) : Prop :=
  a root = d.memberOfSlot root pin

/-- Pair equality is exactly equality of the induced `Fin 3` code labels. -/
theorem pairEqOnEdge_iff_assignmentCode_eq
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment)
    (e : K4Edge) :
    PairEqOnEdge d a e ↔ EdgeMonochromatic (d.assignmentCode a) e := by
  constructor
  · rintro ⟨label, hi, hj⟩
    have hicode : d.assignmentCode a (K4Edge.endpoints e).1 = label := by
      change (d.memberEquiv (K4Edge.endpoints e).1).symm (a (K4Edge.endpoints e).1) = label
      rw [← hi]
      simp [ActualK4ListCoreData.memberEquiv, ActualK4ListCoreData.memberOfSlot]
    have hjcode : d.assignmentCode a (K4Edge.endpoints e).2 = label := by
      change (d.memberEquiv (K4Edge.endpoints e).2).symm (a (K4Edge.endpoints e).2) = label
      rw [← hj]
      simp [ActualK4ListCoreData.memberEquiv, ActualK4ListCoreData.memberOfSlot]
    simpa [EdgeMonochromatic] using hicode.trans hjcode.symm
  · intro h
    refine ⟨d.assignmentCode a (K4Edge.endpoints e).1, ?_, ?_⟩
    · change d.memberOfSlot (K4Edge.endpoints e).1
        ((d.memberEquiv (K4Edge.endpoints e).1).symm (a (K4Edge.endpoints e).1)) =
          a (K4Edge.endpoints e).1
      exact (d.memberEquiv (K4Edge.endpoints e).1).apply_symm_apply
        (a (K4Edge.endpoints e).1)
    · rw [show d.assignmentCode a (K4Edge.endpoints e).1 =
          d.assignmentCode a (K4Edge.endpoints e).2 by
          simpa [EdgeMonochromatic] using h]
      change d.memberOfSlot (K4Edge.endpoints e).2
        ((d.memberEquiv (K4Edge.endpoints e).2).symm (a (K4Edge.endpoints e).2)) =
          a (K4Edge.endpoints e).2
      exact (d.memberEquiv (K4Edge.endpoints e).2).apply_symm_apply
        (a (K4Edge.endpoints e).2)

/-- Unary pin is exactly equality of the induced code to the desired slot. -/
theorem unaryPin_iff_assignmentCode_eq
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment)
    (root : Fin 4)
    (pin : Fin 3) :
    UnaryPin d a root pin ↔ d.assignmentCode a root = pin := by
  constructor
  · intro h
    change (d.memberEquiv root).symm (a root) = pin
    rw [h]
    simp [ActualK4ListCoreData.memberEquiv, ActualK4ListCoreData.memberOfSlot]
  · intro h
    change a root = d.memberOfSlot root pin
    rw [← h]
    change a root =
      d.memberOfSlot root ((d.memberEquiv root).symm (a root))
    exact ((d.memberEquiv root).apply_symm_apply (a root)).symm

/-- Lift a pure ternary code to the dependent actual palette assignment by
choosing, at each vertex, the concrete palette member in the requested slot. -/
noncomputable def assignment_of_code
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (c : Fin 4 → Fin 3) :
    d.PaletteAssignment :=
  fun v => d.memberOfSlot v (c v)

@[simp] theorem assignmentCode_assignment_of_code
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (c : Fin 4 → Fin 3) :
    d.assignmentCode (assignment_of_code d c) = c := by
  funext v
  simp [assignment_of_code, ActualK4ListCoreData.assignmentCode,
    ActualK4ListCoreData.memberEquiv, ActualK4ListCoreData.memberOfSlot]

@[simp] theorem pairEqOnEdge_assignment_of_code_iff
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (c : Fin 4 → Fin 3)
    (e : K4Edge) :
    PairEqOnEdge d (assignment_of_code d c) e ↔ EdgeMonochromatic c e := by
  rw [pairEqOnEdge_iff_assignmentCode_eq, assignmentCode_assignment_of_code]

@[simp] theorem unaryPin_assignment_of_code_iff
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (c : Fin 4 → Fin 3)
    (root : Fin 4)
    (pin : Fin 3) :
    UnaryPin d (assignment_of_code d c) root pin ↔ c root = pin := by
  rw [unaryPin_iff_assignmentCode_eq, assignmentCode_assignment_of_code]

/-- Six actual edge-indexed bad events. Each event is required only to be
contained in the corresponding actual pair-equality predicate together with a
unary pin at an arbitrary root. -/
structure SixEventInterface
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap) where
  event : K4Edge → Set d.PaletteAssignment
  root : K4Edge → Fin 4
  pin : K4Edge → Fin 3
  contains :
    ∀ e : K4Edge,
      event e ⊆
        {a | PairEqOnEdge d a e} ∩ {a | UnaryPin d a (root e) (pin e)}

/-- No six-edge family contained in actual pair-equality plus unary-pin events
can cover all actual palette assignments. The witness is built from a unique
collision coloring on one designated edge, then relabeled so that that edge's
chosen root avoids its prescribed pin. -/
theorem six_event_noncover
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (I : SixEventInterface d) :
    ∃ a : d.PaletteAssignment, ∀ e : K4Edge, a ∉ I.event e := by
  let e0 : K4Edge := .e01
  rcases exists_code_unique_avoiding_root_pin e0 (I.root e0) (I.pin e0) with
    ⟨c, hUnique, hAvoid⟩
  refine ⟨assignment_of_code d c, ?_⟩
  intro e hMem
  have hIn :
      PairEqOnEdge d (assignment_of_code d c) e ∧
        UnaryPin d (assignment_of_code d c) (I.root e) (I.pin e) := by
    simpa [Set.mem_setOf_eq] using I.contains e hMem
  by_cases he : e = e0
  · subst he
    have hPin : c (I.root e0) = I.pin e0 := by
      exact (unaryPin_assignment_of_code_iff d c (I.root e0) (I.pin e0)).mp hIn.2
    exact hAvoid hPin
  · have hMono : EdgeMonochromatic c e := by
      exact (pairEqOnEdge_assignment_of_code_iff d c e).mp hIn.1
    exact he ((hUnique e).mp hMono)

end ActualAdapter

section ExternalAdapter

/-- Pure finite assignment for the external-root variant: a ternary `K4`
coloring together with one independent external unary color. -/
structure ExternalAssignment where
  code : Fin 4 → Fin 3
  ext : Fin 3

/-- Edge equality in the external-root model. -/
def ExternalPairEq (a : ExternalAssignment) (e : K4Edge) : Prop :=
  EdgeMonochromatic a.code e

/-- Unary pin on the independent external coordinate. -/
def ExternalUnaryPin (a : ExternalAssignment) (pin : Fin 3) : Prop :=
  a.ext = pin

/-- The basic bad event for the external-root model. -/
def external_event
    (pin : K4Edge → Fin 3)
    (a : ExternalAssignment)
    (e : K4Edge) : Prop :=
  ExternalPairEq a e ∧ ExternalUnaryPin a (pin e)

/-- Data-only six-event interface for the external-root model. -/
structure ExternalSixEventInterface where
  event : K4Edge → Set ExternalAssignment
  pin : K4Edge → Fin 3
  contains : ∀ e : K4Edge, event e ⊆ {a | external_event pin a e}

/-- The external-root six-event family never covers all assignments. The
unique-collision coloring kills five edges; the independent external coordinate
is then chosen away from the remaining pin. -/
theorem six_event_noncover_external
    (I : ExternalSixEventInterface) :
    ∃ a : ExternalAssignment, ∀ e : K4Edge, a ∉ I.event e := by
  let e0 : K4Edge := .e01
  let a : ExternalAssignment :=
    { code := code_for_edge e0
      ext := alternateColor (I.pin e0) }
  refine ⟨a, ?_⟩
  intro e hMem
  have hIn : external_event I.pin a e := by
    simpa [Set.mem_setOf_eq] using I.contains e hMem
  by_cases he : e = e0
  · subst he
    have hPin : alternateColor (I.pin e0) = I.pin e0 := by
      simpa [a, external_event, ExternalPairEq, ExternalUnaryPin] using hIn.2
    exact alternateColor_ne (I.pin e0) hPin
  · have hMono : EdgeMonochromatic (code_for_edge e0) e := by
      simpa [a, external_event, ExternalPairEq, ExternalUnaryPin] using hIn.1
    exact he ((code_for_edge_unique_iff e0 e).mp hMono)

end ExternalAdapter

end PermGroupBoolean.Q2fpf
