import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

/-!
# Conditional multi-root parity/list forest solver

This module formalizes a finite bipartite parity system without group theory.
Positive certificates are recursive leaf-elimination traces whose choices use
only the already solved value at the other endpoint.  Negative certificates
are paths or cycles in the actual factor graph, or a genuinely empty list.
-/

namespace PermGroupBoolean.Q2fpf.MultiRootParityListForest

/-- Boolean xor transport across a pinned owner edge. -/
def transport (pin bit : Bool) : Bool := xor pin bit

/-- Finite-root parity data with genuine root and anchor choice lists. -/
structure System (R A E : Type*) where
  root : E → R
  anchor : E → A
  pin : E → Bool
  rootChoices : R → List Bool
  anchorChoices : A → List Bool

/-- A simultaneous choice of all root and anchor bits. -/
structure Assignment {R A E : Type*} (S : System R A E) where
  rootChoice : R → Bool
  anchorBit : A → Bool

/-- The owner edge is avoided exactly when its endpoint bits violate transport. -/
def edgeAvoided {R A E} (S : System R A E) (x : Assignment S) (e : E) : Prop :=
  x.rootChoice (S.root e) ≠ transport (S.pin e) (x.anchorBit (S.anchor e))

theorem edgeAvoided_iff {R A E} (S : System R A E) (x : Assignment S) (e : E) :
    edgeAvoided S x e ↔
      x.rootChoice (S.root e) ≠ transport (S.pin e) (x.anchorBit (S.anchor e)) := Iff.rfl

/-- Valid assignments respect both families of lists and avoid every edge. -/
def Assignment.valid {R A E} (S : System R A E) (x : Assignment S) : Prop :=
  (∀ r, x.rootChoice r ∈ S.rootChoices r) ∧
  (∀ a, x.anchorBit a ∈ S.anchorChoices a) ∧
  (∀ e, edgeAvoided S x e)

/-- Vertices of the bipartite root-anchor factor graph. -/
inductive Vertex (R A : Type*) where
  | root : R → Vertex R A
  | anchor : A → Vertex R A
deriving DecidableEq

/-- An edge is incident to either of its two typed endpoints. -/
def incident {R A E} (S : System R A E) (v : Vertex R A) (e : E) : Prop :=
  v = .root (S.root e) ∨ v = .anchor (S.anchor e)

/-- The endpoint opposite a given typed endpoint. -/
def other {R A E} (S : System R A E) (v : Vertex R A) (e : E) : Vertex R A :=
  match v with
  | .root _ => .anchor (S.anchor e)
  | .anchor _ => .root (S.root e)

/-- The genuine allowed list attached to a factor-graph vertex. -/
def choices {R A E} (S : System R A E) : Vertex R A → List Bool
  | .root r => S.rootChoices r
  | .anchor a => S.anchorChoices a

def VAssignment (R A : Type*) := Vertex R A → Bool

/-- A root/anchor assignment viewed uniformly on factor-graph vertices. -/
def Assignment.toVertex {R A E} {S : System R A E} (x : Assignment S) : VAssignment R A
  | .root r => x.rootChoice r
  | .anchor a => x.anchorBit a

def assignmentOfVertex {R A E} (S : System R A E) (x : VAssignment R A) : Assignment S :=
  ⟨fun r => x (.root r), fun a => x (.anchor a)⟩

def edgeSafe {R A E} (S : System R A E) (x : VAssignment R A) (e : E) : Prop :=
  x (.root (S.root e)) ≠ transport (S.pin e) (x (.anchor (S.anchor e)))

/-- Local endpoint compatibility in the orientation selected by a leaf step. -/
def compatible {R A E} (S : System R A E) (e : E) (v : Vertex R A)
    (leafValue otherValue : Bool) : Prop :=
  match v with
  | .root _ => leafValue ≠ transport (S.pin e) otherValue
  | .anchor _ => otherValue ≠ transport (S.pin e) leafValue

/-- A genuine leaf elimination: the selected endpoint of the head edge is
absent from every remaining edge. -/
inductive LeafElimination {R A E} (S : System R A E) : List E → Prop
  | nil : LeafElimination S []
  | cons (e : E) (es : List E) (v : Vertex R A) :
      incident S v e →
      (∀ e' ∈ es, ¬ incident S v e') →
      LeafElimination S es →
      LeafElimination S (e :: es)

/-- The factor graph is a forest when all edges occur exactly once in an order
with a genuine endpoint-leaf elimination. -/
def FactorForest {R A E} [Fintype E] [DecidableEq E] (S : System R A E) : Prop :=
  ∃ es : List E, (∀ e, e ∈ es) ∧ es.Nodup ∧ LeafElimination S es

/-- A selectable trace augments leaf elimination with only local data: a base
allowed value per isolated vertex, and at a leaf a function of the already
solved opposite endpoint value. -/
inductive SelectableElimination {R A E} (S : System R A E) : List E → Type _
  | nil (base : ∀ v, {b : Bool // b ∈ choices S v}) : SelectableElimination S []
  | cons (e : E) (es : List E) (v : Vertex R A)
      (atHead : incident S v e)
      (fresh : ∀ e' ∈ es, ¬ incident S v e')
      (choose : Bool → Bool)
      (allowed : ∀ b, choose b ∈ choices S v)
      (safe : ∀ b, compatible S e v (choose b) b)
      (tail : SelectableElimination S es) :
      SelectableElimination S (e :: es)

/-- Overwrite exactly one factor-graph vertex. -/
def overwrite {R A} [DecidableEq R] [DecidableEq A]
    (x : VAssignment R A) (v : Vertex R A) (b : Bool) : VAssignment R A :=
  fun w => if w = v then b else x w

theorem incident_endpoint {R A E} (S : System R A E) {v : Vertex R A} {e : E}
    (h : incident S v e) :
    (v = .root (S.root e) ∧ other S v e = .anchor (S.anchor e)) ∨
    (v = .anchor (S.anchor e) ∧ other S v e = .root (S.root e)) := by
  rcases h with h | h
  · left
    subst v
    simp [other]
  · right
    subst v
    simp [other]

theorem overwrite_safe_of_compatible {R A E} [DecidableEq R] [DecidableEq A]
    (S : System R A E) (x : VAssignment R A) (e : E) (v : Vertex R A)
    (hinc : incident S v e) (b : Bool)
    (h : compatible S e v b (x (other S v e))) :
    edgeSafe S (overwrite x v b) e := by
  rcases incident_endpoint S hinc with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · simpa [edgeSafe, overwrite, compatible, other] using h
  · simpa [edgeSafe, overwrite, compatible, other] using h

theorem overwrite_preserves_nonincident {R A E} [DecidableEq R] [DecidableEq A]
    (S : System R A E) (x : VAssignment R A) (e : E) (v : Vertex R A)
    (b : Bool) (h : ¬ incident S v e) :
    edgeSafe S (overwrite x v b) e ↔ edgeSafe S x e := by
  simp only [incident] at h
  have hr : Vertex.root (S.root e) ≠ v := fun he => h (Or.inl he.symm)
  have ha : Vertex.anchor (S.anchor e) ≠ v := fun he => h (Or.inr he.symm)
  simp [edgeSafe, overwrite, hr, ha]

/-- Solving a selectable trace produces allowed values and satisfies its edges. -/
def solveTrace {R A E} [DecidableEq R] [DecidableEq A] (S : System R A E) :
    {es : List E} → SelectableElimination S es →
      {x : VAssignment R A //
        (∀ v, x v ∈ choices S v) ∧ ∀ e ∈ es, edgeSafe S x e}
  | [], .nil base => ⟨fun v => (base v).1, by
      constructor
      · intro v
        exact (base v).2
      · simp⟩
  | _, .cons e es v hinc fresh choose allowed safe tail =>
      let solved := solveTrace S tail
      let b := choose (solved.1 (other S v e))
      let x := overwrite solved.1 v b
      ⟨x, by
        constructor
        · intro w
          by_cases hw : w = v
          · subst w
            simpa [x, overwrite, b] using allowed (solved.1 (other S v e))
          · simpa [x, overwrite, hw] using solved.2.1 w
        · intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with heq | he'
          · subst e'
            exact overwrite_safe_of_compatible S solved.1 e v hinc b
              (safe (solved.1 (other S v e)))
          · rw [overwrite_preserves_nonincident S solved.1 e' v b (fresh e' he')]
            exact solved.2.2 e' he'⟩

/-- A checked positive packet: a duplicate-free covering selectable trace. -/
structure ForestCertificate {R A E} [Fintype E] [DecidableEq R]
    [DecidableEq A] [DecidableEq E] (S : System R A E) where
  edges : List E
  covers : ∀ e, e ∈ edges
  nodup : edges.Nodup
  selectable : SelectableElimination S edges

/-- Forgetting choices from a selectable trace yields genuine leaf elimination. -/
theorem selectable_leaf_elimination {R A E} (S : System R A E) :
    {es : List E} → SelectableElimination S es → LeafElimination S es
  | [], .nil _ => .nil
  | _ :: _, .cons e es v hinc fresh _ _ _ tail =>
      .cons e es v hinc fresh (selectable_leaf_elimination S tail)

/-- A positive packet certifies the nontrivial factor-forest predicate. -/
theorem forest_certificate_is_factor_forest {R A E} [Fintype E]
    [DecidableEq R] [DecidableEq A] [DecidableEq E]
    (S : System R A E) (c : ForestCertificate S) : FactorForest S :=
  ⟨c.edges, c.covers, c.nodup, selectable_leaf_elimination S c.selectable⟩

/-- A selectable covering forest trace constructs a valid assignment. -/
theorem forest_certificate_sound {R A E} [Fintype E] [DecidableEq R]
    [DecidableEq A] [DecidableEq E] (S : System R A E)
    (c : ForestCertificate S) :
    ∃ x : Assignment S, x.valid := by
  let solved := solveTrace S c.selectable
  refine ⟨assignmentOfVertex S solved.1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact solved.2.1 (.root r)
  · intro a
    exact solved.2.1 (.anchor a)
  · intro e
    exact solved.2.2 e (c.covers e)

def edgeOffset {R A E} (S : System R A E) (e : E) : Bool := !(S.pin e)

/-- A parity path is built only from real system edges. Its Boolean label is
the xor accumulated along the path. -/
inductive ParityPath {R A E} (S : System R A E) :
    Vertex R A → Vertex R A → Bool → Prop
  | refl (v) : ParityPath S v v false
  | rootAnchor (e) : ParityPath S (.root (S.root e)) (.anchor (S.anchor e)) (edgeOffset S e)
  | anchorRoot (e) : ParityPath S (.anchor (S.anchor e)) (.root (S.root e)) (edgeOffset S e)
  | trans : ParityPath S u v p → ParityPath S v w q → ParityPath S u w (xor p q)

theorem bool_ne_transport_iff (r pin a : Bool) :
    r ≠ transport pin a ↔ r = xor (!pin) a := by
  cases r <;> cases pin <;> cases a <;> decide

theorem xor_not_symm (r pin a : Bool) :
    r = xor (!pin) a → a = xor (!pin) r := by
  cases r <;> cases pin <;> cases a <;> simp

theorem xor_assoc_bool (p q b : Bool) :
    xor p (xor q b) = xor (xor p q) b := by
  cases p <;> cases q <;> cases b <;> rfl

/-- A valid assignment transports its endpoint value along every parity path. -/
theorem valid_path_transport {R A E} {u v : Vertex R A} {p : Bool}
    (S : System R A E) (x : Assignment S)
    (hx : x.valid) (h : ParityPath S u v p) :
    x.toVertex u = xor p (x.toVertex v) := by
  induction h with
  | refl v => simp [Assignment.toVertex]
  | rootAnchor e =>
      exact (bool_ne_transport_iff _ _ _).mp (hx.2.2 e)
  | anchorRoot e =>
      have he := (bool_ne_transport_iff _ _ _).mp (hx.2.2 e)
      exact xor_not_symm _ _ _ he
  | trans h₁ h₂ ih₁ ih₂ =>
      rw [ih₁, ih₂]
      apply xor_assoc_bool

/-- An odd closed parity path is incompatible with every valid assignment. -/
structure OddHolonomy {R A E} (S : System R A E) where
  vertex : Vertex R A
  cycle : ParityPath S vertex vertex true

/-- Soundness of an odd-holonomy obstruction. -/
theorem odd_holonomy_sound {R A E} (S : System R A E) (o : OddHolonomy S) :
    ¬ ∃ x : Assignment S, x.valid := by
  rintro ⟨x, hx⟩
  have h := valid_path_transport S x hx o.cycle
  cases hbit : x.toVertex o.vertex <;> simp [hbit] at h

/-- A certificate naming a vertex whose genuine allowed list is empty. -/
structure EmptyListObstruction {R A E} (S : System R A E) where
  vertex : Vertex R A
  empty : choices S vertex = []

/-- Soundness of a genuine empty-list obstruction. -/
theorem empty_list_obstruction_sound {R A E} (S : System R A E)
    (o : EmptyListObstruction S) : ¬ ∃ x : Assignment S, x.valid := by
  rintro ⟨x, hx⟩
  have hm : x.toVertex o.vertex ∈ choices S o.vertex := by
    cases o.vertex with
    | root r => exact hx.1 r
    | anchor a => exact hx.2.1 a
  rw [o.empty] at hm
  simpa using hm

/-- Singleton endpoint lists that conflict after propagation along a real path. -/
structure PinnedPathMismatch {R A E} (S : System R A E) where
  start : Vertex R A
  finish : Vertex R A
  startValue : Bool
  finishValue : Bool
  offset : Bool
  startForced : choices S start = [startValue]
  finishForced : choices S finish = [finishValue]
  path : ParityPath S start finish offset
  mismatch : startValue ≠ xor offset finishValue

/-- Soundness of a pinned-path endpoint mismatch. -/
theorem pinned_path_mismatch_sound {R A E} (S : System R A E)
    (o : PinnedPathMismatch S) : ¬ ∃ x : Assignment S, x.valid := by
  rintro ⟨x, hx⟩
  have hs : x.toVertex o.start ∈ choices S o.start := by
    cases o.start with
    | root r => exact hx.1 r
    | anchor a => exact hx.2.1 a
  have hf : x.toVertex o.finish ∈ choices S o.finish := by
    cases o.finish with
    | root r => exact hx.1 r
    | anchor a => exact hx.2.1 a
  simp [o.startForced] at hs
  simp [o.finishForced] at hf
  exact o.mismatch (hs ▸ hf ▸ valid_path_transport S x hx o.path)

/-- The three distinguished checked failure modes. -/
inductive Obstruction {R A E} (S : System R A E) where
  | empty : EmptyListObstruction S → Obstruction S
  | pinnedMismatch : PinnedPathMismatch S → Obstruction S
  | oddCycle : OddHolonomy S → Obstruction S

/-- Every obstruction variant has the common semantic meaning that no valid
assignment exists. -/
def Obstruction.sound {R A E} {S : System R A E} (_ : Obstruction S) : Prop :=
  ¬ ∃ x : Assignment S, x.valid

/-- Every obstruction constructor proves the common unsatisfiability meaning. -/
theorem obstruction_sound {R A E} (S : System R A E) (o : Obstruction S) :
    o.sound := by
  cases o with
  | empty o => exact empty_list_obstruction_sound S o
  | pinnedMismatch o => exact pinned_path_mismatch_sound S o
  | oddCycle o => exact odd_holonomy_sound S o

/-- The conditional solver checks no hidden fallback: its input is explicitly
either a positive forest packet or a negative obstruction packet. -/
noncomputable def solve {R A E} [Fintype E] [DecidableEq R] [DecidableEq A] [DecidableEq E]
    (S : System R A E) :
    Sum (ForestCertificate S) (Obstruction S) →
      Sum {x : Assignment S // x.valid} {o : Obstruction S // o.sound}
  | .inl c =>
      .inl ⟨Classical.choose (forest_certificate_sound S c),
        Classical.choose_spec (forest_certificate_sound S c)⟩
  | .inr o => .inr ⟨o, obstruction_sound S o⟩

end PermGroupBoolean.Q2fpf.MultiRootParityListForest
