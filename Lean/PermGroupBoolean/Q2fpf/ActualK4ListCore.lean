import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.FullOwnerUnarySelector
import PermGroupBoolean.Q2fpf.OrdinaryK4PrivateFibreNoncover
import PermGroupBoolean.Q2fpf.SaturatedPinFinalReplayConsumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

noncomputable instance localFactorDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) :
    DecidableEq (LocalFactor (n := n) G q) :=
  Classical.decEq _

/-- An actual three-point palette on one concrete source orbit.  The palette is
carried by real `LocalFactor`s, not by an abstract color set. -/
structure ThreeLocalFactorPalette
    (G : Subgroup (Equiv.Perm (Fin n)))
    (q : SourceOrbitQuotient (n := n) G) where
  first : LocalFactor (n := n) G q
  second : LocalFactor (n := n) G q
  third : LocalFactor (n := n) G q
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third

namespace ThreeLocalFactorPalette

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {q : SourceOrbitQuotient (n := n) G}

/-- The explicit list of the three palette entries. -/
def asList
    (P : ThreeLocalFactorPalette (n := n) G q) :
    List (LocalFactor (n := n) G q) :=
  [P.first, P.second, P.third]

@[simp] theorem asList_length
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.asList.length = 3 := rfl

theorem asList_nodup
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.asList.Nodup := by
  simp [ThreeLocalFactorPalette.asList, P.first_ne_second, P.first_ne_third,
    P.second_ne_third]

/-- The finitary carrier of the actual palette. -/
noncomputable def carrier
    (P : ThreeLocalFactorPalette (n := n) G q) :
    Finset (LocalFactor (n := n) G q) :=
  P.asList.toFinset

@[simp] theorem mem_carrier
    (P : ThreeLocalFactorPalette (n := n) G q)
    (a : LocalFactor (n := n) G q) :
    a ∈ P.carrier ↔ a = P.first ∨ a = P.second ∨ a = P.third := by
  simp [ThreeLocalFactorPalette.carrier, ThreeLocalFactorPalette.asList]

theorem carrier_card
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.carrier.card = 3 := by
  classical
  simpa [ThreeLocalFactorPalette.carrier, ThreeLocalFactorPalette.asList] using
    List.toFinset_card_of_nodup P.asList_nodup

/-- Slot-wise readout of the palette. -/
def slot
    (P : ThreeLocalFactorPalette (n := n) G q) :
    Fin 3 → LocalFactor (n := n) G q
  | 0 => P.first
  | 1 => P.second
  | 2 => P.third

@[simp] theorem slot_zero
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.slot 0 = P.first := rfl

@[simp] theorem slot_one
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.slot 1 = P.second := rfl

@[simp] theorem slot_two
    (P : ThreeLocalFactorPalette (n := n) G q) :
    P.slot 2 = P.third := rfl

theorem slot_mem_carrier
    (P : ThreeLocalFactorPalette (n := n) G q)
    (i : Fin 3) :
    P.slot i ∈ P.carrier := by
  fin_cases i <;> simp [ThreeLocalFactorPalette.slot, ThreeLocalFactorPalette.mem_carrier]

/-- One actual palette member, remembered as a subtype of real `LocalFactor`s. -/
abbrev PaletteMember
    (P : ThreeLocalFactorPalette (n := n) G q) :=
  {a : LocalFactor (n := n) G q // a ∈ P.carrier}

/-- The concrete member attached to one of the three slots. -/
noncomputable def memberOfSlot
    (P : ThreeLocalFactorPalette (n := n) G q)
    (i : Fin 3) :
    P.PaletteMember :=
  ⟨P.slot i, P.slot_mem_carrier i⟩

/-- Recover the unique slot of a chosen actual palette member. -/
noncomputable def slotOfMember
    (P : ThreeLocalFactorPalette (n := n) G q)
    (a : P.PaletteMember) :
    Fin 3 := by
  classical
  by_cases hFirst : a.1 = P.first
  · exact 0
  · by_cases hSecond : a.1 = P.second
    · exact 1
    · have hThird : a.1 = P.third := by
        rcases (P.mem_carrier a.1).1 a.2 with h | h | h
        · exact False.elim (hFirst h)
        · exact False.elim (hSecond h)
        · exact h
      exact 2

@[simp] theorem slotOfMember_memberOfSlot
    (P : ThreeLocalFactorPalette (n := n) G q)
    (i : Fin 3) :
    P.slotOfMember (P.memberOfSlot i) = i := by
  classical
  fin_cases i
  · simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slotOfMember,
      ThreeLocalFactorPalette.slot]
  · have h : P.second ≠ P.first := by
      intro hEq
      exact P.first_ne_second hEq.symm
    simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slotOfMember,
      ThreeLocalFactorPalette.slot, h]
  · have hFirst : P.third ≠ P.first := by
      intro hEq
      exact P.first_ne_third hEq.symm
    have hSecond : P.third ≠ P.second := by
      intro hEq
      exact P.second_ne_third hEq.symm
    simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slotOfMember,
      ThreeLocalFactorPalette.slot, hFirst, hSecond]

@[simp] theorem memberOfSlot_slotOfMember
    (P : ThreeLocalFactorPalette (n := n) G q)
    (a : P.PaletteMember) :
    P.memberOfSlot (P.slotOfMember a) = a := by
  classical
  rcases a with ⟨a, ha⟩
  dsimp [ThreeLocalFactorPalette.slotOfMember]
  by_cases hFirst : a = P.first
  · subst hFirst
    simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slot]
  · by_cases hSecond : a = P.second
    · subst hSecond
      apply Subtype.ext
      simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slot, hFirst]
    · have hm : a = P.first ∨ a = P.second ∨ a = P.third := by
        simpa [eq_comm, or_assoc, or_left_comm, or_comm] using
          (P.mem_carrier a).1 ha
      have hThird : a = P.third := by
        rcases hm with h | h | h
        · exact False.elim (hFirst h)
        · exact False.elim (hSecond h)
        · exact h
      subst hThird
      apply Subtype.ext
      simp [ThreeLocalFactorPalette.memberOfSlot, ThreeLocalFactorPalette.slot,
        hFirst, hSecond]

/-- Exact slot/member equivalence for the actual three-point palette. -/
noncomputable def memberEquiv
    (P : ThreeLocalFactorPalette (n := n) G q) :
    Fin 3 ≃ P.PaletteMember where
  toFun := P.memberOfSlot
  invFun := P.slotOfMember
  left_inv := P.slotOfMember_memberOfSlot
  right_inv := P.memberOfSlot_slotOfMember

@[simp] theorem memberEquiv_apply
    (P : ThreeLocalFactorPalette (n := n) G q)
    (i : Fin 3) :
    P.memberEquiv i = P.memberOfSlot i := rfl

@[simp] theorem memberEquiv_symm_apply
    (P : ThreeLocalFactorPalette (n := n) G q)
    (a : P.PaletteMember) :
    P.memberEquiv.symm a = P.slotOfMember a := rfl

end ThreeLocalFactorPalette

/-- Edge-indexed connected provenance for one actual K4 owner.  The base failed
equation is attached to `baseMap`, while the final failed equation is attached
to the possibly different final patched map.  The fields record how those
equations and the edge palettes are concretely joined. -/
structure ActualK4EdgeJoinData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (vertexOrbit : Fin 4 → SourceOrbitQuotient (n := n) G)
    (vertexPalette :
      ∀ v : Fin 4,
        ThreeLocalFactorPalette (n := n) G (vertexOrbit v))
    (baseMap : BoolSeq n → BoolSeq n)
    (patchedMap : NowhereZeroGMap G)
    (e : K4Edge) where
  owner : FullOwnerUnarySelectorOwner (n := n) G
  baseFailedEquation :
    MinimalOwnerFailedEquation (n := n) G owner.1 baseMap
  base_row_orbit_eq :
    (⟦baseFailedEquation.row⟧ : SourceOrbitQuotient (n := n) G) =
      vertexOrbit (K4Edge.endpoints e).1
  base_transportedRow_orbit_eq :
    (⟦baseFailedEquation.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
      vertexOrbit (K4Edge.endpoints e).2
  finalFailedEquation :
    FinalFailedEquation (n := n) G patchedMap owner
  final_owner_eq :
    finalFailedEquation.permutationOwner = baseFailedEquation.owner
  final_row_eq :
    finalFailedEquation.row = baseFailedEquation.row
  label_target_transport :
    ∀ label : Fin 3,
      ((vertexPalette (K4Edge.endpoints e).2).slot label).target =
        ((vertexPalette (K4Edge.endpoints e).1).slot label).target.rightAct
          baseFailedEquation.owner

/-- Honest consumer packaging of an actual K4 list core: four concrete source
orbit variables, one actual trivalent palette on each, and one real owner with
real equations on each K4 edge. -/
structure ActualK4ListCoreData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (baseMap : BoolSeq n → BoolSeq n)
    (patchedMap : NowhereZeroGMap G) where
  vertexOrbit : Fin 4 → SourceOrbitQuotient (n := n) G
  vertexOrbit_injective : Function.Injective vertexOrbit
  vertexPalette :
    ∀ v : Fin 4,
      ThreeLocalFactorPalette (n := n) G (vertexOrbit v)
  edgeData :
    ∀ e : K4Edge,
      ActualK4EdgeJoinData
        (n := n) G vertexOrbit vertexPalette baseMap patchedMap e

namespace ActualK4ListCoreData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {baseMap : BoolSeq n → BoolSeq n}
variable {patchedMap : NowhereZeroGMap G}

abbrev PaletteMember
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (v : Fin 4) :=
  (d.vertexPalette v).PaletteMember

/-- A dependent actual assignment selects one real local factor from each of the
four concrete palettes. -/
abbrev PaletteAssignment
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap) :=
  (v : Fin 4) → d.PaletteMember v

noncomputable def memberOfSlot
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (v : Fin 4) :
    Fin 3 → d.PaletteMember v :=
  (d.vertexPalette v).memberOfSlot

noncomputable def memberEquiv
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (v : Fin 4) :
    Fin 3 ≃ d.PaletteMember v :=
  (d.vertexPalette v).memberEquiv

noncomputable def slotFactor
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (v : Fin 4) (i : Fin 3) :
    LocalFactor (n := n) G (d.vertexOrbit v) :=
  (d.memberOfSlot v i).1

/-- The induced 3-color code of an actual palette assignment. -/
noncomputable def assignmentCode
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) :
    Fin 4 → Fin 3 :=
  fun v => (d.memberEquiv v).symm (a v)

/-- Owner obstruction on one K4 edge: the two endpoints picked the same palette
slot label. -/
def TriggeredEdge
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment)
    (e : K4Edge) : Prop :=
  ∃ label : Fin 3,
    d.memberOfSlot (K4Edge.endpoints e).1 label = a (K4Edge.endpoints e).1 ∧
    d.memberOfSlot (K4Edge.endpoints e).2 label = a (K4Edge.endpoints e).2

/-- A "safe" assignment would avoid all six pair equalities. -/
def SafeAssignment
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) : Prop :=
  ∀ e : K4Edge, ¬ d.TriggeredEdge a e

private theorem exists_edge_endpoints_or_swapped
    (i j : Fin 4)
    (h : i ≠ j) :
    ∃ e : K4Edge,
      (((K4Edge.endpoints e).1 = i ∧ (K4Edge.endpoints e).2 = j) ∨
        ((K4Edge.endpoints e).1 = j ∧ (K4Edge.endpoints e).2 = i)) := by
  fin_cases i <;> fin_cases j <;> simp at h <;> try contradiction
  · exact ⟨.e01, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e02, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e03, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e01, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.e12, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e13, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e02, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.e12, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.e23, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.e03, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.e13, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨.e23, Or.inr ⟨rfl, rfl⟩⟩

/-- Exact finite K4 fact: any four labels in `Fin 3` contain some equal pair. -/
theorem cover_code
    (c : Fin 4 → Fin 3) :
    ∃ e : K4Edge, c (K4Edge.endpoints e).1 = c (K4Edge.endpoints e).2 := by
  have hNotInj : ¬ Function.Injective c := by
    intro hInj
    have hCard :
        Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective c hInj
    simp at hCard
  rw [Function.Injective] at hNotInj
  push_neg at hNotInj
  rcases hNotInj with ⟨i, j, hij, hne⟩
  rcases exists_edge_endpoints_or_swapped i j hne with ⟨e, hPair | hPair⟩
  · refine ⟨e, ?_⟩
    rcases hPair with ⟨hLeft, hRight⟩
    simpa [hLeft, hRight] using hij
  · refine ⟨e, ?_⟩
    rcases hPair with ⟨hLeft, hRight⟩
    simpa [hLeft, hRight] using hij.symm

/-- Every actual four-way palette assignment triggers some K4 edge owner. -/
theorem cover
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) :
    ∃ e : K4Edge, d.TriggeredEdge a e := by
  let c := d.assignmentCode a
  rcases cover_code c with ⟨e, he⟩
  refine ⟨e, ?_⟩
  refine ⟨c (K4Edge.endpoints e).1, ?_, ?_⟩
  · exact (d.memberEquiv (K4Edge.endpoints e).1).apply_symm_apply (a (K4Edge.endpoints e).1)
  · calc
      d.memberOfSlot (K4Edge.endpoints e).2 (c (K4Edge.endpoints e).1)
          =
            d.memberOfSlot (K4Edge.endpoints e).2 (c (K4Edge.endpoints e).2) := by
              simp [c, he]
      _ = a (K4Edge.endpoints e).2 :=
        (d.memberEquiv (K4Edge.endpoints e).2).apply_symm_apply (a (K4Edge.endpoints e).2)

theorem not_safe
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) :
    ¬ d.SafeAssignment a := by
  intro hSafe
  rcases d.cover a with ⟨e, he⟩
  exact hSafe e he

/-- No actual palette assignment avoids all six owner obstructions. -/
theorem noSafeAssignment
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap) :
    ¬ ∃ a : d.PaletteAssignment, d.SafeAssignment a := by
  rintro ⟨a, hSafe⟩
  exact d.not_safe a hSafe

/-- Concrete obstruction witness for one assignment: a K4 edge and the common
palette label selected on both endpoints.  The connected owner/equation
provenance is recovered by the theorems below from `edgeProvenance`. -/
structure ActualK4Obstruction
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) where
  edge : K4Edge
  label : Fin 3
  left_slot_eq :
    d.memberOfSlot (K4Edge.endpoints edge).1 label =
      a (K4Edge.endpoints edge).1
  right_slot_eq :
    d.memberOfSlot (K4Edge.endpoints edge).2 label =
      a (K4Edge.endpoints edge).2

namespace ActualK4Obstruction

variable {d : ActualK4ListCoreData (n := n) G baseMap patchedMap}
variable {a : d.PaletteAssignment}

def edgeProvenance
    (w : ActualK4Obstruction d a) :
    ActualK4EdgeJoinData
      (n := n) G d.vertexOrbit d.vertexPalette baseMap patchedMap w.edge :=
  d.edgeData w.edge

def owner
    (w : ActualK4Obstruction d a) :
    FullOwnerUnarySelectorOwner (n := n) G :=
  w.edgeProvenance.owner

def baseFailedEquation
    (w : ActualK4Obstruction d a) :
    MinimalOwnerFailedEquation (n := n) G w.owner.1 baseMap :=
  w.edgeProvenance.baseFailedEquation

def finalFailedEquation
    (w : ActualK4Obstruction d a) :
    FinalFailedEquation (n := n) G patchedMap w.owner :=
  w.edgeProvenance.finalFailedEquation

def leftFactor
    (w : ActualK4Obstruction d a) :
    LocalFactor (n := n) G (d.vertexOrbit (K4Edge.endpoints w.edge).1) :=
  (a (K4Edge.endpoints w.edge).1).1

def rightFactor
    (w : ActualK4Obstruction d a) :
    LocalFactor (n := n) G (d.vertexOrbit (K4Edge.endpoints w.edge).2) :=
  (a (K4Edge.endpoints w.edge).2).1

def leftVertex
    (w : ActualK4Obstruction d a) : Fin 4 :=
  (K4Edge.endpoints w.edge).1

def rightVertex
    (w : ActualK4Obstruction d a) : Fin 4 :=
  (K4Edge.endpoints w.edge).2

theorem triggeredEdge
    (w : ActualK4Obstruction d a) :
    d.TriggeredEdge a w.edge :=
  ⟨w.label, w.left_slot_eq, w.right_slot_eq⟩

theorem leftFactor_eq_slotFactor
    (w : ActualK4Obstruction d a) :
    d.slotFactor (K4Edge.endpoints w.edge).1 w.label = w.leftFactor := by
  exact congrArg Subtype.val w.left_slot_eq

theorem rightFactor_eq_slotFactor
    (w : ActualK4Obstruction d a) :
    d.slotFactor (K4Edge.endpoints w.edge).2 w.label = w.rightFactor := by
  exact congrArg Subtype.val w.right_slot_eq

theorem leftFactor_eq_slot
    (w : ActualK4Obstruction d a) :
    w.leftFactor = (d.vertexPalette w.leftVertex).slot w.label := by
  exact (congrArg Subtype.val w.left_slot_eq).symm

theorem rightFactor_eq_slot
    (w : ActualK4Obstruction d a) :
    w.rightFactor = (d.vertexPalette w.rightVertex).slot w.label := by
  exact (congrArg Subtype.val w.right_slot_eq).symm

theorem base_row_orbit_eq
    (w : ActualK4Obstruction d a) :
    (⟦w.baseFailedEquation.row⟧ : SourceOrbitQuotient (n := n) G) =
      d.vertexOrbit w.leftVertex :=
  w.edgeProvenance.base_row_orbit_eq

theorem base_transportedRow_orbit_eq
    (w : ActualK4Obstruction d a) :
    (⟦w.baseFailedEquation.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
      d.vertexOrbit w.rightVertex :=
  w.edgeProvenance.base_transportedRow_orbit_eq

theorem final_owner_eq_base_owner
    (w : ActualK4Obstruction d a) :
    w.finalFailedEquation.permutationOwner = w.baseFailedEquation.owner :=
  w.edgeProvenance.final_owner_eq

theorem final_row_eq_base_row
    (w : ActualK4Obstruction d a) :
    w.finalFailedEquation.row = w.baseFailedEquation.row :=
  w.edgeProvenance.final_row_eq

theorem slot_target_transport
    (w : ActualK4Obstruction d a) :
    ((d.vertexPalette w.rightVertex).slot w.label).target =
      ((d.vertexPalette w.leftVertex).slot w.label).target.rightAct
        w.baseFailedEquation.owner :=
  w.edgeProvenance.label_target_transport w.label

theorem selected_target_transport
    (w : ActualK4Obstruction d a) :
    w.rightFactor.target =
      w.leftFactor.target.rightAct w.baseFailedEquation.owner := by
  calc
    w.rightFactor.target = ((d.vertexPalette w.rightVertex).slot w.label).target := by
      rw [w.rightFactor_eq_slot]
    _ = ((d.vertexPalette w.leftVertex).slot w.label).target.rightAct
          w.baseFailedEquation.owner :=
        w.slot_target_transport
    _ = w.leftFactor.target.rightAct w.baseFailedEquation.owner := by
      rw [← w.leftFactor_eq_slot]

/-- A fully joined obstruction package: the triggered common label, the actual
selected endpoint factors, the transport equation joining those factors, and
the real base/final failed equations for the same owner. -/
structure ConnectedJoinWitness
    (w : ActualK4Obstruction d a) where
  owner : FullOwnerUnarySelectorOwner (n := n) G
  baseFailedEquation :
    MinimalOwnerFailedEquation (n := n) G owner.1 baseMap
  finalFailedEquation :
    FinalFailedEquation (n := n) G patchedMap owner
  base_row_orbit_eq :
    (⟦baseFailedEquation.row⟧ : SourceOrbitQuotient (n := n) G) =
      d.vertexOrbit w.leftVertex
  base_transportedRow_orbit_eq :
    (⟦baseFailedEquation.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
      d.vertexOrbit w.rightVertex
  final_owner_eq :
    finalFailedEquation.permutationOwner = baseFailedEquation.owner
  final_row_eq :
    finalFailedEquation.row = baseFailedEquation.row
  leftFactor_eq_assignment :
    (a w.leftVertex).1 = (d.vertexPalette w.leftVertex).slot w.label
  rightFactor_eq_assignment :
    (a w.rightVertex).1 = (d.vertexPalette w.rightVertex).slot w.label
  selected_target_transport :
    (a w.rightVertex).1.target =
      ((a w.leftVertex).1.target).rightAct baseFailedEquation.owner

def connectedJoinWitness
    (w : ActualK4Obstruction d a) :
    ConnectedJoinWitness (d := d) (a := a) w where
  owner := w.owner
  baseFailedEquation := w.baseFailedEquation
  finalFailedEquation := w.finalFailedEquation
  base_row_orbit_eq := w.base_row_orbit_eq
  base_transportedRow_orbit_eq := w.base_transportedRow_orbit_eq
  final_owner_eq := w.final_owner_eq_base_owner
  final_row_eq := w.final_row_eq_base_row
  leftFactor_eq_assignment := by
    exact w.leftFactor_eq_slot
  rightFactor_eq_assignment := by
    exact w.rightFactor_eq_slot
  selected_target_transport := w.selected_target_transport

/-- Public theorem form of the connected join provenance. -/
theorem connected_join
    (w : ActualK4Obstruction d a) :
    ∃ (owner : FullOwnerUnarySelectorOwner (n := n) G)
      (baseFailedEquation : MinimalOwnerFailedEquation (n := n) G owner.1 baseMap)
      (finalFailedEquation : FinalFailedEquation (n := n) G patchedMap owner),
      (⟦baseFailedEquation.row⟧ : SourceOrbitQuotient (n := n) G) =
        d.vertexOrbit w.leftVertex ∧
      (⟦baseFailedEquation.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
        d.vertexOrbit w.rightVertex ∧
      finalFailedEquation.permutationOwner = baseFailedEquation.owner ∧
      finalFailedEquation.row = baseFailedEquation.row ∧
      (a w.leftVertex).1 = (d.vertexPalette w.leftVertex).slot w.label ∧
      (a w.rightVertex).1 = (d.vertexPalette w.rightVertex).slot w.label ∧
      (a w.rightVertex).1.target =
        ((a w.leftVertex).1.target).rightAct baseFailedEquation.owner := by
  refine ⟨w.owner, w.baseFailedEquation, w.finalFailedEquation, ?_⟩
  exact ⟨w.base_row_orbit_eq, w.base_transportedRow_orbit_eq,
    w.final_owner_eq_base_owner, w.final_row_eq_base_row,
    w.leftFactor_eq_slot, w.rightFactor_eq_slot, w.selected_target_transport⟩

end ActualK4Obstruction

/-- Honest obstruction theorem: every actual assignment yields a concrete
triggered edge together with its stored owner/equation provenance. -/
noncomputable def actualObstruction
    (d : ActualK4ListCoreData (n := n) G baseMap patchedMap)
    (a : d.PaletteAssignment) :
    d.ActualK4Obstruction a := by
  classical
  let e : K4Edge := Classical.choose (d.cover a)
  have hTriggered : d.TriggeredEdge a e := Classical.choose_spec (d.cover a)
  let label : Fin 3 := Classical.choose hTriggered
  have hLabel : d.memberOfSlot (K4Edge.endpoints e).1 label = a (K4Edge.endpoints e).1 ∧
      d.memberOfSlot (K4Edge.endpoints e).2 label = a (K4Edge.endpoints e).2 :=
    Classical.choose_spec hTriggered
  have hLeft := hLabel.1
  have hRight := hLabel.2
  exact ⟨e, label, hLeft, hRight⟩

end ActualK4ListCoreData

end PermGroupBoolean.Q2fpf
