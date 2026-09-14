import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.MergeWitnessZeroClassification

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The two coordinates and the transport equation belonging to a ZZ witness. -/
def zeroZeroCorrespondence
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (_d : MergeWitnessBothZero (n := n) t w) :
    LocalFactor (n := n) G (mergeWitnessQ1 w) →
      LocalFactor (n := n) G (mergeWitnessQ2 w) → Prop :=
  fun a b => b.target = mergeTransportAlongWitness (n := n) w a.target

theorem zeroZeroCorrespondence_iff
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (d : MergeWitnessBothZero (n := n) t w)
    (a : LocalFactor (n := n) G (mergeWitnessQ1 w))
    (b : LocalFactor (n := n) G (mergeWitnessQ2 w)) :
    zeroZeroCorrespondence (n := n) d a b ↔
      b.target = mergeTransportAlongWitness (n := n) w a.target := Iff.rfl

theorem zeroZeroCorrespondence_functional
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (d : MergeWitnessBothZero (n := n) t w)
    (a : LocalFactor (n := n) G (mergeWitnessQ1 w))
    {b₁ b₂ : LocalFactor (n := n) G (mergeWitnessQ2 w)}
    (h₁ : zeroZeroCorrespondence (n := n) d a b₁)
    (h₂ : zeroZeroCorrespondence (n := n) d a b₂) : b₁ = b₂ := by
  apply LocalFactor.ext
  exact h₁.trans h₂.symm

theorem variableZeroPatchEventTrace_subset_zeroZeroCorrespondence
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (d : MergeWitnessBothZero (n := n) t w) :
    variableZeroPatchEventTrace (n := n) (G := G) t H ⊆
      {D | zeroZeroCorrespondence (n := n) d
        (D.zeroOrbitLocalFactor (mergeWitnessQ1 w) d.q1RepresentativeZero)
        (D.zeroOrbitLocalFactor (mergeWitnessQ2 w) d.q2RepresentativeZero)} := by
  intro D hD
  exact d.zeroZeroMergeConstraint_of_mem_eventTrace hD

/-- A finite owner keeps the overgroup and its concrete witness together.
Different owners may have the same overgroup. -/
structure ZeroTypeMergeOwner
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  H : Subgroup (Equiv.Perm (Fin n))
  minimal : IsMinimalProperOvergroup G H
  witness : VariableZeroPatchMergeWitness (n := n) G H
  classification : MergeWitnessZeroClassification (n := n) t witness

abbrev ZeroTypeMergeOwnerInventory
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) :=
  Finset (ZeroTypeMergeOwner (n := n) G t)

abbrev ZeroOrbitAssignment
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n) :=
  (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
    LocalFactor (n := n) G q.1

def properZeroZeroColouring
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) : Prop :=
  ∀ o ∈ owners, ∀ d : MergeWitnessBothZero (n := n) t o.witness,
    ¬ zeroZeroCorrespondence (n := n) d
      (a ⟨mergeWitnessQ1 o.witness, d.q1RepresentativeZero⟩)
      (a ⟨mergeWitnessQ2 o.witness, d.q2RepresentativeZero⟩)

noncomputable def zeroOrbitAssignmentPatch
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :
    VariableZeroPatchData (n := n) G t :=
  (variableZeroPatchDataEquivZeroOrbitFamily (n := n) (G := G) (t := t) ht).symm a

theorem properZeroZeroColouring_escape
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {ht : IsGMap G t}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    (ha : properZeroZeroColouring owners a)
    {o : ZeroTypeMergeOwner (n := n) G t}
    (ho : o ∈ owners)
    (d : MergeWitnessBothZero (n := n) t o.witness) :
    zeroOrbitAssignmentPatch (n := n) ht a ∉
      variableZeroPatchEventTrace (n := n) (G := G) t o.H := by
  intro hTrace
  have hRel := variableZeroPatchEventTrace_subset_zeroZeroCorrespondence d hTrace
  exact ha o ho d hRel

/-- Local certificates for the four zero classifications.  Their fields are
breakers at the selected assignment, not global endpoint conclusions. -/
inductive ZeroTypeMergeOwnerRoute
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (o : ZeroTypeMergeOwner (n := n) G t)
    (D : VariableZeroPatchData (n := n) G t) : Prop
  | nn (d : MergeWitnessBothNonzero (n := n) t o.witness)
      (breaker : t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 o.witness)) ≠
        mergeTransportAlongWitness (n := n) o.witness
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 o.witness))))
  | zn (d : MergeWitnessQ1ZeroQ2Nonzero (n := n) t o.witness)
      (pin : OrientedAnchoredBoundaryPinData (n := n) t o.witness (mergeWitnessQ1 o.witness))
      (breaker : D.zeroOrbitLocalFactor (mergeWitnessQ1 o.witness) d.q1RepresentativeZero ≠
        pin.pinned)
  | nz (d : MergeWitnessQ1NonzeroQ2Zero (n := n) t o.witness)
      (pin : Q2RootedMixedPinData (n := n) t o.witness)
      (breaker : D.zeroOrbitLocalFactor (mergeWitnessQ2 o.witness) d.q2RepresentativeZero ≠
        pin.pinned)
  | zz (d : MergeWitnessBothZero (n := n) t o.witness)

def ZeroTypeMergeOwnerRoute.escape
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {ht : IsGMap G t}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    {o : ZeroTypeMergeOwner (n := n) G t}
    (ho : o ∈ owners)
    (ha : properZeroZeroColouring owners a)
    (r : ZeroTypeMergeOwnerRoute o
      (zeroOrbitAssignmentPatch (n := n) ht a)) :
    zeroOrbitAssignmentPatch (n := n) ht a ∉
      variableZeroPatchEventTrace (n := n) (G := G) t o.H := by
  cases r with
  | nn d h =>
      exact d.not_mem_eventTrace_of_transport_ne
        (zeroOrbitAssignmentPatch (n := n) ht a) h
  | zn d pin h =>
      intro hTrace
      have hp := (pin.toBoundaryPinCertificate).pin
        (variableZeroPatchEventTrace_subset_mergeConstraintSet o.witness hTrace)
      exact h (by simpa [pin.root_eq_q1] using hp)
  | nz d pin h =>
      intro hTrace
      have hp := (pin.toBoundaryPinCertificate).pin
        (variableZeroPatchEventTrace_subset_mergeConstraintSet o.witness hTrace)
      exact h (by simpa using hp)
  | zz d =>
      intro hTrace
      exact ha o ho d
        (variableZeroPatchEventTrace_subset_zeroZeroCorrespondence d hTrace)

structure ZeroTypeMergeRouterData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  isGMap : IsGMap G t
  exactSourceSymmetry : Sym t = G
  owners : ZeroTypeMergeOwnerInventory (n := n) G t
  assignment : ZeroOrbitAssignment (n := n) (G := G) t
  properZZ : properZeroZeroColouring owners assignment
  routes :
    ∀ o ∈ owners,
      ZeroTypeMergeOwnerRoute o
        (zeroOrbitAssignmentPatch (n := n) isGMap assignment)
  /-- Every merging minimal overgroup is represented by at least one owner. -/
  coversMerges :
    ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
      ∃ o ∈ owners, o.H = H

theorem ZeroTypeMergeRouterData.owner_escape
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (R : ZeroTypeMergeRouterData (n := n) G t)
    {o : ZeroTypeMergeOwner (n := n) G t} (ho : o ∈ R.owners) :
    zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment ∉
      variableZeroPatchEventTrace (n := n) (G := G) t o.H :=
  (R.routes o ho).escape ho R.properZZ

theorem ZeroTypeMergeRouterData.allMinimalProperOvergroup_escape
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (R : ZeroTypeMergeRouterData (n := n) G t) :
    variableZeroPatchNowhereZeroGMap
      (zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment) ∉
      minimalProperOvergroupEventUnion (n := n) G := by
  intro hEvent
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hEvent with ⟨H, hMin, hTrace⟩
  by_cases hMerge : SourceOrbitMerge G H
  · rcases R.coversMerges H hMin hMerge with ⟨o, ho, rfl⟩
    exact R.owner_escape ho hTrace
  · exact variableZeroPatchNowhereZeroGMap_not_mem_overgroupEvent_of_symm_eq_of_noSourceOrbitMerge
      (n := n) (D := zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment)
      hMin.1 R.exactSourceSymmetry hMerge hTrace

theorem ZeroTypeMergeRouterData.exactSymmetry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (R : ZeroTypeMergeRouterData (n := n) G t) :
    Sym (variableZeroPatchNowhereZeroGMap
      (zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment)).toFun = G :=
  (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
    (n := n) (G := G)
    (t := variableZeroPatchNowhereZeroGMap
      (zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment))).1
    R.allMinimalProperOvergroup_escape

theorem fpfRepresentable_of_zeroTypeMergeRouter
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    (R : ZeroTypeMergeRouterData (n := n) G t) :
    BooleanQ2.FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  let D := zeroOrbitAssignmentPatch (n := n) R.isGMap R.assignment
  exact ⟨variableZeroPatchNowhereZeroGMap D, R.exactSymmetry⟩

theorem zeroZeroCorrespondence_reverse_functional_router
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (d : MergeWitnessBothZero (n := n) t w)
    {a₁ a₂ : LocalFactor (n := n) G (mergeWitnessQ1 w)}
    (b : LocalFactor (n := n) G (mergeWitnessQ2 w))
    (h₁ : zeroZeroCorrespondence (n := n) d a₁ b)
    (h₂ : zeroZeroCorrespondence (n := n) d a₂ b) :
    a₁ = a₂ := by
  apply LocalFactor.ext
  apply mergeTransportAlongWitness_injective (n := n) w
  rw [zeroZeroCorrespondence_iff] at h₁ h₂
  exact h₁.symm.trans h₂

structure ZeroZeroActualEdge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t) where
  owner : ZeroTypeMergeOwner (n := n) G t
  owner_mem : owner ∈ owners
  zzWitness : MergeWitnessBothZero (n := n) t owner.witness

def zeroZeroActualEdge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {o : ZeroTypeMergeOwner (n := n) G t}
    (ho : o ∈ owners)
    (d : MergeWitnessBothZero (n := n) t o.witness) :
    ZeroZeroActualEdge (n := n) owners :=
  ⟨o, ho, d⟩

namespace ZeroZeroActualEdge

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {owners : ZeroTypeMergeOwnerInventory (n := n) G t}

inductive Endpoint
  | q1
  | q2
deriving DecidableEq

def q1Orbit (e : ZeroZeroActualEdge (n := n) owners) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  ⟨mergeWitnessQ1 e.owner.witness, e.zzWitness.q1RepresentativeZero⟩

def q2Orbit (e : ZeroZeroActualEdge (n := n) owners) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  ⟨mergeWitnessQ2 e.owner.witness, e.zzWitness.q2RepresentativeZero⟩

def orbit (e : ZeroZeroActualEdge (n := n) owners) : Endpoint →
    VariableZeroPatchZeroOrbit (n := n) (G := G) t
  | .q1 => e.q1Orbit
  | .q2 => e.q2Orbit

def other : Endpoint → Endpoint
  | .q1 => .q2
  | .q2 => .q1

def otherOrbit (e : ZeroZeroActualEdge (n := n) owners) (v : Endpoint) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  e.orbit (other v)

def incident (e : ZeroZeroActualEdge (n := n) owners)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) : Prop :=
  q = e.q1Orbit ∨ q = e.q2Orbit

def forbiddenAt (e : ZeroZeroActualEdge (n := n) owners) (v : Endpoint) :
    LocalFactor (n := n) G (e.orbit v).1 →
      LocalFactor (n := n) G (e.otherOrbit v).1 → Prop :=
  match v with
  | .q1 => zeroZeroCorrespondence (n := n) e.zzWitness
  | .q2 => fun leaf other =>
      zeroZeroCorrespondence (n := n) e.zzWitness other leaf

def compatibleAt (e : ZeroZeroActualEdge (n := n) owners) (v : Endpoint)
    (leafValue : LocalFactor (n := n) G (e.orbit v).1)
    (otherValue : LocalFactor (n := n) G (e.otherOrbit v).1) : Prop :=
  ¬ e.forbiddenAt v leafValue otherValue

def Proper (e : ZeroZeroActualEdge (n := n) owners)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) : Prop :=
  ¬ zeroZeroCorrespondence (n := n) e.zzWitness (a e.q1Orbit) (a e.q2Orbit)

theorem q1Orbit_ne_q2Orbit (e : ZeroZeroActualEdge (n := n) owners) :
    e.q1Orbit ≠ e.q2Orbit := by
  intro h
  apply e.owner.witness.source_merge
  exact Quotient.exact (congrArg Subtype.val h)

end ZeroZeroActualEdge

abbrev ZeroZeroPalette
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n} :=
  (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
    Finset (LocalFactor (n := n) G q.1)

def zeroZeroAssignmentRespectsPalette
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t) : Prop :=
  ∀ q, a q ∈ palette q

noncomputable def zeroOrbitAssignmentOverwrite
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (b : LocalFactor (n := n) G q.1) :
    ZeroOrbitAssignment (n := n) (G := G) t := by
  classical
  intro q'
  by_cases h : q' = q
  · subst h
    exact b
  · exact a q'

@[simp] theorem zeroOrbitAssignmentOverwrite_self
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (b : LocalFactor (n := n) G q.1) :
    zeroOrbitAssignmentOverwrite (n := n) a q b q = b := by
  classical
  unfold zeroOrbitAssignmentOverwrite
  simp

@[simp] theorem zeroOrbitAssignmentOverwrite_of_ne
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q q' : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (b : LocalFactor (n := n) G q.1)
    (h : q' ≠ q) :
    zeroOrbitAssignmentOverwrite (n := n) a q b q' = a q' := by
  classical
  unfold zeroOrbitAssignmentOverwrite
  simp [h]

inductive ZeroZeroLeafElimination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t) :
    List (ZeroZeroActualEdge (n := n) owners) → Type _
  | nil : ZeroZeroLeafElimination owners []
  | cons (e : ZeroZeroActualEdge (n := n) owners)
      (es : List (ZeroZeroActualEdge (n := n) owners))
      (leaf : ZeroZeroActualEdge.Endpoint) :
      (∀ e' ∈ es, ¬ e'.incident (e.orbit leaf)) →
      ZeroZeroLeafElimination owners es →
      ZeroZeroLeafElimination owners (e :: es)

inductive ZeroZeroSelectableElimination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t)
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) :
    List (ZeroZeroActualEdge (n := n) owners) → Type _
  | nil
      (base :
        ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
          {b : LocalFactor (n := n) G q.1 // b ∈ palette q}) :
      ZeroZeroSelectableElimination owners palette []
  | cons (e : ZeroZeroActualEdge (n := n) owners)
      (es : List (ZeroZeroActualEdge (n := n) owners))
      (leaf : ZeroZeroActualEdge.Endpoint)
      (fresh : ∀ e' ∈ es, ¬ e'.incident (e.orbit leaf))
      (choose :
        LocalFactor (n := n) G (e.otherOrbit leaf).1 →
          LocalFactor (n := n) G (e.orbit leaf).1)
      (allowed : ∀ b, choose b ∈ palette (e.orbit leaf))
      (safe : ∀ b, e.compatibleAt leaf (choose b) b)
      (tail : ZeroZeroSelectableElimination owners palette es) :
      ZeroZeroSelectableElimination owners palette (e :: es)

structure ZeroZeroForestCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t) where
  edges : List (ZeroZeroActualEdge (n := n) owners)
  covers :
    ∀ ⦃o : ZeroTypeMergeOwner (n := n) G t⦄, (ho : o ∈ owners) →
      ∀ d : MergeWitnessBothZero (n := n) t o.witness,
        zeroZeroActualEdge (n := n) (owners := owners) ho d ∈ edges
  nodup : edges.Nodup
  elimination : ZeroZeroLeafElimination (n := n) owners edges

structure ZeroZeroSelectableForestCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t)
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) where
  edges : List (ZeroZeroActualEdge (n := n) owners)
  covers :
    ∀ ⦃o : ZeroTypeMergeOwner (n := n) G t⦄, (ho : o ∈ owners) →
      ∀ d : MergeWitnessBothZero (n := n) t o.witness,
        zeroZeroActualEdge (n := n) (owners := owners) ho d ∈ edges
  nodup : edges.Nodup
  selectable : ZeroZeroSelectableElimination (n := n) owners palette edges

def zeroZeroSelectableElimination_leafElimination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)} :
    {es : List (ZeroZeroActualEdge (n := n) owners)} →
      ZeroZeroSelectableElimination (n := n) owners palette es →
        ZeroZeroLeafElimination (n := n) owners es
  | [], .nil _ => .nil
  | _ :: _, .cons e es leaf fresh _ _ _ tail =>
      .cons e es leaf fresh
        (zeroZeroSelectableElimination_leafElimination tail)

theorem properZeroZeroColouring_of_edgeList
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {edges : List (ZeroZeroActualEdge (n := n) owners)}
    (covers :
      ∀ ⦃o : ZeroTypeMergeOwner (n := n) G t⦄, (ho : o ∈ owners) →
        ∀ d : MergeWitnessBothZero (n := n) t o.witness,
          zeroZeroActualEdge (n := n) (owners := owners) ho d ∈ edges)
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    (hProper :
      ∀ e ∈ edges, ZeroZeroActualEdge.Proper (n := n) e a) :
    properZeroZeroColouring owners a := by
  intro o ho d
  exact hProper _ (covers ho d)

theorem zeroZeroEdgeProper_overwrite_head
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (e : ZeroZeroActualEdge (n := n) owners)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (leaf : ZeroZeroActualEdge.Endpoint)
    (b : LocalFactor (n := n) G (e.orbit leaf).1)
    (h : e.compatibleAt leaf b (a (e.otherOrbit leaf))) :
    e.Proper (zeroOrbitAssignmentOverwrite (n := n) a (e.orbit leaf) b) := by
  cases leaf with
  | q1 =>
      have hneq : e.q2Orbit ≠ e.q1Orbit := by
        intro hEq
        exact e.q1Orbit_ne_q2Orbit hEq.symm
      simpa [ZeroZeroActualEdge.Proper, ZeroZeroActualEdge.compatibleAt,
        ZeroZeroActualEdge.forbiddenAt, ZeroZeroActualEdge.orbit,
        ZeroZeroActualEdge.otherOrbit, ZeroZeroActualEdge.other,
        zeroOrbitAssignmentOverwrite_self, zeroOrbitAssignmentOverwrite_of_ne,
        hneq]
        using h
  | q2 =>
      have hneq : e.q1Orbit ≠ e.q2Orbit := e.q1Orbit_ne_q2Orbit
      simpa [ZeroZeroActualEdge.Proper, ZeroZeroActualEdge.compatibleAt,
        ZeroZeroActualEdge.forbiddenAt, ZeroZeroActualEdge.orbit,
        ZeroZeroActualEdge.otherOrbit, ZeroZeroActualEdge.other,
        zeroOrbitAssignmentOverwrite_self, zeroOrbitAssignmentOverwrite_of_ne,
        hneq]
        using h

theorem zeroZeroEdgeProper_overwrite_of_nonincident
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (e : ZeroZeroActualEdge (n := n) owners)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (b : LocalFactor (n := n) G q.1)
    (h : ¬ e.incident q) :
    e.Proper (zeroOrbitAssignmentOverwrite (n := n) a q b) ↔ e.Proper a := by
  have hq1 : e.q1Orbit ≠ q := by
    intro hEq
    exact h (Or.inl hEq.symm)
  have hq2 : e.q2Orbit ≠ q := by
    intro hEq
    exact h (Or.inr hEq.symm)
  simp [ZeroZeroActualEdge.Proper, zeroOrbitAssignmentOverwrite_of_ne, hq1, hq2]

def zeroZeroOrderedDegeneracyForbidden
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (b : LocalFactor (n := n) G q.1) : Prop :=
  ∃ e ∈ edges,
    (e.q1Orbit = q ∧ e.q2Orbit ∈ earlier ∧
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) ∨
    (e.q2Orbit = q ∧ e.q1Orbit ∈ earlier ∧
      b.target =
        mergeTransportAlongWitness (n := n) e.owner.witness (a e.q1Orbit).target)

noncomputable def zeroZeroOrderedDegeneracyForbiddenModes
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :
    Finset (LocalFactor (n := n) G q.1) := by
  classical
  exact (palette q).filter
    (zeroZeroOrderedDegeneracyForbidden
      (n := n) edges earlier q a)

def zeroZeroOrderedDegeneracyProperOn
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (edges : List (ZeroZeroActualEdge (n := n) owners))
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t) : Prop :=
  ∀ e ∈ edges, e.q1Orbit ∈ earlier → e.q2Orbit ∈ earlier →
    ZeroZeroActualEdge.Proper (n := n) e a

structure ZeroZeroOrderedDegeneracyCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t)
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) where
  edges : List (ZeroZeroActualEdge (n := n) owners)
  covers :
    ∀ ⦃o : ZeroTypeMergeOwner (n := n) G t⦄, (ho : o ∈ owners) →
      ∀ d : MergeWitnessBothZero (n := n) t o.witness,
        zeroZeroActualEdge (n := n) (owners := owners) ho d ∈ edges
  edgeNodup : edges.Nodup
  order : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)
  orderNodup : order.Nodup
  coversEdgeEndpoints :
    ∀ e ∈ edges, e.q1Orbit ∈ order ∧ e.q2Orbit ∈ order
  base :
    ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
      {b : LocalFactor (n := n) G q.1 // b ∈ palette q}
  capacity :
    ∀ {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
      {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
      {suffix : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)},
      order = earlier ++ q :: suffix →
      ∀ a : ZeroOrbitAssignment (n := n) (G := G) t,
        zeroZeroAssignmentRespectsPalette (n := n) palette a →
        zeroZeroOrderedDegeneracyProperOn (n := n) edges earlier a →
          (zeroZeroOrderedDegeneracyForbiddenModes
            (n := n) edges palette earlier q a).card < (palette q).card

theorem zeroZeroOrderedDegeneracy_mem_forbiddenModes
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {edges : List (ZeroZeroActualEdge (n := n) owners)}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (he : e ∈ edges)
    (hOther : e.otherOrbit leaf ∈ earlier)
    {b : LocalFactor (n := n) G (e.orbit leaf).1}
    (hb : b ∈ palette (e.orbit leaf))
    (hForbidden : e.forbiddenAt leaf b (a (e.otherOrbit leaf))) :
    b ∈ zeroZeroOrderedDegeneracyForbiddenModes
      (n := n) edges palette earlier (e.orbit leaf) a := by
  classical
  cases leaf with
  | q1 =>
      have hForbidden' :
          (a e.q2Orbit).target =
            mergeTransportAlongWitness (n := n) e.owner.witness b.target := by
        simpa [ZeroZeroActualEdge.forbiddenAt, ZeroZeroActualEdge.otherOrbit,
          ZeroZeroActualEdge.other, ZeroZeroActualEdge.orbit,
          zeroZeroCorrespondence_iff] using hForbidden
      exact Finset.mem_filter.mpr ⟨hb, ⟨e, he, Or.inl ⟨rfl, hOther, hForbidden'⟩⟩⟩
  | q2 =>
      have hForbidden' :
          b.target =
            mergeTransportAlongWitness (n := n) e.owner.witness
              (a e.q1Orbit).target := by
        simpa [ZeroZeroActualEdge.forbiddenAt, ZeroZeroActualEdge.otherOrbit,
          ZeroZeroActualEdge.other, ZeroZeroActualEdge.orbit,
          zeroZeroCorrespondence_iff] using hForbidden
      exact Finset.mem_filter.mpr ⟨hb, ⟨e, he, Or.inr ⟨rfl, hOther, hForbidden'⟩⟩⟩

theorem zeroZeroOrderedDegeneracy_compatible_of_not_mem_forbiddenModes
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {edges : List (ZeroZeroActualEdge (n := n) owners)}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (he : e ∈ edges)
    (hOther : e.otherOrbit leaf ∈ earlier)
    {b : LocalFactor (n := n) G (e.orbit leaf).1}
    (hb : b ∈ palette (e.orbit leaf))
    (hNot : b ∉ zeroZeroOrderedDegeneracyForbiddenModes
      (n := n) edges palette earlier (e.orbit leaf) a) :
    e.compatibleAt leaf b (a (e.otherOrbit leaf)) := by
  intro hForbidden
  exact hNot <|
    zeroZeroOrderedDegeneracy_mem_forbiddenModes
      (n := n) (edges := edges) (palette := palette)
      (leaf := leaf) he hOther hb hForbidden

theorem zeroZeroOrderedDegeneracy_edgeProper_of_not_mem_forbiddenModes
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {edges : List (ZeroZeroActualEdge (n := n) owners)}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (he : e ∈ edges)
    (hOther : e.otherOrbit leaf ∈ earlier)
    {b : LocalFactor (n := n) G (e.orbit leaf).1}
    (hb : b ∈ palette (e.orbit leaf))
    (hNot : b ∉ zeroZeroOrderedDegeneracyForbiddenModes
      (n := n) edges palette earlier (e.orbit leaf) a) :
    e.Proper (zeroOrbitAssignmentOverwrite (n := n) a (e.orbit leaf) b) :=
  zeroZeroEdgeProper_overwrite_head
    (n := n) e a leaf b
    (zeroZeroOrderedDegeneracy_compatible_of_not_mem_forbiddenModes
      (n := n) (edges := edges) (palette := palette)
      (leaf := leaf) he hOther hb hNot)

theorem zeroZeroOrderedDegeneracyProperOn_overwrite
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {edges : List (ZeroZeroActualEdge (n := n) owners)}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {a : ZeroOrbitAssignment (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hProper : zeroZeroOrderedDegeneracyProperOn (n := n) edges earlier a)
    {b : LocalFactor (n := n) G q.1}
    (hb : b ∈ palette q)
    (hNot : b ∉ zeroZeroOrderedDegeneracyForbiddenModes
      (n := n) edges palette earlier q a) :
    zeroZeroOrderedDegeneracyProperOn
      (n := n) edges (earlier ++ [q])
      (zeroOrbitAssignmentOverwrite (n := n) a q b) := by
  intro e he hq1 hq2
  rw [List.mem_append, List.mem_singleton] at hq1 hq2
  rcases hq1 with hq1 | hq1
  · rcases hq2 with hq2 | hq2
    · have hIncident : ¬ e.incident q := by
        intro hInc
        rcases hInc with hEq | hEq
        · exact hq (hEq.symm ▸ hq1)
        · exact hq (hEq.symm ▸ hq2)
      exact (zeroZeroEdgeProper_overwrite_of_nonincident
        (n := n) e a q b hIncident).2 (hProper e he hq1 hq2)
    · subst hq2
      simpa [ZeroZeroActualEdge.orbit, ZeroZeroActualEdge.otherOrbit,
        ZeroZeroActualEdge.other] using
        zeroZeroOrderedDegeneracy_edgeProper_of_not_mem_forbiddenModes
          (n := n) (edges := edges) (palette := palette)
          (leaf := .q2) he hq1 hb hNot
  · rcases hq2 with hq2 | hq2
    · subst hq1
      simpa [ZeroZeroActualEdge.orbit, ZeroZeroActualEdge.otherOrbit,
        ZeroZeroActualEdge.other] using
        zeroZeroOrderedDegeneracy_edgeProper_of_not_mem_forbiddenModes
          (n := n) (edges := edges) (palette := palette)
          (leaf := .q1) he hq2 hb hNot
    · subst hq1
      exact False.elim (e.q1Orbit_ne_q2Orbit hq2.symm)

private noncomputable def solveZeroZeroOrderedDegeneracyAux
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (c : ZeroZeroOrderedDegeneracyCertificate (n := n) owners palette) :
    ∀ (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
      (remaining : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)),
      c.order = earlier ++ remaining →
      ∀ a : ZeroOrbitAssignment (n := n) (G := G) t,
      zeroZeroAssignmentRespectsPalette (n := n) palette a →
      zeroZeroOrderedDegeneracyProperOn (n := n) c.edges earlier a →
        {a' : ZeroOrbitAssignment (n := n) (G := G) t //
          zeroZeroAssignmentRespectsPalette (n := n) palette a' ∧
            zeroZeroOrderedDegeneracyProperOn
              (n := n) c.edges (earlier ++ remaining) a'}
  | earlier, [], hOrder, a, hPalette, hProper => ⟨a, hPalette, by
      simpa using hProper⟩
  | earlier, q :: suffix, hOrder, a, hPalette, hProper => by
      classical
      have hNodup : (earlier ++ q :: suffix).Nodup := by
        simpa [hOrder] using c.orderNodup
      have hDisjoint :
          List.Disjoint earlier (q :: suffix) :=
        (List.nodup_append'.1 hNodup).2.2
      have hq : q ∉ earlier := by
        intro hMem
        exact hDisjoint hMem (by simp)
      have hCapacity :
          (zeroZeroOrderedDegeneracyForbiddenModes
            (n := n) c.edges palette earlier q a).card < (palette q).card :=
        c.capacity hOrder a hPalette hProper
      let b := Classical.choose
        (Finset.exists_mem_notMem_of_card_lt_card hCapacity)
      have hb :
          b ∈ palette q :=
        (Classical.choose_spec
          (Finset.exists_mem_notMem_of_card_lt_card hCapacity)).1
      have hNot :
          b ∉ zeroZeroOrderedDegeneracyForbiddenModes
            (n := n) c.edges palette earlier q a :=
        (Classical.choose_spec
          (Finset.exists_mem_notMem_of_card_lt_card hCapacity)).2
      let a' := zeroOrbitAssignmentOverwrite (n := n) a q b
      have hPalette' :
          zeroZeroAssignmentRespectsPalette (n := n) palette a' := by
        intro q'
        by_cases hEq : q' = q
        · subst hEq
          simpa [a']
        · simpa [a', zeroOrbitAssignmentOverwrite_of_ne, hEq] using hPalette q'
      have hProper' :
          zeroZeroOrderedDegeneracyProperOn
            (n := n) c.edges (earlier ++ [q]) a' :=
        zeroZeroOrderedDegeneracyProperOn_overwrite
          (n := n) (edges := c.edges) (palette := palette)
          hq hProper hb hNot
      simpa [a', List.append_assoc] using
        solveZeroZeroOrderedDegeneracyAux
          (c := c) (earlier := earlier ++ [q]) (remaining := suffix)
          (by simpa [List.append_assoc] using hOrder)
          a' hPalette' hProper'

noncomputable def solveZeroZeroSelectableTrace
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) :
    {es : List (ZeroZeroActualEdge (n := n) owners)} →
      ZeroZeroSelectableElimination (n := n) owners palette es →
        {a : ZeroOrbitAssignment (n := n) (G := G) t //
          zeroZeroAssignmentRespectsPalette (n := n) palette a ∧
            ∀ e ∈ es, ZeroZeroActualEdge.Proper (n := n) e a}
  | _, .nil base => ⟨fun q => (base q).1, by
      constructor
      · intro q
        exact (base q).2
      · simp⟩
  | _, .cons edge es leaf fresh choose allowed safe tail =>
      let solved := solveZeroZeroSelectableTrace palette tail
      let otherValue := solved.1 (edge.otherOrbit leaf)
      let b := choose otherValue
      let leafOrbit := edge.orbit leaf
      let a := zeroOrbitAssignmentOverwrite (n := n) solved.1 leafOrbit b
      have hHead :
          ZeroZeroActualEdge.Proper (n := n) edge a :=
        zeroZeroEdgeProper_overwrite_head
          (n := n) edge solved.1 leaf b (safe otherValue)
      ⟨a, by
        constructor
        · intro q
          by_cases hq : q = leafOrbit
          · subst hq
            simpa [a, b, otherValue, leafOrbit] using allowed otherValue
          · simpa [a, b, zeroOrbitAssignmentOverwrite_of_ne, hq] using solved.2.1 q
        · intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with rfl | he'
          · simpa [a] using hHead
          · rw [zeroZeroEdgeProper_overwrite_of_nonincident
              (n := n) e' solved.1 leafOrbit b (fresh e' he')]
            exact solved.2.2 e' he'⟩

structure ZeroZeroForestSolution
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owners : ZeroTypeMergeOwnerInventory (n := n) G t)
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) where
  assignment : ZeroOrbitAssignment (n := n) (G := G) t
  palette_mem : zeroZeroAssignmentRespectsPalette (n := n) palette assignment
  properZZ : properZeroZeroColouring owners assignment

noncomputable def zeroZeroOrderedDegeneracyCertificate_sound
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (c : ZeroZeroOrderedDegeneracyCertificate owners palette) :
    ZeroZeroForestSolution owners palette := by
  let a₀ : ZeroOrbitAssignment (G := G) t := fun q => (c.base q).1
  have hPalette₀ : zeroZeroAssignmentRespectsPalette palette a₀ := by
    intro q
    exact (c.base q).2
  have hProper₀ :
      zeroZeroOrderedDegeneracyProperOn c.edges [] a₀ := by
    intro e he hq1 hq2
    simp at hq1
  let solved :=
    solveZeroZeroOrderedDegeneracyAux
      (c := c) [] c.order
      (by simp) a₀ hPalette₀ hProper₀
  exact ⟨solved.1, solved.2.1,
    properZeroZeroColouring_of_edgeList (n := n) c.covers
      (fun e he => solved.2.2 e he
        (c.coversEdgeEndpoints e he).1
        (c.coversEdgeEndpoints e he).2)⟩

noncomputable def zeroZeroSelectableForestCertificate_sound
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (c : ZeroZeroSelectableForestCertificate (n := n) owners palette) :
    ZeroZeroForestSolution (n := n) owners palette := by
  let solved := solveZeroZeroSelectableTrace (n := n) palette c.selectable
  refine ⟨solved.1, solved.2.1, ?_⟩
  exact properZeroZeroColouring_of_edgeList (n := n) c.covers solved.2.2

structure ZeroZeroTrivalentPaletteEntry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) where
  first : LocalFactor (n := n) G q.1
  second : LocalFactor (n := n) G q.1
  third : LocalFactor (n := n) G q.1
  first_mem : first ∈ palette q
  second_mem : second ∈ palette q
  third_mem : third ∈ palette q
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third

abbrev ZeroZeroTrivalentPalette
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (palette : ZeroZeroPalette (n := n) (G := G) (t := t)) :=
  (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
    ZeroZeroTrivalentPaletteEntry (n := n) palette q

namespace ZeroZeroTrivalentPaletteEntry

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
variable {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}

noncomputable def chooseAvoiding
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (entry : ZeroZeroTrivalentPaletteEntry
      (n := n) palette (e.orbit leaf))
    (otherValue : LocalFactor (n := n) G (e.otherOrbit leaf).1) :
    LocalFactor (n := n) G (e.orbit leaf).1 := by
  classical
  by_cases h₁ : e.forbiddenAt leaf entry.first otherValue
  · by_cases h₂ : e.forbiddenAt leaf entry.second otherValue
    · exact entry.third
    · exact entry.second
  · exact entry.first

theorem chooseAvoiding_mem
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (entry : ZeroZeroTrivalentPaletteEntry
      (n := n) palette (e.orbit leaf))
    (otherValue : LocalFactor (n := n) G (e.otherOrbit leaf).1) :
    chooseAvoiding (n := n) leaf entry otherValue ∈ palette (e.orbit leaf) := by
  classical
  unfold chooseAvoiding
  by_cases h₁ : e.forbiddenAt leaf entry.first otherValue
  · by_cases h₂ : e.forbiddenAt leaf entry.second otherValue
    · simp [h₁, h₂, entry.third_mem]
    · simp [h₁, h₂, entry.second_mem]
  · simp [h₁, entry.first_mem]

theorem chooseAvoiding_compatible
    {e : ZeroZeroActualEdge (n := n) owners}
    (leaf : ZeroZeroActualEdge.Endpoint)
    (entry : ZeroZeroTrivalentPaletteEntry
      (n := n) palette (e.orbit leaf))
    (otherValue : LocalFactor (n := n) G (e.otherOrbit leaf).1) :
    e.compatibleAt leaf (chooseAvoiding (n := n) leaf entry otherValue) otherValue := by
  classical
  unfold ZeroZeroActualEdge.compatibleAt chooseAvoiding
  by_cases h₁ : e.forbiddenAt leaf entry.first otherValue
  · by_cases h₂ : e.forbiddenAt leaf entry.second otherValue
    · simp [h₁, h₂]
      cases leaf with
      | q1 =>
          intro h₃
          have hEq : entry.first = entry.third :=
            zeroZeroCorrespondence_reverse_functional_router (n := n) e.zzWitness otherValue h₁ h₃
          exact entry.first_ne_third hEq
      | q2 =>
          intro h₃
          have hEq : entry.first = entry.third :=
            zeroZeroCorrespondence_functional (n := n) e.zzWitness otherValue h₁ h₃
          exact entry.first_ne_third hEq
    · simp [h₁, h₂]
  · simp [h₁]

end ZeroZeroTrivalentPaletteEntry

noncomputable def zeroZeroSelectableEliminationOfTrivalent
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (tri : ZeroZeroTrivalentPalette (n := n) palette) :
    {es : List (ZeroZeroActualEdge (n := n) owners)} →
      ZeroZeroLeafElimination (n := n) owners es →
        ZeroZeroSelectableElimination (n := n) owners palette es
  | _, .nil =>
      .nil fun q => ⟨(tri q).first, (tri q).first_mem⟩
  | _, .cons e es leaf fresh tail =>
      let entry := tri (e.orbit leaf)
      .cons e es leaf fresh
        (fun otherValue =>
          ZeroZeroTrivalentPaletteEntry.chooseAvoiding
            (n := n) (e := e) leaf entry otherValue)
        (fun otherValue =>
          ZeroZeroTrivalentPaletteEntry.chooseAvoiding_mem
            (n := n) (e := e) leaf entry otherValue)
        (fun otherValue =>
          ZeroZeroTrivalentPaletteEntry.chooseAvoiding_compatible
            (n := n) (e := e) leaf entry otherValue)
        (zeroZeroSelectableEliminationOfTrivalent tri tail)

noncomputable def zeroZeroForestCertificate_trivalent_sound
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (c : ZeroZeroForestCertificate (n := n) owners)
    (tri : ZeroZeroTrivalentPalette (n := n) palette) :
    ZeroZeroForestSolution (n := n) owners palette := by
  let selectable :
      ZeroZeroSelectableForestCertificate (n := n) owners palette :=
    { edges := c.edges
      covers := c.covers
      nodup := c.nodup
      selectable := zeroZeroSelectableEliminationOfTrivalent (n := n) tri c.elimination }
  exact zeroZeroSelectableForestCertificate_sound (n := n) selectable

def ZeroTypeMergeConditionalRouteData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (o : ZeroTypeMergeOwner (n := n) G t) : Prop :=
  match o.classification with
  | .bothNonzero _ =>
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 o.witness)) ≠
        mergeTransportAlongWitness (n := n) o.witness
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 o.witness)))
  | .q1ZeroQ2Nonzero d =>
      ∃ pin : OrientedAnchoredBoundaryPinData
          (n := n) t o.witness (mergeWitnessQ1 o.witness),
        D.zeroOrbitLocalFactor (mergeWitnessQ1 o.witness)
          d.q1RepresentativeZero ≠ pin.pinned
  | .q1NonzeroQ2Zero d =>
      ∃ pin : Q2RootedMixedPinData (n := n) t o.witness,
        D.zeroOrbitLocalFactor (mergeWitnessQ2 o.witness)
          d.q2RepresentativeZero ≠ pin.pinned
  | .bothZero _ => True

theorem zeroTypeMergeOwnerRoute_of_conditionalData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {D : VariableZeroPatchData (n := n) G t}
    {o : ZeroTypeMergeOwner (n := n) G t}
    (h : ZeroTypeMergeConditionalRouteData (n := n) D o) :
    ZeroTypeMergeOwnerRoute o D := by
  cases hclass : o.classification with
  | bothNonzero d =>
      exact .nn d (by simpa [ZeroTypeMergeConditionalRouteData, hclass] using h)
  | q1ZeroQ2Nonzero d =>
      rcases (by
        simpa [ZeroTypeMergeConditionalRouteData, hclass] using h :
          ∃ pin : OrientedAnchoredBoundaryPinData
              (n := n) t o.witness (mergeWitnessQ1 o.witness),
            D.zeroOrbitLocalFactor (mergeWitnessQ1 o.witness)
              d.q1RepresentativeZero ≠ pin.pinned) with ⟨pin, breaker⟩
      exact .zn d pin breaker
  | q1NonzeroQ2Zero d =>
      rcases (by
        simpa [ZeroTypeMergeConditionalRouteData, hclass] using h :
          ∃ pin : Q2RootedMixedPinData (n := n) t o.witness,
            D.zeroOrbitLocalFactor (mergeWitnessQ2 o.witness)
              d.q2RepresentativeZero ≠ pin.pinned) with ⟨pin, breaker⟩
      exact .nz d pin breaker
  | bothZero d =>
      exact .zz d

noncomputable def ZeroTypeMergeRouterData.of_zeroZeroForestSolution
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (solution : ZeroZeroForestSolution (n := n) owners palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht solution.assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    ZeroTypeMergeRouterData (n := n) G t where
  isGMap := ht
  exactSourceSymmetry := hSymm
  owners := owners
  assignment := solution.assignment
  properZZ := solution.properZZ
  routes := fun o ho =>
    zeroTypeMergeOwnerRoute_of_conditionalData (n := n) (routes o ho)
  coversMerges := coversMerges

noncomputable def ZeroTypeMergeRouterData.of_zeroZeroOrderedDegeneracyCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (c : ZeroZeroOrderedDegeneracyCertificate owners palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht
            (zeroZeroOrderedDegeneracyCertificate_sound c).assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    ZeroTypeMergeRouterData (n := n) G t :=
  ZeroTypeMergeRouterData.of_zeroZeroForestSolution
    (n := n) ht hSymm
    (zeroZeroOrderedDegeneracyCertificate_sound c)
    routes coversMerges

theorem fpfRepresentable_of_zeroZeroOrderedDegeneracySolution
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (solution : ZeroZeroForestSolution (n := n) owners palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht solution.assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_zeroTypeMergeRouter
      (ZeroTypeMergeRouterData.of_zeroZeroForestSolution
        (n := n) ht hSymm solution routes coversMerges)

theorem fpfRepresentable_of_zeroZeroForestSolution
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (solution : ZeroZeroForestSolution (n := n) owners palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht solution.assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_zeroZeroOrderedDegeneracySolution
      (n := n) ht hSymm solution routes coversMerges

theorem fpfRepresentable_of_zeroZeroOrderedDegeneracyCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (c : ZeroZeroOrderedDegeneracyCertificate owners palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht
            (zeroZeroOrderedDegeneracyCertificate_sound c).assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_zeroTypeMergeRouter
      (ZeroTypeMergeRouterData.of_zeroZeroOrderedDegeneracyCertificate
        (n := n) ht hSymm c routes coversMerges)

theorem fpfRepresentable_of_trivalent_zeroZeroForestCertificate_viaOrderedDegeneracy
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (c : ZeroZeroForestCertificate (n := n) owners)
    (tri : ZeroZeroTrivalentPalette (n := n) palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht
            (zeroZeroForestCertificate_trivalent_sound
              (n := n) c tri).assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_zeroZeroOrderedDegeneracySolution
      (n := n) ht hSymm
      (zeroZeroForestCertificate_trivalent_sound (n := n) c tri)
      routes coversMerges

theorem fpfRepresentable_of_trivalent_zeroZeroForestCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    {t : BoolSeq n → BoolSeq n}
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {palette : ZeroZeroPalette (n := n) (G := G) (t := t)}
    (ht : IsGMap G t)
    (hSymm : Sym t = G)
    (c : ZeroZeroForestCertificate (n := n) owners)
    (tri : ZeroZeroTrivalentPalette (n := n) palette)
    (routes :
      ∀ o ∈ owners,
        ZeroTypeMergeConditionalRouteData
          (n := n)
          (zeroOrbitAssignmentPatch (n := n) ht
            (zeroZeroForestCertificate_trivalent_sound
              (n := n) c tri).assignment) o)
    (coversMerges :
      ∀ H, IsMinimalProperOvergroup G H → SourceOrbitMerge G H →
        ∃ o ∈ owners, o.H = H) :
    BooleanQ2.FPFRepresentable G := by
  exact
    fpfRepresentable_of_trivalent_zeroZeroForestCertificate_viaOrderedDegeneracy
      (n := n) ht hSymm c tri
      routes coversMerges

end PermGroupBoolean.Q2fpf
