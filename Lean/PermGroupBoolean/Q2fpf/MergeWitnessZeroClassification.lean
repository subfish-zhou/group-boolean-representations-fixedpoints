import PermGroupBoolean.Q2fpf.CommonRootAnchorComplementEscape

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

abbrev mergeWitnessQ1
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    SourceOrbitQuotient (n := n) G :=
  (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)

abbrev mergeWitnessQ2
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    SourceOrbitQuotient (n := n) G :=
  (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)

structure MergeWitnessBothNonzero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Prop where
  q1RepresentativeNonzero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) ≠ BoolSeq.zero
  q2RepresentativeNonzero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) ≠ BoolSeq.zero

structure MergeWitnessQ1ZeroQ2Nonzero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Prop where
  q1RepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) = BoolSeq.zero
  q2RepresentativeNonzero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) ≠ BoolSeq.zero

structure MergeWitnessQ1NonzeroQ2Zero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Prop where
  q1RepresentativeNonzero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) ≠ BoolSeq.zero
  q2RepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) = BoolSeq.zero

structure MergeWitnessBothZero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Prop where
  q1RepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) = BoolSeq.zero
  q2RepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) = BoolSeq.zero

inductive MergeWitnessZeroClassification
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Type
  | bothNonzero (data : MergeWitnessBothNonzero (n := n) t w)
  | q1ZeroQ2Nonzero (data : MergeWitnessQ1ZeroQ2Nonzero (n := n) t w)
  | q1NonzeroQ2Zero (data : MergeWitnessQ1NonzeroQ2Zero (n := n) t w)
  | bothZero (data : MergeWitnessBothZero (n := n) t w)

noncomputable def classifyMergeWitnessZeros
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    MergeWitnessZeroClassification (n := n) t w := by
  classical
  by_cases hq1 :
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) = BoolSeq.zero
  · by_cases hq2 :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) = BoolSeq.zero
    · exact .bothZero ⟨hq1, hq2⟩
    · exact .q1ZeroQ2Nonzero ⟨hq1, hq2⟩
  · by_cases hq2 :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) = BoolSeq.zero
    · exact .q1NonzeroQ2Zero ⟨hq1, hq2⟩
    · exact .bothNonzero ⟨hq1, hq2⟩

namespace MergeWitnessBothNonzero

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}

theorem patch_preserves_representatives
    (d : MergeWitnessBothNonzero (n := n) t w)
    (D : VariableZeroPatchData (n := n) G t) :
    variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) =
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) ∧
      variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) := by
  exact
    ⟨variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
        (n := n) D d.q1RepresentativeNonzero,
      variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
        (n := n) D d.q2RepresentativeNonzero⟩

theorem not_mem_overgroupEvent_of_transport_ne
    (d : MergeWitnessBothNonzero (n := n) t w)
    (D : VariableZeroPatchData (n := n) G t)
    (hTransport :
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) ≠
        mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))) :
    variableZeroPatchNowhereZeroGMap D ∉
      overgroupEvent (n := n) (G := G) H := by
  intro hEvent
  have hConstraint :=
    variableZeroPatch_mem_mergeConstraintSet_of_mem_overgroupEvent
      (n := n) D w hEvent
  have hPreserves := d.patch_preserves_representatives D
  apply hTransport
  calc
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) :=
      hPreserves.2.symm
    _ = (D.localFactorFamily (mergeWitnessQ2 w)).target :=
      variableZeroPatchNowhereZeroGMap_apply_rep (n := n) D (mergeWitnessQ2 w)
    _ = mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
      simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
        using hConstraint
    _ = mergeTransportAlongWitness (n := n) w
          (variableZeroPatchNowhereZeroGMap D
            (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
      rw [variableZeroPatchNowhereZeroGMap_apply_rep]
    _ = mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
      rw [hPreserves.1]

theorem not_mem_eventTrace_of_transport_ne
    (d : MergeWitnessBothNonzero (n := n) t w)
    (D : VariableZeroPatchData (n := n) G t)
    (hTransport :
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) ≠
        mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))) :
    D ∉ variableZeroPatchEventTrace (n := n) (G := G) t H :=
  d.not_mem_overgroupEvent_of_transport_ne D hTransport

end MergeWitnessBothNonzero

namespace MergeWitnessQ1ZeroQ2Nonzero

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}

def toOrientedAnchoredBoundaryPinData
    (d : MergeWitnessQ1ZeroQ2Nonzero (n := n) t w)
    (pinned : LocalFactor (n := n) G (mergeWitnessQ1 w))
    (orientedTargetEquation :
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        mergeTransportAlongWitness (n := n) w pinned.target) :
    OrientedAnchoredBoundaryPinData
      (n := n) t w (mergeWitnessQ1 w) where
  root_eq_q1 := rfl
  rootRepresentativeZero := d.q1RepresentativeZero
  q2RepresentativeNonzero := d.q2RepresentativeNonzero
  pinned := pinned
  orientedTargetEquation := orientedTargetEquation

end MergeWitnessQ1ZeroQ2Nonzero

/-- The opposite mixed orientation, honestly rooted at `q2`.  Its pin equation
is the direct `q1 -> q2` equation supplied by the original witness. -/
structure Q2RootedMixedPinData
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    extends MergeWitnessQ1NonzeroQ2Zero (n := n) t w where
  pinned : LocalFactor (n := n) G (mergeWitnessQ2 w)
  rootQ2TargetEquation :
    pinned.target =
      mergeTransportAlongWitness (n := n) w
        (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))

namespace MergeWitnessQ1NonzeroQ2Zero

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}

def toQ2RootedMixedPinData
    (d : MergeWitnessQ1NonzeroQ2Zero (n := n) t w)
    (pinned : LocalFactor (n := n) G (mergeWitnessQ2 w))
    (rootQ2TargetEquation :
      pinned.target =
        mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))) :
    Q2RootedMixedPinData (n := n) t w where
  toMergeWitnessQ1NonzeroQ2Zero := d
  pinned := pinned
  rootQ2TargetEquation := rootQ2TargetEquation

end MergeWitnessQ1NonzeroQ2Zero

namespace Q2RootedMixedPinData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}

theorem rootChoice_eq_pinned_of_mergeConstraint
    (d : Q2RootedMixedPinData (n := n) t w)
    {D : VariableZeroPatchData (n := n) G t}
    (hConstraint : D ∈ variableZeroPatchMergeConstraintSet (n := n) t w) :
    D.zeroOrbitLocalFactor (mergeWitnessQ2 w) d.q2RepresentativeZero =
      d.pinned := by
  have hConstraint' :
      (D.localFactorFamily (mergeWitnessQ2 w)).target =
        mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
    simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
      using hConstraint
  have hQ1Target :
      (D.localFactorFamily (mergeWitnessQ1 w)).target =
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) := by
    calc
      (D.localFactorFamily (mergeWitnessQ1 w)).target =
          variableZeroPatchNowhereZeroGMap D
            (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) := by
        symm
        exact variableZeroPatchNowhereZeroGMap_apply_rep
          (n := n) D (mergeWitnessQ1 w)
      _ = t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) :=
        variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
          (n := n) D d.q1RepresentativeNonzero
  apply LocalFactor.ext
  calc
    (D.zeroOrbitLocalFactor
        (mergeWitnessQ2 w) d.q2RepresentativeZero).target =
        (D.localFactorFamily (mergeWitnessQ2 w)).target := by
      rw [D.localFactorFamily_of_rep_zero d.q2RepresentativeZero]
    _ = mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
    _ = mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
      rw [hQ1Target]
    _ = d.pinned.target := d.rootQ2TargetEquation.symm

def toBoundaryPinCertificate
    (d : Q2RootedMixedPinData (n := n) t w) :
    VariableZeroPatchBoundaryPinCertificate
      (n := n) (G := G) (t := t) w where
  q := mergeWitnessQ2 w
  representativeZero := d.q2RepresentativeZero
  pinned := d.pinned
  pin := by
    intro D hConstraint
    exact d.rootChoice_eq_pinned_of_mergeConstraint hConstraint

end Q2RootedMixedPinData

/-- In the zero-zero branch, compatibility remains a binary equation between
the two independently chosen zero-orbit local factors. -/
def ZeroZeroMergeConstraint
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (d : MergeWitnessBothZero (n := n) t w)
    (D : VariableZeroPatchData (n := n) G t) : Prop :=
  (D.zeroOrbitLocalFactor
      (mergeWitnessQ2 w) d.q2RepresentativeZero).target =
    mergeTransportAlongWitness (n := n) w
      ((D.zeroOrbitLocalFactor
        (mergeWitnessQ1 w) d.q1RepresentativeZero).target)

namespace MergeWitnessBothZero

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}

theorem zeroZeroMergeConstraint_of_mem_mergeConstraintSet
    (d : MergeWitnessBothZero (n := n) t w)
    {D : VariableZeroPatchData (n := n) G t}
    (hConstraint : D ∈ variableZeroPatchMergeConstraintSet (n := n) t w) :
    ZeroZeroMergeConstraint (n := n) d D := by
  have hConstraint' :
      (D.localFactorFamily (mergeWitnessQ2 w)).target =
        mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
    simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
      using hConstraint
  simpa [ZeroZeroMergeConstraint,
    D.localFactorFamily_of_rep_zero d.q1RepresentativeZero,
    D.localFactorFamily_of_rep_zero d.q2RepresentativeZero]
    using hConstraint'

theorem zeroZeroMergeConstraint_of_mem_eventTrace
    (d : MergeWitnessBothZero (n := n) t w)
    {D : VariableZeroPatchData (n := n) G t}
    (hTrace : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    ZeroZeroMergeConstraint (n := n) d D :=
  d.zeroZeroMergeConstraint_of_mem_mergeConstraintSet
    (variableZeroPatchEventTrace_subset_mergeConstraintSet
      (n := n) (t := t) w hTrace)

end MergeWitnessBothZero

end PermGroupBoolean.Q2fpf
