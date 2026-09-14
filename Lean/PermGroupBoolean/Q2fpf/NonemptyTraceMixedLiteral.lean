import PermGroupBoolean.Q2fpf.ZZMixedCompanion
import PermGroupBoolean.Q2fpf.ThreeMixedActualAnchorDisjointEscape

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- `Sym t = G` already contains the `G`-equivariance needed by the zero-patch
machinery, so callers do not need to carry a separate `IsGMap G t` hypothesis
unless they want API compatibility with older constructors. -/
theorem isGMap_of_symEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G) :
    IsGMap G t := by
  rw [← hSym]
  exact isGMap_Sym t

/-- An actual oriented mixed covariance-failure literal: the chosen source is a
zero row, its transported partner is nonzero, and the covariance equation
fails along one explicit `H`-element. -/
structure NonemptyTraceMixedLiteral
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  source : BoolSeq n
  transport : Equiv.Perm (Fin n)
  transport_mem_overgroup : transport ∈ H
  transport_not_mem_exactSymmetry : transport ∉ G
  source_zero : t source = BoolSeq.zero
  transported_target_nonzero : t (source.rightAct transport) ≠ BoolSeq.zero
  covariance_failure :
    t (source.rightAct transport) ≠ (t source).rightAct transport

private theorem gMap_zero_of_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y)
    (hxZero : t x = BoolSeq.zero) :
    t y = BoolSeq.zero := by
  rcases hxy with ⟨σ, hσ⟩
  calc
    t y = t (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ = (t x).rightAct (σ : Equiv.Perm (Fin n)) := ht σ σ.property x
    _ = BoolSeq.zero := by simp [hxZero, zero_rightAct]

private theorem representativeZeroIff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (x : BoolSeq n) :
    t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero ↔
      t x = BoolSeq.zero := by
  constructor
  · intro hRepZero
    exact gMap_zero_of_sameGOrbit
      (n := n) ht
      (sameGOrbit_sourceOrbitRepresentative (n := n) G x)
      hRepZero
  · intro hxZero
    exact gMap_zero_of_sameGOrbit
      (n := n) ht
      (sameGOrbit_symm
        (sameGOrbit_sourceOrbitRepresentative (n := n) G x))
      hxZero

namespace NonemptyTraceMixedLiteral

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

def toSymFailureOccurrence
    (d : NonemptyTraceMixedLiteral (n := n) G t H) :
    SymFailureOccurrence G H t where
  σ := d.transport
  σ_mem_overgroup := d.transport_mem_overgroup
  σ_not_mem_exactSymmetry := d.transport_not_mem_exactSymmetry
  source := d.source
  covariance_failure := d.covariance_failure

@[simp] theorem toSymFailureOccurrence_source
    (d : NonemptyTraceMixedLiteral (n := n) G t H) :
    d.toSymFailureOccurrence.source = d.source :=
  rfl

@[simp] theorem toSymFailureOccurrence_sigma
    (d : NonemptyTraceMixedLiteral (n := n) G t H) :
    d.toSymFailureOccurrence.σ = d.transport :=
  rfl

theorem transport_not_mem_Sym
    (d : NonemptyTraceMixedLiteral (n := n) G t H) :
    d.transport ∉ Sym t :=
  not_mem_Sym_of_covariance_failure d.covariance_failure

theorem not_sameGOrbit
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    ¬ SameGOrbit G d.source (d.source.rightAct d.transport) := by
  intro hSame
  have hImageZero :
      t (d.source.rightAct d.transport) = BoolSeq.zero :=
    gMap_zero_of_sameGOrbit
      (n := n) ht hSame d.source_zero
  exact d.transported_target_nonzero hImageZero

def toVariableZeroPatchMergeWitness
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    VariableZeroPatchMergeWitness (n := n) G H :=
  d.toSymFailureOccurrence.toVariableZeroPatchMergeWitness
    (d.not_sameGOrbit ht)

@[simp] theorem toVariableZeroPatchMergeWitness_source
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    (d.toVariableZeroPatchMergeWitness ht).source = d.source :=
  rfl

@[simp] theorem toVariableZeroPatchMergeWitness_sigma
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    (d.toVariableZeroPatchMergeWitness ht).sigma = d.transport :=
  rfl

theorem q1RepresentativeZero
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    t (sourceOrbitRepresentative (n := n) G
      (mergeWitnessQ1 (d.toVariableZeroPatchMergeWitness ht))) = BoolSeq.zero := by
  simpa [NonemptyTraceMixedLiteral.toVariableZeroPatchMergeWitness]
    using (representativeZeroIff_of_isGMap (n := n) (G := G) (t := t) ht d.source).2
      d.source_zero

theorem q2RepresentativeNonzero
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t) :
    t (sourceOrbitRepresentative (n := n) G
      (mergeWitnessQ2 (d.toVariableZeroPatchMergeWitness ht))) ≠ BoolSeq.zero := by
  intro hZero
  exact d.transported_target_nonzero
    ((representativeZeroIff_of_isGMap
      (n := n) (G := G) (t := t) ht (d.source.rightAct d.transport)).1
      (by
        simpa [NonemptyTraceMixedLiteral.toVariableZeroPatchMergeWitness] using hZero))

noncomputable def tracePinnedOwnerPinDataOfTraceMember
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t)
    (D : VariableZeroPatchData (n := n) G t)
    (hD : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    OrientedAnchoredBoundaryPinData
      (n := n) t
      (d.toVariableZeroPatchMergeWitness ht)
      (mergeWitnessQ1 (d.toVariableZeroPatchMergeWitness ht)) := by
  let w := d.toVariableZeroPatchMergeWitness ht
  let dMixed : MergeWitnessQ1ZeroQ2Nonzero (n := n) t w :=
    ⟨d.q1RepresentativeZero ht, d.q2RepresentativeNonzero ht⟩
  let pinned : LocalFactor (n := n) G (mergeWitnessQ1 w) :=
    D.zeroOrbitLocalFactor (mergeWitnessQ1 w) dMixed.q1RepresentativeZero
  have hConstraint :
      D ∈ variableZeroPatchMergeConstraintSet (n := n) t w :=
    variableZeroPatchEventTrace_subset_mergeConstraintSet
      (n := n) (t := t) w hD
  have hOriented :
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        mergeTransportAlongWitness (n := n) w pinned.target := by
    have hConstraint' :
        (D.localFactorFamily (mergeWitnessQ2 w)).target =
          mergeTransportAlongWitness (n := n) w
            ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
      simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
        using hConstraint
    have hQ2Eval :
        (D.localFactorFamily (mergeWitnessQ2 w)).target =
          t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) := by
      calc
        (D.localFactorFamily (mergeWitnessQ2 w)).target =
            variableZeroPatchNowhereZeroGMap D
              (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) := by
                symm
                exact variableZeroPatchNowhereZeroGMap_apply_rep
                  (n := n) D (mergeWitnessQ2 w)
        _ = t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) :=
          variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
            (n := n) D dMixed.q2RepresentativeNonzero
    have hQ1Eval :
        (D.localFactorFamily (mergeWitnessQ1 w)).target = pinned.target := by
      exact congrArg LocalFactor.target
        (D.localFactorFamily_of_rep_zero dMixed.q1RepresentativeZero)
    calc
      t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
          (D.localFactorFamily (mergeWitnessQ2 w)).target := hQ2Eval.symm
      _ =
          mergeTransportAlongWitness (n := n) w
            ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
      _ = mergeTransportAlongWitness (n := n) w pinned.target := by
            rw [hQ1Eval]
  exact dMixed.toOrientedAnchoredBoundaryPinData pinned hOriented

theorem tracePinnedOwnerPinData_tracePinned
    (d : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t)
    (D : VariableZeroPatchData (n := n) G t)
    (hD : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    ∀ ⦃D' : VariableZeroPatchData (n := n) G t⦄,
      D' ∈ variableZeroPatchEventTrace (n := n) (G := G) t H →
        D'.zeroOrbitLocalFactor
            (mergeWitnessQ1 (d.toVariableZeroPatchMergeWitness ht))
            (d.tracePinnedOwnerPinDataOfTraceMember ht D hD).rootRepresentativeZero =
          (d.tracePinnedOwnerPinDataOfTraceMember ht D hD).pinned := by
  intro D' hD'
  exact
    (d.tracePinnedOwnerPinDataOfTraceMember ht D hD).rootChoice_eq_pinned_of_mergeConstraint
      (variableZeroPatchEventTrace_subset_mergeConstraintSet
        (n := n) (t := t) (d.toVariableZeroPatchMergeWitness ht) hD')

end NonemptyTraceMixedLiteral

namespace VariableZeroPatchMergeWitness

variable {G H : Subgroup (Equiv.Perm (Fin n))}

/-- The canonical transporter sending the witness-side zero representative
forward to the witness-side nonzero representative. -/
noncomputable def canonicalForwardTransporter
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    Equiv.Perm (Fin n) :=
  (w.sourceTransporter : Equiv.Perm (Fin n)) * w.sigma *
    (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))

/-- The inverse canonical transporter, used by literal-anchor occurrences whose
row is the canonical nonzero representative and whose target is the pinned root
value. -/
noncomputable def canonicalBackwardTransporter
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    Equiv.Perm (Fin n) :=
  (w.canonicalForwardTransporter)⁻¹

theorem canonicalForwardTransporter_mem
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (hGH : G ≤ H) :
    w.canonicalForwardTransporter ∈ H := by
  exact
    H.mul_mem
      (H.mul_mem (hGH (w.sourceTransporter).property) w.sigma_mem)
      (hGH (w.imageRepresentativeTransporter).property)

theorem canonicalBackwardTransporter_mem
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (hGH : G ≤ H) :
    w.canonicalBackwardTransporter ∈ H :=
  H.inv_mem (w.canonicalForwardTransporter_mem hGH)

theorem q1Representative_rightAct_canonicalForwardTransporter
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)).rightAct
        w.canonicalForwardTransporter =
      sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w) := by
  calc
    (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)).rightAct
        w.canonicalForwardTransporter
        =
          (((sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)).rightAct
            (w.sourceTransporter : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
              (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := by
                simp [canonicalForwardTransporter, ← BoolSeq.rightAct_mul, mul_assoc]
    _ = ((w.source.rightAct w.sigma).rightAct
          (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))) := by
            rw [w.sourceTransporter_spec]
    _ = sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w) := by
          simpa [mergeWitnessQ2] using w.imageRepresentativeTransporter_spec.symm

theorem q2Representative_rightAct_canonicalBackwardTransporter
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)).rightAct
        w.canonicalBackwardTransporter =
      sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w) := by
  have hForward := w.q1Representative_rightAct_canonicalForwardTransporter
  have hBackward :=
    congrArg (fun y : BoolSeq n => y.rightAct w.canonicalBackwardTransporter) hForward
  simpa [canonicalBackwardTransporter, ← BoolSeq.rightAct_mul] using hBackward.symm

theorem mergeTransportAlongWitness_eq_rightAct_canonicalForwardTransporter
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (y : BoolSeq n) :
    mergeTransportAlongWitness (n := n) w y =
      y.rightAct w.canonicalForwardTransporter := by
  simp [mergeTransportAlongWitness, canonicalForwardTransporter,
    ← BoolSeq.rightAct_mul, mul_assoc]

end VariableZeroPatchMergeWitness

namespace OrientedAnchoredBoundaryPinData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}
variable {qRoot : SourceOrbitQuotient (n := n) G}

theorem q2RepresentativeTarget_eq_pinned_rightAct_canonicalForwardTransporter
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot) :
    t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
      d.pinned.target.rightAct w.canonicalForwardTransporter := by
  calc
    t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
        mergeTransportAlongWitness (n := n) w d.pinned.target :=
      d.orientedTargetEquation
    _ = d.pinned.target.rightAct w.canonicalForwardTransporter :=
      w.mergeTransportAlongWitness_eq_rightAct_canonicalForwardTransporter
        d.pinned.target

noncomputable def toCanonicalOwnerLiteralOccurrence
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (hGH : G ≤ H) :
    LiteralAnchorOccurrence (n := n) t H qRoot d.pinned where
  row := sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))
  transporter := w.canonicalBackwardTransporter
  transporter_mem := w.canonicalBackwardTransporter_mem hGH
  source_to_canonical := by
    calc
      (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))).rightAct
          w.canonicalBackwardTransporter
          =
            sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w) :=
        w.q2Representative_rightAct_canonicalBackwardTransporter
      _ = sourceOrbitRepresentative (n := n) G qRoot := by
            simp [d.root_eq_q1]
  target_to_pin := by
    have hForward :
        t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
          d.pinned.target.rightAct w.canonicalForwardTransporter :=
      d.q2RepresentativeTarget_eq_pinned_rightAct_canonicalForwardTransporter
    have hBackward :=
      congrArg (fun y : BoolSeq n => y.rightAct w.canonicalBackwardTransporter) hForward
    simpa [VariableZeroPatchMergeWitness.canonicalBackwardTransporter,
      ← BoolSeq.rightAct_mul] using hBackward

@[simp] theorem toCanonicalOwnerLiteralOccurrence_row
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (hGH : G ≤ H) :
    (d.toCanonicalOwnerLiteralOccurrence hGH).row =
      sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)) :=
  rfl

@[simp] theorem toCanonicalOwnerLiteralOccurrence_transporter
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (hGH : G ≤ H) :
    (d.toCanonicalOwnerLiteralOccurrence hGH).transporter =
      w.canonicalBackwardTransporter :=
  rfl

end OrientedAnchoredBoundaryPinData

private theorem not_both_zero_of_covariance_failure
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (occ : SymFailureOccurrence G H t) :
    ¬ (t occ.source = BoolSeq.zero ∧
      t occ.transportedSource = BoolSeq.zero) := by
  rintro ⟨hSourceZero, hImageZero⟩
  apply occ.covariance_failure
  calc
    t (occ.source.rightAct occ.σ) = t occ.transportedSource := by
      simp [SymFailureOccurrence.transportedSource]
    _ = BoolSeq.zero := hImageZero
    _ = (t occ.source).rightAct occ.σ := by
      simp [hSourceZero, zero_rightAct]

private theorem not_both_nonzero_of_traceMember
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (occ : SymFailureOccurrence G H t)
    {D : VariableZeroPatchData (n := n) G t}
    (hTrace : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    ¬ (t occ.source ≠ BoolSeq.zero ∧
      t occ.transportedSource ≠ BoolSeq.zero) := by
  rintro ⟨hSourceNe, hImageNe⟩
  have hEventH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun := hTrace
  have hSourceEq :
      variableZeroPatchNowhereZeroGMap D occ.source = t occ.source :=
    variableZeroPatchNowhereZeroGMap_apply_of_ne_zero (n := n) D hSourceNe
  have hImageEq :
      variableZeroPatchNowhereZeroGMap D occ.transportedSource =
        t occ.transportedSource :=
    variableZeroPatchNowhereZeroGMap_apply_of_ne_zero (n := n) D hImageNe
  apply occ.covariance_failure
  calc
    t (occ.source.rightAct occ.σ) = t occ.transportedSource := by
      simp [SymFailureOccurrence.transportedSource]
    _ = variableZeroPatchNowhereZeroGMap D occ.transportedSource := hImageEq.symm
    _ = variableZeroPatchNowhereZeroGMap D (occ.source.rightAct occ.σ) := by
      simp [SymFailureOccurrence.transportedSource]
    _ = (variableZeroPatchNowhereZeroGMap D occ.source).rightAct occ.σ :=
      hEventH occ.σ occ.σ_mem_overgroup occ.source
    _ = (t occ.source).rightAct occ.σ := by
      rw [hSourceEq]

private theorem source_of_transportedSource_rightAct_inv
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (occ : SymFailureOccurrence G H t) :
    occ.transportedSource.rightAct occ.σ⁻¹ = occ.source := by
  rw [SymFailureOccurrence.transportedSource, ← BoolSeq.rightAct_mul,
    mul_inv_cancel, BoolSeq.rightAct_one_perm]

private theorem covariance_failure_of_reverse_transport
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (occ : SymFailureOccurrence G H t) :
    t (occ.transportedSource.rightAct occ.σ⁻¹) ≠
      (t occ.transportedSource).rightAct occ.σ⁻¹ := by
  intro hRev
  rw [source_of_transportedSource_rightAct_inv (occ := occ)] at hRev
  have hRev' : t occ.source = (t occ.transportedSource).rightAct occ.σ⁻¹ := hRev
  have hForward :
      (t occ.source).rightAct occ.σ =
        ((t occ.transportedSource).rightAct occ.σ⁻¹).rightAct occ.σ := by
    simpa using congrArg (fun y => y.rightAct occ.σ) hRev'
  rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm] at hForward
  have hForward' :
      (t occ.source).rightAct occ.σ = t occ.transportedSource := hForward
  exact occ.covariance_failure hForward'.symm

namespace SymFailureOccurrence

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

def toNonemptyTraceMixedLiteralOfSourceZero
    (occ : SymFailureOccurrence G H t)
    (hSourceZero : t occ.source = BoolSeq.zero)
    (hTransportedNonzero : t occ.transportedSource ≠ BoolSeq.zero) :
    NonemptyTraceMixedLiteral (n := n) G t H where
  source := occ.source
  transport := occ.σ
  transport_mem_overgroup := occ.σ_mem_overgroup
  transport_not_mem_exactSymmetry := occ.σ_not_mem_exactSymmetry
  source_zero := hSourceZero
  transported_target_nonzero := by
    simpa [SymFailureOccurrence.transportedSource] using hTransportedNonzero
  covariance_failure := occ.covariance_failure

def toNonemptyTraceMixedLiteralOfTransportedZero
    (occ : SymFailureOccurrence G H t)
    (hTransportedZero : t occ.transportedSource = BoolSeq.zero)
    (hSourceNonzero : t occ.source ≠ BoolSeq.zero) :
    NonemptyTraceMixedLiteral (n := n) G t H where
  source := occ.transportedSource
  transport := occ.σ⁻¹
  transport_mem_overgroup := H.inv_mem occ.σ_mem_overgroup
  transport_not_mem_exactSymmetry := by
    intro hInvG
    exact occ.σ_not_mem_exactSymmetry (by simpa using G.inv_mem hInvG)
  source_zero := hTransportedZero
  transported_target_nonzero := by
    intro hZero
    rw [source_of_transportedSource_rightAct_inv (occ := occ)] at hZero
    exact hSourceNonzero hZero
  covariance_failure := covariance_failure_of_reverse_transport (occ := occ)

end SymFailureOccurrence

/-- Produce an actual oriented mixed failure literal from a nonempty variable
zero-patch `H`-event trace. The source is always chosen so that `t source = 0`
and the transported endpoint is genuinely nonzero; if the original occurrence
comes with the zero at the transported endpoint, the transport is inverted
explicitly. -/
noncomputable def nonemptyTraceMixedLiteralOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    NonemptyTraceMixedLiteral (n := n) G t H := by
  classical
  let ht : IsGMap G t := isGMap_of_symEq (n := n) hSym
  let occ :=
    symFailureOccurrenceOfSymEqOfLt
      (n := n) (G := G) (H := H) (h := t) ht hSym hProper
  let D : VariableZeroPatchData (n := n) G t := Classical.choose hTrace
  have hDTrace : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H :=
    Classical.choose_spec hTrace
  by_cases hSourceZero : t occ.source = BoolSeq.zero
  · have hTransportedNonzero : t occ.transportedSource ≠ BoolSeq.zero := by
      intro hTransportedZero
      exact
        not_both_zero_of_covariance_failure occ
          ⟨hSourceZero, hTransportedZero⟩
    exact
      occ.toNonemptyTraceMixedLiteralOfSourceZero
        hSourceZero hTransportedNonzero
  · have hTransportedZero : t occ.transportedSource = BoolSeq.zero := by
      by_cases hTransportedZero : t occ.transportedSource = BoolSeq.zero
      · exact hTransportedZero
      · exfalso
        exact
          not_both_nonzero_of_traceMember occ hDTrace
            ⟨hSourceZero, hTransportedZero⟩
    exact
      occ.toNonemptyTraceMixedLiteralOfTransportedZero
        hTransportedZero hSourceZero

/-- Compatibility wrapper for callers that already carry `IsGMap G t`
separately. The extra hypothesis is mathematically redundant once `Sym t = G`
is known. -/
noncomputable def nonemptyTraceMixedLiteralOfIsGMapOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (_ht : IsGMap G t)
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    NonemptyTraceMixedLiteral (n := n) G t H :=
  nonemptyTraceMixedLiteralOfSymmEqOfLtOfEventTraceNonempty
    (n := n) (G := G) (H := H) (t := t) hSym hProper hTrace

/-- Canonical owner-literal bundle built from one actual mixed literal and one
actual trace witness. The bundle is witness-coherent by construction: the
merge witness, pinned boundary data, and literal anchor occurrence all come
from the same `NonemptyTraceMixedLiteral` and the same chosen trace member. -/
structure CanonicalOwnerLiteralTracePinnedData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  literal : NonemptyTraceMixedLiteral (n := n) G t H
  exactSymmetryMap : IsGMap G t
  overgroup_contains_exact : G ≤ H
  chosenTraceWitness : VariableZeroPatchData (n := n) G t
  chosenTraceWitness_mem :
    chosenTraceWitness ∈ variableZeroPatchEventTrace (n := n) (G := G) t H
  pinData :
    OrientedAnchoredBoundaryPinData
      (n := n) t
      (literal.toVariableZeroPatchMergeWitness exactSymmetryMap)
      (mergeWitnessQ1
        (literal.toVariableZeroPatchMergeWitness exactSymmetryMap))
  ownerLiteral :
    LiteralAnchorOccurrence
      (n := n) t H
      (mergeWitnessQ1
        (literal.toVariableZeroPatchMergeWitness exactSymmetryMap))
      pinData.pinned
  ownerLiteral_row_eq_q2Representative :
    ownerLiteral.row =
      sourceOrbitRepresentative (n := n) G
        (mergeWitnessQ2
          (literal.toVariableZeroPatchMergeWitness exactSymmetryMap))
  ownerLiteral_transporter_eq_canonicalBackward :
    ownerLiteral.transporter =
      VariableZeroPatchMergeWitness.canonicalBackwardTransporter
        (literal.toVariableZeroPatchMergeWitness exactSymmetryMap)
  tracePinned :
    ∀ ⦃D : VariableZeroPatchData (n := n) G t⦄,
      D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H →
        D.zeroOrbitLocalFactor
            (mergeWitnessQ1
              (literal.toVariableZeroPatchMergeWitness exactSymmetryMap))
            pinData.rootRepresentativeZero =
          pinData.pinned

namespace CanonicalOwnerLiteralTracePinnedData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

abbrev witness
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    VariableZeroPatchMergeWitness (n := n) G H :=
  d.literal.toVariableZeroPatchMergeWitness d.exactSymmetryMap

abbrev zeroRoot
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    SourceOrbitQuotient (n := n) G :=
  mergeWitnessQ1 d.witness

abbrev nonzeroOwnerOrbit
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    SourceOrbitQuotient (n := n) G :=
  mergeWitnessQ2 d.witness

def boundaryPinCertificate
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    VariableZeroPatchBoundaryPinCertificate
      (n := n) (G := G) (t := t) d.witness :=
  d.pinData.toBoundaryPinCertificate

noncomputable def canonicalForwardTransporter
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    Equiv.Perm (Fin n) :=
  d.witness.canonicalForwardTransporter

noncomputable def canonicalBackwardTransporter
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    Equiv.Perm (Fin n) :=
  d.witness.canonicalBackwardTransporter

theorem canonicalForwardTransporter_mem
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    d.canonicalForwardTransporter ∈ H :=
  d.witness.canonicalForwardTransporter_mem d.overgroup_contains_exact

theorem canonicalBackwardTransporter_mem
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    d.canonicalBackwardTransporter ∈ H :=
  d.witness.canonicalBackwardTransporter_mem d.overgroup_contains_exact

theorem canonicalForwardTransporter_maps_zeroRepresentative
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    (sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct
        d.canonicalForwardTransporter =
      sourceOrbitRepresentative (n := n) G d.nonzeroOwnerOrbit :=
  d.witness.q1Representative_rightAct_canonicalForwardTransporter

theorem canonicalBackwardTransporter_maps_nonzeroRepresentative
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    (sourceOrbitRepresentative (n := n) G d.nonzeroOwnerOrbit).rightAct
        d.canonicalBackwardTransporter =
      sourceOrbitRepresentative (n := n) G d.zeroRoot :=
  d.witness.q2Representative_rightAct_canonicalBackwardTransporter

theorem nonzeroRepresentativeTarget_eq_forward_pin
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    t (sourceOrbitRepresentative (n := n) G d.nonzeroOwnerOrbit) =
      d.pinData.pinned.target.rightAct d.canonicalForwardTransporter :=
  d.pinData.q2RepresentativeTarget_eq_pinned_rightAct_canonicalForwardTransporter

def toMixedCompanionData
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    MixedCompanionData (n := n) G t H where
  witness := d.witness
  root := d.zeroRoot
  rootRepresentativeZero := d.pinData.rootRepresentativeZero
  pinned := d.pinData.pinned
  boundaryPinCertificate := d.boundaryPinCertificate
  traceRootPinned := d.tracePinned
  orientation := .q1ZeroQ2Nonzero d.pinData
  orientationRoot := by rfl
  orientationPinned := by rfl

end CanonicalOwnerLiteralTracePinnedData

noncomputable def canonicalOwnerLiteralTracePinnedDataOfTraceMember
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (literal : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t)
    (hGH : G ≤ H)
    (D : VariableZeroPatchData (n := n) G t)
    (hD : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H) :
    CanonicalOwnerLiteralTracePinnedData (n := n) G t H := by
  let pinData := literal.tracePinnedOwnerPinDataOfTraceMember ht D hD
  exact
    { literal := literal
      exactSymmetryMap := ht
      overgroup_contains_exact := hGH
      chosenTraceWitness := D
      chosenTraceWitness_mem := hD
      pinData := pinData
      ownerLiteral := pinData.toCanonicalOwnerLiteralOccurrence hGH
      ownerLiteral_row_eq_q2Representative := by
        simp [pinData]
      ownerLiteral_transporter_eq_canonicalBackward := by
        simp [pinData]
      tracePinned := by
        intro D' hD'
        exact literal.tracePinnedOwnerPinData_tracePinned ht D hD hD' }

noncomputable def canonicalOwnerLiteralTracePinnedDataOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (literal : NonemptyTraceMixedLiteral (n := n) G t H)
    (ht : IsGMap G t)
    (hGH : G ≤ H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    CanonicalOwnerLiteralTracePinnedData (n := n) G t H := by
  classical
  let D : VariableZeroPatchData (n := n) G t := Classical.choose hTrace
  have hD : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H :=
    Classical.choose_spec hTrace
  exact canonicalOwnerLiteralTracePinnedDataOfTraceMember
    (n := n) literal ht hGH D hD

noncomputable def canonicalOwnerLiteralTracePinnedDataOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    CanonicalOwnerLiteralTracePinnedData (n := n) G t H := by
  let ht : IsGMap G t := isGMap_of_symEq (n := n) hSym
  let literal :=
    nonemptyTraceMixedLiteralOfSymmEqOfLtOfEventTraceNonempty
      (n := n) (G := G) (H := H) (t := t) hSym hProper hTrace
  exact canonicalOwnerLiteralTracePinnedDataOfEventTraceNonempty
    (n := n) literal ht hProper.le hTrace

noncomputable def canonicalOwnerLiteralTracePinnedDataOfIsGMapOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (_ht : IsGMap G t)
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    CanonicalOwnerLiteralTracePinnedData (n := n) G t H :=
  canonicalOwnerLiteralTracePinnedDataOfSymmEqOfLtOfEventTraceNonempty
    (n := n) (G := G) (H := H) (t := t) hSym hProper hTrace

/-- Parallel bundle: one actual oriented mixed literal together with the
existing `MixedCompanionData` extracted from the same hypotheses. No claim is
made that the two constructions reuse the same internal witness. -/
structure NonemptyTraceMixedLiteralBundle
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  literal : NonemptyTraceMixedLiteral (n := n) G t H
  mixedCompanion : MixedCompanionData (n := n) G t H

noncomputable def nonemptyTraceMixedLiteralBundleOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    NonemptyTraceMixedLiteralBundle (n := n) G t H := by
  let ht : IsGMap G t := isGMap_of_symEq (n := n) hSym
  exact
    { literal :=
        nonemptyTraceMixedLiteralOfSymmEqOfLtOfEventTraceNonempty
          (n := n) (G := G) (H := H) (t := t) hSym hProper hTrace
      mixedCompanion :=
        mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty
          (n := n) (G := G) (H := H) (t := t) ht hSym hProper hTrace }

noncomputable def nonemptyTraceMixedLiteralBundleOfIsGMapOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (_ht : IsGMap G t)
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    NonemptyTraceMixedLiteralBundle (n := n) G t H :=
  nonemptyTraceMixedLiteralBundleOfSymmEqOfLtOfEventTraceNonempty
    (n := n) (G := G) (H := H) (t := t) hSym hProper hTrace

namespace CanonicalOwnerLiteralTracePinnedData

def toNonemptyTraceMixedLiteralBundle
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    NonemptyTraceMixedLiteralBundle (n := n) G t H where
  literal := d.literal
  mixedCompanion := d.toMixedCompanionData

end CanonicalOwnerLiteralTracePinnedData

end PermGroupBoolean.Q2fpf
