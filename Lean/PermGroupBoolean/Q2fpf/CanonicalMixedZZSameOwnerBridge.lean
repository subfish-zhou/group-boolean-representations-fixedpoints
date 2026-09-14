import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.NonemptyTraceMixedLiteral
import PermGroupBoolean.Q2fpf.DepthTwoCriticalPacketAnchorEscape

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The concrete `q1` zero pin contributed by the canonical trace witness at the
ZZ witness's left endpoint. -/
def canonicalMixedZZSameOwnerQ1Pin
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) :
    LocalFactor (n := n) G (mergeWitnessQ1 wZZ) :=
  d.chosenTraceWitness.zeroOrbitLocalFactor
    (mergeWitnessQ1 wZZ) dZZ.q1RepresentativeZero

/-- The concrete `q2` zero pin contributed by the canonical trace witness at the
ZZ witness's right endpoint. -/
def canonicalMixedZZSameOwnerQ2Pin
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) :
    LocalFactor (n := n) G (mergeWitnessQ2 wZZ) :=
  d.chosenTraceWitness.zeroOrbitLocalFactor
    (mergeWitnessQ2 wZZ) dZZ.q2RepresentativeZero

theorem canonicalMixedZZSameOwnerPins_zeroZeroCorrespondence
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) :
    zeroZeroCorrespondence (n := n) dZZ
      (canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ)
      (canonicalMixedZZSameOwnerQ2Pin (n := n) d wZZ dZZ) := by
  rw [zeroZeroCorrespondence_iff]
  exact dZZ.zeroZeroMergeConstraint_of_mem_eventTrace d.chosenTraceWitness_mem

theorem canonicalMixedZZSameOwnerQ2Pin_target_eq_q1Pin_target_rightAct_canonicalForward
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) :
    (canonicalMixedZZSameOwnerQ2Pin (n := n) d wZZ dZZ).target =
      (canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ).target.rightAct
        wZZ.canonicalForwardTransporter := by
  have hCorr :=
    canonicalMixedZZSameOwnerPins_zeroZeroCorrespondence
      (n := n) d wZZ dZZ
  rw [zeroZeroCorrespondence_iff] at hCorr
  exact hCorr.trans
    (wZZ.mergeTransportAlongWitness_eq_rightAct_canonicalForwardTransporter
      (canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ).target)

private theorem canonicalOwnerLiteral_source_to_zeroRoot
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    d.ownerLiteral.row.rightAct d.canonicalBackwardTransporter =
      sourceOrbitRepresentative (n := n) G d.zeroRoot := by
  simpa [CanonicalOwnerLiteralTracePinnedData.canonicalBackwardTransporter,
    d.ownerLiteral_transporter_eq_canonicalBackward] using
    d.ownerLiteral.source_to_canonical

private theorem canonicalOwnerLiteral_target_to_pinned
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H) :
    (t d.ownerLiteral.row).rightAct d.canonicalBackwardTransporter =
      d.pinData.pinned.target := by
  simpa [CanonicalOwnerLiteralTracePinnedData.canonicalBackwardTransporter,
    d.ownerLiteral_transporter_eq_canonicalBackward] using
    d.ownerLiteral.target_to_pin

/-- Endpoint correction from the canonical mixed root/pin to the `q1` endpoint
of a same-owner ZZ witness. -/
structure CanonicalMixedZZSameOwnerQ1Correction
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) where
  transporter : Equiv.Perm (Fin n)
  transporter_mem : transporter ∈ H
  representative_rightAct :
    (sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct transporter =
      sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 wZZ)
  pinTarget_rightAct :
    d.pinData.pinned.target.rightAct transporter =
      (canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ).target

/-- Endpoint correction from the `q2` endpoint of a same-owner ZZ witness back
to the canonical mixed root/pin. -/
structure CanonicalMixedZZSameOwnerQ2Correction
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) where
  transporter : Equiv.Perm (Fin n)
  transporter_mem : transporter ∈ H
  representative_rightAct :
    (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 wZZ)).rightAct transporter =
      sourceOrbitRepresentative (n := n) G d.zeroRoot
  pinTarget_rightAct :
    (canonicalMixedZZSameOwnerQ2Pin (n := n) d wZZ dZZ).target.rightAct transporter =
      d.pinData.pinned.target

/-- Same-owner bridge data that factors a canonical mixed literal occurrence as
the canonical backward mixed leg followed by a pointed ZZ loop at the same
canonical root/pin. -/
structure CanonicalMixedZZSameOwnerBridgeCertificate
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ) where
  q1Correction :
    CanonicalMixedZZSameOwnerQ1Correction (n := n) d wZZ dZZ
  q2Correction :
    CanonicalMixedZZSameOwnerQ2Correction (n := n) d wZZ dZZ

namespace CanonicalMixedZZSameOwnerBridgeCertificate

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {d : CanonicalOwnerLiteralTracePinnedData (n := n) G t H}
variable {wZZ : VariableZeroPatchMergeWitness (n := n) G H}
variable {dZZ : MergeWitnessBothZero (n := n) t wZZ}

noncomputable def zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    Equiv.Perm (Fin n) :=
  c.q1Correction.transporter * wZZ.canonicalForwardTransporter *
    c.q2Correction.transporter

theorem zzTransporter_mem
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.zzTransporter ∈ H := by
  have hForward : wZZ.canonicalForwardTransporter ∈ H :=
    wZZ.canonicalForwardTransporter_mem d.overgroup_contains_exact
  exact
    H.mul_mem
      (H.mul_mem c.q1Correction.transporter_mem hForward)
      c.q2Correction.transporter_mem

theorem sourceRepresentative_rightAct_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    (sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct c.zzTransporter =
      sourceOrbitRepresentative (n := n) G d.zeroRoot := by
  calc
    (sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct c.zzTransporter
        =
          (((sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct
              c.q1Correction.transporter).rightAct
              wZZ.canonicalForwardTransporter).rightAct
            c.q2Correction.transporter := by
              simp [zzTransporter, BoolSeq.rightAct_mul, mul_assoc]
    _ =
          ((sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 wZZ)).rightAct
              wZZ.canonicalForwardTransporter).rightAct
            c.q2Correction.transporter := by
              rw [c.q1Correction.representative_rightAct]
    _ =
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 wZZ)).rightAct
            c.q2Correction.transporter := by
              rw [wZZ.q1Representative_rightAct_canonicalForwardTransporter]
    _ = sourceOrbitRepresentative (n := n) G d.zeroRoot :=
          c.q2Correction.representative_rightAct

theorem pinTarget_rightAct_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    d.pinData.pinned.target.rightAct c.zzTransporter = d.pinData.pinned.target := by
  have hQ2Target :
      (canonicalMixedZZSameOwnerQ2Pin (n := n) d wZZ dZZ).target =
        (canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ).target.rightAct
          wZZ.canonicalForwardTransporter :=
    canonicalMixedZZSameOwnerQ2Pin_target_eq_q1Pin_target_rightAct_canonicalForward
      (n := n) d wZZ dZZ
  calc
    d.pinData.pinned.target.rightAct c.zzTransporter
        =
          (((d.pinData.pinned.target.rightAct c.q1Correction.transporter).rightAct
              wZZ.canonicalForwardTransporter).rightAct
            c.q2Correction.transporter) := by
              simp [zzTransporter, BoolSeq.rightAct_mul, mul_assoc]
    _ =
          (((canonicalMixedZZSameOwnerQ1Pin (n := n) d wZZ dZZ).target).rightAct
              wZZ.canonicalForwardTransporter).rightAct
            c.q2Correction.transporter := by
              rw [c.q1Correction.pinTarget_rightAct]
    _ =
          ((canonicalMixedZZSameOwnerQ2Pin (n := n) d wZZ dZZ).target).rightAct
            c.q2Correction.transporter := by
              rw [← hQ2Target]
    _ = d.pinData.pinned.target := c.q2Correction.pinTarget_rightAct

noncomputable def toFactoredLiteralAnchorOccurrence
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    FactoredLiteralAnchorOccurrence (n := n) t H d.zeroRoot d.pinData.pinned where
  row := d.ownerLiteral.row
  mixedTransporter := d.canonicalBackwardTransporter
  mixedTransporter_mem := d.canonicalBackwardTransporter_mem
  zzTransporter := c.zzTransporter
  zzTransporter_mem := c.zzTransporter_mem
  source_to_canonical := by
    calc
      d.ownerLiteral.row.rightAct (d.canonicalBackwardTransporter * c.zzTransporter)
          =
            (d.ownerLiteral.row.rightAct d.canonicalBackwardTransporter).rightAct
              c.zzTransporter := by
                rw [BoolSeq.rightAct_mul]
      _ =
            (sourceOrbitRepresentative (n := n) G d.zeroRoot).rightAct
              c.zzTransporter := by
                rw [canonicalOwnerLiteral_source_to_zeroRoot (n := n) d]
      _ = sourceOrbitRepresentative (n := n) G d.zeroRoot :=
            c.sourceRepresentative_rightAct_zzTransporter
  target_to_pin := by
    calc
      (t d.ownerLiteral.row).rightAct (d.canonicalBackwardTransporter * c.zzTransporter)
          =
            ((t d.ownerLiteral.row).rightAct d.canonicalBackwardTransporter).rightAct
              c.zzTransporter := by
                rw [BoolSeq.rightAct_mul]
      _ = d.pinData.pinned.target.rightAct c.zzTransporter := by
            rw [canonicalOwnerLiteral_target_to_pinned (n := n) d]
      _ = d.pinData.pinned.target := c.pinTarget_rightAct_zzTransporter

noncomputable def toLiteralAnchorOccurrence
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    LiteralAnchorOccurrence (n := n) t H d.zeroRoot d.pinData.pinned :=
  c.toFactoredLiteralAnchorOccurrence.toLiteralAnchorOccurrence

@[simp] theorem toFactoredLiteralAnchorOccurrence_row
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.row = d.ownerLiteral.row :=
  rfl

theorem factoredOccurrence_row_eq_q2Representative
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.row =
      sourceOrbitRepresentative (n := n) G d.nonzeroOwnerOrbit := by
  simpa [toFactoredLiteralAnchorOccurrence] using
    d.ownerLiteral_row_eq_q2Representative

@[simp] theorem toFactoredLiteralAnchorOccurrence_mixedTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.mixedTransporter =
      d.canonicalBackwardTransporter :=
  rfl

theorem mixedTransporter_eq_canonicalForward_inv
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.mixedTransporter =
      d.canonicalForwardTransporter⁻¹ := by
  simp [toFactoredLiteralAnchorOccurrence,
    CanonicalOwnerLiteralTracePinnedData.canonicalBackwardTransporter,
    CanonicalOwnerLiteralTracePinnedData.canonicalForwardTransporter,
    VariableZeroPatchMergeWitness.canonicalBackwardTransporter]

@[simp] theorem toFactoredLiteralAnchorOccurrence_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.zzTransporter = c.zzTransporter :=
  rfl

theorem factoredOccurrence_transporter_eq_canonicalBackward_mul_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.transporter =
      d.canonicalBackwardTransporter * c.zzTransporter :=
  rfl

theorem factoredOccurrence_transporter_eq_canonicalForward_inv_mul_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toFactoredLiteralAnchorOccurrence.transporter =
      d.canonicalForwardTransporter⁻¹ * c.zzTransporter := by
  calc
    c.toFactoredLiteralAnchorOccurrence.transporter =
        d.canonicalBackwardTransporter * c.zzTransporter := by
          rfl
    _ = d.canonicalForwardTransporter⁻¹ * c.zzTransporter := by
          simp [CanonicalOwnerLiteralTracePinnedData.canonicalBackwardTransporter,
            CanonicalOwnerLiteralTracePinnedData.canonicalForwardTransporter,
            VariableZeroPatchMergeWitness.canonicalBackwardTransporter]

@[simp] theorem toLiteralAnchorOccurrence_row
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toLiteralAnchorOccurrence.row = d.ownerLiteral.row :=
  rfl

theorem literalOccurrence_transporter_eq_canonicalForward_inv_mul_zzTransporter
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toLiteralAnchorOccurrence.transporter =
      d.canonicalForwardTransporter⁻¹ * c.zzTransporter := by
  simpa [toLiteralAnchorOccurrence] using
    c.factoredOccurrence_transporter_eq_canonicalForward_inv_mul_zzTransporter

theorem literalOccurrence_transporter_mem
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toLiteralAnchorOccurrence.transporter ∈ H :=
  c.toLiteralAnchorOccurrence.transporter_mem

theorem literalOccurrence_source_to_canonical
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    c.toLiteralAnchorOccurrence.row.rightAct c.toLiteralAnchorOccurrence.transporter =
      sourceOrbitRepresentative (n := n) G d.zeroRoot :=
  c.toLiteralAnchorOccurrence.source_to_canonical

theorem literalOccurrence_target_to_pin
    (c : CanonicalMixedZZSameOwnerBridgeCertificate (n := n) d wZZ dZZ) :
    (t c.toLiteralAnchorOccurrence.row).rightAct
        c.toLiteralAnchorOccurrence.transporter =
      d.pinData.pinned.target :=
  c.toLiteralAnchorOccurrence.target_to_pin

end CanonicalMixedZZSameOwnerBridgeCertificate

end PermGroupBoolean.Q2fpf
