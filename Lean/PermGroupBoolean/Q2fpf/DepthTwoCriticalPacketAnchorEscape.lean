import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ThreeMixedActualAnchorDisjointEscape

open Set
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-!
# Depth-two critical packet anchor escape

This leaf module formalizes an honest packet-local certificate API for the two
R1155 depth-two weighted frontiers `(m,z) = (2,3)` and `(1,6)`.

## Honest boundary

The module does **not** Lean-formalize the weighted equality partition
classification from R1155, and it does **not** actualize packet owners from an
abstract depth-two tree.  Instead it consumes literal same-owner certificates:

* a shared zero-root `qRoot`,
* explicit owner-local mixed/ZZ witnesses,
* explicit factored literal anchor occurrences,
* a packet-external minimal-source-merge firewall.

The endpoint theorems therefore certify only the supplied packet data.
-/

/-- The two depth-two critical weighted shapes isolated in R1155. -/
inductive DepthTwoCriticalShape
  | twoMixedThreeZZ
  | oneMixedSixZZ
  deriving DecidableEq, Repr

/-- The three canonical root pin layers used by the packet-local escape. -/
inductive DepthTwoCriticalLayer
  | A
  | Ac
  | Omega
  deriving DecidableEq, Fintype, Repr

/-- Packet owners are either mixed-only or ZZ-bearing. -/
inductive DepthTwoCriticalOwnerKind
  | mixedOnly
  | zzBearing
  deriving DecidableEq, Repr

/-- Explicit owner index set for the `(2,3)` packet shape. -/
inductive DepthTwoCriticalTwoMixedThreeZZOwner
  | aMixed
  | acMixed
  | omegaZZ0
  | omegaZZ1
  | omegaZZ2
  deriving DecidableEq, Fintype, Repr

/-- Explicit owner index set for the `(1,6)` packet shape. -/
inductive DepthTwoCriticalOneMixedSixZZOwner
  | aMixed
  | acZZ0
  | acZZ1
  | acZZ2
  | omegaZZ0
  | omegaZZ1
  | omegaZZ2
  deriving DecidableEq, Fintype, Repr

namespace DepthTwoCriticalShape

/-- The finite owner type attached to one critical shape. -/
abbrev Owner : DepthTwoCriticalShape → Type
  | .twoMixedThreeZZ => DepthTwoCriticalTwoMixedThreeZZOwner
  | .oneMixedSixZZ => DepthTwoCriticalOneMixedSixZZOwner

instance ownerDecidableEq (s : DepthTwoCriticalShape) :
    DecidableEq (Owner s) := by
  cases s <;> infer_instance

instance ownerFintype (s : DepthTwoCriticalShape) :
    Fintype (Owner s) := by
  cases s <;> infer_instance

/-- The unique canonical `A`-layer owner for each critical packet shape. -/
def aOwner : (s : DepthTwoCriticalShape) → Owner s
  | .twoMixedThreeZZ => .aMixed
  | .oneMixedSixZZ => .aMixed

/-- Canonical layer assignment matching the R1155 `(2,3)` / `(1,6)` prose. -/
def layer : (s : DepthTwoCriticalShape) → Owner s → DepthTwoCriticalLayer
  | .twoMixedThreeZZ, .aMixed => .A
  | .twoMixedThreeZZ, .acMixed => .Ac
  | .twoMixedThreeZZ, .omegaZZ0 => .Omega
  | .twoMixedThreeZZ, .omegaZZ1 => .Omega
  | .twoMixedThreeZZ, .omegaZZ2 => .Omega
  | .oneMixedSixZZ, .aMixed => .A
  | .oneMixedSixZZ, .acZZ0 => .Ac
  | .oneMixedSixZZ, .acZZ1 => .Ac
  | .oneMixedSixZZ, .acZZ2 => .Ac
  | .oneMixedSixZZ, .omegaZZ0 => .Omega
  | .oneMixedSixZZ, .omegaZZ1 => .Omega
  | .oneMixedSixZZ, .omegaZZ2 => .Omega

/-- Canonical owner-kind assignment for the two critical packet shapes. -/
def kind : (s : DepthTwoCriticalShape) → Owner s → DepthTwoCriticalOwnerKind
  | .twoMixedThreeZZ, .aMixed => .mixedOnly
  | .twoMixedThreeZZ, .acMixed => .mixedOnly
  | .twoMixedThreeZZ, .omegaZZ0 => .zzBearing
  | .twoMixedThreeZZ, .omegaZZ1 => .zzBearing
  | .twoMixedThreeZZ, .omegaZZ2 => .zzBearing
  | .oneMixedSixZZ, .aMixed => .mixedOnly
  | .oneMixedSixZZ, .acZZ0 => .zzBearing
  | .oneMixedSixZZ, .acZZ1 => .zzBearing
  | .oneMixedSixZZ, .acZZ2 => .zzBearing
  | .oneMixedSixZZ, .omegaZZ0 => .zzBearing
  | .oneMixedSixZZ, .omegaZZ1 => .zzBearing
  | .oneMixedSixZZ, .omegaZZ2 => .zzBearing

def ownerFinset (s : DepthTwoCriticalShape) : Finset (Owner s) :=
  Finset.univ

def mixedOwnersFinset (s : DepthTwoCriticalShape) : Finset (Owner s) :=
  (ownerFinset s).filter fun o => kind s o = .mixedOnly

def zzOwnersFinset (s : DepthTwoCriticalShape) : Finset (Owner s) :=
  (ownerFinset s).filter fun o => kind s o = .zzBearing

theorem layer_aOwner (s : DepthTwoCriticalShape) :
    layer s (aOwner s) = .A := by
  cases s <;> rfl

theorem eq_aOwner_of_layer_eq_A
    (s : DepthTwoCriticalShape) (o : Owner s)
    (ho : layer s o = .A) :
    o = aOwner s := by
  cases s <;> cases o <;> simp [layer, aOwner] at ho ⊢

theorem layer_surjective (s : DepthTwoCriticalShape) :
    Function.Surjective (layer s) := by
  intro l
  cases s
  · cases l with
    | A => exact ⟨.aMixed, rfl⟩
    | Ac => exact ⟨.acMixed, rfl⟩
    | Omega => exact ⟨.omegaZZ0, rfl⟩
  · cases l with
    | A => exact ⟨.aMixed, rfl⟩
    | Ac => exact ⟨.acZZ0, rfl⟩
    | Omega => exact ⟨.omegaZZ0, rfl⟩

theorem card_ownerFinset
    (s : DepthTwoCriticalShape) :
    (ownerFinset s).card =
      match s with
      | .twoMixedThreeZZ => 5
      | .oneMixedSixZZ => 7 := by
  cases s <;> decide

theorem card_mixedOwnersFinset
    (s : DepthTwoCriticalShape) :
    (mixedOwnersFinset s).card =
      match s with
      | .twoMixedThreeZZ => 2
      | .oneMixedSixZZ => 1 := by
  cases s <;> decide

theorem card_zzOwnersFinset
    (s : DepthTwoCriticalShape) :
    (zzOwnersFinset s).card =
      match s with
      | .twoMixedThreeZZ => 3
      | .oneMixedSixZZ => 6 := by
  cases s <;> decide

theorem weightedOwnerEquation (s : DepthTwoCriticalShape) :
    3 * (mixedOwnersFinset s).card + (zzOwnersFinset s).card = 9 := by
  cases s <;> decide

end DepthTwoCriticalShape

/-- A literal anchor occurrence whose transporter is recorded as a same-owner
mixed leg followed by a same-owner ZZ leg.  For mixed-only owners the ZZ leg is
later required to be the identity. -/
structure FactoredLiteralAnchorOccurrence
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (qRoot : SourceOrbitQuotient (n := n) G)
    (pin : LocalFactor (n := n) G qRoot) where
  row : BoolSeq n
  mixedTransporter : Equiv.Perm (Fin n)
  mixedTransporter_mem : mixedTransporter ∈ H
  zzTransporter : Equiv.Perm (Fin n)
  zzTransporter_mem : zzTransporter ∈ H
  source_to_canonical :
    row.rightAct (mixedTransporter * zzTransporter) =
      sourceOrbitRepresentative (n := n) G qRoot
  target_to_pin :
    (t row).rightAct (mixedTransporter * zzTransporter) = pin.target

namespace FactoredLiteralAnchorOccurrence

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {H : Subgroup (Equiv.Perm (Fin n))}
variable {qRoot : SourceOrbitQuotient (n := n) G}
variable {pin : LocalFactor (n := n) G qRoot}

def transporter
    (occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pin) :
    Equiv.Perm (Fin n) :=
  occ.mixedTransporter * occ.zzTransporter

theorem transporter_mem
    (occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pin) :
    occ.transporter ∈ H :=
  H.mul_mem occ.mixedTransporter_mem occ.zzTransporter_mem

def toLiteralAnchorOccurrence
    (occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pin) :
    LiteralAnchorOccurrence (n := n) t H qRoot pin where
  row := occ.row
  transporter := occ.transporter
  transporter_mem := occ.transporter_mem
  source_to_canonical := by simpa [transporter] using occ.source_to_canonical
  target_to_pin := by simpa [transporter] using occ.target_to_pin

end FactoredLiteralAnchorOccurrence

theorem rightAct_uInv_mul_v_of_rightAct_eq
    {base mid terminal : BoolSeq n}
    {u v : Equiv.Perm (Fin n)}
    (hMid : base.rightAct u = mid)
    (hTerminal : base.rightAct v = terminal) :
    mid.rightAct (u⁻¹ * v) = terminal := by
  have hCancel : (base.rightAct u).rightAct u⁻¹ = base := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  calc
    mid.rightAct (u⁻¹ * v)
        = (base.rightAct u).rightAct (u⁻¹ * v) := by simpa [hMid]
    _ = ((base.rightAct u).rightAct u⁻¹).rightAct v := by
          simpa [BoolSeq.rightAct_mul]
    _ = base.rightAct v := by simpa [hCancel]
    _ = terminal := hTerminal

/-- Canonical same-owner mixed provenance for one literal anchor occurrence.
The owner literal is fixed at the witness `q2` representative, while a forward
same-owner transporter records movement from the canonical root representative
to that owner row.  The concrete occurrence mixed leg is the reverse
transporter. -/
structure SameOwnerMixedLegCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (qRoot : SourceOrbitQuotient (n := n) G)
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (pinData : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pinData.pinned) where
  row_eq_q2Representative :
    occ.row =
      sourceOrbitRepresentative (n := n) G
        (OrientedAnchoredBoundaryPinData.q2 (n := n) (w := w))
  forwardMixedTransporter : Equiv.Perm (Fin n)
  forwardMixedTransporter_mem : forwardMixedTransporter ∈ H
  rootRepresentative_rightAct_forwardMixedTransporter :
    (sourceOrbitRepresentative (n := n) G qRoot).rightAct
      forwardMixedTransporter = occ.row
  mixedTransporter_eq_forwardMixedTransporter_inv :
    occ.mixedTransporter = forwardMixedTransporter⁻¹

namespace SameOwnerMixedLegCertificate

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {H : Subgroup (Equiv.Perm (Fin n))}
variable {qRoot : SourceOrbitQuotient (n := n) G}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}
variable {pinData : OrientedAnchoredBoundaryPinData (n := n) t w qRoot}
variable {occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pinData.pinned}

theorem row_rightAct_mixedTransporter_eq_rootRepresentative
    (cert :
      SameOwnerMixedLegCertificate (n := n) t H qRoot w pinData occ) :
    occ.row.rightAct occ.mixedTransporter =
      sourceOrbitRepresentative (n := n) G qRoot := by
  have hCompose :
      occ.row.rightAct (cert.forwardMixedTransporter⁻¹ * 1) =
        sourceOrbitRepresentative (n := n) G qRoot := by
    simpa using
      rightAct_uInv_mul_v_of_rightAct_eq
        (n := n)
        (base := sourceOrbitRepresentative (n := n) G qRoot)
        (mid := occ.row)
        (terminal := sourceOrbitRepresentative (n := n) G qRoot)
        (u := cert.forwardMixedTransporter)
        (v := (1 : Equiv.Perm (Fin n)))
        cert.rootRepresentative_rightAct_forwardMixedTransporter
        (by simp)
  calc
    occ.row.rightAct occ.mixedTransporter
        = occ.row.rightAct cert.forwardMixedTransporter⁻¹ := by
            simpa [cert.mixedTransporter_eq_forwardMixedTransporter_inv]
    _ = occ.row.rightAct (cert.forwardMixedTransporter⁻¹ * 1) := by simp
    _ = sourceOrbitRepresentative (n := n) G qRoot := hCompose

theorem transporter_eq_forwardMixedTransporter_inv_mul_zz
    (cert :
      SameOwnerMixedLegCertificate (n := n) t H qRoot w pinData occ) :
    occ.transporter = cert.forwardMixedTransporter⁻¹ * occ.zzTransporter := by
  simpa [FactoredLiteralAnchorOccurrence.transporter,
    cert.mixedTransporter_eq_forwardMixedTransporter_inv]

end SameOwnerMixedLegCertificate

/-- Same-owner ZZ provenance for one ZZ-bearing literal anchor occurrence.
This explicitly ties the owner’s mixed component to the main witness/pin data,
and ties the ZZ leg to the concrete `zzWitness` transporter. -/
structure SameOwnerZZLegCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (qRoot : SourceOrbitQuotient (n := n) G)
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (pinData : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (comp : ZZMixedCompanionData (n := n) G t H)
    (occ : FactoredLiteralAnchorOccurrence (n := n) t H qRoot pinData.pinned)
    (mixedCert :
      SameOwnerMixedLegCertificate (n := n) t H qRoot w pinData occ) where
  mixedCompanion_witness_eq : comp.mixedCompanion.witness = w
  mixedCompanion_root_eq_qRoot : comp.mixedCompanion.root = qRoot
  mixedCompanion_boundaryPinCertificate_heq :
    HEq comp.mixedCompanion.boundaryPinCertificate
      pinData.toBoundaryPinCertificate
  mixedCompanion_pinned_heq : HEq comp.mixedCompanion.pinned pinData.pinned
  zzTransporter_eq_zzWitnessSigma : occ.zzTransporter = comp.zzWitness.sigma

/-- Honest packet-local certificate for the depth-two critical `(2,3)` / `(1,6)`
shapes.  The structure records only literal owner-local data and does not claim
that R1155's classification theorem itself has been Lean-proved. -/
structure DepthTwoCriticalPacketData
    (shape : DepthTwoCriticalShape)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  qRoot : SourceOrbitQuotient (n := n) G
  layerPinEquiv : DepthTwoCriticalLayer ≃ LocalFactor (n := n) G qRoot
  layerA_target :
    (layerPinEquiv .A).target =
      sourceOrbitRepresentative (n := n) G qRoot
  layerAc_target :
    (layerPinEquiv .Ac).target =
      (sourceOrbitRepresentative (n := n) G qRoot).complement
  layerOmega_target :
    (layerPinEquiv .Omega).target = BoolSeq.one
  H : DepthTwoCriticalShape.Owner shape → Subgroup (Equiv.Perm (Fin n))
  witness :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      VariableZeroPatchMergeWitness (n := n) G (H o)
  ownerPinData :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      OrientedAnchoredBoundaryPinData (n := n) t (witness o) qRoot
  ownerPinned_eq_layer :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      (ownerPinData o).pinned =
        layerPinEquiv (DepthTwoCriticalShape.layer shape o)
  ownerLiteral :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      FactoredLiteralAnchorOccurrence (n := n) t (H o) qRoot
        ((ownerPinData o).pinned)
  ownerMixedLeg :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      SameOwnerMixedLegCertificate (n := n) t (H o) qRoot
        (witness o) (ownerPinData o) (ownerLiteral o)
  mixedOnly_zzLeg_eq_one :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      DepthTwoCriticalShape.kind shape o = .mixedOnly →
        (ownerLiteral o).zzTransporter = 1
  zzCompanion :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      DepthTwoCriticalShape.kind shape o = .zzBearing →
        ZZMixedCompanionData (n := n) G t (H o)
  zzOwnerLeg :
    ∀ o : DepthTwoCriticalShape.Owner shape,
      ∀ ho : DepthTwoCriticalShape.kind shape o = .zzBearing,
        SameOwnerZZLegCertificate (n := n) t (H o) qRoot
          (witness o) (ownerPinData o) (zzCompanion o ho)
          (ownerLiteral o) (ownerMixedLeg o)
  D : VariableZeroPatchData (n := n) G t
  DRootChoiceEqA :
    D.zeroOrbitLocalFactor qRoot
      ((ownerPinData (DepthTwoCriticalShape.aOwner shape)).rootRepresentativeZero) =
        layerPinEquiv .A
  layer_assignment_surjective :
    Function.Surjective (DepthTwoCriticalShape.layer shape)

namespace DepthTwoCriticalPacketData

variable {shape : DepthTwoCriticalShape}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

abbrev layerPin
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    DepthTwoCriticalLayer → LocalFactor (n := n) G d.qRoot :=
  d.layerPinEquiv

abbrev aOwner
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    DepthTwoCriticalShape.Owner shape :=
  DepthTwoCriticalShape.aOwner shape

abbrev ownerLayer
    (_d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    DepthTwoCriticalLayer :=
  DepthTwoCriticalShape.layer shape o

abbrev ownerKind
    (_d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    DepthTwoCriticalOwnerKind :=
  DepthTwoCriticalShape.kind shape o

abbrev ownerQ2
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    SourceOrbitQuotient (n := n) G :=
  OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.witness o)

abbrev ownerForwardMixedTransporter
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    Equiv.Perm (Fin n) :=
  (d.ownerMixedLeg o).forwardMixedTransporter

def ownerLiteralOccurrence
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    LiteralAnchorOccurrence (n := n) t (d.H o) d.qRoot
      ((d.ownerPinData o).pinned) :=
  (d.ownerLiteral o).toLiteralAnchorOccurrence

theorem ownerLiteral_row_eq_q2Representative
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (d.ownerLiteral o).row =
      sourceOrbitRepresentative (n := n) G (d.ownerQ2 o) :=
  (d.ownerMixedLeg o).row_eq_q2Representative

theorem ownerLiteral_row_orbit_eq_q2
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) = d.ownerQ2 o := by
  rw [d.ownerLiteral_row_eq_q2Representative o]
  simp [ownerQ2]

theorem ownerForwardMixedTransporter_mem
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    d.ownerForwardMixedTransporter o ∈ d.H o :=
  (d.ownerMixedLeg o).forwardMixedTransporter_mem

theorem ownerLiteral_mixedTransporter_eq_ownerForwardMixedTransporter_inv
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (d.ownerLiteral o).mixedTransporter = (d.ownerForwardMixedTransporter o)⁻¹ :=
  (d.ownerMixedLeg o).mixedTransporter_eq_forwardMixedTransporter_inv

theorem ownerLiteral_transporter_eq_ownerForwardMixedTransporter_inv_mul_zz
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (d.ownerLiteral o).transporter =
      (d.ownerForwardMixedTransporter o)⁻¹ * (d.ownerLiteral o).zzTransporter :=
  (d.ownerMixedLeg o).transporter_eq_forwardMixedTransporter_inv_mul_zz

theorem mixedOnly_ownerLiteral_zzTransporter_eq_one
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .mixedOnly) :
    (d.ownerLiteral o).zzTransporter = 1 :=
  d.mixedOnly_zzLeg_eq_one o ho

theorem zzOwner_mixedCompanion_witness_eq
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .zzBearing) :
    (d.zzCompanion o ho).mixedCompanion.witness = d.witness o :=
  (d.zzOwnerLeg o ho).mixedCompanion_witness_eq

theorem zzOwner_mixedCompanion_root_eq_qRoot
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .zzBearing) :
    (d.zzCompanion o ho).mixedCompanion.root = d.qRoot :=
  (d.zzOwnerLeg o ho).mixedCompanion_root_eq_qRoot

theorem zzOwner_mixedCompanion_boundaryPinCertificate_heq
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .zzBearing) :
    HEq (d.zzCompanion o ho).mixedCompanion.boundaryPinCertificate
      (d.ownerPinData o).toBoundaryPinCertificate :=
  (d.zzOwnerLeg o ho).mixedCompanion_boundaryPinCertificate_heq

theorem zzOwner_mixedCompanion_pinned_heq
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .zzBearing) :
    HEq (d.zzCompanion o ho).mixedCompanion.pinned
      (d.ownerPinData o).pinned :=
  (d.zzOwnerLeg o ho).mixedCompanion_pinned_heq

theorem zzOwner_ownerLiteral_zzTransporter_eq_zzWitnessSigma
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    (ho : d.ownerKind o = .zzBearing) :
    (d.ownerLiteral o).zzTransporter = (d.zzCompanion o ho).zzWitness.sigma :=
  (d.zzOwnerLeg o ho).zzTransporter_eq_zzWitnessSigma

theorem layerPin_injective
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Function.Injective d.layerPin :=
  d.layerPinEquiv.injective

theorem layerPin_surjective
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Function.Surjective d.layerPin :=
  d.layerPinEquiv.surjective

theorem layerPin_ne_of_ne
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {l₁ l₂ : DepthTwoCriticalLayer}
    (h : l₁ ≠ l₂) :
    d.layerPin l₁ ≠ d.layerPin l₂ := by
  intro hEq
  exact h (d.layerPin_injective hEq)

theorem rootLocalFactor_card_eq_three
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Fintype.card (LocalFactor (n := n) G d.qRoot) = 3 := by
  calc
    Fintype.card (LocalFactor (n := n) G d.qRoot) =
        Fintype.card DepthTwoCriticalLayer := Fintype.card_congr d.layerPinEquiv.symm
    _ = 3 := by decide

theorem rootRepresentative_ne_zero
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.zero := by
  simpa [d.layerA_target] using (d.layerPin .A).nonzero

theorem rootRepresentative_ne_one
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.one := by
  intro hRootOne
  have hPinEq : d.layerPin .A = d.layerPin .Omega := by
    apply LocalFactor.ext
    calc
      (d.layerPin .A).target
          = sourceOrbitRepresentative (n := n) G d.qRoot := d.layerA_target
      _ = BoolSeq.one := hRootOne
      _ = (d.layerPin .Omega).target := d.layerOmega_target.symm
  exact (show DepthTwoCriticalLayer.A ≠ DepthTwoCriticalLayer.Omega by decide)
    (d.layerPin_injective hPinEq)

theorem ownerPin_target_eq_root_of_ownerLayer_eq_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A) :
    (d.ownerPinData o).pinned.target =
      sourceOrbitRepresentative (n := n) G d.qRoot := by
  have hTarget :
      (d.ownerPinData o).pinned.target =
        (d.layerPin (d.ownerLayer o)).target :=
    congrArg LocalFactor.target (d.ownerPinned_eq_layer o)
  calc
    (d.ownerPinData o).pinned.target
        = (d.layerPin (d.ownerLayer o)).target := hTarget
    _ = (d.layerPin .A).target := by simpa [ho]
    _ = sourceOrbitRepresentative (n := n) G d.qRoot := d.layerA_target

theorem ownerPin_target_ne_root_of_ownerLayer_ne_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o ≠ .A) :
    (d.ownerPinData o).pinned.target ≠
      sourceOrbitRepresentative (n := n) G d.qRoot := by
  intro hEq
  have hPinEq : d.layerPin (d.ownerLayer o) = d.layerPin .A := by
    apply LocalFactor.ext
    calc
      (d.layerPin (d.ownerLayer o)).target
          = (d.ownerPinData o).pinned.target := by
              symm
              exact congrArg LocalFactor.target (d.ownerPinned_eq_layer o)
      _ = sourceOrbitRepresentative (n := n) G d.qRoot := hEq
      _ = (d.layerPin .A).target := d.layerA_target.symm
  exact ho (d.layerPin_injective hPinEq)

theorem selectedOwner_layer_eq_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    d.ownerLayer d.aOwner = .A :=
  DepthTwoCriticalShape.layer_aOwner shape

theorem eq_aOwner_of_ownerLayer_eq_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A) :
    o = d.aOwner :=
  DepthTwoCriticalShape.eq_aOwner_of_layer_eq_A shape o ho

theorem ownerLiteral_target_ne_zero
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    t (d.ownerLiteral o).row ≠ BoolSeq.zero := by
  intro hZero
  have hPinZero : (d.ownerPinData o).pinned.target = BoolSeq.zero := by
    calc
      (d.ownerPinData o).pinned.target
          = (t (d.ownerLiteral o).row).rightAct ((d.ownerLiteral o).transporter) := by
              symm
              exact (d.ownerLiteralOccurrence o).target_to_pin
      _ = BoolSeq.zero := by simpa [FactoredLiteralAnchorOccurrence.transporter, hZero]
  exact (d.ownerPinData o).pinned.nonzero hPinZero

theorem target_ne_zero_of_sameOrbit_as_ownerLiteral_row
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) :
    t x ≠ BoolSeq.zero := by
  intro hxZero
  have hRepZeroX :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero :=
    (d.D.representativeZeroIff x).2 hxZero
  have hRepZeroLiteral :
      t (sourceOrbitRepresentative (n := n) G
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero := by
    simpa [hx] using hRepZeroX
  exact d.ownerLiteral_target_ne_zero o
    ((d.D.representativeZeroIff (d.ownerLiteral o).row).1 hRepZeroLiteral)

def selectedOrbit
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    SourceOrbitQuotient (n := n) G :=
  d.ownerQ2 d.aOwner

def selectedOrbitPred
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    SourceOrbitQuotient (n := n) G → Prop :=
  fun q => q = d.selectedOrbit

theorem selectedOrbitPred_of_ownerLayer_eq_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A) :
    d.selectedOrbitPred (d.ownerQ2 o) := by
  have hEq : o = d.aOwner := d.eq_aOwner_of_ownerLayer_eq_A ho
  subst hEq
  simp [selectedOrbitPred, selectedOrbit]

theorem ownerQ2_ne_aOwner_of_ownerLayer_ne_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o ≠ .A) :
    d.ownerQ2 o ≠ d.ownerQ2 d.aOwner := by
  intro hQ2
  have hRowEq :
      (d.ownerLiteral o).row = (d.ownerLiteral d.aOwner).row := by
    calc
      (d.ownerLiteral o).row
          = sourceOrbitRepresentative (n := n) G (d.ownerQ2 o) :=
            d.ownerLiteral_row_eq_q2Representative o
      _ = sourceOrbitRepresentative (n := n) G (d.ownerQ2 d.aOwner) := by simpa [hQ2]
      _ = (d.ownerLiteral d.aOwner).row :=
            (d.ownerLiteral_row_eq_q2Representative d.aOwner).symm
  have hRowNe :
      (d.ownerLiteral d.aOwner).row ≠ (d.ownerLiteral o).row :=
    LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      (d.ownerLiteralOccurrence d.aOwner) (d.ownerLiteralOccurrence o)
      (d.ownerPin_target_eq_root_of_ownerLayer_eq_A d.selectedOwner_layer_eq_A)
      (d.ownerPin_target_ne_root_of_ownerLayer_ne_A ho)
  exact hRowNe hRowEq.symm

theorem selectedOrbitPred_not_of_ownerLayer_ne_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o ≠ .A) :
    ¬ d.selectedOrbitPred (d.ownerQ2 o) := by
  intro hSel
  exact d.ownerQ2_ne_aOwner_of_ownerLayer_ne_A ho
    (by simpa [selectedOrbitPred, selectedOrbit] using hSel)

theorem selectedOrbitPred_iff_ownerLayer_eq_A
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    d.selectedOrbitPred (d.ownerQ2 o) ↔ d.ownerLayer o = .A := by
  constructor
  · intro hSel
    by_cases ho : d.ownerLayer o = .A
    · exact ho
    · exact False.elim (d.selectedOrbitPred_not_of_ownerLayer_ne_A ho hSel)
  · intro ho
    exact d.selectedOrbitPred_of_ownerLayer_eq_A ho

theorem selectedOrbitPred_hits_all_A_layer_owners
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A) :
    d.selectedOrbitPred (d.ownerQ2 o) :=
  d.selectedOrbitPred_of_ownerLayer_eq_A ho

theorem selectedOrbitPred_hits_ownerLiteral_row_orbit
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A) :
    d.selectedOrbitPred
      (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G) := by
  rw [d.ownerLiteral_row_orbit_eq_q2 o]
  exact d.selectedOrbitPred_of_ownerLayer_eq_A ho

theorem selectedOrbitPred_of_sameOrbit_as_A_ownerLiteral_row
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) :
    d.selectedOrbitPred (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
  rw [hx]
  exact d.selectedOrbitPred_hits_ownerLiteral_row_orbit ho

noncomputable def compiledMap
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    BoolSeq n → BoolSeq n := by
  classical
  exact commonRootAnchorComplementEscapeMap (n := n) d.D d.selectedOrbitPred

theorem compiledMap_apply_complement_of_sameOrbit_as_A_ownerLiteral_row
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {o : DepthTwoCriticalShape.Owner shape}
    (ho : d.ownerLayer o = .A)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦(d.ownerLiteral o).row⟧ : SourceOrbitQuotient (n := n) G)) :
    d.compiledMap x = (t x).complement := by
  classical
  have hxNe : t x ≠ BoolSeq.zero :=
    d.target_ne_zero_of_sameOrbit_as_ownerLiteral_row o hx
  have hSel :
      d.selectedOrbitPred (⟦x⟧ : SourceOrbitQuotient (n := n) G) :=
    d.selectedOrbitPred_of_sameOrbit_as_A_ownerLiteral_row ho hx
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
      (n := n) d.D d.selectedOrbitPred hxNe hSel

def layerFullSupport
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (l : DepthTwoCriticalLayer) :
    Set (BoolSeq n) :=
  {r | ∃ o : DepthTwoCriticalShape.Owner shape,
      d.ownerLayer o = l ∧
        r ∈ literalAnchorSupport (n := n) t (d.H o) d.qRoot
          ((d.ownerPinData o).pinned)}

abbrev fullSupportA
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Set (BoolSeq n) :=
  d.layerFullSupport .A

abbrev fullSupportAc
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Set (BoolSeq n) :=
  d.layerFullSupport .Ac

abbrev fullSupportOmega
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Set (BoolSeq n) :=
  d.layerFullSupport .Omega

noncomputable def layerSelectedSupport
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (l : DepthTwoCriticalLayer) :
    Finset (BoolSeq n) := by
  classical
  exact
    ((Finset.univ : Finset (DepthTwoCriticalShape.Owner shape)).filter
      fun o => d.ownerLayer o = l).image fun o => (d.ownerLiteral o).row

noncomputable def selectedSupportA
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Finset (BoolSeq n) :=
  d.layerSelectedSupport .A

noncomputable def selectedSupportAc
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Finset (BoolSeq n) :=
  d.layerSelectedSupport .Ac

noncomputable def selectedSupportOmega
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Finset (BoolSeq n) :=
  d.layerSelectedSupport .Omega

theorem mem_layerSelectedSupport_iff
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (l : DepthTwoCriticalLayer)
    {r : BoolSeq n} :
    r ∈ d.layerSelectedSupport l ↔
      ∃ o : DepthTwoCriticalShape.Owner shape,
        d.ownerLayer o = l ∧ (d.ownerLiteral o).row = r := by
  classical
  unfold layerSelectedSupport
  simp

theorem layerSelectedSupport_subset_layerFullSupport
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (l : DepthTwoCriticalLayer) :
    ↑(d.layerSelectedSupport l) ⊆ d.layerFullSupport l := by
  intro r hr
  rcases (d.mem_layerSelectedSupport_iff l).1 hr with ⟨o, ho, horow⟩
  refine ⟨o, ho, ?_⟩
  refine ⟨d.ownerLiteralOccurrence o, ?_⟩
  simpa [horow]

theorem layerSelectedSupport_hits_owner
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (d.ownerLiteral o).row ∈ d.layerSelectedSupport (d.ownerLayer o) := by
  classical
  exact (d.mem_layerSelectedSupport_iff (d.ownerLayer o)).2 ⟨o, rfl, rfl⟩

theorem ownerLiteral_row_mem_layerFullSupport
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    (d.ownerLiteral o).row ∈ d.layerFullSupport (d.ownerLayer o) := by
  refine ⟨o, rfl, ?_⟩
  refine ⟨d.ownerLiteralOccurrence o, ?_⟩
  rfl

theorem ownerLiteral_row_ne_of_layerA_vs_nonA
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {oA o : DepthTwoCriticalShape.Owner shape}
    (hA : d.ownerLayer oA = .A)
    (hNonA : d.ownerLayer o ≠ .A) :
    (d.ownerLiteral oA).row ≠ (d.ownerLiteral o).row := by
  exact
    LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      (d.ownerLiteralOccurrence oA) (d.ownerLiteralOccurrence o)
      (d.ownerPin_target_eq_root_of_ownerLayer_eq_A hA)
      (d.ownerPin_target_ne_root_of_ownerLayer_ne_A hNonA)

theorem fullSupportA_disjoint_fullSupportAc
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Disjoint d.fullSupportA d.fullSupportAc := by
  refine Set.disjoint_left.2 ?_
  intro r hrA hrAc
  rcases hrA with ⟨oA, hLayerA, hrA⟩
  rcases hrAc with ⟨oAc, hLayerAc, hrAc⟩
  rcases hrA with ⟨occA, hOccA⟩
  rcases hrAc with ⟨occAc, hOccAc⟩
  have hRow : occA.row = occAc.row := hOccA.trans hOccAc.symm
  exact
    (LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      occA occAc
      (d.ownerPin_target_eq_root_of_ownerLayer_eq_A hLayerA)
      (d.ownerPin_target_ne_root_of_ownerLayer_ne_A (by simpa [hLayerAc])))
      hRow

theorem fullSupportA_disjoint_fullSupportOmega
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Disjoint d.fullSupportA d.fullSupportOmega := by
  refine Set.disjoint_left.2 ?_
  intro r hrA hrOmega
  rcases hrA with ⟨oA, hLayerA, hrA⟩
  rcases hrOmega with ⟨oOmega, hLayerOmega, hrOmega⟩
  rcases hrA with ⟨occA, hOccA⟩
  rcases hrOmega with ⟨occOmega, hOccOmega⟩
  have hRow : occA.row = occOmega.row := hOccA.trans hOccOmega.symm
  exact
    (LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
      (n := n) (G := G) (t := t)
      occA occOmega
      (d.ownerPin_target_eq_root_of_ownerLayer_eq_A hLayerA)
      (d.ownerPin_target_ne_root_of_ownerLayer_ne_A (by simpa [hLayerOmega])))
      hRow

theorem selectedSupportA_disjoint_selectedSupportAc
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Disjoint d.selectedSupportA d.selectedSupportAc := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro r hrA hrAc
  rcases (d.mem_layerSelectedSupport_iff .A).1 hrA with ⟨oA, hLayerA, hRowA⟩
  rcases (d.mem_layerSelectedSupport_iff .Ac).1 hrAc with ⟨oAc, hLayerAc, hRowAc⟩
  exact d.ownerLiteral_row_ne_of_layerA_vs_nonA hLayerA
    (by simpa [hLayerAc]) (hRowA.trans hRowAc.symm)

theorem selectedSupportA_disjoint_selectedSupportOmega
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Disjoint d.selectedSupportA d.selectedSupportOmega := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro r hrA hrOmega
  rcases (d.mem_layerSelectedSupport_iff .A).1 hrA with ⟨oA, hLayerA, hRowA⟩
  rcases (d.mem_layerSelectedSupport_iff .Omega).1 hrOmega with ⟨oOmega, hLayerOmega, hRowOmega⟩
  exact d.ownerLiteral_row_ne_of_layerA_vs_nonA hLayerA
    (by simpa [hLayerOmega]) (hRowA.trans hRowOmega.symm)

theorem selectedOrbit_rep_ne_one
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    ∀ q : SourceOrbitQuotient (n := n) G,
      d.selectedOrbitPred q →
        t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one := by
  intro q hq
  subst hq
  let o := d.aOwner
  have hPinANeOne :
      (d.ownerPinData o).pinned.target ≠ BoolSeq.one := by
    rw [d.ownerPin_target_eq_root_of_ownerLayer_eq_A d.selectedOwner_layer_eq_A]
    exact d.rootRepresentative_ne_one
  have hTransportNeOne :
      mergeTransportAlongWitness (n := n) (d.witness o)
        ((d.ownerPinData o).pinned.target) ≠ BoolSeq.one :=
    mergeTransportAlongWitness_ne_one (n := n) (w := d.witness o) hPinANeOne
  intro hOne
  apply hTransportNeOne
  calc
    mergeTransportAlongWitness (n := n) (d.witness o)
        ((d.ownerPinData o).pinned.target) =
          t (sourceOrbitRepresentative (n := n) G d.selectedOrbit) :=
        (d.ownerPinData o).orientedTargetEquation.symm
    _ = BoolSeq.one := hOne

theorem compiledMap_isGMap
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    IsGMap G d.compiledMap := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_isGMap
      (n := n) d.D d.selectedOrbitPred

theorem compiledMap_ne_zero
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (x : BoolSeq n) :
    d.compiledMap x ≠ BoolSeq.zero := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_ne_zero
      (n := n) d.D d.selectedOrbitPred d.selectedOrbit_rep_ne_one x

noncomputable def compiledNowhereZeroGMap
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    NowhereZeroGMap G where
  toFun := d.compiledMap
  isGMap := d.compiledMap_isGMap
  nowhereZero := d.compiledMap_ne_zero

private theorem rootChoice_eq_layerPinA_for_owner
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
      d.layerPin .A := by
  have hZeroEq :
      (d.ownerPinData o).rootRepresentativeZero =
        (d.ownerPinData d.aOwner).rootRepresentativeZero :=
    Subsingleton.elim _ _
  cases hZeroEq
  exact d.DRootChoiceEqA

theorem not_isGMap_owner
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (o : DepthTwoCriticalShape.Owner shape) :
    ¬ IsGMap (d.H o) d.compiledMap := by
  classical
  by_cases hoA : d.ownerLayer o = .A
  · have hRootPinned :
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
          (d.ownerPinData o).pinned := by
      calc
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero)
            = d.layerPin .A := d.rootChoice_eq_layerPinA_for_owner o
        _ = d.layerPin (d.ownerLayer o) := by simpa [hoA]
        _ = (d.ownerPinData o).pinned := (d.ownerPinned_eq_layer o).symm
    have hQ2Sel : d.selectedOrbitPred (d.ownerQ2 o) :=
      d.selectedOrbitPred_of_ownerLayer_eq_A hoA
    simpa [compiledMap] using
      (d.ownerPinData o).not_isGMap_of_rootChoice_eq_pinned_of_q2_selected
        (D := d.D) (selected := d.selectedOrbitPred) hRootPinned hQ2Sel
  · intro hMap
    have hQ2NotSel : ¬ d.selectedOrbitPred (d.ownerQ2 o) :=
      d.selectedOrbitPred_not_of_ownerLayer_ne_A hoA
    have hRootPinned :
        d.D.zeroOrbitLocalFactor d.qRoot ((d.ownerPinData o).rootRepresentativeZero) =
          (d.ownerPinData o).pinned :=
      (d.ownerPinData o).rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
        (D := d.D) (selected := d.selectedOrbitPred)
        (by simpa [compiledMap] using hMap)
        hQ2NotSel
    have hRootPinned' :
        d.D.zeroOrbitLocalFactor d.qRoot
            ((d.ownerPinData d.aOwner).rootRepresentativeZero) =
          (d.ownerPinData o).pinned := by
      have hZeroEq :
          (d.ownerPinData o).rootRepresentativeZero =
            (d.ownerPinData d.aOwner).rootRepresentativeZero :=
        Subsingleton.elim _ _
      simpa [hZeroEq] using hRootPinned
    have hPinEq : d.layerPin .A = d.layerPin (d.ownerLayer o) := by
      calc
        d.layerPin .A
            = d.D.zeroOrbitLocalFactor d.qRoot
                ((d.ownerPinData d.aOwner).rootRepresentativeZero) := d.DRootChoiceEqA.symm
        _ = (d.ownerPinData o).pinned := hRootPinned'
        _ = d.layerPin (d.ownerLayer o) := d.ownerPinned_eq_layer o
    exact hoA (d.layerPin_injective hPinEq).symm

noncomputable def ownerSubgroupsFinset
    (d : DepthTwoCriticalPacketData (n := n) shape G t) :
    Finset (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  exact (Finset.univ : Finset (DepthTwoCriticalShape.Owner shape)).image d.H

theorem not_isGMap_of_mem_ownerSubgroupsFinset
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hK : K ∈ d.ownerSubgroupsFinset) :
    ¬ IsGMap K d.compiledMap := by
  classical
  rcases Finset.mem_image.mp hK with ⟨o, -, rfl⟩
  exact d.not_isGMap_owner o

/-- Packet-external source-merge firewall.  This certificate speaks only about
minimal proper overgroups that are not already among the packet owners. -/
structure ExternalSourceMergeFailureCertificate
    (d : DepthTwoCriticalPacketData (n := n) shape G t) : Prop where
  fails_external :
    ∀ K : Subgroup (Equiv.Perm (Fin n)),
      IsMinimalProperOvergroup G K →
      SourceOrbitMerge G K →
      K ∉ d.ownerSubgroupsFinset →
      ¬ IsGMap K d.compiledMap

theorem conditional_not_isGMap_of_minimalProperOvergroup
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d)
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hMin : IsMinimalProperOvergroup G K) :
    ¬ IsGMap K d.compiledMap := by
  classical
  intro hKMap
  by_cases hMerge : SourceOrbitMerge G K
  · by_cases hPacket : K ∈ d.ownerSubgroupsFinset
    · exact d.not_isGMap_of_mem_ownerSubgroupsFinset hPacket hKMap
    · exact hexternal.fails_external K hMin hMerge hPacket hKMap
  · have htK : IsGMap K t :=
      isGMap_of_commonRootAnchorComplementEscape_isGMap_of_noSourceOrbitMerge
        (n := n) hMin.1.le d.D d.selectedOrbitPred hMerge
          (by simpa [compiledMap] using hKMap)
    have hKleG : K ≤ G := by
      have hKleSym : K ≤ Sym t := IsGMap.le_Sym htK
      simpa [hSym] using hKleSym
    exact hMin.1.not_ge hKleG

theorem conditional_not_mem_minimalProperOvergroupEventUnion
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    d.compiledNowhereZeroGMap ∉ minimalProperOvergroupEventUnion (n := n) G := by
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨K, hMin, hEvent⟩
  have hKMap : IsGMap K d.compiledMap := by
    simpa [compiledNowhereZeroGMap, compiledMap] using hEvent
  exact d.conditional_not_isGMap_of_minimalProperOvergroup hSym hexternal hMin hKMap

theorem conditional_Sym_compiledMap_eq
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    Sym d.compiledNowhereZeroGMap.toFun = G := by
  exact
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n) (G := G) (t := d.compiledNowhereZeroGMap)).1
      (d.conditional_not_mem_minimalProperOvergroupEventUnion hSym hexternal)

theorem conditional_fpfRepresentable
    [NeZero n]
    (d : DepthTwoCriticalPacketData (n := n) shape G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  exact ⟨d.compiledNowhereZeroGMap, d.conditional_Sym_compiledMap_eq hSym hexternal⟩

end DepthTwoCriticalPacketData

end PermGroupBoolean.Q2fpf
