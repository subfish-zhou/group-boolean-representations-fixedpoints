import Mathlib.Data.Set.Basic
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ThreeMixedCriticalClassification
import PermGroupBoolean.Q2fpf.ZZMixedCompanion

open Set
open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- A concrete literal-anchor occurrence for a fixed common zero-root coordinate
`qRoot` and one target pin at that root.  The transporter is owner-local: no
claim about belonging to `G` is made. -/
structure LiteralAnchorOccurrence
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (qRoot : SourceOrbitQuotient (n := n) G)
    (pin : LocalFactor (n := n) G qRoot) where
  row : BoolSeq n
  transporter : Equiv.Perm (Fin n)
  transporter_mem : transporter ∈ H
  source_to_canonical :
    row.rightAct transporter = sourceOrbitRepresentative (n := n) G qRoot
  target_to_pin :
    (t row).rightAct transporter = pin.target

namespace LiteralAnchorOccurrence

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {H₁ H₂ : Subgroup (Equiv.Perm (Fin n))}
variable {qRoot : SourceOrbitQuotient (n := n) G}
variable {pin₁ pin₂ : LocalFactor (n := n) G qRoot}

def transporterDifference
    (occ₁ : LiteralAnchorOccurrence (n := n) t H₁ qRoot pin₁)
    (occ₂ : LiteralAnchorOccurrence (n := n) t H₂ qRoot pin₂) :
    Equiv.Perm (Fin n) :=
  occ₁.transporter⁻¹ * occ₂.transporter

/-- Same literal source row across two owners implies a transporter difference
that fixes the canonical source representative and sends one pin target to the
other pin target. -/
theorem transporterDifference_fixes_source_and_moves_pin
    (occ₁ : LiteralAnchorOccurrence (n := n) t H₁ qRoot pin₁)
    (occ₂ : LiteralAnchorOccurrence (n := n) t H₂ qRoot pin₂)
    (hrow : occ₁.row = occ₂.row) :
    let δ := transporterDifference occ₁ occ₂
    (sourceOrbitRepresentative (n := n) G qRoot).rightAct δ =
        sourceOrbitRepresentative (n := n) G qRoot ∧
      pin₁.target.rightAct δ = pin₂.target := by
  refine ⟨?_, ?_⟩
  · calc
      (sourceOrbitRepresentative (n := n) G qRoot).rightAct
            (transporterDifference occ₁ occ₂)
          =
            ((occ₁.row.rightAct occ₁.transporter).rightAct
              (transporterDifference occ₁ occ₂)) := by
                simp [occ₁.source_to_canonical]
      _ = occ₁.row.rightAct occ₂.transporter := by
            simp [transporterDifference, ← BoolSeq.rightAct_mul]
      _ = occ₂.row.rightAct occ₂.transporter := by
            simpa [hrow]
      _ = sourceOrbitRepresentative (n := n) G qRoot := occ₂.source_to_canonical
  · calc
      pin₁.target.rightAct (transporterDifference occ₁ occ₂)
          =
            (((t occ₁.row).rightAct occ₁.transporter).rightAct
              (transporterDifference occ₁ occ₂)) := by
                simp [occ₁.target_to_pin]
      _ = (t occ₁.row).rightAct occ₂.transporter := by
            simp [transporterDifference, ← BoolSeq.rightAct_mul]
      _ = (t occ₂.row).rightAct occ₂.transporter := by
            simpa [hrow]
      _ = pin₂.target := occ₂.target_to_pin

/-- Core canonical-source disjointness: an `A`-pin occurrence and a distinct
pin occurrence cannot use the same literal anchor row. -/
theorem row_ne_of_canonical_pin_vs_distinct_pin
    (occCanonical : LiteralAnchorOccurrence (n := n) t H₁ qRoot pin₁)
    (occOther : LiteralAnchorOccurrence (n := n) t H₂ qRoot pin₂)
    (hPinCanonical :
      pin₁.target = sourceOrbitRepresentative (n := n) G qRoot)
    (hPinOtherNe :
      pin₂.target ≠ sourceOrbitRepresentative (n := n) G qRoot) :
    occCanonical.row ≠ occOther.row := by
  intro hrow
  obtain ⟨hFix, hMove⟩ :=
    transporterDifference_fixes_source_and_moves_pin
      (n := n) (G := G) (t := t) occCanonical occOther hrow
  have hPinEq :
      pin₂.target = sourceOrbitRepresentative (n := n) G qRoot := by
    calc
      pin₂.target = pin₁.target.rightAct
          (transporterDifference occCanonical occOther) := hMove.symm
      _ = (sourceOrbitRepresentative (n := n) G qRoot).rightAct
          (transporterDifference occCanonical occOther) := by
            simpa [hPinCanonical]
      _ = sourceOrbitRepresentative (n := n) G qRoot := hFix
  exact hPinOtherNe hPinEq

/-- Endpoint/complement branch: `Aᶜ` and `Ω` cannot share one literal anchor
row when `A` is nonzero. -/
theorem row_ne_of_complement_pin_vs_one_pin
    (occComp : LiteralAnchorOccurrence (n := n) t H₁ qRoot pin₁)
    (occOne : LiteralAnchorOccurrence (n := n) t H₂ qRoot pin₂)
    (hCompPin :
      pin₁.target =
        (sourceOrbitRepresentative (n := n) G qRoot).complement)
    (hOnePin : pin₂.target = BoolSeq.one)
    (hRootNeZero :
      sourceOrbitRepresentative (n := n) G qRoot ≠ BoolSeq.zero) :
    occComp.row ≠ occOne.row := by
  intro hrow
  obtain ⟨_, hMove⟩ :=
    transporterDifference_fixes_source_and_moves_pin
      (n := n) (G := G) (t := t) occComp occOne hrow
  have hCompRightActOne :
      ((sourceOrbitRepresentative (n := n) G qRoot).complement).rightAct
          (transporterDifference occComp occOne) = BoolSeq.one := by
    calc
      ((sourceOrbitRepresentative (n := n) G qRoot).complement).rightAct
            (transporterDifference occComp occOne)
          =
            pin₁.target.rightAct (transporterDifference occComp occOne) := by
              simpa [hCompPin]
      _ = pin₂.target := hMove
      _ = BoolSeq.one := hOnePin
  have hCompEqOne :
      (sourceOrbitRepresentative (n := n) G qRoot).complement = BoolSeq.one :=
    (rightAct_eq_one_iff
      ((sourceOrbitRepresentative (n := n) G qRoot).complement)
      (transporterDifference occComp occOne)).1 hCompRightActOne
  have hRootZero :
      sourceOrbitRepresentative (n := n) G qRoot = BoolSeq.zero := by
    have hComp := congrArg BoolSeq.complement hCompEqOne
    simpa using hComp
  exact hRootNeZero hRootZero

end LiteralAnchorOccurrence

/-- Full literal-anchor support predicate for one root pin value. -/
def literalAnchorSupport
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (qRoot : SourceOrbitQuotient (n := n) G)
    (pin : LocalFactor (n := n) G qRoot) :
    Set (BoolSeq n) :=
  { r | ∃ occ : LiteralAnchorOccurrence (n := n) t H qRoot pin, occ.row = r }

/-- Cover-to-classification bridge for three mixed actual owners:
trace cover plus slab containment is routed through the existing three-slab
classification on zero-orbit product coordinates. -/
theorem threeMixedCriticalFullSlabClassification_of_traceCover
    {G H₁ H₂ H₃ : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (hThree :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        3 ≤ Fintype.card (LocalFactor (n := n) G q.1))
    (d₁ : MixedCompanionData (n := n) G t H₁)
    (d₂ : MixedCompanionData (n := n) G t H₂)
    (d₃ : MixedCompanionData (n := n) G t H₃)
    (hCover :
      ((variableZeroPatchEventTrace (n := n) (G := G) t H₁ ∪
          variableZeroPatchEventTrace (n := n) (G := G) t H₂) ∪
        variableZeroPatchEventTrace (n := n) (G := G) t H₃) =
          (Set.univ : Set (VariableZeroPatchData (n := n) G t))) :
    ThreeMixedCriticalFullSlabClassification
      (F := fun q : VariableZeroPatchZeroOrbit (n := n) (G := G) t =>
        LocalFactor (n := n) G q.1)
      d₁.boundaryPinCertificate.zeroOrbit
      d₂.boundaryPinCertificate.zeroOrbit
      d₃.boundaryPinCertificate.zeroOrbit
      d₁.boundaryPinCertificate.pinned
      d₂.boundaryPinCertificate.pinned
      d₃.boundaryPinCertificate.pinned := by
  let e := variableZeroPatchDataEquivZeroOrbitFamily
    (n := n) (G := G) (t := t) ht
  have hSub₁ :
      variableZeroPatchEventTrace (n := n) (G := G) t H₁ ⊆
        variableZeroPatchSlabAt ht
          d₁.boundaryPinCertificate.zeroOrbit
          d₁.boundaryPinCertificate.pinned :=
    variableZeroPatchEventTrace_subset_slab
      (n := n) (G := G) (H := H₁) (t := t) ht d₁.boundaryPinCertificate
  have hSub₂ :
      variableZeroPatchEventTrace (n := n) (G := G) t H₂ ⊆
        variableZeroPatchSlabAt ht
          d₂.boundaryPinCertificate.zeroOrbit
          d₂.boundaryPinCertificate.pinned :=
    variableZeroPatchEventTrace_subset_slab
      (n := n) (G := G) (H := H₂) (t := t) ht d₂.boundaryPinCertificate
  have hSub₃ :
      variableZeroPatchEventTrace (n := n) (G := G) t H₃ ⊆
        variableZeroPatchSlabAt ht
          d₃.boundaryPinCertificate.zeroOrbit
          d₃.boundaryPinCertificate.pinned :=
    variableZeroPatchEventTrace_subset_slab
      (n := n) (G := G) (H := H₃) (t := t) ht d₃.boundaryPinCertificate
  have hFullCover :
      ((full_slab d₁.boundaryPinCertificate.zeroOrbit
            d₁.boundaryPinCertificate.pinned ∪
          full_slab d₂.boundaryPinCertificate.zeroOrbit
            d₂.boundaryPinCertificate.pinned) ∪
        full_slab d₃.boundaryPinCertificate.zeroOrbit
          d₃.boundaryPinCertificate.pinned) =
          (Set.univ : Set ((q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
            LocalFactor (n := n) G q.1)) := by
    apply Set.eq_of_subset_of_subset
    · simp
    · intro x hx
      let D : VariableZeroPatchData (n := n) G t := e.symm x
      have hD :
          D ∈ ((variableZeroPatchEventTrace (n := n) (G := G) t H₁ ∪
              variableZeroPatchEventTrace (n := n) (G := G) t H₂) ∪
            variableZeroPatchEventTrace (n := n) (G := G) t H₃) := by
        have : D ∈ (Set.univ : Set (VariableZeroPatchData (n := n) G t)) := by simp
        exact hCover.symm ▸ this
      rcases hD with h12 | h3
      · rcases h12 with h1 | h2
        · have hSlab : D ∈ variableZeroPatchSlabAt ht
              d₁.boundaryPinCertificate.zeroOrbit
              d₁.boundaryPinCertificate.pinned := hSub₁ h1
          have hxq :
              x d₁.boundaryPinCertificate.zeroOrbit =
                d₁.boundaryPinCertificate.pinned := by
            have hEval :
                e D d₁.boundaryPinCertificate.zeroOrbit =
                  d₁.boundaryPinCertificate.pinned := by
              simpa [variableZeroPatchSlabAt] using hSlab
            simpa [D] using hEval
          exact Or.inl (Or.inl (mem_full_slab.2 hxq))
        · have hSlab : D ∈ variableZeroPatchSlabAt ht
              d₂.boundaryPinCertificate.zeroOrbit
              d₂.boundaryPinCertificate.pinned := hSub₂ h2
          have hxq :
              x d₂.boundaryPinCertificate.zeroOrbit =
                d₂.boundaryPinCertificate.pinned := by
            have hEval :
                e D d₂.boundaryPinCertificate.zeroOrbit =
                  d₂.boundaryPinCertificate.pinned := by
              simpa [variableZeroPatchSlabAt] using hSlab
            simpa [D] using hEval
          exact Or.inl (Or.inr (mem_full_slab.2 hxq))
      · have hSlab : D ∈ variableZeroPatchSlabAt ht
            d₃.boundaryPinCertificate.zeroOrbit
            d₃.boundaryPinCertificate.pinned := hSub₃ h3
        have hxq :
            x d₃.boundaryPinCertificate.zeroOrbit =
              d₃.boundaryPinCertificate.pinned := by
          have hEval :
              e D d₃.boundaryPinCertificate.zeroOrbit =
                d₃.boundaryPinCertificate.pinned := by
            simpa [variableZeroPatchSlabAt] using hSlab
          simpa [D] using hEval
        exact Or.inr (mem_full_slab.2 hxq)
  exact three_full_slabs_cover_classification
    (F := fun q : VariableZeroPatchZeroOrbit (n := n) (G := G) t =>
      LocalFactor (n := n) G q.1)
    hThree hFullCover

/-- Packet-local data for the three mixed-only actual owners in the canonical
`{A, Aᶜ, Ω}` root normalization.  This is intentionally local: no external
owner closure is assumed here. -/
structure ThreeMixedActualPacketData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  qRoot : SourceOrbitQuotient (n := n) G
  H_A : Subgroup (Equiv.Perm (Fin n))
  H_Ac : Subgroup (Equiv.Perm (Fin n))
  H_One : Subgroup (Equiv.Perm (Fin n))
  wA : VariableZeroPatchMergeWitness (n := n) G H_A
  wAc : VariableZeroPatchMergeWitness (n := n) G H_Ac
  wOne : VariableZeroPatchMergeWitness (n := n) G H_One
  ownerA :
    OrientedAnchoredBoundaryPinData (n := n) t wA qRoot
  ownerAc :
    OrientedAnchoredBoundaryPinData (n := n) t wAc qRoot
  ownerOne :
    OrientedAnchoredBoundaryPinData (n := n) t wOne qRoot
  literalA :
    LiteralAnchorOccurrence (n := n) t H_A qRoot ownerA.pinned
  literalAc :
    LiteralAnchorOccurrence (n := n) t H_Ac qRoot ownerAc.pinned
  literalOne :
    LiteralAnchorOccurrence (n := n) t H_One qRoot ownerOne.pinned
  literalA_row_orbit_eq_q2A :
    (⟦literalA.row⟧ : SourceOrbitQuotient (n := n) G) =
      OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wA)
  literalAc_row_orbit_eq_q2Ac :
    (⟦literalAc.row⟧ : SourceOrbitQuotient (n := n) G) =
      OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wAc)
  literalOne_row_orbit_eq_q2One :
    (⟦literalOne.row⟧ : SourceOrbitQuotient (n := n) G) =
      OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wOne)
  pinA_target :
    ownerA.pinned.target = sourceOrbitRepresentative (n := n) G qRoot
  pinAc_target :
    ownerAc.pinned.target = (sourceOrbitRepresentative (n := n) G qRoot).complement
  pinOne_target :
    ownerOne.pinned.target = BoolSeq.one
  q2Ac_ne_q2A :
    OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wAc) ≠
      OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wA)
  q2One_ne_q2A :
    OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wOne) ≠
      OrientedAnchoredBoundaryPinData.q2 (n := n) (w := wA)
  D : VariableZeroPatchData (n := n) G t
  DRootChoiceEqA :
    D.zeroOrbitLocalFactor qRoot ownerA.rootRepresentativeZero = ownerA.pinned

namespace ThreeMixedActualPacketData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

def selectedOrbit
    (d : ThreeMixedActualPacketData (n := n) G t) :
    SourceOrbitQuotient (n := n) G :=
  OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.wA)

def selectedOrbitPred
    (d : ThreeMixedActualPacketData (n := n) G t) :
    SourceOrbitQuotient (n := n) G → Prop :=
  fun q => q = d.selectedOrbit

noncomputable def compiledMap
    (d : ThreeMixedActualPacketData (n := n) G t) :
    BoolSeq n → BoolSeq n := by
  classical
  exact commonRootAnchorComplementEscapeMap (n := n) d.D d.selectedOrbitPred

theorem selectedOrbitPred_hits_literalA_row_orbit
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.selectedOrbitPred
      (⟦d.literalA.row⟧ : SourceOrbitQuotient (n := n) G) := by
  simpa [selectedOrbitPred, selectedOrbit] using d.literalA_row_orbit_eq_q2A

theorem selectedOrbitPred_of_sameOrbit_as_literalA_row
    (d : ThreeMixedActualPacketData (n := n) G t)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦d.literalA.row⟧ : SourceOrbitQuotient (n := n) G)) :
    d.selectedOrbitPred (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
  rw [hx]
  exact d.selectedOrbitPred_hits_literalA_row_orbit

theorem rootRepresentative_ne_zero
    (d : ThreeMixedActualPacketData (n := n) G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.zero := by
  simpa [d.ownerA.root_eq_q1] using d.wA.sourceOrbitRepresentative_q1_ne_zero

theorem rootRepresentative_ne_one
    (d : ThreeMixedActualPacketData (n := n) G t) :
    sourceOrbitRepresentative (n := n) G d.qRoot ≠ BoolSeq.one := by
  simpa [d.ownerA.root_eq_q1] using d.wA.sourceOrbitRepresentative_q1_ne_one

theorem pinAc_target_ne_root
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.ownerAc.pinned.target ≠ sourceOrbitRepresentative (n := n) G d.qRoot := by
  intro hEq
  have hCompSelf :
      (sourceOrbitRepresentative (n := n) G d.qRoot).complement =
        sourceOrbitRepresentative (n := n) G d.qRoot := by
    calc
      (sourceOrbitRepresentative (n := n) G d.qRoot).complement =
          d.ownerAc.pinned.target := by simpa [d.pinAc_target]
      _ = sourceOrbitRepresentative (n := n) G d.qRoot := hEq
  exact (complement_ne_self (n := n)
    (sourceOrbitRepresentative (n := n) G d.qRoot)) hCompSelf

theorem pinOne_target_ne_root
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.ownerOne.pinned.target ≠ sourceOrbitRepresentative (n := n) G d.qRoot := by
  intro hEq
  exact d.rootRepresentative_ne_one (by simpa [d.pinOne_target] using hEq.symm)

theorem literalA_target_ne_zero
    (d : ThreeMixedActualPacketData (n := n) G t) :
    t d.literalA.row ≠ BoolSeq.zero := by
  intro hZero
  have hPinZero : d.ownerA.pinned.target = BoolSeq.zero := by
    calc
      d.ownerA.pinned.target = (t d.literalA.row).rightAct d.literalA.transporter := by
        symm
        exact d.literalA.target_to_pin
      _ = BoolSeq.zero := by simpa [hZero]
  exact d.rootRepresentative_ne_zero (by simpa [d.pinA_target] using hPinZero)

theorem target_ne_zero_of_sameOrbit_as_literalA_row
    (d : ThreeMixedActualPacketData (n := n) G t)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦d.literalA.row⟧ : SourceOrbitQuotient (n := n) G)) :
    t x ≠ BoolSeq.zero := by
  intro hxZero
  have hRepZeroX :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero :=
    (d.D.representativeZeroIff x).2 hxZero
  have hRepZeroA :
      t (sourceOrbitRepresentative (n := n) G
        (⟦d.literalA.row⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero := by
    simpa [hx] using hRepZeroX
  exact d.literalA_target_ne_zero
    ((d.D.representativeZeroIff d.literalA.row).1 hRepZeroA)

theorem compiledMap_apply_complement_of_sameOrbit_as_literalA_row
    (d : ThreeMixedActualPacketData (n := n) G t)
    {x : BoolSeq n}
    (hx :
      (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦d.literalA.row⟧ : SourceOrbitQuotient (n := n) G)) :
    d.compiledMap x = (t x).complement := by
  classical
  have hxNe : t x ≠ BoolSeq.zero :=
    d.target_ne_zero_of_sameOrbit_as_literalA_row hx
  have hSel : d.selectedOrbitPred (⟦x⟧ : SourceOrbitQuotient (n := n) G) :=
    d.selectedOrbitPred_of_sameOrbit_as_literalA_row hx
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
      (n := n) d.D d.selectedOrbitPred hxNe hSel

theorem compiledMap_literalA_row_eq_complement
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.compiledMap d.literalA.row = (t d.literalA.row).complement :=
  d.compiledMap_apply_complement_of_sameOrbit_as_literalA_row rfl

def fullSupportA
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) :=
  literalAnchorSupport (n := n) t d.H_A d.qRoot d.ownerA.pinned

def fullSupportAc
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) :=
  literalAnchorSupport (n := n) t d.H_Ac d.qRoot d.ownerAc.pinned

def fullSupportOne
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) :=
  literalAnchorSupport (n := n) t d.H_One d.qRoot d.ownerOne.pinned

def selectedSupportA
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) := {r | r = d.literalA.row}

def selectedSupportAc
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) := {r | r = d.literalAc.row}

def selectedSupportOne
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Set (BoolSeq n) := {r | r = d.literalOne.row}

theorem selectedSupportA_subset_literalAnchorSupport
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.selectedSupportA ⊆ d.fullSupportA := by
  intro r hr
  refine ⟨d.literalA, ?_⟩
  simpa [selectedSupportA] using hr.symm

theorem selectedSupportAc_subset_literalAnchorSupport
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.selectedSupportAc ⊆ d.fullSupportAc := by
  intro r hr
  refine ⟨d.literalAc, ?_⟩
  simpa [selectedSupportAc] using hr.symm

theorem selectedSupportOne_subset_literalAnchorSupport
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.selectedSupportOne ⊆ d.fullSupportOne := by
  intro r hr
  refine ⟨d.literalOne, ?_⟩
  simpa [selectedSupportOne] using hr.symm

theorem row_ne_A_Ac
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.literalA.row ≠ d.literalAc.row := by
  exact LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
    (n := n) (G := G) (t := t)
    d.literalA d.literalAc d.pinA_target d.pinAc_target_ne_root

theorem row_ne_A_One
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.literalA.row ≠ d.literalOne.row := by
  exact LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
    (n := n) (G := G) (t := t)
    d.literalA d.literalOne d.pinA_target d.pinOne_target_ne_root

theorem row_ne_Ac_One
    (d : ThreeMixedActualPacketData (n := n) G t) :
    d.literalAc.row ≠ d.literalOne.row := by
  exact LiteralAnchorOccurrence.row_ne_of_complement_pin_vs_one_pin
    (n := n) (G := G) (t := t)
    d.literalAc d.literalOne d.pinAc_target d.pinOne_target
    d.rootRepresentative_ne_zero

theorem fullSupports_pairwiseDisjoint
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Disjoint d.fullSupportA d.fullSupportAc ∧
      Disjoint d.fullSupportA d.fullSupportOne ∧
      Disjoint d.fullSupportAc d.fullSupportOne := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    intro r hrA hrAc
    rcases hrA with ⟨occA, hA⟩
    rcases hrAc with ⟨occAc, hAc⟩
    have hRow : occA.row = occAc.row := hA.trans hAc.symm
    exact
      (LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
        (n := n) (G := G) (t := t) occA occAc d.pinA_target d.pinAc_target_ne_root) hRow
  · refine Set.disjoint_left.2 ?_
    intro r hrA hrOne
    rcases hrA with ⟨occA, hA⟩
    rcases hrOne with ⟨occOne, hOne⟩
    have hRow : occA.row = occOne.row := hA.trans hOne.symm
    exact
      (LiteralAnchorOccurrence.row_ne_of_canonical_pin_vs_distinct_pin
        (n := n) (G := G) (t := t) occA occOne d.pinA_target d.pinOne_target_ne_root) hRow
  · refine Set.disjoint_left.2 ?_
    intro r hrAc hrOne
    rcases hrAc with ⟨occAc, hAc⟩
    rcases hrOne with ⟨occOne, hOne⟩
    have hRow : occAc.row = occOne.row := hAc.trans hOne.symm
    exact
      (LiteralAnchorOccurrence.row_ne_of_complement_pin_vs_one_pin
        (n := n) (G := G) (t := t) occAc occOne d.pinAc_target d.pinOne_target
        d.rootRepresentative_ne_zero) hRow

theorem selectedSupports_pairwiseDisjoint
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    Disjoint d.selectedSupportA d.selectedSupportAc ∧
      Disjoint d.selectedSupportA d.selectedSupportOne ∧
      Disjoint d.selectedSupportAc d.selectedSupportOne := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    intro r hrA hrAc
    exact d.row_ne_A_Ac (hrA.symm.trans hrAc)
  · refine Set.disjoint_left.2 ?_
    intro r hrA hrOne
    exact d.row_ne_A_One (hrA.symm.trans hrOne)
  · refine Set.disjoint_left.2 ?_
    intro r hrAc hrOne
    exact d.row_ne_Ac_One (hrAc.symm.trans hrOne)

theorem selectedOrbit_rep_ne_one
    (d : ThreeMixedActualPacketData (n := n) G t) :
    ∀ q : SourceOrbitQuotient (n := n) G,
      d.selectedOrbitPred q →
        t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one := by
  intro q hq
  subst hq
  have hPinANeOne : d.ownerA.pinned.target ≠ BoolSeq.one := by
    rw [d.pinA_target]
    exact d.rootRepresentative_ne_one
  have hTransportNeOne :
      mergeTransportAlongWitness (n := n) d.wA d.ownerA.pinned.target ≠ BoolSeq.one :=
    mergeTransportAlongWitness_ne_one (n := n) (w := d.wA) hPinANeOne
  intro hOne
  apply hTransportNeOne
  calc
    mergeTransportAlongWitness (n := n) d.wA d.ownerA.pinned.target =
        t (sourceOrbitRepresentative (n := n) G d.selectedOrbit) :=
      d.ownerA.orientedTargetEquation.symm
    _ = BoolSeq.one := hOne

theorem compiledMap_isGMap
    (d : ThreeMixedActualPacketData (n := n) G t) :
    IsGMap G d.compiledMap := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_isGMap
      (n := n) d.D d.selectedOrbitPred

theorem compiledMap_ne_zero
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t)
    (x : BoolSeq n) :
    d.compiledMap x ≠ BoolSeq.zero := by
  classical
  simpa [compiledMap] using
    commonRootAnchorComplementEscapeMap_ne_zero
      (n := n) d.D d.selectedOrbitPred d.selectedOrbit_rep_ne_one x

noncomputable def compiledNowhereZeroGMap
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    NowhereZeroGMap G where
  toFun := d.compiledMap
  isGMap := d.compiledMap_isGMap
  nowhereZero := d.compiledMap_ne_zero

theorem not_isGMap_ownerA
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    ¬ IsGMap d.H_A d.compiledMap := by
  classical
  have hQ2Sel : d.selectedOrbitPred
      (OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.wA)) := by
    simp [selectedOrbitPred, selectedOrbit]
  simpa [compiledMap] using
    d.ownerA.not_isGMap_of_rootChoice_eq_pinned_of_q2_selected
      (D := d.D) (selected := d.selectedOrbitPred)
      d.DRootChoiceEqA
      (by simpa using hQ2Sel)

theorem not_isGMap_ownerAc
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    ¬ IsGMap d.H_Ac d.compiledMap := by
  classical
  intro hAcMap
  have hQ2NotSel :
      ¬ d.selectedOrbitPred (OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.wAc)) := by
    intro hSel
    exact d.q2Ac_ne_q2A (by simpa [selectedOrbitPred, selectedOrbit] using hSel)
  have hRootPinnedAc :
      d.D.zeroOrbitLocalFactor d.qRoot d.ownerAc.rootRepresentativeZero =
        d.ownerAc.pinned :=
    d.ownerAc.rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
      (D := d.D) (selected := d.selectedOrbitPred)
      (by simpa [compiledMap] using hAcMap)
      (by simpa using hQ2NotSel)
  have hZeroProofEq :
      d.ownerAc.rootRepresentativeZero = d.ownerA.rootRepresentativeZero :=
    Subsingleton.elim _ _
  have hRootPinnedAc' :
      d.D.zeroOrbitLocalFactor d.qRoot d.ownerA.rootRepresentativeZero =
        d.ownerAc.pinned := by
    simpa [hZeroProofEq] using hRootPinnedAc
  have hPinEq : d.ownerA.pinned = d.ownerAc.pinned := by
    calc
      d.ownerA.pinned =
          d.D.zeroOrbitLocalFactor d.qRoot d.ownerA.rootRepresentativeZero := by
            symm
            exact d.DRootChoiceEqA
      _ = d.ownerAc.pinned := hRootPinnedAc'
  have hTargetEq :
      d.ownerA.pinned.target = d.ownerAc.pinned.target :=
    congrArg LocalFactor.target hPinEq
  have hCompSelf :
      sourceOrbitRepresentative (n := n) G d.qRoot =
        (sourceOrbitRepresentative (n := n) G d.qRoot).complement := by
    simpa [d.pinA_target, d.pinAc_target] using hTargetEq
  exact (complement_ne_self (n := n)
    (sourceOrbitRepresentative (n := n) G d.qRoot)) hCompSelf.symm

theorem not_isGMap_ownerOne
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t) :
    ¬ IsGMap d.H_One d.compiledMap := by
  classical
  intro hOneMap
  have hQ2NotSel :
      ¬ d.selectedOrbitPred (OrientedAnchoredBoundaryPinData.q2 (n := n) (w := d.wOne)) := by
    intro hSel
    exact d.q2One_ne_q2A (by simpa [selectedOrbitPred, selectedOrbit] using hSel)
  have hRootPinnedOne :
      d.D.zeroOrbitLocalFactor d.qRoot d.ownerOne.rootRepresentativeZero =
        d.ownerOne.pinned :=
    d.ownerOne.rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
      (D := d.D) (selected := d.selectedOrbitPred)
      (by simpa [compiledMap] using hOneMap)
      (by simpa using hQ2NotSel)
  have hZeroProofEq :
      d.ownerOne.rootRepresentativeZero = d.ownerA.rootRepresentativeZero :=
    Subsingleton.elim _ _
  have hRootPinnedOne' :
      d.D.zeroOrbitLocalFactor d.qRoot d.ownerA.rootRepresentativeZero =
        d.ownerOne.pinned := by
    simpa [hZeroProofEq] using hRootPinnedOne
  have hPinEq : d.ownerA.pinned = d.ownerOne.pinned := by
    calc
      d.ownerA.pinned =
          d.D.zeroOrbitLocalFactor d.qRoot d.ownerA.rootRepresentativeZero := by
            symm
            exact d.DRootChoiceEqA
      _ = d.ownerOne.pinned := hRootPinnedOne'
  have hTargetEq :
      d.ownerA.pinned.target = d.ownerOne.pinned.target :=
    congrArg LocalFactor.target hPinEq
  have hRootIsOne :
      sourceOrbitRepresentative (n := n) G d.qRoot = BoolSeq.one := by
    simpa [d.pinA_target, d.pinOne_target] using hTargetEq
  exact d.rootRepresentative_ne_one hRootIsOne

/-- External source-merge firewall for the global endpoint:
packet-external merging minimal overgroups must be ruled out on the final map. -/
structure ExternalSourceMergeFailureCertificate
    (d : ThreeMixedActualPacketData (n := n) G t) : Prop where
  fails_external :
    ∀ K : Subgroup (Equiv.Perm (Fin n)),
      IsMinimalProperOvergroup G K →
      SourceOrbitMerge G K →
      K ≠ d.H_A →
      K ≠ d.H_Ac →
      K ≠ d.H_One →
      ¬ IsGMap K d.compiledMap

theorem conditional_not_isGMap_of_minimalProperOvergroup
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d)
    {K : Subgroup (Equiv.Perm (Fin n))}
    (hMin : IsMinimalProperOvergroup G K) :
    ¬ IsGMap K d.compiledMap := by
  classical
  intro hKMap
  by_cases hMerge : SourceOrbitMerge G K
  · by_cases hKA : K = d.H_A
    · subst hKA
      exact d.not_isGMap_ownerA hKMap
    · by_cases hKAc : K = d.H_Ac
      · subst hKAc
        exact d.not_isGMap_ownerAc hKMap
      · by_cases hKOne : K = d.H_One
        · subst hKOne
          exact d.not_isGMap_ownerOne hKMap
        · exact hexternal.fails_external K hMin hMerge hKA hKAc hKOne hKMap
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
    (d : ThreeMixedActualPacketData (n := n) G t)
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
    (d : ThreeMixedActualPacketData (n := n) G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    Sym d.compiledNowhereZeroGMap.toFun = G := by
  exact
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n) (G := G) (t := d.compiledNowhereZeroGMap)).1
      (d.conditional_not_mem_minimalProperOvergroupEventUnion hSym hexternal)

theorem conditional_fpfRepresentable
    [NeZero n]
    (d : ThreeMixedActualPacketData (n := n) G t)
    (hSym : Sym t = G)
    (hexternal : ExternalSourceMergeFailureCertificate d) :
    FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  exact ⟨d.compiledNowhereZeroGMap, d.conditional_Sym_compiledMap_eq hSym hexternal⟩

end ThreeMixedActualPacketData

end PermGroupBoolean.Q2fpf
