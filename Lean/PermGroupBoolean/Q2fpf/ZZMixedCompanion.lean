import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.ZeroTypeMergeGlobalRouter
import PermGroupBoolean.Q2fpf.SymFailureOccurrence
import PermGroupBoolean.Q2fpf.MapClosureOvergroupPunctureLoss

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

variable {n : ℕ}

/-- The witness transport packaged as a permutation of the Boolean cube. -/
noncomputable def mergeTransportAlongWitnessEquiv
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    BoolSeq n ≃ BoolSeq n :=
  Equiv.ofBijective
    (mergeTransportAlongWitness (n := n) w)
    (Finite.injective_iff_bijective.mp
      (mergeTransportAlongWitness_injective (n := n) w))

@[simp] theorem mergeTransportAlongWitnessEquiv_apply
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) (x : BoolSeq n) :
    mergeTransportAlongWitnessEquiv (n := n) w x =
      mergeTransportAlongWitness (n := n) w x := rfl

theorem mergeTransportAlongWitnessEquiv_bijective
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    Function.Bijective (mergeTransportAlongWitnessEquiv (n := n) w) :=
  (mergeTransportAlongWitnessEquiv (n := n) w).bijective

@[simp] theorem mergeTransportAlongWitnessEquiv_zero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    mergeTransportAlongWitnessEquiv (n := n) w BoolSeq.zero = BoolSeq.zero := by
  simp [mergeTransportAlongWitnessEquiv, mergeTransportAlongWitness]

theorem mergeTransportAlongWitnessEquiv_nonzero_iff
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) (x : BoolSeq n) :
    mergeTransportAlongWitnessEquiv (n := n) w x ≠ BoolSeq.zero ↔
      x ≠ BoolSeq.zero := by
  constructor
  · intro h hx
    apply h
    rw [hx, mergeTransportAlongWitnessEquiv_zero]
  · intro h hx
    apply h
    apply (mergeTransportAlongWitnessEquiv (n := n) w).injective
    rw [mergeTransportAlongWitnessEquiv_zero]
    exact hx

private theorem gMap_zero_of_sameGOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y)
    (hx0 : t x = BoolSeq.zero) :
    t y = BoolSeq.zero := by
  rcases hxy with ⟨σ, hσ⟩
  calc
    t y = t (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ = (t x).rightAct (σ : Equiv.Perm (Fin n)) := ht σ σ.property x
    _ = BoolSeq.zero := by simp [hx0, zero_rightAct]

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

theorem zeroZeroCorrespondence_reverse_functional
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

/-- A mixed singleton companion extracted from one actual `H`-event trace.  The
orientation remembers which witness endpoint is the zero root. -/
inductive MixedCompanionOrientation
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) : Type
  | q1ZeroQ2Nonzero
      (data :
        OrientedAnchoredBoundaryPinData
          (n := n) t w (mergeWitnessQ1 w))
  | q1NonzeroQ2Zero
      (data : Q2RootedMixedPinData (n := n) t w)

structure MixedCompanionData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  witness : VariableZeroPatchMergeWitness (n := n) G H
  root : SourceOrbitQuotient (n := n) G
  rootRepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G root) = BoolSeq.zero
  pinned : LocalFactor (n := n) G root
  boundaryPinCertificate :
    VariableZeroPatchBoundaryPinCertificate
      (n := n) (G := G) (t := t) witness
  traceRootPinned :
    ∀ ⦃D : VariableZeroPatchData (n := n) G t⦄,
      D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H →
        D.zeroOrbitLocalFactor root rootRepresentativeZero = pinned
  orientation : MixedCompanionOrientation (n := n) t witness
  orientationRoot :
    match orientation with
    | .q1ZeroQ2Nonzero _ => root = mergeWitnessQ1 witness
    | .q1NonzeroQ2Zero _ => root = mergeWitnessQ2 witness
  orientationPinned :
    match orientation with
    | .q1ZeroQ2Nonzero data =>
        cast (congrArg (LocalFactor (n := n) G) orientationRoot) pinned =
          data.pinned
    | .q1NonzeroQ2Zero data =>
        cast (congrArg (LocalFactor (n := n) G) orientationRoot) pinned =
          data.pinned

namespace SymFailureOccurrence

def toVariableZeroPatchMergeWitness
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (occ : SymFailureOccurrence G H t)
    (hMerge : ¬ SameGOrbit G occ.source occ.transportedSource) :
    VariableZeroPatchMergeWitness (n := n) G H where
  sigma := occ.σ
  sigma_mem := occ.σ_mem_overgroup
  source := occ.source
  source_merge := by
    simpa [SymFailureOccurrence.transportedSource] using hMerge

end SymFailureOccurrence

namespace MixedCompanionData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

def zeroOrbit
   (d : MixedCompanionData (n := n) G t H) :
   VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
 ⟨d.root, d.rootRepresentativeZero⟩

def toBoundaryPinData
    (d : MixedCompanionData (n := n) G t H) :
    VariableZeroPatchBoundaryPinData (n := n) G t H where
  witness := d.witness
  certificate := d.boundaryPinCertificate

def rootPinnedPatchEvent
    (d : MixedCompanionData (n := n) G t H) :
    Set (VariableZeroPatchData (n := n) G t) :=
  {D | D.zeroOrbitLocalFactor d.root d.rootRepresentativeZero = d.pinned}

theorem eventTrace_subset_rootPinnedPatchEvent
    (d : MixedCompanionData (n := n) G t H) :
    variableZeroPatchEventTrace (n := n) (G := G) t H ⊆
      d.rootPinnedPatchEvent := by
  intro D hTrace
  exact d.traceRootPinned hTrace

theorem baselineDestinationOutput_eq_transport_pinned
    (d : MixedCompanionData (n := n) G t H) :
    match d.orientation with
    | .q1ZeroQ2Nonzero _ =>
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ2 d.witness)) =
          mergeTransportAlongWitnessEquiv (n := n) d.witness d.pinned.target
    | .q1NonzeroQ2Zero _ =>
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ1 d.witness)) =
          (mergeTransportAlongWitnessEquiv (n := n) d.witness).symm
            d.pinned.target := by
  cases d with
  | mk witness root rootZero pinned certificate tracePinned orientation
      orientationRoot orientationPinned =>
      cases orientation with
      | q1ZeroQ2Nonzero data =>
          cases orientationRoot
          have hPinnedTarget : pinned.target = data.pinned.target := by
            simpa using congrArg LocalFactor.target orientationPinned
          simpa [mergeTransportAlongWitnessEquiv_apply, hPinnedTarget] using
            data.orientedTargetEquation
      | q1NonzeroQ2Zero data =>
          cases orientationRoot
          have hPinnedTarget : pinned.target = data.pinned.target := by
            simpa using congrArg LocalFactor.target orientationPinned
          apply (mergeTransportAlongWitnessEquiv (n := n) witness).injective
          simpa [hPinnedTarget] using data.rootQ2TargetEquation.symm

theorem rootLocalFactorCard_ge_three
    (d : MixedCompanionData (n := n) G t H) :
    3 ≤ Fintype.card (LocalFactor (n := n) G d.root) := by
  cases hOrient : d.orientation with
  | q1ZeroQ2Nonzero _ =>
      have hroot : d.root = mergeWitnessQ1 d.witness := by
        simpa [hOrient] using d.orientationRoot
      simpa [hroot] using
        (three_le_card_localFactor_of_nonendpoint
          (n := n) G (mergeWitnessQ1 d.witness)
          d.witness.sourceOrbitRepresentative_q1_ne_zero
          d.witness.sourceOrbitRepresentative_q1_ne_one)
  | q1NonzeroQ2Zero _ =>
      have hroot : d.root = mergeWitnessQ2 d.witness := by
        simpa [hOrient] using d.orientationRoot
      simpa [hroot] using
        (three_le_card_localFactor_of_nonendpoint
          (n := n) G (mergeWitnessQ2 d.witness)
          d.witness.sourceOrbitRepresentative_q2_ne_zero
          d.witness.sourceOrbitRepresentative_q2_ne_one)

end MixedCompanionData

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
    _ = (t occ.source).rightAct occ.σ := by simp [hSourceZero, zero_rightAct]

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
    t (occ.source.rightAct occ.σ)
        = t occ.transportedSource := by
            simp [SymFailureOccurrence.transportedSource]
    _ = variableZeroPatchNowhereZeroGMap D occ.transportedSource := hImageEq.symm
    _ = variableZeroPatchNowhereZeroGMap D (occ.source.rightAct occ.σ) := by
          simp [SymFailureOccurrence.transportedSource]
    _ = (variableZeroPatchNowhereZeroGMap D occ.source).rightAct occ.σ :=
          hEventH occ.σ occ.σ_mem_overgroup occ.source
    _ = (t occ.source).rightAct occ.σ := by rw [hSourceEq]

private theorem not_sameGOrbit_of_zero_nonzero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {x y : BoolSeq n}
    (hxZero : t x = BoolSeq.zero)
    (hyNonzero : t y ≠ BoolSeq.zero) :
    ¬ SameGOrbit G x y := by
  intro hxy
  exact hyNonzero (gMap_zero_of_sameGOrbit (n := n) ht hxy hxZero)

private abbrev ZeroOrbitFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n) :=
  (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
    LocalFactor (n := n) G q.1

private abbrev DropTwoFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (qA qB : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (hAB : qA ≠ qB) :=
  (q : {q : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t // q ≠ qA} //
      q ≠ ⟨qB, hAB.symm⟩}) →
    LocalFactor (n := n) G q.1.1

noncomputable instance dropTwoFamilyFintype
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {qA qB : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hAB : qA ≠ qB} :
    Fintype (DropTwoFamily (n := n) (G := G) t qA qB hAB) := by
  classical
  infer_instance

private def dropTwoIndex
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {qA qB : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hAB : qA ≠ qB)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (hqA : q ≠ qA)
    (hqB : q ≠ qB) :
    {q : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t // q ≠ qA} //
      q ≠ ⟨qB, hAB.symm⟩} :=
  ⟨⟨q, hqA⟩, by
    intro hEq
    exact hqB (congrArg Subtype.val hEq)⟩

private theorem card_variableZeroPatchData_eq_mul_mul_dropTwo
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (qA qB : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (hAB : qA ≠ qB) :
    Fintype.card (VariableZeroPatchData (n := n) G t) =
      Fintype.card (LocalFactor (n := n) G qA.1) *
        Fintype.card (LocalFactor (n := n) G qB.1) *
          Fintype.card (DropTwoFamily (n := n) t qA qB hAB) := by
  classical
  let restA :=
    (q : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t //
      q ≠ qA}) → LocalFactor (n := n) G q.1.1
  let qB' : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t // q ≠ qA} :=
    ⟨qB, hAB.symm⟩
  have hRest :
      Fintype.card restA =
        Fintype.card (LocalFactor (n := n) G qB.1) *
          Fintype.card (DropTwoFamily (n := n) t qA qB hAB) := by
    calc
      Fintype.card restA =
          Fintype.card
            (LocalFactor (n := n) G qB.1 ×
              DropTwoFamily (n := n) t qA qB hAB) := by
                exact Fintype.card_congr (Equiv.piSplitAt qB' _)
      _ = Fintype.card (LocalFactor (n := n) G qB.1) *
            Fintype.card (DropTwoFamily (n := n) t qA qB hAB) := by
              exact Fintype.card_prod _ _
  have hTotal :
      Fintype.card (VariableZeroPatchData (n := n) G t) =
        Fintype.card (LocalFactor (n := n) G qA.1) *
          Fintype.card restA := by
    calc
      Fintype.card (VariableZeroPatchData (n := n) G t) =
          Fintype.card (ZeroOrbitFamily (n := n) (G := G) t) := by
            exact Fintype.card_congr
              (variableZeroPatchDataEquivZeroOrbitFamily
                (n := n) (G := G) (t := t) ht)
      _ = Fintype.card (LocalFactor (n := n) G qA.1 × restA) := by
            exact Fintype.card_congr (Equiv.piSplitAt qA _)
      _ = Fintype.card (LocalFactor (n := n) G qA.1) *
            Fintype.card restA := by
              exact Fintype.card_prod _ _
  calc
    Fintype.card (VariableZeroPatchData (n := n) G t) =
        Fintype.card (LocalFactor (n := n) G qA.1) *
          Fintype.card restA := hTotal
    _ = Fintype.card (LocalFactor (n := n) G qA.1) *
          (Fintype.card (LocalFactor (n := n) G qB.1) *
            Fintype.card (DropTwoFamily (n := n) t qA qB hAB)) := by
              rw [hRest]
    _ = Fintype.card (LocalFactor (n := n) G qA.1) *
          Fintype.card (LocalFactor (n := n) G qB.1) *
            Fintype.card (DropTwoFamily (n := n) t qA qB hAB) := by
              simp [Nat.mul_assoc]

noncomputable def mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (hSym : Sym t = G)
    (hProper : G < H)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    MixedCompanionData (n := n) G t H := by
  classical
  let occ :=
    symFailureOccurrenceOfSymEqOfLt
      (n := n) (G := G) (H := H) (h := t) ht hSym hProper
  let D : VariableZeroPatchData (n := n) G t := Classical.choose hTrace
  have hDTrace : D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H :=
    Classical.choose_spec hTrace
  by_cases hSourceZero : t occ.source = BoolSeq.zero
  · have hImageNonzero : t occ.transportedSource ≠ BoolSeq.zero := by
      intro hImageZero
      exact
        not_both_zero_of_covariance_failure occ
          ⟨hSourceZero, hImageZero⟩
    have hMerge :
        ¬ SameGOrbit G occ.source occ.transportedSource :=
      not_sameGOrbit_of_zero_nonzero (n := n) ht hSourceZero hImageNonzero
    let w := occ.toVariableZeroPatchMergeWitness hMerge
    have hQ1Zero :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) =
          BoolSeq.zero :=
      (representativeZeroIff_of_isGMap (n := n) ht occ.source).2 hSourceZero
    have hQ2Nonzero :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) ≠
          BoolSeq.zero := by
      intro hQ2Zero
      exact hImageNonzero
        ((representativeZeroIff_of_isGMap
          (n := n) ht occ.transportedSource).1 hQ2Zero)
    have hConstraint :
        D ∈ variableZeroPatchMergeConstraintSet (n := n) t w :=
      variableZeroPatchEventTrace_subset_mergeConstraintSet
        (n := n) (t := t) w hDTrace
    let dMixed : MergeWitnessQ1ZeroQ2Nonzero (n := n) t w :=
      ⟨hQ1Zero, hQ2Nonzero⟩
    let pinned : LocalFactor (n := n) G (mergeWitnessQ1 w) :=
      D.zeroOrbitLocalFactor (mergeWitnessQ1 w) hQ1Zero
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
              (n := n) D hQ2Nonzero
      have hQ1Eval :
          (D.localFactorFamily (mergeWitnessQ1 w)).target = pinned.target := by
        exact congrArg LocalFactor.target
          (D.localFactorFamily_of_rep_zero hQ1Zero)
      calc
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
            (D.localFactorFamily (mergeWitnessQ2 w)).target := hQ2Eval.symm
        _ =
            mergeTransportAlongWitness (n := n) w
              ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
        _ = mergeTransportAlongWitness (n := n) w pinned.target := by
              rw [hQ1Eval]
    let o := dMixed.toOrientedAnchoredBoundaryPinData pinned hOriented
    let c := o.toBoundaryPinCertificate
    exact
      { witness := w
        root := mergeWitnessQ1 w
        rootRepresentativeZero := hQ1Zero
        pinned := pinned
        boundaryPinCertificate := c
        traceRootPinned := by
          intro D' hTrace'
          exact o.rootChoice_eq_pinned_of_mergeConstraint
            (variableZeroPatchEventTrace_subset_mergeConstraintSet
              (n := n) (t := t) w hTrace')
        orientation := .q1ZeroQ2Nonzero o
        orientationRoot := by rfl
        orientationPinned := by rfl }
  · have hImageZero : t occ.transportedSource = BoolSeq.zero := by
      by_cases hImageZero' : t occ.transportedSource = BoolSeq.zero
      · exact hImageZero'
      · exfalso
        exact
          not_both_nonzero_of_traceMember occ hDTrace
            ⟨hSourceZero, hImageZero'⟩
    have hSourceNonzero : t occ.source ≠ BoolSeq.zero := hSourceZero
    have hMerge :
        ¬ SameGOrbit G occ.source occ.transportedSource := by
      intro hSame
      have hSourceZero' :
          t occ.source = BoolSeq.zero :=
        gMap_zero_of_sameGOrbit
          (n := n) ht (sameGOrbit_symm hSame) hImageZero
      exact hSourceNonzero hSourceZero'
    let w := occ.toVariableZeroPatchMergeWitness hMerge
    have hQ1Nonzero :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) ≠
          BoolSeq.zero := by
      intro hQ1Zero
      exact hSourceNonzero
        ((representativeZeroIff_of_isGMap
          (n := n) ht occ.source).1 hQ1Zero)
    have hQ2Zero :
        t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
          BoolSeq.zero :=
      (representativeZeroIff_of_isGMap
        (n := n) ht occ.transportedSource).2 hImageZero
    have hConstraint :
        D ∈ variableZeroPatchMergeConstraintSet (n := n) t w :=
      variableZeroPatchEventTrace_subset_mergeConstraintSet
        (n := n) (t := t) w hDTrace
    let dMixed : MergeWitnessQ1NonzeroQ2Zero (n := n) t w :=
      ⟨hQ1Nonzero, hQ2Zero⟩
    let pinned : LocalFactor (n := n) G (mergeWitnessQ2 w) :=
      D.zeroOrbitLocalFactor (mergeWitnessQ2 w) hQ2Zero
    have hRootQ2 :
        pinned.target =
          mergeTransportAlongWitness (n := n) w
            (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
      have hConstraint' :
          (D.localFactorFamily (mergeWitnessQ2 w)).target =
            mergeTransportAlongWitness (n := n) w
              ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
        simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
          using hConstraint
      have hQ2Eval :
          pinned.target = (D.localFactorFamily (mergeWitnessQ2 w)).target := by
        exact congrArg LocalFactor.target
          (D.localFactorFamily_of_rep_zero hQ2Zero).symm
      have hQ1Eval :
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
              (n := n) D hQ1Nonzero
      calc
        pinned.target = (D.localFactorFamily (mergeWitnessQ2 w)).target := hQ2Eval
        _ =
            mergeTransportAlongWitness (n := n) w
              ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
        _ =
            mergeTransportAlongWitness (n := n) w
              (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
                rw [hQ1Eval]
    let o := dMixed.toQ2RootedMixedPinData pinned hRootQ2
    let c := o.toBoundaryPinCertificate
    exact
      { witness := w
        root := mergeWitnessQ2 w
        rootRepresentativeZero := hQ2Zero
        pinned := pinned
        boundaryPinCertificate := c
        traceRootPinned := by
          intro D' hTrace'
          exact o.rootChoice_eq_pinned_of_mergeConstraint
            (variableZeroPatchEventTrace_subset_mergeConstraintSet
              (n := n) (t := t) w hTrace')
        orientation := .q1NonzeroQ2Zero o
        orientationRoot := by rfl
        orientationPinned := by rfl }

structure ZZMixedCompanionData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  zzWitness : VariableZeroPatchMergeWitness (n := n) G H
  zzBothZero : MergeWitnessBothZero (n := n) t zzWitness
  mixedCompanion : MixedCompanionData (n := n) G t H

namespace ZZMixedCompanionData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

abbrev zzLeft
    (d : ZZMixedCompanionData (n := n) G t H) :
    SourceOrbitQuotient (n := n) G :=
  mergeWitnessQ1 d.zzWitness

abbrev zzRight
    (d : ZZMixedCompanionData (n := n) G t H) :
    SourceOrbitQuotient (n := n) G :=
  mergeWitnessQ2 d.zzWitness

def zzLeftZeroOrbit
    (d : ZZMixedCompanionData (n := n) G t H) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  ⟨d.zzLeft, d.zzBothZero.q1RepresentativeZero⟩

def zzRightZeroOrbit
    (d : ZZMixedCompanionData (n := n) G t H) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  ⟨d.zzRight, d.zzBothZero.q2RepresentativeZero⟩

def constraintSet
    (d : ZZMixedCompanionData (n := n) G t H) :
    Set (VariableZeroPatchData (n := n) G t) :=
  {D |
    D ∈ d.mixedCompanion.rootPinnedPatchEvent ∧
      zeroZeroCorrespondence (n := n) d.zzBothZero
        (D.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero)
        (D.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero)}

noncomputable def constraintFinset
    (d : ZZMixedCompanionData (n := n) G t H) :
    Finset (VariableZeroPatchData (n := n) G t) := by
  classical
  exact Finset.univ.filter fun D => D ∈ d.constraintSet

theorem eventTrace_subset_constraintSet
    (d : ZZMixedCompanionData (n := n) G t H) :
    variableZeroPatchEventTrace (n := n) (G := G) t H ⊆ d.constraintSet := by
  intro D hTrace
  refine ⟨d.mixedCompanion.eventTrace_subset_rootPinnedPatchEvent hTrace, ?_⟩
  exact variableZeroPatchEventTrace_subset_zeroZeroCorrespondence d.zzBothZero hTrace

theorem zzLeftLocalFactorCard_ge_three
    (d : ZZMixedCompanionData (n := n) G t H) :
    3 ≤ Fintype.card (LocalFactor (n := n) G d.zzLeft) := by
  simpa using
    (three_le_card_localFactor_of_nonendpoint
      (n := n) G d.zzLeft
      d.zzWitness.sourceOrbitRepresentative_q1_ne_zero
      d.zzWitness.sourceOrbitRepresentative_q1_ne_one)

theorem zzRightLocalFactorCard_ge_three
    (d : ZZMixedCompanionData (n := n) G t H) :
    3 ≤ Fintype.card (LocalFactor (n := n) G d.zzRight) := by
  simpa using
    (three_le_card_localFactor_of_nonendpoint
      (n := n) G d.zzRight
      d.zzWitness.sourceOrbitRepresentative_q2_ne_zero
      d.zzWitness.sourceOrbitRepresentative_q2_ne_one)

private theorem zzLeft_ne_zzRight
    (d : ZZMixedCompanionData (n := n) G t H) :
    d.zzLeft ≠ d.zzRight := by
  intro hEq
  apply d.zzWitness.source_merge
  exact Quotient.exact hEq

private theorem zzLeftZeroOrbit_ne_zzRightZeroOrbit
    (d : ZZMixedCompanionData (n := n) G t H) :
    d.zzLeftZeroOrbit ≠ d.zzRightZeroOrbit := by
  intro hEq
  exact d.zzLeft_ne_zzRight (congrArg Subtype.val hEq)

private theorem rootPinned_eq_of_root_eq_left
    (d : ZZMixedCompanionData (n := n) G t H)
    {D : VariableZeroPatchData (n := n) G t}
    {root : SourceOrbitQuotient (n := n) G}
    {hRootZero : t (sourceOrbitRepresentative (n := n) G root) = BoolSeq.zero}
    {pinned : LocalFactor (n := n) G root}
    (hPin : D.zeroOrbitLocalFactor root hRootZero = pinned)
    (hroot : root = d.zzLeft) :
    D.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero =
      Eq.ndrec pinned hroot := by
  cases hroot
  have hp : hRootZero = d.zzBothZero.q1RepresentativeZero := Subsingleton.elim _ _
  cases hp
  simpa using hPin

private theorem rootPinned_eq_of_root_eq_right
    (d : ZZMixedCompanionData (n := n) G t H)
    {D : VariableZeroPatchData (n := n) G t}
    {root : SourceOrbitQuotient (n := n) G}
    {hRootZero : t (sourceOrbitRepresentative (n := n) G root) = BoolSeq.zero}
    {pinned : LocalFactor (n := n) G root}
    (hPin : D.zeroOrbitLocalFactor root hRootZero = pinned)
    (hroot : root = d.zzRight) :
    D.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero =
      Eq.ndrec pinned hroot := by
  cases hroot
  have hp : hRootZero = d.zzBothZero.q2RepresentativeZero := Subsingleton.elim _ _
  cases hp
  simpa using hPin

private theorem card_constraintFinset_le_dropTwo_of_root_eq_left
    (ht : IsGMap G t)
    (d : ZZMixedCompanionData (n := n) G t H)
    (hRoot : d.mixedCompanion.root = d.zzLeft) :
    (d.constraintFinset).card ≤
      Fintype.card
        (DropTwoFamily (n := n) t
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) := by
  classical
  let E :=
    variableZeroPatchDataEquivZeroOrbitFamily
      (n := n) (G := G) (t := t) ht
  let pLeft : LocalFactor (n := n) G d.zzLeft :=
    Eq.ndrec d.mixedCompanion.pinned hRoot
  let emb :
      {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} ↪
        DropTwoFamily (n := n) t
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit :=
    { toFun := fun D q => E D.1 q.1.1
      inj' := by
        intro D₁ D₂ h
        apply Subtype.ext
        apply E.injective
        funext q
        by_cases hqL : q = d.zzLeftZeroOrbit
        · subst hqL
          have hPin₁root :
              D₁.1.zeroOrbitLocalFactor
                  d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                d.mixedCompanion.pinned := by
            simpa [MixedCompanionData.rootPinnedPatchEvent] using D₁.2.1
          have hPin₁ : E D₁.1 d.zzLeftZeroOrbit = pLeft := by
            change D₁.1.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero = pLeft
            simpa [pLeft] using
              rootPinned_eq_of_root_eq_left (n := n) (G := G) (H := H) (t := t) d
                hPin₁root hRoot
          have hPin₂root :
              D₂.1.zeroOrbitLocalFactor
                  d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                d.mixedCompanion.pinned := by
            simpa [MixedCompanionData.rootPinnedPatchEvent] using D₂.2.1
          have hPin₂ : E D₂.1 d.zzLeftZeroOrbit = pLeft := by
            change D₂.1.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero = pLeft
            simpa [pLeft] using
              rootPinned_eq_of_root_eq_left (n := n) (G := G) (H := H) (t := t) d
                hPin₂root hRoot
          exact hPin₁.trans hPin₂.symm
        · by_cases hqR : q = d.zzRightZeroOrbit
          · subst hqR
            have hPin₁root :
                D₁.1.zeroOrbitLocalFactor
                    d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                  d.mixedCompanion.pinned := by
              simpa [MixedCompanionData.rootPinnedPatchEvent] using D₁.2.1
            have hPin₁ : E D₁.1 d.zzLeftZeroOrbit = pLeft := by
              change D₁.1.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero = pLeft
              simpa [pLeft] using
                rootPinned_eq_of_root_eq_left (n := n) (G := G) (H := H) (t := t) d
                  hPin₁root hRoot
            have hPin₂root :
                D₂.1.zeroOrbitLocalFactor
                    d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                  d.mixedCompanion.pinned := by
              simpa [MixedCompanionData.rootPinnedPatchEvent] using D₂.2.1
            have hPin₂ : E D₂.1 d.zzLeftZeroOrbit = pLeft := by
              change D₂.1.zeroOrbitLocalFactor d.zzLeft d.zzBothZero.q1RepresentativeZero = pLeft
              simpa [pLeft] using
                rootPinned_eq_of_root_eq_left (n := n) (G := G) (H := H) (t := t) d
                  hPin₂root hRoot
            have hLeftEq :
                E D₁.1 d.zzLeftZeroOrbit = E D₂.1 d.zzLeftZeroOrbit :=
              hPin₁.trans hPin₂.symm
            have hRel₁ :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₁.1 d.zzLeftZeroOrbit)
                  (E D₁.1 d.zzRightZeroOrbit) := D₁.2.2
            have hRel₂ :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₂.1 d.zzLeftZeroOrbit)
                  (E D₂.1 d.zzRightZeroOrbit) := D₂.2.2
            have hRel₂' :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₁.1 d.zzLeftZeroOrbit)
                  (E D₂.1 d.zzRightZeroOrbit) := by
              rw [zeroZeroCorrespondence_iff] at hRel₂ ⊢
              simpa [hLeftEq] using hRel₂
            exact zeroZeroCorrespondence_functional
              (n := n) d.zzBothZero
              (E D₁.1 d.zzLeftZeroOrbit) hRel₁ hRel₂'
          · exact congrFun h
              (dropTwoIndex
                (G := G) (t := t)
                d.zzLeftZeroOrbit_ne_zzRightZeroOrbit q hqL hqR) }
  calc
    (d.constraintFinset).card =
        Fintype.card {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} := by
          symm
          exact Fintype.card_of_subtype (d.constraintFinset)
            (fun D => by simp [constraintFinset])
    _ ≤
        Fintype.card
          (DropTwoFamily (n := n) t
            d.zzLeftZeroOrbit d.zzRightZeroOrbit
            d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) :=
      Fintype.card_le_of_embedding emb

private theorem card_constraintFinset_le_dropTwo_of_root_eq_right
    (ht : IsGMap G t)
    (d : ZZMixedCompanionData (n := n) G t H)
    (hRoot : d.mixedCompanion.root = d.zzRight) :
    (d.constraintFinset).card ≤
      Fintype.card
        (DropTwoFamily (n := n) t
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) := by
  classical
  let E :=
    variableZeroPatchDataEquivZeroOrbitFamily
      (n := n) (G := G) (t := t) ht
  let pRight : LocalFactor (n := n) G d.zzRight :=
    Eq.ndrec d.mixedCompanion.pinned hRoot
  let emb :
      {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} ↪
        DropTwoFamily (n := n) t
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit :=
    { toFun := fun D q => E D.1 q.1.1
      inj' := by
        intro D₁ D₂ h
        apply Subtype.ext
        apply E.injective
        funext q
        by_cases hqL : q = d.zzLeftZeroOrbit
        · subst hqL
          have hPin₁root :
              D₁.1.zeroOrbitLocalFactor
                  d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                d.mixedCompanion.pinned := by
            simpa [MixedCompanionData.rootPinnedPatchEvent] using D₁.2.1
          have hPin₁ : E D₁.1 d.zzRightZeroOrbit = pRight := by
            change D₁.1.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero = pRight
            simpa [pRight] using
              rootPinned_eq_of_root_eq_right (n := n) (G := G) (H := H) (t := t) d
                hPin₁root hRoot
          have hPin₂root :
              D₂.1.zeroOrbitLocalFactor
                  d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                d.mixedCompanion.pinned := by
            simpa [MixedCompanionData.rootPinnedPatchEvent] using D₂.2.1
          have hPin₂ : E D₂.1 d.zzRightZeroOrbit = pRight := by
            change D₂.1.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero = pRight
            simpa [pRight] using
              rootPinned_eq_of_root_eq_right (n := n) (G := G) (H := H) (t := t) d
                hPin₂root hRoot
          have hRightEq :
              E D₁.1 d.zzRightZeroOrbit = E D₂.1 d.zzRightZeroOrbit :=
            hPin₁.trans hPin₂.symm
          have hRel₁ :
              zeroZeroCorrespondence (n := n) d.zzBothZero
                (E D₁.1 d.zzLeftZeroOrbit)
                (E D₁.1 d.zzRightZeroOrbit) := D₁.2.2
          have hRel₂ :
              zeroZeroCorrespondence (n := n) d.zzBothZero
                (E D₂.1 d.zzLeftZeroOrbit)
                (E D₂.1 d.zzRightZeroOrbit) := D₂.2.2
          have hRel₂' :
              zeroZeroCorrespondence (n := n) d.zzBothZero
                (E D₂.1 d.zzLeftZeroOrbit)
                (E D₁.1 d.zzRightZeroOrbit) := by
            rw [zeroZeroCorrespondence_iff] at hRel₂ ⊢
            simpa [hRightEq] using hRel₂
          exact zeroZeroCorrespondence_reverse_functional
            (n := n) d.zzBothZero
            (E D₁.1 d.zzRightZeroOrbit) hRel₁ hRel₂'
        · by_cases hqR : q = d.zzRightZeroOrbit
          · subst hqR
            have hPin₁root :
                D₁.1.zeroOrbitLocalFactor
                    d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                  d.mixedCompanion.pinned := by
              simpa [MixedCompanionData.rootPinnedPatchEvent] using D₁.2.1
            have hPin₁ : E D₁.1 d.zzRightZeroOrbit = pRight := by
              change D₁.1.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero = pRight
              simpa [pRight] using
                rootPinned_eq_of_root_eq_right (n := n) (G := G) (H := H) (t := t) d
                  hPin₁root hRoot
            have hPin₂root :
                D₂.1.zeroOrbitLocalFactor
                    d.mixedCompanion.root d.mixedCompanion.rootRepresentativeZero =
                  d.mixedCompanion.pinned := by
              simpa [MixedCompanionData.rootPinnedPatchEvent] using D₂.2.1
            have hPin₂ : E D₂.1 d.zzRightZeroOrbit = pRight := by
              change D₂.1.zeroOrbitLocalFactor d.zzRight d.zzBothZero.q2RepresentativeZero = pRight
              simpa [pRight] using
                rootPinned_eq_of_root_eq_right (n := n) (G := G) (H := H) (t := t) d
                  hPin₂root hRoot
            exact hPin₁.trans hPin₂.symm
          · exact congrFun h
              (dropTwoIndex
                (G := G) (t := t)
                d.zzLeftZeroOrbit_ne_zzRightZeroOrbit q hqL hqR) }
  calc
    (d.constraintFinset).card =
        Fintype.card {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} := by
          symm
          exact Fintype.card_of_subtype (d.constraintFinset)
            (fun D => by simp [constraintFinset])
    _ ≤
        Fintype.card
          (DropTwoFamily (n := n) t
            d.zzLeftZeroOrbit d.zzRightZeroOrbit
            d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) :=
      Fintype.card_le_of_embedding emb

private theorem card_constraintFinset_le_dropTwo_of_root_ne_endpoints
    (ht : IsGMap G t)
    (d : ZZMixedCompanionData (n := n) G t H)
    (hLeft : d.mixedCompanion.root ≠ d.zzLeft)
    (hRight : d.mixedCompanion.root ≠ d.zzRight) :
    (d.constraintFinset).card ≤
      Fintype.card
        (DropTwoFamily (n := n) t
          d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit
          (by
            intro hEq
            exact hRight (congrArg Subtype.val hEq))) := by
  classical
  let hRootRight :
      d.mixedCompanion.zeroOrbit ≠ d.zzRightZeroOrbit := by
    intro hEq
    exact hRight (congrArg Subtype.val hEq)
  have hLeftZero :
      d.mixedCompanion.zeroOrbit ≠ d.zzLeftZeroOrbit := by
    intro hEq
    exact hLeft (congrArg Subtype.val hEq)
  let E :=
    variableZeroPatchDataEquivZeroOrbitFamily
      (n := n) (G := G) (t := t) ht
  let emb :
      {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} ↪
        DropTwoFamily (n := n) t
          d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hRootRight :=
    { toFun := fun D q => E D.1 q.1.1
      inj' := by
        intro D₁ D₂ h
        apply Subtype.ext
        apply E.injective
        funext q
        by_cases hqRoot : q = d.mixedCompanion.zeroOrbit
        · subst hqRoot
          exact D₁.2.1.trans D₂.2.1.symm
        · by_cases hqRight : q = d.zzRightZeroOrbit
          · subst hqRight
            have hLeftEq :
                E D₁.1 d.zzLeftZeroOrbit = E D₂.1 d.zzLeftZeroOrbit := by
              exact congrFun h
                (dropTwoIndex
                  (G := G) (t := t)
                  hRootRight d.zzLeftZeroOrbit
                  (by intro hEq; exact hLeftZero hEq.symm)
                  d.zzLeftZeroOrbit_ne_zzRightZeroOrbit)
            have hRel₁ :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₁.1 d.zzLeftZeroOrbit)
                  (E D₁.1 d.zzRightZeroOrbit) := D₁.2.2
            have hRel₂ :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₂.1 d.zzLeftZeroOrbit)
                  (E D₂.1 d.zzRightZeroOrbit) := D₂.2.2
            have hRel₂' :
                zeroZeroCorrespondence (n := n) d.zzBothZero
                  (E D₁.1 d.zzLeftZeroOrbit)
                  (E D₂.1 d.zzRightZeroOrbit) := by
              rw [zeroZeroCorrespondence_iff] at hRel₂ ⊢
              simpa [hLeftEq] using hRel₂
            exact zeroZeroCorrespondence_functional
              (n := n) d.zzBothZero
              (E D₁.1 d.zzLeftZeroOrbit) hRel₁ hRel₂'
          · exact congrFun h
              (dropTwoIndex
                (G := G) (t := t)
                hRootRight q hqRoot hqRight) }
  calc
    (d.constraintFinset).card =
        Fintype.card {D : VariableZeroPatchData (n := n) G t // D ∈ d.constraintSet} := by
          symm
          exact Fintype.card_of_subtype (d.constraintFinset)
            (fun D => by simp [constraintFinset])
    _ ≤
        Fintype.card
          (DropTwoFamily (n := n) t
            d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hRootRight) :=
      Fintype.card_le_of_embedding emb

end ZZMixedCompanionData

noncomputable def zzMixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (hSym : Sym t = G)
    (hProper : G < H)
    (wZZ : VariableZeroPatchMergeWitness (n := n) G H)
    (dZZ : MergeWitnessBothZero (n := n) t wZZ)
    (hTrace :
      Set.Nonempty (variableZeroPatchEventTrace (n := n) (G := G) t H)) :
    ZZMixedCompanionData (n := n) G t H where
  zzWitness := wZZ
  zzBothZero := dZZ
  mixedCompanion :=
    mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty
      (n := n) (G := G) (H := H) (t := t) ht hSym hProper hTrace

theorem nine_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d : ZZMixedCompanionData (n := n) G t H) :
    9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  have hTraceSubset :
      variableZeroPatchEventTraceFinset (n := n) (G := G) t H ⊆
        d.constraintFinset := by
    intro D hD
    simp [ZZMixedCompanionData.constraintFinset,
      ZZMixedCompanionData.constraintSet,
      variableZeroPatchEventTraceFinset] at hD ⊢
    exact d.eventTrace_subset_constraintSet hD
  have hTraceLe :
      (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
        (d.constraintFinset).card :=
    Finset.card_le_card hTraceSubset
  by_cases hRootLeft : d.mixedCompanion.root = d.zzLeft
  · have hDrop :
        (d.constraintFinset).card ≤
          Fintype.card
            (DropTwoFamily (n := n) t
              d.zzLeftZeroOrbit d.zzRightZeroOrbit
              d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) :=
      ZZMixedCompanionData.card_constraintFinset_le_dropTwo_of_root_eq_left
        (n := n) (G := G) (H := H) (t := t) ht d hRootLeft
    have hCard :
        Fintype.card (VariableZeroPatchData (n := n) G t) =
          Fintype.card (LocalFactor (n := n) G d.zzLeft) *
            Fintype.card (LocalFactor (n := n) G d.zzRight) *
              Fintype.card
                (DropTwoFamily (n := n) t
                  d.zzLeftZeroOrbit d.zzRightZeroOrbit
                  d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) := by
      simpa [ZZMixedCompanionData.zzLeft, ZZMixedCompanionData.zzRight] using
        card_variableZeroPatchData_eq_mul_mul_dropTwo
          (n := n) (G := G) (t := t) ht
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit
    let a :=
      Fintype.card (LocalFactor (n := n) G d.zzLeft)
    let b :=
      Fintype.card (LocalFactor (n := n) G d.zzRight)
    let c :=
      Fintype.card
        (DropTwoFamily (n := n) t
          d.zzLeftZeroOrbit d.zzRightZeroOrbit
          d.zzLeftZeroOrbit_ne_zzRightZeroOrbit)
    have ha : 3 ≤ a := by simpa [a] using d.zzLeftLocalFactorCard_ge_three
    have hb : 3 ≤ b := by simpa [b] using d.zzRightLocalFactorCard_ge_three
    have hd : (d.constraintFinset).card ≤ c := by simpa [c] using hDrop
    have hab : 9 ≤ a * b := by
      have hmul : 3 * 3 ≤ a * b := Nat.mul_le_mul ha hb
      simpa using hmul
    have hScaled : 9 * (d.constraintFinset).card ≤ a * b * c := by
      have h1 : 9 * (d.constraintFinset).card ≤ 9 * c :=
        Nat.mul_le_mul_left 9 hd
      have h2 : 9 * c ≤ (a * b) * c :=
        Nat.mul_le_mul_right c hab
      exact le_trans h1 (by simpa [Nat.mul_assoc] using h2)
    calc
      9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
          9 * (d.constraintFinset).card := Nat.mul_le_mul_left 9 hTraceLe
      _ ≤ a * b * c := hScaled
      _ = Fintype.card (VariableZeroPatchData (n := n) G t) := by
            simpa only [a, b, c, Nat.mul_assoc] using hCard.symm
  · by_cases hRootRight : d.mixedCompanion.root = d.zzRight
    · have hDrop :
          (d.constraintFinset).card ≤
            Fintype.card
              (DropTwoFamily (n := n) t
                d.zzLeftZeroOrbit d.zzRightZeroOrbit
                d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) :=
        ZZMixedCompanionData.card_constraintFinset_le_dropTwo_of_root_eq_right
          (n := n) (G := G) (H := H) (t := t) ht d hRootRight
      have hCard :
          Fintype.card (VariableZeroPatchData (n := n) G t) =
            Fintype.card (LocalFactor (n := n) G d.zzLeft) *
              Fintype.card (LocalFactor (n := n) G d.zzRight) *
                Fintype.card
                  (DropTwoFamily (n := n) t
                    d.zzLeftZeroOrbit d.zzRightZeroOrbit
                    d.zzLeftZeroOrbit_ne_zzRightZeroOrbit) := by
        simpa [ZZMixedCompanionData.zzLeft, ZZMixedCompanionData.zzRight] using
          card_variableZeroPatchData_eq_mul_mul_dropTwo
            (n := n) (G := G) (t := t) ht
            d.zzLeftZeroOrbit d.zzRightZeroOrbit
            d.zzLeftZeroOrbit_ne_zzRightZeroOrbit
      let a :=
        Fintype.card (LocalFactor (n := n) G d.zzLeft)
      let b :=
        Fintype.card (LocalFactor (n := n) G d.zzRight)
      let c :=
        Fintype.card
          (DropTwoFamily (n := n) t
            d.zzLeftZeroOrbit d.zzRightZeroOrbit
            d.zzLeftZeroOrbit_ne_zzRightZeroOrbit)
      have ha : 3 ≤ a := by simpa [a] using d.zzLeftLocalFactorCard_ge_three
      have hb : 3 ≤ b := by simpa [b] using d.zzRightLocalFactorCard_ge_three
      have hd : (d.constraintFinset).card ≤ c := by simpa [c] using hDrop
      have hab : 9 ≤ a * b := by
        have hmul : 3 * 3 ≤ a * b := Nat.mul_le_mul ha hb
        simpa using hmul
      have hScaled : 9 * (d.constraintFinset).card ≤ a * b * c := by
        have h1 : 9 * (d.constraintFinset).card ≤ 9 * c :=
          Nat.mul_le_mul_left 9 hd
        have h2 : 9 * c ≤ (a * b) * c :=
          Nat.mul_le_mul_right c hab
        exact le_trans h1 (by simpa [Nat.mul_assoc] using h2)
      calc
        9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
            9 * (d.constraintFinset).card := Nat.mul_le_mul_left 9 hTraceLe
        _ ≤ a * b * c := hScaled
        _ = Fintype.card (VariableZeroPatchData (n := n) G t) := by
              simpa only [a, b, c, Nat.mul_assoc] using hCard.symm
    · let hZeroOrbitNe :
          d.mixedCompanion.zeroOrbit ≠ d.zzRightZeroOrbit := by
            intro hEq
            exact hRootRight (congrArg Subtype.val hEq)
      have hDrop :
          (d.constraintFinset).card ≤
            Fintype.card
              (DropTwoFamily (n := n) t
                d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hZeroOrbitNe) := by
        simpa [hZeroOrbitNe] using
          (ZZMixedCompanionData.card_constraintFinset_le_dropTwo_of_root_ne_endpoints
            (n := n) (G := G) (H := H) (t := t) ht d hRootLeft hRootRight)
      have hCard :
          Fintype.card (VariableZeroPatchData (n := n) G t) =
            Fintype.card (LocalFactor (n := n) G d.mixedCompanion.root) *
              Fintype.card (LocalFactor (n := n) G d.zzRight) *
                Fintype.card
                  (DropTwoFamily (n := n) t
                    d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hZeroOrbitNe) := by
        simpa [MixedCompanionData.zeroOrbit] using
          card_variableZeroPatchData_eq_mul_mul_dropTwo
            (n := n) (G := G) (t := t) ht
            d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hZeroOrbitNe
      let a :=
        Fintype.card (LocalFactor (n := n) G d.mixedCompanion.root)
      let b :=
        Fintype.card (LocalFactor (n := n) G d.zzRight)
      let c :=
        Fintype.card
          (DropTwoFamily (n := n) t
            d.mixedCompanion.zeroOrbit d.zzRightZeroOrbit hZeroOrbitNe)
      have ha : 3 ≤ a := by
        simpa [a] using d.mixedCompanion.rootLocalFactorCard_ge_three
      have hb : 3 ≤ b := by simpa [b] using d.zzRightLocalFactorCard_ge_three
      have hd : (d.constraintFinset).card ≤ c := by
        simpa only [c] using hDrop
      have hab : 9 ≤ a * b := by
        have hmul : 3 * 3 ≤ a * b := Nat.mul_le_mul ha hb
        simpa using hmul
      have hScaled : 9 * (d.constraintFinset).card ≤ a * b * c := by
        have h1 : 9 * (d.constraintFinset).card ≤ 9 * c :=
          Nat.mul_le_mul_left 9 hd
        have h2 : 9 * c ≤ (a * b) * c :=
          Nat.mul_le_mul_right c hab
        exact le_trans h1 (by simpa [Nat.mul_assoc] using h2)
      calc
        9 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
            9 * (d.constraintFinset).card := Nat.mul_le_mul_left 9 hTraceLe
        _ ≤ a * b * c := hScaled
        _ = Fintype.card (VariableZeroPatchData (n := n) G t) := by
              simpa only [a, b, c, Nat.mul_assoc] using hCard.symm

theorem card_variableZeroPatchEventTraceFinset_le_ninthQuota
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d : ZZMixedCompanionData (n := n) G t H) :
    (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) / 9 := by
  have hNine :=
    nine_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData
      (n := n) (G := G) (H := H) (t := t) ht d
  exact
    (Nat.le_div_iff_mul_le (by decide : 0 < 9)).2
      (by simpa [Nat.mul_comm] using hNine)

private theorem variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S =
      S.attach.biUnion (fun H =>
        variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1) := by
  classical
  ext D
  constructor
  · intro h
    simp [variableZeroPatchEventTraceFamilyUnionFinset] at h
    rcases h with ⟨H, hH, hTrace⟩
    refine Finset.mem_biUnion.mpr ?_
    exact ⟨⟨H, hH⟩, by simp, by simpa [variableZeroPatchEventTraceFinset] using hTrace⟩
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨H, -, hTrace⟩
    simp [variableZeroPatchEventTraceFamilyUnionFinset,
      variableZeroPatchEventTraceFinset] at hTrace ⊢
    exact ⟨H.1, H.2, hTrace⟩

theorem card_variableZeroPatchEventTraceFamilyUnionFinset_le_sum_ninthQuotas
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (d : (H : {H // H ∈ S}) → ZZMixedCompanionData (n := n) G t H.1) :
    (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card ≤
      Finset.sum S.attach (fun _ =>
        Fintype.card (VariableZeroPatchData (n := n) G t) / 9) := by
  classical
  calc
    (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card =
        (S.attach.biUnion
          (fun H => variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1)).card := by
            rw [variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
              (n := n) (G := G) (t := t) S]
    _ ≤ Finset.sum S.attach
          (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) := by
            exact Finset.card_biUnion_le
    _ ≤ Finset.sum S.attach
          (fun H => Fintype.card (VariableZeroPatchData (n := n) G t) / 9) := by
            exact Finset.sum_le_sum fun H _ =>
              card_variableZeroPatchEventTraceFinset_le_ninthQuota
                (n := n) (G := G) (H := H.1) (t := t) ht (d H)

theorem exists_variableZeroPatchData_avoiding_ZZMixedCompanion_eventTraces_of_sum_ninthQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (d : (H : {H // H ∈ S}) → ZZMixedCompanionData (n := n) G t H.1)
    (hSum :
      (Finset.sum S.attach (fun _H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) / 9)) <
          Fintype.card (VariableZeroPatchData (n := n) G t)) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H ∈ S,
        variableZeroPatchNowhereZeroGMap D ∉ overgroupEvent (n := n) (G := G) H := by
  classical
  have hUnionLt :
      (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card <
        Fintype.card (VariableZeroPatchData (n := n) G t) :=
    lt_of_le_of_lt
      (card_variableZeroPatchEventTraceFamilyUnionFinset_le_sum_ninthQuotas
        (n := n) (G := G) (t := t) ht S d)
      hSum
  obtain ⟨D, -, hDnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S)
      (t := (Finset.univ : Finset (VariableZeroPatchData (n := n) G t))) (by
        simpa using hUnionLt)
  refine ⟨D, ?_⟩
  intro H hH hEvent
  exact hDnot (by
    simp [variableZeroPatchEventTraceFamilyUnionFinset,
      variableZeroPatchEventTrace]
    exact ⟨H, hH, hEvent⟩)

theorem exists_exactSymmetry_variableZeroPatchData_of_sum_minimalProperOvergroup_ninthQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        ZZMixedCompanionData (n := n) G t H.1)
    (hSum :
      (Finset.sum (minimalProperOvergroupsFinset (n := n) G).attach (fun _H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) / 9)) <
          Fintype.card (VariableZeroPatchData (n := n) G t)) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  obtain ⟨D, hAvoid⟩ :=
    exists_variableZeroPatchData_avoiding_ZZMixedCompanion_eventTraces_of_sum_ninthQuotas_lt
      (n := n) (G := G) (t := t) ht
      (minimalProperOvergroupsFinset (n := n) G) d hSum
  refine ⟨D, ?_⟩
  refine
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n) (G := G)
      (t := variableZeroPatchNowhereZeroGMap D)).1 ?_
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨H, hHmin, hEvent⟩
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    exact (mem_minimalProperOvergroupsFinset_iff
      (n := n) (G := G) (H := H)).2 hHmin
  exact hAvoid H hHmem hEvent

theorem fpfRepresentable_of_variableZeroPatch_sum_minimalProperOvergroup_ninthQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        ZZMixedCompanionData (n := n) G t H.1)
    (hSum :
      (Finset.sum (minimalProperOvergroupsFinset (n := n) G).attach (fun _H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) / 9)) <
          Fintype.card (VariableZeroPatchData (n := n) G t)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  obtain ⟨D, hSym⟩ :=
    exists_exactSymmetry_variableZeroPatchData_of_sum_minimalProperOvergroup_ninthQuotas_lt
      (n := n) (G := G) (t := t) ht d hSum
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D, hSym⟩⟩

end PermGroupBoolean.Q2fpf
