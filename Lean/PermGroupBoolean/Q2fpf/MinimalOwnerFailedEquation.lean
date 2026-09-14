import PermGroupBoolean.Q2fpf.ZeroTypeMergeGlobalRouter
import PermGroupBoolean.Q2fpf.SymFailureOccurrence

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- A fixed literal covariance failure attached to one strict overgroup owner. -/
structure MinimalOwnerFailedEquation
    (G H : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  owner : Equiv.Perm (Fin n)
  owner_mem : owner ∈ H
  owner_not_mem_exactSymmetry : owner ∉ G
  row : BoolSeq n
  failedEquation :
    t (row.rightAct owner) ≠ (t row).rightAct owner

namespace MinimalOwnerFailedEquation

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

/-- The transported row appearing on the left side of the failed equation. -/
def transportedRow
    (m : MinimalOwnerFailedEquation G H t) : BoolSeq n :=
  m.row.rightAct m.owner

@[simp] theorem transportedRow_eq
    (m : MinimalOwnerFailedEquation G H t) :
    m.transportedRow = m.row.rightAct m.owner := rfl

def toSymFailureOccurrence
    (m : MinimalOwnerFailedEquation G H t) :
    SymFailureOccurrence G H t where
  σ := m.owner
  σ_mem_overgroup := m.owner_mem
  σ_not_mem_exactSymmetry := m.owner_not_mem_exactSymmetry
  source := m.row
  covariance_failure := m.failedEquation

def ofSymFailureOccurrence
    (w : SymFailureOccurrence G H t) :
    MinimalOwnerFailedEquation G H t where
  owner := w.σ
  owner_mem := w.σ_mem_overgroup
  owner_not_mem_exactSymmetry := w.σ_not_mem_exactSymmetry
  row := w.source
  failedEquation := w.covariance_failure

@[simp] theorem ofSymFailureOccurrence_toSymFailureOccurrence
    (m : MinimalOwnerFailedEquation G H t) :
    ofSymFailureOccurrence m.toSymFailureOccurrence = m := by
  cases m
  rfl

@[simp] theorem toSymFailureOccurrence_ofSymFailureOccurrence
    (w : SymFailureOccurrence G H t) :
    (ofSymFailureOccurrence w).toSymFailureOccurrence = w := by
  cases w
  rfl

theorem owner_not_mem_Sym
    (m : MinimalOwnerFailedEquation G H t) :
    m.owner ∉ Sym t :=
  not_mem_Sym_of_covariance_failure m.failedEquation

theorem left_ne_right
    (m : MinimalOwnerFailedEquation G H t) :
    t m.transportedRow ≠ (t m.row).rightAct m.owner := by
  simpa [transportedRow] using m.failedEquation

def toVariableZeroPatchMergeWitness
    (m : MinimalOwnerFailedEquation G H t)
    (hMerge : ¬ SameGOrbit G m.row m.transportedRow) :
    VariableZeroPatchMergeWitness (n := n) G H where
  sigma := m.owner
  sigma_mem := m.owner_mem
  source := m.row
  source_merge := by
    simpa [transportedRow] using hMerge

noncomputable def ofSymEqOfLt
    (hSym : Sym t = G)
    (hProper : G < H) :
    MinimalOwnerFailedEquation G H t :=
  ofSymFailureOccurrence <|
    symFailureOccurrenceOfSymEqOfLt
      (n := n) (G := G) (H := H) (h := t)
      (by simpa [hSym] using (isGMap_Sym t))
      hSym hProper

inductive PatchCase
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t) : Type
  | nn
      (row_nonzero : t m.row ≠ BoolSeq.zero)
      (transported_nonzero : t m.transportedRow ≠ BoolSeq.zero) :
      PatchCase m D
  | zn
      (row_zero : t m.row = BoolSeq.zero)
      (transported_nonzero : t m.transportedRow ≠ BoolSeq.zero) :
      PatchCase m D
  | nz
      (row_nonzero : t m.row ≠ BoolSeq.zero)
      (transported_zero : t m.transportedRow = BoolSeq.zero) :
      PatchCase m D
  | zz
      (row_zero : t m.row = BoolSeq.zero)
      (transported_zero : t m.transportedRow = BoolSeq.zero) :
      PatchCase m D

def patchCase_total
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t) :
    PatchCase m D := by
  classical
  by_cases hRowZero : t m.row = BoolSeq.zero
  · by_cases hTransportedZero : t m.transportedRow = BoolSeq.zero
    · exact .zz hRowZero hTransportedZero
    · exact .zn hRowZero hTransportedZero
  · by_cases hTransportedZero : t m.transportedRow = BoolSeq.zero
    · exact .nz hRowZero hTransportedZero
    · exact .nn hRowZero hTransportedZero

theorem zz_impossible
    (m : MinimalOwnerFailedEquation G H t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero) :
    False := by
  apply m.failedEquation
  simpa [transportedRow, hRowZero, hTransportedZero, zero_rightAct]

theorem patched_covariance_failure_of_nn
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    variableZeroPatchNowhereZeroGMap D m.transportedRow ≠
      (variableZeroPatchNowhereZeroGMap D m.row).rightAct m.owner := by
  intro hPatched
  apply m.failedEquation
  calc
    t m.transportedRow = variableZeroPatchNowhereZeroGMap D m.transportedRow := by
      symm
      exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
        (n := n) D hTransportedNonzero
    _ = (variableZeroPatchNowhereZeroGMap D m.row).rightAct m.owner := hPatched
    _ = (t m.row).rightAct m.owner := by
      rw [variableZeroPatchNowhereZeroGMap_apply_of_ne_zero (n := n) D hRowNonzero]

theorem owner_not_mem_patchedSym_of_nn
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    m.owner ∉ Sym (variableZeroPatchNowhereZeroGMap D).toFun :=
  not_mem_Sym_of_covariance_failure <|
    patched_covariance_failure_of_nn
      (n := n) m D hRowNonzero hTransportedNonzero

private theorem gMap_zero_of_sameGOrbit
    {x y : BoolSeq n}
    (ht : IsGMap G t)
    (hxy : SameGOrbit G x y)
    (hxZero : t x = BoolSeq.zero) :
    t y = BoolSeq.zero := by
  rcases hxy with ⟨σ, hσ⟩
  calc
    t y = t (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ = (t x).rightAct (σ : Equiv.Perm (Fin n)) := ht σ σ.property x
    _ = BoolSeq.zero := by simp [hxZero, zero_rightAct]

private theorem not_sameGOrbit_of_zero_nonzero
    {x y : BoolSeq n}
    (ht : IsGMap G t)
    (hxZero : t x = BoolSeq.zero)
    (hyNonzero : t y ≠ BoolSeq.zero) :
    ¬ SameGOrbit G x y := by
  intro hxy
  exact hyNonzero (gMap_zero_of_sameGOrbit (G := G) (t := t) ht hxy hxZero)

private theorem not_sameGOrbit_of_nonzero_zero
    {x y : BoolSeq n}
    (ht : IsGMap G t)
    (hxNonzero : t x ≠ BoolSeq.zero)
    (hyZero : t y = BoolSeq.zero) :
    ¬ SameGOrbit G x y := by
  intro hxy
  exact hxNonzero <|
    gMap_zero_of_sameGOrbit (G := G) (t := t) ht (sameGOrbit_symm hxy) hyZero

def znWitness
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    VariableZeroPatchMergeWitness (n := n) G H :=
  m.toVariableZeroPatchMergeWitness <|
    not_sameGOrbit_of_zero_nonzero
      (G := G) (t := t) D.isGMap hRowZero hTransportedNonzero

def znMergeWitnessData
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    MergeWitnessQ1ZeroQ2Nonzero
      (n := n) t (m.znWitness D hRowZero hTransportedNonzero) := by
  let w := m.znWitness D hRowZero hTransportedNonzero
  refine
    ⟨(D.representativeZeroIff m.row).2 hRowZero, ?_⟩
  intro hQ2Zero
  exact hTransportedNonzero ((D.representativeZeroIff m.transportedRow).1 hQ2Zero)

noncomputable def znPinnedLocalFactor
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    LocalFactor (n := n) G
      (mergeWitnessQ1 (m.znWitness D hRowZero hTransportedNonzero)) :=
  D.zeroOrbitLocalFactor
    (mergeWitnessQ1 (m.znWitness D hRowZero hTransportedNonzero))
    (m.znMergeWitnessData D hRowZero hTransportedNonzero).q1RepresentativeZero

@[simp] theorem znPinnedLocalFactor_eq_zeroOrbitLocalFactorAt
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero) :
    m.znPinnedLocalFactor D hRowZero hTransportedNonzero =
      D.zeroOrbitLocalFactorAt m.row hRowZero := by
  rfl

theorem zn_pinningEquation_of_isGMap
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    t (sourceOrbitRepresentative (n := n) G
        (mergeWitnessQ2 (m.znWitness D hRowZero hTransportedNonzero))) =
      mergeTransportAlongWitness (n := n)
        (m.znWitness D hRowZero hTransportedNonzero)
        (m.znPinnedLocalFactor D hRowZero hTransportedNonzero).target := by
  let w := m.znWitness D hRowZero hTransportedNonzero
  let d : MergeWitnessQ1ZeroQ2Nonzero (n := n) t w :=
    m.znMergeWitnessData D hRowZero hTransportedNonzero
  let pinned : LocalFactor (n := n) G (mergeWitnessQ1 w) :=
    m.znPinnedLocalFactor D hRowZero hTransportedNonzero
  have hEvent :
      variableZeroPatchNowhereZeroGMap D ∈
        overgroupEvent (n := n) (G := G) H := hPatchedH
  have hConstraint :
      D ∈ variableZeroPatchMergeConstraintSet (n := n) t w :=
    variableZeroPatch_mem_mergeConstraintSet_of_mem_overgroupEvent
      (n := n) D w hEvent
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
          (n := n) D d.q2RepresentativeNonzero
  have hQ1Eval :
      (D.localFactorFamily (mergeWitnessQ1 w)).target = pinned.target := by
    exact congrArg LocalFactor.target
      (D.localFactorFamily_of_rep_zero d.q1RepresentativeZero)
  calc
    t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        (D.localFactorFamily (mergeWitnessQ2 w)).target := hQ2Eval.symm
    _ =
        mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
    _ = mergeTransportAlongWitness (n := n) w pinned.target := by
          rw [hQ1Eval]

noncomputable def znPinDataOfIsGMap
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    OrientedAnchoredBoundaryPinData
      (n := n) t
      (m.znWitness D hRowZero hTransportedNonzero)
      (mergeWitnessQ1 (m.znWitness D hRowZero hTransportedNonzero)) :=
  (m.znMergeWitnessData D hRowZero hTransportedNonzero).toOrientedAnchoredBoundaryPinData
    (m.znPinnedLocalFactor D hRowZero hTransportedNonzero)
    (m.zn_pinningEquation_of_isGMap D hRowZero hTransportedNonzero hPatchedH)

theorem zn_not_isGMap_of_avoids_pinningEquation
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowZero : t m.row = BoolSeq.zero)
    (hTransportedNonzero : t m.transportedRow ≠ BoolSeq.zero)
    (hAvoid :
      t (sourceOrbitRepresentative (n := n) G
          (mergeWitnessQ2 (m.znWitness D hRowZero hTransportedNonzero))) ≠
        mergeTransportAlongWitness (n := n)
          (m.znWitness D hRowZero hTransportedNonzero)
          (m.znPinnedLocalFactor D hRowZero hTransportedNonzero).target) :
    ¬ IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun := by
  intro hPatchedH
  exact hAvoid <|
    m.zn_pinningEquation_of_isGMap
      D hRowZero hTransportedNonzero hPatchedH

def nzWitness
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero) :
    VariableZeroPatchMergeWitness (n := n) G H :=
  m.toVariableZeroPatchMergeWitness <|
    not_sameGOrbit_of_nonzero_zero
      (G := G) (t := t) D.isGMap hRowNonzero hTransportedZero

def nzMergeWitnessData
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero) :
    MergeWitnessQ1NonzeroQ2Zero
      (n := n) t (m.nzWitness D hRowNonzero hTransportedZero) := by
  let w := m.nzWitness D hRowNonzero hTransportedZero
  refine
    ⟨?_, (D.representativeZeroIff m.transportedRow).2 hTransportedZero⟩
  intro hQ1Zero
  exact hRowNonzero ((D.representativeZeroIff m.row).1 hQ1Zero)

noncomputable def nzPinnedLocalFactor
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero) :
    LocalFactor (n := n) G
      (mergeWitnessQ2 (m.nzWitness D hRowNonzero hTransportedZero)) :=
  D.zeroOrbitLocalFactor
    (mergeWitnessQ2 (m.nzWitness D hRowNonzero hTransportedZero))
    (m.nzMergeWitnessData D hRowNonzero hTransportedZero).q2RepresentativeZero

@[simp] theorem nzPinnedLocalFactor_eq_zeroOrbitLocalFactorAt
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero) :
    m.nzPinnedLocalFactor D hRowNonzero hTransportedZero =
      D.zeroOrbitLocalFactorAt m.transportedRow hTransportedZero := by
  rfl

theorem nz_pinningEquation_of_isGMap
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    (m.nzPinnedLocalFactor D hRowNonzero hTransportedZero).target =
      mergeTransportAlongWitness (n := n)
        (m.nzWitness D hRowNonzero hTransportedZero)
        (t (sourceOrbitRepresentative (n := n) G
          (mergeWitnessQ1 (m.nzWitness D hRowNonzero hTransportedZero)))) := by
  let w := m.nzWitness D hRowNonzero hTransportedZero
  let d : MergeWitnessQ1NonzeroQ2Zero (n := n) t w :=
    m.nzMergeWitnessData D hRowNonzero hTransportedZero
  let pinned : LocalFactor (n := n) G (mergeWitnessQ2 w) :=
    m.nzPinnedLocalFactor D hRowNonzero hTransportedZero
  have hEvent :
      variableZeroPatchNowhereZeroGMap D ∈
        overgroupEvent (n := n) (G := G) H := hPatchedH
  have hConstraint :
      D ∈ variableZeroPatchMergeConstraintSet (n := n) t w :=
    variableZeroPatch_mem_mergeConstraintSet_of_mem_overgroupEvent
      (n := n) D w hEvent
  have hConstraint' :
      (D.localFactorFamily (mergeWitnessQ2 w)).target =
        mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := by
    simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness]
      using hConstraint
  have hQ2Eval :
      pinned.target = (D.localFactorFamily (mergeWitnessQ2 w)).target := by
    exact congrArg LocalFactor.target
      (D.localFactorFamily_of_rep_zero d.q2RepresentativeZero).symm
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
          (n := n) D d.q1RepresentativeNonzero
  calc
    pinned.target = (D.localFactorFamily (mergeWitnessQ2 w)).target := hQ2Eval
    _ =
        mergeTransportAlongWitness (n := n) w
          ((D.localFactorFamily (mergeWitnessQ1 w)).target) := hConstraint'
    _ =
        mergeTransportAlongWitness (n := n) w
          (t (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
            rw [hQ1Eval]

noncomputable def nzPinDataOfIsGMap
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    Q2RootedMixedPinData
      (n := n) t (m.nzWitness D hRowNonzero hTransportedZero) :=
  (m.nzMergeWitnessData D hRowNonzero hTransportedZero).toQ2RootedMixedPinData
    (m.nzPinnedLocalFactor D hRowNonzero hTransportedZero)
    (m.nz_pinningEquation_of_isGMap D hRowNonzero hTransportedZero hPatchedH)

theorem nz_not_isGMap_of_avoids_pinningEquation
    (m : MinimalOwnerFailedEquation G H t)
    (D : VariableZeroPatchData (n := n) G t)
    (hRowNonzero : t m.row ≠ BoolSeq.zero)
    (hTransportedZero : t m.transportedRow = BoolSeq.zero)
    (hAvoid :
      (m.nzPinnedLocalFactor D hRowNonzero hTransportedZero).target ≠
        mergeTransportAlongWitness (n := n)
          (m.nzWitness D hRowNonzero hTransportedZero)
          (t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ1 (m.nzWitness D hRowNonzero hTransportedZero))))) :
    ¬ IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun := by
  intro hPatchedH
  exact hAvoid <|
    m.nz_pinningEquation_of_isGMap
      D hRowNonzero hTransportedZero hPatchedH

/-- Honest extra bridge data connecting the fixed owner to an existing ZZ
actual-edge inventory interface.  No inventory membership or actual-edge
existence is fabricated here. -/
structure ZZBridge
    (m : MinimalOwnerFailedEquation G H t) where
  owners : ZeroTypeMergeOwnerInventory (n := n) G t
  actualEdge : ZeroZeroActualEdge (n := n) owners
  overgroup_eq : actualEdge.owner.H = H
  witness_sigma_eq : actualEdge.owner.witness.sigma = m.owner
  witness_source_eq : actualEdge.owner.witness.source = m.row

namespace ZZBridge

theorem zeroZeroCorrespondence_of_isGMap
    {m : MinimalOwnerFailedEquation G H t}
    (bridge : ZZBridge (n := n) m)
    (D : VariableZeroPatchData (n := n) G t)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    zeroZeroCorrespondence (n := n) bridge.actualEdge.zzWitness
      (D.zeroOrbitLocalFactor
        (mergeWitnessQ1 bridge.actualEdge.owner.witness)
        bridge.actualEdge.zzWitness.q1RepresentativeZero)
      (D.zeroOrbitLocalFactor
        (mergeWitnessQ2 bridge.actualEdge.owner.witness)
        bridge.actualEdge.zzWitness.q2RepresentativeZero) := by
  have hTrace :
      D ∈ variableZeroPatchEventTrace
        (n := n) (G := G) t bridge.actualEdge.owner.H := by
    simpa [variableZeroPatchEventTrace, bridge.overgroup_eq] using hPatchedH
  exact
    variableZeroPatchEventTrace_subset_zeroZeroCorrespondence
      (n := n) bridge.actualEdge.zzWitness hTrace

end ZZBridge

end MinimalOwnerFailedEquation

noncomputable def minimalOwnerFailedEquationOfSymEqOfLt
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hProper : G < H) :
    MinimalOwnerFailedEquation (n := n) G H t :=
  MinimalOwnerFailedEquation.ofSymEqOfLt (n := n) hSym hProper

theorem exists_literal_covariance_failure_of_symEq_of_lt
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hProper : G < H) :
    ∃ h : Equiv.Perm (Fin n), h ∈ H ∧ h ∉ G ∧
      ∃ x : BoolSeq n, t (x.rightAct h) ≠ (t x).rightAct h := by
  let m := minimalOwnerFailedEquationOfSymEqOfLt
    (n := n) (G := G) (H := H) (t := t) hSym hProper
  exact ⟨m.owner, m.owner_mem, m.owner_not_mem_exactSymmetry, m.row, m.failedEquation⟩

end PermGroupBoolean.Q2fpf
