import PermGroupBoolean.Q2fpf.TopPinnedMixedShorePatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open TopPinnedMixedShorePatch

namespace TopPinnedFullSlabSwitch

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

/-- The all-top variable-zero baseline map used before switching one mixed root
away from the top factor. -/
noncomputable def switchBaseMap
    [NeZero n]
    (hSym : Sym t = G) :
    NowhereZeroGMap G :=
  variableZeroPatchNowhereZeroGMap
    (multiRootTopShoreBasePatch (n := n) (t := t) hSym)

/-- The full-slab switch map restores the selected top destination orbit to the
baseline all-top value and only overrides the selected mixed zero root orbit. -/
noncomputable def switchFinalMap
    [NeZero n]
    (hSym : Sym t = G)
    (selectedOwner : TopPinnedMixedOwner (n := n) (t := t) hSym)
    (a : LocalFactor (n := n) G
      (multiRootMixedZeroRoot (n := n) (t := t) hSym selectedOwner.1)) :
    NowhereZeroGMap G :=
  overrideNowhereZeroGMapAtOrbit (n := n)
    (switchBaseMap (n := n) (t := t) hSym)
    (multiRootMixedZeroRoot (n := n) (t := t) hSym selectedOwner.1)
    a

/-- Explicit replay coverage for every owner except the selected central
top-pinned mixed owner. -/
structure NoncentralFinalReplayLedger
    [NeZero n]
    (hSym : Sym t = G)
    (selectedOwner : TopPinnedMixedOwner (n := n) (t := t) hSym)
    (a : LocalFactor (n := n) G
      (multiRootMixedZeroRoot (n := n) (t := t) hSym selectedOwner.1)) where
  replay :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      owner ≠ selectedOwner.1.1 →
        FinalFailedEquation (n := n) G
          (switchFinalMap (n := n) (t := t) hSym selectedOwner a) owner

/-- Self-contained consumer packet for the saturated/full-slab branch where the
selected destination cannot supply an automatic safe germ, so the caller
provides the root germ and all non-central replay explicitly. -/
structure Packet
    [NeZero n]
    (hSym : Sym t = G) where
  q : SourceOrbitQuotient (n := n) G
  selectedOwner : TopPinnedMixedOwner (n := n) (t := t) hSym
  selectedDestination_eq :
    multiRootMixedDestination (n := n) (t := t) hSym selectedOwner.1 = q
  fullSlab :
    MultiRootTopShoreConstruction.nonTopLocalFactors
        (n := n) (G := G) q ⊆
      MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) q
  a : LocalFactor (n := n) G
    (multiRootMixedZeroRoot (n := n) (t := t) hSym selectedOwner.1)
  a_nonTop : a.target ≠ BoolSeq.one
  ledger : NoncentralFinalReplayLedger
    (n := n) (G := G) (t := t) hSym selectedOwner a

namespace Packet

variable [NeZero n]
variable {hSym : Sym t = G}

def centralOwner
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    FullOwnerUnarySelectorOwner (n := n) G :=
  d.selectedOwner.1.1

noncomputable def r
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    SourceOrbitQuotient (n := n) G :=
  multiRootMixedZeroRoot (n := n) (t := t) hSym d.selectedOwner.1

noncomputable def baselineMap
    (_d : Packet (n := n) (G := G) (t := t) hSym) :
    NowhereZeroGMap G :=
  switchBaseMap (n := n) (t := t) hSym

noncomputable def finalMap
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    NowhereZeroGMap G :=
  switchFinalMap (n := n) (t := t) hSym d.selectedOwner d.a

theorem isSelectedDestination
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    IsTopPinnedMixedDestination (n := n) (t := t) hSym d.q :=
  ⟨d.selectedOwner, d.selectedDestination_eq⟩

theorem saturatedBranch
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    MultiRootTopShoreConstruction.nonTopLocalFactors
        (n := n) (G := G) d.q ⊆
      MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) d.q :=
  d.fullSlab

theorem q_ne_r
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    d.q ≠ d.r := by
  intro hqr
  exact
    (multiRootMixedDestination_ne_zeroRoot
      (n := n) (t := t) hSym d.selectedOwner.1 d.selectedOwner.1)
      (d.selectedDestination_eq.trans hqr)

theorem finalMap_apply_rep_q
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    d.finalMap (sourceOrbitRepresentative (n := n) G d.q) = BoolSeq.one := by
  have hBase :
      d.baselineMap (sourceOrbitRepresentative (n := n) G d.q) =
        t (sourceOrbitRepresentative (n := n) G d.q) := by
    exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
      (n := n)
      (D := multiRootTopShoreBasePatch (n := n) (t := t) hSym)
      (by
        rw [selectedDestination_baseline_eq_one
          (n := n) (t := t) d.isSelectedDestination]
        exact one_ne_zero (n := n))
  calc
    d.finalMap (sourceOrbitRepresentative (n := n) G d.q) =
        d.baselineMap (sourceOrbitRepresentative (n := n) G d.q) := by
      simpa [Packet.finalMap, Packet.baselineMap, Packet.r] using
        overrideNowhereZeroGMapAtOrbit_apply_rep_of_ne
          (n := n)
          (G := G)
          d.baselineMap
          d.r
          d.q
          d.a
          d.q_ne_r
    _ = t (sourceOrbitRepresentative (n := n) G d.q) := hBase
    _ = BoolSeq.one := selectedDestination_baseline_eq_one
      (n := n) (t := t) d.isSelectedDestination

theorem finalMap_apply_rep_r
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    d.finalMap (sourceOrbitRepresentative (n := n) G d.r) = d.a.target := by
  change
    switchFinalMap (n := n) (t := t) hSym d.selectedOwner d.a
      (sourceOrbitRepresentative (n := n) G
        (multiRootMixedZeroRoot (n := n) (t := t) hSym d.selectedOwner.1)) =
      d.a.target
  simpa [switchFinalMap, switchBaseMap] using
    overrideNowhereZeroGMapAtOrbit_apply_rep_self
      (n := n)
      (G := G)
      (switchBaseMap (n := n) (t := t) hSym)
      (multiRootMixedZeroRoot (n := n) (t := t) hSym d.selectedOwner.1)
      d.a

theorem finalMap_apply_rep_r_nonTop
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    d.finalMap (sourceOrbitRepresentative (n := n) G d.r) ≠ BoolSeq.one := by
  rw [d.finalMap_apply_rep_r]
  exact d.a_nonTop

omit [NeZero n] in
private theorem map_apply_eq_one_of_rep_eq_one
    (f : NowhereZeroGMap G)
    (x : BoolSeq n)
    (hRep :
      f (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.one) :
    f x = BoolSeq.one := by
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  calc
    f x =
        f ((sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
            (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ =
        (f (sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct σ :=
      f.isGMap σ σ.property _
    _ = BoolSeq.one := by rw [hRep, one_rightAct]

omit [NeZero n] in
private theorem map_apply_ne_one_of_rep_ne_one
    (f : NowhereZeroGMap G)
    (x : BoolSeq n)
    (hRep :
      f (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) ≠ BoolSeq.one) :
    f x ≠ BoolSeq.one := by
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  have hMap :
      f x =
        (f (sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct σ := by
    calc
      f x =
          f ((sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
              (σ : Equiv.Perm (Fin n))) := by rw [hσ]
      _ =
          (f (sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct σ :=
        f.isGMap σ σ.property _
  intro hx
  apply hRep
  exact (rightAct_eq_one_iff _ _).1 (hMap.symm.trans hx)

theorem finalMap_eq_baselineMap_of_not_r
    (d : Packet (n := n) (G := G) (t := t) hSym)
    (x : BoolSeq n)
    (hx : (⟦x⟧ : SourceOrbitQuotient (n := n) G) ≠ d.r) :
    d.finalMap x = d.baselineMap x := by
  let qx : SourceOrbitQuotient (n := n) G := ⟦x⟧
  have hRep :
      d.finalMap (sourceOrbitRepresentative (n := n) G qx) =
        d.baselineMap (sourceOrbitRepresentative (n := n) G qx) := by
    simpa [qx, Packet.finalMap, Packet.baselineMap, Packet.r] using
      overrideNowhereZeroGMapAtOrbit_apply_rep_of_ne
        (n := n)
        (G := G)
        d.baselineMap
        d.r
        qx
        d.a
        hx
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  calc
    d.finalMap x =
        d.finalMap ((sourceOrbitRepresentative (n := n) G qx).rightAct
          (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ =
        (d.finalMap (sourceOrbitRepresentative (n := n) G qx)).rightAct σ :=
      d.finalMap.isGMap σ σ.property _
    _ =
        (d.baselineMap (sourceOrbitRepresentative (n := n) G qx)).rightAct σ := by
      rw [hRep]
    _ =
        d.baselineMap
          ((sourceOrbitRepresentative (n := n) G qx).rightAct
            (σ : Equiv.Perm (Fin n))) := by
      rw [d.baselineMap.isGMap σ σ.property]
    _ = d.baselineMap x := by rw [hσ]

theorem finalMap_eq_baseline_of_nonzero
    (d : Packet (n := n) (G := G) (t := t) hSym)
    (x : BoolSeq n)
    (hx : t x ≠ BoolSeq.zero) :
    d.finalMap x = t x := by
  have hNotR : (⟦x⟧ : SourceOrbitQuotient (n := n) G) ≠ d.r := by
    intro hxr
    have hRepZero :
        t (sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero := by
      rw [hxr]
      exact multiRootMixedZeroRoot_rep_zero
        (n := n) (t := t) hSym d.selectedOwner.1
    have hxZero :
        t x = BoolSeq.zero :=
      ((multiRootTopShoreBasePatch (n := n) (t := t) hSym).representativeZeroIff x).1
        hRepZero
    exact hx hxZero
  rw [d.finalMap_eq_baselineMap_of_not_r x hNotR]
  exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
    (n := n)
    (D := multiRootTopShoreBasePatch (n := n) (t := t) hSym)
    hx

/-- Canonical NN equations whose row or transported row lies on the selected
destination orbit that was previously modified in the top-pinned consumer. -/
def QAffectedNNOwner
    (d : Packet (n := n) (G := G) (t := t) hSym)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  let m := fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn ∧
    ((⟦m.row⟧ : SourceOrbitQuotient (n := n) G) = d.q ∨
      (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) = d.q)

noncomputable def nnFinalFailedEquation
    (d : Packet (n := n) (G := G) (t := t) hSym)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hNN :
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn) :
    FinalFailedEquation (n := n) G d.finalMap owner := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn hRowNonzero hTransportedNonzero =>
      refine
        { permutationOwner := m.owner
          permutationOwner_mem_overgroup := m.owner_mem
          permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
          row := m.row
          covariance_failure := ?_ }
      intro hCovariance
      apply m.failedEquation
      calc
        t m.transportedRow = d.finalMap m.transportedRow := by
          symm
          exact d.finalMap_eq_baseline_of_nonzero m.transportedRow hTransportedNonzero
        _ = (d.finalMap m.row).rightAct m.owner := by
          simpa [MinimalOwnerFailedEquation.transportedRow] using hCovariance
        _ = (t m.row).rightAct m.owner := by
          rw [d.finalMap_eq_baseline_of_nonzero m.row hRowNonzero]
  | zn hRowZero hTransportedNonzero =>
      exact False.elim <| by
        simp [fullOwnerUnarySelectorKind, hBranch] at hNN
  | nz hRowNonzero hTransportedZero =>
      exact False.elim <| by
        simp [fullOwnerUnarySelectorKind, hBranch] at hNN

noncomputable def qAffectedNNFinalFailedEquation
    (d : Packet (n := n) (G := G) (t := t) hSym)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hAffected : d.QAffectedNNOwner owner) :
    FinalFailedEquation (n := n) G d.finalMap owner :=
  d.nnFinalFailedEquation owner hAffected.1

noncomputable def centralFinalFailedEquation
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    FinalFailedEquation (n := n) G d.finalMap d.centralOwner := by
  let mixed : MultiRootMixedOwner (n := n) (t := t) hSym := d.selectedOwner.1
  change FinalFailedEquation (n := n) G d.finalMap mixed.1
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  refine
    { permutationOwner := m.owner
      permutationOwner_mem_overgroup := m.owner_mem
      permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
      row := m.row
      covariance_failure := ?_ }
  have hRootRepNeOne :
      d.finalMap (sourceOrbitRepresentative (n := n) G d.r) ≠ BoolSeq.one :=
    d.finalMap_apply_rep_r_nonTop
  have hDestinationRepOne :
      d.finalMap (sourceOrbitRepresentative (n := n) G d.q) = BoolSeq.one :=
    d.finalMap_apply_rep_q
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRowNonzero hTransportedNonzero =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRowZero hTransportedNonzero =>
      have hRootOrbit :
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) = d.r := by
        change
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) =
            multiRootMixedZeroRoot (n := n) (t := t) hSym mixed
        simp [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m]
      have hDestinationOrbit :
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) = d.q := by
        calc
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
              multiRootMixedDestination
                (n := n) (t := t) hSym mixed := by
            simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
              hBranch, m, MinimalOwnerFailedEquation.transportedRow]
          _ = d.q := d.selectedDestination_eq
      have hDestinationOrbit' :
          (⟦m.row.rightAct m.owner⟧ : SourceOrbitQuotient (n := n) G) = d.q := by
        simpa [MinimalOwnerFailedEquation.transportedRow] using hDestinationOrbit
      have hRootValueNeOne :
          d.finalMap m.row ≠ BoolSeq.one := by
        have hRootRepNeOne' :
            d.finalMap
                (sourceOrbitRepresentative (n := n) G
                  (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)) ≠
              BoolSeq.one := by
          simpa [hRootOrbit] using hRootRepNeOne
        exact
          map_apply_ne_one_of_rep_ne_one
            (f := d.finalMap) (x := m.row) hRootRepNeOne'
      have hDestinationValue :
          d.finalMap m.transportedRow = BoolSeq.one := by
        have hDestinationRepOne' :
            d.finalMap
                (sourceOrbitRepresentative (n := n) G
                  (⟦m.row.rightAct m.owner⟧ : SourceOrbitQuotient (n := n) G)) =
              BoolSeq.one := by
          simpa [hDestinationOrbit'] using hDestinationRepOne
        exact
          map_apply_eq_one_of_rep_eq_one
            (f := d.finalMap) (x := m.transportedRow) hDestinationRepOne'
      intro hCovariance
      apply hRootValueNeOne
      exact
        (rightAct_eq_one_iff (d.finalMap m.row) m.owner).1 <|
          calc
            (d.finalMap m.row).rightAct m.owner =
                d.finalMap m.transportedRow := by
              simpa [MinimalOwnerFailedEquation.transportedRow] using
                hCovariance.symm
            _ = BoolSeq.one := hDestinationValue
  | nz hRowNonzero hTransportedZero =>
      have hDestinationOrbit :
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) = d.q := by
        calc
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) =
              multiRootMixedDestination
                (n := n) (t := t) hSym mixed := by
            simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
              hBranch, m]
          _ = d.q := d.selectedDestination_eq
      have hRootOrbit :
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) = d.r := by
        change
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) =
            multiRootMixedZeroRoot (n := n) (t := t) hSym mixed
        simp [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m,
          MinimalOwnerFailedEquation.transportedRow]
      have hRootOrbit' :
          (⟦m.row.rightAct m.owner⟧ : SourceOrbitQuotient (n := n) G) = d.r := by
        simpa [MinimalOwnerFailedEquation.transportedRow] using hRootOrbit
      have hDestinationValue :
          d.finalMap m.row = BoolSeq.one := by
        have hDestinationRepOne' :
            d.finalMap
                (sourceOrbitRepresentative (n := n) G
                  (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)) =
              BoolSeq.one := by
          simpa [hDestinationOrbit] using hDestinationRepOne
        exact
          map_apply_eq_one_of_rep_eq_one
            (f := d.finalMap) (x := m.row) hDestinationRepOne'
      have hRootValueNeOne :
          d.finalMap m.transportedRow ≠ BoolSeq.one := by
        have hRootRepNeOne' :
            d.finalMap
                (sourceOrbitRepresentative (n := n) G
                  (⟦m.row.rightAct m.owner⟧ : SourceOrbitQuotient (n := n) G)) ≠
              BoolSeq.one := by
          simpa [hRootOrbit'] using hRootRepNeOne
        exact
          map_apply_ne_one_of_rep_ne_one
            (f := d.finalMap) (x := m.transportedRow) hRootRepNeOne'
      intro hCovariance
      apply hRootValueNeOne
      calc
        d.finalMap m.transportedRow = (d.finalMap m.row).rightAct m.owner := by
          simpa [MinimalOwnerFailedEquation.transportedRow] using hCovariance
        _ = BoolSeq.one := by rw [hDestinationValue, one_rightAct]

noncomputable def forall_finalFailedEquation
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G d.finalMap owner := by
  intro owner
  by_cases hCentral : owner = d.centralOwner
  · subst hCentral
    exact d.centralFinalFailedEquation
  · exact d.ledger.replay owner hCentral

theorem symm_eq
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    Sym d.finalMap.toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n) d.finalMap d.forall_finalFailedEquation

theorem fpfRepresentable
    (d : Packet (n := n) (G := G) (t := t) hSym) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n) d.finalMap d.forall_finalFailedEquation

end Packet

end TopPinnedFullSlabSwitch

end PermGroupBoolean.Q2fpf
