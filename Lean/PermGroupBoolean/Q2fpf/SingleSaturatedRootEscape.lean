import PermGroupBoolean.Q2fpf.SaturatedOwnerDisplacementGraph

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

section OrbitOverride

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- Constant-`1` local factor on any source orbit. -/
noncomputable def oneLocalFactor
    [NeZero n]
    (q : SourceOrbitQuotient (n := n) G) :
    LocalFactor (n := n) G q where
  target := BoolSeq.one
  nonzero := one_ne_zero (n := n)
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact one_rightAct σ

/-- Override one source-orbit coordinate in a global local-factor family. -/
noncomputable def orbitOverrideLocalFactorFamily
    (F : (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q)
    (q0 : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0) :
    (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q :=
  by
    classical
    intro q
    by_cases hq : q = q0
    · subst hq
      exact b
    · exact F q

@[simp] theorem orbitOverrideLocalFactorFamily_apply_self
    (F : (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q)
    (q0 : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0) :
    orbitOverrideLocalFactorFamily (n := n) F q0 b q0 = b := by
  classical
  simp [orbitOverrideLocalFactorFamily]

@[simp] theorem orbitOverrideLocalFactorFamily_apply_of_ne
    (F : (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q)
    (q0 q : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0)
    (hq : q ≠ q0) :
    orbitOverrideLocalFactorFamily (n := n) F q0 b q = F q := by
  classical
  simp [orbitOverrideLocalFactorFamily, hq]

/-- General orbit override on an arbitrary nowhere-zero `G`-map.
This works for any source orbit, including nonzero source orbits. -/
noncomputable def overrideNowhereZeroGMapAtOrbit
    (t : NowhereZeroGMap G)
    (q0 : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0) :
    NowhereZeroGMap G :=
  (commonPunctureOrbitwiseParametrization (n := n) G).symm
    (orbitOverrideLocalFactorFamily (n := n)
      (commonPunctureOrbitwiseParametrization (n := n) G t) q0 b)

@[simp] theorem commonPunctureOrbitwiseParametrization_overrideNowhereZeroGMapAtOrbit
    (t : NowhereZeroGMap G)
    (q0 : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0) :
    commonPunctureOrbitwiseParametrization (n := n) G
      (overrideNowhereZeroGMapAtOrbit (n := n) t q0 b) =
        orbitOverrideLocalFactorFamily (n := n)
          (commonPunctureOrbitwiseParametrization (n := n) G t) q0 b := by
  simp [overrideNowhereZeroGMapAtOrbit]

private theorem commonPuncture_target_eq_apply_rep
    (t : NowhereZeroGMap G)
    (q : SourceOrbitQuotient (n := n) G) :
    (commonPunctureOrbitwiseParametrization (n := n) G t q).target =
      t (sourceOrbitRepresentative (n := n) G q) := by
  rfl

@[simp] theorem overrideNowhereZeroGMapAtOrbit_apply_rep_self
    (t : NowhereZeroGMap G)
    (q0 : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0) :
    overrideNowhereZeroGMapAtOrbit (n := n) t q0 b
      (sourceOrbitRepresentative (n := n) G q0) = b.target := by
  have hFamily :
      commonPunctureOrbitwiseParametrization (n := n) G
        (overrideNowhereZeroGMapAtOrbit (n := n) t q0 b) q0 = b := by
    simpa using congrArg
      (fun F => F q0)
      (commonPunctureOrbitwiseParametrization_overrideNowhereZeroGMapAtOrbit
        (n := n) (G := G) t q0 b)
  calc
    overrideNowhereZeroGMapAtOrbit (n := n) t q0 b
        (sourceOrbitRepresentative (n := n) G q0)
        =
          (commonPunctureOrbitwiseParametrization (n := n) G
            (overrideNowhereZeroGMapAtOrbit (n := n) t q0 b) q0).target := by
              symm
              exact commonPuncture_target_eq_apply_rep
                (n := n)
                (t := overrideNowhereZeroGMapAtOrbit (n := n) t q0 b)
                q0
    _ = b.target := by simpa [hFamily]

@[simp] theorem overrideNowhereZeroGMapAtOrbit_apply_rep_of_ne
    (t : NowhereZeroGMap G)
    (q0 q : SourceOrbitQuotient (n := n) G)
    (b : LocalFactor (n := n) G q0)
    (hq : q ≠ q0) :
    overrideNowhereZeroGMapAtOrbit (n := n) t q0 b
      (sourceOrbitRepresentative (n := n) G q) =
        t (sourceOrbitRepresentative (n := n) G q) := by
  have hFamily :
      commonPunctureOrbitwiseParametrization (n := n) G
        (overrideNowhereZeroGMapAtOrbit (n := n) t q0 b) q =
      commonPunctureOrbitwiseParametrization (n := n) G t q := by
    have hEq :=
      commonPunctureOrbitwiseParametrization_overrideNowhereZeroGMapAtOrbit
        (n := n) (G := G) t q0 b
    have hAtQ := congrArg (fun F => F q) hEq
    simpa [orbitOverrideLocalFactorFamily_apply_of_ne (n := n) (G := G) _ q0 q b hq] using hAtQ
  calc
    overrideNowhereZeroGMapAtOrbit (n := n) t q0 b
        (sourceOrbitRepresentative (n := n) G q)
        =
          (commonPunctureOrbitwiseParametrization (n := n) G
            (overrideNowhereZeroGMapAtOrbit (n := n) t q0 b) q).target := by
              symm
              exact commonPuncture_target_eq_apply_rep
                (n := n)
                (t := overrideNowhereZeroGMapAtOrbit (n := n) t q0 b)
                q
    _ =
          (commonPunctureOrbitwiseParametrization (n := n) G t q).target := by
            simpa [hFamily]
    _ = t (sourceOrbitRepresentative (n := n) G q) := by
          exact commonPuncture_target_eq_apply_rep (n := n) (t := t) q

end OrbitOverride

section SingleSaturatedRootEscape

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable (hSym : Sym t = G)
variable (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)

noncomputable def singleRootAssignment
    [NeZero n]
    (a : LocalFactor (n := n) G q.1) :
    ZeroOrbitAssignment (n := n) (G := G) t :=
  by
    classical
    intro q'
    by_cases hqq : q' = q
    · subst hqq
      exact a
    · exact oneLocalFactor (n := n) (G := G) q'.1

noncomputable def singleRootPatchedData
    [NeZero n]
    (a : LocalFactor (n := n) G q.1) :
    VariableZeroPatchData (n := n) G t :=
  zeroOrbitAssignmentPatch
    (n := n)
    (t := t)
    (isGMap_of_Sym_eq hSym)
    (singleRootAssignment (n := n) (G := G) (t := t) (q := q) a)

noncomputable def singleRootPatchedMap
    [NeZero n]
    (a : LocalFactor (n := n) G q.1) :
    NowhereZeroGMap G :=
  variableZeroPatchNowhereZeroGMap
    (singleRootPatchedData (n := n) (G := G) (t := t) hSym q a)

theorem singleRootPatchedData_root_pin
    [NeZero n]
    (a : LocalFactor (n := n) G q.1) :
    (singleRootPatchedData (n := n) (G := G) (t := t) hSym q a).zeroOrbitLocalFactor
      q.1 q.2 = a := by
  classical
  change
    singleRootAssignment (n := n) (G := G) (t := t) (q := q) a q = a
  simp [singleRootAssignment]

@[simp] theorem singleRootPatchedMap_apply_rep_root
    [NeZero n]
    (a : LocalFactor (n := n) G q.1) :
    singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
      (sourceOrbitRepresentative (n := n) G q.1) = a.target := by
  let D :=
    singleRootPatchedData (n := n) (G := G) (t := t) hSym q a
  calc
    singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
        (sourceOrbitRepresentative (n := n) G q.1)
        = (D.localFactorFamily q.1).target := by
            simpa [singleRootPatchedMap, D] using
              variableZeroPatchNowhereZeroGMap_apply_rep (n := n) D q.1
    _ = (D.zeroOrbitLocalFactor q.1 q.2).target := by
          exact congrArg LocalFactor.target
            (VariableZeroPatchData.localFactorFamily_of_rep_zero
              (n := n) D q.2)
    _ = a.target := by
          simpa [D] using congrArg LocalFactor.target
            (singleRootPatchedData_root_pin (n := n) (G := G) (t := t) hSym q a)

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  have h := congrArg (fun z => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

theorem mergeWitness_representative_equation_of_isGMap
    {H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    {f : BoolSeq n → BoolSeq n}
    (hG : IsGMap G f)
    (hH : IsGMap H f) :
    f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
      mergeTransportAlongWitness (n := n) w
        (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
  have hSource :
      f w.source =
        (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))).rightAct
          (w.sourceTransporter : Equiv.Perm (Fin n)) := by
    calc
      f w.source =
          f ((sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)).rightAct
            (w.sourceTransporter : Equiv.Perm (Fin n))) := by
              rw [w.sourceTransporter_spec]
      _ =
          (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))).rightAct
            (w.sourceTransporter : Equiv.Perm (Fin n)) := by
              exact hG _ (w.sourceTransporter).property _
  have hRep :
      f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
        (f (w.source.rightAct w.sigma)).rightAct
          (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := by
    calc
      f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w)) =
          f ((w.source.rightAct w.sigma).rightAct
              (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))) := by
                rw [w.imageRepresentativeTransporter_spec]
      _ =
          (f (w.source.rightAct w.sigma)).rightAct
            (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := by
              exact hG _ (w.imageRepresentativeTransporter).property _
  calc
    f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w))
        =
          (f (w.source.rightAct w.sigma)).rightAct
            (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := hRep
    _ =
          (((f w.source).rightAct w.sigma).rightAct
            (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))) := by
              rw [hH w.sigma w.sigma_mem w.source]
    _ =
          mergeTransportAlongWitness (n := n) w
            (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))) := by
              simp [mergeTransportAlongWitness, hSource]

variable {hSat :
  fullOwnerUnarySelectorMixedForbiddenFactorsAt
      (n := n) (t := t) hSym q = Finset.univ}
variable (bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat)

theorem graphRepresentativeEquation_of_isGMap
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1)
    {f : BoolSeq n → BoolSeq n}
    (hG : IsGMap G f)
    (hOwner : IsGMap (bank.ownerOf e).1 f) :
    f (sourceOrbitRepresentative (n := n) G (g.destination e)) =
      g.transport e
        (f (sourceOrbitRepresentative (n := n) G q.1)) := by
  let w := (bank.entryOf e).companion.witness
  have hOwner' : IsGMap (bank.entryOf e).owner.1 f := by
    simpa [bank.ownerOf_eq] using hOwner
  have hCompRoot :
      (bank.entryOf e).companion.root = q.1 := by
    simpa [SaturatedOwnerDisplacementGraph.graphSource] using
      SaturatedOwnerDisplacementGraph.actualEntry_companion_root_eq_graphSource
        (n := n) (bank := bank) g e
  have hDest := g.destination_eq_other_end e
  have hTransport := g.transport_eq_orientation e
  have hRoot := (bank.entryOf e).companion.orientationRoot
  have hOrientProv := (bank.entryOf e).orientation_provenance
  rw [← hOrientProv] at hRoot
  cases hOrient : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      have hRootQ :
          q.1 = mergeWitnessQ1 w := by
        simpa [w] using hCompRoot.symm.trans (by simpa [hOrient] using hRoot)
      have hEq :=
        mergeWitness_representative_equation_of_isGMap
          (n := n)
          (G := G)
          (w := w)
          hG hOwner'
      simp [hOrient] at hDest hTransport
      rw [hDest, hTransport]
      simpa [w, hRootQ] using hEq
  | q1NonzeroQ2Zero d =>
      have hRootQ :
          q.1 = mergeWitnessQ2 w := by
        simpa [w] using hCompRoot.symm.trans (by simpa [hOrient] using hRoot)
      have hEq :=
        mergeWitness_representative_equation_of_isGMap
          (n := n)
          (G := G)
          (w := w)
          hG hOwner'
      have hEq' :
          f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) =
            (mergeTransportAlongWitnessEquiv (n := n) w).symm
              (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w))) := by
        have hBackward :
            f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)) =
              (mergeTransportAlongWitnessEquiv (n := n) w).symm
                (mergeTransportAlongWitness (n := n) w
                  (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))) := by
          simpa [mergeTransportAlongWitnessEquiv_apply] using
            ((mergeTransportAlongWitnessEquiv (n := n) w).symm_apply_apply
              (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))).symm
        calc
          f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w))
              =
                (mergeTransportAlongWitnessEquiv (n := n) w).symm
                  (mergeTransportAlongWitness (n := n) w
                    (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 w)))) := hBackward
          _ =
                (mergeTransportAlongWitnessEquiv (n := n) w).symm
                  (f (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 w))) := by
                    rw [hEq.symm]
      simp [hOrient] at hDest hTransport
      rw [hDest, hTransport]
      simpa [w, hRootQ] using hEq'

theorem destination_rep_nonzero
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    t (sourceOrbitRepresentative (n := n) G (g.destination e)) ≠ BoolSeq.zero := by
  rw [SaturatedOwnerDisplacementGraph.actualDestination_eq_transport bank g e]
  exact (SaturatedOwnerDisplacementGraph.transport_nonzero_iff
    (n := n) (bank := bank) g e e.target).2 e.nonzero

theorem SaturatedOwnerDisplacementGraph.transport_one
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    g.transport e BoolSeq.one = BoolSeq.one := by
  have hTransport := g.transport_eq_orientation e
  cases hOrientation : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [hOrientation] at hTransport
      rw [hTransport]
      simp [mergeTransportAlongWitness, one_rightAct]
  | q1NonzeroQ2Zero d =>
      simp [hOrientation] at hTransport
      rw [hTransport]
      apply (mergeTransportAlongWitnessEquiv
        (bank.entryOf e).companion.witness).injective
      simp [mergeTransportAlongWitness, one_rightAct]

theorem destination_representative_nonzero
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    sourceOrbitRepresentative (n := n) G (g.destination e) ≠ BoolSeq.zero := by
  have hDestination := g.destination_eq_other_end e
  cases hOrientation : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [hOrientation] at hDestination
      rw [hDestination]
      exact (bank.entryOf e).companion.witness.sourceOrbitRepresentative_q2_ne_zero
  | q1NonzeroQ2Zero d =>
      simp [hOrientation] at hDestination
      rw [hDestination]
      exact (bank.entryOf e).companion.witness.sourceOrbitRepresentative_q1_ne_zero

theorem destination_representative_ne_one
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    sourceOrbitRepresentative (n := n) G (g.destination e) ≠ BoolSeq.one := by
  have hDestination := g.destination_eq_other_end e
  cases hOrientation : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [hOrientation] at hDestination
      rw [hDestination]
      exact (bank.entryOf e).companion.witness.sourceOrbitRepresentative_q2_ne_one
  | q1NonzeroQ2Zero d =>
      simp [hOrientation] at hDestination
      rw [hDestination]
      exact (bank.entryOf e).companion.witness.sourceOrbitRepresentative_q1_ne_one

theorem destination_ne_root
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    g.destination e ≠ q.1 := by
  intro hEq
  have hNonzero := destination_rep_nonzero
    (n := n) (G := G) (t := t) (hSym := hSym)
    (q := q) (bank := bank) g e
  have hZero :
      t (sourceOrbitRepresentative (n := n) G (g.destination e)) = BoolSeq.zero := by
    simpa [hEq] using q.2
  exact hNonzero hZero

noncomputable def singleRootCompanionOverrideMap
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (b : LocalFactor (n := n) G (g.destination a)) :
    NowhereZeroGMap G :=
  overrideNowhereZeroGMapAtOrbit (n := n)
    (singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a)
    (g.destination a)
    b

@[simp] theorem singleRootCompanionOverrideMap_apply_rep_destination
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (b : LocalFactor (n := n) G (g.destination a)) :
    singleRootCompanionOverrideMap
      (n := n) (G := G) (t := t) hSym q bank g a b
      (sourceOrbitRepresentative (n := n) G (g.destination a)) = b.target := by
  simp [singleRootCompanionOverrideMap]

@[simp] theorem singleRootCompanionOverrideMap_apply_rep_root
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (b : LocalFactor (n := n) G (g.destination a)) :
    singleRootCompanionOverrideMap
      (n := n) (G := G) (t := t) hSym q bank g a b
      (sourceOrbitRepresentative (n := n) G q.1) = a.target := by
  have hNe : q.1 ≠ g.destination a := by
    exact (destination_ne_root
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a).symm
  calc
    singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b
        (sourceOrbitRepresentative (n := n) G q.1)
        =
          singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
            (sourceOrbitRepresentative (n := n) G q.1) := by
              simpa [singleRootCompanionOverrideMap] using
                overrideNowhereZeroGMapAtOrbit_apply_rep_of_ne
                  (n := n)
                  (G := G)
                  (singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a)
                  (g.destination a)
                  q.1
                  b
                  hNe
    _ = a.target := singleRootPatchedMap_apply_rep_root
      (n := n) (G := G) (t := t) hSym q a

theorem not_isGMap_ownerOf_edge
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (b : LocalFactor (n := n) G (g.destination a))
    (hb : b.target ≠ g.transport a a.target) :
    ¬ IsGMap (bank.ownerOf a).1
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b).toFun := by
  intro hOwner
  have hEq :=
    graphRepresentativeEquation_of_isGMap
      (n := n) (G := G) (t := t) (hSym := hSym) (q := q)
      (bank := bank) g a
      (hG := (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b).isGMap)
      hOwner
  have hDest :
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b)
        (sourceOrbitRepresentative (n := n) G (g.destination a)) = b.target :=
    singleRootCompanionOverrideMap_apply_rep_destination
      (n := n) (G := G) (t := t) (hSym := hSym) (q := q) (bank := bank) g a b
  have hRoot :
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b)
        (sourceOrbitRepresentative (n := n) G q.1) = a.target :=
    singleRootCompanionOverrideMap_apply_rep_root
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a b
  apply hb
  calc
    b.target =
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b)
        (sourceOrbitRepresentative (n := n) G (g.destination a)) := hDest.symm
    _ = g.transport a
          ((singleRootCompanionOverrideMap
            (n := n) (G := G) (t := t) hSym q bank g a b)
            (sourceOrbitRepresentative (n := n) G q.1)) := hEq
    _ = g.transport a a.target := by simp [hRoot]

noncomputable def destinationForbiddenTargets
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1) :
    Finset (BoolSeq n) := by
  classical
  exact
    insert (g.transport a a.target)
      (((Finset.univ : Finset (LocalFactor (n := n) G q.1)).filter
          (fun a' => a' ≠ a ∧ g.destination a' = g.destination a)).image
        (fun a' => g.transport a' a.target))

theorem mem_destinationForbiddenTargets_self
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1) :
    g.transport a a.target ∈
      destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym) (q := q) (bank := bank) g a := by
  classical
  simp [destinationForbiddenTargets]

theorem mem_destinationForbiddenTargets_transport_of_destination_eq
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a a' : LocalFactor (n := n) G q.1)
    (hDest : g.destination a' = g.destination a) :
    g.transport a' a.target ∈
      destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym) (q := q) (bank := bank) g a := by
  classical
  by_cases ha' : a' = a
  · subst a'
    exact mem_destinationForbiddenTargets_self
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a
  · refine Finset.mem_insert.mpr <| Or.inr ?_
    refine Finset.mem_image.mpr ?_
    refine ⟨a', Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ a', ha', hDest⟩

theorem transport_oneLocalFactor_target_eq_one
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a' : LocalFactor (n := n) G q.1)
    (_hDestination :
      g.destination a' =
        g.destination (oneLocalFactor (n := n) (G := G) q.1)) :
    g.transport a'
        (oneLocalFactor (n := n) (G := G) q.1).target = BoolSeq.one := by
  simpa [oneLocalFactor] using
    SaturatedOwnerDisplacementGraph.transport_one
      (n := n) (hSym := hSym) (q := q) (bank := bank) g a'

theorem destinationForbiddenTargets_oneLocalFactor_eq_singleton
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank) :
    destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g
        (oneLocalFactor (n := n) (G := G) q.1) =
      {BoolSeq.one} := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    rw [destinationForbiddenTargets] at hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · apply Finset.mem_singleton.mpr
      calc
        x = g.transport
            (oneLocalFactor (n := n) (G := G) q.1) BoolSeq.one := by
              simpa [oneLocalFactor] using hx
        _ = BoolSeq.one :=
          SaturatedOwnerDisplacementGraph.transport_one
            (n := n) (hSym := hSym) (q := q) (bank := bank) g
            (oneLocalFactor (n := n) (G := G) q.1)
    · rcases Finset.mem_image.mp hx with ⟨a', ha', rfl⟩
      rcases Finset.mem_filter.mp ha' with ⟨-, -, hDestination⟩
      exact Finset.mem_singleton.mpr <|
        transport_oneLocalFactor_target_eq_one
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g a' hDestination
  · intro x hx
    have hxOne : x = BoolSeq.one := Finset.mem_singleton.mp hx
    subst x
    rw [destinationForbiddenTargets]
    exact Finset.mem_insert.mpr <| Or.inl <| by
      simpa [oneLocalFactor] using
        (SaturatedOwnerDisplacementGraph.transport_one
          (n := n) (hSym := hSym) (q := q) (bank := bank) g
          (oneLocalFactor (n := n) (G := G) q.1)).symm

theorem destinationForbiddenTargets_card_lt_localFactor_topEdge
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank) :
    (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g
        (oneLocalFactor (n := n) (G := G) q.1)).card <
      Fintype.card
        (LocalFactor (n := n) G
          (g.destination (oneLocalFactor (n := n) (G := G) q.1))) := by
  rw [destinationForbiddenTargets_oneLocalFactor_eq_singleton
    (n := n) (G := G) (t := t) (hSym := hSym)
    (q := q) (bank := bank) g]
  have hThree :
      3 ≤ Fintype.card
        (LocalFactor (n := n) G
          (g.destination (oneLocalFactor (n := n) (G := G) q.1))) :=
    three_le_card_localFactor_of_nonendpoint
      (n := n) G
      (g.destination (oneLocalFactor (n := n) (G := G) q.1))
      (destination_representative_nonzero
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g
        (oneLocalFactor (n := n) (G := G) q.1))
      (destination_representative_ne_one
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g
        (oneLocalFactor (n := n) (G := G) q.1))
  simpa using lt_of_lt_of_le (by decide : 1 < 3) hThree

theorem not_isGMap_ownerOf_other_edge
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (b : LocalFactor (n := n) G (g.destination a))
    (a' : LocalFactor (n := n) G q.1)
    (ha' : a' ≠ a)
    (hbForbidden :
      b.target ∉
        destinationForbiddenTargets
          (n := n) (G := G) (t := t) (hSym := hSym) (q := q) (bank := bank) g a) :
    ¬ IsGMap (bank.ownerOf a').1
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b).toFun := by
  intro hOwner
  have hEq :=
    graphRepresentativeEquation_of_isGMap
      (n := n) (G := G) (t := t) (hSym := hSym) (q := q)
      (bank := bank) g a'
      (hG := (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b).isGMap)
      hOwner
  have hRoot :
      (singleRootCompanionOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a b)
        (sourceOrbitRepresentative (n := n) G q.1) = a.target :=
    singleRootCompanionOverrideMap_apply_rep_root
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a b
  by_cases hDestEq : g.destination a' = g.destination a
  · have hDestVal :
        (singleRootCompanionOverrideMap
          (n := n) (G := G) (t := t) hSym q bank g a b)
          (sourceOrbitRepresentative (n := n) G (g.destination a')) = b.target := by
      simpa [hDestEq] using
        (singleRootCompanionOverrideMap_apply_rep_destination
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g a b)
    have hEqAtDest : b.target = g.transport a' a.target := by
      calc
        b.target =
          (singleRootCompanionOverrideMap
            (n := n) (G := G) (t := t) hSym q bank g a b)
            (sourceOrbitRepresentative (n := n) G (g.destination a')) := hDestVal.symm
        _ = g.transport a'
              ((singleRootCompanionOverrideMap
                (n := n) (G := G) (t := t) hSym q bank g a b)
                (sourceOrbitRepresentative (n := n) G q.1)) := hEq
        _ = g.transport a' a.target := by simp [hRoot]
    have hForbidden :
        g.transport a' a.target ∈
          destinationForbiddenTargets
            (n := n) (G := G) (t := t) (hSym := hSym)
            (q := q) (bank := bank) g a :=
      mem_destinationForbiddenTargets_transport_of_destination_eq
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a a' hDestEq
    have hbMem :
        b.target ∈
          destinationForbiddenTargets
            (n := n) (G := G) (t := t) (hSym := hSym)
            (q := q) (bank := bank) g a := by
      simpa [hEqAtDest] using hForbidden
    exact hbForbidden hbMem
  · have hDestFinal :
        (singleRootCompanionOverrideMap
          (n := n) (G := G) (t := t) hSym q bank g a b)
          (sourceOrbitRepresentative (n := n) G (g.destination a')) =
        singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
          (sourceOrbitRepresentative (n := n) G (g.destination a')) := by
      simpa [singleRootCompanionOverrideMap] using
        overrideNowhereZeroGMapAtOrbit_apply_rep_of_ne
          (n := n)
          (G := G)
          (singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a)
          (g.destination a)
          (g.destination a')
          b
          hDestEq
    have hDestTNonzero :
        t (sourceOrbitRepresentative (n := n) G (g.destination a')) ≠ BoolSeq.zero :=
      destination_rep_nonzero
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a'
    have hPatchedDest :
        singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
          (sourceOrbitRepresentative (n := n) G (g.destination a')) =
        t (sourceOrbitRepresentative (n := n) G (g.destination a')) := by
      exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
        (n := n)
        (D := singleRootPatchedData (n := n) (G := G) (t := t) hSym q a)
        hDestTNonzero
    have hBaseDest :
        t (sourceOrbitRepresentative (n := n) G (g.destination a')) =
          g.transport a' a'.target :=
      SaturatedOwnerDisplacementGraph.actualDestination_eq_transport
        bank g a'
    have hTransportEq :
        g.transport a' a.target = g.transport a' a'.target := by
      calc
        g.transport a' a.target =
          g.transport a'
            ((singleRootCompanionOverrideMap
              (n := n) (G := G) (t := t) hSym q bank g a b)
              (sourceOrbitRepresentative (n := n) G q.1)) := by
                simp [hRoot]
        _ =
          (singleRootCompanionOverrideMap
            (n := n) (G := G) (t := t) hSym q bank g a b)
            (sourceOrbitRepresentative (n := n) G (g.destination a')) := hEq.symm
        _ =
          singleRootPatchedMap (n := n) (G := G) (t := t) hSym q a
            (sourceOrbitRepresentative (n := n) G (g.destination a')) := hDestFinal
        _ =
          t (sourceOrbitRepresentative (n := n) G (g.destination a')) := hPatchedDest
        _ = g.transport a' a'.target := hBaseDest
    have hInjectiveTransport :
        Function.Injective (g.transport a') := (SaturatedOwnerDisplacementGraph.transport_bijective
          (n := n) (bank := bank) g a').injective
    have hEqTarget : a.target = a'.target := hInjectiveTransport hTransportEq
    have haEq : a' = a := LocalFactor.ext hEqTarget.symm
    exact ha' haEq

private theorem exists_localFactor_target_avoiding_finset
    {q0 : SourceOrbitQuotient (n := n) G}
    (forbidden : Finset (BoolSeq n))
    (hCard : forbidden.card < Fintype.card (LocalFactor (n := n) G q0)) :
    ∃ b : LocalFactor (n := n) G q0,
      b.target ∉ forbidden := by
  classical
  by_contra hNo
  have hAll :
      ∀ b : LocalFactor (n := n) G q0,
        b.target ∈ forbidden := by
    intro b
    by_contra hb
    exact hNo ⟨b, hb⟩
  let allTargets : Finset (BoolSeq n) :=
    (Finset.univ : Finset (LocalFactor (n := n) G q0)).image
      (fun b => b.target)
  have hTargetsSubset : allTargets ⊆ forbidden := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, -, rfl⟩
    exact hAll b
  have hTargetInj :
      Function.Injective (fun b : LocalFactor (n := n) G q0 => b.target) := by
    intro b₁ b₂ hEq
    exact LocalFactor.ext hEq
  have hCardLe : Fintype.card (LocalFactor (n := n) G q0) ≤ forbidden.card := by
    calc
      Fintype.card (LocalFactor (n := n) G q0) =
          allTargets.card := by
            dsimp [allTargets]
            rw [Finset.card_image_of_injective]
            · simp
            · exact hTargetInj
      _ ≤ forbidden.card := Finset.card_le_card hTargetsSubset
  exact (not_le_of_gt hCard) hCardLe

noncomputable def autoDestinationFactor
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a))) :
    LocalFactor (n := n) G (g.destination a) :=
  Classical.choose
    (exists_localFactor_target_avoiding_finset
      (n := n) (G := G)
      (q0 := g.destination a)
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a)
      hCard)

theorem autoDestinationFactor_target_not_mem_destinationForbiddenTargets
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a))) :
    (autoDestinationFactor
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard).target ∉
        destinationForbiddenTargets
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g a :=
  (Classical.choose_spec
    (exists_localFactor_target_avoiding_finset
      (n := n) (G := G)
      (q0 := g.destination a)
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a)
      hCard))

theorem autoDestinationFactor_ne_transport
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a))) :
    (autoDestinationFactor
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard).target ≠
        g.transport a a.target := by
  intro hEq
  have hAvoid :=
    autoDestinationFactor_target_not_mem_destinationForbiddenTargets
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard
  have hMem :
      g.transport a a.target ∈
        destinationForbiddenTargets
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g a :=
    mem_destinationForbiddenTargets_self
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a
  exact hAvoid (by simpa [hEq] using hMem)

noncomputable def singleRootCompanionAutoOverrideMap
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a))) :
    NowhereZeroGMap G :=
  singleRootCompanionOverrideMap
    (n := n) (G := G) (t := t) hSym q bank g a
    (autoDestinationFactor
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard)

theorem not_isGMap_owner_in_range
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a)))
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hOwnerRange : owner ∈ Set.range bank.ownerOf) :
    ¬ IsGMap owner.1
      (singleRootCompanionAutoOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a hCard).toFun := by
  let b : LocalFactor (n := n) G (g.destination a) :=
    autoDestinationFactor
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard
  have hbForbidden :
      b.target ∉
        destinationForbiddenTargets
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g a :=
    autoDestinationFactor_target_not_mem_destinationForbiddenTargets
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard
  have hbTransport : b.target ≠ g.transport a a.target :=
    autoDestinationFactor_ne_transport
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard
  rcases hOwnerRange with ⟨a', rfl⟩
  by_cases ha' : a' = a
  · subst a'
    exact not_isGMap_ownerOf_edge
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a b hbTransport
  · exact not_isGMap_ownerOf_other_edge
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a b a' ha' hbForbidden

theorem symm_eq_of_ownerOf_range_univ
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a)))
    (hRange : Set.range bank.ownerOf = Set.univ) :
    Sym
      (singleRootCompanionAutoOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a hCard).toFun = G := by
  apply (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
    (n := n)
    (G := G)
    (t := singleRootCompanionAutoOverrideMap
      (n := n) (G := G) (t := t) hSym q bank g a hCard)).1
  intro hMem
  rcases
      (mem_minimalProperOvergroupEventUnion_iff
        (n := n)
        (G := G)
        (t := singleRootCompanionAutoOverrideMap
          (n := n) (G := G) (t := t) hSym q bank g a hCard)).1 hMem with
    ⟨H, hHmin, hEvent⟩
  let owner : FullOwnerUnarySelectorOwner (n := n) G :=
    ⟨H, (mem_fullOwnerUnarySelectorInventory_iff
      (n := n) (G := G) (H := H)).2 hHmin⟩
  have hOwnerRange : owner ∈ Set.range bank.ownerOf := by
    rw [hRange]
    simp
  exact
    (not_isGMap_owner_in_range
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g a hCard owner hOwnerRange) hEvent

theorem fpfRepresentable_of_ownerOf_range_univ
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (a : LocalFactor (n := n) G q.1)
    (hCard :
      (destinationForbiddenTargets
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a).card <
          Fintype.card (LocalFactor (n := n) G (g.destination a)))
    (hRange : Set.range bank.ownerOf = Set.univ) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact
    ⟨⟨singleRootCompanionAutoOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g a hCard,
      symm_eq_of_ownerOf_range_univ
        (n := n) (G := G) (t := t) (hSym := hSym)
        (q := q) (bank := bank) g a hCard hRange⟩⟩

theorem symm_eq_of_ownerOf_range_univ_topEdge
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (hRange : Set.range bank.ownerOf = Set.univ) :
    Sym
      (singleRootCompanionAutoOverrideMap
        (n := n) (G := G) (t := t) hSym q bank g
        (oneLocalFactor (n := n) (G := G) q.1)
        (destinationForbiddenTargets_card_lt_localFactor_topEdge
          (n := n) (G := G) (t := t) (hSym := hSym)
          (q := q) (bank := bank) g)).toFun = G :=
  symm_eq_of_ownerOf_range_univ
    (n := n) (G := G) (t := t) (hSym := hSym)
    (q := q) (bank := bank) g
    (oneLocalFactor (n := n) (G := G) q.1)
    (destinationForbiddenTargets_card_lt_localFactor_topEdge
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g)
    hRange

theorem fpfRepresentable_of_ownerOf_range_univ_topEdge
    [NeZero n]
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (hRange : Set.range bank.ownerOf = Set.univ) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_ownerOf_range_univ
    (n := n) (G := G) (t := t) (hSym := hSym)
    (q := q) (bank := bank) g
    (oneLocalFactor (n := n) (G := G) q.1)
    (destinationForbiddenTargets_card_lt_localFactor_topEdge
      (n := n) (G := G) (t := t) (hSym := hSym)
      (q := q) (bank := bank) g)
    hRange

end SingleSaturatedRootEscape

end PermGroupBoolean.Q2fpf
