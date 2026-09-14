import Mathlib.Data.List.Nodup
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.DepthTwoCriticalPacketAnchorEscape
import PermGroupBoolean.Q2fpf.NonemptyTraceMixedLiteral
import PermGroupBoolean.Q2fpf.ZeroTypeMergeGlobalRouter

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private abbrev FixedTargetFamily
    {G : Subgroup (Equiv.Perm (Fin n))} :=
  (q : SourceOrbitQuotient (n := n) G) →
    FixedTargets G (sourceOrbitRepresentative (n := n) G q)

private noncomputable def fixedTargetFamilyValue
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : FixedTargetFamily (n := n) (G := G))
    (x : BoolSeq n) : BoolSeq n :=
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  (sourceOrbitLabelOfFixedTarget (F q)).label x

private theorem fixedTargetFamily_target_congr
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : FixedTargetFamily (n := n) (G := G))
    {q₁ q₂ : SourceOrbitQuotient (n := n) G}
    (h : q₁ = q₂) :
    (F q₁).1 = (F q₂).1 := by
  cases h
  rfl

private theorem fixedTargetFamilyValue_apply_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : FixedTargetFamily (n := n) (G := G))
    (q : SourceOrbitQuotient (n := n) G) :
    fixedTargetFamilyValue (n := n) F
      (sourceOrbitRepresentative (n := n) G q) = (F q).1 := by
  have hq :
      (⟦sourceOrbitRepresentative (n := n) G q⟧ :
          SourceOrbitQuotient (n := n) G) = q :=
    sourceOrbitRepresentative_mk (n := n) G q
  have hSelf :
      (sourceOrbitLabelOfFixedTarget
        (F (⟦sourceOrbitRepresentative (n := n) G q⟧ :
          SourceOrbitQuotient (n := n) G))).label
          (sourceOrbitRepresentative (n := n) G q) =
        (F (⟦sourceOrbitRepresentative (n := n) G q⟧ :
          SourceOrbitQuotient (n := n) G)).1 := by
    simpa using
      sourceOrbitLabelOfFixedTarget_apply_self
        (t := F (⟦sourceOrbitRepresentative (n := n) G q⟧ :
          SourceOrbitQuotient (n := n) G))
  have hF :
      (F (⟦sourceOrbitRepresentative (n := n) G q⟧ :
        SourceOrbitQuotient (n := n) G)).1 = (F q).1 := by
    exact fixedTargetFamily_target_congr (n := n) F hq
  exact hSelf.trans hF

private theorem fixedTargetFamilyValue_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (F : FixedTargetFamily (n := n) (G := G)) :
    IsGMap G (fixedTargetFamilyValue (n := n) F) := by
  intro σ hσ x
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  let σG : G := ⟨σ, hσ⟩
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  have hx :
      x = (sourceOrbitRepresentative (n := n) G q).rightAct
        (τ : Equiv.Perm (Fin n)) := by
    simpa [q] using hτ.symm
  have hxσ :
      x.rightAct σ =
        (sourceOrbitRepresentative (n := n) G q).rightAct
          ((τ * σG : G) : Equiv.Perm (Fin n)) := by
    calc
      x.rightAct σ =
          ((sourceOrbitRepresentative (n := n) G q).rightAct
            (τ : Equiv.Perm (Fin n))).rightAct σ := by rw [hx]
      _ =
          (sourceOrbitRepresentative (n := n) G q).rightAct
            ((τ : Equiv.Perm (Fin n)) * σ) := by rw [BoolSeq.rightAct_mul]
      _ =
          (sourceOrbitRepresentative (n := n) G q).rightAct
            ((τ * σG : G) : Equiv.Perm (Fin n)) := rfl
  have hqσ :
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) = q := by
    simpa [q] using
      (Quotient.sound (sameGOrbit_symm (sameGOrbit_rightAct_self x hσ)) :
        (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
          (⟦x⟧ : SourceOrbitQuotient (n := n) G))
  have hLeft :
      fixedTargetFamilyValue (n := n) F (x.rightAct σ) =
        ((F (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)).1).rightAct
          ((τ * σG : G) : Equiv.Perm (Fin n)) := by
    have hxσ' :
        x.rightAct σ =
          (sourceOrbitRepresentative (n := n) G
            (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)).rightAct
              ((τ * σG : G) : Equiv.Perm (Fin n)) := by
      simpa [hqσ] using hxσ
    unfold fixedTargetFamilyValue
    simpa using
      sourceOrbitLabelOfFixedTarget_apply_of_witness
        (t := F (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G))
        hxσ'
  have hRight :
      fixedTargetFamilyValue (n := n) F x =
        ((F q).1).rightAct (τ : Equiv.Perm (Fin n)) := by
    unfold fixedTargetFamilyValue
    simpa using
      sourceOrbitLabelOfFixedTarget_apply_of_witness
        (t := F q) hx
  calc
    fixedTargetFamilyValue (n := n) F (x.rightAct σ)
        = ((F q).1).rightAct ((τ * σG : G) : Equiv.Perm (Fin n)) := by
            have hFσ :
                (F (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G)).1 =
                  (F q).1 := by
              exact fixedTargetFamily_target_congr (n := n) F hqσ
            exact hLeft.trans (by simp [hFσ])
    _ = (((F q).1).rightAct (τ : Equiv.Perm (Fin n))).rightAct σ := by
          change ((F q).1).rightAct ((τ : Equiv.Perm (Fin n)) * σ) =
            (((F q).1).rightAct (τ : Equiv.Perm (Fin n))).rightAct σ
          simp [BoolSeq.rightAct_mul]
    _ = (fixedTargetFamilyValue (n := n) F x).rightAct σ := by
          rw [hRight]
    _ = (fixedTargetFamilyValue (n := n) F x).rightAct σ := rfl

private theorem q_eq_of_val_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {q₁ q₂ : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (h : q₁.1 = q₂.1) :
    q₁ = q₂ := by
  cases q₁
  cases q₂
  cases h
  simp

private theorem zeroOrbitAssignment_target_congr
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q₁ q₂ : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (h : q₁ = q₂) :
    (a q₁).target = (a q₂).target := by
  cases h
  rfl

private theorem rep_zero_of_exists_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {q : SourceOrbitQuotient (n := n) G}
    (h :
      ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        qz ∈ earlier ∧ qz.1 = q) :
    t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero := by
  rcases h with ⟨qz, _, hq⟩
  simpa [hq] using qz.2

private theorem not_exists_earlier_of_not_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier) :
    ¬ ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        qz ∈ earlier ∧ qz.1 = q.1 := by
  intro h
  rcases h with ⟨qz, hqz, hVal⟩
  exact hq ((q_eq_of_val_eq hVal).symm ▸ hqz)

theorem not_mem_earlier_of_order_decomposition
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {order earlier suffix :
      List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hNodup : order.Nodup)
    (hOrder : order = earlier ++ q :: suffix) :
    q ∉ earlier := by
  subst hOrder
  have hNodup' : (earlier ++ q :: suffix).Nodup := by simpa using hNodup
  have hDisjoint : List.Disjoint earlier (q :: suffix) :=
    (List.nodup_append'.1 hNodup').2.2
  intro hMem
  exact hDisjoint hMem (by simp)

/-- Representative target family obtained by patching exactly the zero-orbits
listed in `earlier` and leaving every other source orbit at the old baseline
value of `t`. -/
noncomputable def prefixRebasedRepresentativeFixedTarget
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (q : SourceOrbitQuotient (n := n) G) :
    FixedTargets G (sourceOrbitRepresentative (n := n) G q) := by
  classical
  refine
    if h :
        ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
          qz ∈ earlier ∧ qz.1 = q then
      ?_ else ?_
  · refine ⟨(a (Classical.choose h)).target, ?_⟩
    intro σ hσ
    let qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t := Classical.choose h
    have hqz : qz ∈ earlier ∧ qz.1 = q := Classical.choose_spec h
    simpa [qz, hqz.2] using
      (a qz).fixedByRepresentativeStabilizer σ (by simpa [hqz.2] using hσ)
  · refine ⟨t (sourceOrbitRepresentative (n := n) G q), ?_⟩
    intro σ hσ
    have hEq := ht σ hσ.1 (sourceOrbitRepresentative (n := n) G q)
    rw [hσ.2] at hEq
    exact hEq.symm

noncomputable def prefixRebasedBaseline
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :
    BoolSeq n → BoolSeq n :=
  fixedTargetFamilyValue (n := n)
    (fun q => prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q)

noncomputable abbrev tPrefix
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :=
  prefixRebasedBaseline (n := n) ht earlier a

theorem prefixRebasedBaseline_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t) :
    IsGMap G (prefixRebasedBaseline (n := n) ht earlier a) :=
  fixedTargetFamilyValue_isGMap (n := n)
    (fun q => prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q)

@[simp] theorem prefixRebasedBaseline_apply_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t))
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    (q : SourceOrbitQuotient (n := n) G) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q) =
        (prefixRebasedRepresentativeFixedTarget
          (n := n) ht earlier a q).1 :=
  fixedTargetFamilyValue_apply_rep (n := n)
    (fun q => prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q) q

theorem prefixRebasedRepresentativeFixedTarget_of_mem_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∈ earlier) :
    (prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q.1).1 = (a q).target := by
  classical
  let h :
      ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        qz ∈ earlier ∧ qz.1 = q.1 := ⟨q, hq, rfl⟩
  have hEq : Classical.choose h = q := by
    exact q_eq_of_val_eq (Classical.choose_spec h).2
  rw [show (prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q.1).1 = (a (Classical.choose h)).target by
        simp [prefixRebasedRepresentativeFixedTarget, h]]
  exact zeroOrbitAssignment_target_congr (n := n) a hEq

theorem prefixRebasedBaseline_apply_rep_of_mem_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∈ earlier) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q.1) =
        (a q).target := by
  rw [prefixRebasedBaseline_apply_rep]
  exact prefixRebasedRepresentativeFixedTarget_of_mem_earlier
    (n := n) ht a hq

theorem prefixRebasedRepresentativeFixedTarget_of_not_exists_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : SourceOrbitQuotient (n := n) G}
    (hq :
      ¬ ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
          qz ∈ earlier ∧ qz.1 = q) :
    (prefixRebasedRepresentativeFixedTarget
      (n := n) ht earlier a q).1 =
        t (sourceOrbitRepresentative (n := n) G q) := by
  classical
  simp [prefixRebasedRepresentativeFixedTarget, hq]

theorem prefixRebasedBaseline_apply_rep_of_not_exists_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : SourceOrbitQuotient (n := n) G}
    (hq :
      ¬ ∃ qz : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
          qz ∈ earlier ∧ qz.1 = q) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q) =
        t (sourceOrbitRepresentative (n := n) G q) := by
  rw [prefixRebasedBaseline_apply_rep]
  exact prefixRebasedRepresentativeFixedTarget_of_not_exists_earlier
    (n := n) ht a hq

theorem prefixRebasedBaseline_apply_rep_of_zero_orbit_not_mem_earlier
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q.1) = BoolSeq.zero := by
  rw [prefixRebasedBaseline_apply_rep_of_not_exists_earlier
    (n := n) ht a (not_exists_earlier_of_not_mem hq)]
  exact q.2

theorem prefixRebasedBaseline_apply_rep_of_nonzero_orbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : SourceOrbitQuotient (n := n) G}
    (hqNonzero :
      t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q) =
        t (sourceOrbitRepresentative (n := n) G q) := by
  apply prefixRebasedBaseline_apply_rep_of_not_exists_earlier (n := n) ht a
  intro hEarlier
  exact hqNonzero (rep_zero_of_exists_earlier hEarlier)

theorem prefixRebasedBaseline_current_rep_zero_of_order_decomposition
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {order earlier suffix :
      List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hNodup : order.Nodup)
    (hOrder : order = earlier ++ q :: suffix) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q.1) = BoolSeq.zero :=
  prefixRebasedBaseline_apply_rep_of_zero_orbit_not_mem_earlier
    (n := n) ht a (not_mem_earlier_of_order_decomposition hNodup hOrder)

theorem prefixRebasedBaseline_earlier_rep_nonzero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∈ earlier) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G q.1) ≠ BoolSeq.zero := by
  rw [prefixRebasedBaseline_apply_rep_of_mem_earlier (n := n) ht a hq]
  exact (a q).nonzero

theorem prefixRebased_forward_target_eq_rightAct
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (_hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    {b : LocalFactor (n := n) G q.1}
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
        b.target.rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness) := by
  have hEval :
      prefixRebasedBaseline (n := n) ht earlier a
        (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
          (a e.q2Orbit).target := by
    simpa [ZeroZeroActualEdge.q2Orbit] using
      prefixRebasedBaseline_apply_rep_of_mem_earlier
        (n := n) ht a hq2
  calc
    prefixRebasedBaseline (n := n) ht earlier a
        (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness))
        = (a e.q2Orbit).target := hEval
    _ = mergeTransportAlongWitness (n := n) e.owner.witness b.target := hTransport
    _ = b.target.rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness) := by
          simpa using
            VariableZeroPatchMergeWitness.mergeTransportAlongWitness_eq_rightAct_canonicalForwardTransporter
              (n := n) e.owner.witness b.target

noncomputable def prefixRebasedForwardPinData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    OrientedAnchoredBoundaryPinData
      (n := n)
      (prefixRebasedBaseline (n := n) ht earlier a)
      e.owner.witness q.1 where
  root_eq_q1 := by
    simpa [ZeroZeroActualEdge.q1Orbit] using (congrArg Subtype.val hq1).symm
  rootRepresentativeZero := by
    simpa [hq1] using
      prefixRebasedBaseline_apply_rep_of_zero_orbit_not_mem_earlier
        (n := n) ht a hq
  q2RepresentativeNonzero := by
    simpa [ZeroZeroActualEdge.q2Orbit] using
      prefixRebasedBaseline_earlier_rep_nonzero (n := n) ht a hq2
  pinned := by
    cases hq1
    exact b
  orientedTargetEquation := by
    have hEval :
        prefixRebasedBaseline (n := n) ht earlier a
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
            (a e.q2Orbit).target := by
      simpa [ZeroZeroActualEdge.q2Orbit] using
        prefixRebasedBaseline_apply_rep_of_mem_earlier
          (n := n) ht a hq2
    cases hq1
    calc
      prefixRebasedBaseline (n := n) ht earlier a
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness))
          = (a e.q2Orbit).target := hEval
      _ = mergeTransportAlongWitness (n := n) e.owner.witness b.target := hTransport

@[simp] theorem prefixRebasedForwardPinData_pinned
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    (prefixRebasedForwardPinData
      (n := n) ht a hq hq1 hq2 b hTransport).pinned = b := by
  cases hq1
  rfl

theorem prefixRebasedForwardPinData_q2RepresentativeTarget_eq_rightAct
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
        b.target.rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness) :=
  by
    simpa [OrientedAnchoredBoundaryPinData.q2,
      prefixRebasedForwardPinData_pinned (n := n) ht a hq hq1 hq2 b hTransport] using
      OrientedAnchoredBoundaryPinData.q2RepresentativeTarget_eq_pinned_rightAct_canonicalForwardTransporter
        (n := n)
        (prefixRebasedForwardPinData
          (n := n) ht a hq hq1 hq2 b hTransport)

noncomputable def prefixRebasedForwardFactoredOccurrence
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    FactoredLiteralAnchorOccurrence
      (n := n)
      (prefixRebasedBaseline (n := n) ht earlier a)
      e.owner.H q.1
      (prefixRebasedForwardPinData
        (n := n) ht a hq hq1 hq2 b hTransport).pinned where
  row := sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)
  mixedTransporter :=
    VariableZeroPatchMergeWitness.canonicalBackwardTransporter
      (n := n) e.owner.witness
  mixedTransporter_mem :=
    VariableZeroPatchMergeWitness.canonicalBackwardTransporter_mem
      (n := n) e.owner.witness e.owner.minimal.1.le
  zzTransporter := 1
  zzTransporter_mem := by simp
  source_to_canonical := by
    calc
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)).rightAct
          (VariableZeroPatchMergeWitness.canonicalBackwardTransporter
            (n := n) e.owner.witness * 1)
          =
            ((sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)).rightAct
              (VariableZeroPatchMergeWitness.canonicalBackwardTransporter
                (n := n) e.owner.witness)).rightAct 1 := by
                  rw [BoolSeq.rightAct_mul]
      _ =
            (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)).rightAct
              (VariableZeroPatchMergeWitness.canonicalBackwardTransporter
                (n := n) e.owner.witness) := by simp
      _ = sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness) := by
            simpa using
              VariableZeroPatchMergeWitness.q2Representative_rightAct_canonicalBackwardTransporter
                (n := n) e.owner.witness
      _ = sourceOrbitRepresentative (n := n) G q.1 := by
            simpa [ZeroZeroActualEdge.q1Orbit] using
              congrArg (sourceOrbitRepresentative (n := n) G)
                (congrArg Subtype.val hq1)
  target_to_pin := by
    have hForward :
        prefixRebasedBaseline (n := n) ht earlier a
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
            b.target.rightAct e.owner.witness.canonicalForwardTransporter :=
      prefixRebasedForwardPinData_q2RepresentativeTarget_eq_rightAct
        (n := n) ht a hq hq1 hq2 b hTransport
    have hBackward :=
      congrArg
        (fun y : BoolSeq n =>
          y.rightAct
            (VariableZeroPatchMergeWitness.canonicalBackwardTransporter
              (n := n) e.owner.witness))
        hForward
    rw [prefixRebasedForwardPinData_pinned (n := n) ht a hq hq1 hq2 b hTransport]
    simpa [prefixRebasedForwardPinData, VariableZeroPatchMergeWitness.canonicalBackwardTransporter,
      ← BoolSeq.rightAct_mul] using hBackward

noncomputable def prefixRebasedForwardSameOwnerMixedLegCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq1 : e.q1Orbit = q)
    (hq2 : e.q2Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      (a e.q2Orbit).target =
        mergeTransportAlongWitness (n := n) e.owner.witness b.target) :
    SameOwnerMixedLegCertificate
      (n := n)
      (prefixRebasedBaseline (n := n) ht earlier a)
      e.owner.H q.1
      e.owner.witness
      (prefixRebasedForwardPinData
        (n := n) ht a hq hq1 hq2 b hTransport)
      (prefixRebasedForwardFactoredOccurrence
        (n := n) ht a hq hq1 hq2 b hTransport) where
  row_eq_q2Representative := rfl
  forwardMixedTransporter :=
    VariableZeroPatchMergeWitness.canonicalForwardTransporter
      (n := n) e.owner.witness
  forwardMixedTransporter_mem :=
    VariableZeroPatchMergeWitness.canonicalForwardTransporter_mem
      (n := n) e.owner.witness e.owner.minimal.1.le
  rootRepresentative_rightAct_forwardMixedTransporter := by
    calc
      (sourceOrbitRepresentative (n := n) G q.1).rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness)
          =
            (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)).rightAct
              (VariableZeroPatchMergeWitness.canonicalForwardTransporter
                (n := n) e.owner.witness) := by
                  simpa [ZeroZeroActualEdge.q1Orbit] using
                    congrArg
                      (fun q' : SourceOrbitQuotient (n := n) G =>
                        (sourceOrbitRepresentative (n := n) G q').rightAct
                          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
                            (n := n) e.owner.witness))
                      (congrArg Subtype.val hq1).symm
      _ = sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness) := by
            simpa using
              VariableZeroPatchMergeWitness.q1Representative_rightAct_canonicalForwardTransporter
                (n := n) e.owner.witness
  mixedTransporter_eq_forwardMixedTransporter_inv := rfl

theorem prefixRebased_reverse_target_eq_old_forward
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (_hq2 : e.q2Orbit = q)
    (hq1 : e.q1Orbit ∈ earlier)
    {b : LocalFactor (n := n) G q.1}
    (hTransport :
      b.target =
        mergeTransportAlongWitness (n := n) e.owner.witness
          (a e.q1Orbit).target) :
    b.target =
      (prefixRebasedBaseline (n := n) ht earlier a
        (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness))).rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness) := by
  have hEval :
      prefixRebasedBaseline (n := n) ht earlier a
        (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)) =
          (a e.q1Orbit).target := by
    simpa [ZeroZeroActualEdge.q1Orbit] using
      prefixRebasedBaseline_apply_rep_of_mem_earlier
        (n := n) ht a hq1
  calc
    b.target =
        mergeTransportAlongWitness (n := n) e.owner.witness
          (a e.q1Orbit).target := hTransport
    _ = (a e.q1Orbit).target.rightAct
          (VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness) := by
          simpa using
            VariableZeroPatchMergeWitness.mergeTransportAlongWitness_eq_rightAct_canonicalForwardTransporter
              (n := n) e.owner.witness (a e.q1Orbit).target
    _ =
        (prefixRebasedBaseline (n := n) ht earlier a
          (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness))).rightAct
            (VariableZeroPatchMergeWitness.canonicalForwardTransporter
              (n := n) e.owner.witness) := by
              rw [hEval]

theorem prefixRebased_reverse_target_rightAct_canonicalForward_inv
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq2 : e.q2Orbit = q)
    (hq1 : e.q1Orbit ∈ earlier)
    {b : LocalFactor (n := n) G q.1}
    (hTransport :
      b.target =
        mergeTransportAlongWitness (n := n) e.owner.witness
          (a e.q1Orbit).target) :
    b.target.rightAct
      (VariableZeroPatchMergeWitness.canonicalForwardTransporter
        (n := n) e.owner.witness)⁻¹ =
      prefixRebasedBaseline (n := n) ht earlier a
        (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)) := by
  have hForward :=
    prefixRebased_reverse_target_eq_old_forward
      (n := n) ht a hq2 hq1 hTransport
  have hBackward :=
    congrArg
      (fun y : BoolSeq n => y.rightAct
        (VariableZeroPatchMergeWitness.canonicalForwardTransporter
          (n := n) e.owner.witness)⁻¹)
      hForward
  simpa [VariableZeroPatchMergeWitness.canonicalBackwardTransporter,
    ← BoolSeq.rightAct_mul] using hBackward

theorem prefixRebased_reverse_current_rep_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq : q ∉ earlier)
    (hq2 : e.q2Orbit = q) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness)) =
        BoolSeq.zero := by
  simpa [ZeroZeroActualEdge.q2Orbit] using
    prefixRebasedBaseline_apply_rep_of_zero_orbit_not_mem_earlier
      (n := n) ht a (q := e.q2Orbit) (hq2 ▸ hq)

theorem prefixRebased_reverse_earlier_rep_nonzero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {e : ZeroZeroActualEdge (n := n) owners}
    (hq1 : e.q1Orbit ∈ earlier) :
    prefixRebasedBaseline (n := n) ht earlier a
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)) ≠
        BoolSeq.zero := by
  simpa [ZeroZeroActualEdge.q1Orbit] using
    prefixRebasedBaseline_earlier_rep_nonzero (n := n) ht a hq1

noncomputable def prefixRebasedReverseFactoredOccurrence
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {owners : ZeroTypeMergeOwnerInventory (n := n) G t}
    {earlier : List (VariableZeroPatchZeroOrbit (n := n) (G := G) t)}
    (a : ZeroOrbitAssignment (n := n) (G := G) t)
    {e : ZeroZeroActualEdge (n := n) owners}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hq2 : e.q2Orbit = q)
    (hq1 : e.q1Orbit ∈ earlier)
    (b : LocalFactor (n := n) G q.1)
    (hTransport :
      b.target =
        mergeTransportAlongWitness (n := n) e.owner.witness
          (a e.q1Orbit).target) :
    FactoredLiteralAnchorOccurrence
      (n := n)
      (prefixRebasedBaseline (n := n) ht earlier a)
      e.owner.H q.1 b where
  row := sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)
  mixedTransporter := 1
  mixedTransporter_mem := by simp
  zzTransporter :=
    VariableZeroPatchMergeWitness.canonicalForwardTransporter
      (n := n) e.owner.witness
  zzTransporter_mem :=
    VariableZeroPatchMergeWitness.canonicalForwardTransporter_mem
      (n := n) e.owner.witness e.owner.minimal.1.le
  source_to_canonical := by
    calc
      (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)).rightAct
          (1 * VariableZeroPatchMergeWitness.canonicalForwardTransporter
            (n := n) e.owner.witness)
          =
            ((sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)).rightAct 1).rightAct
              (VariableZeroPatchMergeWitness.canonicalForwardTransporter
                (n := n) e.owner.witness) := by
                  rw [BoolSeq.rightAct_mul]
      _ =
            (sourceOrbitRepresentative (n := n) G (mergeWitnessQ1 e.owner.witness)).rightAct
              (VariableZeroPatchMergeWitness.canonicalForwardTransporter
                (n := n) e.owner.witness) := by simp
      _ = sourceOrbitRepresentative (n := n) G (mergeWitnessQ2 e.owner.witness) := by
            simpa using
              VariableZeroPatchMergeWitness.q1Representative_rightAct_canonicalForwardTransporter
                (n := n) e.owner.witness
      _ = sourceOrbitRepresentative (n := n) G q.1 := by
            simpa [ZeroZeroActualEdge.q2Orbit] using
              congrArg (sourceOrbitRepresentative (n := n) G)
                (congrArg Subtype.val hq2)
  target_to_pin := by
    simpa [BoolSeq.rightAct_one_perm] using
      (prefixRebased_reverse_target_eq_old_forward
        (n := n) ht a hq2 hq1 hTransport).symm

end PermGroupBoolean.Q2fpf
