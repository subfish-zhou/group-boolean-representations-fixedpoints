import PermGroupBoolean.Q2fpf.MultiRootTopShorePatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

namespace TopPinnedMixedShorePatch

variable {n : ℕ}
variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

/-- Canonical mixed owners whose actual selector companion is pinned to the
constant-one local factor at its zero root. -/
def TopPinnedMixedOwner
    [NeZero n]
    (hSym : Sym t = G) :=
  { mixed : MultiRootMixedOwner (n := n) (t := t) hSym //
      ∃ hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) mixed.1),
        (fullOwnerUnarySelectorMixedCompanion
            (n := n) (t := t) hSym mixed.1 hTrace).pinned =
          oneLocalFactor (n := n) (G := G)
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).root }

/-- Destination-orbit membership is existential over only the canonical
top-pinned mixed owners, so collisions are deduplicated propositionally. -/
def IsTopPinnedMixedDestination
    [NeZero n]
    (hSym : Sym t = G)
    (q : SourceOrbitQuotient (n := n) G) : Prop :=
  ∃ owner : TopPinnedMixedOwner (n := n) (t := t) hSym,
    multiRootMixedDestination (n := n) (t := t) hSym owner.1 = q

theorem isMultiRootMixedDestination_of_isTopPinned
    [NeZero n]
    {hSym : Sym t = G}
    {q : SourceOrbitQuotient (n := n) G}
    (hDestination : IsTopPinnedMixedDestination
      (n := n) (t := t) hSym q) :
    IsMultiRootMixedDestination (n := n) (t := t) hSym q := by
  rcases hDestination with ⟨owner, rfl⟩
  exact ⟨owner.1, rfl⟩

private theorem mergeTransportAlongWitnessEquiv_one
    {H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    mergeTransportAlongWitnessEquiv (n := n) w BoolSeq.one =
      BoolSeq.one := by
  simp [mergeTransportAlongWitnessEquiv_apply,
    mergeTransportAlongWitness, one_rightAct]

/-- A selected destination has baseline output one because its actual
canonical companion transports the actual canonical one pin. -/
theorem baselineDestinationOutput_eq_one
    [NeZero n]
    {hSym : Sym t = G}
    (owner : TopPinnedMixedOwner (n := n) (t := t) hSym) :
    t (sourceOrbitRepresentative (n := n) G
        (multiRootMixedDestination
          (n := n) (t := t) hSym owner.1)) =
      BoolSeq.one := by
  rcases owner.2 with ⟨hTrace, hPinned⟩
  let companion :=
    fullOwnerUnarySelectorMixedCompanion
      (n := n) (t := t) hSym owner.1.1 hTrace
  have hDestination :=
    MultiRootTopShoreConstruction.automaticMixedCompanion_destination_eq
      (n := n) (t := t) (hSym := hSym) owner.1 hTrace
  have hPinnedTarget : companion.pinned.target = BoolSeq.one := by
    simpa [companion, oneLocalFactor] using
      congrArg LocalFactor.target hPinned
  have hBaseline :=
    companion.baselineDestinationOutput_eq_transport_pinned
  rw [← hDestination]
  unfold mixedCompanionDestination
  cases hOrientation : companion.orientation with
  | q1ZeroQ2Nonzero data =>
      rw [hOrientation] at hBaseline
      change
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ2 companion.witness)) = BoolSeq.one
      calc
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ2 companion.witness)) =
            mergeTransportAlongWitnessEquiv
              (n := n) companion.witness companion.pinned.target :=
          hBaseline
        _ = mergeTransportAlongWitnessEquiv
              (n := n) companion.witness BoolSeq.one := by
          rw [hPinnedTarget]
        _ = BoolSeq.one :=
          mergeTransportAlongWitnessEquiv_one companion.witness
  | q1NonzeroQ2Zero data =>
      rw [hOrientation] at hBaseline
      change
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ1 companion.witness)) = BoolSeq.one
      apply (mergeTransportAlongWitnessEquiv
        (n := n) companion.witness).injective
      calc
        mergeTransportAlongWitnessEquiv (n := n) companion.witness
            (t (sourceOrbitRepresentative (n := n) G
              (mergeWitnessQ1 companion.witness))) =
            mergeTransportAlongWitnessEquiv (n := n) companion.witness
              ((mergeTransportAlongWitnessEquiv
                (n := n) companion.witness).symm
                  companion.pinned.target) := by rw [hBaseline]
        _ = companion.pinned.target :=
          (mergeTransportAlongWitnessEquiv
            (n := n) companion.witness).apply_symm_apply _
        _ = BoolSeq.one := hPinnedTarget
        _ = mergeTransportAlongWitnessEquiv
              (n := n) companion.witness BoolSeq.one :=
          (mergeTransportAlongWitnessEquiv_one companion.witness).symm

theorem selectedDestination_baseline_eq_one
    [NeZero n]
    {hSym : Sym t = G}
    {q : SourceOrbitQuotient (n := n) G}
    (hDestination :
      IsTopPinnedMixedDestination (n := n) (t := t) hSym q) :
    t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.one := by
  rcases hDestination with ⟨owner, rfl⟩
  exact baselineDestinationOutput_eq_one owner

private theorem gMap_apply_eq_one_of_rep_eq_one
    (ht : IsGMap G t)
    (x : BoolSeq n)
    (hRep :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.one) :
    t x = BoolSeq.one := by
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  calc
    t x =
        t ((sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
            (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ =
        (t (sourceOrbitRepresentative (n := n) G
          (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct σ :=
      ht σ σ.property _
    _ = BoolSeq.one := by rw [hRep, one_rightAct]

/-- Canonical NN endpoints cannot both be selected destinations: selected
baseline values are both one, contradicting the selector's failed equation. -/
theorem automaticNNDestinationSeparated
    [NeZero n]
    {hSym : Sym t = G} :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn →
        ¬ (IsTopPinnedMixedDestination (n := n) (t := t) hSym
              (⟦(fullOwnerUnarySelectorEquation
                (n := n) (t := t) hSym owner).row⟧ :
                  SourceOrbitQuotient (n := n) G) ∧
            IsTopPinnedMixedDestination (n := n) (t := t) hSym
              (⟦(fullOwnerUnarySelectorEquation
                (n := n) (t := t) hSym owner).transportedRow⟧ :
                  SourceOrbitQuotient (n := n) G)) := by
  intro owner _hNN hSelected
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  have hRow :
      t m.row = BoolSeq.one :=
    gMap_apply_eq_one_of_rep_eq_one
      (isGMap_of_Sym_eq hSym) m.row
      (selectedDestination_baseline_eq_one hSelected.1)
  have hTransported :
      t m.transportedRow = BoolSeq.one :=
    gMap_apply_eq_one_of_rep_eq_one
      (isGMap_of_Sym_eq hSym) m.transportedRow
      (selectedDestination_baseline_eq_one hSelected.2)
  apply m.failedEquation
  calc
    t (m.row.rightAct m.owner) = t m.transportedRow := rfl
    _ = BoolSeq.one := hTransported
    _ = (t m.row).rightAct m.owner := by rw [hRow, one_rightAct]

noncomputable def localFactorFamily
    [NeZero n]
    (hSym : Sym t = G)
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    (q : SourceOrbitQuotient (n := n) G) →
      LocalFactor (n := n) G q := by
  classical
  intro q
  if hDestination :
      IsTopPinnedMixedDestination (n := n) (t := t) hSym q then
    exact
      MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
        (n := n) (t := t) (hSym := hSym) q
        (hCard q hDestination)
  else
    exact
      (multiRootTopShoreBasePatch
        (n := n) (t := t) hSym).localFactorFamily q

/-- The all-top variable-zero patch modified only at top-pinned mixed
destination orbits. -/
noncomputable def finalMap
    [NeZero n]
    (hSym : Sym t = G)
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    NowhereZeroGMap G :=
  (commonPunctureOrbitwiseParametrization (n := n) G).symm
    (localFactorFamily (n := n) hSym hCard)

@[simp] theorem parametrization_finalMap
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    commonPunctureOrbitwiseParametrization (n := n) G
        (finalMap (n := n) hSym hCard) =
      localFactorFamily (n := n) hSym hCard :=
  (commonPunctureOrbitwiseParametrization
    (n := n) G).apply_symm_apply _

theorem finalMap_apply_rep
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (q : SourceOrbitQuotient (n := n) G) :
    finalMap (n := n) hSym hCard
        (sourceOrbitRepresentative (n := n) G q) =
      (localFactorFamily (n := n) hSym hCard q).target := by
  change
    (commonPunctureOrbitwiseParametrization
      (n := n) G (finalMap (n := n) hSym hCard) q).target =
      (localFactorFamily (n := n) hSym hCard q).target
  rw [parametrization_finalMap]

@[simp] theorem localFactorFamily_at_destination
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsTopPinnedMixedDestination (n := n) (t := t) hSym q) :
    localFactorFamily (n := n) hSym hCard q =
      MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
        (n := n) (t := t) (hSym := hSym) q
        (hCard q hDestination) := by
  classical
  simp [localFactorFamily, hDestination]

theorem localFactorFamily_at_mixedRoot
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    localFactorFamily (n := n) hSym hCard
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) =
      oneLocalFactor (n := n) (G := G)
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) := by
  classical
  have hNotDestination :
      ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) := by
    rintro ⟨owner, hDestination⟩
    exact
      (multiRootMixedDestination_ne_zeroRoot
        (n := n) (t := t) hSym owner.1 mixed) hDestination
  rw [localFactorFamily]
  simp only [hNotDestination, dite_false]
  exact
    (multiRootTopShoreBasePatch
      (n := n) (t := t) hSym).localFactorFamily_of_rep_zero
      (multiRootMixedZeroRoot_rep_zero
        (n := n) (t := t) hSym mixed)

theorem finalMap_mixedRoot_top
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    finalMap (n := n) hSym hCard
        (sourceOrbitRepresentative (n := n) G
          (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed)) =
      BoolSeq.one := by
  rw [finalMap_apply_rep, localFactorFamily_at_mixedRoot]
  rfl

theorem finalMap_selectedDestination_nonTop
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsTopPinnedMixedDestination (n := n) (t := t) hSym q) :
    finalMap (n := n) hSym hCard
        (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one := by
  rw [finalMap_apply_rep,
    localFactorFamily_at_destination hCard q hDestination]
  exact
    MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor_nonTop
      (n := n) (t := t) (hSym := hSym) q
      (hCard q hDestination)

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

theorem finalMap_eq_topPatch_of_not_destination
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (x : BoolSeq n)
    (hNotDestination :
      ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) :
    finalMap (n := n) hSym hCard x =
      variableZeroPatchNowhereZeroGMap
        (multiRootTopShoreBasePatch (n := n) (t := t) hSym) x := by
  let D := multiRootTopShoreBasePatch (n := n) (t := t) hSym
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  have hRep :
      finalMap (n := n) hSym hCard
          (sourceOrbitRepresentative (n := n) G q) =
        variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q) := by
    rw [finalMap_apply_rep,
      variableZeroPatchNowhereZeroGMap_apply_rep]
    simp [localFactorFamily, hNotDestination, q, D]
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  calc
    finalMap (n := n) hSym hCard x =
        finalMap (n := n) hSym hCard
          ((sourceOrbitRepresentative (n := n) G q).rightAct
            (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ =
        (finalMap (n := n) hSym hCard
          (sourceOrbitRepresentative (n := n) G q)).rightAct σ :=
      (finalMap (n := n) hSym hCard).isGMap σ σ.property _
    _ =
        (variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q)).rightAct σ := by
      rw [hRep]
    _ =
        variableZeroPatchNowhereZeroGMap D
          ((sourceOrbitRepresentative (n := n) G q).rightAct
            (σ : Equiv.Perm (Fin n))) := by
      rw [(variableZeroPatchNowhereZeroGMap D).isGMap σ σ.property]
    _ = variableZeroPatchNowhereZeroGMap D x := by rw [hσ]

theorem finalMap_eq_baseline_of_not_destination_of_nonzero
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (x : BoolSeq n)
    (hNotDestination :
      ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
        (⟦x⟧ : SourceOrbitQuotient (n := n) G))
    (hNonzero : t x ≠ BoolSeq.zero) :
    finalMap (n := n) hSym hCard x = t x := by
  rw [finalMap_eq_topPatch_of_not_destination hCard x hNotDestination]
  exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
    (n := n)
    (multiRootTopShoreBasePatch (n := n) (t := t) hSym)
    hNonzero

theorem finalMap_eq_localFactorValueAt
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsTopPinnedMixedDestination (n := n) (t := t) hSym q)
    (x : BoolSeq n)
    (hx : (⟦x⟧ : SourceOrbitQuotient (n := n) G) = q) :
    finalMap (n := n) hSym hCard x =
      MultiRootTopShoreConstruction.localFactorValueAt
        (n := n)
        (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
          (n := n) (t := t) (hSym := hSym) q
          (hCard q hDestination)) x := by
  subst q
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  calc
    finalMap (n := n) hSym hCard x =
        finalMap (n := n) hSym hCard
          ((sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
              (τ : Equiv.Perm (Fin n))) := by rw [hτ]
    _ =
        (finalMap (n := n) hSym hCard
          (sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct τ :=
      (finalMap (n := n) hSym hCard).isGMap τ τ.property _
    _ =
        (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
          (n := n) (t := t) (hSym := hSym)
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)
          (hCard _ hDestination)).target.rightAct τ := by
      rw [finalMap_apply_rep,
        localFactorFamily_at_destination hCard _ hDestination]
    _ =
        MultiRootTopShoreConstruction.localFactorValueAt
          (n := n)
          (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
            (n := n) (t := t) (hSym := hSym)
            (⟦x⟧ : SourceOrbitQuotient (n := n) G)
            (hCard _ hDestination)) x := by
      symm
      exact sourceOrbitLabelOfFixedTarget_apply_of_witness
        (t := (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
          (n := n) (t := t) (hSym := hSym)
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)
          (hCard _ hDestination)).toFixedTargets)
        (σ := τ) hτ.symm

private theorem companionDestinationOutput_ne_one_of_not_topPinned
    [NeZero n]
    {hSym : Sym t = G}
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1))
    (hNotTop :
      ¬ ∃ hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) mixed.1),
        (fullOwnerUnarySelectorMixedCompanion
            (n := n) (t := t) hSym mixed.1 hTrace).pinned =
          oneLocalFactor (n := n) (G := G)
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).root) :
    t (sourceOrbitRepresentative (n := n) G
        (multiRootMixedDestination (n := n) (t := t) hSym mixed)) ≠
      BoolSeq.one := by
  let companion :=
    fullOwnerUnarySelectorMixedCompanion
      (n := n) (t := t) hSym mixed.1 hTrace
  have hPinnedTarget : companion.pinned.target ≠ BoolSeq.one := by
    intro hTarget
    let D := Classical.choose hTrace
    have hD :
        D ∈ fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1 :=
      Classical.choose_spec hTrace
    have hTracePinned :
        D.zeroOrbitLocalFactor companion.root
            companion.rootRepresentativeZero =
          companion.pinned := by
      simpa [companion, fullOwnerUnarySelectorMixedZeroOrbit,
        fullOwnerUnarySelectorMixedForbiddenLocalFactor,
        MixedCompanionData.zeroOrbit] using
        (fullOwnerUnarySelector_mixedTraceRootPinned
          (n := n) (t := t) hSym mixed.1 hTrace hD)
    have hTraceFactorTarget :
        (D.zeroOrbitLocalFactor companion.root
          companion.rootRepresentativeZero).target = BoolSeq.one := by
      rw [hTracePinned, hTarget]
    apply hNotTop
    refine ⟨hTrace, ?_⟩
    apply LocalFactor.ext
    calc
      companion.pinned.target =
          (D.zeroOrbitLocalFactor companion.root
            companion.rootRepresentativeZero).target :=
        (congrArg LocalFactor.target hTracePinned).symm
      _ = BoolSeq.one := hTraceFactorTarget
      _ = (oneLocalFactor (n := n) (G := G) companion.root).target := rfl
  have hDestination :=
    MultiRootTopShoreConstruction.automaticMixedCompanion_destination_eq
      (n := n) (t := t) (hSym := hSym) mixed hTrace
  have hBaseline :=
    companion.baselineDestinationOutput_eq_transport_pinned
  rw [← hDestination]
  unfold mixedCompanionDestination
  cases hOrientation : companion.orientation with
  | q1ZeroQ2Nonzero data =>
      rw [hOrientation] at hBaseline
      change
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ2 companion.witness)) ≠ BoolSeq.one
      intro hOne
      apply hPinnedTarget
      apply (mergeTransportAlongWitnessEquiv
        (n := n) companion.witness).injective
      calc
        mergeTransportAlongWitnessEquiv
              (n := n) companion.witness companion.pinned.target =
            t (sourceOrbitRepresentative (n := n) G
              (mergeWitnessQ2 companion.witness)) :=
          hBaseline.symm
        _ = BoolSeq.one := hOne
        _ = mergeTransportAlongWitnessEquiv
              (n := n) companion.witness BoolSeq.one :=
          (mergeTransportAlongWitnessEquiv_one companion.witness).symm
  | q1NonzeroQ2Zero data =>
      rw [hOrientation] at hBaseline
      change
        t (sourceOrbitRepresentative (n := n) G
            (mergeWitnessQ1 companion.witness)) ≠ BoolSeq.one
      intro hOne
      apply hPinnedTarget
      calc
        companion.pinned.target =
            mergeTransportAlongWitnessEquiv (n := n) companion.witness
              ((mergeTransportAlongWitnessEquiv
                (n := n) companion.witness).symm
                  companion.pinned.target) := by
            rw [(mergeTransportAlongWitnessEquiv
              (n := n) companion.witness).apply_symm_apply]
        _ = mergeTransportAlongWitnessEquiv (n := n) companion.witness
              (t (sourceOrbitRepresentative (n := n) G
                (mergeWitnessQ1 companion.witness))) := by
            rw [hBaseline]
        _ = mergeTransportAlongWitnessEquiv
              (n := n) companion.witness BoolSeq.one := by
            rw [hOne]
        _ = BoolSeq.one :=
          mergeTransportAlongWitnessEquiv_one companion.witness

private theorem nonTopMixedDestination_not_selected
    [NeZero n]
    {hSym : Sym t = G}
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1))
    (hNotTop :
      ¬ ∃ hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) mixed.1),
        (fullOwnerUnarySelectorMixedCompanion
            (n := n) (t := t) hSym mixed.1 hTrace).pinned =
          oneLocalFactor (n := n) (G := G)
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).root) :
    ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
      (multiRootMixedDestination (n := n) (t := t) hSym mixed) := by
  intro hSelected
  exact
    companionDestinationOutput_ne_one_of_not_topPinned mixed hTrace hNotTop
      (selectedDestination_baseline_eq_one hSelected)

/-- Every canonical mixed selector equation is replayed: top-pinned owners use
the changed non-top destination, while all other mixed owners keep their
non-one baseline destination. -/
noncomputable def mixedFinalFailedEquation
    [NeZero n]
    {hSym : Sym t = G}
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    FinalFailedEquation (n := n) G
      (finalMap (n := n) hSym hCard) mixed.1 := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  refine
    { permutationOwner := m.owner
      permutationOwner_mem_overgroup := m.owner_mem
      permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
      row := m.row
      covariance_failure := ?_ }
  have hRootRep :
      finalMap (n := n) hSym hCard
          (sourceOrbitRepresentative (n := n) G
            (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed)) =
        BoolSeq.one :=
    finalMap_mixedRoot_top hCard mixed
  by_cases hTop :
      ∃ hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) mixed.1),
        (fullOwnerUnarySelectorMixedCompanion
            (n := n) (t := t) hSym mixed.1 hTrace).pinned =
          oneLocalFactor (n := n) (G := G)
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).root
  · let owner : TopPinnedMixedOwner (n := n) (t := t) hSym :=
      ⟨mixed, hTop⟩
    let hDestination :
        IsTopPinnedMixedDestination (n := n) (t := t) hSym
          (multiRootMixedDestination (n := n) (t := t) hSym mixed) :=
      ⟨owner, rfl⟩
    have hDestinationRep :
        finalMap (n := n) hSym hCard
            (sourceOrbitRepresentative (n := n) G
              (multiRootMixedDestination
                (n := n) (t := t) hSym mixed)) ≠ BoolSeq.one :=
      finalMap_selectedDestination_nonTop hCard _ hDestination
    cases hBranch :
        fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
    | nn hRow hTransported =>
        exact False.elim <| mixed.2 <| by
          simp [fullOwnerUnarySelectorKind, hBranch]
    | zn hRow hTransported =>
        have hRoot :
            finalMap (n := n) hSym hCard m.row = BoolSeq.one := by
          apply map_apply_eq_one_of_rep_eq_one
          simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind,
            hBranch, m] using hRootRep
        have hDestinationValue :
            finalMap (n := n) hSym hCard m.transportedRow ≠
              BoolSeq.one := by
          apply map_apply_ne_one_of_rep_ne_one
          simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
            hBranch, m] using hDestinationRep
        simpa [MinimalOwnerFailedEquation.transportedRow,
          hRoot, one_rightAct] using hDestinationValue
    | nz hRow hTransported =>
        have hRoot :
            finalMap (n := n) hSym hCard m.transportedRow =
              BoolSeq.one := by
          apply map_apply_eq_one_of_rep_eq_one
          simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind,
            hBranch, m] using hRootRep
        have hDestinationValue :
            finalMap (n := n) hSym hCard m.row ≠ BoolSeq.one := by
          apply map_apply_ne_one_of_rep_ne_one
          simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
            hBranch, m] using hDestinationRep
        intro hCovariance
        apply hDestinationValue
        apply (rightAct_eq_one_iff
          (finalMap (n := n) hSym hCard m.row) m.owner).1
        calc
          (finalMap (n := n) hSym hCard m.row).rightAct m.owner =
              finalMap (n := n) hSym hCard m.transportedRow := by
            simpa [MinimalOwnerFailedEquation.transportedRow] using
              hCovariance.symm
          _ = BoolSeq.one := hRoot
  · have hTrace := mixedTrace mixed
    have hDestinationNotSelected :=
      nonTopMixedDestination_not_selected mixed hTrace hTop
    have hDestinationBaselineNeOne :=
      companionDestinationOutput_ne_one_of_not_topPinned mixed hTrace hTop
    have hDestinationRep :
        finalMap (n := n) hSym hCard
            (sourceOrbitRepresentative (n := n) G
              (multiRootMixedDestination
                (n := n) (t := t) hSym mixed)) ≠ BoolSeq.one := by
      rw [finalMap_eq_baseline_of_not_destination_of_nonzero
        hCard _ (by simpa using hDestinationNotSelected)
        (multiRootMixedDestination_rep_nonzero
          (n := n) (t := t) hSym mixed)]
      exact hDestinationBaselineNeOne
    cases hBranch :
        fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
    | nn hRow hTransported =>
        exact False.elim <| mixed.2 <| by
          simp [fullOwnerUnarySelectorKind, hBranch]
    | zn hRow hTransported =>
        have hRoot :
            finalMap (n := n) hSym hCard m.row = BoolSeq.one := by
          apply map_apply_eq_one_of_rep_eq_one
          simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind,
            hBranch, m] using hRootRep
        have hDestinationValue :
            finalMap (n := n) hSym hCard m.transportedRow ≠
              BoolSeq.one := by
          apply map_apply_ne_one_of_rep_ne_one
          simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
            hBranch, m] using hDestinationRep
        simpa [MinimalOwnerFailedEquation.transportedRow,
          hRoot, one_rightAct] using hDestinationValue
    | nz hRow hTransported =>
        have hRoot :
            finalMap (n := n) hSym hCard m.transportedRow =
              BoolSeq.one := by
          apply map_apply_eq_one_of_rep_eq_one
          simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind,
            hBranch, m] using hRootRep
        have hDestinationValue :
            finalMap (n := n) hSym hCard m.row ≠ BoolSeq.one := by
          apply map_apply_ne_one_of_rep_ne_one
          simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind,
            hBranch, m] using hDestinationRep
        intro hCovariance
        apply hDestinationValue
        apply (rightAct_eq_one_iff
          (finalMap (n := n) hSym hCard m.row) m.owner).1
        calc
          (finalMap (n := n) hSym hCard m.row).rightAct m.owner =
              finalMap (n := n) hSym hCard m.transportedRow := by
            simpa [MinimalOwnerFailedEquation.transportedRow] using
              hCovariance.symm
          _ = BoolSeq.one := hRoot

private def SelectedNNEquationAffected
    [NeZero n]
    {hSym : Sym t = G}
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  IsTopPinnedMixedDestination (n := n) (t := t) hSym
      (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) ∨
    IsTopPinnedMixedDestination (n := n) (t := t) hSym
      (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)

private noncomputable def nnFinalFailedEquation
    [NeZero n]
    {hSym : Sym t = G}
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hNN :
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn)
    (hRowNonzero :
      t (fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).row ≠ BoolSeq.zero)
    (hTransportedNonzero :
      t (fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).transportedRow ≠ BoolSeq.zero) :
    FinalFailedEquation (n := n) G
      (finalMap (n := n) hSym hCard) owner := by
  classical
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  refine
    { permutationOwner := m.owner
      permutationOwner_mem_overgroup := m.owner_mem
      permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
      row := m.row
      covariance_failure := ?_ }
  by_cases hAffected :
      SelectedNNEquationAffected (n := n) (t := t) (hSym := hSym) owner
  · intro hCovariance
    rcases hAffected with hRowDestination | hTransportedDestination
    · have hTransportedNotDestination :
          ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
            (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) :=
        fun hTransported =>
          automaticNNDestinationSeparated owner hNN
            ⟨hRowDestination, hTransported⟩
      apply
        MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor_not_mem
          (n := n) (t := t) (hSym := hSym)
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
          (hCard _ hRowDestination)
      refine Finset.mem_filter.2 ⟨by simp, ?_⟩
      refine ⟨owner, Or.inl ?_⟩
      refine ⟨hNN, Or.inl
        (isMultiRootMixedDestination_of_isTopPinned hRowDestination),
        rfl, ?_⟩
      calc
        t m.transportedRow =
            finalMap (n := n) hSym hCard m.transportedRow := by
          symm
          exact finalMap_eq_baseline_of_not_destination_of_nonzero
            hCard m.transportedRow hTransportedNotDestination
              hTransportedNonzero
        _ = (finalMap (n := n) hSym hCard m.row).rightAct m.owner := by
          simpa [MinimalOwnerFailedEquation.transportedRow] using
            hCovariance
        _ =
            (MultiRootTopShoreConstruction.localFactorValueAt
              (n := n)
              (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
                (n := n) (t := t) (hSym := hSym)
                (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
                (hCard _ hRowDestination)) m.row).rightAct m.owner := by
          rw [finalMap_eq_localFactorValueAt
            hCard (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
            hRowDestination m.row rfl]
    · have hRowNotDestination :
          ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
            (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) :=
        fun hRow =>
          automaticNNDestinationSeparated owner hNN
            ⟨hRow, hTransportedDestination⟩
      apply
        MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor_not_mem
          (n := n) (t := t) (hSym := hSym)
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
          (hCard _ hTransportedDestination)
      refine Finset.mem_filter.2 ⟨by simp, ?_⟩
      refine ⟨owner, Or.inr ?_⟩
      refine ⟨hNN, Or.inr
        (isMultiRootMixedDestination_of_isTopPinned
          hTransportedDestination), rfl, ?_⟩
      calc
        MultiRootTopShoreConstruction.localFactorValueAt
            (n := n)
            (MultiRootTopShoreConstruction.autoNNRevivalAvoidingFactor
              (n := n) (t := t) (hSym := hSym)
              (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
              (hCard _ hTransportedDestination)) m.transportedRow =
            finalMap (n := n) hSym hCard m.transportedRow := by
          symm
          exact finalMap_eq_localFactorValueAt
            hCard
            (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
            hTransportedDestination m.transportedRow rfl
        _ = (finalMap (n := n) hSym hCard m.row).rightAct m.owner := by
          simpa [MinimalOwnerFailedEquation.transportedRow] using
            hCovariance
        _ = (t m.row).rightAct m.owner := by
          rw [finalMap_eq_baseline_of_not_destination_of_nonzero
            hCard m.row hRowNotDestination hRowNonzero]
  · intro hCovariance
    apply m.failedEquation
    have hRowNotDestination :
        ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) :=
      fun h => hAffected (Or.inl h)
    have hTransportedNotDestination :
        ¬ IsTopPinnedMixedDestination (n := n) (t := t) hSym
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) :=
      fun h => hAffected (Or.inr h)
    calc
      t m.transportedRow =
          finalMap (n := n) hSym hCard m.transportedRow := by
        symm
        exact finalMap_eq_baseline_of_not_destination_of_nonzero
          hCard m.transportedRow hTransportedNotDestination
            hTransportedNonzero
      _ = (finalMap (n := n) hSym hCard m.row).rightAct m.owner := by
        simpa [MinimalOwnerFailedEquation.transportedRow] using
          hCovariance
      _ = (t m.row).rightAct m.owner := by
        rw [finalMap_eq_baseline_of_not_destination_of_nonzero
          hCard m.row hRowNotDestination hRowNonzero]

/-- Total canonical replay over the complete full-owner inventory, with NN
separation derived internally from the canonical top-pinned baseline values. -/
noncomputable def forall_finalFailedEquation
    [NeZero n]
    {hSym : Sym t = G}
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G
        (finalMap (n := n) hSym hCard) owner := by
  intro owner
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn hRow hTransported =>
      exact nnFinalFailedEquation hCard owner
        (by simp [fullOwnerUnarySelectorKind, hBranch])
        hRow hTransported
  | zn hRow hTransported =>
      let mixed : MultiRootMixedOwner (n := n) (t := t) hSym :=
        ⟨owner, by simp [fullOwnerUnarySelectorKind, hBranch]⟩
      exact mixedFinalFailedEquation mixedTrace hCard mixed
  | nz hRow hTransported =>
      let mixed : MultiRootMixedOwner (n := n) (t := t) hSym :=
        ⟨owner, by simp [fullOwnerUnarySelectorKind, hBranch]⟩
      exact mixedFinalFailedEquation mixedTrace hCard mixed

/-- Exact symmetry of the top-pinned-only final map. -/
theorem symm_eq
    [NeZero n]
    {hSym : Sym t = G}
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    Sym (finalMap (n := n) hSym hCard).toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n) (finalMap (n := n) hSym hCard)
    (forall_finalFailedEquation mixedTrace hCard)

/-- FPF representability from the same internally separated total replay. -/
theorem fpfRepresentable
    [NeZero n]
    {hSym : Sym t = G}
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsTopPinnedMixedDestination (n := n) (t := t) hSym q →
        (MultiRootTopShoreConstruction.nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (MultiRootTopShoreConstruction.nonTopLocalFactors
            (n := n) (G := G) q).card) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n) (finalMap (n := n) hSym hCard)
    (forall_finalFailedEquation mixedTrace hCard)

end TopPinnedMixedShorePatch

end PermGroupBoolean.Q2fpf
