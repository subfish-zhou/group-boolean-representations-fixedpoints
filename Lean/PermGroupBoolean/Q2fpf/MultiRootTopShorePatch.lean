import PermGroupBoolean.Q2fpf.SingleSaturatedRootEscape
import PermGroupBoolean.Q2fpf.SaturatedPinFinalReplayConsumer

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The three exhaustive outcomes of the automatic full-owner selector. -/
inductive FullOwnerUnarySelectorKind
  | nn
  | zn
  | nz
  deriving DecidableEq

/-- The kind of an inventory owner is read only from the existing automatic
selector and its canonical failed equation. -/
noncomputable def fullOwnerUnarySelectorKind
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    FullOwnerUnarySelectorKind :=
  match fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | .nn _ _ => .nn
  | .zn _ _ => .zn
  | .nz _ _ => .nz

/-- Typed certification that the complete minimal-proper-overgroup inventory,
not a caller-selected sublist, is classified by the automatic NN/ZN/NZ
selector. -/
structure FullOwnerUnarySelectorInventoryClassification
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (hSym : Sym t = G) where
  inventory : Finset (Subgroup (Equiv.Perm (Fin n)))
  inventory_eq_full :
    inventory = fullOwnerUnarySelectorInventory (n := n) G
  equation :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      MinimalOwnerFailedEquation (n := n) G owner.1 t
  equation_eq_automatic :
    ∀ owner,
      equation owner =
        fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  branch :
    ∀ owner,
      FullOwnerUnarySelectorBranch (n := n) (equation owner)
  branch_eq_automatic :
    ∀ owner,
      HEq (branch owner)
        (fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner)

/-- Canonical complete inventory classification. -/
noncomputable def fullOwnerUnarySelectorInventoryClassification
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G) :
    FullOwnerUnarySelectorInventoryClassification (n := n) G t hSym where
  inventory := fullOwnerUnarySelectorInventory (n := n) G
  inventory_eq_full := rfl
  equation := fullOwnerUnarySelectorEquation (n := n) (t := t) hSym
  equation_eq_automatic := fun _ => rfl
  branch := fullOwnerUnarySelectorBranch (n := n) (t := t) hSym
  branch_eq_automatic := fun _ => HEq.rfl

/-- Owners in the complete inventory whose automatic branch is mixed. -/
abbrev MultiRootMixedOwner
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G) :=
  { owner : FullOwnerUnarySelectorOwner (n := n) G //
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner ≠ .nn }

/-- The zero endpoint selected by a mixed owner's automatic failed equation. -/
noncomputable def multiRootMixedZeroRoot
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    SourceOrbitQuotient (n := n) G :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  match fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 with
  | .nn => (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
  | .zn => (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
  | .nz => (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)

/-- The nonzero companion endpoint selected by a mixed owner's automatic
failed equation. -/
noncomputable def multiRootMixedDestination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    SourceOrbitQuotient (n := n) G :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  match fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 with
  | .nn => (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
  | .zn => (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
  | .nz => (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)

/-- Destination-orbit membership is existential over all mixed owners.  Thus
colliding companions give one proposition on one orbit, rather than duplicate
coordinates. -/
def IsMultiRootMixedDestination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : SourceOrbitQuotient (n := n) G) : Prop :=
  ∃ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
    multiRootMixedDestination (n := n) (t := t) hSym mixed = q

/-- The baseline variable-zero patch puts the canonical `oneLocalFactor` on
every zero orbit, hence in particular on every distinct selected mixed root. -/
noncomputable def multiRootTopShoreBasePatch
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G) :
    VariableZeroPatchData (n := n) G t where
  isGMap := isGMap_of_Sym_eq hSym
  zeroOrbitLocalFactor := fun q _ =>
    oneLocalFactor (n := n) (G := G) q

theorem multiRootMixedZeroRoot_rep_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    t (sourceOrbitRepresentative (n := n) G
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed)) =
      BoolSeq.zero := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  let D := multiRootTopShoreBasePatch (n := n) (t := t) hSym
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRow hTransported =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRow hTransported =>
      have hKind :
          fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 = .zn := by
        simp [fullOwnerUnarySelectorKind, hBranch]
      rw [show multiRootMixedZeroRoot (n := n) (t := t) hSym mixed =
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedZeroRoot, hKind, m]]
      exact (D.representativeZeroIff m.row).2 hRow
  | nz hRow hTransported =>
      have hKind :
          fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 = .nz := by
        simp [fullOwnerUnarySelectorKind, hBranch]
      rw [show multiRootMixedZeroRoot (n := n) (t := t) hSym mixed =
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedZeroRoot, hKind, m]]
      exact (D.representativeZeroIff m.transportedRow).2 hTransported

theorem multiRootMixedDestination_rep_nonzero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    t (sourceOrbitRepresentative (n := n) G
        (multiRootMixedDestination (n := n) (t := t) hSym mixed)) ≠
      BoolSeq.zero := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  let D := multiRootTopShoreBasePatch (n := n) (t := t) hSym
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRow hTransported =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRow hTransported =>
      have hKind :
          fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 = .zn := by
        simp [fullOwnerUnarySelectorKind, hBranch]
      rw [show multiRootMixedDestination (n := n) (t := t) hSym mixed =
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedDestination, hKind, m]]
      intro hZero
      exact hTransported ((D.representativeZeroIff m.transportedRow).1 hZero)
  | nz hRow hTransported =>
      have hKind :
          fullOwnerUnarySelectorKind (n := n) (t := t) hSym mixed.1 = .nz := by
        simp [fullOwnerUnarySelectorKind, hBranch]
      rw [show multiRootMixedDestination (n := n) (t := t) hSym mixed =
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedDestination, hKind, m]]
      intro hZero
      exact hRow ((D.representativeZeroIff m.row).1 hZero)

theorem multiRootMixedDestination_ne_zeroRoot
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G)
    (destinationOwner rootOwner :
      MultiRootMixedOwner (n := n) (t := t) hSym) :
    multiRootMixedDestination (n := n) (t := t) hSym destinationOwner ≠
      multiRootMixedZeroRoot (n := n) (t := t) hSym rootOwner := by
  intro hEq
  apply multiRootMixedDestination_rep_nonzero
    (n := n) (t := t) hSym destinationOwner
  rw [hEq]
  exact multiRootMixedZeroRoot_rep_zero
    (n := n) (t := t) hSym rootOwner

/-- One factor per distinct destination orbit.  The coherence field makes
proof-index collisions explicit, and `factor_nonTop` records that no selected
destination receives the top/one factor. -/
structure MultiRootDestinationAssignment
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G) where
  factor :
    ∀ q : SourceOrbitQuotient (n := n) G,
      IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        LocalFactor (n := n) G q
  factor_coherent :
    ∀ q h₁ h₂, factor q h₁ = factor q h₂
  factor_nonTop :
    ∀ q h, (factor q h).target ≠ BoolSeq.one

def mixedCompanionDestination
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {H : Subgroup (Equiv.Perm (Fin n))}
    (companion : MixedCompanionData (n := n) G t H) :
    SourceOrbitQuotient (n := n) G :=
  match companion.orientation with
  | .q1ZeroQ2Nonzero _ => mergeWitnessQ2 companion.witness
  | .q1NonzeroQ2Zero _ => mergeWitnessQ1 companion.witness

/-- The honest construction inputs: actual mixed event traces, plus a coherent
non-top assignment on the deduplicated destination-orbit predicate. -/
structure MultiRootTopShoreConstruction
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G) where
  mixedTrace :
    ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1)
  mixedCompanion :
    ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
      MixedCompanionData (n := n) G t mixed.1.1
  mixedCompanion_eq_automatic :
    ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
      mixedCompanion mixed =
        fullOwnerUnarySelectorMixedCompanion
          (n := n) (t := t) hSym mixed.1 (mixedTrace mixed)
  companion_root_eq :
    ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
      (mixedCompanion mixed).root =
        multiRootMixedZeroRoot (n := n) (t := t) hSym mixed
  companion_destination_eq :
    ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
      mixedCompanionDestination (mixedCompanion mixed) =
        multiRootMixedDestination (n := n) (t := t) hSym mixed
  destinations : MultiRootDestinationAssignment (n := n) (t := t) hSym

namespace MultiRootTopShoreConstruction

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {hSym : Sym t = G}

/-- The canonical existing mixed companion, retained with its full owner,
failed-equation, pin, and transport provenance. -/
noncomputable def companion
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    MixedCompanionData (n := n) G t mixed.1.1 :=
  d.mixedCompanion mixed

theorem companion_eq_automatic
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    d.companion mixed =
      fullOwnerUnarySelectorMixedCompanion
        (n := n) (t := t) hSym mixed.1 (d.mixedTrace mixed) :=
  d.mixedCompanion_eq_automatic mixed

theorem companion_root_eq_selectedRoot
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    (d.companion mixed).root =
      multiRootMixedZeroRoot (n := n) (t := t) hSym mixed :=
  d.companion_root_eq mixed

/-- The simultaneous local-factor family: destination coordinates use their
deduplicated assignment; every other coordinate uses the all-top zero patch. -/
noncomputable def localFactorFamily
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym) :
    (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q := by
  classical
  intro q
  if hDestination :
      IsMultiRootMixedDestination (n := n) (t := t) hSym q then
    exact d.destinations.factor q hDestination
  else
    exact
      (multiRootTopShoreBasePatch
        (n := n) (t := t) hSym).localFactorFamily q

/-- One simultaneous orbitwise map constructed from the family above. -/
noncomputable def finalMap
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym) :
    NowhereZeroGMap G :=
  (commonPunctureOrbitwiseParametrization (n := n) G).symm
    d.localFactorFamily

@[simp] theorem parametrization_finalMap
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym) :
    commonPunctureOrbitwiseParametrization (n := n) G d.finalMap =
      d.localFactorFamily := by
  exact
    (commonPunctureOrbitwiseParametrization (n := n) G).apply_symm_apply
      d.localFactorFamily

theorem finalMap_apply_rep
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (q : SourceOrbitQuotient (n := n) G) :
    d.finalMap (sourceOrbitRepresentative (n := n) G q) =
      (d.localFactorFamily q).target := by
  change
    (commonPunctureOrbitwiseParametrization (n := n) G d.finalMap q).target =
      (d.localFactorFamily q).target
  rw [d.parametrization_finalMap]

@[simp] theorem localFactorFamily_at_destination
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsMultiRootMixedDestination (n := n) (t := t) hSym q) :
    d.localFactorFamily q = d.destinations.factor q hDestination := by
  classical
  simp [localFactorFamily, hDestination]

theorem localFactorFamily_at_mixedRoot
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    d.localFactorFamily
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) =
      oneLocalFactor (n := n) (G := G)
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) := by
  classical
  have hNotDestination :
      ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
        (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed) := by
    rintro ⟨destinationOwner, hDestination⟩
    exact
      (multiRootMixedDestination_ne_zeroRoot
        (n := n) (t := t) hSym destinationOwner mixed) hDestination
  rw [localFactorFamily]
  simp only [hNotDestination, dite_false]
  exact
    (multiRootTopShoreBasePatch
      (n := n) (t := t) hSym).localFactorFamily_of_rep_zero
      (multiRootMixedZeroRoot_rep_zero
        (n := n) (t := t) hSym mixed)

theorem finalMap_mixedRoot_top
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    d.finalMap
        (sourceOrbitRepresentative (n := n) G
          (multiRootMixedZeroRoot (n := n) (t := t) hSym mixed)) =
      BoolSeq.one := by
  rw [d.finalMap_apply_rep, d.localFactorFamily_at_mixedRoot]
  rfl

theorem finalMap_mixedDestination_nonTop
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    d.finalMap
        (sourceOrbitRepresentative (n := n) G
          (multiRootMixedDestination (n := n) (t := t) hSym mixed)) ≠
      BoolSeq.one := by
  let hDestination :
      IsMultiRootMixedDestination (n := n) (t := t) hSym
        (multiRootMixedDestination (n := n) (t := t) hSym mixed) :=
    ⟨mixed, rfl⟩
  rw [d.finalMap_apply_rep,
    d.localFactorFamily_at_destination _ hDestination]
  exact d.destinations.factor_nonTop _ hDestination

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
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (x : BoolSeq n)
    (hNotDestination :
      ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) :
    d.finalMap x =
      variableZeroPatchNowhereZeroGMap
        (multiRootTopShoreBasePatch (n := n) (t := t) hSym) x := by
  let D := multiRootTopShoreBasePatch (n := n) (t := t) hSym
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  have hRep :
      d.finalMap (sourceOrbitRepresentative (n := n) G q) =
        variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q) := by
    rw [d.finalMap_apply_rep,
      variableZeroPatchNowhereZeroGMap_apply_rep]
    simp [localFactorFamily, hNotDestination, q, D]
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨σ, hσ⟩
  calc
    d.finalMap x =
        d.finalMap ((sourceOrbitRepresentative (n := n) G q).rightAct
          (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ =
        (d.finalMap (sourceOrbitRepresentative (n := n) G q)).rightAct σ :=
      d.finalMap.isGMap σ σ.property _
    _ =
        (variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q)).rightAct σ := by rw [hRep]
    _ =
        variableZeroPatchNowhereZeroGMap D
          ((sourceOrbitRepresentative (n := n) G q).rightAct
            (σ : Equiv.Perm (Fin n))) := by
      rw [(variableZeroPatchNowhereZeroGMap D).isGMap σ σ.property]
    _ = variableZeroPatchNowhereZeroGMap D x := by rw [hσ]

theorem finalMap_eq_baseline_of_not_destination_of_nonzero
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (x : BoolSeq n)
    (hNotDestination :
      ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦x⟧ : SourceOrbitQuotient (n := n) G))
    (hNonzero : t x ≠ BoolSeq.zero) :
    d.finalMap x = t x := by
  rw [d.finalMap_eq_topPatch_of_not_destination x hNotDestination]
  exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
    (n := n)
    (multiRootTopShoreBasePatch (n := n) (t := t) hSym)
    hNonzero

/-- Every mixed owner gets a concrete final covariance failure, derived from
its actual automatic equation, the top root, and its assigned non-top
destination. -/
noncomputable def mixedFinalFailedEquation
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    FinalFailedEquation (n := n) G d.finalMap mixed.1 := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  refine
    { permutationOwner := m.owner
      permutationOwner_mem_overgroup := m.owner_mem
      permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
      row := m.row
      covariance_failure := ?_ }
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRow hTransported =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRow hTransported =>
      have hRoot :
          d.finalMap m.row = BoolSeq.one := by
        apply map_apply_eq_one_of_rep_eq_one
        simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m]
          using d.finalMap_mixedRoot_top mixed
      have hDestination :
          d.finalMap m.transportedRow ≠ BoolSeq.one := by
        apply map_apply_ne_one_of_rep_ne_one
        simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind, hBranch, m]
          using d.finalMap_mixedDestination_nonTop mixed
      simpa [MinimalOwnerFailedEquation.transportedRow, hRoot, one_rightAct] using
        hDestination
  | nz hRow hTransported =>
      have hRoot :
          d.finalMap m.transportedRow = BoolSeq.one := by
        apply map_apply_eq_one_of_rep_eq_one
        simpa [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m]
          using d.finalMap_mixedRoot_top mixed
      have hDestination :
          d.finalMap m.row ≠ BoolSeq.one := by
        apply map_apply_ne_one_of_rep_ne_one
        simpa [multiRootMixedDestination, fullOwnerUnarySelectorKind, hBranch, m]
          using d.finalMap_mixedDestination_nonTop mixed
      intro hCovariance
      apply hDestination
      apply (rightAct_eq_one_iff (d.finalMap m.row) m.owner).1
      calc
        (d.finalMap m.row).rightAct m.owner =
            d.finalMap m.transportedRow := by
          simpa [MinimalOwnerFailedEquation.transportedRow] using
            hCovariance.symm
        _ = BoolSeq.one := hRoot

/-- An NN equation is affected exactly when one of its two source coordinates
is among the deduplicated mixed destinations. -/
def NNEquationAffected
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  IsMultiRootMixedDestination (n := n) (t := t) hSym
      (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) ∨
    IsMultiRootMixedDestination (n := n) (t := t) hSym
      (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)

/-- The missing graph-separation condition for unary NN replay.  It is kept
explicit: mixed-destination nonzero provenance alone does not imply it. -/
def NNDestinationSeparated : Prop :=
  ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
    fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn →
      ¬ (IsMultiRootMixedDestination (n := n) (t := t) hSym
            (⟦(fullOwnerUnarySelectorEquation
              (n := n) (t := t) hSym owner).row⟧ :
                SourceOrbitQuotient (n := n) G) ∧
          IsMultiRootMixedDestination (n := n) (t := t) hSym
            (⟦(fullOwnerUnarySelectorEquation
              (n := n) (t := t) hSym owner).transportedRow⟧ :
                SourceOrbitQuotient (n := n) G))

/-- Evaluation at an arbitrary point of the orbitwise label represented by a
local factor. -/
noncomputable def localFactorValueAt
    {q : SourceOrbitQuotient (n := n) G}
    (a : LocalFactor (n := n) G q)
    (x : BoolSeq n) : BoolSeq n :=
  (sourceOrbitLabelOfFixedTarget a.toFixedTargets).label x

/-- Exact row-side restoration predicate for an actual canonical NN equation.
The opposite endpoint remains at its baseline value. -/
def nnRevivesFromRow
    (q : SourceOrbitQuotient (n := n) G)
    (a : LocalFactor (n := n) G q)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn ∧
    NNEquationAffected (n := n) (t := t) (hSym := hSym) owner ∧
    (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) = q ∧
    t m.transportedRow =
      (localFactorValueAt (n := n) a m.row).rightAct m.owner

/-- Exact transported-row-side restoration predicate for an actual canonical
NN equation. -/
def nnRevivesFromTransportedRow
    (q : SourceOrbitQuotient (n := n) G)
    (a : LocalFactor (n := n) G q)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn ∧
    NNEquationAffected (n := n) (t := t) (hSym := hSym) owner ∧
    (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) = q ∧
    localFactorValueAt (n := n) a m.transportedRow =
      (t m.row).rightAct m.owner

theorem localFactorValueAt_injective
    {q : SourceOrbitQuotient (n := n) G}
    {x : BoolSeq n}
    (hx : (⟦x⟧ : SourceOrbitQuotient (n := n) G) = q) :
    Function.Injective
      (fun a : LocalFactor (n := n) G q =>
        localFactorValueAt (n := n) a x) := by
  intro a b hab
  subst q
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  have ha :
      localFactorValueAt (n := n) a x =
        a.target.rightAct (τ : Equiv.Perm (Fin n)) :=
    sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := a.toFixedTargets) (σ := τ) hτ.symm
  have hb :
      localFactorValueAt (n := n) b x =
        b.target.rightAct (τ : Equiv.Perm (Fin n)) :=
    sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := b.toFixedTargets) (σ := τ) hτ.symm
  apply LocalFactor.ext
  have hActed :
      a.target.rightAct (τ : Equiv.Perm (Fin n)) =
        b.target.rightAct (τ : Equiv.Perm (Fin n)) := by
    change localFactorValueAt (n := n) a x =
      localFactorValueAt (n := n) b x at hab
    exact ha.symm.trans (hab.trans hb)
  have hCancelled :=
    congrArg
      (fun y : BoolSeq n =>
        y.rightAct (τ : Equiv.Perm (Fin n))⁻¹)
      hActed
  simpa [← BoolSeq.rightAct_mul] using hCancelled

theorem nnRevivesFromRow_unique
    (q : SourceOrbitQuotient (n := n) G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    {a b : LocalFactor (n := n) G q}
    (ha : nnRevivesFromRow
      (n := n) (t := t) (hSym := hSym) q a owner)
    (hb : nnRevivesFromRow
      (n := n) (t := t) (hSym := hSym) q b owner) :
    a = b := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  rcases ha with ⟨-, -, hRowOrbit, ha⟩
  rcases hb with ⟨-, -, -, hb⟩
  apply localFactorValueAt_injective
    (n := n) (G := G) hRowOrbit
  have hActed :
      (localFactorValueAt (n := n) a m.row).rightAct m.owner =
        (localFactorValueAt (n := n) b m.row).rightAct m.owner :=
    ha.symm.trans hb
  have hCancelled :=
    congrArg
      (fun y : BoolSeq n => y.rightAct m.owner⁻¹)
      hActed
  simpa [← BoolSeq.rightAct_mul] using hCancelled

theorem nnRevivesFromTransportedRow_unique
    (q : SourceOrbitQuotient (n := n) G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    {a b : LocalFactor (n := n) G q}
    (ha : nnRevivesFromTransportedRow
      (n := n) (t := t) (hSym := hSym) q a owner)
    (hb : nnRevivesFromTransportedRow
      (n := n) (t := t) (hSym := hSym) q b owner) :
    a = b := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  rcases ha with ⟨-, -, hTransportedOrbit, ha⟩
  rcases hb with ⟨-, -, -, hb⟩
  apply localFactorValueAt_injective
    (n := n) (G := G) hTransportedOrbit
  exact ha.trans hb.symm

/-- Deduplicated factors that would restore at least one actual canonical
affected NN equation when this is its unique destination endpoint. -/
noncomputable def nnRevivalForbiddenTargets
    (q : SourceOrbitQuotient (n := n) G) :
    Finset (LocalFactor (n := n) G q) := by
  classical
  exact Finset.univ.filter fun a =>
    ∃ owner : FullOwnerUnarySelectorOwner (n := n) G,
      nnRevivesFromRow (n := n) (t := t) (hSym := hSym) q a owner ∨
      nnRevivesFromTransportedRow
        (n := n) (t := t) (hSym := hSym) q a owner

/-- The explicitly cardinality-controlled non-top palette. -/
noncomputable def nonTopLocalFactors
    (q : SourceOrbitQuotient (n := n) G) :
    Finset (LocalFactor (n := n) G q) := by
  classical
  exact Finset.univ.filter fun a => a.target ≠ BoolSeq.one

private theorem exists_nonTopLocalFactor_not_mem
    (q : SourceOrbitQuotient (n := n) G)
    (hCard :
      (nnRevivalForbiddenTargets
          (n := n) (t := t) (hSym := hSym) q).card <
        (nonTopLocalFactors (n := n) (G := G) q).card) :
    ∃ a : LocalFactor (n := n) G q,
      a.target ≠ BoolSeq.one ∧
      a ∉ nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) q := by
  classical
  by_contra h
  push_neg at h
  have hSubset :
      nonTopLocalFactors (n := n) (G := G) q ⊆
        nnRevivalForbiddenTargets
          (n := n) (t := t) (hSym := hSym) q := by
    intro a ha
    exact h a ((Finset.mem_filter.1 ha).2)
  exact (not_le_of_gt hCard) (Finset.card_le_card hSubset)

/-- Automatic choice from the non-top palette outside the actual canonical NN
revival inventory. -/
noncomputable def autoNNRevivalAvoidingFactor
    (q : SourceOrbitQuotient (n := n) G)
    (hCard :
      (nnRevivalForbiddenTargets
          (n := n) (t := t) (hSym := hSym) q).card <
        (nonTopLocalFactors (n := n) (G := G) q).card) :
    LocalFactor (n := n) G q :=
  Classical.choose
    (exists_nonTopLocalFactor_not_mem
      (n := n) (t := t) (hSym := hSym) q hCard)

theorem autoNNRevivalAvoidingFactor_nonTop
    (q : SourceOrbitQuotient (n := n) G)
    (hCard :
      (nnRevivalForbiddenTargets
          (n := n) (t := t) (hSym := hSym) q).card <
        (nonTopLocalFactors (n := n) (G := G) q).card) :
    (autoNNRevivalAvoidingFactor
      (n := n) (t := t) (hSym := hSym) q hCard).target ≠
        BoolSeq.one :=
  (Classical.choose_spec
    (exists_nonTopLocalFactor_not_mem
      (n := n) (t := t) (hSym := hSym) q hCard)).1

theorem autoNNRevivalAvoidingFactor_not_mem
    (q : SourceOrbitQuotient (n := n) G)
    (hCard :
      (nnRevivalForbiddenTargets
          (n := n) (t := t) (hSym := hSym) q).card <
        (nonTopLocalFactors (n := n) (G := G) q).card) :
    autoNNRevivalAvoidingFactor
        (n := n) (t := t) (hSym := hSym) q hCard ∉
      nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) q :=
  (Classical.choose_spec
    (exists_nonTopLocalFactor_not_mem
      (n := n) (t := t) (hSym := hSym) q hCard)).2

/-- Automatic coherent assignment on all mixed destination orbits. -/
noncomputable def autoMultiRootDestinationAssignment
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card) :
    MultiRootDestinationAssignment (n := n) (t := t) hSym where
  factor := fun q hDestination =>
    autoNNRevivalAvoidingFactor
      (n := n) (t := t) (hSym := hSym) q (hCard q hDestination)
  factor_coherent := by
    intro q h₁ h₂
    congr
  factor_nonTop := by
    intro q hDestination
    exact autoNNRevivalAvoidingFactor_nonTop
      (n := n) (t := t) (hSym := hSym) q (hCard q hDestination)

theorem finalMap_eq_localFactorValueAt
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsMultiRootMixedDestination (n := n) (t := t) hSym q)
    (x : BoolSeq n)
    (hx : (⟦x⟧ : SourceOrbitQuotient (n := n) G) = q) :
    d.finalMap x =
      localFactorValueAt
        (n := n) (d.destinations.factor q hDestination) x := by
  subst q
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  calc
    d.finalMap x =
        d.finalMap
          ((sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
              (τ : Equiv.Perm (Fin n))) := by rw [hτ]
    _ =
        (d.finalMap
          (sourceOrbitRepresentative (n := n) G
            (⟦x⟧ : SourceOrbitQuotient (n := n) G))).rightAct τ :=
      d.finalMap.isGMap τ τ.property _
    _ =
        (d.destinations.factor
          (⟦x⟧ : SourceOrbitQuotient (n := n) G) hDestination).target.rightAct
            τ := by
      rw [d.finalMap_apply_rep,
        d.localFactorFamily_at_destination _ hDestination]
    _ =
        localFactorValueAt
          (n := n)
          (d.destinations.factor
            (⟦x⟧ : SourceOrbitQuotient (n := n) G) hDestination) x := by
      symm
      exact sourceOrbitLabelOfFixedTarget_apply_of_witness
        (t := (d.destinations.factor
          (⟦x⟧ : SourceOrbitQuotient (n := n) G) hDestination).toFixedTargets)
        (σ := τ) hτ.symm

theorem nnRowDestination_transportNotDestination
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hNN :
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn)
    (hRow :
      IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦(fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).row⟧ :
            SourceOrbitQuotient (n := n) G)) :
    ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
      (⟦(fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).transportedRow⟧ :
          SourceOrbitQuotient (n := n) G) :=
  fun hTransported => hSeparated owner hNN ⟨hRow, hTransported⟩

theorem nnTransportedRowDestination_rowNotDestination
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hNN :
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn)
    (hTransported :
      IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦(fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).transportedRow⟧ :
            SourceOrbitQuotient (n := n) G)) :
    ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
      (⟦(fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).row⟧ :
          SourceOrbitQuotient (n := n) G) :=
  fun hRow => hSeparated owner hNN ⟨hRow, hTransported⟩

theorem automaticMixedCompanion_root_eq
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1)) :
    (fullOwnerUnarySelectorMixedCompanion
        (n := n) (t := t) hSym mixed.1 hTrace).root =
      multiRootMixedZeroRoot (n := n) (t := t) hSym mixed := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRow hTransported =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRow hTransported =>
      let occ :=
        symFailureOccurrenceOfSymEqOfLt
          (n := n) (G := G) (H := mixed.1.1) (h := t)
          (isGMap_of_Sym_eq hSym) hSym
          (fullOwnerUnarySelectorOwner_isProperOvergroup
            (n := n) mixed.1)
      have hSourceZero : t occ.source = BoolSeq.zero := by
        simpa [occ, m, fullOwnerUnarySelectorEquation,
          MinimalOwnerFailedEquation.ofSymEqOfLt,
          MinimalOwnerFailedEquation.ofSymFailureOccurrence] using hRow
      dsimp [occ] at hSourceZero
      rw [show multiRootMixedZeroRoot (n := n) (t := t) hSym mixed =
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m]]
      simp [fullOwnerUnarySelectorMixedCompanion,
        mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty,
        fullOwnerUnarySelectorEquation, MinimalOwnerFailedEquation.ofSymEqOfLt,
        MinimalOwnerFailedEquation.ofSymFailureOccurrence,
        SymFailureOccurrence.toVariableZeroPatchMergeWitness,
        mergeWitnessQ1, m, hSourceZero]
  | nz hRow hTransported =>
      let occ :=
        symFailureOccurrenceOfSymEqOfLt
          (n := n) (G := G) (H := mixed.1.1) (h := t)
          (isGMap_of_Sym_eq hSym) hSym
          (fullOwnerUnarySelectorOwner_isProperOvergroup
            (n := n) mixed.1)
      have hSourceNonzero : t occ.source ≠ BoolSeq.zero := by
        simpa [occ, m, fullOwnerUnarySelectorEquation,
          MinimalOwnerFailedEquation.ofSymEqOfLt,
          MinimalOwnerFailedEquation.ofSymFailureOccurrence] using hRow
      dsimp [occ] at hSourceNonzero
      rw [show multiRootMixedZeroRoot (n := n) (t := t) hSym mixed =
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedZeroRoot, fullOwnerUnarySelectorKind, hBranch, m]]
      simp [fullOwnerUnarySelectorMixedCompanion,
        mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty,
        fullOwnerUnarySelectorEquation, MinimalOwnerFailedEquation.ofSymEqOfLt,
        MinimalOwnerFailedEquation.ofSymFailureOccurrence,
        SymFailureOccurrence.toVariableZeroPatchMergeWitness,
        MinimalOwnerFailedEquation.transportedRow, m, hSourceNonzero]

theorem automaticMixedCompanion_destination_eq
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) mixed.1)) :
    mixedCompanionDestination
        (fullOwnerUnarySelectorMixedCompanion
          (n := n) (t := t) hSym mixed.1 hTrace) =
      multiRootMixedDestination (n := n) (t := t) hSym mixed := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym mixed.1
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym mixed.1 with
  | nn hRow hTransported =>
      exact False.elim <| mixed.2 <| by
        simp [fullOwnerUnarySelectorKind, hBranch]
  | zn hRow hTransported =>
      let occ :=
        symFailureOccurrenceOfSymEqOfLt
          (n := n) (G := G) (H := mixed.1.1) (h := t)
          (isGMap_of_Sym_eq hSym) hSym
          (fullOwnerUnarySelectorOwner_isProperOvergroup
            (n := n) mixed.1)
      have hSourceZero : t occ.source = BoolSeq.zero := by
        simpa [occ, m, fullOwnerUnarySelectorEquation,
          MinimalOwnerFailedEquation.ofSymEqOfLt,
          MinimalOwnerFailedEquation.ofSymFailureOccurrence] using hRow
      dsimp [occ] at hSourceZero
      rw [show multiRootMixedDestination (n := n) (t := t) hSym mixed =
          (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedDestination, fullOwnerUnarySelectorKind,
          hBranch, m]]
      have hOrientation :
          ∃ data,
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).orientation =
            MixedCompanionOrientation.q1ZeroQ2Nonzero data := by
        simp only [fullOwnerUnarySelectorMixedCompanion,
          mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty]
        rw [dif_pos hSourceZero]
        exact ⟨_, rfl⟩
      rcases hOrientation with ⟨data, hOrientation⟩
      unfold mixedCompanionDestination
      rw [hOrientation]
      simp [fullOwnerUnarySelectorMixedCompanion,
        mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty, hSourceZero,
        fullOwnerUnarySelectorEquation, MinimalOwnerFailedEquation.ofSymEqOfLt,
        MinimalOwnerFailedEquation.ofSymFailureOccurrence,
        SymFailureOccurrence.toVariableZeroPatchMergeWitness,
        MinimalOwnerFailedEquation.transportedRow, m]
  | nz hRow hTransported =>
      let occ :=
        symFailureOccurrenceOfSymEqOfLt
          (n := n) (G := G) (H := mixed.1.1) (h := t)
          (isGMap_of_Sym_eq hSym) hSym
          (fullOwnerUnarySelectorOwner_isProperOvergroup
            (n := n) mixed.1)
      have hSourceNonzero : t occ.source ≠ BoolSeq.zero := by
        simpa [occ, m, fullOwnerUnarySelectorEquation,
          MinimalOwnerFailedEquation.ofSymEqOfLt,
          MinimalOwnerFailedEquation.ofSymFailureOccurrence] using hRow
      dsimp [occ] at hSourceNonzero
      rw [show multiRootMixedDestination (n := n) (t := t) hSym mixed =
          (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) by
        simp [multiRootMixedDestination, fullOwnerUnarySelectorKind,
          hBranch, m]]
      have hOrientation :
          ∃ data,
            (fullOwnerUnarySelectorMixedCompanion
              (n := n) (t := t) hSym mixed.1 hTrace).orientation =
            MixedCompanionOrientation.q1NonzeroQ2Zero data := by
        simp only [fullOwnerUnarySelectorMixedCompanion,
          mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty]
        rw [dif_neg hSourceNonzero]
        exact ⟨_, rfl⟩
      rcases hOrientation with ⟨data, hOrientation⟩
      unfold mixedCompanionDestination
      rw [hOrientation]
      simp [fullOwnerUnarySelectorMixedCompanion,
        mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty, hSourceNonzero,
        fullOwnerUnarySelectorEquation, MinimalOwnerFailedEquation.ofSymEqOfLt,
        MinimalOwnerFailedEquation.ofSymFailureOccurrence,
        SymFailureOccurrence.toVariableZeroPatchMergeWitness, m]

theorem mixedCompanion_destination_eq_of_automatic
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (mixedCompanion :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        MixedCompanionData (n := n) G t mixed.1.1)
    (hAutomatic :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        mixedCompanion mixed =
          fullOwnerUnarySelectorMixedCompanion
            (n := n) (t := t) hSym mixed.1 (mixedTrace mixed))
    (mixed : MultiRootMixedOwner (n := n) (t := t) hSym) :
    mixedCompanionDestination (mixedCompanion mixed) =
      multiRootMixedDestination (n := n) (t := t) hSym mixed := by
  rw [hAutomatic mixed]
  exact automaticMixedCompanion_destination_eq
    (n := n) (t := t) (hSym := hSym) mixed (mixedTrace mixed)

/-- Actual automatic mixed companions and the automatic NN-avoiding
destination assignment assembled into one simultaneous construction. -/
noncomputable def automaticMultiRootTopShoreConstruction
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card) :
    MultiRootTopShoreConstruction (n := n) hSym where
  mixedTrace := mixedTrace
  mixedCompanion := fun mixed =>
    fullOwnerUnarySelectorMixedCompanion
      (n := n) (t := t) hSym mixed.1 (mixedTrace mixed)
  mixedCompanion_eq_automatic := fun _ => rfl
  companion_root_eq := fun mixed =>
    automaticMixedCompanion_root_eq
      (n := n) (t := t) (hSym := hSym) mixed (mixedTrace mixed)
  companion_destination_eq :=
    mixedCompanion_destination_eq_of_automatic
      (n := n) (t := t) (hSym := hSym)
      mixedTrace
      (fun mixed =>
        fullOwnerUnarySelectorMixedCompanion
          (n := n) (t := t) hSym mixed.1 (mixedTrace mixed))
      (fun _ => rfl)
  destinations :=
    autoMultiRootDestinationAssignment
      (n := n) (t := t) (hSym := hSym) hCard

theorem automaticMultiRootTopShoreConstruction_factor_not_mem
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card)
    (q : SourceOrbitQuotient (n := n) G)
    (hDestination :
      IsMultiRootMixedDestination (n := n) (t := t) hSym q) :
    (automaticMultiRootTopShoreConstruction
        (n := n) (t := t) (hSym := hSym)
        mixedTrace hCard).destinations.factor q hDestination ∉
      nnRevivalForbiddenTargets
        (n := n) (t := t) (hSym := hSym) q := by
  exact autoNNRevivalAvoidingFactor_not_mem
    (n := n) (t := t) (hSym := hSym) q (hCard q hDestination)

/-- Explicit ledger only for affected NN owners.  It is not total replay:
mixed entries are constructed above and untouched NN entries are proved below. -/
structure AffectedNNFinalReplayLedger
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym) where
  replay :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      fullOwnerUnarySelectorKind (n := n) (t := t) hSym owner = .nn →
      NNEquationAffected (n := n) (t := t) (hSym := hSym) owner →
        FinalFailedEquation (n := n) G d.finalMap owner

/-- Untouched NN equations retain their original failure by the existing
variable-zero no-change theorem and the simultaneous family's no-change
lemma. -/
noncomputable def untouchedNNFinalFailedEquation
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hRowNonzero :
      t (fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).row ≠ BoolSeq.zero)
    (hTransportedNonzero :
      t (fullOwnerUnarySelectorEquation
        (n := n) (t := t) hSym owner).transportedRow ≠ BoolSeq.zero)
    (hUntouched :
      ¬ NNEquationAffected (n := n) (t := t) (hSym := hSym) owner) :
    FinalFailedEquation (n := n) G d.finalMap owner := by
  let m :=
    fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  have hRowNotDestination :
      ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦m.row⟧ : SourceOrbitQuotient (n := n) G) :=
    fun h => hUntouched (Or.inl h)
  have hTransportedNotDestination :
      ¬ IsMultiRootMixedDestination (n := n) (t := t) hSym
        (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G) :=
    fun h => hUntouched (Or.inr h)
  refine
    { permutationOwner := m.owner
      permutationOwner_mem_overgroup := m.owner_mem
      permutationOwner_not_mem_exactGroup := m.owner_not_mem_exactSymmetry
      row := m.row
      covariance_failure := ?_ }
  intro hFinal
  apply m.failedEquation
  calc
    t (m.row.rightAct m.owner) =
        d.finalMap (m.row.rightAct m.owner) := by
      symm
      exact d.finalMap_eq_baseline_of_not_destination_of_nonzero
        m.transportedRow hTransportedNotDestination hTransportedNonzero
    _ = (d.finalMap m.row).rightAct m.owner := hFinal
    _ = (t m.row).rightAct m.owner := by
      rw [d.finalMap_eq_baseline_of_not_destination_of_nonzero
        m.row hRowNotDestination hRowNonzero]

/-- Unary NN avoidance constructs every affected replay equation when the two
destination endpoints are honestly separated. -/
noncomputable def automaticAffectedNNFinalReplayLedger
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (hAvoid :
      ∀ q (hDestination :
          IsMultiRootMixedDestination (n := n) (t := t) hSym q),
        d.destinations.factor q hDestination ∉
          nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q) :
    AffectedNNFinalReplayLedger (n := n) d where
  replay := by
    classical
    intro owner hNN hAffected
    let m :=
      fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
    cases hBranch :
        fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
    | nn hRowNonzero hTransportedNonzero =>
        refine
          { permutationOwner := m.owner
            permutationOwner_mem_overgroup := m.owner_mem
            permutationOwner_not_mem_exactGroup :=
              m.owner_not_mem_exactSymmetry
            row := m.row
            covariance_failure := ?_ }
        intro hCovariance
        rcases hAffected with hRowDestination | hTransportedDestination
        · have hTransportedNotDestination :=
            nnRowDestination_transportNotDestination
              (n := n) (t := t) (hSym := hSym)
              hSeparated owner hNN hRowDestination
          apply hAvoid
            (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
            hRowDestination
          refine Finset.mem_filter.2 ⟨by simp, ?_⟩
          refine ⟨owner, Or.inl ?_⟩
          refine ⟨hNN, Or.inl hRowDestination, rfl, ?_⟩
          calc
            t m.transportedRow = d.finalMap m.transportedRow := by
              symm
              exact d.finalMap_eq_baseline_of_not_destination_of_nonzero
                m.transportedRow hTransportedNotDestination
                  hTransportedNonzero
            _ = (d.finalMap m.row).rightAct m.owner := by
              simpa [MinimalOwnerFailedEquation.transportedRow] using
                hCovariance
            _ =
                (localFactorValueAt
                  (n := n)
                  (d.destinations.factor
                    (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
                    hRowDestination) m.row).rightAct m.owner := by
              rw [d.finalMap_eq_localFactorValueAt
                (⟦m.row⟧ : SourceOrbitQuotient (n := n) G)
                hRowDestination m.row rfl]
        · have hRowNotDestination :=
            nnTransportedRowDestination_rowNotDestination
              (n := n) (t := t) (hSym := hSym)
              hSeparated owner hNN hTransportedDestination
          apply hAvoid
            (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
            hTransportedDestination
          refine Finset.mem_filter.2 ⟨by simp, ?_⟩
          refine ⟨owner, Or.inr ?_⟩
          refine ⟨hNN, Or.inr hTransportedDestination, rfl, ?_⟩
          calc
            localFactorValueAt
                (n := n)
                (d.destinations.factor
                  (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
                  hTransportedDestination) m.transportedRow =
                d.finalMap m.transportedRow := by
              symm
              exact d.finalMap_eq_localFactorValueAt
                (⟦m.transportedRow⟧ : SourceOrbitQuotient (n := n) G)
                hTransportedDestination m.transportedRow rfl
            _ = (d.finalMap m.row).rightAct m.owner := by
              simpa [MinimalOwnerFailedEquation.transportedRow] using
                hCovariance
            _ = (t m.row).rightAct m.owner := by
              rw [d.finalMap_eq_baseline_of_not_destination_of_nonzero
                m.row hRowNotDestination hRowNonzero]
    | zn hRowZero hTransportedNonzero =>
        exact False.elim <| by
          simpa [fullOwnerUnarySelectorKind, hBranch] using hNN
    | nz hRowNonzero hTransportedZero =>
        exact False.elim <| by
          simpa [fullOwnerUnarySelectorKind, hBranch] using hNN

/-- Aggregation over the complete owner type.  Mixed failures are constructed,
untouched NN failures are preserved, and only affected NN failures are read
from the explicit ledger. -/
noncomputable def forall_finalFailedEquation
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (ledger : AffectedNNFinalReplayLedger (n := n) d) :
    ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
      FinalFailedEquation (n := n) G d.finalMap owner := by
  intro owner
  cases hBranch :
      fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn hRow hTransported =>
      by_cases hAffected :
          NNEquationAffected (n := n) (t := t) (hSym := hSym) owner
      · exact ledger.replay owner
          (by simp [fullOwnerUnarySelectorKind, hBranch]) hAffected
      · exact d.untouchedNNFinalFailedEquation owner
          hRow hTransported hAffected
  | zn hRow hTransported =>
      let mixed : MultiRootMixedOwner (n := n) (t := t) hSym :=
        ⟨owner, by simp [fullOwnerUnarySelectorKind, hBranch]⟩
      exact d.mixedFinalFailedEquation mixed
  | nz hRow hTransported =>
      let mixed : MultiRootMixedOwner (n := n) (t := t) hSym :=
        ⟨owner, by simp [fullOwnerUnarySelectorKind, hBranch]⟩
      exact d.mixedFinalFailedEquation mixed

/-- Exact symmetry is available only after complete mixed construction and
affected-NN replay have produced total concrete replay. -/
theorem symm_eq
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (ledger : AffectedNNFinalReplayLedger (n := n) d) :
    Sym d.finalMap.toFun = G :=
  symm_eq_of_forall_finalFailedEquation
    (n := n) d.finalMap (d.forall_finalFailedEquation ledger)

/-- Final FPF endpoint inherited from the complete final replay consumer. -/
theorem fpfRepresentable
    [NeZero n]
    (d : MultiRootTopShoreConstruction (n := n) hSym)
    (ledger : AffectedNNFinalReplayLedger (n := n) d) :
    BooleanQ2.FPFRepresentable G :=
  fpfRepresentable_of_forall_finalFailedEquation
    (n := n) d.finalMap (d.forall_finalFailedEquation ledger)

/-- The affected-NN ledger generated from the canonical revival inventory and
the automatic non-top assignment. -/
noncomputable def automaticMultiRootAffectedNNFinalReplayLedger
    [NeZero n]
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card) :
    AffectedNNFinalReplayLedger
      (n := n)
      (automaticMultiRootTopShoreConstruction
        (n := n) (t := t) (hSym := hSym) mixedTrace hCard) :=
  automaticAffectedNNFinalReplayLedger
    (n := n) (t := t) (hSym := hSym)
    (automaticMultiRootTopShoreConstruction
      (n := n) (t := t) (hSym := hSym) mixedTrace hCard)
    hSeparated
    (automaticMultiRootTopShoreConstruction_factor_not_mem
      (n := n) (t := t) (hSym := hSym) mixedTrace hCard)

/-- Conditional automatic exact-symmetry endpoint.  The strict cardinal bound
is not asserted here, and destination separation remains explicit because it
does not follow from mixed nonzero provenance. -/
theorem automaticMultiRootTopShore_symm_eq
    [NeZero n]
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card) :
    Sym
      (automaticMultiRootTopShoreConstruction
        (n := n) (t := t) (hSym := hSym)
        mixedTrace hCard).finalMap.toFun = G :=
  (automaticMultiRootTopShoreConstruction
      (n := n) (t := t) (hSym := hSym) mixedTrace hCard).symm_eq
    (automaticMultiRootAffectedNNFinalReplayLedger
      (n := n) (t := t) (hSym := hSym)
      mixedTrace hSeparated hCard)

/-- Conditional automatic FPF endpoint from the same generated construction
and generated affected-NN ledger. -/
theorem automaticMultiRootTopShore_fpfRepresentable
    [NeZero n]
    (mixedTrace :
      ∀ mixed : MultiRootMixedOwner (n := n) (t := t) hSym,
        Set.Nonempty
          (fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) mixed.1))
    (hSeparated : NNDestinationSeparated (n := n) (t := t) (hSym := hSym))
    (hCard :
      ∀ q, IsMultiRootMixedDestination (n := n) (t := t) hSym q →
        (nnRevivalForbiddenTargets
            (n := n) (t := t) (hSym := hSym) q).card <
          (nonTopLocalFactors (n := n) (G := G) q).card) :
    BooleanQ2.FPFRepresentable G :=
  (automaticMultiRootTopShoreConstruction
      (n := n) (t := t) (hSym := hSym) mixedTrace hCard).fpfRepresentable
    (automaticMultiRootAffectedNNFinalReplayLedger
      (n := n) (t := t) (hSym := hSym)
      mixedTrace hSeparated hCard)

end MultiRootTopShoreConstruction

end PermGroupBoolean.Q2fpf
