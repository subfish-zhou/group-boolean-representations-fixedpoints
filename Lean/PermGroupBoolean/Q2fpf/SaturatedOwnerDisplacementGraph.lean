import PermGroupBoolean.Q2fpf.FullOwnerUnarySelector

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The edge carrier is the local-factor fibre at the fixed root `q.1`.
    Its owner and destination are read from the literal bank entry. -/
structure SaturatedOwnerDisplacementGraph
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    (bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat) where
  destination : LocalFactor (n := n) G q.1 →
    SourceOrbitQuotient (n := n) G
  transport : LocalFactor (n := n) G q.1 → (BoolSeq n ≃ BoolSeq n)
  destination_eq_other_end :
    ∀ e : LocalFactor (n := n) G q.1,
      match (bank.entryOf e).orientation with
      | .q1ZeroQ2Nonzero _ =>
          destination e = mergeWitnessQ2 (bank.entryOf e).companion.witness
      | .q1NonzeroQ2Zero _ =>
          destination e = mergeWitnessQ1 (bank.entryOf e).companion.witness
  transport_eq_orientation :
    ∀ e : LocalFactor (n := n) G q.1,
      match (bank.entryOf e).orientation with
      | .q1ZeroQ2Nonzero _ =>
          transport e = mergeTransportAlongWitnessEquiv
            (bank.entryOf e).companion.witness
      | .q1NonzeroQ2Zero _ =>
          transport e = (mergeTransportAlongWitnessEquiv
            (bank.entryOf e).companion.witness).symm

namespace SaturatedOwnerDisplacementGraph

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {hSym : Sym t = G}
variable {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
variable {hSat :
  fullOwnerUnarySelectorMixedForbiddenFactorsAt
      (n := n) (t := t) hSym q = Finset.univ}
variable (bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat)

private theorem localFactor_target_eq_of_root_eq_of_heq
    {q₁ q₂ : SourceOrbitQuotient (n := n) G}
    {a : LocalFactor (n := n) G q₁}
    {b : LocalFactor (n := n) G q₂}
    (hRoot : q₁ = q₂)
    (hPin : HEq a b) :
    a.target = b.target := by
  cases hRoot
  exact congrArg LocalFactor.target (eq_of_heq hPin)

noncomputable def build : SaturatedOwnerDisplacementGraph (n := n) q bank where
  destination e :=
    match (bank.entryOf e).orientation with
    | .q1ZeroQ2Nonzero _ =>
        mergeWitnessQ2 (bank.entryOf e).companion.witness
    | .q1NonzeroQ2Zero _ =>
        mergeWitnessQ1 (bank.entryOf e).companion.witness
  transport e :=
    match (bank.entryOf e).orientation with
    | .q1ZeroQ2Nonzero _ =>
        mergeTransportAlongWitnessEquiv
          (bank.entryOf e).companion.witness
    | .q1NonzeroQ2Zero _ =>
        (mergeTransportAlongWitnessEquiv
          (bank.entryOf e).companion.witness).symm
  destination_eq_other_end := fun e => by
    cases (bank.entryOf e).orientation <;> simp
  transport_eq_orientation := fun e => by
    cases (bank.entryOf e).orientation <;> simp

def graphSource (_g : SaturatedOwnerDisplacementGraph (n := n) q bank) :
    LocalFactor (n := n) G q.1 → SourceOrbitQuotient (n := n) G :=
  fun _ => q.1

def graphOwner (_g : SaturatedOwnerDisplacementGraph (n := n) q bank) :
    LocalFactor (n := n) G q.1 → FullOwnerUnarySelectorOwner (n := n) G :=
  bank.ownerOf

theorem source_eq_root (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) : graphSource bank g e = q.1 := rfl

theorem owner_eq_bank (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) : graphOwner bank g e = bank.ownerOf e := rfl

theorem transport_bijective
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    Function.Bijective (g.transport e) := by
  have he := g.transport_eq_orientation e
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h] at he
      rw [he]
      exact mergeTransportAlongWitnessEquiv_bijective
        (bank.entryOf e).companion.witness
  | q1NonzeroQ2Zero d =>
      simp [h] at he
      rw [he]
      exact (mergeTransportAlongWitnessEquiv
        (bank.entryOf e).companion.witness).symm.bijective

theorem transport_zero
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    g.transport e BoolSeq.zero = BoolSeq.zero := by
  have he := g.transport_eq_orientation e
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h] at he
      rw [he]
      exact mergeTransportAlongWitnessEquiv_zero
        (bank.entryOf e).companion.witness
  | q1NonzeroQ2Zero d =>
      simp [h] at he
      rw [he]
      apply (mergeTransportAlongWitnessEquiv
        (bank.entryOf e).companion.witness).injective
      simpa using mergeTransportAlongWitnessEquiv_zero
        (bank.entryOf e).companion.witness

theorem transport_nonzero_iff
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1)
    (x : BoolSeq n) :
    g.transport e x ≠ BoolSeq.zero ↔ x ≠ BoolSeq.zero := by
  have he := g.transport_eq_orientation e
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h] at he
      rw [he]
      exact mergeTransportAlongWitnessEquiv_nonzero_iff
        (bank.entryOf e).companion.witness x
  | q1NonzeroQ2Zero d =>
      simp [h] at he
      rw [he]
      simpa using
        (mergeTransportAlongWitnessEquiv_nonzero_iff
          (bank.entryOf e).companion.witness
          ((mergeTransportAlongWitnessEquiv
            (bank.entryOf e).companion.witness).symm x)).symm

def actualEquation
    (e : LocalFactor (n := n) G q.1) :
    MinimalOwnerFailedEquation (n := n) G
      (bank.entryOf e).owner.1 t :=
  (bank.entryOf e).equation

theorem actualEquation_is_entry_equation
    (e : LocalFactor (n := n) G q.1) :
    actualEquation bank e = (bank.entryOf e).equation := rfl

theorem actualEquation_provenance
    (e : LocalFactor (n := n) G q.1) :
    actualEquation bank e = (bank.entryOf e).equation ∧
      (bank.entryOf e).equation =
        fullOwnerUnarySelectorEquation (n := n) (t := t) hSym
          (bank.entryOf e).owner := by
  exact ⟨rfl, (bank.entryOf e).equation_provenance⟩

theorem actualEquation_failed
    (e : LocalFactor (n := n) G q.1) :
    t (actualEquation bank e).transportedRow ≠
      (t (actualEquation bank e).row).rightAct
        (actualEquation bank e).owner := by
  change t (bank.entryOf e).equation.transportedRow ≠
    (t (bank.entryOf e).equation.row).rightAct
      (bank.entryOf e).equation.owner
  exact (bank.entryOf e).covariance_failure

theorem actualEquation_row_orbit_eq_witness_q1
    (e : LocalFactor (n := n) G q.1) :
    (⟦(actualEquation bank e).row⟧ :
        SourceOrbitQuotient (n := n) G) =
      mergeWitnessQ1 (bank.entryOf e).companion.witness := by
  change
    (⟦(bank.entryOf e).equation.row⟧ :
        SourceOrbitQuotient (n := n) G) =
      mergeWitnessQ1 (bank.entryOf e).companion.witness
  rw [(bank.entryOf e).equation_provenance]
  rw [(bank.entryOf e).companion_provenance]
  simp [fullOwnerUnarySelectorMixedCompanion,
    mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty,
    SymFailureOccurrence.toVariableZeroPatchMergeWitness, mergeWitnessQ1]
  split <;> rfl

theorem actualEquation_transportedRow_orbit_eq_witness_q2
    (e : LocalFactor (n := n) G q.1) :
    (⟦(actualEquation bank e).transportedRow⟧ :
        SourceOrbitQuotient (n := n) G) =
      mergeWitnessQ2 (bank.entryOf e).companion.witness := by
  change
    (⟦(bank.entryOf e).equation.transportedRow⟧ :
        SourceOrbitQuotient (n := n) G) =
      mergeWitnessQ2 (bank.entryOf e).companion.witness
  rw [(bank.entryOf e).equation_provenance]
  rw [(bank.entryOf e).companion_provenance]
  simp [MinimalOwnerFailedEquation.transportedRow,
    fullOwnerUnarySelectorMixedCompanion,
    mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty,
    SymFailureOccurrence.toVariableZeroPatchMergeWitness, mergeWitnessQ2]
  split <;> rfl

theorem actualEntry_companion_root_eq_graphSource
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    (bank.entryOf e).companion.root = graphSource bank g e := by
  have hSel := (bank.entryOf e).selectedOrbit
  have hCompZero :
      (bank.entryOf e).companion.zeroOrbit = q := by
    rw [(bank.entryOf e).companion_provenance]
    exact hSel
  exact congrArg Subtype.val hCompZero

theorem actualEntry_transportedPin_eq_edge
    (e : LocalFactor (n := n) G q.1) :
    (bank.entryOf e).transportedPin = e :=
  (bank.entryOf e).transportedPin_eq

theorem actualEntry_companion_pinned_target_eq_edge
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    (bank.entryOf e).companion.pinned.target = e.target := by
  have hPinned :
      HEq (bank.entryOf e).companion.pinned
        (bank.entryOf e).transportedPin := by
    rw [(bank.entryOf e).companion_provenance]
    simpa [fullOwnerUnarySelectorMixedForbiddenLocalFactor,
      fullOwnerUnarySelectorMixedZeroOrbit, MixedCompanionData.zeroOrbit] using
      (bank.entryOf e).pin_provenance
  have hRoot :
      (bank.entryOf e).companion.root = q.1 := by
    simpa [graphSource] using
      actualEntry_companion_root_eq_graphSource bank g e
  exact
    (localFactor_target_eq_of_root_eq_of_heq hRoot hPinned).trans
      (congrArg LocalFactor.target
        (actualEntry_transportedPin_eq_edge bank e))

theorem actualEquation_sourceEndpoint_matches
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    match (bank.entryOf e).orientation with
    | .q1ZeroQ2Nonzero _ =>
        (⟦(actualEquation bank e).row⟧ :
            SourceOrbitQuotient (n := n) G) =
          graphSource bank g e
    | .q1NonzeroQ2Zero _ =>
        (⟦(actualEquation bank e).transportedRow⟧ :
            SourceOrbitQuotient (n := n) G) =
          graphSource bank g e := by
  have hRoot := (bank.entryOf e).companion.orientationRoot
  have hOrient := (bank.entryOf e).orientation_provenance
  rw [← hOrient] at hRoot
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h, graphSource] at hRoot ⊢
      exact ((actualEquation_row_orbit_eq_witness_q1 bank e).trans hRoot.symm).trans
        (actualEntry_companion_root_eq_graphSource bank g e)
  | q1NonzeroQ2Zero d =>
      simp [h, graphSource] at hRoot ⊢
      exact ((actualEquation_transportedRow_orbit_eq_witness_q2 bank e).trans
        hRoot.symm).trans
        (actualEntry_companion_root_eq_graphSource bank g e)

theorem actualEquation_destinationEndpoint_matches
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    match (bank.entryOf e).orientation with
    | .q1ZeroQ2Nonzero _ =>
        (⟦(actualEquation bank e).transportedRow⟧ :
            SourceOrbitQuotient (n := n) G) =
          g.destination e
    | .q1NonzeroQ2Zero _ =>
        (⟦(actualEquation bank e).row⟧ :
            SourceOrbitQuotient (n := n) G) =
          g.destination e := by
  have hDest := g.destination_eq_other_end e
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h] at hDest ⊢
      exact (actualEquation_transportedRow_orbit_eq_witness_q2 bank e).trans
        hDest.symm
  | q1NonzeroQ2Zero d =>
      simp [h] at hDest ⊢
      exact (actualEquation_row_orbit_eq_witness_q1 bank e).trans hDest.symm

theorem actualEquation_outputs_match_transport
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    match (bank.entryOf e).orientation with
    | .q1ZeroQ2Nonzero d =>
        t (sourceOrbitRepresentative (n := n) G (g.destination e)) =
          g.transport e d.pinned.target
    | .q1NonzeroQ2Zero d =>
        t (sourceOrbitRepresentative (n := n) G (g.destination e)) =
          g.transport e d.pinned.target := by
  have hDest := g.destination_eq_other_end e
  have hTransport := g.transport_eq_orientation e
  have hRoot := (bank.entryOf e).companion.orientationRoot
  have hOrient := (bank.entryOf e).orientation_provenance
  rw [← hOrient] at hRoot
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero d =>
      simp [h] at hDest hTransport hRoot ⊢
      rw [hDest, hTransport]
      simpa [mergeWitnessQ2] using d.orientedTargetEquation
  | q1NonzeroQ2Zero d =>
      simp [h] at hDest hTransport hRoot ⊢
      rw [hDest, hTransport]
      apply (mergeTransportAlongWitnessEquiv
        (bank.entryOf e).companion.witness).injective
      simpa using d.rootQ2TargetEquation.symm

theorem actualDestination_eq_transport
    (g : SaturatedOwnerDisplacementGraph (n := n) q bank)
    (e : LocalFactor (n := n) G q.1) :
    t (sourceOrbitRepresentative (n := n) G (g.destination e)) =
      g.transport e e.target := by
  have hDestination := g.destination_eq_other_end e
  have hTransport := g.transport_eq_orientation e
  have hOrientation := (bank.entryOf e).orientation_provenance
  have hBaseline :=
    (bank.entryOf e).companion.baselineDestinationOutput_eq_transport_pinned
  rw [← hOrientation] at hBaseline
  have hPinnedTarget :=
    actualEntry_companion_pinned_target_eq_edge bank g e
  cases h : (bank.entryOf e).orientation with
  | q1ZeroQ2Nonzero data =>
      simp [h] at hDestination hTransport hBaseline
      rw [hDestination, hTransport]
      simpa [hPinnedTarget] using hBaseline
  | q1NonzeroQ2Zero data =>
      simp [h] at hDestination hTransport hBaseline
      rw [hDestination, hTransport]
      simpa [hPinnedTarget] using hBaseline

end SaturatedOwnerDisplacementGraph

end PermGroupBoolean.Q2fpf
