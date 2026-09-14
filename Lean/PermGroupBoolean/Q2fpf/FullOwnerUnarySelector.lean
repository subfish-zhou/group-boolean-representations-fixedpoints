import PermGroupBoolean.Q2fpf.MinimalOwnerFailedEquation
import PermGroupBoolean.Q2fpf.ZZMixedCompanion
import Mathlib.Data.Set.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The full minimal proper-overgroup inventory attached to `G`. -/
noncomputable def fullOwnerUnarySelectorInventory
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Subgroup (Equiv.Perm (Fin n))) :=
  minimalProperOvergroupsFinset (n := n) G

/-- The attached full owner inventory, convenient for owner-indexed selectors. -/
noncomputable abbrev fullOwnerUnarySelectorAttachedInventory
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  (fullOwnerUnarySelectorInventory (n := n) G).attach

/-- One owner from the full minimal proper-overgroup inventory. -/
noncomputable abbrev FullOwnerUnarySelectorOwner
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  {H // H ∈ fullOwnerUnarySelectorInventory (n := n) G}

@[simp] theorem mem_fullOwnerUnarySelectorInventory_iff
    {G H : Subgroup (Equiv.Perm (Fin n))} :
    H ∈ fullOwnerUnarySelectorInventory (n := n) G ↔
      IsMinimalProperOvergroup G H := by
  simp [fullOwnerUnarySelectorInventory,
    mem_minimalProperOvergroupsFinset_iff]

theorem fullOwnerUnarySelectorOwner_isMinimalProperOvergroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    IsMinimalProperOvergroup G owner.1 :=
  (mem_fullOwnerUnarySelectorInventory_iff (n := n) (G := G) (H := owner.1)).1 owner.2

theorem fullOwnerUnarySelectorOwner_isProperOvergroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    G < owner.1 :=
  (fullOwnerUnarySelectorOwner_isMinimalProperOvergroup (n := n) owner).1

/-- The automatic failed equation attached to one owner in the full inventory. -/
noncomputable def fullOwnerUnarySelectorEquation
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    MinimalOwnerFailedEquation (n := n) G owner.1 t :=
  MinimalOwnerFailedEquation.ofSymEqOfLt
    (n := n)
    (G := G)
    (H := owner.1)
    (t := t)
    hSym
    (fullOwnerUnarySelectorOwner_isProperOvergroup (n := n) owner)

/-- Three-way automatic selector for one owner, with the impossible ZZ branch
removed using `MinimalOwnerFailedEquation.zz_impossible`. -/
inductive FullOwnerUnarySelectorBranch
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (m : MinimalOwnerFailedEquation (n := n) G H t) : Type
  | nn
      (row_nonzero : t m.row ≠ BoolSeq.zero)
      (transported_nonzero : t m.transportedRow ≠ BoolSeq.zero) :
      FullOwnerUnarySelectorBranch m
  | zn
      (row_zero : t m.row = BoolSeq.zero)
      (transported_nonzero : t m.transportedRow ≠ BoolSeq.zero) :
      FullOwnerUnarySelectorBranch m
  | nz
      (row_nonzero : t m.row ≠ BoolSeq.zero)
      (transported_zero : t m.transportedRow = BoolSeq.zero) :
      FullOwnerUnarySelectorBranch m

/-- Automatic three-way selector attached to a concrete failed equation. -/
noncomputable def fullOwnerUnarySelectorBranchOfEquation
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (m : MinimalOwnerFailedEquation (n := n) G H t) :
    FullOwnerUnarySelectorBranch m := by
  classical
  by_cases hRowZero : t m.row = BoolSeq.zero
  · by_cases hTransportedZero : t m.transportedRow = BoolSeq.zero
    · exact False.elim (m.zz_impossible hRowZero hTransportedZero)
    · exact .zn hRowZero hTransportedZero
  · by_cases hTransportedZero : t m.transportedRow = BoolSeq.zero
    · exact .nz hRowZero hTransportedZero
    · exact .nn hRowZero hTransportedZero

/-- Automatic three-way selector attached to one owner from the full
inventory. -/
noncomputable def fullOwnerUnarySelectorBranch
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    FullOwnerUnarySelectorBranch
      (n := n)
      (G := G)
      (H := owner.1)
      (t := t)
      (fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner) :=
  fullOwnerUnarySelectorBranchOfEquation
    (n := n)
    (fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner)

/-- The `H`-event trace on the variable-zero patch space for one full-owner
inventory item. -/
def fullOwnerUnarySelectorEventTrace
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    Set (VariableZeroPatchData (n := n) G t) :=
  variableZeroPatchEventTrace (n := n) (G := G) t owner.1

/-- A nonempty actual event trace forces the exact selector equation for its
owner to have mixed zero/nonzero orientation. -/
theorem fullOwnerUnarySelectorEquation_mixed_of_eventTrace_nonempty
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace
          (n := n) (G := G) (t := t) owner)) :
    (t (fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).row = BoolSeq.zero ∧
      t (fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).transportedRow ≠ BoolSeq.zero) ∨
    (t (fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).row ≠ BoolSeq.zero ∧
      t (fullOwnerUnarySelectorEquation
          (n := n) (t := t) hSym owner).transportedRow = BoolSeq.zero) := by
  let m := fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  cases hBranch : fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn hRowNonzero hTransportedNonzero =>
      rcases hTrace with ⟨D, hD⟩
      have hOwnerNot :
          m.owner ∉ Sym (variableZeroPatchNowhereZeroGMap D).toFun :=
        m.owner_not_mem_patchedSym_of_nn D hRowNonzero hTransportedNonzero
      exact False.elim <|
        hOwnerNot (IsGMap.le_Sym hD m.owner_mem)
  | zn hRowZero hTransportedNonzero =>
      exact Or.inl ⟨hRowZero, hTransportedNonzero⟩
  | nz hRowNonzero hTransportedZero =>
      exact Or.inr ⟨hRowNonzero, hTransportedZero⟩

/-- When the event trace is nonempty, the mixed companion data is extracted
automatically from `hSym` and minimal properness, with no caller-supplied
failed equation or route. -/
noncomputable def fullOwnerUnarySelectorMixedCompanion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner)) :
    MixedCompanionData (n := n) G t owner.1 :=
  mixedCompanionDataOfSymmEqOfLtOfEventTraceNonempty
    (n := n)
    (G := G)
    (H := owner.1)
    (t := t)
    (isGMap_of_Sym_eq hSym)
    hSym
    (fullOwnerUnarySelectorOwner_isProperOvergroup (n := n) owner)
    hTrace

/-- The automatically selected zero orbit for a mixed full-owner trace. -/
noncomputable def fullOwnerUnarySelectorMixedZeroOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner)) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  (fullOwnerUnarySelectorMixedCompanion (n := n) (t := t) hSym owner hTrace).zeroOrbit

/-- The unique forbidden local factor automatically selected for a mixed
full-owner trace. -/
noncomputable def fullOwnerUnarySelectorMixedForbiddenLocalFactor
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner)) :
    LocalFactor (n := n) G
      (fullOwnerUnarySelectorMixedZeroOrbit
        (n := n) (t := t) hSym owner hTrace).1 := by
  simpa [fullOwnerUnarySelectorMixedZeroOrbit, MixedCompanionData.zeroOrbit] using
    (fullOwnerUnarySelectorMixedCompanion
      (n := n) (t := t) hSym owner hTrace).pinned

theorem fullOwnerUnarySelector_mixedTraceRootPinned
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner))
    {D : VariableZeroPatchData (n := n) G t}
    (hD :
      D ∈ fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner) :
    D.zeroOrbitLocalFactor
        (fullOwnerUnarySelectorMixedZeroOrbit
          (n := n) (t := t) hSym owner hTrace).1
        (fullOwnerUnarySelectorMixedZeroOrbit
          (n := n) (t := t) hSym owner hTrace).2 =
      fullOwnerUnarySelectorMixedForbiddenLocalFactor
        (n := n) (t := t) hSym owner hTrace := by
  simpa [fullOwnerUnarySelectorMixedZeroOrbit,
    fullOwnerUnarySelectorMixedForbiddenLocalFactor,
    MixedCompanionData.zeroOrbit] using
    (fullOwnerUnarySelectorMixedCompanion
      (n := n) (t := t) hSym owner hTrace).traceRootPinned hD

/-- The mixed avoidance condition: if the owner trace is nonempty, `D` avoids
the automatically selected unary forbidden local factor on the automatically
selected zero orbit. -/
noncomputable def fullOwnerUnarySelectorAvoidsMixedPin
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  by
    classical
    exact
      if hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner) then
        D.zeroOrbitLocalFactor
            (fullOwnerUnarySelectorMixedZeroOrbit
              (n := n) (t := t) hSym owner hTrace).1
            (fullOwnerUnarySelectorMixedZeroOrbit
              (n := n) (t := t) hSym owner hTrace).2 ≠
          fullOwnerUnarySelectorMixedForbiddenLocalFactor
            (n := n) (t := t) hSym owner hTrace
      else
        True

/-- Per-owner avoidance predicate driven entirely by the automatic selector.  In
the NN branch no avoidance hypothesis is requested. -/
def fullOwnerUnarySelectorAvoidsOwner
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) : Prop :=
  match fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | .nn _ _ => True
  | .zn _ _ => fullOwnerUnarySelectorAvoidsMixedPin (n := n) (t := t) hSym D owner
  | .nz _ _ => fullOwnerUnarySelectorAvoidsMixedPin (n := n) (t := t) hSym D owner

/-- The global full-inventory avoidance predicate. -/
def fullOwnerUnarySelectorAvoidingPredicate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t) : Prop :=
  ∀ owner : FullOwnerUnarySelectorOwner (n := n) G,
    fullOwnerUnarySelectorAvoidsOwner (n := n) (t := t) hSym D owner

/-- For a fixed zero orbit `q`, collect all distinct mixed forbidden local
factors produced by automatic full-owner unary selectors whose mixed trace is
nonempty and whose selected mixed zero orbit equals `q`. -/
noncomputable def fullOwnerUnarySelectorMixedForbiddenFactorsAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :
    Finset (LocalFactor (n := n) G q.1) := by
  classical
  exact
    (Finset.univ : Finset (LocalFactor (n := n) G q.1)).filter
      (fun a =>
        ∃ owner : FullOwnerUnarySelectorOwner (n := n) G,
          ∃ hTrace :
            Set.Nonempty
              (fullOwnerUnarySelectorEventTrace
                (n := n) (G := G) (t := t) owner),
            ∃ hq :
              fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace = q,
              HEq
                (fullOwnerUnarySelectorMixedForbiddenLocalFactor
                  (n := n) (t := t) hSym owner hTrace)
                a)

theorem fullOwnerUnarySelectorMixedForbiddenLocalFactor_mem_forbiddenFactorsAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hTrace :
      Set.Nonempty
        (fullOwnerUnarySelectorEventTrace (n := n) (G := G) (t := t) owner)) :
    fullOwnerUnarySelectorMixedForbiddenLocalFactor
        (n := n) (t := t) hSym owner hTrace ∈
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
        (n := n) (t := t) hSym
        (fullOwnerUnarySelectorMixedZeroOrbit
          (n := n) (t := t) hSym owner hTrace) := by
  classical
  refine Finset.mem_filter.2 ?_
  refine ⟨by simp, ?_⟩
  refine ⟨owner, hTrace, rfl, ?_⟩
  simp

/-- A literal mixed selector witness after transporting its selected pin to a
fixed zero orbit.  All fields are obtained from the existing full-owner
selector, rather than from synthetic packet data. -/
structure SaturatedUnaryOwnerBankEntry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (a : LocalFactor (n := n) G q.1) where
  owner : FullOwnerUnarySelectorOwner (n := n) G
  trace :
    Set.Nonempty
      (fullOwnerUnarySelectorEventTrace
        (n := n) (G := G) (t := t) owner)
  selectedOrbit :
    fullOwnerUnarySelectorMixedZeroOrbit
        (n := n) (t := t) hSym owner trace = q
  transportedPin : LocalFactor (n := n) G q.1
  transportedPin_eq : transportedPin = a
  pin_provenance :
    HEq
      (fullOwnerUnarySelectorMixedForbiddenLocalFactor
        (n := n) (t := t) hSym owner trace)
      transportedPin
  equation :
    MinimalOwnerFailedEquation (n := n) G owner.1 t
  equation_provenance :
    equation =
      fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  covariance_failure :
    t (equation.row.rightAct equation.owner) ≠
      (t equation.row).rightAct equation.owner
  mixed_equation :
    (t equation.row = BoolSeq.zero ∧
      t equation.transportedRow ≠ BoolSeq.zero) ∨
    (t equation.row ≠ BoolSeq.zero ∧
      t equation.transportedRow = BoolSeq.zero)
  companion :
    MixedCompanionData (n := n) G t owner.1
  companion_provenance :
    companion =
      fullOwnerUnarySelectorMixedCompanion
        (n := n) (t := t) hSym owner trace
  orientation :
    MixedCompanionOrientation (n := n) t companion.witness
  orientation_provenance :
    orientation = companion.orientation

/-- Literal saturation of the mixed forbidden-factor inventory at `q`. -/
def fullOwnerUnarySelectorMixedForbiddenFactorsAtSaturated
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :
    Prop :=
  fullOwnerUnarySelectorMixedForbiddenFactorsAt
      (n := n) (t := t) hSym q = Finset.univ

theorem fullOwnerUnarySelectorExistsSaturatedEntry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ)
    (a : LocalFactor (n := n) G q.1) :
    Nonempty (SaturatedUnaryOwnerBankEntry (n := n) hSym q a) := by
  classical
  have ha :
      a ∈ fullOwnerUnarySelectorMixedForbiddenFactorsAt
        (n := n) (t := t) hSym q := by
    rw [hSat]
    simp
  rcases (Finset.mem_filter.1 ha).2 with ⟨owner, hTrace, hq, hPin⟩
  let transportedPin :
      LocalFactor (n := n) G q.1 :=
    hq ▸ fullOwnerUnarySelectorMixedForbiddenLocalFactor
      (n := n) (t := t) hSym owner hTrace
  refine ⟨
    { owner := owner
      trace := hTrace
      selectedOrbit := hq
      transportedPin := transportedPin
      transportedPin_eq := ?_
      pin_provenance := ?_
      equation := fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
      equation_provenance := rfl
      covariance_failure :=
        (fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner).failedEquation
      mixed_equation :=
        fullOwnerUnarySelectorEquation_mixed_of_eventTrace_nonempty
          (n := n) (t := t) hSym owner hTrace
      companion := fullOwnerUnarySelectorMixedCompanion
        (n := n) (t := t) hSym owner hTrace
      companion_provenance := rfl
      orientation := (fullOwnerUnarySelectorMixedCompanion
        (n := n) (t := t) hSym owner hTrace).orientation
      orientation_provenance := rfl }⟩
  · have hEq : transportedPin = a := by
      dsimp [transportedPin]
      cases hq
      exact eq_of_heq hPin
    exact hEq
  · exact (by simp [transportedPin])

noncomputable def fullOwnerUnarySelectorSaturatedEntry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ)
    (a : LocalFactor (n := n) G q.1) :
    SaturatedUnaryOwnerBankEntry (n := n) hSym q a :=
  Classical.choice
    (fullOwnerUnarySelectorExistsSaturatedEntry (n := n) hSym hSat a)

/-- The owner selected for a factor in a saturated orbit. -/
noncomputable def saturatedUnaryOwnerOf
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ)
    (a : LocalFactor (n := n) G q.1) :
    FullOwnerUnarySelectorOwner (n := n) G :=
  (fullOwnerUnarySelectorSaturatedEntry (n := n) hSym hSat a).owner

/-- The owner map selected from literal saturation is injective. -/
theorem saturatedUnaryOwnerOf_injective
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ) :
    Function.Injective (saturatedUnaryOwnerOf (n := n) hSym hSat) := by
  classical
  intro a b hab
  let ea := fullOwnerUnarySelectorSaturatedEntry (n := n) hSym hSat a
  let eb := fullOwnerUnarySelectorSaturatedEntry (n := n) hSym hSat b
  have ho : ea.owner = eb.owner := by
    simpa [ea, eb, saturatedUnaryOwnerOf] using hab
  have hpin_general :
      ∀ (e₁ : SaturatedUnaryOwnerBankEntry (n := n) hSym q a)
        (e₂ : SaturatedUnaryOwnerBankEntry (n := n) hSym q b),
        e₁.owner = e₂.owner → e₁.transportedPin = e₂.transportedPin := by
    intro e₁ e₂ he
    cases e₁ with
    | mk owner₁ trace₁ selectedOrbit₁ transportedPin₁ transportedPin_eq₁
        pin_provenance₁ equation₁ equation_provenance₁ covariance_failure₁
        mixed_equation₁ companion₁ companion_provenance₁ orientation₁
        orientation_provenance₁ =>
      cases e₂ with
      | mk owner₂ trace₂ selectedOrbit₂ transportedPin₂ transportedPin_eq₂
          pin_provenance₂ equation₂ equation_provenance₂ covariance_failure₂
          mixed_equation₂ companion₂ companion_provenance₂ orientation₂
          orientation_provenance₂ =>
        cases he
        have htr : trace₁ = trace₂ := Subsingleton.elim _ _
        cases htr
        have hq' : selectedOrbit₁ = selectedOrbit₂ := Subsingleton.elim _ _
        cases hq'
        exact eq_of_heq (pin_provenance₁.symm.trans pin_provenance₂)
  have hpin := hpin_general ea eb ho
  exact ea.transportedPin_eq.symm.trans (hpin.trans eb.transportedPin_eq)

/-- The public bank of all literal mixed selector witnesses at a saturated
zero orbit. -/
structure SaturatedUnaryOwnerBank
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ) where
  ownerOf : LocalFactor (n := n) G q.1 → FullOwnerUnarySelectorOwner (n := n) G
  entryOf : ∀ a, SaturatedUnaryOwnerBankEntry (n := n) hSym q a
  ownerOf_eq : ∀ a, ownerOf a = (entryOf a).owner
  injective_ownerOf : Function.Injective ownerOf

noncomputable def saturatedUnaryOwnerBank
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t)
    (hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ) :
    SaturatedUnaryOwnerBank (n := n) hSym q hSat where
  ownerOf := saturatedUnaryOwnerOf (n := n) hSym hSat
  entryOf := fullOwnerUnarySelectorSaturatedEntry (n := n) hSym hSat
  ownerOf_eq := fun _ => rfl
  injective_ownerOf := saturatedUnaryOwnerOf_injective (n := n) hSym hSat

/-- A genuine displacement edge between two entries of a saturated unary
owner bank.  Its endpoints are definitionally tied back to `bank.entryOf`. -/
structure SaturatedUnaryOwnerBank.OwnerDisplacementEdge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    (bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat)
    (a b : LocalFactor (n := n) G q.1) where
  sourceEntry : SaturatedUnaryOwnerBankEntry (n := n) hSym q a
  sourceEntry_eq : sourceEntry = bank.entryOf a
  targetEntry : SaturatedUnaryOwnerBankEntry (n := n) hSym q b
  targetEntry_eq : targetEntry = bank.entryOf b
  owner_ne : sourceEntry.owner ≠ targetEntry.owner
  transportedPin_ne : sourceEntry.transportedPin ≠ targetEntry.transportedPin

namespace SaturatedUnaryOwnerBank

/-- Package the displacement from the entry over `a` to the entry over any
different factor `b`. -/
def ownerDisplacementEdge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    (bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat)
    {a b : LocalFactor (n := n) G q.1}
    (hba : b ≠ a) :
    bank.OwnerDisplacementEdge a b := by
  have hOwnerOf : bank.ownerOf a ≠ bank.ownerOf b := by
    intro h
    exact hba (bank.injective_ownerOf h).symm
  refine
    { sourceEntry := bank.entryOf a
      sourceEntry_eq := rfl
      targetEntry := bank.entryOf b
      targetEntry_eq := rfl
      owner_ne := ?_
      transportedPin_ne := ?_ }
  · intro h
    apply hOwnerOf
    rw [bank.ownerOf_eq a, bank.ownerOf_eq b]
    exact h
  · intro h
    apply hba
    exact ((bank.entryOf b).transportedPin_eq.symm.trans
      (h.symm.trans (bank.entryOf a).transportedPin_eq))

/-- The target companion carried by a displacement edge. -/
def OwnerDisplacementEdge.targetCompanion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (_edge : bank.OwnerDisplacementEdge a b) :
    MixedCompanionData (n := n) G t (bank.entryOf b).owner.1 :=
  (bank.entryOf b).companion

@[simp] theorem OwnerDisplacementEdge.sourceEntry_owner_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (edge : bank.OwnerDisplacementEdge a b) :
    edge.sourceEntry.owner = bank.ownerOf a := by
  rw [edge.sourceEntry_eq, bank.ownerOf_eq]

@[simp] theorem OwnerDisplacementEdge.targetEntry_owner_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (edge : bank.OwnerDisplacementEdge a b) :
    edge.targetEntry.owner = bank.ownerOf b := by
  rw [edge.targetEntry_eq, bank.ownerOf_eq]

theorem OwnerDisplacementEdge.targetCompanion_eq_entryOf
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (edge : bank.OwnerDisplacementEdge a b) :
    edge.targetCompanion = (bank.entryOf b).companion :=
  rfl

@[simp] theorem OwnerDisplacementEdge.targetTransportedPin_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (edge : bank.OwnerDisplacementEdge a b) :
    edge.targetEntry.transportedPin = b := by
  rw [edge.targetEntry_eq]
  exact (bank.entryOf b).transportedPin_eq

theorem OwnerDisplacementEdge.targetCompanion_zeroOrbit_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {hSym : Sym t = G}
    {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t}
    {hSat :
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q = Finset.univ}
    {bank : SaturatedUnaryOwnerBank (n := n) hSym q hSat}
    {a b : LocalFactor (n := n) G q.1}
    (edge : bank.OwnerDisplacementEdge a b) :
    edge.targetCompanion.zeroOrbit = q := by
  rw [edge.targetCompanion_eq_entryOf]
  rw [(bank.entryOf b).companion_provenance]
  exact (bank.entryOf b).selectedOrbit

end SaturatedUnaryOwnerBank

theorem fullOwnerUnarySelectorExistsNotMem_forbiddenFactorsAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :
    ∃ a : LocalFactor (n := n) G q.1,
      a ∉ fullOwnerUnarySelectorMixedForbiddenFactorsAt
        (n := n) (t := t) hSym q := by
  classical
  let s :=
    fullOwnerUnarySelectorMixedForbiddenFactorsAt
      (n := n) (t := t) hSym q
  have hs : (s.card : ENat) < ENat.card (LocalFactor (n := n) G q.1) := by
    simpa [ENat.card_eq_coe_fintype_card] using hUnsaturated q
  exact Finset.exists_not_mem_of_card_lt_enatCard hs

/-- Orbitwise local-factor assignment chosen automatically from strict
unsaturation of the mixed forbidden factor inventory at every zero orbit. -/
noncomputable def fullOwnerUnarySelectorUnsaturatedAssignment
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1)) :
    ZeroOrbitAssignment (n := n) (G := G) t :=
  fun q =>
    Classical.choose
      (fullOwnerUnarySelectorExistsNotMem_forbiddenFactorsAt
        (n := n) (t := t) hSym hUnsaturated q)

theorem fullOwnerUnarySelectorUnsaturatedAssignment_not_mem_forbiddenFactorsAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1))
    (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) :
    fullOwnerUnarySelectorUnsaturatedAssignment
        (n := n) (t := t) hSym hUnsaturated q ∉
      fullOwnerUnarySelectorMixedForbiddenFactorsAt
        (n := n) (t := t) hSym q :=
  Classical.choose_spec
    (fullOwnerUnarySelectorExistsNotMem_forbiddenFactorsAt
      (n := n) (t := t) hSym hUnsaturated q)

/-- The variable zero patch built automatically from the orbitwise strict
unsaturation hypothesis. -/
noncomputable def fullOwnerUnarySelectorUnsaturatedPatch
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1)) :
    VariableZeroPatchData (n := n) G t :=
  zeroOrbitAssignmentPatch
    (n := n)
    (t := t)
    (ht := isGMap_of_Sym_eq hSym)
    (fullOwnerUnarySelectorUnsaturatedAssignment
      (n := n) (t := t) hSym hUnsaturated)

theorem fullOwnerUnarySelectorUnsaturatedPatch_avoidingPredicate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1)) :
    fullOwnerUnarySelectorAvoidingPredicate (n := n) (t := t) hSym
      (fullOwnerUnarySelectorUnsaturatedPatch
        (n := n) (t := t) hSym hUnsaturated) := by
  classical
  intro owner
  cases hBranch : fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn _ _ =>
      simp [fullOwnerUnarySelectorAvoidsOwner, hBranch]
  | zn _ _ =>
      by_cases hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) owner)
      ·
        have hMem :
            fullOwnerUnarySelectorMixedForbiddenLocalFactor
                (n := n) (t := t) hSym owner hTrace ∈
              fullOwnerUnarySelectorMixedForbiddenFactorsAt
                (n := n) (t := t) hSym
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) :=
          fullOwnerUnarySelectorMixedForbiddenLocalFactor_mem_forbiddenFactorsAt
            (n := n) (t := t) hSym owner hTrace
        have hNotMem :
            fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) ∉
              fullOwnerUnarySelectorMixedForbiddenFactorsAt
                (n := n) (t := t) hSym
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) :=
          fullOwnerUnarySelectorUnsaturatedAssignment_not_mem_forbiddenFactorsAt
            (n := n) (t := t) hSym hUnsaturated
            (fullOwnerUnarySelectorMixedZeroOrbit
              (n := n) (t := t) hSym owner hTrace)
        have hNe :
            fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) ≠
              fullOwnerUnarySelectorMixedForbiddenLocalFactor
                (n := n) (t := t) hSym owner hTrace := by
          intro hEq
          exact hNotMem (hEq ▸ hMem)
        have hPatchAt :
            (fullOwnerUnarySelectorUnsaturatedPatch
              (n := n) (t := t) hSym hUnsaturated).zeroOrbitLocalFactor
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace).1
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace).2 =
              fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) := by
          change
            (variableZeroPatchDataEquivZeroOrbitFamily
              (n := n) (G := G) (t := t) (isGMap_of_Sym_eq hSym))
              (fullOwnerUnarySelectorUnsaturatedPatch
                (n := n) (t := t) hSym hUnsaturated)
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace) =
              fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace)
          simp [fullOwnerUnarySelectorUnsaturatedPatch,
            zeroOrbitAssignmentPatch]
        simpa [fullOwnerUnarySelectorAvoidsOwner, hBranch,
          fullOwnerUnarySelectorAvoidsMixedPin, hTrace, hPatchAt] using hNe
      ·
        simp [fullOwnerUnarySelectorAvoidsOwner, hBranch,
          fullOwnerUnarySelectorAvoidsMixedPin, hTrace]
  | nz _ _ =>
      by_cases hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) owner)
      ·
        have hMem :
            fullOwnerUnarySelectorMixedForbiddenLocalFactor
                (n := n) (t := t) hSym owner hTrace ∈
              fullOwnerUnarySelectorMixedForbiddenFactorsAt
                (n := n) (t := t) hSym
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) :=
          fullOwnerUnarySelectorMixedForbiddenLocalFactor_mem_forbiddenFactorsAt
            (n := n) (t := t) hSym owner hTrace
        have hNotMem :
            fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) ∉
              fullOwnerUnarySelectorMixedForbiddenFactorsAt
                (n := n) (t := t) hSym
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) :=
          fullOwnerUnarySelectorUnsaturatedAssignment_not_mem_forbiddenFactorsAt
            (n := n) (t := t) hSym hUnsaturated
            (fullOwnerUnarySelectorMixedZeroOrbit
              (n := n) (t := t) hSym owner hTrace)
        have hNe :
            fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) ≠
              fullOwnerUnarySelectorMixedForbiddenLocalFactor
                (n := n) (t := t) hSym owner hTrace := by
          intro hEq
          exact hNotMem (hEq ▸ hMem)
        have hPatchAt :
            (fullOwnerUnarySelectorUnsaturatedPatch
              (n := n) (t := t) hSym hUnsaturated).zeroOrbitLocalFactor
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace).1
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace).2 =
              fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace) := by
          change
            (variableZeroPatchDataEquivZeroOrbitFamily
              (n := n) (G := G) (t := t) (isGMap_of_Sym_eq hSym))
              (fullOwnerUnarySelectorUnsaturatedPatch
                (n := n) (t := t) hSym hUnsaturated)
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace) =
              fullOwnerUnarySelectorUnsaturatedAssignment
                (n := n) (t := t) hSym hUnsaturated
                (fullOwnerUnarySelectorMixedZeroOrbit
                  (n := n) (t := t) hSym owner hTrace)
          simp [fullOwnerUnarySelectorUnsaturatedPatch,
            zeroOrbitAssignmentPatch]
        simpa [fullOwnerUnarySelectorAvoidsOwner, hBranch,
          fullOwnerUnarySelectorAvoidsMixedPin, hTrace, hPatchAt] using hNe
      ·
        simp [fullOwnerUnarySelectorAvoidsOwner, hBranch,
          fullOwnerUnarySelectorAvoidsMixedPin, hTrace]

theorem fullOwnerUnarySelector_not_isGMap_of_avoidsOwner
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (owner : FullOwnerUnarySelectorOwner (n := n) G)
    (hAvoid :
      fullOwnerUnarySelectorAvoidsOwner (n := n) (t := t) hSym D owner) :
    ¬ IsGMap owner.1 (variableZeroPatchNowhereZeroGMap D).toFun := by
  let m := fullOwnerUnarySelectorEquation (n := n) (t := t) hSym owner
  cases hBranch : fullOwnerUnarySelectorBranch (n := n) (t := t) hSym owner with
  | nn hRowNonzero hTransportedNonzero =>
      intro hPatchedH
      have hOwnerNot :
          m.owner ∉ Sym (variableZeroPatchNowhereZeroGMap D).toFun :=
        m.owner_not_mem_patchedSym_of_nn D hRowNonzero hTransportedNonzero
      exact hOwnerNot (IsGMap.le_Sym hPatchedH m.owner_mem)
  | zn _ _ =>
      intro hPatchedH
      have hDTrace :
          D ∈ fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) owner := hPatchedH
      have hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) owner) :=
        ⟨D, hDTrace⟩
      have hAvoidMixed :
          fullOwnerUnarySelectorAvoidsMixedPin
            (n := n) (t := t) hSym D owner := by
        simpa [fullOwnerUnarySelectorAvoidsOwner, hBranch] using hAvoid
      have hNe :
          D.zeroOrbitLocalFactor
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace).1
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace).2 ≠
            fullOwnerUnarySelectorMixedForbiddenLocalFactor
              (n := n) (t := t) hSym owner hTrace := by
        simpa [fullOwnerUnarySelectorAvoidsMixedPin, hTrace] using hAvoidMixed
      exact hNe <|
        fullOwnerUnarySelector_mixedTraceRootPinned
          (n := n) (t := t) hSym owner hTrace hDTrace
  | nz _ _ =>
      intro hPatchedH
      have hDTrace :
          D ∈ fullOwnerUnarySelectorEventTrace
            (n := n) (G := G) (t := t) owner := hPatchedH
      have hTrace :
          Set.Nonempty
            (fullOwnerUnarySelectorEventTrace
              (n := n) (G := G) (t := t) owner) :=
        ⟨D, hDTrace⟩
      have hAvoidMixed :
          fullOwnerUnarySelectorAvoidsMixedPin
            (n := n) (t := t) hSym D owner := by
        simpa [fullOwnerUnarySelectorAvoidsOwner, hBranch] using hAvoid
      have hNe :
          D.zeroOrbitLocalFactor
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace).1
              (fullOwnerUnarySelectorMixedZeroOrbit
                (n := n) (t := t) hSym owner hTrace).2 ≠
            fullOwnerUnarySelectorMixedForbiddenLocalFactor
              (n := n) (t := t) hSym owner hTrace := by
        simpa [fullOwnerUnarySelectorAvoidsMixedPin, hTrace] using hAvoidMixed
      exact hNe <|
        fullOwnerUnarySelector_mixedTraceRootPinned
          (n := n) (t := t) hSym owner hTrace hDTrace

theorem fullOwnerUnarySelector_excludes_inventoryOwner
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (hAvoid :
      fullOwnerUnarySelectorAvoidingPredicate (n := n) (t := t) hSym D)
    (owner : FullOwnerUnarySelectorOwner (n := n) G) :
    ¬ IsGMap owner.1 (variableZeroPatchNowhereZeroGMap D).toFun :=
  fullOwnerUnarySelector_not_isGMap_of_avoidsOwner
    (n := n) (t := t) hSym D owner (hAvoid owner)

theorem fullOwnerUnarySelector_allMinimalProperOvergroups_excluded
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (hAvoid :
      fullOwnerUnarySelectorAvoidingPredicate (n := n) (t := t) hSym D) :
    ∀ H, IsMinimalProperOvergroup G H →
      ¬ IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun := by
  intro H hHmin
  let owner : FullOwnerUnarySelectorOwner (n := n) G :=
    ⟨H, (mem_fullOwnerUnarySelectorInventory_iff
      (n := n) (G := G) (H := H)).2 hHmin⟩
  exact fullOwnerUnarySelector_excludes_inventoryOwner
    (n := n) (t := t) hSym D hAvoid owner

theorem fullOwnerUnarySelector_exactSymmetry
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (hAvoid :
      fullOwnerUnarySelectorAvoidingPredicate (n := n) (t := t) hSym D) :
    Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  apply (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
    (n := n) (G := G) (t := variableZeroPatchNowhereZeroGMap D)).1
  intro hMem
  rcases
      (mem_minimalProperOvergroupEventUnion_iff
        (n := n) (G := G) (t := variableZeroPatchNowhereZeroGMap D)).1 hMem with
    ⟨H, hHmin, hPatchedH⟩
  exact
    (fullOwnerUnarySelector_allMinimalProperOvergroups_excluded
      (n := n) (t := t) hSym D hAvoid H hHmin) hPatchedH

theorem fullOwnerUnarySelector_FPFRepresentable
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G)
    (D : VariableZeroPatchData (n := n) G t)
    (hAvoid :
      fullOwnerUnarySelectorAvoidingPredicate (n := n) (t := t) hSym D) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D,
    fullOwnerUnarySelector_exactSymmetry (n := n) (t := t) hSym D hAvoid⟩⟩

theorem fullOwnerUnarySelector_exactSymmetryOfOrbitwiseUnsaturated
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1)) :
    Sym
        (variableZeroPatchNowhereZeroGMap
          (fullOwnerUnarySelectorUnsaturatedPatch
            (n := n) (t := t) hSym hUnsaturated)).toFun = G :=
  fullOwnerUnarySelector_exactSymmetry
    (n := n)
    (t := t)
    hSym
    (fullOwnerUnarySelectorUnsaturatedPatch
      (n := n) (t := t) hSym hUnsaturated)
    (fullOwnerUnarySelectorUnsaturatedPatch_avoidingPredicate
      (n := n) (t := t) hSym hUnsaturated)

theorem fullOwnerUnarySelector_FPFRepresentableOfOrbitwiseUnsaturated
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (hSym : Sym t = G)
    (hUnsaturated :
      ∀ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        (fullOwnerUnarySelectorMixedForbiddenFactorsAt
          (n := n) (t := t) hSym q).card <
          Fintype.card (LocalFactor (n := n) G q.1)) :
    BooleanQ2.FPFRepresentable G :=
  fullOwnerUnarySelector_FPFRepresentable
    (n := n)
    (t := t)
    hSym
    (fullOwnerUnarySelectorUnsaturatedPatch
      (n := n) (t := t) hSym hUnsaturated)
    (fullOwnerUnarySelectorUnsaturatedPatch_avoidingPredicate
      (n := n) (t := t) hSym hUnsaturated)

end PermGroupBoolean.Q2fpf
