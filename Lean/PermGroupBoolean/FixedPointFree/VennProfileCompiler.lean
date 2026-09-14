/-
# VennProfileCompiler — complete four-cell edge signatures

The four Boolean membership cells of a directed edge form a coordinate-
permutation invariant signature.  Distinct signatures therefore turn
preservation of the actual selected union into preservation of every named
component, via `RankSeparatedCompiler`'s generic signature compiler.
-/

import PermGroupBoolean.FixedPointFree.RankSeparatedCompiler
import Mathlib.Combinatorics.Hall.Basic

open PermGroupBoolean
open scoped BigOperators

namespace PermGroupBoolean.FixedPointFree

variable {n : ℕ}

/-- The four cells `(11, 10, 01, 00)` of the Venn diagram of an ordered
Boolean pair. -/
@[ext]
structure EdgeVennProfile where
  both : ℕ
  leftOnly : ℕ
  rightOnly : ℕ
  neither : ℕ
  deriving DecidableEq, Repr

/-- Full simultaneous-coordinate orbit signature of a directed Boolean edge.
The entries count `A ∩ B`, `A \ B`, `B \ A`, and the complement of `A ∪ B`. -/
def vennCellCount (test : Bool → Bool → Bool) (x y : BoolSeq n) : ℕ :=
  ∑ i : Fin n, if test (x i) (y i) then 1 else 0

def edgeVennProfile (p : BoolSeq n × BoolSeq n) : EdgeVennProfile where
  both := vennCellCount (· && ·) p.1 p.2
  leftOnly := vennCellCount (fun a b => a && !b) p.1 p.2
  rightOnly := vennCellCount (fun a b => !a && b) p.1 p.2
  neither := vennCellCount (fun a b => !a && !b) p.1 p.2

@[simp] theorem vennCellCount_rightAct (test : Bool → Bool → Bool)
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    vennCellCount test (x.rightAct σ) (y.rightAct σ) =
      vennCellCount test x y := by
  unfold vennCellCount BoolSeq.rightAct
  exact Equiv.sum_comp σ
    (fun i => (if test (x i) (y i) then 1 else 0 : ℕ))

/-- Each of the four cells is preserved structurally by reindexing the sum.
This proof is uniform in `n`; it is not a finite truth-table computation. -/
@[simp] theorem edgeVennProfile_rightAct
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    edgeVennProfile (x.rightAct σ, y.rightAct σ) = edgeVennProfile (x, y) := by
  ext <;> simp [edgeVennProfile]

/-- The Venn profile is a permutation-invariant pair signature. -/
theorem edgeVennProfile_signature_invariant :
    PermutationInvariantPairSignature (n := n) EdgeVennProfile edgeVennProfile := by
  intro x y σ
  exact edgeVennProfile_rightAct x y σ

/-- A canonical profile for a label, obtained from its active source witness.
Transitivity and equivariance make the result independent of that witness. -/
noncomputable def labelVennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : EdgeVennProfile :=
  edgeVennProfile
    (Classical.choose α.active, α.label (Classical.choose α.active))

/-- Every edge in a transitive equivariant label component has its canonical
label profile. -/
theorem edgeVennProfile_eq_labelVennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) (x : BoolSeq n) (hx : x ∈ α.source) :
    edgeVennProfile (x, α.label x) = labelVennProfile α := by
  let base := Classical.choose α.active
  have hbase : base ∈ α.source := (Classical.choose_spec α.active).1
  obtain ⟨g, hg⟩ := α.source_transitive base hbase x hx
  rw [hg, α.equivariant g g.property base hbase]
  exact edgeVennProfile_rightAct base (α.label base) g

/-- Distinct selected components carry distinct full Venn profiles. -/
def VennProfileSeparated
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) : Prop :=
  PairSignatureSeparated edgeVennProfile labels

/-- The edgewise separation condition is equivalent to injectivity of the
canonical label profiles on the selected list. -/
theorem vennProfileSeparated_iff_labelProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFixedPointFreeLabel G)) :
    VennProfileSeparated labels ↔
      ∀ α ∈ labels, ∀ β ∈ labels,
        labelVennProfile α = labelVennProfile β → α = β := by
  constructor
  · intro h α hα β hβ hp
    obtain ⟨x, hx, _⟩ := α.active
    obtain ⟨y, hy, _⟩ := β.active
    apply h α hα β hβ x hx y hy
    rw [edgeVennProfile_eq_labelVennProfile α x hx,
      edgeVennProfile_eq_labelVennProfile β y hy]
    exact hp
  · intro h α hα β hβ x hx y hy hp
    apply h α hα β hβ
    rw [← edgeVennProfile_eq_labelVennProfile α x hx,
      ← edgeVennProfile_eq_labelVennProfile β y hy]
    exact hp

/-- Preservation of the *actual union* identifies and preserves every Venn-
separated component.  In particular, selected exactness is not an input. -/
theorem preservesLabel_of_preservesPairwise_selectedGraph_of_vennProfile
    {G : Subgroup (Equiv.Perm (Fin n))}
    {labels : List (ActiveFixedPointFreeLabel G)}
    (hSeparated : VennProfileSeparated labels)
    {σ : Equiv.Perm (Fin n)}
    (hUnion : preservesPairwise (selectedGraph labels) σ) :
    ∀ α ∈ labels, preservesLabel α σ :=
  preservesLabel_of_preservesPairwise_selectedGraph edgeVennProfile
    edgeVennProfile_signature_invariant hSeparated hUnion

/-- A finite separating family with distinct Venn profiles has exact selected
union stabilizer inside `outsideStab G`. -/
theorem orbitSeparatedSelectedExact_of_vennProfile
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hVennSeparated : VennProfileSeparated labels) :
    OrbitSeparatedSelectedExact G :=
  orbitSeparatedSelectedExact_of_pairSignature G edgeVennProfile labels
    hNonempty hOrbitSeparated hFiniteSeparated
    edgeVennProfile_signature_invariant hVennSeparated

/-- End-to-end compiler to the genuine residual union graph. -/
theorem recoverableActiveBaseSelection_of_vennProfile
    (G : Subgroup (Equiv.Perm (Fin n)))
    (labels : List (ActiveFixedPointFreeLabel G))
    (hNonempty : labels ≠ [])
    (hOrbitSeparated : sourceOrbitSeparated labels)
    (hFiniteSeparated : FiniteSeparatingActiveLabelFamily G labels)
    (hVennSeparated : VennProfileSeparated labels) :
    RecoverableActiveBaseSelection G :=
  recoverableActiveBaseSelection_of_orbitSeparatedSelectedExact G
    (orbitSeparatedSelectedExact_of_vennProfile G labels hNonempty
      hOrbitSeparated hFiniteSeparated hVennSeparated)

/-- The honest remaining family compiler.  Its output requirements mention
finite separation and profile separation, but no graph-stabilizer exactness. -/
def VennProfileSeparatingFamilyCompiler
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ labels : List (ActiveFixedPointFreeLabel G),
    labels ≠ [] → FiniteSeparatingActiveLabelFamily G labels →
    ∃ compiled : List (ActiveFixedPointFreeLabel G),
      compiled ≠ [] ∧
      sourceOrbitSeparated compiled ∧
      FiniteSeparatingActiveLabelFamily G compiled ∧
      VennProfileSeparated compiled

/-- Finite compactness plus the honest Venn-profile family compiler closes the
recoverability bridge. -/
theorem KActExact.recoverableActiveBaseSelection_of_vennProfileCompiler
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hK : KActExact G)
    (hCompiler : VennProfileSeparatingFamilyCompiler G) :
    RecoverableActiveBaseSelection G := by
  obtain ⟨labels, hNonempty, hFinite⟩ :=
    hK.exists_nonempty_finiteSeparatingActiveLabelFamily G hG
  obtain ⟨compiled, hCompiledNonempty, hOrbit, hCompiledFinite, hProfile⟩ :=
    hCompiler labels hNonempty hFinite
  exact recoverableActiveBaseSelection_of_vennProfile G compiled
    hCompiledNonempty hOrbit hCompiledFinite hProfile

/-! ## Profile capacity and the SDR/Hall boundary -/

/-- At source weight `k`, a formal four-cell profile is determined by choosing
`both ∈ [0,k]` and `rightOnly ∈ [0,n-k]`. -/
abbrev VennProfileSlot (n k : ℕ) := Fin (k + 1) × Fin (n - k + 1)

/-- The exact raw profile capacity at source weight `k`. -/
@[simp] theorem card_vennProfileSlot (n k : ℕ) :
    Fintype.card (VennProfileSlot n k) = (k + 1) * (n - k + 1) := by
  simp [VennProfileSlot]

/-- Decode a profile slot into its four cell sizes. -/
def VennProfileSlot.profile {n k : ℕ} (s : VennProfileSlot n k) : EdgeVennProfile where
  both := s.1
  leftOnly := k - s.1
  rightOnly := s.2
  neither := n - k - s.2

/-- The unique diagonal slot.  Fixed-point-freeness deletes exactly this raw
slot whenever the source weight is feasible (`k ≤ n`). -/
def diagonalVennProfileSlot (n k : ℕ) : VennProfileSlot n k :=
  (⟨k, Nat.lt_succ_self k⟩, ⟨0, Nat.zero_lt_succ _⟩)

/-- The raw slots surviving the fixed-point-free condition. -/
def fixedPointFreeVennProfileSlots (n k : ℕ) : Finset (VennProfileSlot n k) :=
  Finset.univ.erase (diagonalVennProfileSlot n k)

/-- Fixed-point-freeness removes exactly the diagonal profile, leaving one
fewer profile than the raw capacity. -/
@[simp] theorem card_fixedPointFreeVennProfileSlots (n k : ℕ) :
    (fixedPointFreeVennProfileSlots n k).card =
      (k + 1) * (n - k + 1) - 1 := by
  simp [fixedPointFreeVennProfileSlots]

/-- Abstract SDR condition for a finite set of profiles available to each
separation requirement. -/
def ProfileSDR {ι κ : Type*} [DecidableEq κ]
    (available : ι → Finset κ) : Prop :=
  ∃ choose : ι → κ, Function.Injective choose ∧
    ∀ i, choose i ∈ available i

/-- Hall's falsifiable cardinal condition on profile availability. -/
def ProfileHall {ι κ : Type*} [DecidableEq κ]
    (available : ι → Finset κ) : Prop :=
  ∀ requirements : Finset ι,
    requirements.card ≤ (requirements.biUnion available).card

/-- The profile selection problem is *exactly* Hall's condition, not merely a
necessary counting heuristic. -/
theorem profileHall_iff_profileSDR
    {ι κ : Type*} [DecidableEq κ]
    (available : ι → Finset κ) :
    ProfileHall available ↔ ProfileSDR available := by
  exact Finset.all_card_le_biUnion_card_iff_exists_injective available

end PermGroupBoolean.FixedPointFree
