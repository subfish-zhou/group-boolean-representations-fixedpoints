/-
# MiddleLayerMarkerCompiler

Two genuinely non-XOR anchors may distinguish an equal-code/equal-weight
middle-layer residual by 16-cell cross-incidence.  The compiler below consumes
only literal non-XOR, source-orbit, coverage, and incidence geometry; it has no
exactness, component-preservation, or no-swap field.

The accompanying V4 computation gives two concrete binary marker signatures.
The general supply is intentionally kept separate: it is false in the complete
n <= 6 actual-label corpus (degree-six A4; see the audit report).
-/
import PermGroupBoolean.FixedPointFree.FixedColorXorCapacity
import PermGroupBoolean.FixedPointFree.PairwiseIncidenceCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq

variable {n : ℕ}

/-- An actual label is XOR-type precisely when one constant code describes all
of its directed edges. -/
def IsXorActiveLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Prop :=
  ∃ c : BoolSeq n, ∀ x ∈ α.source, α.label x = BoolSeq.xor x c

/-- A genuine non-XOR marker; this is a property of its actual edge map. -/
def IsNonXorActiveLabel {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFixedPointFreeLabel G) : Prop :=
  ¬ IsXorActiveLabel α

/-- The exact two-anchor geometric input.  Source separation is stated for the
actual augmented family, and the final field is the computable 16-cell
cross-incidence condition, not the desired stabilizer conclusion. -/
def TwoNonXorMarkerGeometry
    {G : Subgroup (Equiv.Perm (Fin n))}
    (residual : List (ActiveFixedPointFreeLabel G))
    (first second : ActiveFixedPointFreeLabel G) : Prop :=
  IsNonXorActiveLabel first ∧
  IsNonXorActiveLabel second ∧
  first ≠ second ∧
  sourceOrbitSeparated (first :: second :: residual) ∧
  PairwiseIncidenceSeparated (first :: second :: residual)

/-- Two non-XOR marker signatures compile an already separating residual cover
to an actual recoverable selection.  Coverage is retained by adjoining labels. -/
theorem recoverableActiveBaseSelection_of_twoNonXorMarkerGeometry
    (G : Subgroup (Equiv.Perm (Fin n)))
    (residual : List (ActiveFixedPointFreeLabel G))
    (first second : ActiveFixedPointFreeLabel G)
    (hFinite : FiniteSeparatingActiveLabelFamily G residual)
    (h : TwoNonXorMarkerGeometry residual first second) :
    RecoverableActiveBaseSelection G := by
  apply recoverableActiveBaseSelection_of_pairwiseIncidence G
    (first :: second :: residual)
  · simp
  · exact h.2.2.2.1
  · exact finiteSeparatingActiveLabelFamily_cons G first
      (finiteSeparatingActiveLabelFamily_cons G second hFinite)
  · exact h.2.2.2.2

/-- Exact universal supply proposition, deliberately separated from the
compiler.  It asks for actual non-XOR labels and actual incidence geometry. -/
def UniformTwoNonXorMarkerSupply
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ residual : List (ActiveFixedPointFreeLabel G),
    ∃ first second, TwoNonXorMarkerGeometry residual first second

/-- A sharp failure mode: if every actual active label is constant-XOR, even
one non-XOR marker (hence certainly the requested pair) cannot be supplied. -/
theorem no_uniformTwoNonXorMarkerSupply_of_all_labels_xor
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hAll : ∀ α : ActiveFixedPointFreeLabel G, IsXorActiveLabel α) :
    ¬ UniformTwoNonXorMarkerSupply G := by
  intro hSupply
  obtain ⟨first, second, h⟩ := hSupply []
  exact h.1 (hAll first)

/-! ## Closed V4 positive computation

The residual complement components are label-catalog IDs 13,14,15.  IDs 0 and
16 are source-disjoint non-XOR anchors.  Each anchor gives a binary 16-cell
signature; together the ordered pair distinguishes all three residuals.
-/

abbrev V4Edge := BoolSeq 4 × BoolSeq 4

def v4Edges (xs : List (ℕ × ℕ)) : Finset V4Edge :=
  xs.toFinset.image (fun e => (v4BitSeq e.1, v4BitSeq e.2))

def v4Residual13 : Finset V4Edge := v4Edges [(3, 12), (12, 3)]
def v4Residual14 : Finset V4Edge := v4Edges [(5, 10), (10, 5)]
def v4Residual15 : Finset V4Edge := v4Edges [(6, 9), (9, 6)]
def v4Anchor0 : Finset V4Edge :=
  v4Edges [(1, 2), (2, 1), (4, 8), (8, 4)]
def v4Anchor16 : Finset V4Edge :=
  v4Edges [(7, 1), (11, 2), (13, 4), (14, 8)]

/-- Support of all 16-cell profiles between a residual and an anchor. -/
def v4MarkerSignature (component anchor : Finset V4Edge) :
    Finset CrossIncidenceProfile :=
  component.biUnion fun e => anchor.image (crossIncidenceProfile e)

/-- Anchor 0 isolates residual 13 from the other two. -/
theorem v4_anchor0_binary_signature :
    v4MarkerSignature v4Residual13 v4Anchor0 ≠
      v4MarkerSignature v4Residual14 v4Anchor0 ∧
    v4MarkerSignature v4Residual14 v4Anchor0 =
      v4MarkerSignature v4Residual15 v4Anchor0 := by
  decide

/-- Source-disjoint anchor 16 isolates residual 15 from the other two. -/
theorem v4_anchor16_binary_signature :
    v4MarkerSignature v4Residual13 v4Anchor16 =
      v4MarkerSignature v4Residual14 v4Anchor16 ∧
    v4MarkerSignature v4Residual14 v4Anchor16 ≠
      v4MarkerSignature v4Residual15 v4Anchor16 := by
  decide

/-- Thus the ordered pair of genuinely relational, non-XOR signatures is
injective on the three equal-XOR/equal-weight V4 residual components. -/
theorem v4_two_nonXor_signatures_pairwise_distinct :
    let signature := fun C =>
      (v4MarkerSignature C v4Anchor0, v4MarkerSignature C v4Anchor16)
    signature v4Residual13 ≠ signature v4Residual14 ∧
    signature v4Residual13 ≠ signature v4Residual15 ∧
    signature v4Residual14 ≠ signature v4Residual15 := by
  dsimp
  obtain ⟨h0, h0eq⟩ := v4_anchor0_binary_signature
  obtain ⟨h16eq, h16⟩ := v4_anchor16_binary_signature
  exact ⟨fun h => h0 (congrArg Prod.fst h),
    fun h => h0 (congrArg Prod.fst h |>.trans h0eq.symm),
    fun h => h16 (congrArg Prod.snd h)⟩

/-- The two concrete anchors are not constant-XOR maps. -/
theorem v4_anchor_maps_are_nonXor :
    ¬ (∃ c : ℕ, ∀ e ∈ ([(1, 2), (2, 1), (4, 8), (8, 4)] : List (ℕ × ℕ)),
        e.1 ^^^ e.2 = c) ∧
    ¬ (∃ c : ℕ, ∀ e ∈ ([(7, 1), (11, 2), (13, 4), (14, 8)] : List (ℕ × ℕ)),
        e.1 ^^^ e.2 = c) := by
  constructor
  · rintro ⟨c, h⟩
    have h₁ := h (1, 2) (by simp)
    have h₄ := h (4, 8) (by simp)
    have hne : (1 ^^^ 2 : ℕ) ≠ 4 ^^^ 8 := by decide
    exact hne (h₁.trans h₄.symm)
  · rintro ⟨c, h⟩
    have h₇ := h (7, 1) (by simp)
    have h₁₁ := h (11, 2) (by simp)
    have hne : (7 ^^^ 1 : ℕ) ≠ 11 ^^^ 2 := by decide
    exact hne (h₇.trans h₁₁.symm)

end PermGroupBoolean.FixedPointFree
