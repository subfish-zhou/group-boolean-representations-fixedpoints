/-
# AdaptiveMarkerCompiler

XOR and non-XOR labels are treated uniformly.  The compiler consumes only
source separation, finite label separation, and actual 16-cell incidence.  A
sharp cell equality describes exactly when a different-code XOR marker fails.
-/
import PermGroupBoolean.FixedPointFree.MiddleLayerMarkerCompiler

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree

open BooleanFixedPointSymmetry BoolSeq
open scoped BigOperators

variable {n : ℕ}

/-- Geometry for up to two adaptive actual anchors.  No XOR-kind restriction and
no exactness/no-swap field occurs here. -/
def AdaptiveMarkerGeometry
    {G : Subgroup (Equiv.Perm (Fin n))}
    (residual anchors : List (ActiveFixedPointFreeLabel G)) : Prop :=
  anchors.length ≤ 2 ∧
  sourceOrbitSeparated (anchors ++ residual) ∧
  PairwiseIncidenceSeparated (anchors ++ residual)

/-- Adaptive anchors compile whenever the augmented actual labels also supply
the independent finite-separation requirement. -/
theorem recoverableActiveBaseSelection_of_adaptiveMarkerGeometry
    (G : Subgroup (Equiv.Perm (Fin n)))
    (residual anchors : List (ActiveFixedPointFreeLabel G))
    (hNonempty : anchors ++ residual ≠ [])
    (hFinite : FiniteSeparatingActiveLabelFamily G (anchors ++ residual))
    (h : AdaptiveMarkerGeometry residual anchors) :
    RecoverableActiveBaseSelection G := by
  exact recoverableActiveBaseSelection_of_pairwiseIncidence G
    (anchors ++ residual) hNonempty h.2.1 hFinite h.2.2

/-- The cardinal 16-cell table for two XOR edges. -/
def xorCrossCellCount (x c z d : BoolSeq n) (cell : FourBitCell) : ℕ :=
  ∑ i : Fin n,
    if (x i, Bool.xor (x i) (c i), z i, Bool.xor (z i) (d i)) = cell
    then 1 else 0

/-- Actual cross-incidence of XOR edges is exactly the cardinal table above. -/
theorem crossIncidenceProfile_xor_eq_cellCount
    (x c z d : BoolSeq n) :
    crossIncidenceProfile (x, BoolSeq.xor x c) (z, BoolSeq.xor z d) =
      xorCrossCellCount x c z d := by
  rfl

/-- Sharp necessary-and-sufficient marker criterion: an XOR anchor distinguishes
two same-code residual edges exactly when one of the sixteen cardinal cells
differs.  Code inequality by itself is neither smuggled in nor sufficient. -/
theorem differentCodeXorAnchor_distinguishes_iff_exists_cell
    (x y c z d : BoolSeq n) :
    crossIncidenceProfile (x, BoolSeq.xor x c) (z, BoolSeq.xor z d) ≠
      crossIncidenceProfile (y, BoolSeq.xor y c) (z, BoolSeq.xor z d) ↔
    ∃ cell : FourBitCell,
      xorCrossCellCount x c z d cell ≠ xorCrossCellCount y c z d cell := by
  simp only [crossIncidenceProfile_xor_eq_cellCount]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  · rintro ⟨cell, hcell⟩ h
    exact hcell (congrFun h cell)

/-- Different XOR codes alone do not distinguish: coordinates 2 and 3 have the
same `(c,d,z)` stratum, so exchanging them leaves every 16-cell cardinality. -/
theorem different_xor_code_alone_counterexample :
    let x := v4BitSeq 4
    let y := v4BitSeq 8
    let c := v4BitSeq 15
    let z := v4BitSeq 0
    let d := v4BitSeq 3
    c ≠ d ∧ x ≠ y ∧
      crossIncidenceProfile (x, BoolSeq.xor x c) (z, BoolSeq.xor z d) =
        crossIncidenceProfile (y, BoolSeq.xor y c) (z, BoolSeq.xor z d) := by
  decide

abbrev A4Edge := BoolSeq 6 × BoolSeq 6

/-- Six-bit analogue of the closed-audit mask convention. -/
def a4BitSeq (m : ℕ) : BoolSeq 6 :=
  fun i => decide (m.testBit i)

def a4Edges (xs : List (ℕ × ℕ)) : List A4Edge :=
  xs.map (fun e => (a4BitSeq e.1, a4BitSeq e.2))

def a4Residual14 : List A4Edge :=
  a4Edges [(7,8),(11,4),(13,2),(14,1)]
def a4Residual30 : List A4Edge :=
  a4Edges [(19,28),(21,26),(22,25),(25,22),(26,21),(28,19)]
/-- Catalog ID 1, source 0, XOR code 16 (different from residual code 15). -/
def a4DifferentCodeAnchor1 : List A4Edge :=
  a4Edges [(1,17),(2,18),(4,20),(8,24)]

def a4AggregateMarkerSignature (component anchor : List A4Edge) :
    List CrossIncidenceProfile :=
  component.flatMap fun e => anchor.map (crossIncidenceProfile e)

/-- A concrete A4 different-code anchor has unequal actual 16-cell aggregate
signatures on residual IDs 14 and 30. -/
theorem a4_anchor1_distinguishes_residual_14_30 :
    a4AggregateMarkerSignature a4Residual14 a4DifferentCodeAnchor1 ≠
      a4AggregateMarkerSignature a4Residual30 a4DifferentCodeAnchor1 := by
  decide

/-- The next supply obstruction is internal invariance, not marker identity: a
single outside element preserving every actual label defeats every finite label
family, regardless of how well 16-cell colors distinguish its components. -/
theorem no_finiteSeparatingFamily_of_universal_label_preserver
    (G : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n))
    (hOutside : σ ∈ outsideStab G) (hNotG : σ ∉ G)
    (hAll : ∀ α : ActiveFixedPointFreeLabel G, preservesLabel α σ) :
    ∀ labels : List (ActiveFixedPointFreeLabel G),
      ¬ FiniteSeparatingActiveLabelFamily G labels := by
  intro labels hSep
  exact hNotG (hSep σ hOutside (fun α _ => hAll α))

end PermGroupBoolean.FixedPointFree
