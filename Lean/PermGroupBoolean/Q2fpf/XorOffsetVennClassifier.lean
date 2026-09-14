import PermGroupBoolean.Q2fpf.ClassifiedLabelBank
import PermGroupBoolean.Q2fpf.GroundOrbitBlocks
import PermGroupBoolean.Q2fpf.XorOffsetLabelRelocation
import Mathlib.Data.Finset.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {κ : Type*}

noncomputable section

/-- Ordered four-cell counts for one Boolean edge restricted to one ground block. -/
structure OrderedEdgeVennCounts where
  ff : ℕ
  ft : ℕ
  tf : ℕ
  tt : ℕ
  deriving DecidableEq, Repr

namespace OrderedEdgeVennCounts

@[ext] theorem ext
    {c d : OrderedEdgeVennCounts}
    (hff : c.ff = d.ff) (hft : c.ft = d.ft)
    (htf : c.tf = d.tf) (htt : c.tt = d.tt) :
    c = d := by
  cases c
  cases d
  simp_all

/-- XOR-offsetting both coordinates by a block-constant bit either preserves the
profile (`false`) or swaps opposite cells (`true`). -/
def xorBoth (b : Bool) (c : OrderedEdgeVennCounts) : OrderedEdgeVennCounts :=
  if b then
    { ff := c.tt, ft := c.tf, tf := c.ft, tt := c.ff }
  else
    c

@[simp] theorem xorBoth_false (c : OrderedEdgeVennCounts) :
    xorBoth false c = c := by
  simp [xorBoth]

@[simp] theorem xorBoth_true (c : OrderedEdgeVennCounts) :
    xorBoth true c = { ff := c.tt, ft := c.tf, tf := c.ft, tt := c.ff } := by
  simp [xorBoth]

@[simp] theorem xorBoth_ff (b : Bool) (c : OrderedEdgeVennCounts) :
    (xorBoth b c).ff = if b then c.tt else c.ff := by
  cases b <;> simp [xorBoth]

@[simp] theorem xorBoth_ft (b : Bool) (c : OrderedEdgeVennCounts) :
    (xorBoth b c).ft = if b then c.tf else c.ft := by
  cases b <;> simp [xorBoth]

@[simp] theorem xorBoth_tf (b : Bool) (c : OrderedEdgeVennCounts) :
    (xorBoth b c).tf = if b then c.ft else c.tf := by
  cases b <;> simp [xorBoth]

@[simp] theorem xorBoth_tt (b : Bool) (c : OrderedEdgeVennCounts) :
    (xorBoth b c).tt = if b then c.ff else c.tt := by
  cases b <;> simp [xorBoth]

end OrderedEdgeVennCounts

/-- The `(a,b)` ordered Venn cell inside the ground block through `i`. -/
noncomputable def groundOrbitCellFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) (i : Fin n) (a b : Bool) :
    Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n)).filter
    (fun j => groundOrbitRel G i j ∧ p.1 j = a ∧ p.2 j = b)

@[simp] theorem mem_groundOrbitCellFinset
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) (i j : Fin n) (a b : Bool) :
    j ∈ groundOrbitCellFinset G p i a b ↔
      groundOrbitRel G i j ∧ p.1 j = a ∧ p.2 j = b := by
  classical
  simp [groundOrbitCellFinset]

/-- Cardinality of one ordered Venn cell in the ground block through `i`. -/
def groundOrbitBlockCellCount
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) (i : Fin n) (a b : Bool) : ℕ :=
  (groundOrbitCellFinset G p i a b).card

/-- The ordered four-cell counts of one Boolean edge on the ground block
through `i`. -/
def groundOrbitBlockVennCounts
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) (i : Fin n) : OrderedEdgeVennCounts where
  ff := groundOrbitBlockCellCount G p i false false
  ft := groundOrbitBlockCellCount G p i false true
  tf := groundOrbitBlockCellCount G p i true false
  tt := groundOrbitBlockCellCount G p i true true

/-- Total ordered-edge classifier: duplicate block indices are allowed, so the
classifier is simply `Fin n → OrderedEdgeVennCounts`. -/
def xorOffsetVennClassifier
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n × BoolSeq n) : Fin n → OrderedEdgeVennCounts :=
  fun i => groundOrbitBlockVennCounts G p i

theorem groundOrbitBlockCellCount_eq_of_rel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {i k : Fin n} (hik : groundOrbitRel G i k)
    (a b : Bool) :
    groundOrbitBlockCellCount G p i a b =
      groundOrbitBlockCellCount G p k a b := by
  classical
  have hEq :
      groundOrbitCellFinset G p i a b = groundOrbitCellFinset G p k a b := by
    ext j
    constructor
    · intro hj
      rcases (mem_groundOrbitCellFinset G p i j a b).1 hj with ⟨hij, h1, h2⟩
      exact (mem_groundOrbitCellFinset G p k j a b).2
        ⟨groundOrbitRel_trans (groundOrbitRel_symm hik) hij, h1, h2⟩
    · intro hj
      rcases (mem_groundOrbitCellFinset G p k j a b).1 hj with ⟨hkj, h1, h2⟩
      exact (mem_groundOrbitCellFinset G p i j a b).2
        ⟨groundOrbitRel_trans hik hkj, h1, h2⟩
  simp [groundOrbitBlockCellCount, hEq]

theorem groundOrbitBlockVennCounts_eq_of_rel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {i k : Fin n} (hik : groundOrbitRel G i k) :
    groundOrbitBlockVennCounts G p i = groundOrbitBlockVennCounts G p k := by
  ext <;> simp [groundOrbitBlockVennCounts, groundOrbitBlockCellCount_eq_of_rel hik]

private theorem bool_xor_eq_iff_eq_xor (u c v : Bool) :
    Bool.xor u c = v ↔ u = Bool.xor v c := by
  cases u <;> cases c <;> cases v <;> decide

private theorem eq_of_mem_fullyFixed_of_groundOrbitRel
    {G : Subgroup (Equiv.Perm (Fin n))}
    {z : BoolSeq n} (hz : z ∈ fullyFixed G)
    {i j : Fin n} (hij : groundOrbitRel G i j) :
    z i = z j := by
  rcases hij with ⟨g, hg⟩
  have hfixed := hz g g.property
  have happly := congrFun hfixed i
  rw [BoolSeq.rightAct_apply, hg] at happly
  exact happly.symm

theorem groundOrbitCellFinset_pairRightAct_map_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (i : Fin n) (a b : Bool) :
    (groundOrbitCellFinset G (pairRightAct p σ) i a b).map σ.toEmbedding =
      groundOrbitCellFinset G p (σ i) a b := by
  ext k
  constructor
  · intro hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    rcases (mem_groundOrbitCellFinset G (pairRightAct p σ) i j a b).1 hj with
      ⟨hij, h1, h2⟩
    have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
    have hσi : groundOrbitRel G i (σ i) := hσBlocks i
    have hσj : groundOrbitRel G j (σ j) := hσBlocks j
    refine (mem_groundOrbitCellFinset G p (σ i) (σ j) a b).2 ?_
    refine ⟨groundOrbitRel_trans (groundOrbitRel_trans (groundOrbitRel_symm hσi) hij) hσj, ?_, ?_⟩
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using h1
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using h2
  · intro hk
    have hσBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU
    have hσinvU : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσU
    have hσinvBlocks := (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ⁻¹).1 hσinvU
    rcases (mem_groundOrbitCellFinset G p (σ i) k a b).1 hk with ⟨hik, h1, h2⟩
    refine Finset.mem_map.mpr ?_
    refine ⟨σ⁻¹ k, ?_, by simp⟩
    refine (mem_groundOrbitCellFinset G (pairRightAct p σ) i (σ⁻¹ k) a b).2 ?_
    refine ⟨groundOrbitRel_trans (hσBlocks i) (groundOrbitRel_trans hik (hσinvBlocks k)), ?_, ?_⟩
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using h1
    · simpa [pairRightAct, BoolSeq.rightAct_apply] using h2

theorem groundOrbitBlockCellCount_pairRightAct_transport_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (i : Fin n) (a b : Bool) :
    groundOrbitBlockCellCount G (pairRightAct p σ) i a b =
      groundOrbitBlockCellCount G p (σ i) a b := by
  calc
    groundOrbitBlockCellCount G (pairRightAct p σ) i a b
        = ((groundOrbitCellFinset G (pairRightAct p σ) i a b).map σ.toEmbedding).card := by
            simp [groundOrbitBlockCellCount]
    _ = groundOrbitBlockCellCount G p (σ i) a b := by
          simpa [groundOrbitBlockCellCount] using
            congrArg Finset.card
              (groundOrbitCellFinset_pairRightAct_map_of_mem_outsideStab
                (G := G) (p := p) (σ := σ) hσU i a b)

theorem groundOrbitBlockCellCount_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (i : Fin n) (a b : Bool) :
    groundOrbitBlockCellCount G (pairRightAct p σ) i a b =
      groundOrbitBlockCellCount G p i a b := by
  have hσi : groundOrbitRel G i (σ i) :=
    (mem_outsideStab_iff_preservesGroundOrbitBlocks G σ).1 hσU i
  rw [groundOrbitBlockCellCount_pairRightAct_transport_of_mem_outsideStab
      (G := G) (p := p) (σ := σ) hσU i a b]
  exact (groundOrbitBlockCellCount_eq_of_rel (G := G) (p := p) hσi a b).symm

theorem groundOrbitBlockVennCounts_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) (i : Fin n) :
    groundOrbitBlockVennCounts G (pairRightAct p σ) i =
      groundOrbitBlockVennCounts G p i := by
  ext <;> simp [groundOrbitBlockVennCounts,
    groundOrbitBlockCellCount_pairRightAct_invariant (G := G) (p := p) (σ := σ) hσU i]

theorem xorOffsetVennClassifier_pairRightAct_invariant
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσU : σ ∈ outsideStab G) :
    xorOffsetVennClassifier G (pairRightAct p σ) =
      xorOffsetVennClassifier G p := by
  funext i
  exact groundOrbitBlockVennCounts_pairRightAct_invariant
    (G := G) (p := p) (σ := σ) hσU i

theorem groundOrbitBlockCellCount_pairXorOffset_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {z : BoolSeq n}
    (hz : z ∈ fullyFixed G) (i : Fin n) (a b : Bool) :
    groundOrbitBlockCellCount G (pairXorOffset p z) i a b =
      groundOrbitBlockCellCount G p i (Bool.xor a (z i)) (Bool.xor b (z i)) := by
  have hzConst : ∀ {j : Fin n}, groundOrbitRel G i j → z j = z i := by
    intro j hij
    exact (eq_of_mem_fullyFixed_of_groundOrbitRel hz hij).symm
  have hEq :
      groundOrbitCellFinset G (pairXorOffset p z) i a b =
        groundOrbitCellFinset G p i (Bool.xor a (z i)) (Bool.xor b (z i)) := by
    ext j
    constructor
    · intro hj
      rcases (mem_groundOrbitCellFinset G (pairXorOffset p z) i j a b).1 hj with
        ⟨hij, h1, h2⟩
      have hzj : z j = z i := hzConst hij
      refine (mem_groundOrbitCellFinset G p i j (Bool.xor a (z i)) (Bool.xor b (z i))).2 ?_
      refine ⟨hij, ?_, ?_⟩
      · have h1' : Bool.xor (p.1 j) (z i) = a := by
          simpa [pairXorOffset, BoolSeq.xor_apply, hzj] using h1
        exact (bool_xor_eq_iff_eq_xor (p.1 j) (z i) a).1 h1'
      · have h2' : Bool.xor (p.2 j) (z i) = b := by
          simpa [pairXorOffset, BoolSeq.xor_apply, hzj] using h2
        exact (bool_xor_eq_iff_eq_xor (p.2 j) (z i) b).1 h2'
    · intro hj
      rcases (mem_groundOrbitCellFinset G p i j (Bool.xor a (z i)) (Bool.xor b (z i))).1 hj with
        ⟨hij, h1, h2⟩
      have hzj : z j = z i := hzConst hij
      refine (mem_groundOrbitCellFinset G (pairXorOffset p z) i j a b).2 ?_
      refine ⟨hij, ?_, ?_⟩
      · have h1' : Bool.xor (p.1 j) (z i) = a :=
          (bool_xor_eq_iff_eq_xor (p.1 j) (z i) a).2 h1
        simpa [pairXorOffset, BoolSeq.xor_apply, hzj] using h1'
      · have h2' : Bool.xor (p.2 j) (z i) = b :=
          (bool_xor_eq_iff_eq_xor (p.2 j) (z i) b).2 h2
        simpa [pairXorOffset, BoolSeq.xor_apply, hzj] using h2'
  simp [groundOrbitBlockCellCount, hEq]

theorem groundOrbitBlockVennCounts_pairXorOffset_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n} {z : BoolSeq n}
    (hz : z ∈ fullyFixed G) (i : Fin n) :
    groundOrbitBlockVennCounts G (pairXorOffset p z) i =
      OrderedEdgeVennCounts.xorBoth (z i) (groundOrbitBlockVennCounts G p i) := by
  ext <;> cases hzi : z i <;>
    simp [groundOrbitBlockVennCounts, OrderedEdgeVennCounts.xorBoth, hzi,
      groundOrbitBlockCellCount_pairXorOffset_of_mem_fullyFixed
        (G := G) (p := p) (z := z) hz i]

theorem groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (i : Fin n) :
    groundOrbitBlockVennCounts G (pairXorOffset p (groundOrbitRow G i)) i =
      OrderedEdgeVennCounts.xorBoth true (groundOrbitBlockVennCounts G p i) := by
  classical
  have hRowFixed : groundOrbitRow G i ∈ fullyFixed G :=
    groundOrbitRow_mem_fullyFixed G i
  have hRowTrue : groundOrbitRow G i i = true := by
    change decide (groundOrbitRel G i i) = true
    exact decide_eq_true (groundOrbitRel_refl G i)
  simpa [hRowTrue] using
    groundOrbitBlockVennCounts_pairXorOffset_of_mem_fullyFixed
      (G := G) (p := p) (z := groundOrbitRow G i) hRowFixed i

@[simp] theorem groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow_ff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (i : Fin n) :
    (groundOrbitBlockVennCounts G (pairXorOffset p (groundOrbitRow G i)) i).ff =
      (groundOrbitBlockVennCounts G p i).tt := by
  simp [groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow]

@[simp] theorem groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow_ft
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (i : Fin n) :
    (groundOrbitBlockVennCounts G (pairXorOffset p (groundOrbitRow G i)) i).ft =
      (groundOrbitBlockVennCounts G p i).tf := by
  simp [groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow]

@[simp] theorem groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow_tf
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (i : Fin n) :
    (groundOrbitBlockVennCounts G (pairXorOffset p (groundOrbitRow G i)) i).tf =
      (groundOrbitBlockVennCounts G p i).ft := by
  simp [groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow]

@[simp] theorem groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow_tt
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (i : Fin n) :
    (groundOrbitBlockVennCounts G (pairXorOffset p (groundOrbitRow G i)) i).tt =
      (groundOrbitBlockVennCounts G p i).ff := by
  simp [groundOrbitBlockVennCounts_pairXorOffset_groundOrbitRow]

theorem classifierImages_separated_of_constantProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (classifier : BoolSeq n × BoolSeq n → κ)
    (profile : ActiveFPFLabel G → κ)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α, classifier p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β) :
    ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β →
      Disjoint (classifierImage classifier α) (classifierImage classifier β) := by
  intro α hα β hβ hneq
  refine Set.disjoint_left.2 ?_
  intro c hcα hcβ
  rcases hcα with ⟨p, hp, rfl⟩
  rcases hcβ with ⟨q, hq, hqC⟩
  have hpProf := hConst α hα p hp
  have hqProf := hConst β hβ q hq
  have hEq : profile α = profile β := by
    calc
      profile α = classifier p := hpProf.symm
      _ = classifier q := hqC.symm
      _ = profile β := hqProf
  exact (hDistinct α hα β hβ hneq) hEq

/-- Honest `ClassifiedLabelBank` constructor: graphwise profile constancy and
pairwise profile distinctness are explicit hypotheses, not derived facts. -/
noncomputable def classifiedLabelBankOfConstantProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (labels : List (ActiveFPFLabel G))
    (classifier : BoolSeq n × BoolSeq n → κ)
    (profile : ActiveFPFLabel G → κ)
    (hInvariant :
      ∀ ⦃σ : Equiv.Perm (Fin n)⦄, σ ∈ outsideStab G → ∀ p,
        classifier (pairRightAct p σ) = classifier p)
    (hConst :
      ∀ α ∈ labels, ∀ p ∈ labelGraph α, classifier p = profile α)
    (hDistinct :
      ∀ α ∈ labels, ∀ β ∈ labels, α ≠ β → profile α ≠ profile β) :
    ClassifiedLabelBank G κ where
  labels := labels
  classifier := classifier
  classifier_pairRightAct_invariant := by
    intro σ hσU p
    exact hInvariant hσU p
  component_classifier_images_separated :=
    classifierImages_separated_of_constantProfiles labels classifier profile hConst hDistinct

/-- The finite family of XOR-relocated labels induced by a fully-fixed offset list. -/
def xorOffsetRelocatedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G}) :
    List (ActiveFPFLabel G) :=
  offsets.map fun z => xorOffsetActiveLabel α z.1 z.2

/-- Specialized bank constructor for XOR-relocated labels classified by their
ground-orbit ordered Venn profiles. -/
noncomputable def classifiedLabelBankOfDistinctXorOffsetVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ γ ∈ xorOffsetRelocatedLabels α offsets,
          β ≠ γ → profile β ≠ profile γ) :
    ClassifiedLabelBank G (Fin n → OrderedEdgeVennCounts) :=
  classifiedLabelBankOfConstantProfiles
    (labels := xorOffsetRelocatedLabels α offsets)
    (classifier := xorOffsetVennClassifier G)
    (profile := profile)
    (hInvariant := by
      intro σ hσU p
      exact xorOffsetVennClassifier_pairRightAct_invariant
        (G := G) (p := p) hσU)
    hConst hDistinct

theorem literalUnionSeparation_of_distinctXorOffsetVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ γ ∈ xorOffsetRelocatedLabels α offsets,
          β ≠ γ → profile β ≠ profile γ) :
    LiteralUnionSeparation (xorOffsetRelocatedLabels α offsets) := by
  exact
    (classifiedLabelBankOfDistinctXorOffsetVennProfiles
      (G := G) α offsets profile hConst hDistinct).literalUnionSeparation

theorem selectedGraph_no_splicing_of_distinctXorOffsetVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ γ ∈ xorOffsetRelocatedLabels α offsets,
          β ≠ γ → profile β ≠ profile γ) :
    ∀ β ∈ xorOffsetRelocatedLabels α offsets,
      selectedGraph (xorOffsetRelocatedLabels α offsets) ∩
        pairSaturation (outsideStab G) (labelGraph β) = labelGraph β := by
  exact
    literalUnionSeparation_of_distinctXorOffsetVennProfiles
      (G := G) α offsets profile hConst hDistinct

theorem recoverable_of_distinctXorOffsetVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (offsets : List {z : BoolSeq n // z ∈ fullyFixed G})
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ xorOffsetRelocatedLabels α offsets,
        ∀ γ ∈ xorOffsetRelocatedLabels α offsets,
          β ≠ γ → profile β ≠ profile γ)
    (hNonempty : xorOffsetRelocatedLabels α offsets ≠ [])
    (hDisj : sourcePairwiseDisjoint (xorOffsetRelocatedLabels α offsets))
    (hMeet : listNamedMeet (xorOffsetRelocatedLabels α offsets) = G) :
    RecoverableActiveBaseSelection G := by
  exact
    ClassifiedLabelBank.recoverable
      (B := classifiedLabelBankOfDistinctXorOffsetVennProfiles
        (G := G) α offsets profile hConst hDistinct)
      hNonempty hDisj hMeet

end

end PermGroupBoolean.Q2fpf
