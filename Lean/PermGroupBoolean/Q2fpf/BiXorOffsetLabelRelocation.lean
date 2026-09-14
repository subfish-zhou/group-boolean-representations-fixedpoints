import PermGroupBoolean.Q2fpf.XorOffsetVennClassifier

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}
variable {κ : Type*}

noncomputable section

namespace OrderedEdgeVennCounts

/-- Source-only blockwise XOR transport. A `true` source bit swaps the two
source rows of the ordered Venn table; `false` preserves the table. -/
def biXorOffsetSource (b : Bool) (c : OrderedEdgeVennCounts) :
    OrderedEdgeVennCounts :=
  if b then
    { ff := c.tf, ft := c.tt, tf := c.ff, tt := c.ft }
  else
    c

/-- Target-only blockwise XOR transport. A `true` target bit swaps the two
target columns of the ordered Venn table; `false` preserves the table. -/
def biXorOffsetTarget (b : Bool) (c : OrderedEdgeVennCounts) :
    OrderedEdgeVennCounts :=
  if b then
    { ff := c.ft, ft := c.ff, tf := c.tt, tt := c.tf }
  else
    c

/-- Combined independent source/target blockwise XOR transport. -/
def biXorOffset (sourceBit targetBit : Bool) (c : OrderedEdgeVennCounts) :
    OrderedEdgeVennCounts :=
  biXorOffsetTarget targetBit (biXorOffsetSource sourceBit c)

@[simp] theorem biXorOffsetSource_false (c : OrderedEdgeVennCounts) :
    biXorOffsetSource false c = c := by
  simp [biXorOffsetSource]

@[simp] theorem biXorOffsetSource_true (c : OrderedEdgeVennCounts) :
    biXorOffsetSource true c =
      { ff := c.tf, ft := c.tt, tf := c.ff, tt := c.ft } := by
  simp [biXorOffsetSource]

@[simp] theorem biXorOffsetTarget_false (c : OrderedEdgeVennCounts) :
    biXorOffsetTarget false c = c := by
  simp [biXorOffsetTarget]

@[simp] theorem biXorOffsetTarget_true (c : OrderedEdgeVennCounts) :
    biXorOffsetTarget true c =
      { ff := c.ft, ft := c.ff, tf := c.tt, tt := c.tf } := by
  simp [biXorOffsetTarget]

@[simp] theorem biXorOffsetSource_ff (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetSource b c).ff = if b then c.tf else c.ff := by
  cases b <;> simp [biXorOffsetSource]

@[simp] theorem biXorOffsetSource_ft (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetSource b c).ft = if b then c.tt else c.ft := by
  cases b <;> simp [biXorOffsetSource]

@[simp] theorem biXorOffsetSource_tf (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetSource b c).tf = if b then c.ff else c.tf := by
  cases b <;> simp [biXorOffsetSource]

@[simp] theorem biXorOffsetSource_tt (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetSource b c).tt = if b then c.ft else c.tt := by
  cases b <;> simp [biXorOffsetSource]

@[simp] theorem biXorOffsetTarget_ff (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetTarget b c).ff = if b then c.ft else c.ff := by
  cases b <;> simp [biXorOffsetTarget]

@[simp] theorem biXorOffsetTarget_ft (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetTarget b c).ft = if b then c.ff else c.ft := by
  cases b <;> simp [biXorOffsetTarget]

@[simp] theorem biXorOffsetTarget_tf (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetTarget b c).tf = if b then c.tt else c.tf := by
  cases b <;> simp [biXorOffsetTarget]

@[simp] theorem biXorOffsetTarget_tt (b : Bool) (c : OrderedEdgeVennCounts) :
    (biXorOffsetTarget b c).tt = if b then c.tf else c.tt := by
  cases b <;> simp [biXorOffsetTarget]

end OrderedEdgeVennCounts

/-- The XOR-relocated source set with an independent source offset. -/
def biXorOffsetSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (sourceOffset : BoolSeq n) : Set (BoolSeq n) :=
  {x | BoolSeq.xor x sourceOffset ∈ α.source}

@[simp] theorem mem_biXorOffsetSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (sourceOffset x : BoolSeq n) :
    x ∈ biXorOffsetSource α sourceOffset ↔
      BoolSeq.xor x sourceOffset ∈ α.source :=
  Iff.rfl

@[simp] theorem xor_mem_biXorOffsetSource_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (sourceOffset x : BoolSeq n) :
    BoolSeq.xor x sourceOffset ∈ biXorOffsetSource α sourceOffset ↔
      x ∈ α.source := by
  simp [biXorOffsetSource]

/-- Honest fixed-point-freeness premise for independent source/target offsets.
It cannot be reconstructed from `α.fpf` when the two offsets differ. -/
def biXorOffsetNoLoop
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n) : Prop :=
  ∀ x, x ∈ biXorOffsetSource α sourceOffset →
    BoolSeq.xor (α.label (BoolSeq.xor x sourceOffset)) targetOffset ≠ x

/-- XOR-translate only the source coordinate of an ordered pair. -/
def biXorOffsetSourcePair
    (p : BoolSeq n × BoolSeq n) (sourceOffset : BoolSeq n) :
    BoolSeq n × BoolSeq n :=
  (BoolSeq.xor p.1 sourceOffset, p.2)

/-- XOR-translate only the target coordinate of an ordered pair. -/
def biXorOffsetTargetPair
    (p : BoolSeq n × BoolSeq n) (targetOffset : BoolSeq n) :
    BoolSeq n × BoolSeq n :=
  (p.1, BoolSeq.xor p.2 targetOffset)

/-- XOR-translate the source and target coordinates independently. -/
def biXorOffsetPair
    (p : BoolSeq n × BoolSeq n)
    (sourceOffset targetOffset : BoolSeq n) :
    BoolSeq n × BoolSeq n :=
  (BoolSeq.xor p.1 sourceOffset, BoolSeq.xor p.2 targetOffset)

@[simp] theorem biXorOffsetSourcePair_fst
    (p : BoolSeq n × BoolSeq n) (sourceOffset : BoolSeq n) :
    (biXorOffsetSourcePair p sourceOffset).1 = BoolSeq.xor p.1 sourceOffset := rfl

@[simp] theorem biXorOffsetSourcePair_snd
    (p : BoolSeq n × BoolSeq n) (sourceOffset : BoolSeq n) :
    (biXorOffsetSourcePair p sourceOffset).2 = p.2 := rfl

@[simp] theorem biXorOffsetTargetPair_fst
    (p : BoolSeq n × BoolSeq n) (targetOffset : BoolSeq n) :
    (biXorOffsetTargetPair p targetOffset).1 = p.1 := rfl

@[simp] theorem biXorOffsetTargetPair_snd
    (p : BoolSeq n × BoolSeq n) (targetOffset : BoolSeq n) :
    (biXorOffsetTargetPair p targetOffset).2 = BoolSeq.xor p.2 targetOffset := rfl

@[simp] theorem biXorOffsetPair_fst
    (p : BoolSeq n × BoolSeq n)
    (sourceOffset targetOffset : BoolSeq n) :
    (biXorOffsetPair p sourceOffset targetOffset).1 = BoolSeq.xor p.1 sourceOffset := rfl

@[simp] theorem biXorOffsetPair_snd
    (p : BoolSeq n × BoolSeq n)
    (sourceOffset targetOffset : BoolSeq n) :
    (biXorOffsetPair p sourceOffset targetOffset).2 = BoolSeq.xor p.2 targetOffset := rfl

@[simp] theorem biXorOffsetSourcePair_involutive
    (p : BoolSeq n × BoolSeq n) (sourceOffset : BoolSeq n) :
    biXorOffsetSourcePair (biXorOffsetSourcePair p sourceOffset) sourceOffset = p := by
  cases p
  simp [biXorOffsetSourcePair]

@[simp] theorem biXorOffsetTargetPair_involutive
    (p : BoolSeq n × BoolSeq n) (targetOffset : BoolSeq n) :
    biXorOffsetTargetPair (biXorOffsetTargetPair p targetOffset) targetOffset = p := by
  cases p
  simp [biXorOffsetTargetPair]

@[simp] theorem biXorOffsetPair_involutive
    (p : BoolSeq n × BoolSeq n)
    (sourceOffset targetOffset : BoolSeq n) :
    biXorOffsetPair
        (biXorOffsetPair p sourceOffset targetOffset)
        sourceOffset targetOffset = p := by
  cases p
  simp [biXorOffsetPair]

/-- Set-theoretic image of a graph under the independent pair transform. -/
def biXorOffsetPairImage
    (Γ : Set (BoolSeq n × BoolSeq n))
    (sourceOffset targetOffset : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | ∃ p ∈ Γ, q = biXorOffsetPair p sourceOffset targetOffset}

/-- Relocate an active label by independent fully-fixed source and target XOR
offsets. The fixed-point-free proof uses the explicit `noLoop` premise rather
than pretending it follows from the base label. -/
def biXorOffsetActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    ActiveFPFLabel G where
  source := biXorOffsetSource α sourceOffset
  label := fun x => BoolSeq.xor (α.label (BoolSeq.xor x sourceOffset)) targetOffset
  source_outside := by
    intro x hx hxF
    have hxSourceFixed : BoolSeq.xor x sourceOffset ∈ fullyFixed G :=
      (BoolSeq.xor_mem_fullyFixed_iff G x sourceOffset hSourceFixed).2 hxF
    exact α.source_outside hx hxSourceFixed
  source_invariant := by
    intro x hx σ hσ
    have hMoved : (BoolSeq.xor x sourceOffset).rightAct σ ∈ α.source :=
      α.source_invariant (BoolSeq.xor x sourceOffset) hx σ hσ
    simpa [biXorOffsetSource,
      BoolSeq.xor_rightAct_of_mem_fullyFixed
        (x := x) (z := sourceOffset) hSourceFixed hσ] using hMoved
  source_transitive := by
    intro x hx y hy
    obtain ⟨σ, hσEq⟩ :=
      α.source_transitive (BoolSeq.xor x sourceOffset) hx
        (BoolSeq.xor y sourceOffset) hy
    refine ⟨σ, ?_⟩
    have hEq :
        BoolSeq.xor y sourceOffset =
          BoolSeq.xor (x.rightAct (σ : Equiv.Perm (Fin n))) sourceOffset := by
      simpa [BoolSeq.xor_rightAct_of_mem_fullyFixed
        (x := x) (z := sourceOffset) hSourceFixed σ.property] using hσEq
    exact BoolSeq.xor_right_injective sourceOffset hEq
  equivariant := by
    intro σ hσ x hx
    rw [← BoolSeq.xor_rightAct_of_mem_fullyFixed
      (x := x) (z := sourceOffset) hSourceFixed hσ]
    rw [α.equivariant σ hσ (BoolSeq.xor x sourceOffset) hx]
    exact (BoolSeq.xor_rightAct_of_mem_fullyFixed
      (x := α.label (BoolSeq.xor x sourceOffset))
      (z := targetOffset) hTargetFixed hσ).symm
  fpf := by
    intro x hx
    exact noLoop x hx
  active := by
    obtain ⟨x, hx, hActive⟩ := α.active
    refine ⟨BoolSeq.xor x sourceOffset, ?_, ?_⟩
    · simpa [biXorOffsetSource, BoolSeq.xor_assoc]
    · have hOffset : BoolSeq.xor (α.label x) targetOffset ∉ fullyFixed G := by
        intro hFixed
        exact hActive
          ((BoolSeq.xor_mem_fullyFixed_iff G (α.label x) targetOffset hTargetFixed).1 hFixed)
      simpa [BoolSeq.xor_assoc] using hOffset

@[simp] theorem biXorOffsetActiveLabel_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    (biXorOffsetActiveLabel
      α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).source =
      biXorOffsetSource α sourceOffset := rfl

@[simp] theorem biXorOffsetActiveLabel_label_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset x : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    (biXorOffsetActiveLabel
      α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).label x =
      BoolSeq.xor (α.label (BoolSeq.xor x sourceOffset)) targetOffset := rfl

theorem mem_labelGraph_biXorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset)
    {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph
        (biXorOffsetActiveLabel
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) ↔
      biXorOffsetPair p sourceOffset targetOffset ∈ labelGraph α := by
  constructor
  · rintro ⟨hpSource, hpLabel⟩
    refine ⟨hpSource, ?_⟩
    change BoolSeq.xor p.2 targetOffset =
      α.label (BoolSeq.xor p.1 sourceOffset)
    rw [hpLabel]
    simp
  · intro hp
    rcases hp with ⟨hpSource, hpLabel⟩
    have hpLabel' :
        BoolSeq.xor p.2 targetOffset =
          α.label (BoolSeq.xor p.1 sourceOffset) := by
      simpa [biXorOffsetPair] using hpLabel
    refine ⟨hpSource, ?_⟩
    calc
      p.2 = BoolSeq.xor (BoolSeq.xor p.2 targetOffset) targetOffset := by
        symm
        exact BoolSeq.xor_involutive_right p.2 targetOffset
      _ = BoolSeq.xor (α.label (BoolSeq.xor p.1 sourceOffset)) targetOffset := by
        rw [hpLabel']

theorem mem_biXorOffsetPair_labelGraph_biXorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset)
    {p : BoolSeq n × BoolSeq n} :
    biXorOffsetPair p sourceOffset targetOffset ∈ labelGraph
        (biXorOffsetActiveLabel
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) ↔
      p ∈ labelGraph α := by
  simpa using
    (mem_labelGraph_biXorOffsetActiveLabel_iff
      α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop
      (p := biXorOffsetPair p sourceOffset targetOffset))

theorem mem_labelGraph_biXorOffsetActiveLabel_image_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset)
    {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph
        (biXorOffsetActiveLabel
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) ↔
      ∃ q ∈ labelGraph α, p = biXorOffsetPair q sourceOffset targetOffset := by
  constructor
  · intro hp
    refine ⟨biXorOffsetPair p sourceOffset targetOffset, ?_, ?_⟩
    · exact
        (mem_labelGraph_biXorOffsetActiveLabel_iff
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).1 hp
    · simp
  · rintro ⟨q, hq, rfl⟩
    exact
      (mem_biXorOffsetPair_labelGraph_biXorOffsetActiveLabel_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).2 hq

theorem labelGraph_biXorOffsetActiveLabel_eq_biXorOffsetPairImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    labelGraph
        (biXorOffsetActiveLabel
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) =
      biXorOffsetPairImage (labelGraph α) sourceOffset targetOffset := by
  ext p
  constructor
  · intro hp
    exact
      (mem_labelGraph_biXorOffsetActiveLabel_image_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).1 hp
  · intro hp
    exact
      (mem_labelGraph_biXorOffsetActiveLabel_image_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).2 hp

theorem biXorOffsetPair_rightAct_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    pairRightAct (biXorOffsetPair p sourceOffset targetOffset) σ =
      biXorOffsetPair (pairRightAct p σ) sourceOffset targetOffset := by
  apply Prod.ext
  · simp [pairRightAct, biXorOffsetPair, BoolSeq.xor_rightAct, hσ sourceOffset hSourceFixed]
  · simp [pairRightAct, biXorOffsetPair, BoolSeq.xor_rightAct, hσ targetOffset hTargetFixed]

theorem preservesPairwise_labelGraph_biXorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    preservesPairwise
        (labelGraph
          (biXorOffsetActiveLabel
            α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop)) σ ↔
      preservesPairwise (labelGraph α) σ := by
  constructor
  · intro hPres p hp
    have hpReloc :
        biXorOffsetPair p sourceOffset targetOffset ∈
          labelGraph
            (biXorOffsetActiveLabel
              α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) :=
      (mem_biXorOffsetPair_labelGraph_biXorOffsetActiveLabel_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).2 hp
    have hMoved := hPres (biXorOffsetPair p sourceOffset targetOffset) hpReloc
    have hSourceσ : sourceOffset.rightAct σ = sourceOffset := hσ sourceOffset hSourceFixed
    have hTargetσ : targetOffset.rightAct σ = targetOffset := hσ targetOffset hTargetFixed
    have hMoved' :
        biXorOffsetPair (pairRightAct p σ) sourceOffset targetOffset ∈
          labelGraph
            (biXorOffsetActiveLabel
              α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) := by
      simpa [pairRightAct, biXorOffsetPair, BoolSeq.xor_rightAct, hSourceσ, hTargetσ] using hMoved
    exact
      (mem_biXorOffsetPair_labelGraph_biXorOffsetActiveLabel_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop
        (p := pairRightAct p σ)).1 hMoved'
  · intro hPres p hp
    have hpBase :
        biXorOffsetPair p sourceOffset targetOffset ∈ labelGraph α :=
      (mem_labelGraph_biXorOffsetActiveLabel_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop).1 hp
    have hMoved := hPres (biXorOffsetPair p sourceOffset targetOffset) hpBase
    have hSourceσ : sourceOffset.rightAct σ = sourceOffset := hσ sourceOffset hSourceFixed
    have hTargetσ : targetOffset.rightAct σ = targetOffset := hσ targetOffset hTargetFixed
    have hMoved' :
        biXorOffsetPair (pairRightAct p σ) sourceOffset targetOffset ∈
          labelGraph α := by
      simpa [pairRightAct, biXorOffsetPair, BoolSeq.xor_rightAct, hSourceσ, hTargetσ] using hMoved
    exact
      (mem_labelGraph_biXorOffsetActiveLabel_iff
        α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop
        (p := pairRightAct p σ)).2 hMoved'

theorem graphStabIn_labelGraph_biXorOffsetActiveLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    graphStabIn (outsideStab G)
        (labelGraph
          (biXorOffsetActiveLabel
            α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop)) =
      graphStabIn (outsideStab G) (labelGraph α) := by
  ext σ
  constructor
  · intro hσ
    refine ⟨hσ.1, ?_, ?_⟩
    · exact
        (preservesPairwise_labelGraph_biXorOffsetActiveLabel_iff
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop hσ.1).1 hσ.2.1
    · have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ.1
      exact
        (preservesPairwise_labelGraph_biXorOffsetActiveLabel_iff
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop hσinv).1 hσ.2.2
  · intro hσ
    refine ⟨hσ.1, ?_, ?_⟩
    · exact
        (preservesPairwise_labelGraph_biXorOffsetActiveLabel_iff
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop hσ.1).2 hσ.2.1
    · have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ.1
      exact
        (preservesPairwise_labelGraph_biXorOffsetActiveLabel_iff
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop hσinv).2 hσ.2.2

theorem activeLabelStab_biXorOffsetActiveLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (sourceOffset targetOffset : BoolSeq n)
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (noLoop : biXorOffsetNoLoop α sourceOffset targetOffset) :
    activeLabelStab
        (biXorOffsetActiveLabel
          α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop) =
      activeLabelStab α := by
  unfold activeLabelStab
  exact
    graphStabIn_labelGraph_biXorOffsetActiveLabel_eq
      α sourceOffset targetOffset hSourceFixed hTargetFixed noLoop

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

theorem groundOrbitBlockCellCount_biXorOffsetPair_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset targetOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (i : Fin n) (a b : Bool) :
    groundOrbitBlockCellCount
        G (biXorOffsetPair p sourceOffset targetOffset) i a b =
      groundOrbitBlockCellCount G p i
        (Bool.xor a (sourceOffset i)) (Bool.xor b (targetOffset i)) := by
  have hSourceConst : ∀ {j : Fin n}, groundOrbitRel G i j → sourceOffset j = sourceOffset i := by
    intro j hij
    exact (eq_of_mem_fullyFixed_of_groundOrbitRel hSourceFixed hij).symm
  have hTargetConst : ∀ {j : Fin n}, groundOrbitRel G i j → targetOffset j = targetOffset i := by
    intro j hij
    exact (eq_of_mem_fullyFixed_of_groundOrbitRel hTargetFixed hij).symm
  have hEq :
      groundOrbitCellFinset G (biXorOffsetPair p sourceOffset targetOffset) i a b =
        groundOrbitCellFinset G p i
          (Bool.xor a (sourceOffset i)) (Bool.xor b (targetOffset i)) := by
    ext j
    constructor
    · intro hj
      rcases (mem_groundOrbitCellFinset
        G (biXorOffsetPair p sourceOffset targetOffset) i j a b).1 hj with
        ⟨hij, h1, h2⟩
      have hSourcej : sourceOffset j = sourceOffset i := hSourceConst hij
      have hTargetj : targetOffset j = targetOffset i := hTargetConst hij
      refine (mem_groundOrbitCellFinset
        G p i j (Bool.xor a (sourceOffset i)) (Bool.xor b (targetOffset i))).2 ?_
      refine ⟨hij, ?_, ?_⟩
      · have h1' : Bool.xor (p.1 j) (sourceOffset i) = a := by
          simpa [biXorOffsetPair, BoolSeq.xor_apply, hSourcej] using h1
        exact (bool_xor_eq_iff_eq_xor (p.1 j) (sourceOffset i) a).1 h1'
      · have h2' : Bool.xor (p.2 j) (targetOffset i) = b := by
          simpa [biXorOffsetPair, BoolSeq.xor_apply, hTargetj] using h2
        exact (bool_xor_eq_iff_eq_xor (p.2 j) (targetOffset i) b).1 h2'
    · intro hj
      rcases (mem_groundOrbitCellFinset
        G p i j (Bool.xor a (sourceOffset i)) (Bool.xor b (targetOffset i))).1 hj with
        ⟨hij, h1, h2⟩
      have hSourcej : sourceOffset j = sourceOffset i := hSourceConst hij
      have hTargetj : targetOffset j = targetOffset i := hTargetConst hij
      refine (mem_groundOrbitCellFinset
        G (biXorOffsetPair p sourceOffset targetOffset) i j a b).2 ?_
      refine ⟨hij, ?_, ?_⟩
      · have h1' : Bool.xor (p.1 j) (sourceOffset i) = a :=
          (bool_xor_eq_iff_eq_xor (p.1 j) (sourceOffset i) a).2 h1
        simpa [biXorOffsetPair, BoolSeq.xor_apply, hSourcej] using h1'
      · have h2' : Bool.xor (p.2 j) (targetOffset i) = b :=
          (bool_xor_eq_iff_eq_xor (p.2 j) (targetOffset i) b).2 h2
        simpa [biXorOffsetPair, BoolSeq.xor_apply, hTargetj] using h2'
  simp [groundOrbitBlockCellCount, hEq]

theorem groundOrbitBlockVennCounts_biXorOffsetPair_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset targetOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (i : Fin n) :
    groundOrbitBlockVennCounts G (biXorOffsetPair p sourceOffset targetOffset) i =
      OrderedEdgeVennCounts.biXorOffset (sourceOffset i) (targetOffset i)
        (groundOrbitBlockVennCounts G p i) := by
  ext <;>
    cases hSourcei : sourceOffset i <;>
    cases hTargeti : targetOffset i <;>
    simp [groundOrbitBlockVennCounts,
      OrderedEdgeVennCounts.biXorOffset,
      OrderedEdgeVennCounts.biXorOffsetSource,
      OrderedEdgeVennCounts.biXorOffsetTarget,
      hSourcei, hTargeti,
      groundOrbitBlockCellCount_biXorOffsetPair_of_mem_fullyFixed
        (G := G) (p := p)
        (sourceOffset := sourceOffset) (targetOffset := targetOffset)
        hSourceFixed hTargetFixed i]

theorem groundOrbitBlockVennCounts_biXorOffsetSourcePair_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    (i : Fin n) :
    groundOrbitBlockVennCounts G (biXorOffsetSourcePair p sourceOffset) i =
      OrderedEdgeVennCounts.biXorOffsetSource (sourceOffset i)
        (groundOrbitBlockVennCounts G p i) := by
  simpa [biXorOffsetSourcePair, biXorOffsetPair,
      OrderedEdgeVennCounts.biXorOffset,
      OrderedEdgeVennCounts.biXorOffsetTarget] using
    groundOrbitBlockVennCounts_biXorOffsetPair_of_mem_fullyFixed
      (G := G) (p := p)
      (sourceOffset := sourceOffset) (targetOffset := BoolSeq.zero)
      hSourceFixed (zero_in_fullyFixed G) i

theorem groundOrbitBlockVennCounts_biXorOffsetTargetPair_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {targetOffset : BoolSeq n}
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    (i : Fin n) :
    groundOrbitBlockVennCounts G (biXorOffsetTargetPair p targetOffset) i =
      OrderedEdgeVennCounts.biXorOffsetTarget (targetOffset i)
        (groundOrbitBlockVennCounts G p i) := by
  simpa [biXorOffsetTargetPair, biXorOffsetPair,
      OrderedEdgeVennCounts.biXorOffset,
      OrderedEdgeVennCounts.biXorOffsetSource] using
    groundOrbitBlockVennCounts_biXorOffsetPair_of_mem_fullyFixed
      (G := G) (p := p)
      (sourceOffset := BoolSeq.zero) (targetOffset := targetOffset)
      (zero_in_fullyFixed G) hTargetFixed i

theorem groundOrbitBlockVennCounts_biXorOffsetSourcePair_ff_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : sourceOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetSourcePair p sourceOffset) i).ff =
      (groundOrbitBlockVennCounts G p i).tf := by
  have h :=
    congrArg OrderedEdgeVennCounts.ff
      (groundOrbitBlockVennCounts_biXorOffsetSourcePair_of_mem_fullyFixed
        (G := G) (p := p) (sourceOffset := sourceOffset) hSourceFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetSource, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetSourcePair_tf_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : sourceOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetSourcePair p sourceOffset) i).tf =
      (groundOrbitBlockVennCounts G p i).ff := by
  have h :=
    congrArg OrderedEdgeVennCounts.tf
      (groundOrbitBlockVennCounts_biXorOffsetSourcePair_of_mem_fullyFixed
        (G := G) (p := p) (sourceOffset := sourceOffset) hSourceFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetSource, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetSourcePair_ft_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : sourceOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetSourcePair p sourceOffset) i).ft =
      (groundOrbitBlockVennCounts G p i).tt := by
  have h :=
    congrArg OrderedEdgeVennCounts.ft
      (groundOrbitBlockVennCounts_biXorOffsetSourcePair_of_mem_fullyFixed
        (G := G) (p := p) (sourceOffset := sourceOffset) hSourceFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetSource, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetSourcePair_tt_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {sourceOffset : BoolSeq n}
    (hSourceFixed : sourceOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : sourceOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetSourcePair p sourceOffset) i).tt =
      (groundOrbitBlockVennCounts G p i).ft := by
  have h :=
    congrArg OrderedEdgeVennCounts.tt
      (groundOrbitBlockVennCounts_biXorOffsetSourcePair_of_mem_fullyFixed
        (G := G) (p := p) (sourceOffset := sourceOffset) hSourceFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetSource, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetTargetPair_ff_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {targetOffset : BoolSeq n}
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : targetOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetTargetPair p targetOffset) i).ff =
      (groundOrbitBlockVennCounts G p i).ft := by
  have h :=
    congrArg OrderedEdgeVennCounts.ff
      (groundOrbitBlockVennCounts_biXorOffsetTargetPair_of_mem_fullyFixed
        (G := G) (p := p) (targetOffset := targetOffset) hTargetFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetTarget, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetTargetPair_ft_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {targetOffset : BoolSeq n}
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : targetOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetTargetPair p targetOffset) i).ft =
      (groundOrbitBlockVennCounts G p i).ff := by
  have h :=
    congrArg OrderedEdgeVennCounts.ft
      (groundOrbitBlockVennCounts_biXorOffsetTargetPair_of_mem_fullyFixed
        (G := G) (p := p) (targetOffset := targetOffset) hTargetFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetTarget, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetTargetPair_tf_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {targetOffset : BoolSeq n}
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : targetOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetTargetPair p targetOffset) i).tf =
      (groundOrbitBlockVennCounts G p i).tt := by
  have h :=
    congrArg OrderedEdgeVennCounts.tf
      (groundOrbitBlockVennCounts_biXorOffsetTargetPair_of_mem_fullyFixed
        (G := G) (p := p) (targetOffset := targetOffset) hTargetFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetTarget, hBit] using h

theorem groundOrbitBlockVennCounts_biXorOffsetTargetPair_tt_of_true
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n × BoolSeq n}
    {targetOffset : BoolSeq n}
    (hTargetFixed : targetOffset ∈ fullyFixed G)
    {i : Fin n} (hBit : targetOffset i = true) :
    (groundOrbitBlockVennCounts G (biXorOffsetTargetPair p targetOffset) i).tt =
      (groundOrbitBlockVennCounts G p i).tf := by
  have h :=
    congrArg OrderedEdgeVennCounts.tt
      (groundOrbitBlockVennCounts_biXorOffsetTargetPair_of_mem_fullyFixed
        (G := G) (p := p) (targetOffset := targetOffset) hTargetFixed i)
  simpa [OrderedEdgeVennCounts.biXorOffsetTarget, hBit] using h

/-- List entry for a bi-offset relocation, carrying the independent source and
target fully-fixed offsets together with the explicit `noLoop` witness. -/
structure biXorOffsetRelocationData
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) where
  sourceOffset : BoolSeq n
  sourceOffset_mem_fullyFixed : sourceOffset ∈ fullyFixed G
  targetOffset : BoolSeq n
  targetOffset_mem_fullyFixed : targetOffset ∈ fullyFixed G
  noLoop : biXorOffsetNoLoop α sourceOffset targetOffset

/-- The finite family of independently source/target XOR-relocated labels
described by a relocation data list. -/
def biXorOffsetRelocatedLabels
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (relocations : List (biXorOffsetRelocationData α)) :
    List (ActiveFPFLabel G) :=
  relocations.map fun d =>
    biXorOffsetActiveLabel
      α d.sourceOffset d.targetOffset
      d.sourceOffset_mem_fullyFixed d.targetOffset_mem_fullyFixed d.noLoop

/-- Specialized bank constructor for independently source/target XOR-relocated
labels classified by their ordered Venn profiles. The profile-constancy and
profile-distinctness premises remain explicit. -/
noncomputable def biXorOffsetClassifiedLabelBankOfDistinctVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (relocations : List (biXorOffsetRelocationData α))
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ γ ∈ biXorOffsetRelocatedLabels α relocations,
          β ≠ γ → profile β ≠ profile γ) :
    ClassifiedLabelBank G (Fin n → OrderedEdgeVennCounts) :=
  classifiedLabelBankOfConstantProfiles
    (labels := biXorOffsetRelocatedLabels α relocations)
    (classifier := xorOffsetVennClassifier G)
    (profile := profile)
    (hInvariant := by
      intro σ hσU p
      exact xorOffsetVennClassifier_pairRightAct_invariant
        (G := G) (p := p) hσU)
    hConst hDistinct

theorem biXorOffsetLiteralUnionSeparation_of_distinctVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (relocations : List (biXorOffsetRelocationData α))
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ γ ∈ biXorOffsetRelocatedLabels α relocations,
          β ≠ γ → profile β ≠ profile γ) :
    LiteralUnionSeparation (biXorOffsetRelocatedLabels α relocations) := by
  exact
    (biXorOffsetClassifiedLabelBankOfDistinctVennProfiles
      (G := G) α relocations profile hConst hDistinct).literalUnionSeparation

theorem biXorOffsetSelectedGraph_no_splicing_of_distinctVennProfiles
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G)
    (relocations : List (biXorOffsetRelocationData α))
    (profile : ActiveFPFLabel G → Fin n → OrderedEdgeVennCounts)
    (hConst :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ p ∈ labelGraph β, xorOffsetVennClassifier G p = profile β)
    (hDistinct :
      ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
        ∀ γ ∈ biXorOffsetRelocatedLabels α relocations,
          β ≠ γ → profile β ≠ profile γ) :
    ∀ β ∈ biXorOffsetRelocatedLabels α relocations,
      selectedGraph (biXorOffsetRelocatedLabels α relocations) ∩
        pairSaturation (outsideStab G) (labelGraph β) = labelGraph β := by
  exact
    biXorOffsetLiteralUnionSeparation_of_distinctVennProfiles
      (G := G) α relocations profile hConst hDistinct

end

end PermGroupBoolean.Q2fpf
