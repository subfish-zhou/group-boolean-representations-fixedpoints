import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

namespace BoolSeq

/-- Coordinatewise XOR on Boolean sequences. -/
def xor (x z : BoolSeq n) : BoolSeq n := fun i => Bool.xor (x i) (z i)

@[simp] theorem xor_apply (x z : BoolSeq n) (i : Fin n) :
    xor x z i = Bool.xor (x i) (z i) := rfl

@[simp] theorem xor_zero_right (x : BoolSeq n) : xor x BoolSeq.zero = x := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.zero, h]

@[simp] theorem xor_zero_left (x : BoolSeq n) : xor BoolSeq.zero x = x := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.zero, h]

@[simp] theorem xor_self (x : BoolSeq n) : xor x x = BoolSeq.zero := by
  funext i
  cases h : x i <;> simp [xor, BoolSeq.zero, h]

theorem xor_comm (x z : BoolSeq n) : xor x z = xor z x := by
  funext i
  cases hx : x i <;> cases hz : z i <;> simp [xor, hx, hz]

theorem xor_assoc (x y z : BoolSeq n) :
    xor (xor x y) z = xor x (xor y z) := by
  funext i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
    simp [xor, hx, hy, hz]

@[simp] theorem xor_involutive_right (x z : BoolSeq n) :
    xor (xor x z) z = x := by
  rw [xor_assoc, xor_self, xor_zero_right]

@[simp] theorem xor_involutive_left (x z : BoolSeq n) :
    xor z (xor z x) = x := by
  rw [(xor_assoc z z x).symm, xor_self, xor_zero_left]

theorem xor_right_injective (z : BoolSeq n) :
    Function.Injective (fun x : BoolSeq n => xor x z) := by
  intro x y hxy
  have hxy' := congrArg (fun w => xor w z) hxy
  simpa using hxy'

theorem xor_right_bijective (z : BoolSeq n) :
    Function.Bijective (fun x : BoolSeq n => xor x z) := by
  refine ⟨xor_right_injective z, ?_⟩
  intro x
  refine ⟨xor x z, ?_⟩
  simp

@[simp] theorem xor_rightAct (x z : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (xor x z).rightAct σ = xor (x.rightAct σ) (z.rightAct σ) := rfl

theorem xor_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {x z : BoolSeq n}
    (hx : x ∈ fullyFixed G) (hz : z ∈ fullyFixed G) :
    xor x z ∈ fullyFixed G := by
  intro σ hσ
  rw [xor_rightAct, hx σ hσ, hz σ hσ]

theorem xor_mem_fullyFixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (x z : BoolSeq n)
    (hz : z ∈ fullyFixed G) :
    xor x z ∈ fullyFixed G ↔ x ∈ fullyFixed G := by
  constructor
  · intro hxz σ hσ
    have hEq : xor (x.rightAct σ) (z.rightAct σ) = xor x z := by
      simpa [xor_rightAct] using hxz σ hσ
    rw [hz σ hσ] at hEq
    exact xor_right_injective z hEq
  · intro hx
    exact xor_mem_fullyFixed hx hz

theorem xor_rightAct_of_mem_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    (x z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    (xor x z).rightAct σ = xor (x.rightAct σ) z := by
  rw [xor_rightAct, hz σ hσ]

theorem xor_rightAct_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (x z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    (xor x z).rightAct σ = xor (x.rightAct σ) z := by
  rw [xor_rightAct, hσ z hz]

end BoolSeq

/-- The source orbit obtained from `α.source` by XOR-translating by `z`.

We encode it as a preimage because XOR translation is involutive. -/
def xorOffsetSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) : Set (BoolSeq n) :=
  {x | BoolSeq.xor x z ∈ α.source}

@[simp] theorem mem_xorOffsetSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z x : BoolSeq n) :
    x ∈ xorOffsetSource α z ↔ BoolSeq.xor x z ∈ α.source :=
  Iff.rfl

@[simp] theorem xor_mem_xorOffsetSource_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z x : BoolSeq n) :
    BoolSeq.xor x z ∈ xorOffsetSource α z ↔ x ∈ α.source := by
  simp [xorOffsetSource]

@[simp] theorem xorOffsetSource_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    xorOffsetSource α BoolSeq.zero = α.source := by
  ext x
  show BoolSeq.xor x BoolSeq.zero ∈ α.source ↔ x ∈ α.source
  simp

theorem xorOffsetSource_eq_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z w : BoolSeq n) :
    xorOffsetSource α z = xorOffsetSource α w ↔
      ∀ x, BoolSeq.xor x z ∈ α.source ↔ BoolSeq.xor x w ∈ α.source := by
  constructor
  · intro hEq x
    simpa [xorOffsetSource] using congrArg (fun S : Set (BoolSeq n) => x ∈ S) hEq
  · intro h
    ext x
    simpa [xorOffsetSource] using h x

theorem xorOffsetSource_eq_source_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) :
    xorOffsetSource α z = α.source ↔
      ∀ x, BoolSeq.xor x z ∈ α.source ↔ x ∈ α.source := by
  constructor
  · intro hEq x
    simpa [xorOffsetSource] using congrArg (fun S : Set (BoolSeq n) => x ∈ S) hEq
  · intro h
    ext x
    simpa [xorOffsetSource] using h x

/-- XOR-translate both coordinates of an edge by the same offset. -/
def pairXorOffset (p : BoolSeq n × BoolSeq n) (z : BoolSeq n) :
    BoolSeq n × BoolSeq n :=
  (BoolSeq.xor p.1 z, BoolSeq.xor p.2 z)

@[simp] theorem pairXorOffset_fst (p : BoolSeq n × BoolSeq n) (z : BoolSeq n) :
    (pairXorOffset p z).1 = BoolSeq.xor p.1 z := rfl

@[simp] theorem pairXorOffset_snd (p : BoolSeq n × BoolSeq n) (z : BoolSeq n) :
    (pairXorOffset p z).2 = BoolSeq.xor p.2 z := rfl

@[simp] theorem pairXorOffset_involutive (p : BoolSeq n × BoolSeq n) (z : BoolSeq n) :
    pairXorOffset (pairXorOffset p z) z = p := by
  cases p
  simp [pairXorOffset]

theorem pairXorOffset_rightAct_of_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    (p : BoolSeq n × BoolSeq n) (z : BoolSeq n)
    (hz : z ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    (((pairXorOffset p z).1).rightAct σ, ((pairXorOffset p z).2).rightAct σ) =
      pairXorOffset (p.1.rightAct σ, p.2.rightAct σ) z := by
  apply Prod.ext
  · simp [pairXorOffset, BoolSeq.xor_rightAct, hσ z hz]
  · simp [pairXorOffset, BoolSeq.xor_rightAct, hσ z hz]

/-- Set-theoretic image of a graph under `pairXorOffset`. -/
def pairXorOffsetImage
    (Γ : Set (BoolSeq n × BoolSeq n)) (z : BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {q | ∃ p ∈ Γ, q = pairXorOffset p z}

/-- Relocate an active label by the fully-fixed XOR offset `z`. -/
def xorOffsetActiveLabel
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    ActiveFPFLabel G where
  source := xorOffsetSource α z
  label := fun x => BoolSeq.xor (α.label (BoolSeq.xor x z)) z
  source_outside := by
    intro x hx hxF
    have hxzF : BoolSeq.xor x z ∈ fullyFixed G :=
      (BoolSeq.xor_mem_fullyFixed_iff G x z hz).2 hxF
    exact α.source_outside hx hxzF
  source_invariant := by
    intro x hx σ hσ
    have hMoved : (BoolSeq.xor x z).rightAct σ ∈ α.source :=
      α.source_invariant (BoolSeq.xor x z) hx σ hσ
    simpa [BoolSeq.xor_rightAct_of_mem_fullyFixed (x := x) (z := z) hz hσ] using hMoved
  source_transitive := by
    intro x hx y hy
    obtain ⟨σ, hσEq⟩ :=
      α.source_transitive (BoolSeq.xor x z) hx (BoolSeq.xor y z) hy
    refine ⟨σ, ?_⟩
    have hEq : BoolSeq.xor y z = BoolSeq.xor (x.rightAct (σ : Equiv.Perm (Fin n))) z := by
      simpa [BoolSeq.xor_rightAct_of_mem_fullyFixed (x := x) (z := z) hz σ.property] using hσEq
    exact BoolSeq.xor_right_injective z hEq
  equivariant := by
    intro σ hσ x hx
    rw [← BoolSeq.xor_rightAct_of_mem_fullyFixed (x := x) (z := z) hz hσ]
    rw [α.equivariant σ hσ (BoolSeq.xor x z) hx]
    exact (BoolSeq.xor_rightAct_of_mem_fullyFixed
      (x := α.label (BoolSeq.xor x z)) (z := z) hz hσ).symm
  fpf := by
    intro x hx hEq
    have hEq' := congrArg (fun y => BoolSeq.xor y z) hEq
    have hBase : α.label (BoolSeq.xor x z) = BoolSeq.xor x z := by
      simpa [BoolSeq.xor_assoc] using hEq'
    exact α.fpf (BoolSeq.xor x z) hx hBase
  active := by
    obtain ⟨x, hx, hActive⟩ := α.active
    refine ⟨BoolSeq.xor x z, ?_, ?_⟩
    · simpa [xorOffsetSource, BoolSeq.xor_assoc]
    · have hOffset : BoolSeq.xor (α.label x) z ∉ fullyFixed G := by
        intro hFixed
        exact hActive ((BoolSeq.xor_mem_fullyFixed_iff G (α.label x) z hz).1 hFixed)
      simpa [BoolSeq.xor_assoc] using hOffset

@[simp] theorem xorOffsetActiveLabel_source
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    (xorOffsetActiveLabel α z hz).source = xorOffsetSource α z := rfl

@[simp] theorem xorOffsetActiveLabel_label_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z x : BoolSeq n) (hz : z ∈ fullyFixed G) :
    (xorOffsetActiveLabel α z hz).label x =
      BoolSeq.xor (α.label (BoolSeq.xor x z)) z := rfl

theorem mem_labelGraph_xorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph (xorOffsetActiveLabel α z hz) ↔
      pairXorOffset p z ∈ labelGraph α := by
  constructor
  · rintro ⟨hpSource, hpLabel⟩
    refine ⟨hpSource, ?_⟩
    change BoolSeq.xor p.2 z = α.label (BoolSeq.xor p.1 z)
    rw [hpLabel]
    simp
  · intro hp
    rcases hp with ⟨hpSource, hpLabel⟩
    have hpLabel' : BoolSeq.xor p.2 z = α.label (BoolSeq.xor p.1 z) := by
      simpa [pairXorOffset] using hpLabel
    refine ⟨hpSource, ?_⟩
    calc
      p.2 = BoolSeq.xor (BoolSeq.xor p.2 z) z := by
        symm
        exact BoolSeq.xor_involutive_right p.2 z
      _ = BoolSeq.xor (α.label (BoolSeq.xor p.1 z)) z := by rw [hpLabel']

theorem mem_pairXorOffset_labelGraph_xorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {p : BoolSeq n × BoolSeq n} :
    pairXorOffset p z ∈ labelGraph (xorOffsetActiveLabel α z hz) ↔
      p ∈ labelGraph α := by
  simpa using
    (mem_labelGraph_xorOffsetActiveLabel_iff
      (α := α) (z := z) (hz := hz) (p := pairXorOffset p z))

theorem mem_labelGraph_xorOffsetActiveLabel_image_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {p : BoolSeq n × BoolSeq n} :
    p ∈ labelGraph (xorOffsetActiveLabel α z hz) ↔
      ∃ q ∈ labelGraph α, p = pairXorOffset q z := by
  constructor
  · intro hp
    refine ⟨pairXorOffset p z, ?_, ?_⟩
    · exact (mem_labelGraph_xorOffsetActiveLabel_iff α z hz).1 hp
    · simp
  · rintro ⟨q, hq, rfl⟩
    exact (mem_pairXorOffset_labelGraph_xorOffsetActiveLabel_iff α z hz).2 hq

theorem labelGraph_xorOffsetActiveLabel_eq_pairXorOffsetImage
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    labelGraph (xorOffsetActiveLabel α z hz) =
      pairXorOffsetImage (labelGraph α) z := by
  ext p
  constructor
  · intro hp
    exact (mem_labelGraph_xorOffsetActiveLabel_image_iff α z hz).1 hp
  · intro hp
    exact (mem_labelGraph_xorOffsetActiveLabel_image_iff α z hz).2 hp

theorem preservesPairwise_labelGraph_xorOffsetActiveLabel_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ outsideStab G) :
    preservesPairwise (labelGraph (xorOffsetActiveLabel α z hz)) σ ↔
      preservesPairwise (labelGraph α) σ := by
  constructor
  · intro hPres p hp
    have hpReloc : pairXorOffset p z ∈ labelGraph (xorOffsetActiveLabel α z hz) :=
      (mem_pairXorOffset_labelGraph_xorOffsetActiveLabel_iff α z hz).2 hp
    have hMoved := hPres (pairXorOffset p z) hpReloc
    have hzσ : z.rightAct σ = z := hσ z hz
    have hMoved' :
        pairXorOffset (p.1.rightAct σ, p.2.rightAct σ) z ∈
          labelGraph (xorOffsetActiveLabel α z hz) := by
      simpa [pairXorOffset, BoolSeq.xor_rightAct, hzσ] using hMoved
    exact
      (mem_pairXorOffset_labelGraph_xorOffsetActiveLabel_iff
        α z hz (p := (p.1.rightAct σ, p.2.rightAct σ))).1 hMoved'
  · intro hPres p hp
    have hpBase : pairXorOffset p z ∈ labelGraph α :=
      (mem_labelGraph_xorOffsetActiveLabel_iff α z hz).1 hp
    have hMoved := hPres (pairXorOffset p z) hpBase
    have hzσ : z.rightAct σ = z := hσ z hz
    have hMoved' :
        pairXorOffset (p.1.rightAct σ, p.2.rightAct σ) z ∈ labelGraph α := by
      simpa [pairXorOffset, BoolSeq.xor_rightAct, hzσ] using hMoved
    exact
      (mem_labelGraph_xorOffsetActiveLabel_iff
        α z hz (p := (p.1.rightAct σ, p.2.rightAct σ))).2 hMoved'

theorem graphStabIn_labelGraph_xorOffsetActiveLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    graphStabIn (outsideStab G) (labelGraph (xorOffsetActiveLabel α z hz)) =
      graphStabIn (outsideStab G) (labelGraph α) := by
  ext σ
  constructor
  · intro hσ
    refine ⟨hσ.1, ?_, ?_⟩
    · exact
        (preservesPairwise_labelGraph_xorOffsetActiveLabel_iff
          α z hz hσ.1).1 hσ.2.1
    · have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ.1
      exact
        (preservesPairwise_labelGraph_xorOffsetActiveLabel_iff
          α z hz hσinv).1 hσ.2.2
  · intro hσ
    refine ⟨hσ.1, ?_, ?_⟩
    · exact
        (preservesPairwise_labelGraph_xorOffsetActiveLabel_iff
          α z hz hσ.1).2 hσ.2.1
    · have hσinv : σ⁻¹ ∈ outsideStab G := (outsideStab G).inv_mem hσ.1
      exact
        (preservesPairwise_labelGraph_xorOffsetActiveLabel_iff
          α z hz hσinv).2 hσ.2.2

theorem activeLabelStab_xorOffsetActiveLabel_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) (hz : z ∈ fullyFixed G) :
    activeLabelStab (xorOffsetActiveLabel α z hz) = activeLabelStab α := by
  unfold activeLabelStab
  exact graphStabIn_labelGraph_xorOffsetActiveLabel_eq α z hz

/-- Two offsets collide when they relocate `α` onto the same source orbit. -/
def xorOffsetSourceCollision
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z w : BoolSeq n) : Prop :=
  xorOffsetSource α z = xorOffsetSource α w

theorem xorOffsetSourceCollision_refl
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) :
    xorOffsetSourceCollision α z z := rfl

theorem xorOffsetSourceCollision_symm
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z w : BoolSeq n} :
    xorOffsetSourceCollision α z w →
      xorOffsetSourceCollision α w z := by
  intro h
  exact h.symm

theorem xorOffsetSourceCollision_trans
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z w u : BoolSeq n} :
    xorOffsetSourceCollision α z w →
      xorOffsetSourceCollision α w u →
      xorOffsetSourceCollision α z u := by
  intro hzw hwu
  exact hzw.trans hwu

/-- Setoid on fully-fixed offsets modulo equality of relocated sources. -/
def xorOffsetSourceSetoid
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    Setoid {z : BoolSeq n // z ∈ fullyFixed G} := by
  refine ⟨fun z w => xorOffsetSourceCollision α z.1 w.1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact xorOffsetSourceCollision_refl α z.1
  · intro z w h
    exact h.symm
  · intro z w u hzw hwu
    exact hzw.trans hwu

/-- Fully-fixed offsets whose relocated source equals the base source of `α`.

This is a subgroup-style carrier under XOR, but deliberately remains an
explicit set instead of a global algebraic instance on `BoolSeq`. -/
def xorOffsetSourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) : Set (BoolSeq n) :=
  {z | z ∈ fullyFixed G ∧ xorOffsetSource α z = α.source}

@[simp] theorem mem_xorOffsetSourceCollisionSubgroup_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) (z : BoolSeq n) :
    z ∈ xorOffsetSourceCollisionSubgroup α ↔
      z ∈ fullyFixed G ∧ xorOffsetSource α z = α.source :=
  Iff.rfl

theorem zero_mem_xorOffsetSourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    BoolSeq.zero ∈ xorOffsetSourceCollisionSubgroup α := by
  refine ⟨?_, xorOffsetSource_zero α⟩
  intro σ hσ
  funext i
  simp [BoolSeq.rightAct, BoolSeq.zero]

theorem fullyFixed_of_mem_xorOffsetSourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z : BoolSeq n}
    (hz : z ∈ xorOffsetSourceCollisionSubgroup α) :
    z ∈ fullyFixed G :=
  hz.1

theorem xor_mem_xorOffsetSourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z w : BoolSeq n}
    (hz : z ∈ xorOffsetSourceCollisionSubgroup α)
    (hw : w ∈ xorOffsetSourceCollisionSubgroup α) :
    BoolSeq.xor z w ∈ xorOffsetSourceCollisionSubgroup α := by
  rcases hz with ⟨hzFixed, hzEq⟩
  rcases hw with ⟨hwFixed, hwEq⟩
  refine ⟨BoolSeq.xor_mem_fullyFixed hzFixed hwFixed, ?_⟩
  have hzMem := (xorOffsetSource_eq_source_iff α z).1 hzEq
  have hwMem := (xorOffsetSource_eq_source_iff α w).1 hwEq
  apply (xorOffsetSource_eq_source_iff α (BoolSeq.xor z w)).2
  intro x
  calc
    BoolSeq.xor x (BoolSeq.xor z w) ∈ α.source
        ↔ BoolSeq.xor (BoolSeq.xor x z) w ∈ α.source := by
            rw [(BoolSeq.xor_assoc x z w).symm]
    _ ↔ BoolSeq.xor x z ∈ α.source := hwMem (BoolSeq.xor x z)
    _ ↔ x ∈ α.source := hzMem x

theorem self_inverse_mem_xorOffsetSourceCollisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z : BoolSeq n}
    (hz : z ∈ xorOffsetSourceCollisionSubgroup α) :
    BoolSeq.xor z z ∈ xorOffsetSourceCollisionSubgroup α := by
  simpa using xor_mem_xorOffsetSourceCollisionSubgroup α hz hz

theorem xorOffsetSource_eq_iff_xor_mem_collisionSubgroup
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {z w : BoolSeq n}
    (hz : z ∈ fullyFixed G) (hw : w ∈ fullyFixed G) :
    xorOffsetSource α z = xorOffsetSource α w ↔
      BoolSeq.xor z w ∈ xorOffsetSourceCollisionSubgroup α := by
  constructor
  · intro hEq
    refine ⟨BoolSeq.xor_mem_fullyFixed hz hw, ?_⟩
    have hMem := (xorOffsetSource_eq_iff α z w).1 hEq
    apply (xorOffsetSource_eq_source_iff α (BoolSeq.xor z w)).2
    intro x
    calc
      BoolSeq.xor x (BoolSeq.xor z w) ∈ α.source
          ↔ BoolSeq.xor (BoolSeq.xor x z) w ∈ α.source := by
              rw [(BoolSeq.xor_assoc x z w).symm]
      _ ↔ BoolSeq.xor (BoolSeq.xor x z) z ∈ α.source := (hMem (BoolSeq.xor x z)).symm
      _ ↔ x ∈ α.source := by
            simp
  · rintro ⟨_, hDiff⟩
    have hMem := (xorOffsetSource_eq_source_iff α (BoolSeq.xor z w)).1 hDiff
    apply (xorOffsetSource_eq_iff α z w).2
    intro x
    calc
      BoolSeq.xor x z ∈ α.source
          ↔ BoolSeq.xor (BoolSeq.xor x z) (BoolSeq.xor z w) ∈ α.source := (hMem (BoolSeq.xor x z)).symm
      _ ↔ BoolSeq.xor (BoolSeq.xor (BoolSeq.xor x z) z) w ∈ α.source := by
            rw [(BoolSeq.xor_assoc (BoolSeq.xor x z) z w).symm]
      _ ↔ BoolSeq.xor x w ∈ α.source := by
            simp

private theorem xorOffset_activeFPFLabel_source_eq_of_mem_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G)
    {x : BoolSeq n} (hxα : x ∈ α.source) (hxβ : x ∈ β.source) :
    α.source = β.source := by
  ext y
  constructor
  · intro hyα
    obtain ⟨σ, hσEq⟩ := α.source_transitive x hxα y hyα
    rw [hσEq]
    exact β.source_invariant x hxβ (σ : Equiv.Perm (Fin n)) σ.property
  · intro hyβ
    obtain ⟨σ, hσEq⟩ := β.source_transitive x hxβ y hyβ
    rw [hσEq]
    exact α.source_invariant x hxα (σ : Equiv.Perm (Fin n)) σ.property

private theorem xorOffset_activeFPFLabel_source_disjoint_or_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α β : ActiveFPFLabel G) :
    Disjoint α.source β.source ∨ α.source = β.source := by
  by_cases hMeet : ∃ x, x ∈ α.source ∧ x ∈ β.source
  · right
    obtain ⟨x, hxα, hxβ⟩ := hMeet
    exact xorOffset_activeFPFLabel_source_eq_of_mem_mem α β hxα hxβ
  · left
    rw [Set.disjoint_left]
    intro x hxα hxβ
    exact hMeet ⟨x, hxα, hxβ⟩

/-- Pairwise source-collision freeness for a family of fully-fixed offsets. -/
def pairwiseCollisionFreeOffsets
    {G : Subgroup (Equiv.Perm (Fin n))} {ι : Type*}
    (α : ActiveFPFLabel G)
    (offsets : ι → {z : BoolSeq n // z ∈ fullyFixed G}) : Prop :=
  Pairwise fun i j => xorOffsetSource α (offsets i).1 ≠ xorOffsetSource α (offsets j).1

theorem pairwiseCollisionFreeOffsets_iff_pairwise_not_setoid
    {G : Subgroup (Equiv.Perm (Fin n))} {ι : Type*}
    (α : ActiveFPFLabel G)
    (offsets : ι → {z : BoolSeq n // z ∈ fullyFixed G}) :
    pairwiseCollisionFreeOffsets α offsets ↔
      Pairwise fun i j => ¬ (xorOffsetSourceSetoid α).r (offsets i) (offsets j) :=
  Iff.rfl

theorem pairwiseDisjoint_xorOffsetActiveLabel_sources_of_pairwiseCollisionFree
    {G : Subgroup (Equiv.Perm (Fin n))} {ι : Type*}
    (α : ActiveFPFLabel G)
    (offsets : ι → {z : BoolSeq n // z ∈ fullyFixed G})
    (hFree : pairwiseCollisionFreeOffsets α offsets) :
    Pairwise fun i j =>
      Disjoint
        (xorOffsetActiveLabel α (offsets i).1 (offsets i).2).source
        (xorOffsetActiveLabel α (offsets j).1 (offsets j).2).source := by
  intro i j hij
  cases xorOffset_activeFPFLabel_source_disjoint_or_eq
      (xorOffsetActiveLabel α (offsets i).1 (offsets i).2)
      (xorOffsetActiveLabel α (offsets j).1 (offsets j).2) with
  | inl hDisj =>
      exact hDisj
  | inr hEq =>
      exact False.elim <|
        hFree hij <|
          by simpa [xorOffsetActiveLabel_source] using hEq
