import PermGroupBoolean.Q2fpf.MarkerCompatibleOvergroupIntersection
import PermGroupBoolean.Q2fpf.ResidualOrbitPacketPeel

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The five exact witness edge-packet names, with the intended priority order:
target-zero, target-one, loop, complement, then good discrepancy. -/
inductive FiveEdgePacketName
  | targetZero
  | targetOne
  | loop
  | complement
  | good
  deriving DecidableEq, Fintype

namespace FiveEdgePacketName

@[simp] theorem forall_iff
    {P : FiveEdgePacketName → Prop} :
    (∀ k, P k) ↔
      P .targetZero ∧ P .targetOne ∧ P .loop ∧ P .complement ∧ P .good := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _⟩
  · rintro ⟨h0, h1, hLoop, hComp, hGood⟩ k
    cases k <;> assumption

end FiveEdgePacketName

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  have h :=
    congrArg (fun z : BoolSeq n => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

/-- Priority classifier for the five edge packets of an exact witness. -/
def ExactWitness.edgePacketName
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    FiveEdgePacketName :=
  if _h0 : w.f x = BoolSeq.zero then
    .targetZero
  else if _h1 : w.f x = BoolSeq.one then
    .targetOne
  else if _hLoop : w.f x = x then
    .loop
  else if _hComp : w.f x = x.complement then
    .complement
  else
    .good

def ExactWitness.targetZeroSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) : Set (BoolSeq n) :=
  {x | w.f x = BoolSeq.zero}

def ExactWitness.targetOneSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) : Set (BoolSeq n) :=
  {x | w.f x ≠ BoolSeq.zero ∧ w.f x = BoolSeq.one}

def ExactWitness.loopSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) : Set (BoolSeq n) :=
  {x | w.f x ≠ BoolSeq.zero ∧ w.f x ≠ BoolSeq.one ∧ w.f x = x}

def ExactWitness.complementSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) : Set (BoolSeq n) :=
  {x | w.f x ≠ BoolSeq.zero ∧
      w.f x ≠ BoolSeq.one ∧
      w.f x ≠ x ∧
      w.f x = x.complement}

def ExactWitness.goodSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) : Set (BoolSeq n) :=
  {x | w.f x ≠ BoolSeq.zero ∧
      w.f x ≠ BoolSeq.one ∧
      w.f x ≠ x ∧
      w.f x ≠ x.complement}

/-- Generic source attached to a named five-packet component. -/
def ExactWitness.namedSource
    {G : Subgroup (Equiv.Perm (Fin n))}
    (w : ExactWitness (n := n) G) (k : FiveEdgePacketName) :
    Set (BoolSeq n) :=
  match k with
  | .targetZero => w.targetZeroSource
  | .targetOne => w.targetOneSource
  | .loop => w.loopSource
  | .complement => w.complementSource
  | .good => w.goodSource

namespace ExactWitness

variable {G : Subgroup (Equiv.Perm (Fin n))}

@[simp] theorem mem_namedSource
    (w : ExactWitness (n := n) G) (k : FiveEdgePacketName) (x : BoolSeq n) :
    x ∈ w.namedSource k ↔
      match k with
      | .targetZero => w.f x = BoolSeq.zero
      | .targetOne => w.f x ≠ BoolSeq.zero ∧ w.f x = BoolSeq.one
      | .loop => w.f x ≠ BoolSeq.zero ∧ w.f x ≠ BoolSeq.one ∧ w.f x = x
      | .complement =>
          w.f x ≠ BoolSeq.zero ∧
            w.f x ≠ BoolSeq.one ∧
            w.f x ≠ x ∧
            w.f x = x.complement
      | .good =>
          w.f x ≠ BoolSeq.zero ∧
            w.f x ≠ BoolSeq.one ∧
            w.f x ≠ x ∧
            w.f x ≠ x.complement := by
  cases k <;> rfl

theorem targetZeroSource_iff
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.targetZeroSource ↔ w.f x = BoolSeq.zero :=
  Iff.rfl

theorem targetOneSource_iff
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.targetOneSource ↔
      w.f x ≠ BoolSeq.zero ∧ w.f x = BoolSeq.one :=
  Iff.rfl

theorem loopSource_iff
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.loopSource ↔
      w.f x ≠ BoolSeq.zero ∧ w.f x ≠ BoolSeq.one ∧ w.f x = x :=
  Iff.rfl

theorem complementSource_iff
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.complementSource ↔
      w.f x ≠ BoolSeq.zero ∧
        w.f x ≠ BoolSeq.one ∧
        w.f x ≠ x ∧
        w.f x = x.complement :=
  Iff.rfl

theorem goodSource_iff
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.goodSource ↔
      w.f x ≠ BoolSeq.zero ∧
        w.f x ≠ BoolSeq.one ∧
        w.f x ≠ x ∧
        w.f x ≠ x.complement :=
  Iff.rfl

theorem edgePacketName_eq_of_mem_namedSource
    (w : ExactWitness (n := n) G)
    {k : FiveEdgePacketName} {x : BoolSeq n}
    (hx : x ∈ w.namedSource k) :
    w.edgePacketName x = k := by
  cases k
  · exact by
      have hx0 : w.f x = BoolSeq.zero := hx
      simp [edgePacketName, hx0]
  · exact by
      rcases hx with ⟨hx0, hx1⟩
      have hone0 : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
        intro h
        exact hx0 (hx1.trans h)
      simp [edgePacketName, hx0, hx1, hone0]
  · exact by
      rcases hx with ⟨hx0, hx1, hxLoop⟩
      have hxne0 : x ≠ BoolSeq.zero := by
        intro hxZero
        exact hx0 (hxLoop.trans hxZero)
      have hxne1 : x ≠ BoolSeq.one := by
        intro hxOne
        exact hx1 (hxLoop.trans hxOne)
      simp [edgePacketName, hx0, hx1, hxLoop, hxne0, hxne1]
  · exact by
      rcases hx with ⟨hx0, hx1, hxLoop, hxComp⟩
      have hcomp0 : x.complement ≠ BoolSeq.zero := by
        intro h
        exact hx0 (hxComp.trans h)
      have hcomp1 : x.complement ≠ BoolSeq.one := by
        intro h
        exact hx1 (hxComp.trans h)
      have hcompx : x.complement ≠ x := by
        intro h
        exact hxLoop (hxComp.trans h)
      simp [edgePacketName, hx0, hx1, hxLoop, hxComp, hcomp0, hcomp1, hcompx]
  · exact by
      rcases hx with ⟨hx0, hx1, hxLoop, hxComp⟩
      simp [edgePacketName, hx0, hx1, hxLoop, hxComp]

theorem mem_namedSource_edgePacketName
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    x ∈ w.namedSource (w.edgePacketName x) := by
  unfold edgePacketName
  by_cases h0 : w.f x = BoolSeq.zero
  · simpa [namedSource, targetZeroSource, h0]
  · by_cases h1 : w.f x = BoolSeq.one
    · have hone0 : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
        intro h
        exact h0 (h1.trans h)
      simpa [namedSource, targetOneSource, h0, h1, hone0]
    · by_cases hLoop : w.f x = x
      · have hxne0 : x ≠ BoolSeq.zero := by
          intro hxZero
          exact h0 (hLoop.trans hxZero)
        have hxne1 : x ≠ BoolSeq.one := by
          intro hxOne
          exact h1 (hLoop.trans hxOne)
        simpa [namedSource, loopSource, h0, h1, hLoop, hxne0, hxne1]
      · by_cases hComp : w.f x = x.complement
        · have hcomp0 : x.complement ≠ BoolSeq.zero := by
            intro h
            exact h0 (hComp.trans h)
          have hcomp1 : x.complement ≠ BoolSeq.one := by
            intro h
            exact h1 (hComp.trans h)
          have hcompx : x.complement ≠ x := by
            intro h
            exact hLoop (hComp.trans h)
          simpa [namedSource, complementSource, h0, h1, hLoop, hComp,
            hcomp0, hcomp1, hcompx]
        · simpa [namedSource, goodSource, h0, h1, hLoop, hComp]

theorem mem_namedSource_of_edgePacketName_eq
    (w : ExactWitness (n := n) G)
    {k : FiveEdgePacketName} {x : BoolSeq n}
    (hx : w.edgePacketName x = k) :
    x ∈ w.namedSource k := by
  simpa [hx] using w.mem_namedSource_edgePacketName x

theorem existsUnique_namedSource
    (w : ExactWitness (n := n) G) (x : BoolSeq n) :
    ∃! k : FiveEdgePacketName, x ∈ w.namedSource k := by
  refine ⟨w.edgePacketName x, w.mem_namedSource_edgePacketName x, ?_⟩
  intro k hk
  simpa using (w.edgePacketName_eq_of_mem_namedSource hk).symm

theorem namedSource_pairwiseDisjoint
    (w : ExactWitness (n := n) G) :
    Pairwise (fun k l : FiveEdgePacketName => Disjoint (w.namedSource k) (w.namedSource l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro x hxk hxl
  exact hkl <|
    (w.edgePacketName_eq_of_mem_namedSource hxk).symm.trans
      (w.edgePacketName_eq_of_mem_namedSource hxl)

theorem iUnion_namedSource_eq_univ
    (w : ExactWitness (n := n) G) :
    (⋃ k : FiveEdgePacketName, w.namedSource k) = Set.univ := by
  ext x
  constructor
  · intro _
    simp
  · intro _
    exact Set.mem_iUnion.2 ⟨w.edgePacketName x, w.mem_namedSource_edgePacketName x⟩

theorem targetZeroSource_disjoint_targetOneSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetZeroSource w.targetOneSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetZero)
      (j := FiveEdgePacketName.targetOne)
      (by decide : FiveEdgePacketName.targetZero ≠ .targetOne))

theorem targetZeroSource_disjoint_loopSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetZeroSource w.loopSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetZero)
      (j := FiveEdgePacketName.loop)
      (by decide : FiveEdgePacketName.targetZero ≠ .loop))

theorem targetZeroSource_disjoint_complementSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetZeroSource w.complementSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetZero)
      (j := FiveEdgePacketName.complement)
      (by decide : FiveEdgePacketName.targetZero ≠ .complement))

theorem targetZeroSource_disjoint_goodSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetZeroSource w.goodSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetZero)
      (j := FiveEdgePacketName.good)
      (by decide : FiveEdgePacketName.targetZero ≠ .good))

theorem targetOneSource_disjoint_loopSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetOneSource w.loopSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetOne)
      (j := FiveEdgePacketName.loop)
      (by decide : FiveEdgePacketName.targetOne ≠ .loop))

theorem targetOneSource_disjoint_complementSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetOneSource w.complementSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetOne)
      (j := FiveEdgePacketName.complement)
      (by decide : FiveEdgePacketName.targetOne ≠ .complement))

theorem targetOneSource_disjoint_goodSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.targetOneSource w.goodSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.targetOne)
      (j := FiveEdgePacketName.good)
      (by decide : FiveEdgePacketName.targetOne ≠ .good))

theorem loopSource_disjoint_complementSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.loopSource w.complementSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.loop)
      (j := FiveEdgePacketName.complement)
      (by decide : FiveEdgePacketName.loop ≠ .complement))

theorem loopSource_disjoint_goodSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.loopSource w.goodSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.loop)
      (j := FiveEdgePacketName.good)
      (by decide : FiveEdgePacketName.loop ≠ .good))

theorem complementSource_disjoint_goodSource
    (w : ExactWitness (n := n) G) :
    Disjoint w.complementSource w.goodSource := by
  simpa [namedSource] using
    (w.namedSource_pairwiseDisjoint
      (i := FiveEdgePacketName.complement)
      (j := FiveEdgePacketName.good)
      (by decide : FiveEdgePacketName.complement ≠ .good))

theorem union_namedSource_eq_univ
    (w : ExactWitness (n := n) G) :
    w.targetZeroSource ∪ w.targetOneSource ∪ w.loopSource ∪
        w.complementSource ∪ w.goodSource = Set.univ := by
  ext x
  constructor
  · intro _
    simp
  · intro _
    rcases w.existsUnique_namedSource x with ⟨k, hk, -⟩
    rcases k with _ | _ | _ | _ | _
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl (by simpa [namedSource] using hk)
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (by simpa [namedSource] using hk)
    · exact Or.inl <| Or.inl <| Or.inr (by simpa [namedSource] using hk)
    · exact Or.inl <| Or.inr (by simpa [namedSource] using hk)
    · exact Or.inr (by simpa [namedSource] using hk)

theorem edgePacketName_rightAct_eq
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    w.edgePacketName (x.rightAct g) = w.edgePacketName x := by
  have hMap := w.isGMap g hg x
  have h0 :
      w.f (x.rightAct g) = BoolSeq.zero ↔ w.f x = BoolSeq.zero := by
    rw [hMap, rightAct_eq_zero_iff]
  have h1 :
      w.f (x.rightAct g) = BoolSeq.one ↔ w.f x = BoolSeq.one := by
    rw [hMap, rightAct_eq_one_iff]
  have hLoop :
      w.f (x.rightAct g) = x.rightAct g ↔ w.f x = x := by
    constructor
    · intro hEq
      apply rightAct_injective g
      simpa [hMap] using hEq
    · intro hEq
      simpa [hMap, hEq]
  have hComp :
      w.f (x.rightAct g) = (x.rightAct g).complement ↔
        w.f x = x.complement := by
    constructor
    · intro hEq
      apply rightAct_injective g
      simpa [hMap, complement_rightAct] using hEq
    · intro hEq
      simpa [hMap, complement_rightAct, hEq]
  by_cases hx0 : w.f x = BoolSeq.zero
  · have hx0' : w.f (x.rightAct g) = BoolSeq.zero := h0.mpr hx0
    simp [edgePacketName, hx0, hx0']
  · have hx0' : w.f (x.rightAct g) ≠ BoolSeq.zero := by
      exact fun h => hx0 (h0.mp h)
    by_cases hx1 : w.f x = BoolSeq.one
    · have hx1' : w.f (x.rightAct g) = BoolSeq.one := h1.mpr hx1
      simp [edgePacketName, hx0, hx0', hx1, hx1']
    · have hx1' : w.f (x.rightAct g) ≠ BoolSeq.one := by
        exact fun h => hx1 (h1.mp h)
      by_cases hxLoop : w.f x = x
      · have hxLoop' : w.f (x.rightAct g) = x.rightAct g := hLoop.mpr hxLoop
        simpa [edgePacketName, hx0, hx0', hx1, hx1', hxLoop, hxLoop',
          rightAct_eq_zero_iff x g, rightAct_eq_one_iff x g]
      · have hxLoop' : w.f (x.rightAct g) ≠ x.rightAct g := by
          exact fun h => hxLoop (hLoop.mp h)
        by_cases hxComp : w.f x = x.complement
        · have hxComp' :
              w.f (x.rightAct g) = (x.rightAct g).complement := hComp.mpr hxComp
          have hCompSelf :
              x.complement.rightAct g = x.rightAct g ↔ x.complement = x := by
            constructor
            · intro h
              exact rightAct_injective g h
            · intro h
              simpa [h]
          simpa [edgePacketName, hx0, hx0', hx1, hx1', hxLoop, hxLoop', hxComp, hxComp',
            complement_rightAct, rightAct_eq_zero_iff x.complement g,
            rightAct_eq_one_iff x.complement g, hCompSelf]
        · have hxComp' :
              w.f (x.rightAct g) ≠ (x.rightAct g).complement := by
            exact fun h => hxComp (hComp.mp h)
          have hCompSelf :
              x.complement.rightAct g = x.rightAct g ↔ x.complement = x := by
            constructor
            · intro h
              exact rightAct_injective g h
            · intro h
              simpa [h]
          simpa [edgePacketName, hx0, hx0', hx1, hx1', hxLoop, hxLoop', hxComp, hxComp',
            complement_rightAct, rightAct_eq_zero_iff x.complement g,
            rightAct_eq_one_iff x.complement g, hCompSelf]

theorem mem_namedSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    (k : FiveEdgePacketName)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.namedSource k ↔ x.rightAct g ∈ w.namedSource k := by
  constructor
  · intro hx
    exact w.mem_namedSource_of_edgePacketName_eq <|
      (w.edgePacketName_rightAct_eq hg x).trans
        (w.edgePacketName_eq_of_mem_namedSource hx)
  · intro hx
    have hginv : g⁻¹ ∈ G := G.inv_mem hg
    have hEq :
        w.edgePacketName x = w.edgePacketName (x.rightAct g) := by
      simpa [← BoolSeq.rightAct_mul] using
        (w.edgePacketName_rightAct_eq hginv (x.rightAct g))
    exact w.mem_namedSource_of_edgePacketName_eq <|
      hEq.trans (w.edgePacketName_eq_of_mem_namedSource hx)

theorem mem_namedSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    (k : FiveEdgePacketName)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.namedSource k ↔ y ∈ w.namedSource k := by
  rcases hxy with ⟨g, rfl⟩
  exact w.mem_namedSource_rightAct_iff k g.property x

theorem mem_targetZeroSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.targetZeroSource ↔ x.rightAct g ∈ w.targetZeroSource :=
  w.mem_namedSource_rightAct_iff .targetZero hg x

theorem mem_targetOneSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.targetOneSource ↔ x.rightAct g ∈ w.targetOneSource :=
  w.mem_namedSource_rightAct_iff .targetOne hg x

theorem mem_loopSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.loopSource ↔ x.rightAct g ∈ w.loopSource :=
  w.mem_namedSource_rightAct_iff .loop hg x

theorem mem_complementSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.complementSource ↔ x.rightAct g ∈ w.complementSource :=
  w.mem_namedSource_rightAct_iff .complement hg x

theorem mem_goodSource_rightAct_iff
    (w : ExactWitness (n := n) G)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (x : BoolSeq n) :
    x ∈ w.goodSource ↔ x.rightAct g ∈ w.goodSource :=
  w.mem_namedSource_rightAct_iff .good hg x

theorem mem_targetZeroSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.targetZeroSource ↔ y ∈ w.targetZeroSource :=
  w.mem_namedSource_iff_of_sameGOrbit .targetZero hxy

theorem mem_targetOneSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.targetOneSource ↔ y ∈ w.targetOneSource :=
  w.mem_namedSource_iff_of_sameGOrbit .targetOne hxy

theorem mem_loopSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.loopSource ↔ y ∈ w.loopSource :=
  w.mem_namedSource_iff_of_sameGOrbit .loop hxy

theorem mem_complementSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.complementSource ↔ y ∈ w.complementSource :=
  w.mem_namedSource_iff_of_sameGOrbit .complement hxy

theorem mem_goodSource_iff_of_sameGOrbit
    (w : ExactWitness (n := n) G)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y) :
    x ∈ w.goodSource ↔ y ∈ w.goodSource :=
  w.mem_namedSource_iff_of_sameGOrbit .good hxy

/-- The good source carries the honest literal payload of `w.f`. -/
def goodPayload
    (w : ExactWitness (n := n) G) : MarkerCompatiblePayload (n := n) where
  source := w.goodSource
  value := w.f

theorem goodPayload_source
    (w : ExactWitness (n := n) G) :
    w.goodPayload.source = w.goodSource := rfl

theorem goodPayload_value
    (w : ExactWitness (n := n) G) :
    w.goodPayload.value = w.f := rfl

theorem goodPayload_nonzero
    (w : ExactWitness (n := n) G)
    {x : BoolSeq n} (hx : x ∈ w.goodPayload.source) :
    w.goodPayload.value x ≠ BoolSeq.zero :=
  (w.goodSource_iff x).1 hx |>.1

theorem goodPayload_nonone
    (w : ExactWitness (n := n) G)
    {x : BoolSeq n} (hx : x ∈ w.goodPayload.source) :
    w.goodPayload.value x ≠ BoolSeq.one :=
  (w.goodSource_iff x).1 hx |>.2.1

theorem goodPayload_nonloop
    (w : ExactWitness (n := n) G)
    {x : BoolSeq n} (hx : x ∈ w.goodPayload.source) :
    w.goodPayload.value x ≠ x :=
  (w.goodSource_iff x).1 hx |>.2.2.1

theorem goodPayload_noncomplement
    (w : ExactWitness (n := n) G)
    {x : BoolSeq n} (hx : x ∈ w.goodPayload.source) :
    w.goodPayload.value x ≠ x.complement :=
  (w.goodSource_iff x).1 hx |>.2.2.2

/-- The full literal graph of the witness map. -/
def fullLiteralGraph
    (w : ExactWitness (n := n) G) : Set (BoolSeq n × BoolSeq n) :=
  {p | p.2 = w.f p.1}

@[simp] theorem mem_fullLiteralGraph
    (w : ExactWitness (n := n) G) {x y : BoolSeq n} :
    (x, y) ∈ w.fullLiteralGraph ↔ y = w.f x := Iff.rfl

/-- Named literal graph component for one five-packet source class. -/
def namedComponent
    (w : ExactWitness (n := n) G) :
    FiveEdgePacketName → Set (BoolSeq n × BoolSeq n)
  | .targetZero => {p | p.1 ∈ w.targetZeroSource ∧ p.2 = BoolSeq.zero}
  | .targetOne => {p | p.1 ∈ w.targetOneSource ∧ p.2 = BoolSeq.one}
  | .loop => {p | p.1 ∈ w.loopSource ∧ p.2 = p.1}
  | .complement => {p | p.1 ∈ w.complementSource ∧ p.2 = p.1.complement}
  | .good => w.goodPayload.literalGraph

@[simp] theorem mem_namedComponent_targetZero
    (w : ExactWitness (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ w.namedComponent .targetZero ↔
      p.1 ∈ w.targetZeroSource ∧ p.2 = BoolSeq.zero := Iff.rfl

@[simp] theorem mem_namedComponent_targetOne
    (w : ExactWitness (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ w.namedComponent .targetOne ↔
      p.1 ∈ w.targetOneSource ∧ p.2 = BoolSeq.one := Iff.rfl

@[simp] theorem mem_namedComponent_loop
    (w : ExactWitness (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ w.namedComponent .loop ↔
      p.1 ∈ w.loopSource ∧ p.2 = p.1 := Iff.rfl

@[simp] theorem mem_namedComponent_complement
    (w : ExactWitness (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ w.namedComponent .complement ↔
      p.1 ∈ w.complementSource ∧ p.2 = p.1.complement := Iff.rfl

@[simp] theorem mem_namedComponent_good
    (w : ExactWitness (n := n) G) {p : BoolSeq n × BoolSeq n} :
    p ∈ w.namedComponent .good ↔
      p.1 ∈ w.goodSource ∧ p.2 = w.f p.1 := Iff.rfl

theorem namedComponent_pairwiseDisjoint
    (w : ExactWitness (n := n) G) :
    Pairwise (fun k l : FiveEdgePacketName => Disjoint (w.namedComponent k) (w.namedComponent l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro p hpk hpl
  have hk : p.1 ∈ w.namedSource k := by
    cases k <;> cases hpk <;> assumption
  have hl : p.1 ∈ w.namedSource l := by
    cases l <;> cases hpl <;> assumption
  exact (Set.disjoint_left.mp
      (w.namedSource_pairwiseDisjoint (i := k) (j := l) hkl)) hk hl

theorem mem_namedComponent_of_mem_fullLiteralGraph
    (w : ExactWitness (n := n) G)
    {p : BoolSeq n × BoolSeq n}
    (hp : p ∈ w.fullLiteralGraph) :
    p ∈ w.namedComponent (w.edgePacketName p.1) := by
  rcases p with ⟨x, y⟩
  have hy : y = w.f x := hp
  have hx : x ∈ w.namedSource (w.edgePacketName x) := w.mem_namedSource_edgePacketName x
  rcases hName : w.edgePacketName x with _ | _ | _ | _ | _
  · have hx0 : x ∈ w.targetZeroSource := by simpa [namedSource, hName] using hx
    exact ⟨hx0, hy.trans ((w.targetZeroSource_iff x).1 hx0)⟩
  · have hx1 : x ∈ w.targetOneSource := by simpa [namedSource, hName] using hx
    exact ⟨hx1, hy.trans ((w.targetOneSource_iff x).1 hx1).2⟩
  · have hxLoop : x ∈ w.loopSource := by simpa [namedSource, hName] using hx
    exact ⟨hxLoop, hy.trans ((w.loopSource_iff x).1 hxLoop).2.2⟩
  · have hxComp : x ∈ w.complementSource := by simpa [namedSource, hName] using hx
    exact ⟨hxComp, hy.trans ((w.complementSource_iff x).1 hxComp).2.2.2⟩
  · have hxGood : x ∈ w.goodSource := by simpa [namedSource, hName] using hx
    exact ⟨hxGood, hy⟩

theorem namedComponent_subset_fullLiteralGraph
    (w : ExactWitness (n := n) G)
    (k : FiveEdgePacketName) :
    w.namedComponent k ⊆ w.fullLiteralGraph := by
  intro p hp
  cases k
  · calc
      p.2 = BoolSeq.zero := hp.2
      _ = w.f p.1 := ((w.targetZeroSource_iff p.1).1 hp.1).symm
  · calc
      p.2 = BoolSeq.one := hp.2
      _ = w.f p.1 := ((w.targetOneSource_iff p.1).1 hp.1).2.symm
  · calc
      p.2 = p.1 := hp.2
      _ = w.f p.1 := ((w.loopSource_iff p.1).1 hp.1).2.2.symm
  · calc
      p.2 = p.1.complement := hp.2
      _ = w.f p.1 := ((w.complementSource_iff p.1).1 hp.1).2.2.2.symm
  · exact hp.2

theorem fullLiteralGraph_eq_iUnion_namedComponent
    (w : ExactWitness (n := n) G) :
    w.fullLiteralGraph = ⋃ k : FiveEdgePacketName, w.namedComponent k := by
  ext p
  constructor
  · intro hp
    exact Set.mem_iUnion.2 ⟨w.edgePacketName p.1, w.mem_namedComponent_of_mem_fullLiteralGraph hp⟩
  · intro hp
    rcases Set.mem_iUnion.1 hp with ⟨k, hk⟩
    exact w.namedComponent_subset_fullLiteralGraph k hk

def sourceStabilizerIn
    (_w : ExactWitness (n := n) G) (S : Set (BoolSeq n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  outsideStab G ⊓ relationStabilizer S

def targetZeroStabilizerIn
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  w.sourceStabilizerIn w.targetZeroSource

def targetOneStabilizerIn
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  w.sourceStabilizerIn w.targetOneSource

def loopStabilizerIn
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  w.sourceStabilizerIn w.loopSource

def complementStabilizerIn
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  w.sourceStabilizerIn w.complementSource

def goodStabilizerIn
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  graphStabIn (outsideStab G) w.goodPayload.literalGraph

/-- The inside-`outsideStab G` stabilizer attached to one named five-packet
component.  The good packet keeps its literal graph; the other four only need
their ordinary source relation stabilizers inside the same ambient. -/
def namedComponentStabilizerIn
    (w : ExactWitness (n := n) G) :
    FiveEdgePacketName → Subgroup (Equiv.Perm (Fin n))
  | .targetZero => w.targetZeroStabilizerIn
  | .targetOne => w.targetOneStabilizerIn
  | .loop => w.loopStabilizerIn
  | .complement => w.complementStabilizerIn
  | .good => w.goodStabilizerIn

/-- The five named component stabilizers met inside the common ambient
`outsideStab G`. -/
def fivePacketNamedMeet
    (w : ExactWitness (n := n) G) : Subgroup (Equiv.Perm (Fin n)) :=
  ⨅ k : FiveEdgePacketName, w.namedComponentStabilizerIn k

theorem mem_sourceStabilizerIn_iff
    (w : ExactWitness (n := n) G) (S : Set (BoolSeq n))
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.sourceStabilizerIn S ↔
      σ ∈ outsideStab G ∧ σ ∈ relationStabilizer S := Iff.rfl

theorem mem_targetZeroStabilizerIn_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.targetZeroStabilizerIn ↔
      σ ∈ outsideStab G ∧ σ ∈ relationStabilizer w.targetZeroSource := Iff.rfl

theorem mem_targetOneStabilizerIn_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.targetOneStabilizerIn ↔
      σ ∈ outsideStab G ∧ σ ∈ relationStabilizer w.targetOneSource := Iff.rfl

theorem mem_loopStabilizerIn_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.loopStabilizerIn ↔
      σ ∈ outsideStab G ∧ σ ∈ relationStabilizer w.loopSource := Iff.rfl

theorem mem_complementStabilizerIn_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.complementStabilizerIn ↔
      σ ∈ outsideStab G ∧ σ ∈ relationStabilizer w.complementSource := Iff.rfl

theorem mem_goodStabilizerIn_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.goodStabilizerIn ↔
      σ ∈ outsideStab G ∧
        preservesPairwise w.goodPayload.literalGraph σ ∧
        preservesPairwise w.goodPayload.literalGraph σ⁻¹ :=
  graphStabIn_mem_iff (outsideStab G) w.goodPayload.literalGraph σ

theorem mem_fivePacketNamedMeet_iff
    (w : ExactWitness (n := n) G) {σ : Equiv.Perm (Fin n)} :
    σ ∈ w.fivePacketNamedMeet ↔
      ∀ k : FiveEdgePacketName, σ ∈ w.namedComponentStabilizerIn k := by
  simp [fivePacketNamedMeet]

theorem subgroup_le_targetZeroStabilizerIn
    (w : ExactWitness (n := n) G) :
    G ≤ w.targetZeroStabilizerIn := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_⟩
  intro x
  exact w.mem_targetZeroSource_rightAct_iff hσ x

theorem subgroup_le_targetOneStabilizerIn
    (w : ExactWitness (n := n) G) :
    G ≤ w.targetOneStabilizerIn := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_⟩
  intro x
  exact w.mem_targetOneSource_rightAct_iff hσ x

theorem subgroup_le_loopStabilizerIn
    (w : ExactWitness (n := n) G) :
    G ≤ w.loopStabilizerIn := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_⟩
  intro x
  exact w.mem_loopSource_rightAct_iff hσ x

theorem subgroup_le_complementStabilizerIn
    (w : ExactWitness (n := n) G) :
    G ≤ w.complementStabilizerIn := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_⟩
  intro x
  exact w.mem_complementSource_rightAct_iff hσ x

theorem subgroup_le_goodStabilizerIn
    (w : ExactWitness (n := n) G) :
    G ≤ w.goodStabilizerIn := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_, ?_⟩
  · intro p hp
    have hpVal : p.2 = w.f p.1 := by
      simpa [goodPayload] using hp.2
    refine ⟨(w.mem_goodSource_rightAct_iff hσ p.1).1 hp.1, ?_⟩
    calc
      p.2.rightAct σ = (w.f p.1).rightAct σ := by simpa [hpVal]
      _ = w.f (p.1.rightAct σ) := (w.isGMap σ hσ p.1).symm
  · intro p hp
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hpVal : p.2 = w.f p.1 := by
      simpa [goodPayload] using hp.2
    refine ⟨(w.mem_goodSource_rightAct_iff hσinv p.1).1 hp.1, ?_⟩
    calc
      p.2.rightAct σ⁻¹ = (w.f p.1).rightAct σ⁻¹ := by simpa [hpVal]
      _ = w.f (p.1.rightAct σ⁻¹) := (w.isGMap σ⁻¹ hσinv p.1).symm

theorem subgroup_le_namedComponentStabilizerIn
    (w : ExactWitness (n := n) G)
    (k : FiveEdgePacketName) :
    G ≤ w.namedComponentStabilizerIn k := by
  cases k
  · exact w.subgroup_le_targetZeroStabilizerIn
  · exact w.subgroup_le_targetOneStabilizerIn
  · exact w.subgroup_le_loopStabilizerIn
  · exact w.subgroup_le_complementStabilizerIn
  · exact w.subgroup_le_goodStabilizerIn

theorem subgroup_le_fivePacketNamedMeet
    (w : ExactWitness (n := n) G) :
    G ≤ w.fivePacketNamedMeet := by
  intro σ hσ
  rw [w.mem_fivePacketNamedMeet_iff]
  intro k
  exact w.subgroup_le_namedComponentStabilizerIn k hσ

theorem mem_Sym_of_mem_fullLiteralGraphStabilizer
    (w : ExactWitness (n := n) G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (outsideStab G) w.fullLiteralGraph) :
    σ ∈ Sym w.f := by
  intro x
  have hForward := (graphStabIn_mem_iff (outsideStab G) w.fullLiteralGraph σ).1 hσ |>.2.1
  have hMem : (x, w.f x) ∈ w.fullLiteralGraph := rfl
  have hImg := hForward (x, w.f x) hMem
  simpa using hImg.symm

theorem subgroup_le_fullLiteralGraphStabilizer
    (w : ExactWitness (n := n) G) :
    G ≤ graphStabIn (outsideStab G) w.fullLiteralGraph := by
  intro σ hσ
  refine ⟨le_outsideStab G hσ, ?_, ?_⟩
  · intro p hp
    have hpVal : p.2 = w.f p.1 := hp
    calc
      p.2.rightAct σ = (w.f p.1).rightAct σ := by simpa [hpVal]
      _ = w.f (p.1.rightAct σ) := (w.isGMap σ hσ p.1).symm
  · intro p hp
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hpVal : p.2 = w.f p.1 := hp
    calc
      p.2.rightAct σ⁻¹ = (w.f p.1).rightAct σ⁻¹ := by simpa [hpVal]
      _ = w.f (p.1.rightAct σ⁻¹) := (w.isGMap σ⁻¹ hσinv p.1).symm

theorem fullLiteralGraph_stabilizer_eq_G
    (w : ExactWitness (n := n) G) :
    graphStabIn (outsideStab G) w.fullLiteralGraph = G := by
  apply le_antisymm
  · intro σ hσ
    simpa [w.symm_exact] using w.mem_Sym_of_mem_fullLiteralGraphStabilizer hσ
  · exact w.subgroup_le_fullLiteralGraphStabilizer

theorem fivePacketNamedMeet_le_G
    (w : ExactWitness (n := n) G) :
    w.fivePacketNamedMeet ≤ G := by
  intro σ hσ
  have hAll : ∀ k : FiveEdgePacketName, σ ∈ w.namedComponentStabilizerIn k := by
    rw [w.mem_fivePacketNamedMeet_iff] at hσ
    exact hσ
  have hσSym : σ ∈ Sym w.f := by
    intro x
    have hxClass : x ∈ w.namedSource (w.edgePacketName x) := w.mem_namedSource_edgePacketName x
    rcases hName : w.edgePacketName x with _ | _ | _ | _ | _
    · have hZero :
          σ ∈ relationStabilizer w.targetZeroSource :=
        (w.mem_targetZeroStabilizerIn_iff).1 (hAll .targetZero) |>.2
      have hxσ : x.rightAct σ ∈ w.targetZeroSource := (hZero x).1 (by simpa [targetZeroSource, hName] using hxClass)
      have hx0 : w.f x = BoolSeq.zero := (w.targetZeroSource_iff x).1 (by simpa [targetZeroSource, hName] using hxClass)
      have hxσ0 : w.f (x.rightAct σ) = BoolSeq.zero := (w.targetZeroSource_iff (x.rightAct σ)).1 hxσ
      simpa [hx0] using hxσ0
    · have hOne :
          σ ∈ relationStabilizer w.targetOneSource :=
        (w.mem_targetOneStabilizerIn_iff).1 (hAll .targetOne) |>.2
      have hxσ : x.rightAct σ ∈ w.targetOneSource := (hOne x).1 (by simpa [targetOneSource, hName] using hxClass)
      have hx1 : w.f x = BoolSeq.one := (w.targetOneSource_iff x).1 (by simpa [targetOneSource, hName] using hxClass) |>.2
      have hxσ1 : w.f (x.rightAct σ) = BoolSeq.one := (w.targetOneSource_iff (x.rightAct σ)).1 hxσ |>.2
      simpa [hx1] using hxσ1
    · have hLoop :
          σ ∈ relationStabilizer w.loopSource :=
        (w.mem_loopStabilizerIn_iff).1 (hAll .loop) |>.2
      have hxσ : x.rightAct σ ∈ w.loopSource := (hLoop x).1 (by simpa [loopSource, hName] using hxClass)
      have hxLoop : w.f x = x := (w.loopSource_iff x).1 (by simpa [loopSource, hName] using hxClass) |>.2.2
      have hxσLoop : w.f (x.rightAct σ) = x.rightAct σ := (w.loopSource_iff (x.rightAct σ)).1 hxσ |>.2.2
      simpa [hxLoop] using hxσLoop
    · have hComp :
          σ ∈ relationStabilizer w.complementSource :=
        (w.mem_complementStabilizerIn_iff).1 (hAll .complement) |>.2
      have hxσ : x.rightAct σ ∈ w.complementSource := (hComp x).1 (by simpa [complementSource, hName] using hxClass)
      have hxComp : w.f x = x.complement :=
        (w.complementSource_iff x).1 (by simpa [complementSource, hName] using hxClass) |>.2.2.2
      have hxσComp : w.f (x.rightAct σ) = (x.rightAct σ).complement :=
        (w.complementSource_iff (x.rightAct σ)).1 hxσ |>.2.2.2
      simpa [hxComp, complement_rightAct] using hxσComp
    · have hGood :
          σ ∈ w.goodStabilizerIn := hAll .good
      have hForward :=
        (w.mem_goodStabilizerIn_iff).1 hGood |>.2.1
      have hPair : (x, w.f x) ∈ w.goodPayload.literalGraph := by
        exact ⟨by simpa [goodSource, hName] using hxClass, rfl⟩
      exact (hForward (x, w.f x) hPair).2.symm
  simpa [w.symm_exact] using hσSym

theorem fivePacketNamedMeet_eq_G
    (w : ExactWitness (n := n) G) :
    w.fivePacketNamedMeet = G := by
  exact le_antisymm w.fivePacketNamedMeet_le_G w.subgroup_le_fivePacketNamedMeet

theorem fullLiteralGraph_stabilizer_eq_fivePacketNamedMeet
    (w : ExactWitness (n := n) G) :
    graphStabIn (outsideStab G) w.fullLiteralGraph = w.fivePacketNamedMeet := by
  rw [w.fullLiteralGraph_stabilizer_eq_G, w.fivePacketNamedMeet_eq_G]

end ExactWitness

end PermGroupBoolean.Q2fpf
