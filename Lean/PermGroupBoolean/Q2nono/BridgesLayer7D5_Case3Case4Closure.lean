/-
# Q2nono/BridgesLayer7D5_Case3Case4Closure.lean

Round 17c: close the `m = 3` residual-atom case and reduce the `m = 4`
case.

The source-complement operation from round 16b is a fixed-point-free
involution on residual atoms whenever a cut label is present.  Hence the
encoded residual-atom type has even cardinality, and `m = 3` is contradictory.

For `m = 4`, the target-complement operation from round 17b combines with
source-complementing to produce a four-element complement orbit with constant
visible subgroup `K`.  Thus count four is not contradictory in the current
encoding, but it reduces to the `{4}` same-`K` packet.  This file also records
the requested five-way K-multiset split for four arbitrary atoms:
`{4}`, `{3,1}`, `{2,2}`, `{2,1,1}`, `{1,1,1,1}`.

No `sorry`, no new `axiom`, no vacuous semantic closure for `m = 4`.
-/

import PermGroupBoolean.Q2nono.BridgesLayer7D4_Case2Closure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Cycle.Type

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

namespace Q2B2

variable {BA : BoolAction} {LD : LocalData BA}

/-! ### Complement involutions and the `m = 3` contradiction -/

/-- Source-complementing a residual atom twice returns the original atom. -/
theorem ResidualAtom.complX_complX (A : ResidualAtom LD) :
    A.complX.complX = A := by
  apply ResidualAtom.ext_beta
  simp [ResidualAtom.complX]

/-- Target-complementing a residual atom twice returns the original atom. -/
theorem ResidualAtom.complY_complY (A : ResidualAtom LD) :
    A.complY.complY = A := by
  apply ResidualAtom.ext_beta
  simp [ResidualAtom.complY]

/-- A cut label rules out source-complement fixed points. -/
theorem ResidualAtom.complX_ne_self_of_cutsToG
    (A : ResidualAtom LD) {β : HomLabel BA} (hCut : CutsToG LD β) :
    A.complX ≠ A := by
  have hNonempty : Nonempty BA.Ω :=
    nonempty_of_residualAtom_of_cutsToG A hCut
  letI : Nonempty BA.Ω := hNonempty
  exact ResidualAtom.complX_ne_self (BA := BA) (LD := LD) A

/-- Under a cut label, source-complementing gives a fixed-point-free
involution of the residual atom type, so the residual-atom cardinality is
even. -/
theorem two_dvd_card_residualAtom_of_cutsToG
    [Fintype (ResidualAtom LD)] {β : HomLabel BA}
    (hCut : CutsToG LD β) :
    2 ∣ Fintype.card (ResidualAtom LD) := by
  classical
  let f : ResidualAtom LD → ResidualAtom LD := fun A => A.complX
  have hf : Function.Involutive f := by
    intro A
    exact ResidualAtom.complX_complX (BA := BA) (LD := LD) A
  let σ : Equiv.Perm (ResidualAtom LD) := hf.toPerm f
  have hsq : σ ^ 2 = 1 := by
    apply Equiv.ext
    intro A
    change f (f A) = A
    exact hf A
  have hsupport : σ.support = Finset.univ := by
    ext A
    simp [σ, f,
      ResidualAtom.complX_ne_self_of_cutsToG (BA := BA) (LD := LD) A hCut]
  have hdiv := Equiv.Perm.two_dvd_card_support (σ := σ) hsq
  rw [hsupport, Finset.card_univ] at hdiv
  exact hdiv

/-- Cardinality three residual atoms are incompatible with a cut label. -/
theorem not_residualAtomCount_three_and_cutsToG
    (hCount : ResidualAtomCount LD 3) {β : HomLabel BA}
    (hCut : CutsToG LD β) :
    False := by
  rcases hCount with ⟨inst, hcard⟩
  letI : Fintype (ResidualAtom LD) := inst
  have hdiv : 2 ∣ Fintype.card (ResidualAtom LD) :=
    two_dvd_card_residualAtom_of_cutsToG (BA := BA) (LD := LD) hCut
  rw [hcard] at hdiv
  rcases hdiv with ⟨k, hk⟩
  omega

/-! ### Four-element complement orbit facts -/

/-- Complementing both endpoints gives a fourth residual atom distinct from
the original atom in a nonempty Boolean universe. -/
theorem ResidualAtom.complXY_ne_self [Nonempty BA.Ω] (A : ResidualAtom LD) :
    A.complX.complY ≠ A := by
  intro hAtom
  have hβ := congrArg ResidualAtom.β hAtom
  have hX : A.β.Xᶜ = A.β.X := by
    simpa [ResidualAtom.complX, ResidualAtom.complY] using
      congrArg HomLabel.X hβ
  exact bset_compl_ne_self (BA := BA) A.β.X hX

/-- The both-endpoint complement is distinct from the source-complement. -/
theorem ResidualAtom.complXY_ne_complX [Nonempty BA.Ω]
    (A : ResidualAtom LD) :
    A.complX.complY ≠ A.complX := by
  exact ResidualAtom.complY_ne_self (BA := BA) (LD := LD) A.complX

/-- The both-endpoint complement is distinct from the target-complement. -/
theorem ResidualAtom.complXY_ne_complY [Nonempty BA.Ω]
    (A : ResidualAtom LD) :
    A.complX.complY ≠ A.complY := by
  intro hAtom
  have hβ := congrArg ResidualAtom.β hAtom
  have hX : A.β.Xᶜ = A.β.X := by
    simpa [ResidualAtom.complX, ResidualAtom.complY] using
      congrArg HomLabel.X hβ
  exact bset_compl_ne_self (BA := BA) A.β.X hX

end Q2B2

/-! ### Four residual atoms and K-pattern bookkeeping -/

/-- Four residual atoms are pairwise distinct. -/
def ResidualAtomQuadDistinct {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₁ ≠ A₄ ∧
    A₂ ≠ A₃ ∧ A₂ ≠ A₄ ∧ A₃ ≠ A₄

/-- Four residual atoms exhaust the residual-atom type. -/
def ResidualAtomQuadExhaustive {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  ∀ A : Q2B2.ResidualAtom LD,
    A = A₁ ∨ A = A₂ ∨ A = A₃ ∨ A = A₄

/-- If the encoded residual-atom count is four, then there are exactly four
residual atoms. -/
theorem residualAtomCount_four_exists_quad
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 4) :
    ∃ A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD,
      ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ ∧
      ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ := by
  classical
  rcases hCount with ⟨inst, hcard⟩
  letI : Fintype (Q2B2.ResidualAtom LD) := inst
  let e : Q2B2.ResidualAtom LD ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm 0, e.symm 1, e.symm 2, e.symm 3, ?_, ?_⟩
  · dsimp [ResidualAtomQuadDistinct]
    constructor
    · intro hEq
      exact (by decide : (0 : Fin 4) ≠ 1) (e.symm.injective hEq)
    constructor
    · intro hEq
      exact (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective hEq)
    constructor
    · intro hEq
      exact (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective hEq)
    constructor
    · intro hEq
      exact (by decide : (1 : Fin 4) ≠ 2) (e.symm.injective hEq)
    constructor
    · intro hEq
      exact (by decide : (1 : Fin 4) ≠ 3) (e.symm.injective hEq)
    · intro hEq
      exact (by decide : (2 : Fin 4) ≠ 3) (e.symm.injective hEq)
  · dsimp [ResidualAtomQuadExhaustive]
    intro A
    have hval :
        (e A).val = 0 ∨ (e A).val = 1 ∨
          (e A).val = 2 ∨ (e A).val = 3 := by
      have hlt : (e A).val < 4 := (e A).isLt
      omega
    rcases hval with h0 | h1 | h2 | h3
    · left
      have hIdx : e A = (0 : Fin 4) := Fin.ext h0
      exact e.injective (by simpa using hIdx)
    · right; left
      have hIdx : e A = (1 : Fin 4) := Fin.ext h1
      exact e.injective (by simpa using hIdx)
    · right; right; left
      have hIdx : e A = (2 : Fin 4) := Fin.ext h2
      exact e.injective (by simpa using hIdx)
    · right; right; right
      have hIdx : e A = (3 : Fin 4) := Fin.ext h3
      exact e.injective (by simpa using hIdx)

/-- K-pattern `{4}`: all four visible residual subgroups are equal. -/
def ResidualAtomQuadKAllSame {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  A₁.K = A₂.K ∧ A₁.K = A₃.K ∧ A₁.K = A₄.K

/-- K-pattern `{3,1}`: exactly three of the visible residual subgroups agree. -/
def ResidualAtomQuadKThreeOne {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  (A₁.K = A₂.K ∧ A₁.K = A₃.K ∧ A₁.K ≠ A₄.K) ∨
  (A₁.K = A₂.K ∧ A₁.K = A₄.K ∧ A₁.K ≠ A₃.K) ∨
  (A₁.K = A₃.K ∧ A₁.K = A₄.K ∧ A₁.K ≠ A₂.K) ∨
  (A₂.K = A₃.K ∧ A₂.K = A₄.K ∧ A₂.K ≠ A₁.K)

/-- K-pattern `{2,2}`: the four atoms split into two equal-`K` pairs. -/
def ResidualAtomQuadKTwoTwo {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  (A₁.K = A₂.K ∧ A₃.K = A₄.K ∧ A₁.K ≠ A₃.K) ∨
  (A₁.K = A₃.K ∧ A₂.K = A₄.K ∧ A₁.K ≠ A₂.K) ∨
  (A₁.K = A₄.K ∧ A₂.K = A₃.K ∧ A₁.K ≠ A₂.K)

/-- K-pattern `{2,1,1}`: exactly one equal-`K` pair and two singleton
`K`-values. -/
def ResidualAtomQuadKTwoOneOne {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  (A₁.K = A₂.K ∧ A₁.K ≠ A₃.K ∧ A₁.K ≠ A₄.K ∧ A₃.K ≠ A₄.K) ∨
  (A₁.K = A₃.K ∧ A₁.K ≠ A₂.K ∧ A₁.K ≠ A₄.K ∧ A₂.K ≠ A₄.K) ∨
  (A₁.K = A₄.K ∧ A₁.K ≠ A₂.K ∧ A₁.K ≠ A₃.K ∧ A₂.K ≠ A₃.K) ∨
  (A₂.K = A₃.K ∧ A₂.K ≠ A₁.K ∧ A₂.K ≠ A₄.K ∧ A₁.K ≠ A₄.K) ∨
  (A₂.K = A₄.K ∧ A₂.K ≠ A₁.K ∧ A₂.K ≠ A₃.K ∧ A₁.K ≠ A₃.K) ∨
  (A₃.K = A₄.K ∧ A₃.K ≠ A₁.K ∧ A₃.K ≠ A₂.K ∧ A₁.K ≠ A₂.K)

/-- K-pattern `{1,1,1,1}`: all visible residual subgroups are distinct. -/
def ResidualAtomQuadKAllDistinct {BA : Q2B2.BoolAction}
    {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) : Prop :=
  A₁.K ≠ A₂.K ∧ A₁.K ≠ A₃.K ∧ A₁.K ≠ A₄.K ∧
    A₂.K ≠ A₃.K ∧ A₂.K ≠ A₄.K ∧ A₃.K ≠ A₄.K

/-- Any four residual atoms fall into exactly one of the five requested
K-multiset shapes at the propositional case-split level. -/
theorem residualAtom_quad_KPattern_exhaustive
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) :
    ResidualAtomQuadKAllSame A₁ A₂ A₃ A₄ ∨
      ResidualAtomQuadKThreeOne A₁ A₂ A₃ A₄ ∨
      ResidualAtomQuadKTwoTwo A₁ A₂ A₃ A₄ ∨
      ResidualAtomQuadKTwoOneOne A₁ A₂ A₃ A₄ ∨
      ResidualAtomQuadKAllDistinct A₁ A₂ A₃ A₄ := by
  classical
  unfold ResidualAtomQuadKAllSame ResidualAtomQuadKThreeOne
    ResidualAtomQuadKTwoTwo ResidualAtomQuadKTwoOneOne
    ResidualAtomQuadKAllDistinct
  by_cases h12 : A₁.K = A₂.K <;>
    by_cases h13 : A₁.K = A₃.K <;>
    by_cases h14 : A₁.K = A₄.K <;>
    by_cases h23 : A₂.K = A₃.K <;>
    by_cases h24 : A₂.K = A₄.K <;>
    by_cases h34 : A₃.K = A₄.K <;>
    aesop

/-! ### The complement orbit in the count-four case -/

/-- The four complement variants of an atom are pairwise distinct in a
nonempty Boolean universe. -/
theorem residualAtom_complementOrbit_quadDistinct
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    [Nonempty BA.Ω] (A : Q2B2.ResidualAtom LD) :
    ResidualAtomQuadDistinct A A.complX A.complY A.complX.complY := by
  dsimp [ResidualAtomQuadDistinct]
  constructor
  · intro h
    exact Q2B2.ResidualAtom.complX_ne_self (BA := BA) (LD := LD) A h.symm
  constructor
  · intro h
    exact Q2B2.ResidualAtom.complY_ne_self (BA := BA) (LD := LD) A h.symm
  constructor
  · intro h
    exact Q2B2.ResidualAtom.complXY_ne_self (BA := BA) (LD := LD) A h.symm
  constructor
  · intro h
    exact Q2B2.ResidualAtom.complY_ne_complX (BA := BA) (LD := LD) A h.symm
  constructor
  · intro h
    exact Q2B2.ResidualAtom.complXY_ne_complX (BA := BA) (LD := LD) A h.symm
  · intro h
    exact Q2B2.ResidualAtom.complXY_ne_complY (BA := BA) (LD := LD) A h.symm

/-- In the count-four case, the complement orbit of any residual atom
exhausts the residual-atom type. -/
theorem residualAtomCount_four_complementOrbit_exhaustive
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (hCount : ResidualAtomCount LD 4) (A : Q2B2.ResidualAtom LD)
    {β : Q2B2.HomLabel BA} (hCut : Q2B2.CutsToG LD β) :
    ResidualAtomQuadExhaustive A A.complX A.complY A.complX.complY := by
  classical
  rcases hCount with ⟨inst, hcard⟩
  letI : Fintype (Q2B2.ResidualAtom LD) := inst
  have hNonempty : Nonempty BA.Ω :=
    Q2B2.nonempty_of_residualAtom_of_cutsToG A hCut
  letI : Nonempty BA.Ω := hNonempty
  let s : Finset (Q2B2.ResidualAtom LD) :=
    {A, A.complX, A.complY, A.complX.complY}
  have hCnot :
      A.complY ∉ ({A.complX.complY} :
        Finset (Q2B2.ResidualAtom LD)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact Q2B2.ResidualAtom.complXY_ne_complY
      (BA := BA) (LD := LD) A h.symm
  have hBnot :
      A.complX ∉ ({A.complY, A.complX.complY} :
        Finset (Q2B2.ResidualAtom LD)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      exact Q2B2.ResidualAtom.complY_ne_complX
        (BA := BA) (LD := LD) A h.symm
    · intro h
      exact Q2B2.ResidualAtom.complXY_ne_complX
        (BA := BA) (LD := LD) A h.symm
  have hAnot :
      A ∉ ({A.complX, A.complY, A.complX.complY} :
        Finset (Q2B2.ResidualAtom LD)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      exact Q2B2.ResidualAtom.complX_ne_self
        (BA := BA) (LD := LD) A h.symm
    · constructor
      · intro h
        exact Q2B2.ResidualAtom.complY_ne_self
          (BA := BA) (LD := LD) A h.symm
      · intro h
        exact Q2B2.ResidualAtom.complXY_ne_self
          (BA := BA) (LD := LD) A h.symm
  have hs_card : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem hAnot,
      Finset.card_insert_of_notMem hBnot,
      Finset.card_insert_of_notMem hCnot,
      Finset.card_singleton]
  have hs_univ : s = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x _hx
      exact Finset.mem_univ x
    · rw [hs_card, Finset.card_univ, hcard]
  dsimp [ResidualAtomQuadExhaustive]
  intro B
  have hB : B ∈ s := by
    rw [hs_univ]
    simp
  simpa [s] using hB

/-- The four complement variants of one atom all have the same visible
residual subgroup. -/
theorem residualAtom_complementOrbit_KAllSame
    {BA : Q2B2.BoolAction} {LD : Q2B2.LocalData BA}
    (A : Q2B2.ResidualAtom LD) :
    ResidualAtomQuadKAllSame A A.complX A.complY A.complX.complY := by
  simp [ResidualAtomQuadKAllSame, Q2B2.ResidualAtom.complX,
    Q2B2.ResidualAtom.complY]

/-! ### Case-3 closure and case-4 reductions -/

/-- The `m = 3` atom-count semantic case is vacuous under the current Q2B2
encoding: odd residual count cannot coexist with a cut label. -/
theorem reserveMarkerSemanticsCase3Packet_closed :
    ReserveMarkerSemanticsCase3Packet := by
  intro _n _ G _hG_nontrivial _hRep BA LD β hCount _hAdm hCut
  exact False.elim
    (Q2B2.not_residualAtomCount_three_and_cutsToG
      (BA := BA) (LD := LD) hCount hCut)

/-- The exact four-atom paper-side bridge needed to close case 4. -/
structure ReserveMarkerSemanticsCase4QuadAtomPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- A four-atom semantic bridge closes the original `m = 4` case. -/
theorem reserveMarkerSemanticsCase4Packet_of_quadAtomPacket
    (h : ReserveMarkerSemanticsCase4QuadAtomPacket) :
    ReserveMarkerSemanticsCase4Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  rcases residualAtomCount_four_exists_quad (LD := LD) hCount with
    ⟨A₁, A₂, A₃, A₄, hdistinct, hexhaustive⟩
  exact h.construct G hG_nontrivial hRep BA LD β
    A₁ A₂ A₃ A₄ hdistinct hexhaustive hAdm hCut

/-- Case-4 constructor packet for the `{4}` same-`K` subcase. -/
structure ReserveMarkerSemanticsCase4AllSameKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        ResidualAtomQuadKAllSame A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Case-4 constructor packet for the `{3,1}` K-subcase. -/
structure ReserveMarkerSemanticsCase4ThreeOneKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        ResidualAtomQuadKThreeOne A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Case-4 constructor packet for the `{2,2}` K-subcase. -/
structure ReserveMarkerSemanticsCase4TwoTwoKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        ResidualAtomQuadKTwoTwo A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Case-4 constructor packet for the `{2,1,1}` K-subcase. -/
structure ReserveMarkerSemanticsCase4TwoOneOneKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        ResidualAtomQuadKTwoOneOne A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Case-4 constructor packet for the `{1,1,1,1}` all-distinct K-subcase. -/
structure ReserveMarkerSemanticsCase4AllDistinctKPacket : Prop where
  construct :
    ∀ {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))),
      G ≠ ⊥ → Representable G →
      ∀ (BA : Q2B2.BoolAction.{0}) (LD : Q2B2.LocalData BA)
        (β : Q2B2.HomLabel BA),
        (A₁ A₂ A₃ A₄ : Q2B2.ResidualAtom LD) →
        ResidualAtomQuadDistinct A₁ A₂ A₃ A₄ →
        ResidualAtomQuadExhaustive A₁ A₂ A₃ A₄ →
        ResidualAtomQuadKAllDistinct A₁ A₂ A₃ A₄ →
        Q2B2.Admissible LD β → Q2B2.CutsToG LD β →
        ∃ S : ReserveMarkerSemantics G LD β,
          ReserveMarkerSemanticsNoNoMove S

/-- Bundled five-way K-subcase packet for the `m = 4` case. -/
structure ReserveMarkerSemanticsCase4KSubcasePacket : Prop where
  allSame : ReserveMarkerSemanticsCase4AllSameKPacket
  threeOne : ReserveMarkerSemanticsCase4ThreeOneKPacket
  twoTwo : ReserveMarkerSemanticsCase4TwoTwoKPacket
  twoOneOne : ReserveMarkerSemanticsCase4TwoOneOneKPacket
  allDistinct : ReserveMarkerSemanticsCase4AllDistinctKPacket

/-- The five K-subcase packets compose to the four-atom constructor packet. -/
theorem reserveMarkerSemanticsCase4QuadAtomPacket_of_KSubcasePacket
    (h : ReserveMarkerSemanticsCase4KSubcasePacket) :
    ReserveMarkerSemanticsCase4QuadAtomPacket := by
  refine ⟨?_⟩
  intro n _ G hG_nontrivial hRep BA LD β
    A₁ A₂ A₃ A₄ hdistinct hexhaustive hAdm hCut
  rcases residualAtom_quad_KPattern_exhaustive A₁ A₂ A₃ A₄ with
    hAllSame | hThreeOne | hTwoTwo | hTwoOneOne | hAllDistinct
  · exact h.allSame.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ A₃ A₄ hdistinct hexhaustive hAllSame hAdm hCut
  · exact h.threeOne.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ A₃ A₄ hdistinct hexhaustive hThreeOne hAdm hCut
  · exact h.twoTwo.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ A₃ A₄ hdistinct hexhaustive hTwoTwo hAdm hCut
  · exact h.twoOneOne.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ A₃ A₄ hdistinct hexhaustive hTwoOneOne hAdm hCut
  · exact h.allDistinct.construct G hG_nontrivial hRep BA LD β
      A₁ A₂ A₃ A₄ hdistinct hexhaustive hAllDistinct hAdm hCut

/-- The bundled five-way K-subcase packet closes the original `m = 4`
atom-count case. -/
theorem reserveMarkerSemanticsCase4Packet_of_KSubcasePacket
    (h : ReserveMarkerSemanticsCase4KSubcasePacket) :
    ReserveMarkerSemanticsCase4Packet :=
  reserveMarkerSemanticsCase4Packet_of_quadAtomPacket
    (reserveMarkerSemanticsCase4QuadAtomPacket_of_KSubcasePacket h)

/-- In the current Q2B2 encoding, count four plus a cut forces the four atoms
to be the same-`K` complement orbit of any one atom.  Therefore only the
`{4}` subcase packet is needed to close the original case-4 packet. -/
theorem reserveMarkerSemanticsCase4Packet_of_allSameKPacket
    (h : ReserveMarkerSemanticsCase4AllSameKPacket) :
    ReserveMarkerSemanticsCase4Packet := by
  intro n _ G hG_nontrivial hRep BA LD β hCount hAdm hCut
  rcases residualAtomCount_four_exists_quad (LD := LD) hCount with
    ⟨A, _A₂, _A₃, _A₄, _hdistinct, _hexhaustive⟩
  have hNonempty : Nonempty BA.Ω :=
    Q2B2.nonempty_of_residualAtom_of_cutsToG A hCut
  letI : Nonempty BA.Ω := hNonempty
  exact h.construct G hG_nontrivial hRep BA LD β
    A A.complX A.complY A.complX.complY
    (residualAtom_complementOrbit_quadDistinct (BA := BA) (LD := LD) A)
    (residualAtomCount_four_complementOrbit_exhaustive
      (BA := BA) (LD := LD) hCount A hCut)
    (residualAtom_complementOrbit_KAllSame (BA := BA) (LD := LD) A)
    hAdm hCut

#print axioms Q2B2.two_dvd_card_residualAtom_of_cutsToG
#print axioms Q2B2.not_residualAtomCount_three_and_cutsToG
#print axioms reserveMarkerSemanticsCase3Packet_closed
#print axioms residualAtomCount_four_exists_quad
#print axioms residualAtom_quad_KPattern_exhaustive
#print axioms reserveMarkerSemanticsCase4Packet_of_KSubcasePacket
#print axioms reserveMarkerSemanticsCase4Packet_of_allSameKPacket

end PermGroupBoolean.Q2nono
