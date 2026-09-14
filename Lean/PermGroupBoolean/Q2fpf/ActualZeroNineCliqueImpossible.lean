import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.VariableZeroPatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

section ActualClique

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Honest three-valued palette for the actual `(0,9)` combinatorics. -/
inductive ActualPalette where
  | shore0
  | shore1
  | omega
  deriving DecidableEq, Fintype, Repr

def actualPaletteEquivFin3 : ActualPalette ≃ Fin 3 where
  toFun
    | .shore0 => 0
    | .shore1 => 1
    | .omega => 2
  invFun
    | ⟨0, _⟩ => .shore0
    | ⟨1, _⟩ => .shore1
    | ⟨2, _⟩ => .omega
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

@[simp] theorem card_actualPalette :
    Fintype.card ActualPalette = 3 := by
  simpa using (Fintype.card_congr actualPaletteEquivFin3)

/-- Two-element coding of the binary shore box. -/
inductive ShoreBit where
  | shore0
  | shore1
  deriving DecidableEq, Fintype, Repr

/-- The non-`omega` palette values. -/
abbrev ShoreValue := { p : ActualPalette // p ≠ ActualPalette.omega }

/-- A full three-valued chart on the chosen coordinate type. -/
abbrev ActualChart (α : Type*) := α → ActualPalette

/-- A chart valued in the binary shore box. -/
abbrev ShoreChart (α : Type*) := α → ShoreValue

def shoreBitEquivShoreValue : ShoreBit ≃ ShoreValue where
  toFun
    | .shore0 => ⟨.shore0, by decide⟩
    | .shore1 => ⟨.shore1, by decide⟩
  invFun x :=
    match h : x.1 with
    | .shore0 => .shore0
    | .shore1 => .shore1
    | .omega => False.elim (x.2 h)
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    cases x with
    | mk p hp =>
        cases p with
        | shore0 => rfl
        | shore1 => rfl
        | omega => exact (hp rfl).elim

@[simp] theorem card_shoreValue :
    Fintype.card ShoreValue = 2 := by
  exact Fintype.card_congr shoreBitEquivShoreValue

/-- The all-`omega` chart. -/
def omegaChart : ActualChart α := fun _ => .omega

/-- The finite binary shore box inside the three-valued chart space. -/
def binaryShoreBox : Set (ActualChart α) :=
  { c | ∀ x, c x ≠ ActualPalette.omega }

noncomputable instance binaryShoreBoxFintype :
    Fintype { c : ActualChart α // c ∈ binaryShoreBox } := by
  classical
  infer_instance

def shoreChartToActual (s : ShoreChart α) : ActualChart α :=
  fun x => (s x).1

def actualToShoreChart (c : ActualChart α) (hc : c ∈ binaryShoreBox) : ShoreChart α :=
  fun x => ⟨c x, hc x⟩

@[simp] theorem actualToShoreChart_val
    (c : ActualChart α) (hc : c ∈ binaryShoreBox) (x : α) :
    (actualToShoreChart c hc x).1 = c x := rfl

@[simp] theorem shoreChartToActual_mem_binaryShoreBox
    (s : ShoreChart α) :
    shoreChartToActual s ∈ binaryShoreBox := by
  intro x
  exact (s x).2

def shoreChartEquivBinaryShoreBox :
    ShoreChart α ≃ { c : ActualChart α // c ∈ binaryShoreBox } where
  toFun s := ⟨shoreChartToActual s, shoreChartToActual_mem_binaryShoreBox s⟩
  invFun c := actualToShoreChart c.1 c.2
  left_inv s := by
    funext x
    exact Subtype.ext rfl
  right_inv c := by
    ext x
    rfl

/-- Actual atom data: one pinned root, two distinct endpoint coordinates, and a
shore bijection extended to the palette by fixing `omega`.

This module is only an honest *consumer* of such data; it does **not** assert
that arbitrary owners or overgroups automatically produce an actual atom. -/
structure ActualAtom (α : Type*) where
  root : α
  left : α
  right : α
  endpoints_distinct : left ≠ right
  shoreMatch : ShoreValue ≃ ShoreValue
  pinned : ActualPalette

namespace ActualAtom

variable (a : ActualAtom α)


def matchPalette : ActualPalette → ActualPalette
  | .shore0 => (a.shoreMatch ⟨.shore0, by decide⟩).1
  | .shore1 => (a.shoreMatch ⟨.shore1, by decide⟩).1
  | .omega => .omega

@[simp] theorem matchPalette_omega :
    a.matchPalette .omega = .omega := rfl

@[simp] theorem matchPalette_shore (s : ShoreValue) :
    a.matchPalette s.1 = (a.shoreMatch s).1 := by
  cases s with
  | mk p hp =>
      cases p with
      | shore0 => rfl
      | shore1 => rfl
      | omega => exact (hp rfl).elim

def shorePinned : Prop :=
  a.pinned ≠ .omega

def pinnedShore (hp : a.shorePinned) : ShoreValue :=
  ⟨a.pinned, hp⟩

@[simp] theorem pinnedShore_val (hp : a.shorePinned) :
    (a.pinnedShore hp).1 = a.pinned := rfl

def container : Set (ActualChart α) :=
  { c | c a.root = a.pinned ∧ c a.right = a.matchPalette (c a.left) }

noncomputable instance containerInterBinaryShoreBoxFintype :
    Fintype { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox } := by
  classical
  infer_instance

@[simp] theorem mem_container_iff (c : ActualChart α) :
    c ∈ a.container ↔
      c a.root = a.pinned ∧ c a.right = a.matchPalette (c a.left) :=
  Iff.rfl

theorem omegaChart_mem_container_of_pinned_omega
    (hp : a.pinned = .omega) :
    omegaChart ∈ a.container := by
  refine ⟨by simp [omegaChart, hp], ?_⟩
  simp [omegaChart, matchPalette]

def dependentCoord : α :=
  if h : a.root = a.right then a.left else a.right

theorem dependentCoord_ne_root :
    a.dependentCoord ≠ a.root := by
  by_cases h : a.root = a.right
  · simpa [dependentCoord, h] using a.endpoints_distinct
  · intro hdep
    exact h (by simpa [dependentCoord, h] using hdep.symm)

theorem dependentCoord_eq_left_of_root_eq_right
    (h : a.root = a.right) :
    a.dependentCoord = a.left := by
  simp [dependentCoord, h]

theorem dependentCoord_eq_right_of_root_ne_right
    (h : a.root ≠ a.right) :
    a.dependentCoord = a.right := by
  simp [dependentCoord, h]

abbrev FreeCoord := { x : α // x ≠ a.root ∧ x ≠ a.dependentCoord }

abbrev FreeChart := a.FreeCoord → ShoreValue

def restrictFreeChart (s : ShoreChart α) : a.FreeChart :=
  fun x => s x.1

def leftValueWhenRightDependent
    (hp : a.shorePinned)
    (hrr : a.root ≠ a.right)
    (g : a.FreeChart) : ShoreValue :=
  if hleft : a.left = a.root then
    a.pinnedShore hp
  else
    g ⟨a.left, hleft, by
      simpa [dependentCoord, hrr] using a.endpoints_distinct⟩

def forcedDependentShore
    (hp : a.shorePinned)
    (g : a.FreeChart) : ShoreValue :=
  if hrr : a.root = a.right then
    a.shoreMatch.symm (a.pinnedShore hp)
  else
    a.shoreMatch (a.leftValueWhenRightDependent hp hrr g)

def fillFreeChart
    (hp : a.shorePinned)
    (g : a.FreeChart) : ShoreChart α :=
  fun x =>
    if hxroot : x = a.root then
      a.pinnedShore hp
    else if hxdep : x = a.dependentCoord then
      a.forcedDependentShore hp g
    else
      g ⟨x, hxroot, hxdep⟩

@[simp] theorem fillFreeChart_root
    (hp : a.shorePinned)
    (g : a.FreeChart) :
    a.fillFreeChart hp g a.root = a.pinnedShore hp := by
  simp [fillFreeChart]

@[simp] theorem fillFreeChart_dependent
    (hp : a.shorePinned)
    (g : a.FreeChart) :
    a.fillFreeChart hp g a.dependentCoord = a.forcedDependentShore hp g := by
  have hneq := a.dependentCoord_ne_root
  simp [fillFreeChart, hneq]

@[simp] theorem fillFreeChart_free
    (hp : a.shorePinned)
    (g : a.FreeChart)
    (x : a.FreeCoord) :
    a.fillFreeChart hp g x.1 = g x := by
  simp [fillFreeChart, x.2.1, x.2.2]

def shoreSatisfies
    (hp : a.shorePinned)
    (s : ShoreChart α) : Prop :=
  s a.root = a.pinnedShore hp ∧
    s a.right = a.shoreMatch (s a.left)

theorem fillFreeChart_leftValue
    (hp : a.shorePinned)
    (hrr : a.root ≠ a.right)
    (g : a.FreeChart) :
    a.fillFreeChart hp g a.left = a.leftValueWhenRightDependent hp hrr g := by
  by_cases hleft : a.left = a.root
  · simp [fillFreeChart, leftValueWhenRightDependent, hrr, hleft]
  · have hleftDep : a.left ≠ a.dependentCoord := by
      simpa [dependentCoord, hrr] using a.endpoints_distinct
    simp [fillFreeChart, leftValueWhenRightDependent, hrr, hleft, hleftDep]

theorem fillFreeChart_shoreSatisfies
    (hp : a.shorePinned)
    (g : a.FreeChart) :
    a.shoreSatisfies hp (a.fillFreeChart hp g) := by
  refine ⟨a.fillFreeChart_root hp g, ?_⟩
  by_cases hrr : a.root = a.right
  · have hleft : a.dependentCoord = a.left :=
      a.dependentCoord_eq_left_of_root_eq_right hrr
    calc
      a.fillFreeChart hp g a.right = a.fillFreeChart hp g a.root := by simpa [hrr]
      _ = a.pinnedShore hp := a.fillFreeChart_root hp g
      _ = a.shoreMatch (a.shoreMatch.symm (a.pinnedShore hp)) := by simp
      _ = a.shoreMatch (a.forcedDependentShore hp g) := by
            simp [forcedDependentShore, hrr]
      _ = a.shoreMatch (a.fillFreeChart hp g a.left) := by
            rw [← hleft, a.fillFreeChart_dependent hp g]
  · calc
      a.fillFreeChart hp g a.right = a.forcedDependentShore hp g := by
            simpa [dependentCoord, hrr] using a.fillFreeChart_dependent hp g
      _ = a.shoreMatch (a.leftValueWhenRightDependent hp hrr g) := by
            simp [forcedDependentShore, hrr]
      _ = a.shoreMatch (a.fillFreeChart hp g a.left) := by
            rw [a.fillFreeChart_leftValue hp hrr g]

theorem forcedDependentShore_eq_of_shoreSatisfies
    (hp : a.shorePinned)
    {s : ShoreChart α}
    (hs : a.shoreSatisfies hp s) :
    a.forcedDependentShore hp (a.restrictFreeChart s) = s a.dependentCoord := by
  rcases hs with ⟨hroot, hright⟩
  by_cases hrr : a.root = a.right
  · have hEq :
        a.pinnedShore hp = a.shoreMatch (s a.left) := by
      calc
        a.pinnedShore hp = s a.root := hroot.symm
        _ = s a.right := by simpa [hrr]
        _ = a.shoreMatch (s a.left) := hright
    have hEq' := congrArg a.shoreMatch.symm hEq
    calc
      a.forcedDependentShore hp (a.restrictFreeChart s)
          = a.shoreMatch.symm (a.pinnedShore hp) := by simp [forcedDependentShore, hrr]
      _ = s a.left := by simpa using hEq'
      _ = s a.dependentCoord := by simpa [dependentCoord, hrr]
  · have hleftValue :
        a.leftValueWhenRightDependent hp hrr (a.restrictFreeChart s) = s a.left := by
      by_cases hleft : a.left = a.root
      · simp [leftValueWhenRightDependent, hrr, hleft, hroot]
      · simp [leftValueWhenRightDependent, hrr, hleft, restrictFreeChart]
    calc
      a.forcedDependentShore hp (a.restrictFreeChart s)
          = a.shoreMatch (a.leftValueWhenRightDependent hp hrr (a.restrictFreeChart s)) := by
              simp [forcedDependentShore, hrr]
      _ = a.shoreMatch (s a.left) := by rw [hleftValue]
      _ = s a.right := hright.symm
      _ = s a.dependentCoord := by simp [dependentCoord, hrr]

def splitShoreChart :
    ShoreChart α ≃ ShoreValue × ShoreValue × a.FreeChart where
  toFun s := (s a.root, s a.dependentCoord, a.restrictFreeChart s)
  invFun t x :=
    if hxroot : x = a.root then
      t.1
    else if hxdep : x = a.dependentCoord then
      t.2.1
    else
      t.2.2 ⟨x, hxroot, hxdep⟩
  left_inv s := by
    funext x
    by_cases hxroot : x = a.root
    · simp [hxroot]
    · by_cases hxdep : x = a.dependentCoord
      · have hne := a.dependentCoord_ne_root
        simp [hxroot, hxdep, hne]
      · simp [hxroot, hxdep, restrictFreeChart]
  right_inv t := by
    rcases t with ⟨vroot, vdep, g⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp [a.dependentCoord_ne_root]
      · funext x
        simp [restrictFreeChart, x.2.1, x.2.2]

def shoreSatisfiesEquivFree
    (hp : a.shorePinned) :
    { s : ShoreChart α // a.shoreSatisfies hp s } ≃ a.FreeChart where
  toFun s := a.restrictFreeChart s.1
  invFun g := ⟨a.fillFreeChart hp g, a.fillFreeChart_shoreSatisfies hp g⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    by_cases hxroot : x = a.root
    · simp [fillFreeChart, hxroot, s.2.1]
    · by_cases hxdep : x = a.dependentCoord
      · have hdep := a.forcedDependentShore_eq_of_shoreSatisfies hp s.2
        simp [fillFreeChart, hxroot, hxdep, hdep, a.dependentCoord_ne_root]
      · simp [fillFreeChart, hxroot, hxdep, restrictFreeChart]
  right_inv g := by
    funext x
    simp [restrictFreeChart, fillFreeChart, x.2.1, x.2.2]

theorem shoreSatisfies_iff_mem_container
    (hp : a.shorePinned)
    (s : ShoreChart α) :
    a.shoreSatisfies hp s ↔
      shoreChartToActual s ∈ a.container := by
  constructor
  · rintro ⟨hroot, hright⟩
    refine ⟨congrArg Subtype.val hroot, ?_⟩
    simpa [shoreChartToActual, matchPalette_shore] using congrArg Subtype.val hright
  · rintro ⟨hroot, hright⟩
    refine ⟨Subtype.ext hroot, ?_⟩
    apply Subtype.ext
    simpa [shoreChartToActual, matchPalette_shore] using hright

noncomputable def shoreSliceFinset
    (a : ActualAtom α) :
    Finset (ShoreChart α) := by
  classical
  exact Finset.univ.filter fun s => shoreChartToActual s ∈ a.container

theorem shoreSliceFinset_card
    (a : ActualAtom α)
    (hp : a.shorePinned) :
    4 * (shoreSliceFinset a).card = Fintype.card (ShoreChart α) := by
  classical
  have hCard :
      (shoreSliceFinset a).card =
        Fintype.card { s : ShoreChart α // shoreChartToActual s ∈ a.container } := by
    symm
    exact
      Fintype.card_of_subtype
        (shoreSliceFinset a)
        (fun s => by simp [shoreSliceFinset])
  let hEquiv :
      { s : ShoreChart α // shoreChartToActual s ∈ a.container } ≃
        { s : ShoreChart α // a.shoreSatisfies hp s } :=
    { toFun := fun s => ⟨s.1, (a.shoreSatisfies_iff_mem_container hp s.1).2 s.2⟩
      invFun := fun s => ⟨s.1, (a.shoreSatisfies_iff_mem_container hp s.1).1 s.2⟩
      left_inv := by intro s; cases s; rfl
      right_inv := by intro s; cases s; rfl }
  have hSlice :
      (shoreSliceFinset a).card = Fintype.card a.FreeChart := by
    calc
      (shoreSliceFinset a).card
          = Fintype.card { s : ShoreChart α // shoreChartToActual s ∈ a.container } := hCard
      _ = Fintype.card { s : ShoreChart α // a.shoreSatisfies hp s } := by
            exact Fintype.card_congr hEquiv
      _ = Fintype.card a.FreeChart := by
            exact Fintype.card_congr (a.shoreSatisfiesEquivFree hp)
  have hBox :
      Fintype.card (ShoreChart α) = 4 * Fintype.card a.FreeChart := by
    calc
      Fintype.card (ShoreChart α)
          = Fintype.card (ShoreValue × ShoreValue × a.FreeChart) := by
              exact Fintype.card_congr a.splitShoreChart
      _ = 2 * (2 * Fintype.card a.FreeChart) := by
            simp [Fintype.card_prod, card_shoreValue, card_actualPalette]
      _ = 4 * Fintype.card a.FreeChart := by ring
  calc
    4 * (shoreSliceFinset a).card = 4 * Fintype.card a.FreeChart := by rw [hSlice]
    _ = Fintype.card (ShoreChart α) := by omega

/-- A shore-pinned actual container cuts out exactly one quarter of the finite
binary shore box. The statement is uniform in the three root-position cases
`root = left`, `root = right`, and `root` distinct from both. -/
theorem shorePinned_container_inter_binaryShoreBox_quarter
    (a : ActualAtom α)
    (hp : a.shorePinned) :
    4 * Fintype.card { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox } =
      Fintype.card { c : ActualChart α // c ∈ binaryShoreBox } := by
  classical
  let hEquiv :
      { s : ShoreChart α // shoreChartToActual s ∈ a.container } ≃
        { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox } :=
    { toFun := fun s => ⟨shoreChartToActual s.1, ⟨s.2, shoreChartToActual_mem_binaryShoreBox s.1⟩⟩
      invFun := fun c => ⟨actualToShoreChart c.1 c.2.2, by simpa using c.2.1⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext x
        rfl
      right_inv := by
        intro c
        apply Subtype.ext
        funext x
        rfl }
  have hLeft :
      (shoreSliceFinset a).card =
        Fintype.card { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox } := by
    have hCard :
        (shoreSliceFinset a).card =
          Fintype.card { s : ShoreChart α // shoreChartToActual s ∈ a.container } := by
      symm
      exact
        Fintype.card_of_subtype
          (shoreSliceFinset a)
          (fun s => by simp [shoreSliceFinset])
    calc
      (shoreSliceFinset a).card
          = Fintype.card { s : ShoreChart α // shoreChartToActual s ∈ a.container } := hCard
      _ = Fintype.card { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox } := by
            exact Fintype.card_congr hEquiv
  have hRight :
      Fintype.card (ShoreChart α) =
        Fintype.card { c : ActualChart α // c ∈ binaryShoreBox } := by
    exact Fintype.card_congr shoreChartEquivBinaryShoreBox
  calc
    4 * Fintype.card { c : ActualChart α // c ∈ a.container ∩ binaryShoreBox }
        = 4 * (shoreSliceFinset a).card := by rw [hLeft]
    _ = Fintype.card (ShoreChart α) := a.shoreSliceFinset_card hp
    _ = Fintype.card { c : ActualChart α // c ∈ binaryShoreBox } := hRight

end ActualAtom

/-- Every pairwise-disjoint family of `omega`-pinned actual atoms has size at
most one because every member contains the common all-`omega` chart. -/
theorem card_le_one_of_pairwiseDisjoint_of_all_omegaPinned
    {ι : Type*} [Fintype ι]
    (A : ι → ActualAtom α)
    (hPair :
      Pairwise (fun i j => Disjoint (A i).container (A j).container))
    (hOmega : ∀ i, (A i).pinned = .omega) :
    Fintype.card ι ≤ 1 := by
  classical
  exact Fintype.card_le_one_iff_subsingleton.mpr ⟨fun i j => by
    by_cases hij : i = j
    · exact hij
    · have hi : omegaChart ∈ (A i).container :=
        (A i).omegaChart_mem_container_of_pinned_omega (hOmega i)
      have hj : omegaChart ∈ (A j).container :=
        (A j).omegaChart_mem_container_of_pinned_omega (hOmega j)
      exact (Set.disjoint_left.mp (hPair hij) hi hj).elim⟩

/-- A pairwise-disjoint family of shore-pinned actual atoms has cardinal at
most four. -/
theorem card_le_four_of_pairwiseDisjoint_of_all_shorePinned
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ActualAtom α)
    (hPair :
      Pairwise (fun i j => Disjoint (A i).container (A j).container))
    (hShore : ∀ i, (A i).shorePinned) :
    Fintype.card ι ≤ 4 := by
  classical
  let U := ShoreChart α
  let S : ι → Finset U := fun i => ActualAtom.shoreSliceFinset (A i)
  have hPairS : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro s hs ht
    have hs' : shoreChartToActual s ∈ (A i).container := by
      simpa [S, ActualAtom.shoreSliceFinset] using hs
    have ht' : shoreChartToActual s ∈ (A j).container := by
      simpa [S, ActualAtom.shoreSliceFinset] using ht
    exact Set.disjoint_left.mp (hPair hij) hs' ht'
  have hBiUnion :
      (Finset.univ.biUnion S).card = ∑ i : ι, (S i).card := by
    simpa using (Finset.card_biUnion (s := Finset.univ) (t := S) hPairS)
  have hUnionLe :
      (Finset.univ.biUnion S).card ≤ Fintype.card U := by
    exact Finset.card_le_univ _
  have hQuarter :
      ∀ i, 4 * (S i).card = Fintype.card U := by
    intro i
    simpa [S, U] using ActualAtom.shoreSliceFinset_card (a := A i) (hShore i)
  have hSum :
      (∑ i : ι, 4 * (S i).card) ≤ 4 * Fintype.card U := by
    calc
      (∑ i : ι, 4 * (S i).card) = 4 * ∑ i : ι, (S i).card := by rw [← Finset.mul_sum]
      _ = 4 * (Finset.univ.biUnion S).card := by rw [← hBiUnion]
      _ ≤ 4 * Fintype.card U := Nat.mul_le_mul_left _ hUnionLe
  have hEqConst :
      (∑ i : ι, Fintype.card U) = Fintype.card ι * Fintype.card U := by
    simp
  have hEqQuarter :
      (∑ i : ι, 4 * (S i).card) = ∑ i : ι, Fintype.card U := by
    simp [hQuarter]
  have hMul :
      Fintype.card ι * Fintype.card U ≤ 4 * Fintype.card U := by
    rw [← hEqConst, ← hEqQuarter]
    exact hSum
  have hUpos : 0 < Fintype.card U := by
    refine Fintype.card_pos_iff.mpr ?_
    exact ⟨fun _ => ⟨ActualPalette.shore0, by decide⟩⟩
  exact le_of_mul_le_mul_right hMul hUpos

/-- Every pairwise-disjoint family of actual containers has cardinal at most
five: at most one `omega`-pinned atom and at most four shore-pinned atoms. -/
theorem card_le_five_of_pairwiseDisjoint_actualFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ActualAtom α)
    (hPair :
      Pairwise (fun i j => Disjoint (A i).container (A j).container)) :
    Fintype.card ι ≤ 5 := by
  classical
  let p : ι → Prop := fun i => (A i).pinned = .omega
  have hOmega :
      Fintype.card { i // p i } ≤ 1 := by
    refine card_le_one_of_pairwiseDisjoint_of_all_omegaPinned
      (A := fun i : { i // p i } => A i.1) ?_ ?_
    · intro i j hij
      exact hPair (fun h => hij (Subtype.ext h))
    · intro i
      exact i.2
  have hShore :
      Fintype.card { i // ¬ p i } ≤ 4 := by
    refine card_le_four_of_pairwiseDisjoint_of_all_shorePinned
      (A := fun i : { i // ¬ p i } => A i.1) ?_ ?_
    · intro i j hij
      exact hPair (fun h => hij (Subtype.ext h))
    · intro i
      exact i.2
  have hCompl :
      Fintype.card { i // ¬ p i } = Fintype.card ι - Fintype.card { i // p i } := by
    simpa [p] using (Fintype.card_subtype_compl p)
  omega

/-- Exact-cover structure, included only so the partition headline theorem has
an explicit disjointness hypothesis on the actual containers. -/
structure ExactContainerCover
    {ι : Type*} [Fintype ι]
    (A : ι → ActualAtom α) : Prop where
  pairwise :
    Pairwise (fun i j => Disjoint (A i).container (A j).container)
  covers :
    (⋃ i, (A i).container) = Set.univ

/-- Headline no-clique theorem: a pairwise-disjoint actual `(0,9)` clique of
containers cannot have cardinal nine. -/
theorem actualZeroNine_no_pairwiseDisjoint_clique_card_nine
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ActualAtom α)
    (hPair :
      Pairwise (fun i j => Disjoint (A i).container (A j).container)) :
    Fintype.card ι ≠ 9 := by
  have hLe := card_le_five_of_pairwiseDisjoint_actualFamily (A := A) hPair
  omega

/-- Headline no-partition theorem: any exact nine-container partition is
impossible because its disjointness already contradicts the five-container
bound. -/
theorem actualZeroNine_no_exact_nine_container_partition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ActualAtom α)
    (hCover : ExactContainerCover A) :
    Fintype.card ι ≠ 9 :=
  actualZeroNine_no_pairwiseDisjoint_clique_card_nine (A := A) hCover.pairwise

end ActualClique

section VariableZeroPatchAdapter

variable {n : ℕ}

/-- Honest certificate for using the actual `(0,9)` atom combinatorics over
`VariableZeroPatchData`.

Callers must provide the abstract three-valued chart model and the actual atom
inventory explicitly. This record does **not** claim that a generic owner or
overgroup event trace automatically induces such data. -/
structure VariableZeroPatchActualZeroNineCertificate
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  Coord : Type
  coordFintype : Fintype Coord
  coordDecidableEq : DecidableEq Coord
  Owner : Type
  ownerFintype : Fintype Owner
  ownerDecidableEq : DecidableEq Owner
  chartEquiv :
    VariableZeroPatchData (n := n) G t ≃ ActualChart Coord
  eventSet : Owner → Set (VariableZeroPatchData (n := n) G t)
  atom : Owner → ActualAtom Coord
  event_iff_mem_container :
    ∀ i : Owner, ∀ D : VariableZeroPatchData (n := n) G t,
      D ∈ eventSet i ↔ chartEquiv D ∈ (atom i).container

attribute [instance]
  VariableZeroPatchActualZeroNineCertificate.coordFintype
  VariableZeroPatchActualZeroNineCertificate.coordDecidableEq
  VariableZeroPatchActualZeroNineCertificate.ownerFintype
  VariableZeroPatchActualZeroNineCertificate.ownerDecidableEq

namespace VariableZeroPatchActualZeroNineCertificate

variable
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}

structure ExactEventCover
    (cert : VariableZeroPatchActualZeroNineCertificate (n := n) G t) : Prop where
  pairwise :
    Pairwise (fun i j => Disjoint (cert.eventSet i) (cert.eventSet j))
  covers :
    (⋃ i, cert.eventSet i) = Set.univ

theorem container_pairwise_of_event_pairwise
    (cert : VariableZeroPatchActualZeroNineCertificate (n := n) G t)
    (hPair : Pairwise (fun i j => Disjoint (cert.eventSet i) (cert.eventSet j))) :
    Pairwise (fun i j => Disjoint (cert.atom i).container (cert.atom j).container) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro c hic hcj
  let D : VariableZeroPatchData (n := n) G t := cert.chartEquiv.symm c
  have hDi : D ∈ cert.eventSet i := by
    exact (cert.event_iff_mem_container i D).2 (by simpa [D] using hic)
  have hDj : D ∈ cert.eventSet j := by
    exact (cert.event_iff_mem_container j D).2 (by simpa [D] using hcj)
  exact Set.disjoint_left.mp (hPair hij) hDi hDj

theorem owner_card_le_five
    (cert : VariableZeroPatchActualZeroNineCertificate (n := n) G t)
    (hPair : Pairwise (fun i j => Disjoint (cert.eventSet i) (cert.eventSet j))) :
    Fintype.card cert.Owner ≤ 5 := by
  have hContainers := cert.container_pairwise_of_event_pairwise hPair
  simpa using
    card_le_five_of_pairwiseDisjoint_actualFamily
      (A := cert.atom) hContainers

theorem no_owner_clique_card_nine
    (cert : VariableZeroPatchActualZeroNineCertificate (n := n) G t)
    (hPair : Pairwise (fun i j => Disjoint (cert.eventSet i) (cert.eventSet j))) :
    Fintype.card cert.Owner ≠ 9 := by
  have hLe := cert.owner_card_le_five hPair
  omega

theorem no_exact_nine_event_partition
    (cert : VariableZeroPatchActualZeroNineCertificate (n := n) G t)
    (hCover : ExactEventCover cert) :
    Fintype.card cert.Owner ≠ 9 :=
  cert.no_owner_clique_card_nine hCover.pairwise

end VariableZeroPatchActualZeroNineCertificate

end VariableZeroPatchAdapter

end PermGroupBoolean.Q2fpf
