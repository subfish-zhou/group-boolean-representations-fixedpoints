/-
# Q2nono/BridgesLayer5D_DirectOrbitalWitnesses.lean

Concrete direct-orbital witnesses for the small affine 2-transitive groups
`AGL(1,5)` and `AGL(1,7)`.

The current `DirectOrbitalCutWitness` interface only asks for a `BoolAction`
and `LocalData` satisfying `LocalFactorNormalForm` and `Classification5Way`.
It does not store the ambient graph label.  This file therefore proves two
things separately:

* the midpoint graph label has ambient stabilizer exactly `AGL(1,p)`,
  checked by `native_decide` for `p = 5, 7`; and
* the self-local window `H = G` gives the requested normal-form and
  classification witness, using the midpoint label as the branch cut.

No new axiom, opaque declaration, or sorry is introduced.
-/

import PermGroupBoolean.Q2nono.BridgesLayer5B
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Logic.Equiv.Fin.Rotate

set_option linter.unusedSimpArgs false

open Equiv
open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open Q2B2

/-! ## Uniform affine permutations over `ZMod p`, transported to `Fin p`. -/

/-- The affine permutation `x ↦ a*x+b` on `ZMod p`, for a unit `a`. -/
def affineZModPerm (p : ℕ) [NeZero p]
    (a : (ZMod p)ˣ) (b : ZMod p) : Equiv.Perm (ZMod p) where
  toFun := fun x => (a : ZMod p) * x + b
  invFun := fun y => (↑a⁻¹ : ZMod p) * (y - b)
  left_inv := by
    intro x
    simp [sub_eq_add_neg, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc]
  right_inv := by
    intro y
    simp [sub_eq_add_neg, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc]

@[simp] theorem affineZModPerm_apply (p : ℕ) [NeZero p]
    (a : (ZMod p)ˣ) (b x : ZMod p) :
    affineZModPerm p a b x = (a : ZMod p) * x + b := rfl

@[simp] theorem affineZModPerm_mul (p : ℕ) [NeZero p]
    (a c : (ZMod p)ˣ) (b d : ZMod p) :
    affineZModPerm p a b * affineZModPerm p c d =
      affineZModPerm p (a * c) ((a : ZMod p) * d + b) := by
  ext x
  simp [affineZModPerm, mul_add, mul_assoc, add_assoc]

@[simp] theorem affineZModPerm_one (p : ℕ) [NeZero p] :
    affineZModPerm p (1 : (ZMod p)ˣ) (0 : ZMod p) = 1 := by
  ext x
  simp [affineZModPerm]

@[simp] theorem affineZModPerm_inv (p : ℕ) [NeZero p]
    (a : (ZMod p)ˣ) (b : ZMod p) :
    (affineZModPerm p a b)⁻¹ =
      affineZModPerm p a⁻¹ (-(↑a⁻¹ : ZMod p) * b) := by
  ext y
  simp [affineZModPerm, sub_eq_add_neg, mul_add, mul_assoc,
    add_assoc, add_left_comm, add_comm]

/-- The canonical equivalence used to transport affine maps from `ZMod p` to `Fin p`. -/
def finZModEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p :=
  (ZMod.finEquiv p).toEquiv

/-- The affine permutation `x ↦ a*x+b`, as an element of `Equiv.Perm (Fin p)`. -/
def affineFinPerm (p : ℕ) [NeZero p]
    (a : (ZMod p)ˣ) (b : ZMod p) : Equiv.Perm (Fin p) :=
  (finZModEquiv p).trans ((affineZModPerm p a b).trans (finZModEquiv p).symm)

@[simp] theorem affineFinPerm_mul (p : ℕ) [NeZero p]
    (a c : (ZMod p)ˣ) (b d : ZMod p) :
    affineFinPerm p a b * affineFinPerm p c d =
      affineFinPerm p (a * c) ((a : ZMod p) * d + b) := by
  apply Equiv.ext
  intro x
  apply (finZModEquiv p).injective
  simp [affineFinPerm, Equiv.Perm.coe_mul, mul_add, mul_assoc, add_assoc]

@[simp] theorem affineFinPerm_one (p : ℕ) [NeZero p] :
    affineFinPerm p (1 : (ZMod p)ˣ) (0 : ZMod p) = 1 := by
  ext x
  simp [affineFinPerm, affineZModPerm]

@[simp] theorem affineFinPerm_inv (p : ℕ) [NeZero p]
    (a : (ZMod p)ˣ) (b : ZMod p) :
    (affineFinPerm p a b)⁻¹ =
      affineFinPerm p a⁻¹ (-(↑a⁻¹ : ZMod p) * b) := by
  apply Equiv.ext
  intro x
  apply (finZModEquiv p).injective
  simp [affineFinPerm, affineZModPerm, sub_eq_add_neg, mul_add, mul_assoc,
    add_assoc, add_comm, add_left_comm]

/-- The finite set `{x ↦ a*x+b | a ∈ (ZMod p)ˣ, b ∈ ZMod p}` in `S_p`. -/
def AGL1_finset (p : ℕ) [NeZero p] : Finset (Equiv.Perm (Fin p)) :=
  Finset.univ.image (fun ab : (ZMod p)ˣ × ZMod p => affineFinPerm p ab.1 ab.2)

/-- The affine subgroup `AGL(1,p) ≤ S_p`, represented by its concrete finite carrier. -/
def AGL1 (p : ℕ) [NeZero p] : Subgroup (Equiv.Perm (Fin p)) where
  carrier := {σ | σ ∈ AGL1_finset p}
  one_mem' := by
    change (1 : Equiv.Perm (Fin p)) ∈ AGL1_finset p
    unfold AGL1_finset
    rw [Finset.mem_image]
    refine ⟨((1 : (ZMod p)ˣ), (0 : ZMod p)), by simp, ?_⟩
    simp
  mul_mem' := by
    intro σ τ hσ hτ
    change σ ∈ AGL1_finset p at hσ
    change τ ∈ AGL1_finset p at hτ
    change σ * τ ∈ AGL1_finset p
    unfold AGL1_finset at hσ hτ ⊢
    rw [Finset.mem_image] at hσ hτ ⊢
    rcases hσ with ⟨⟨a, b⟩, _, rfl⟩
    rcases hτ with ⟨⟨c, d⟩, _, rfl⟩
    refine ⟨(a * c, (a : ZMod p) * d + b), by simp, ?_⟩
    simp
  inv_mem' := by
    intro σ hσ
    change σ ∈ AGL1_finset p at hσ
    change σ⁻¹ ∈ AGL1_finset p
    unfold AGL1_finset at hσ ⊢
    rw [Finset.mem_image] at hσ ⊢
    rcases hσ with ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨(a⁻¹, -(↑a⁻¹ : ZMod p) * b), by simp, ?_⟩
    simp

/-- The 20 concrete affine permutations in degree 5. -/
noncomputable def AGL15_perms : List (Equiv.Perm (Fin 5)) :=
  (AGL1_finset 5).toList

/-- `AGL(1,5) ≤ S_5`. -/
def AGL15 : Subgroup (Equiv.Perm (Fin 5)) :=
  AGL1 5

/-- The 42 concrete affine permutations in degree 7. -/
noncomputable def AGL17_perms : List (Equiv.Perm (Fin 7)) :=
  (AGL1_finset 7).toList

/-- `AGL(1,7) ≤ S_7`. -/
def AGL17 : Subgroup (Equiv.Perm (Fin 7)) :=
  AGL1 7

theorem AGL15_finset_card : (AGL1_finset 5).card = 20 := by native_decide

theorem AGL17_finset_card : (AGL1_finset 7).card = 42 := by native_decide

theorem AGL15_perms_length : AGL15_perms.length = 20 := by
  rw [AGL15_perms, Finset.length_toList, AGL15_finset_card]

theorem AGL17_perms_length : AGL17_perms.length = 42 := by
  rw [AGL17_perms, Finset.length_toList, AGL17_finset_card]

/-! ## Midpoint graph Boolean action. -/

/-- Boolean action on graph points `(unordered pair, midpoint candidate)`. -/
def pairPointBoolAction (p : ℕ) [NeZero p] : BoolAction where
  Ω := Sym2 (Fin p) × Fin p
  K0 := Equiv.Perm (Fin p)
  smul := fun σ x => (Sym2.map σ x.1, σ x.2)
  one_smul := by
    intro x
    cases x
    simp
  mul_smul := by
    intro σ τ x
    cases x
    simp [Sym2.map_map, Equiv.Perm.coe_mul]

@[simp] theorem pairPointBoolAction_smul (p : ℕ) [NeZero p]
    (σ : Equiv.Perm (Fin p)) (x : Sym2 (Fin p) × Fin p) :
    (pairPointBoolAction p).smul σ x = (Sym2.map σ x.1, σ x.2) := rfl

/-- Midpoint in `Fin p`, with the inverse of `2` supplied as `half`. -/
def midpointFin (p : ℕ) [NeZero p] (half : ZMod p) (i j : Fin p) : Fin p :=
  (finZModEquiv p).symm (half * ((finZModEquiv p) i + (finZModEquiv p) j))

/-- The graph `{({i,j}, (i+j)/2) | i ≠ j}`. -/
def midpointGraph (p : ℕ) [NeZero p] (half : ZMod p) :
    Finset (Sym2 (Fin p) × Fin p) :=
  ((Finset.univ : Finset (Fin p × Fin p)).filter (fun ij => ij.1 ≠ ij.2)).image
    (fun ij => (s(ij.1, ij.2), midpointFin p half ij.1 ij.2))

def pairPointActOn {p : ℕ} [NeZero p] (σ : Equiv.Perm (Fin p))
    (S : Finset (Sym2 (Fin p) × Fin p)) : Finset (Sym2 (Fin p) × Fin p) :=
  S.image (fun x => (Sym2.map σ x.1, σ x.2))

/-- Ambient stabilizer of the midpoint graph, as a computable finset. -/
def midpointStab (p : ℕ) [NeZero p] (half : ZMod p) : Finset (Equiv.Perm (Fin p)) :=
  Finset.univ.filter (fun σ => pairPointActOn σ (midpointGraph p half) = midpointGraph p half)

theorem midpointGraph5_card : (midpointGraph 5 (3 : ZMod 5)).card = 10 := by
  native_decide

theorem midpointGraph7_card : (midpointGraph 7 (4 : ZMod 7)).card = 21 := by
  native_decide

/-- The pair-midpoint graph in degree 5 has stabilizer exactly `AGL(1,5)`. -/
theorem midpointStab5_eq_AGL1 :
    midpointStab 5 (3 : ZMod 5) = AGL1_finset 5 := by
  native_decide

/-- The pair-midpoint graph in degree 7 has stabilizer exactly `AGL(1,7)`. -/
theorem midpointStab7_eq_AGL1 :
    midpointStab 7 (4 : ZMod 7) = AGL1_finset 7 := by
  native_decide

theorem pairPoint_stab_midpointGraph5_eq_AGL15 :
    (pairPointBoolAction 5).stab (midpointGraph 5 (3 : ZMod 5)) = AGL15 := by
  ext σ
  rw [BoolAction.mem_stab]
  change pairPointActOn σ (midpointGraph 5 (3 : ZMod 5)) =
      midpointGraph 5 (3 : ZMod 5) ↔ σ ∈ AGL1_finset 5
  have h := congrArg (fun S : Finset (Equiv.Perm (Fin 5)) => σ ∈ S)
    midpointStab5_eq_AGL1
  simpa [midpointStab, AGL15] using h

theorem pairPoint_stab_midpointGraph7_eq_AGL17 :
    (pairPointBoolAction 7).stab (midpointGraph 7 (4 : ZMod 7)) = AGL17 := by
  ext σ
  rw [BoolAction.mem_stab]
  change pairPointActOn σ (midpointGraph 7 (4 : ZMod 7)) =
      midpointGraph 7 (4 : ZMod 7) ↔ σ ∈ AGL1_finset 7
  have h := congrArg (fun S : Finset (Equiv.Perm (Fin 7)) => σ ∈ S)
    midpointStab7_eq_AGL1
  simpa [midpointStab, AGL17] using h

/-! ## LocalData and direct-orbital witnesses. -/

def AGL15_LocalData : LocalData (pairPointBoolAction 5) where
  G := AGL15
  H := AGL15
  hGsubH := le_rfl
  normalGinH := by
    intro h hh g hg
    exact AGL15.mul_mem (AGL15.mul_mem hh hg) (AGL15.inv_mem hh)

def AGL17_LocalData : LocalData (pairPointBoolAction 7) where
  G := AGL17
  H := AGL17
  hGsubH := le_rfl
  normalGinH := by
    intro h hh g hg
    exact AGL17.mul_mem (AGL17.mul_mem hh hg) (AGL17.inv_mem hh)

def AGL15_midpointLabel : HomLabel (pairPointBoolAction 5) :=
  ⟨midpointGraph 5 (3 : ZMod 5), midpointGraph 5 (3 : ZMod 5)⟩

def AGL17_midpointLabel : HomLabel (pairPointBoolAction 7) :=
  ⟨midpointGraph 7 (4 : ZMod 7), midpointGraph 7 (4 : ZMod 7)⟩

theorem AGL15_midpointLabel_stab_eq :
    LabelStab AGL15_midpointLabel = AGL15 := by
  unfold LabelStab AGL15_midpointLabel
  rw [inf_idem]
  exact pairPoint_stab_midpointGraph5_eq_AGL15

theorem AGL17_midpointLabel_stab_eq :
    LabelStab AGL17_midpointLabel = AGL17 := by
  unfold LabelStab AGL17_midpointLabel
  rw [inf_idem]
  exact pairPoint_stab_midpointGraph7_eq_AGL17

theorem AGL15_midpointLabel_admissible :
    Admissible AGL15_LocalData AGL15_midpointLabel :=
  admissible_source_eq AGL15_LocalData (midpointGraph 5 (3 : ZMod 5))

theorem AGL17_midpointLabel_admissible :
    Admissible AGL17_LocalData AGL17_midpointLabel :=
  admissible_source_eq AGL17_LocalData (midpointGraph 7 (4 : ZMod 7))

theorem AGL15_midpointLabel_cutsToG :
    CutsToG AGL15_LocalData AGL15_midpointLabel := by
  unfold CutsToG AGL15_LocalData
  change AGL15 ⊓ LabelStab AGL15_midpointLabel = AGL15
  rw [AGL15_midpointLabel_stab_eq, inf_idem]

theorem AGL17_midpointLabel_cutsToG :
    CutsToG AGL17_LocalData AGL17_midpointLabel := by
  unfold CutsToG AGL17_LocalData
  change AGL17 ⊓ LabelStab AGL17_midpointLabel = AGL17
  rw [AGL17_midpointLabel_stab_eq, inf_idem]

theorem AGL15_LocalFactorNormalForm :
    LocalFactorNormalForm AGL15_LocalData :=
  localFactorNormalForm_of_noResidualAtoms
    (noResidualAtoms_of_H_eq_G (LD := AGL15_LocalData) rfl)

theorem AGL17_LocalFactorNormalForm :
    LocalFactorNormalForm AGL17_LocalData :=
  localFactorNormalForm_of_noResidualAtoms
    (noResidualAtoms_of_H_eq_G (LD := AGL17_LocalData) rfl)

/-- The classification branch is the available direct cut branch in the present
five-way API.  The branch kind is `NaturalOrGKRoute.gkPrimitive` only as a
carrier token; the mathematical cut is the midpoint label proved above. -/
theorem AGL15_Classification5Way :
    Classification5Way AGL15_LocalData := by
  left
  exact ⟨{
    route := NaturalGKRoute.gkPrimitive
    beta := AGL15_midpointLabel
    beta_admissible := AGL15_midpointLabel_admissible
    beta_cutsToG := AGL15_midpointLabel_cutsToG
  }⟩

/-- The degree-7 analogue of `AGL15_Classification5Way`. -/
theorem AGL17_Classification5Way :
    Classification5Way AGL17_LocalData := by
  left
  exact ⟨{
    route := NaturalGKRoute.gkPrimitive
    beta := AGL17_midpointLabel
    beta_admissible := AGL17_midpointLabel_admissible
    beta_cutsToG := AGL17_midpointLabel_cutsToG
  }⟩

/-- Concrete `DirectOrbitalCutWitness` for `AGL(1,5) ≤ S_5`. -/
theorem AGL15_directOrbitalCutWitness :
    DirectOrbitalCutWitness AGL15 := by
  exact ⟨pairPointBoolAction 5, AGL15_LocalData,
    AGL15_LocalFactorNormalForm, AGL15_Classification5Way⟩

/-- Concrete `DirectOrbitalCutWitness` for `AGL(1,7) ≤ S_7`. -/
theorem AGL17_directOrbitalCutWitness :
    DirectOrbitalCutWitness AGL17 := by
  exact ⟨pairPointBoolAction 7, AGL17_LocalData,
    AGL17_LocalFactorNormalForm, AGL17_Classification5Way⟩

/-! ## Shared helpers for additional direct-orbital families. -/

abbrev DirectPerm (n : ℕ) := Equiv.Perm (Fin n)

/-- A subgroup whose carrier is an explicitly audited finite set. -/
def directSubgroupOfFinset {α : Type} [Group α] (S : Finset α)
    (hone : (1 : α) ∈ S)
    (hmul : ∀ {a b : α}, a ∈ S → b ∈ S → a * b ∈ S)
    (hinv : ∀ {a : α}, a ∈ S → a⁻¹ ∈ S) : Subgroup α where
  carrier := {a | a ∈ S}
  one_mem' := hone
  mul_mem' := by
    intro a b ha hb
    exact hmul ha hb
  inv_mem' := by
    intro a ha
    exact hinv ha

theorem direct_mul_mem_of_list_audit {α : Type} [Group α] [DecidableEq α] (L : List α)
    (h : L.all (fun a => L.all (fun b => decide (a * b ∈ L.toFinset))) = true)
    {a b : α} (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) :
    a * b ∈ L.toFinset := by
  have haL : a ∈ L := List.mem_toFinset.mp ha
  have hbL : b ∈ L := List.mem_toFinset.mp hb
  have hrow : L.all (fun b => decide (a * b ∈ L.toFinset)) = true :=
    (List.all_eq_true.mp h) a haL
  exact of_decide_eq_true ((List.all_eq_true.mp hrow) b hbL)

theorem direct_inv_mem_of_list_audit {α : Type} [Group α] [DecidableEq α] (L : List α)
    (h : L.all (fun a => decide (a⁻¹ ∈ L.toFinset)) = true)
    {a : α} (ha : a ∈ L.toFinset) : a⁻¹ ∈ L.toFinset := by
  have haL : a ∈ L := List.mem_toFinset.mp ha
  exact of_decide_eq_true ((List.all_eq_true.mp h) a haL)

/-- The self-window local data `H = G`.  This is the direct-orbital situation:
the label itself cuts the ambient stabilizer down to `G`, so there are no
residual atoms. -/
def selfLocalData {BA : BoolAction} (G : Subgroup BA.K0) : LocalData BA where
  G := G
  H := G
  hGsubH := le_rfl
  normalGinH := by
    intro h hh g hg
    exact G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh)

theorem selfLocalData_LocalFactorNormalForm {BA : BoolAction} (G : Subgroup BA.K0) :
    LocalFactorNormalForm (selfLocalData G) :=
  localFactorNormalForm_of_noResidualAtoms
    (noResidualAtoms_of_H_eq_G (LD := selfLocalData G) rfl)

/-- If a source-equals-target Hom label has full ambient stabilizer `G`, the
self-window local data is classified by the same direct cut branch used in the
round 8b affine witnesses. -/
theorem selfLocalData_Classification5Way_of_label_stab_eq
    {BA : BoolAction} (G : Subgroup BA.K0) (X : BSet BA)
    (hX : BA.stab X = G) :
    Classification5Way (selfLocalData G) := by
  left
  exact ⟨{
    route := NaturalGKRoute.gkPrimitive
    beta := ⟨X, X⟩
    beta_admissible := admissible_source_eq (selfLocalData G) X
    beta_cutsToG := by
      unfold CutsToG LabelStab
      change G ⊓ (BA.stab X ⊓ BA.stab X) = G
      rw [inf_idem, hX, inf_idem]
  }⟩

/-! ## Directed-cycle labels for regular cyclic groups. -/

/-- Boolean action on ordered pairs of points.  Directed cycles live as subsets
of this universe. -/
def orderedPairBoolAction (n : ℕ) : BoolAction where
  Ω := Fin n × Fin n
  K0 := DirectPerm n
  smul := fun σ x => (σ x.1, σ x.2)
  one_smul := by
    intro x
    cases x
    simp
  mul_smul := by
    intro σ τ x
    cases x
    simp [Equiv.Perm.coe_mul]

def orderedPairActOn {n : ℕ} (σ : DirectPerm n)
    (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  S.image (fun x => (σ x.1, σ x.2))

/-- The oriented Hamilton cycle `i → i+1` in the regular cyclic action. -/
def directedCycleEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n)).image
    (fun i => (i, (finRotate n : DirectPerm n) i))

def directedCycleStab (n : ℕ) : Finset (DirectPerm n) :=
  Finset.univ.filter
    (fun σ => orderedPairActOn σ (directedCycleEdges n) = directedCycleEdges n)

def directCyclicList (n : ℕ) : List (DirectPerm n) :=
  (List.range n).map (fun i => (finRotate n : DirectPerm n) ^ i)

def directCyclicSet (n : ℕ) : Finset (DirectPerm n) :=
  (directCyclicList n).toFinset

def C3_regular_direct : Subgroup (DirectPerm 3) :=
  directSubgroupOfFinset (directCyclicSet 3)
    (by native_decide)
    (direct_mul_mem_of_list_audit (directCyclicList 3) (by native_decide))
    (direct_inv_mem_of_list_audit (directCyclicList 3) (by native_decide))

def C4_regular_direct : Subgroup (DirectPerm 4) :=
  directSubgroupOfFinset (directCyclicSet 4)
    (by native_decide)
    (direct_mul_mem_of_list_audit (directCyclicList 4) (by native_decide))
    (direct_inv_mem_of_list_audit (directCyclicList 4) (by native_decide))

def C5_regular_direct : Subgroup (DirectPerm 5) :=
  directSubgroupOfFinset (directCyclicSet 5)
    (by native_decide)
    (direct_mul_mem_of_list_audit (directCyclicList 5) (by native_decide))
    (direct_inv_mem_of_list_audit (directCyclicList 5) (by native_decide))

def C6_regular_direct : Subgroup (DirectPerm 6) :=
  directSubgroupOfFinset (directCyclicSet 6)
    (by native_decide)
    (direct_mul_mem_of_list_audit (directCyclicList 6) (by native_decide))
    (direct_inv_mem_of_list_audit (directCyclicList 6) (by native_decide))

theorem directedCycleStab3_eq_C3_regular_direct :
    directedCycleStab 3 = directCyclicSet 3 := by
  native_decide

theorem directedCycleStab4_eq_C4_regular_direct :
    directedCycleStab 4 = directCyclicSet 4 := by
  native_decide

theorem directedCycleStab5_eq_C5_regular_direct :
    directedCycleStab 5 = directCyclicSet 5 := by
  native_decide

theorem directedCycleStab6_eq_C6_regular_direct :
    directedCycleStab 6 = directCyclicSet 6 := by
  native_decide

theorem orderedPair_stab_directedCycle3_eq_C3_regular_direct :
    (orderedPairBoolAction 3).stab (directedCycleEdges 3) = C3_regular_direct := by
  ext σ
  rw [BoolAction.mem_stab]
  change orderedPairActOn σ (directedCycleEdges 3) = directedCycleEdges 3 ↔
    σ ∈ directCyclicSet 3
  have h := congrArg (fun S : Finset (DirectPerm 3) => σ ∈ S)
    directedCycleStab3_eq_C3_regular_direct
  simpa [directedCycleStab, C3_regular_direct] using h

theorem orderedPair_stab_directedCycle4_eq_C4_regular_direct :
    (orderedPairBoolAction 4).stab (directedCycleEdges 4) = C4_regular_direct := by
  ext σ
  rw [BoolAction.mem_stab]
  change orderedPairActOn σ (directedCycleEdges 4) = directedCycleEdges 4 ↔
    σ ∈ directCyclicSet 4
  have h := congrArg (fun S : Finset (DirectPerm 4) => σ ∈ S)
    directedCycleStab4_eq_C4_regular_direct
  simpa [directedCycleStab, C4_regular_direct] using h

theorem orderedPair_stab_directedCycle5_eq_C5_regular_direct :
    (orderedPairBoolAction 5).stab (directedCycleEdges 5) = C5_regular_direct := by
  ext σ
  rw [BoolAction.mem_stab]
  change orderedPairActOn σ (directedCycleEdges 5) = directedCycleEdges 5 ↔
    σ ∈ directCyclicSet 5
  have h := congrArg (fun S : Finset (DirectPerm 5) => σ ∈ S)
    directedCycleStab5_eq_C5_regular_direct
  simpa [directedCycleStab, C5_regular_direct] using h

theorem orderedPair_stab_directedCycle6_eq_C6_regular_direct :
    (orderedPairBoolAction 6).stab (directedCycleEdges 6) = C6_regular_direct := by
  ext σ
  rw [BoolAction.mem_stab]
  change orderedPairActOn σ (directedCycleEdges 6) = directedCycleEdges 6 ↔
    σ ∈ directCyclicSet 6
  have h := congrArg (fun S : Finset (DirectPerm 6) => σ ∈ S)
    directedCycleStab6_eq_C6_regular_direct
  simpa [directedCycleStab, C6_regular_direct] using h

def C3_regular_directLabel : HomLabel (orderedPairBoolAction 3) :=
  ⟨directedCycleEdges 3, directedCycleEdges 3⟩

def C4_regular_directLabel : HomLabel (orderedPairBoolAction 4) :=
  ⟨directedCycleEdges 4, directedCycleEdges 4⟩

def C5_regular_directLabel : HomLabel (orderedPairBoolAction 5) :=
  ⟨directedCycleEdges 5, directedCycleEdges 5⟩

def C6_regular_directLabel : HomLabel (orderedPairBoolAction 6) :=
  ⟨directedCycleEdges 6, directedCycleEdges 6⟩

theorem C3_regular_directLabel_stab_eq :
    LabelStab C3_regular_directLabel = C3_regular_direct := by
  unfold LabelStab C3_regular_directLabel
  rw [inf_idem]
  exact orderedPair_stab_directedCycle3_eq_C3_regular_direct

theorem C4_regular_directLabel_stab_eq :
    LabelStab C4_regular_directLabel = C4_regular_direct := by
  unfold LabelStab C4_regular_directLabel
  rw [inf_idem]
  exact orderedPair_stab_directedCycle4_eq_C4_regular_direct

theorem C5_regular_directLabel_stab_eq :
    LabelStab C5_regular_directLabel = C5_regular_direct := by
  unfold LabelStab C5_regular_directLabel
  rw [inf_idem]
  exact orderedPair_stab_directedCycle5_eq_C5_regular_direct

theorem C6_regular_directLabel_stab_eq :
    LabelStab C6_regular_directLabel = C6_regular_direct := by
  unfold LabelStab C6_regular_directLabel
  rw [inf_idem]
  exact orderedPair_stab_directedCycle6_eq_C6_regular_direct

def C3_regular_directLocalData : LocalData (orderedPairBoolAction 3) :=
  selfLocalData C3_regular_direct

def C4_regular_directLocalData : LocalData (orderedPairBoolAction 4) :=
  selfLocalData C4_regular_direct

def C5_regular_directLocalData : LocalData (orderedPairBoolAction 5) :=
  selfLocalData C5_regular_direct

def C6_regular_directLocalData : LocalData (orderedPairBoolAction 6) :=
  selfLocalData C6_regular_direct

theorem C3_regular_directLocalFactorNormalForm :
    LocalFactorNormalForm C3_regular_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedPairBoolAction 3) C3_regular_direct

theorem C4_regular_directLocalFactorNormalForm :
    LocalFactorNormalForm C4_regular_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedPairBoolAction 4) C4_regular_direct

theorem C5_regular_directLocalFactorNormalForm :
    LocalFactorNormalForm C5_regular_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedPairBoolAction 5) C5_regular_direct

theorem C6_regular_directLocalFactorNormalForm :
    LocalFactorNormalForm C6_regular_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedPairBoolAction 6) C6_regular_direct

theorem C3_regular_directClassification5Way :
    Classification5Way C3_regular_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedPairBoolAction 3)
    C3_regular_direct (directedCycleEdges 3)
    orderedPair_stab_directedCycle3_eq_C3_regular_direct

theorem C4_regular_directClassification5Way :
    Classification5Way C4_regular_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedPairBoolAction 4)
    C4_regular_direct (directedCycleEdges 4)
    orderedPair_stab_directedCycle4_eq_C4_regular_direct

theorem C5_regular_directClassification5Way :
    Classification5Way C5_regular_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedPairBoolAction 5)
    C5_regular_direct (directedCycleEdges 5)
    orderedPair_stab_directedCycle5_eq_C5_regular_direct

theorem C6_regular_directClassification5Way :
    Classification5Way C6_regular_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedPairBoolAction 6)
    C6_regular_direct (directedCycleEdges 6)
    orderedPair_stab_directedCycle6_eq_C6_regular_direct

theorem C3_regular_directOrbitalCutWitness :
    DirectOrbitalCutWitness C3_regular_direct := by
  exact ⟨orderedPairBoolAction 3, C3_regular_directLocalData,
    C3_regular_directLocalFactorNormalForm, C3_regular_directClassification5Way⟩

theorem C4_regular_directOrbitalCutWitness :
    DirectOrbitalCutWitness C4_regular_direct := by
  exact ⟨orderedPairBoolAction 4, C4_regular_directLocalData,
    C4_regular_directLocalFactorNormalForm, C4_regular_directClassification5Way⟩

theorem C5_regular_directOrbitalCutWitness :
    DirectOrbitalCutWitness C5_regular_direct := by
  exact ⟨orderedPairBoolAction 5, C5_regular_directLocalData,
    C5_regular_directLocalFactorNormalForm, C5_regular_directClassification5Way⟩

theorem C6_regular_directOrbitalCutWitness :
    DirectOrbitalCutWitness C6_regular_direct := by
  exact ⟨orderedPairBoolAction 6, C6_regular_directLocalData,
    C6_regular_directLocalFactorNormalForm, C6_regular_directClassification5Way⟩

/-! ## Alternating groups via ordered-triple orientation labels. -/

/-- Boolean action on ordered triples of points.  The degree-4 alternating
group is cut by one of its two orbits on ordered triples of distinct points. -/
def orderedTripleBoolAction (n : ℕ) : BoolAction where
  Ω := Fin n × Fin n × Fin n
  K0 := DirectPerm n
  smul := fun σ x => (σ x.1, σ x.2.1, σ x.2.2)
  one_smul := by
    intro x
    rcases x with ⟨a, b, c⟩
    simp
  mul_smul := by
    intro σ τ x
    rcases x with ⟨a, b, c⟩
    simp [Equiv.Perm.coe_mul]

def orderedTripleActOn {n : ℕ} (σ : DirectPerm n)
    (S : Finset (Fin n × Fin n × Fin n)) :
    Finset (Fin n × Fin n × Fin n) :=
  S.image (fun x => (σ x.1, σ x.2.1, σ x.2.2))

/-- Boolean action on ordered quadruples of points.  In degree 5 this is the
first arity where `A5` has two orientation orbits rather than a single orbit. -/
def orderedQuadrupleBoolAction (n : ℕ) : BoolAction where
  Ω := Fin n × Fin n × Fin n × Fin n
  K0 := DirectPerm n
  smul := fun σ x => (σ x.1, σ x.2.1, σ x.2.2.1, σ x.2.2.2)
  one_smul := by
    intro x
    rcases x with ⟨a, b, c, d⟩
    simp
  mul_smul := by
    intro σ τ x
    rcases x with ⟨a, b, c, d⟩
    simp [Equiv.Perm.coe_mul]

def orderedQuadrupleActOn {n : ℕ} (σ : DirectPerm n)
    (S : Finset (Fin n × Fin n × Fin n × Fin n)) :
    Finset (Fin n × Fin n × Fin n × Fin n) :=
  S.image (fun x => (σ x.1, σ x.2.1, σ x.2.2.1, σ x.2.2.2))

def A4_natural_direct : Subgroup (DirectPerm 4) :=
  alternatingGroup (Fin 4)

def A5_natural_direct : Subgroup (DirectPerm 5) :=
  alternatingGroup (Fin 5)

def A4_positiveTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  ((Finset.univ : Finset (DirectPerm 4)).filter
    (fun σ => Equiv.Perm.sign σ = 1)).image
      (fun σ => (σ 0, σ 1, σ 2))

def A5_positiveQuadruples : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  ((Finset.univ : Finset (DirectPerm 5)).filter
    (fun σ => Equiv.Perm.sign σ = 1)).image
      (fun σ => (σ 0, σ 1, σ 2, σ 3))

theorem A4_positiveTriples_card : A4_positiveTriples.card = 12 := by
  native_decide

theorem A5_positiveQuadruples_card : A5_positiveQuadruples.card = 60 := by
  native_decide

theorem A4_positiveTriples_smul_iff :
    ∀ σ : DirectPerm 4,
      orderedTripleActOn σ A4_positiveTriples = A4_positiveTriples ↔
        Equiv.Perm.sign σ = 1 := by
  native_decide

theorem A5_positiveQuadruples_smul_iff :
    ∀ σ : DirectPerm 5,
      orderedQuadrupleActOn σ A5_positiveQuadruples = A5_positiveQuadruples ↔
        Equiv.Perm.sign σ = 1 := by
  native_decide

theorem orderedTriple_stab_A4_positiveTriples_eq_A4 :
    (orderedTripleBoolAction 4).stab A4_positiveTriples = A4_natural_direct := by
  ext σ
  unfold A4_natural_direct
  rw [BoolAction.mem_stab, Equiv.Perm.mem_alternatingGroup]
  change orderedTripleActOn σ A4_positiveTriples = A4_positiveTriples ↔
    Equiv.Perm.sign σ = 1
  exact A4_positiveTriples_smul_iff σ

theorem orderedQuadruple_stab_A5_positiveQuadruples_eq_A5 :
    (orderedQuadrupleBoolAction 5).stab A5_positiveQuadruples = A5_natural_direct := by
  ext σ
  unfold A5_natural_direct
  rw [BoolAction.mem_stab, Equiv.Perm.mem_alternatingGroup]
  change orderedQuadrupleActOn σ A5_positiveQuadruples = A5_positiveQuadruples ↔
    Equiv.Perm.sign σ = 1
  exact A5_positiveQuadruples_smul_iff σ

def A4_positiveTripleLabel : HomLabel (orderedTripleBoolAction 4) :=
  ⟨A4_positiveTriples, A4_positiveTriples⟩

def A5_positiveQuadrupleLabel : HomLabel (orderedQuadrupleBoolAction 5) :=
  ⟨A5_positiveQuadruples, A5_positiveQuadruples⟩

theorem A4_positiveTripleLabel_stab_eq :
    LabelStab A4_positiveTripleLabel = A4_natural_direct := by
  unfold LabelStab A4_positiveTripleLabel
  rw [inf_idem]
  exact orderedTriple_stab_A4_positiveTriples_eq_A4

theorem A5_positiveQuadrupleLabel_stab_eq :
    LabelStab A5_positiveQuadrupleLabel = A5_natural_direct := by
  unfold LabelStab A5_positiveQuadrupleLabel
  rw [inf_idem]
  exact orderedQuadruple_stab_A5_positiveQuadruples_eq_A5

def A4_natural_directLocalData : LocalData (orderedTripleBoolAction 4) :=
  selfLocalData A4_natural_direct

def A5_natural_directLocalData : LocalData (orderedQuadrupleBoolAction 5) :=
  selfLocalData A5_natural_direct

theorem A4_natural_directLocalFactorNormalForm :
    LocalFactorNormalForm A4_natural_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedTripleBoolAction 4) A4_natural_direct

theorem A5_natural_directLocalFactorNormalForm :
    LocalFactorNormalForm A5_natural_directLocalData :=
  selfLocalData_LocalFactorNormalForm (BA := orderedQuadrupleBoolAction 5) A5_natural_direct

theorem A4_natural_directClassification5Way :
    Classification5Way A4_natural_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedTripleBoolAction 4)
    A4_natural_direct A4_positiveTriples
    orderedTriple_stab_A4_positiveTriples_eq_A4

theorem A5_natural_directClassification5Way :
    Classification5Way A5_natural_directLocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := orderedQuadrupleBoolAction 5)
    A5_natural_direct A5_positiveQuadruples
    orderedQuadruple_stab_A5_positiveQuadruples_eq_A5

theorem A4_natural_directOrbitalCutWitness :
    DirectOrbitalCutWitness A4_natural_direct := by
  exact ⟨orderedTripleBoolAction 4, A4_natural_directLocalData,
    A4_natural_directLocalFactorNormalForm, A4_natural_directClassification5Way⟩

theorem A5_natural_directOrbitalCutWitness :
    DirectOrbitalCutWitness A5_natural_direct := by
  exact ⟨orderedQuadrupleBoolAction 5, A5_natural_directLocalData,
    A5_natural_directLocalFactorNormalForm, A5_natural_directClassification5Way⟩

/-! ## Frobenius and PSL aliases already covered by the concrete labels. -/

abbrev F20_Frobenius : Subgroup (DirectPerm 5) := AGL15

abbrev F42_Frobenius : Subgroup (DirectPerm 7) := AGL17

theorem F20_Frobenius_directOrbitalCutWitness :
    DirectOrbitalCutWitness F20_Frobenius :=
  AGL15_directOrbitalCutWitness

theorem F42_Frobenius_directOrbitalCutWitness :
    DirectOrbitalCutWitness F42_Frobenius :=
  AGL17_directOrbitalCutWitness

abbrev PSL25_natural : Subgroup (DirectPerm 5) := A5_natural_direct

theorem PSL25_natural_directOrbitalCutWitness :
    DirectOrbitalCutWitness PSL25_natural :=
  A5_natural_directOrbitalCutWitness

/-! ## `PSL(2,7) ≃ GL(3,2)` via the Fano-plane action on seven points. -/

def directMaskSeq {n : ℕ} (m : ℕ) : BoolSeq n :=
  fun i => Nat.testBit m i.val

def directReserveOfMasks (n : ℕ) [NeZero n] (masks : List ℕ) :
    BSet (naturalBoolAction n) :=
  (masks.map (fun m => directMaskSeq (n := n) m)).toFinset

def directConcreteSmulSet {n : ℕ} (σ : DirectPerm n) (S : Finset (BoolSeq n)) :
    Finset (BoolSeq n) :=
  S.image (fun x => x.rightAct σ⁻¹)

/-- The seven Fano lines on the nonzero vectors of `F_2^3`, numbered
`1..7` and transported to `Fin 7` by subtracting one. -/
def FanoPlaneLines : BSet (naturalBoolAction 7) :=
  directReserveOfMasks 7 [7, 25, 97, 42, 82, 76, 52]

theorem FanoPlaneLines_card : FanoPlaneLines.card = 7 := by
  native_decide

def FanoPlaneGL32_set : Finset (DirectPerm 7) :=
  Finset.univ.filter
    (fun σ => directConcreteSmulSet σ FanoPlaneLines = FanoPlaneLines)

theorem FanoPlaneGL32_set_card : FanoPlaneGL32_set.card = 168 := by
  native_decide

/-- The degree-7 Fano-plane automorphism group.  This is the standard
permutation action of `GL(3,2)`, hence of the isomorphic group `PSL(2,7)`. -/
noncomputable def FanoPlaneGL32 : Subgroup (DirectPerm 7) :=
  (naturalBoolAction 7).stab FanoPlaneLines

theorem FanoPlaneGL32_mem_iff_set :
    ∀ σ : DirectPerm 7, σ ∈ FanoPlaneGL32 ↔ σ ∈ FanoPlaneGL32_set := by
  intro σ
  change (naturalBoolAction 7).smulSet σ FanoPlaneLines = FanoPlaneLines ↔
    σ ∈ FanoPlaneGL32_set
  change directConcreteSmulSet σ FanoPlaneLines = FanoPlaneLines ↔
    σ ∈ FanoPlaneGL32_set
  simp [FanoPlaneGL32_set]

theorem naturalBoolAction_stab_FanoPlaneLines_eq_GL32 :
    (naturalBoolAction 7).stab FanoPlaneLines = FanoPlaneGL32 :=
  rfl

noncomputable def FanoPlaneGL32_Label : HomLabel (naturalBoolAction 7) :=
  ⟨FanoPlaneLines, FanoPlaneLines⟩

theorem FanoPlaneGL32_Label_stab_eq :
    LabelStab FanoPlaneGL32_Label = FanoPlaneGL32 := by
  unfold LabelStab FanoPlaneGL32_Label FanoPlaneGL32
  rw [inf_idem]

noncomputable def FanoPlaneGL32_LocalData : LocalData (naturalBoolAction 7) :=
  selfLocalData FanoPlaneGL32

theorem FanoPlaneGL32_LocalFactorNormalForm :
    LocalFactorNormalForm FanoPlaneGL32_LocalData :=
  selfLocalData_LocalFactorNormalForm (BA := naturalBoolAction 7) FanoPlaneGL32

theorem FanoPlaneGL32_Classification5Way :
    Classification5Way FanoPlaneGL32_LocalData :=
  selfLocalData_Classification5Way_of_label_stab_eq (BA := naturalBoolAction 7)
    FanoPlaneGL32 FanoPlaneLines naturalBoolAction_stab_FanoPlaneLines_eq_GL32

theorem FanoPlaneGL32_directOrbitalCutWitness :
    DirectOrbitalCutWitness FanoPlaneGL32 := by
  exact ⟨naturalBoolAction 7, FanoPlaneGL32_LocalData,
    FanoPlaneGL32_LocalFactorNormalForm, FanoPlaneGL32_Classification5Way⟩

noncomputable abbrev PSL27_Fano : Subgroup (DirectPerm 7) := FanoPlaneGL32

theorem PSL27_Fano_directOrbitalCutWitness :
    DirectOrbitalCutWitness PSL27_Fano :=
  FanoPlaneGL32_directOrbitalCutWitness

/-! Axiom-audit sentinels for the new direct certificates. -/

#print axioms C3_regular_directOrbitalCutWitness
#print axioms C4_regular_directOrbitalCutWitness
#print axioms C5_regular_directOrbitalCutWitness
#print axioms C6_regular_directOrbitalCutWitness
#print axioms A4_natural_directOrbitalCutWitness
#print axioms A5_natural_directOrbitalCutWitness
#print axioms FanoPlaneGL32_set_card
#print axioms PSL27_Fano_directOrbitalCutWitness

end PermGroupBoolean.Q2nono
