import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.CommonPunctureOrbitParametrization

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

/-- Five literal owners for the top-corner private detector compiler. -/
inductive TopCornerOwner : Type
  | northWest
  | northEast
  | southWest
  | southEast
  | center
  deriving DecidableEq, Fintype

abbrev BitVec := BoolSeq 4

def bitvec (b0 b1 b2 b3 : Bool) : BitVec := fun i =>
  if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3

@[simp] theorem bitvec_apply_zero (b0 b1 b2 b3 : Bool) :
    bitvec b0 b1 b2 b3 0 = b0 := by
  simp [bitvec]

@[simp] theorem bitvec_apply_one (b0 b1 b2 b3 : Bool) :
    bitvec b0 b1 b2 b3 1 = b1 := by
  simp [bitvec]

@[simp] theorem bitvec_apply_two (b0 b1 b2 b3 : Bool) :
    bitvec b0 b1 b2 b3 2 = b2 := by
  simp [bitvec]

@[simp] theorem bitvec_apply_three (b0 b1 b2 b3 : Bool) :
    bitvec b0 b1 b2 b3 3 = b3 := by
  simp [bitvec]

/-- Literal private writer assigned to each owner. -/
def privateWriter : TopCornerOwner → BitVec
  | .northWest => bitvec true false true false
  | .northEast => bitvec false true false true
  | .southWest => bitvec false false true true
  | .southEast => bitvec true true false false
  | .center => bitvec true true true true

/-- Literal private detection source for each owner. -/
def privateSource : TopCornerOwner → BitVec
  | .northWest => bitvec true false false false
  | .northEast => bitvec false true false false
  | .southWest => bitvec false false false false
  | .southEast => bitvec false false true false
  | .center => bitvec true true false false

theorem privateWriter_ne_zero (o : TopCornerOwner) :
    privateWriter o ≠ BoolSeq.zero := by
  cases o <;> decide

/-- Pairwise writer privacy and source privacy: different owners have distinct
writers and distinct private detector coordinates. -/
theorem pairwise_writer_privacy :
    Pairwise (fun o₁ o₂ : TopCornerOwner =>
      privateWriter o₁ ≠ privateWriter o₂ ∧ privateSource o₁ ≠ privateSource o₂) := by
  intro o₁ o₂ hne
  cases o₁ <;> cases o₂ <;> simp at hne <;> decide

/-- The two active axes used to expose the public `Ω`. -/
def Ω : Finset (Fin 4) := {0, 1}

theorem mem_Ω_iff (i : Fin 4) : i ∈ Ω ↔ i = 0 ∨ i = 1 := by
  simp [Ω]

theorem Ω_card : Ω.card = 2 := by
  decide

/-- Active-axis toggle literals. -/
def activeToggle (i : Fin 4) : BitVec :=
  if i = 0 then privateWriter .northWest else privateWriter .northEast

/-- Frozen destination-orbit toggle for non-active axes. -/
def frozenToggle (i : Fin 4) : BitVec :=
  if i = 2 then privateWriter .center else privateWriter .southEast

/-- Public destination toggle table: active axes read from `activeToggle`,
all non-active axes are frozen. -/
def destinationToggle (i : Fin 4) : BitVec :=
  if i ∈ Ω then activeToggle i else frozenToggle i

theorem destinationToggle_of_mem_Ω {i : Fin 4} (hi : i ∈ Ω) :
    destinationToggle i = activeToggle i := by
  simp [destinationToggle, hi]

theorem destinationToggle_of_not_mem_Ω {i : Fin 4} (hi : i ∉ Ω) :
    destinationToggle i = frozenToggle i := by
  simp [destinationToggle, hi]

theorem destinationToggle_nonzero (i : Fin 4) :
    destinationToggle i ≠ BoolSeq.zero := by
  by_cases hi : i ∈ Ω
  · rw [destinationToggle_of_mem_Ω hi]
    by_cases h0 : i = 0
    · simp [activeToggle, h0, privateWriter_ne_zero]
    · simp [activeToggle, h0, privateWriter_ne_zero]
  · rw [destinationToggle_of_not_mem_Ω hi]
    by_cases h2 : i = 2
    · simp [frozenToggle, h2, privateWriter_ne_zero]
    · simp [frozenToggle, h2, privateWriter_ne_zero]

/-- Base group used by the compiler construction. -/
def G : Subgroup (Equiv.Perm (Fin 4)) := ⊥

/-- Toggle map viewed as a constant map on `BoolSeq 4`. -/
def toggleMap (i : Fin 4) : BitVec → BitVec := fun _ => destinationToggle i

theorem toggleMap_nonzero (i : Fin 4) (x : BitVec) :
    toggleMap i x ≠ BoolSeq.zero :=
  destinationToggle_nonzero i

theorem toggleMap_isGMap (i : Fin 4) : IsGMap G (toggleMap i) := by
  intro σ hσ x
  have hσ' : σ = 1 := by simpa [G] using hσ
  subst hσ'
  simp [toggleMap]

/-- Owner readout from two active axes (`0`,`1`) plus a frozen fallback branch. -/
def ownerOf (x : BitVec) : TopCornerOwner :=
  if x 0 then
    if x 1 then .center else .northWest
  else
    if x 1 then .northEast
    else if x 2 then .southEast else .southWest

/-- The compiled transition function. -/
def compiledFun (x : BitVec) : BitVec :=
  privateWriter (ownerOf x)

/-- Explicit apply/toggle formula exposing active/frozen branches. -/
theorem compiledFun_apply_toggle_formula (x : BitVec) :
    compiledFun x =
      if x 0 then
        if x 1 then destinationToggle 2 else destinationToggle 0
      else
        if x 1 then destinationToggle 1
        else if x 2 then destinationToggle 3 else privateWriter .southWest := by
  by_cases hx0 : x 0
  · by_cases hx1 : x 1
    · simp [compiledFun, ownerOf, hx0, hx1, destinationToggle, Ω, frozenToggle]
    · simp [compiledFun, ownerOf, hx0, hx1, destinationToggle, Ω, activeToggle]
  · by_cases hx1 : x 1
    · simp [compiledFun, ownerOf, hx0, hx1, destinationToggle, Ω, activeToggle]
    · by_cases hx2 : x 2
      · simp [compiledFun, ownerOf, hx0, hx1, hx2, destinationToggle, Ω, frozenToggle]
      · simp [compiledFun, ownerOf, hx0, hx1, hx2]

theorem compiledFun_nonzero (x : BitVec) :
    compiledFun x ≠ BoolSeq.zero := by
  simpa [compiledFun] using privateWriter_ne_zero (ownerOf x)

/-- Concrete compiler output as a bundled nowhere-zero `G`-map. -/
def compiledMap : NowhereZeroGMap G where
  toFun := compiledFun
  isGMap := by
    intro σ hσ x
    have hσ' : σ = 1 := by simpa [G] using hσ
    subst hσ'
    simp [compiledFun]
  nowhereZero := compiledFun_nonzero

/-- Five literal boundary equations from the compiler data. -/
theorem boundary_northWest :
    compiledMap.toFun (privateSource .northWest) = privateWriter .northWest := by
  simp [compiledMap, compiledFun, ownerOf, privateSource]

theorem boundary_northEast :
    compiledMap.toFun (privateSource .northEast) = privateWriter .northEast := by
  simp [compiledMap, compiledFun, ownerOf, privateSource]

theorem boundary_southWest :
    compiledMap.toFun (privateSource .southWest) = privateWriter .southWest := by
  simp [compiledMap, compiledFun, ownerOf, privateSource]

theorem boundary_southEast :
    compiledMap.toFun (privateSource .southEast) = privateWriter .southEast := by
  simp [compiledMap, compiledFun, ownerOf, privateSource]

theorem boundary_center :
    compiledMap.toFun (privateSource .center) = privateWriter .center := by
  simp [compiledMap, compiledFun, ownerOf, privateSource]

/-- Per-owner subgroup used for packet-avoidance checks. -/
def H : TopCornerOwner → Subgroup (Equiv.Perm (Fin 4))
  | .northWest => Subgroup.closure ({Equiv.swap (0 : Fin 4) 1} : Set (Equiv.Perm (Fin 4)))
  | .northEast => Subgroup.closure ({Equiv.swap (1 : Fin 4) 2} : Set (Equiv.Perm (Fin 4)))
  | .southWest => Subgroup.closure ({Equiv.swap (0 : Fin 4) 3} : Set (Equiv.Perm (Fin 4)))
  | .southEast => Subgroup.closure ({Equiv.swap (2 : Fin 4) 3} : Set (Equiv.Perm (Fin 4)))
  | .center => Subgroup.closure ({Equiv.swap (1 : Fin 4) 3} : Set (Equiv.Perm (Fin 4)))

def ownerSigma : TopCornerOwner → Equiv.Perm (Fin 4)
  | .northWest => Equiv.swap (0 : Fin 4) 1
  | .northEast => Equiv.swap (1 : Fin 4) 2
  | .southWest => Equiv.swap (0 : Fin 4) 3
  | .southEast => Equiv.swap (2 : Fin 4) 3
  | .center => Equiv.swap (1 : Fin 4) 3

theorem ownerSigma_mem_H (o : TopCornerOwner) :
    ownerSigma o ∈ H o := by
  cases o <;> exact Subgroup.subset_closure (by simp [ownerSigma])

theorem northWest_transport_mismatch :
    compiledMap.toFun ((privateSource .northWest).rightAct (ownerSigma .northWest)) ≠
      (privateWriter .northWest).rightAct (ownerSigma .northWest) := by
  decide

theorem northEast_transport_mismatch :
    compiledMap.toFun ((privateSource .northEast).rightAct (ownerSigma .northEast)) ≠
      (privateWriter .northEast).rightAct (ownerSigma .northEast) := by
  decide

theorem southWest_transport_mismatch :
    compiledMap.toFun ((privateSource .southWest).rightAct (ownerSigma .southWest)) ≠
      (privateWriter .southWest).rightAct (ownerSigma .southWest) := by
  decide

theorem southEast_transport_mismatch :
    compiledMap.toFun ((privateSource .southEast).rightAct (ownerSigma .southEast)) ≠
      (privateWriter .southEast).rightAct (ownerSigma .southEast) := by
  decide

theorem center_transport_mismatch :
    compiledMap.toFun ((privateSource .center).rightAct (ownerSigma .center)) ≠
      (privateWriter .center).rightAct (ownerSigma .center) := by
  decide

theorem not_isGMap_H_northWest :
    ¬ IsGMap (H .northWest) compiledMap.toFun := by
  intro hG
  have hEq :=
    hG (ownerSigma .northWest) (ownerSigma_mem_H .northWest) (privateSource .northWest)
  exact northWest_transport_mismatch (by simpa [boundary_northWest] using hEq)

theorem not_isGMap_H_northEast :
    ¬ IsGMap (H .northEast) compiledMap.toFun := by
  intro hG
  have hEq :=
    hG (ownerSigma .northEast) (ownerSigma_mem_H .northEast) (privateSource .northEast)
  exact northEast_transport_mismatch (by simpa [boundary_northEast] using hEq)

theorem not_isGMap_H_southWest :
    ¬ IsGMap (H .southWest) compiledMap.toFun := by
  intro hG
  have hEq :=
    hG (ownerSigma .southWest) (ownerSigma_mem_H .southWest) (privateSource .southWest)
  exact southWest_transport_mismatch (by simpa [boundary_southWest] using hEq)

theorem not_isGMap_H_southEast :
    ¬ IsGMap (H .southEast) compiledMap.toFun := by
  intro hG
  have hEq :=
    hG (ownerSigma .southEast) (ownerSigma_mem_H .southEast) (privateSource .southEast)
  exact southEast_transport_mismatch (by simpa [boundary_southEast] using hEq)

theorem not_isGMap_H_center :
    ¬ IsGMap (H .center) compiledMap.toFun := by
  intro hG
  have hEq :=
    hG (ownerSigma .center) (ownerSigma_mem_H .center) (privateSource .center)
  exact center_transport_mismatch (by simpa [boundary_center] using hEq)

/-- Packet-avoidance endpoint: the compiled map avoids all five owner events. -/
theorem packetAvoidance_endpoint :
    ∀ o : TopCornerOwner, ¬ IsGMap (H o) compiledMap.toFun := by
  intro o
  cases o
  · exact not_isGMap_H_northWest
  · exact not_isGMap_H_northEast
  · exact not_isGMap_H_southWest
  · exact not_isGMap_H_southEast
  · exact not_isGMap_H_center

/-- Optional external certificate endpoint: only with a caller-provided cover
certificate on additional symmetries do we obtain the stronger subgroup
containment conclusion.  The certificate does not assume `Sym = G`; instead it
states that any strict intermediate subgroup inside `Sym compiledMap` must
already contain one owner packet subgroup. -/
def ExternalOwnerCoverCertificate : Prop :=
  ∀ K : Subgroup (Equiv.Perm (Fin 4)),
    G < K →
    K ≤ Sym compiledMap.toFun →
    ∃ o : TopCornerOwner, H o ≤ K

/-- External-certificate exact-symmetry endpoint:
if every strict intermediate subgroup between `G` and `Sym compiledMap` covers
some owner subgroup `H o`, then packet-avoidance forces `Sym compiledMap = G`. -/
theorem external_certificate_exact_symmetry_endpoint
    (hCert : ExternalOwnerCoverCertificate) :
    Sym compiledMap.toFun = G := by
  have hGleSym : G ≤ Sym compiledMap.toFun := IsGMap.le_Sym compiledMap.isGMap
  have hNotLt : ¬ G < Sym compiledMap.toFun := by
    intro hLt
    rcases hCert (Sym compiledMap.toFun) hLt (le_rfl : Sym compiledMap.toFun ≤ Sym compiledMap.toFun) with
      ⟨o, ho⟩
    have hSymMap : IsGMap (Sym compiledMap.toFun) compiledMap.toFun :=
      isGMap_Sym compiledMap.toFun
    have hOwnerMap : IsGMap (H o) compiledMap.toFun := by
      intro σ hσ x
      exact hSymMap σ (ho hσ) x
    exact (packetAvoidance_endpoint o) hOwnerMap
  have hSymLeG : Sym compiledMap.toFun ≤ G := by
    by_contra hNotLe
    have hNe : G ≠ Sym compiledMap.toFun := by
      intro hEq
      apply hNotLe
      simpa [hEq]
    exact hNotLt (lt_of_le_of_ne hGleSym hNe)
  exact le_antisymm hSymLeG hGleSym

end PermGroupBoolean.Q2fpf
