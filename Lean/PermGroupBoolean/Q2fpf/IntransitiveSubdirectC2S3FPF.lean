import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2nono.StructuralComposition_Product
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import PermGroupBoolean.Q2fpf.FiniteCerts.RegularCyclic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BoolSeq
open BooleanQ2.StructuralProduct
open PermGroupBoolean.Q2fpf.FiniteCerts

noncomputable section

abbrev Perm2 := Equiv.Perm (Fin 2)
abbrev Perm3 := Equiv.Perm (Fin 3)
abbrev Perm5 := Equiv.Perm (Fin 5)

abbrev uPoint (s : Fin 2) : Fin 5 := Fin.castAdd 3 s
abbrev vPoint (j : Fin 3) : Fin 5 := Fin.natAdd 2 j

def isUPoint (i : Fin 5) : Prop := ∃ s : Fin 2, uPoint s = i
def isVPoint (i : Fin 5) : Prop := ∃ j : Fin 3, vPoint j = i

def intransitiveSubdirectC2S3Ambient : Subgroup Perm5 :=
  (⊤ : Subgroup Perm2).blockDiag (⊤ : Subgroup Perm3)

def bitSign (s : Fin 2) : ℤˣ := if s = 0 then 1 else -1

def unitToPerm2 (u : ℤˣ) : Perm2 :=
  if u = 1 then 1 else Equiv.swap 0 1

@[simp] theorem unitToPerm2_one : unitToPerm2 1 = (1 : Perm2) := by
  simp [unitToPerm2]

@[simp] theorem unitToPerm2_negOne : unitToPerm2 (-1) = Equiv.swap 0 1 := by
  simp [unitToPerm2]

theorem unitToPerm2_mul (u v : ℤˣ) :
    unitToPerm2 (u * v) = unitToPerm2 u * unitToPerm2 v := by
  rcases Int.units_eq_one_or u with hu | hu <;>
    rcases Int.units_eq_one_or v with hv | hv <;>
    simp [unitToPerm2, hu, hv]

def unitToPerm2Hom : ℤˣ →* Perm2 where
  toFun := unitToPerm2
  map_one' := unitToPerm2_one
  map_mul' := unitToPerm2_mul

def signToPerm2Hom : Perm3 →* Perm2 :=
  unitToPerm2Hom.comp Equiv.Perm.sign

def signedBlockPerm (τ : Perm3) : Perm5 :=
  blockDiagPerm (m := 2) (n := 3) (signToPerm2Hom τ) τ

def signedBlockHom : Perm3 →* Perm5 :=
  (blockDiagHom 2 3).comp (signToPerm2Hom.prod (MonoidHom.id Perm3))

@[simp] theorem signedBlockHom_eq_blockDiagPerm (τ : Perm3) :
    signedBlockHom τ = blockDiagPerm (m := 2) (n := 3) (signToPerm2Hom τ) τ := rfl

def intransitiveSubdirectC2S3Group : Subgroup Perm5 :=
  signedBlockHom.range

theorem intransitiveSubdirectC2S3Group_le_ambient :
    intransitiveSubdirectC2S3Group ≤ intransitiveSubdirectC2S3Ambient := by
  intro σ hσ
  rcases hσ with ⟨τ, rfl⟩
  rw [intransitiveSubdirectC2S3Ambient, mem_blockDiag_iff]
  exact ⟨signToPerm2Hom τ, trivial, τ, trivial, rfl⟩

/-- The positive orientation cycle `0 ↦ 1 ↦ 2 ↦ 0`, written as a
product of transpositions so its action and sign simplify structurally. -/
def vCycle : Perm3 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The inverse orientation cycle `0 ↦ 2 ↦ 1 ↦ 0`. -/
def vCycleRev : Perm3 := Equiv.swap 0 1 * Equiv.swap 0 2

def piBySignAndZeroImage (s : Fin 2) (j : Fin 3) : Perm3 :=
  match s, j with
  | 0, 0 => 1
  | 0, 1 => vCycle
  | 0, 2 => vCycleRev
  | 1, 0 => Equiv.swap 1 2
  | 1, 1 => Equiv.swap 0 1
  | 1, 2 => Equiv.swap 0 2

@[simp] theorem piBySignAndZeroImage_apply_zero (s : Fin 2) (j : Fin 3) :
    piBySignAndZeroImage s j 0 = j := by
  fin_cases s <;> fin_cases j <;>
    simp [piBySignAndZeroImage, vCycle, vCycleRev, Equiv.swap_apply_def]

@[simp] theorem piBySignAndZeroImage_sign (s : Fin 2) (j : Fin 3) :
    Equiv.Perm.sign (piBySignAndZeroImage s j) = bitSign s := by
  fin_cases s <;> fin_cases j <;>
    simp [piBySignAndZeroImage, bitSign, vCycle, vCycleRev]

def tableTarget (s : Fin 2) (j : Fin 3) : Fin 3 :=
  piBySignAndZeroImage s j 1

theorem tableTarget_values :
    (tableTarget 0 0 = 1) ∧
    (tableTarget 0 1 = 2) ∧
    (tableTarget 0 2 = 0) ∧
    (tableTarget 1 0 = 2) ∧
    (tableTarget 1 1 = 0) ∧
    (tableTarget 1 2 = 1) := by
  simp [tableTarget, piBySignAndZeroImage, vCycle, vCycleRev, Equiv.swap_apply_def]

def crossPairRow (s : Fin 2) (j : Fin 3) : BoolSeq 5 :=
  fun i => decide (i = uPoint s ∨ i = vPoint j)

def vSingletonRow (j : Fin 3) : BoolSeq 5 :=
  fun i => decide (i = vPoint j)

theorem crossPairRow_eq_cyclicPair (s : Fin 2) (j : Fin 3) :
    crossPairRow s j = cyclicPair (uPoint s) (vPoint j) := by
  funext i
  simp [crossPairRow, cyclicPair]

theorem vSingletonRow_eq_singleton (j : Fin 3) :
    vSingletonRow j = regularCyclic_singleton (vPoint j) := by
  funext i
  simp [vSingletonRow, regularCyclic_singleton]

def crossPairFamily : Set (BoolSeq 5) :=
  {x | ∃ p : Fin 2 × Fin 3, x = crossPairRow p.1 p.2}

theorem uPoint_ne_vPoint (s : Fin 2) (j : Fin 3) :
    uPoint s ≠ vPoint j := by
  intro h
  have hval : (uPoint s : Fin 5).val = (vPoint j : Fin 5).val := congrArg Fin.val h
  have hslt : (uPoint s : Fin 5).val < 2 := by
    simpa [uPoint]
  have hvge : 2 ≤ (vPoint j : Fin 5).val := by
    simpa [vPoint]
  omega

theorem uPoint_injective : Function.Injective uPoint := by
  intro s t h
  apply Fin.ext
  simpa [uPoint] using congrArg Fin.val h

theorem vPoint_injective : Function.Injective vPoint := by
  intro j k h
  apply Fin.ext
  simpa [vPoint] using congrArg Fin.val h

@[simp] theorem crossPairRow_uPoint (s s' : Fin 2) (j : Fin 3) :
    crossPairRow s j (uPoint s') = decide (s' = s) := by
  by_cases hs : s' = s
  · subst hs
    simp [crossPairRow]
  · have huv : uPoint s' ≠ vPoint j := by
      exact uPoint_ne_vPoint s' j
    have huu : uPoint s' ≠ uPoint s := by
      intro hEq
      exact hs (uPoint_injective hEq)
    simp [crossPairRow, hs, huv, huu]

@[simp] theorem crossPairRow_vPoint (s : Fin 2) (j j' : Fin 3) :
    crossPairRow s j (vPoint j') = decide (j' = j) := by
  by_cases hj : j' = j
  · subst hj
    simp [crossPairRow]
  · have huv : vPoint j' ≠ uPoint s := by
      intro h
      exact uPoint_ne_vPoint s j' h.symm
    have hvv : vPoint j' ≠ vPoint j := by
      intro hEq
      exact hj (vPoint_injective hEq)
    simp [crossPairRow, hj, huv, hvv]

@[simp] theorem vSingletonRow_vPoint (j j' : Fin 3) :
    vSingletonRow j (vPoint j') = decide (j' = j) := by
  by_cases hj : j' = j
  · subst hj
    simp [vSingletonRow]
  · have hvv : vPoint j' ≠ vPoint j := by
      intro hEq
      exact hj (vPoint_injective hEq)
    simp [vSingletonRow, hj, hvv]

@[simp] theorem vSingletonRow_uPoint (j : Fin 3) (s : Fin 2) :
    vSingletonRow j (uPoint s) = false := by
  have hne : uPoint s ≠ vPoint j := uPoint_ne_vPoint s j
  simp [vSingletonRow, hne]

theorem crossPairRow_injective
    {s s' : Fin 2} {j j' : Fin 3}
    (h : crossPairRow s j = crossPairRow s' j') :
    s = s' ∧ j = j' := by
  have hsEval := congrFun h (uPoint s)
  have hjEval := congrFun h (vPoint j)
  have hs' : decide (s = s') = true := by
    simpa [crossPairRow_uPoint] using hsEval
  have hj' : decide (j = j') = true := by
    simpa [crossPairRow_vPoint] using hjEval
  exact ⟨decide_eq_true_iff.mp hs', decide_eq_true_iff.mp hj'⟩

theorem crossPairFamily_mem_iff (x : BoolSeq 5) :
    x ∈ crossPairFamily ↔ ∃ s : Fin 2, ∃ j : Fin 3, x = crossPairRow s j := by
  constructor
  · intro hx
    rcases hx with ⟨⟨s, j⟩, rfl⟩
    exact ⟨s, j, rfl⟩
  · rintro ⟨s, j, rfl⟩
    exact ⟨(s, j), rfl⟩

def intransitiveSubdirectC2S3Map : BoolSeq 5 → BoolSeq 5 := by
  classical
  intro x
  exact
    if hx : x ∈ crossPairFamily then
      let p : Fin 2 × Fin 3 := Classical.choose hx
      vSingletonRow (tableTarget p.1 p.2)
    else
      x.complement

theorem map_crossPairRow (s : Fin 2) (j : Fin 3) :
    intransitiveSubdirectC2S3Map (crossPairRow s j) =
      vSingletonRow (tableTarget s j) := by
  classical
  have hx : crossPairRow s j ∈ crossPairFamily := by
    exact (crossPairFamily_mem_iff _).2 ⟨s, j, rfl⟩
  have hspec := Classical.choose_spec hx
  have hp : Classical.choose hx = (s, j) := by
    rcases crossPairRow_injective hspec with ⟨hs, hj⟩
    exact Prod.ext hs.symm hj.symm
  simp [intransitiveSubdirectC2S3Map, hx, hp]

theorem map_of_not_crossPair {x : BoolSeq 5} (hx : x ∉ crossPairFamily) :
    intransitiveSubdirectC2S3Map x = x.complement := by
  classical
  simp [intransitiveSubdirectC2S3Map, hx]

theorem vSingletonRow_ne_crossPairRow_complement (s : Fin 2) (j : Fin 3) :
    vSingletonRow (tableTarget s j) ≠ (crossPairRow s j).complement := by
  let s' : Fin 2 := 1 - s
  have hs' : s' ≠ s := by
    fin_cases s <;> simp [s']
  intro h
  have hEval := congrFun h (uPoint s')
  have hCross : crossPairRow s j (uPoint s') = false := by
    have : decide (s' = s) = false := by
      exact decide_eq_false_iff_not.mpr hs'
    simpa [crossPairRow_uPoint] using this
  have hComp : (crossPairRow s j).complement (uPoint s') = true := by
    simp [BoolSeq.complement, hCross]
  have hFalse : (crossPairRow s j).complement (uPoint s') = false := by
    simpa [vSingletonRow_uPoint] using hEval
  have hcontra : false = true := by simpa [hFalse] using hComp
  exact Bool.false_ne_true hcontra

theorem crossPair_iff_map_ne_complement (x : BoolSeq 5) :
    x ∈ crossPairFamily ↔ intransitiveSubdirectC2S3Map x ≠ x.complement := by
  constructor
  · intro hx
    rcases (crossPairFamily_mem_iff x).1 hx with ⟨s, j, rfl⟩
    simpa [map_crossPairRow] using vSingletonRow_ne_crossPairRow_complement s j
  · intro hx
    by_contra hx'
    exact hx (by simpa [map_of_not_crossPair hx'])

theorem rightAct_injective5 (σ : Perm5) :
    Function.Injective (fun x : BoolSeq 5 => x.rightAct σ) := by
  intro x y hxy
  have h := congrArg (fun z => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

theorem crossPairFamily_rightAct_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map)
    {x : BoolSeq 5}
    (hx : x ∈ crossPairFamily) :
    x.rightAct σ ∈ crossPairFamily := by
  by_contra hxσ
  have hxneq : intransitiveSubdirectC2S3Map x ≠ x.complement :=
    (crossPair_iff_map_ne_complement x).1 hx
  have hEq1 : intransitiveSubdirectC2S3Map (x.rightAct σ) = (x.rightAct σ).complement := by
    by_contra hneq'
    exact hxσ ((crossPair_iff_map_ne_complement (x.rightAct σ)).2 hneq')
  have hcomm := hσ x
  have hEq2 :
      (intransitiveSubdirectC2S3Map x).rightAct σ = (x.complement).rightAct σ := by
    simpa [hEq1, complement_rightAct] using hcomm.symm
  exact hxneq (rightAct_injective5 σ hEq2)

theorem crossPairFamily_rightAct_iff_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map)
    (x : BoolSeq 5) :
    x ∈ crossPairFamily ↔ x.rightAct σ ∈ crossPairFamily := by
  constructor
  · intro hx
    exact crossPairFamily_rightAct_of_mem_Sym hσ hx
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym intransitiveSubdirectC2S3Map := (Sym _).inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ crossPairFamily :=
      crossPairFamily_rightAct_of_mem_Sym hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

def hasThreeIncidents (i : Fin 5) : Prop :=
  ∃ x1 x2 x3 : BoolSeq 5,
    x1 ∈ crossPairFamily ∧ x2 ∈ crossPairFamily ∧ x3 ∈ crossPairFamily ∧
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
    x1 i = true ∧ x2 i = true ∧ x3 i = true

theorem hasThreeIncidents_uPoint (s : Fin 2) : hasThreeIncidents (uPoint s) := by
  refine ⟨crossPairRow s 0, crossPairRow s 1, crossPairRow s 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (crossPairFamily_mem_iff _).2 ⟨s, 0, rfl⟩
  · exact (crossPairFamily_mem_iff _).2 ⟨s, 1, rfl⟩
  · exact (crossPairFamily_mem_iff _).2 ⟨s, 2, rfl⟩
  · intro h
    have hj := (crossPairRow_injective h).2
    have h01 : (0 : Fin 3) ≠ 1 := by
      intro h01eq
      have hval : (0 : ℕ) = 1 := by simpa using congrArg Fin.val h01eq
      omega
    exact h01 hj
  · intro h
    have hj := (crossPairRow_injective h).2
    have h02 : (0 : Fin 3) ≠ 2 := by
      intro h02eq
      have hval : (0 : ℕ) = 2 := by simpa using congrArg Fin.val h02eq
      omega
    exact h02 hj
  · intro h
    have hj := (crossPairRow_injective h).2
    have h12 : (1 : Fin 3) ≠ 2 := by
      intro h12eq
      have hval : (1 : ℕ) = 2 := by simpa using congrArg Fin.val h12eq
      omega
    exact h12 hj
  · simp [crossPairRow_uPoint]
  · simp [crossPairRow_uPoint]
  · simp [crossPairRow_uPoint]

theorem not_hasThreeIncidents_vPoint (j : Fin 3) : ¬ hasThreeIncidents (vPoint j) := by
  intro h
  rcases h with ⟨x1, x2, x3, hx1, hx2, hx3, h12, h13, h23, hx1j, hx2j, hx3j⟩
  rcases (crossPairFamily_mem_iff _).1 hx1 with ⟨s1, j1, rfl⟩
  rcases (crossPairFamily_mem_iff _).1 hx2 with ⟨s2, j2, rfl⟩
  rcases (crossPairFamily_mem_iff _).1 hx3 with ⟨s3, j3, rfl⟩
  have hj1 : j1 = j := by
    have : decide (j = j1) = true := by simpa [crossPairRow_vPoint] using hx1j
    exact (decide_eq_true_iff.mp this).symm
  have hj2 : j2 = j := by
    have : decide (j = j2) = true := by simpa [crossPairRow_vPoint] using hx2j
    exact (decide_eq_true_iff.mp this).symm
  have hj3 : j3 = j := by
    have : decide (j = j3) = true := by simpa [crossPairRow_vPoint] using hx3j
    exact (decide_eq_true_iff.mp this).symm
  subst hj1; subst hj2; subst hj3
  have hs12 : s1 ≠ s2 := by
    intro hs
    apply h12
    subst hs
    rfl
  have hs13 : s1 ≠ s3 := by
    intro hs
    apply h13
    subst hs
    rfl
  have hs23 : s2 ≠ s3 := by
    intro hs
    apply h23
    subst hs
    rfl
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> simp at hs12 hs13 hs23

theorem isUPoint_iff_hasThreeIncidents (i : Fin 5) :
    isUPoint i ↔ hasThreeIncidents i := by
  fin_cases i
  · constructor
    · intro _
      simpa [uPoint] using hasThreeIncidents_uPoint (0 : Fin 2)
    · intro _
      exact ⟨0, rfl⟩
  · constructor
    · intro _
      simpa [uPoint] using hasThreeIncidents_uPoint (1 : Fin 2)
    · intro _
      exact ⟨1, rfl⟩
  · constructor
    · rintro ⟨s, hs⟩
      exact (uPoint_ne_vPoint s 0 (by simpa [uPoint, vPoint] using hs)).elim
    · intro h
      simpa [vPoint] using (not_hasThreeIncidents_vPoint (0 : Fin 3) h)
  · constructor
    · rintro ⟨s, hs⟩
      exact (uPoint_ne_vPoint s 1 (by simpa [uPoint, vPoint] using hs)).elim
    · intro h
      simpa [vPoint] using (not_hasThreeIncidents_vPoint (1 : Fin 3) h)
  · constructor
    · rintro ⟨s, hs⟩
      exact (uPoint_ne_vPoint s 2 (by simpa [uPoint, vPoint] using hs)).elim
    · intro h
      simpa [vPoint] using (not_hasThreeIncidents_vPoint (2 : Fin 3) h)

theorem hasThreeIncidents_image_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map)
    {i : Fin 5}
    (hi : hasThreeIncidents i) :
    hasThreeIncidents (σ i) := by
  rcases hi with ⟨x1, x2, x3, hx1, hx2, hx3, h12, h13, h23, hx1i, hx2i, hx3i⟩
  let y1 := x1.rightAct σ⁻¹
  let y2 := x2.rightAct σ⁻¹
  let y3 := x3.rightAct σ⁻¹
  refine ⟨y1, y2, y3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hσinv : σ⁻¹ ∈ Sym intransitiveSubdirectC2S3Map := (Sym _).inv_mem hσ
    exact crossPairFamily_rightAct_of_mem_Sym hσinv hx1
  · have hσinv : σ⁻¹ ∈ Sym intransitiveSubdirectC2S3Map := (Sym _).inv_mem hσ
    exact crossPairFamily_rightAct_of_mem_Sym hσinv hx2
  · have hσinv : σ⁻¹ ∈ Sym intransitiveSubdirectC2S3Map := (Sym _).inv_mem hσ
    exact crossPairFamily_rightAct_of_mem_Sym hσinv hx3
  · intro hEq
    apply h12
    exact rightAct_injective5 σ⁻¹ hEq
  · intro hEq
    apply h13
    exact rightAct_injective5 σ⁻¹ hEq
  · intro hEq
    apply h23
    exact rightAct_injective5 σ⁻¹ hEq
  · dsimp [y1]
    simpa [BoolSeq.rightAct_apply] using (show x1 i = true by simpa using hx1i)
  · dsimp [y2]
    simpa [BoolSeq.rightAct_apply] using (show x2 i = true by simpa using hx2i)
  · dsimp [y3]
    simpa [BoolSeq.rightAct_apply] using (show x3 i = true by simpa using hx3i)

theorem isUPoint_image_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map)
    {i : Fin 5}
    (hi : isUPoint i) :
    isUPoint (σ i) := by
  have h3 : hasThreeIncidents i := (isUPoint_iff_hasThreeIncidents i).1 hi
  have h3' : hasThreeIncidents (σ i) := hasThreeIncidents_image_of_mem_Sym hσ h3
  exact (isUPoint_iff_hasThreeIncidents (σ i)).2 h3'

theorem isUPoint_image_iff_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map)
    (i : Fin 5) :
    isUPoint i ↔ isUPoint (σ i) := by
  constructor
  · intro hi
    exact isUPoint_image_of_mem_Sym hσ hi
  · intro hi
    have hσinv : σ⁻¹ ∈ Sym intransitiveSubdirectC2S3Map := (Sym _).inv_mem hσ
    have hback : isUPoint (σ⁻¹ (σ i)) := isUPoint_image_of_mem_Sym hσinv hi
    simpa using hback

theorem leftBlockIndicator_eq_true_iff_isUPoint (i : Fin 5) :
    leftBlockIndicator 2 3 i = true ↔ isUPoint i := by
  constructor
  · intro hi
    exact (leftBlockIndicator_eq_true_iff (m := 2) (n := 3) i).1 hi
  · rintro ⟨s, hs⟩
    exact (leftBlockIndicator_eq_true_iff (m := 2) (n := 3) i).2 ⟨s, hs⟩

theorem leftBlockIndicator_rightAct_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map) :
    (leftBlockIndicator 2 3).rightAct σ = leftBlockIndicator 2 3 := by
  funext i
  by_cases hi : isUPoint i
  · have hσi : isUPoint (σ i) := (isUPoint_image_iff_of_mem_Sym hσ i).1 hi
    have hL : leftBlockIndicator 2 3 (σ i) = true :=
      (leftBlockIndicator_eq_true_iff_isUPoint (σ i)).2 hσi
    have hR : leftBlockIndicator 2 3 i = true :=
      (leftBlockIndicator_eq_true_iff_isUPoint i).2 hi
    simpa [BoolSeq.rightAct_apply, hL, hR]
  · have hσi : ¬ isUPoint (σ i) := by
      intro h
      exact hi ((isUPoint_image_iff_of_mem_Sym hσ i).2 h)
    have hL : leftBlockIndicator 2 3 (σ i) = false := by
      by_cases htrue : leftBlockIndicator 2 3 (σ i) = true
      · exact False.elim (hσi ((leftBlockIndicator_eq_true_iff_isUPoint (σ i)).1 htrue))
      · exact by
          cases hVal : leftBlockIndicator 2 3 (σ i) <;> simp [hVal] at htrue ⊢
    have hR : leftBlockIndicator 2 3 i = false := by
      by_cases htrue : leftBlockIndicator 2 3 i = true
      · exact False.elim (hi ((leftBlockIndicator_eq_true_iff_isUPoint i).1 htrue))
      · exact by
          cases hVal : leftBlockIndicator 2 3 i <;> simp [hVal] at htrue ⊢
    simpa [BoolSeq.rightAct_apply, hL, hR]

theorem decompose_mem_ambient_of_mem_Sym
    {σ : Perm5}
    (hσ : σ ∈ Sym intransitiveSubdirectC2S3Map) :
    ∃ α : Perm2, ∃ τ : Perm3, σ = blockDiagPerm (m := 2) (n := 3) α τ := by
  have hMarker := leftBlockIndicator_rightAct_of_mem_Sym hσ
  exact exists_blockDiagPerm_of_leftBlockIndicator_fixed (m := 2) (n := 3) hMarker

theorem crossPairRow_rightAct_blockDiag
    (s : Fin 2) (j : Fin 3) (α : Perm2) (τ : Perm3) :
    (crossPairRow s j).rightAct (blockDiagPerm (m := 2) (n := 3) α τ) =
      crossPairRow (α⁻¹ s) (τ⁻¹ j) := by
  rw [crossPairRow_eq_cyclicPair, rightAct_cyclicPair, crossPairRow_eq_cyclicPair]
  have hu : (blockDiagPerm (m := 2) (n := 3) α τ)⁻¹ (uPoint s) = uPoint (α⁻¹ s) := by
    have hforw :
        blockDiagPerm (m := 2) (n := 3) α τ (uPoint (α⁻¹ s)) = uPoint s := by
      simpa [uPoint] using
        (blockDiagPerm_apply_castAdd (σ := α) (τ := τ) (i := α⁻¹ s))
    exact ((Equiv.eq_symm_apply (blockDiagPerm (m := 2) (n := 3) α τ)).2 hforw).symm
  have hv : (blockDiagPerm (m := 2) (n := 3) α τ)⁻¹ (vPoint j) = vPoint (τ⁻¹ j) := by
    have hforw :
        blockDiagPerm (m := 2) (n := 3) α τ (vPoint (τ⁻¹ j)) = vPoint j := by
      simpa [vPoint] using
        (blockDiagPerm_apply_natAdd (σ := α) (τ := τ) (j := τ⁻¹ j))
    exact ((Equiv.eq_symm_apply (blockDiagPerm (m := 2) (n := 3) α τ)).2 hforw).symm
  simpa [hu, hv]

theorem vSingletonRow_rightAct_blockDiag
    (j : Fin 3) (α : Perm2) (τ : Perm3) :
    (vSingletonRow j).rightAct (blockDiagPerm (m := 2) (n := 3) α τ) =
      vSingletonRow (τ⁻¹ j) := by
  rw [vSingletonRow_eq_singleton, regularCyclic_rightAct_singleton]
  have hv : (blockDiagPerm (m := 2) (n := 3) α τ)⁻¹ (vPoint j) = vPoint (τ⁻¹ j) := by
    have hforw :
        blockDiagPerm (m := 2) (n := 3) α τ (vPoint (τ⁻¹ j)) = vPoint j := by
      simpa [vPoint] using
        (blockDiagPerm_apply_natAdd (σ := α) (τ := τ) (j := τ⁻¹ j))
    exact ((Equiv.eq_symm_apply (blockDiagPerm (m := 2) (n := 3) α τ)).2 hforw).symm
  simpa [vSingletonRow_eq_singleton, hv]

theorem fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by
  intro h
  have hval : (2 : ℕ) = 0 := by simpa using congrArg Fin.val h
  omega

theorem fin3_two_ne_one : (2 : Fin 3) ≠ 1 := by
  intro h
  have hval : (2 : ℕ) = 1 := by simpa using congrArg Fin.val h
  omega

theorem fin3_one_ne_zero : (1 : Fin 3) ≠ 0 := by
  intro h
  have hval : (1 : ℕ) = 0 := by simpa using congrArg Fin.val h
  omega

theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  intro h
  have hval : (0 : ℕ) = 1 := by simpa using congrArg Fin.val h
  omega

theorem perm3_ext_of_apply_zero_one {τ υ : Perm3}
    (h0 : τ 0 = υ 0) (h1 : τ 1 = υ 1) :
    τ = υ := by
  have hυ2_0 : υ 2 ≠ υ 0 := υ.injective.ne fin3_two_ne_zero
  have hυ2_1 : υ 2 ≠ υ 1 := υ.injective.ne fin3_two_ne_one
  have h2 : τ 2 = υ 2 := by
    rcases τ.surjective (υ 2) with ⟨k, hk⟩
    fin_cases k
    · have : υ 2 = υ 0 := by simpa [h0] using hk.symm
      exact False.elim (hυ2_0 this)
    · have : υ 2 = υ 1 := by simpa [h1] using hk.symm
      exact False.elim (hυ2_1 this)
    · simpa using hk
  ext i
  fin_cases i
  · simpa using congrArg Fin.val h0
  · simpa using congrArg Fin.val h1
  · simpa using congrArg Fin.val h2

theorem bitSign_eq_one_or_negOne (s : Fin 2) :
    bitSign s = 1 ∨ bitSign s = -1 := by
  fin_cases s <;> simp [bitSign]

theorem perm2_eq_one_or_swap (α : Perm2) :
    α = 1 ∨ α = Equiv.swap 0 1 := by
  by_cases h0 : α 0 = 0
  · left
    have h1 : α 1 = 1 := by
      rcases α.surjective (1 : Fin 2) with ⟨k, hk⟩
      fin_cases k
      · have h01 : (0 : Fin 2) = 1 := h0.symm.trans (by simpa using hk)
        exact False.elim (fin2_zero_ne_one h01)
      · simpa using hk
    ext i
    fin_cases i
    · simpa using congrArg Fin.val h0
    · simpa using congrArg Fin.val h1
  · right
    have h1zero : α 1 = 0 := by
      rcases α.surjective (0 : Fin 2) with ⟨k, hk⟩
      fin_cases k
      · exact False.elim (h0 (by simpa using hk))
      · simpa using hk
    have h0one : α 0 = 1 := by
      rcases α.surjective (1 : Fin 2) with ⟨k, hk⟩
      fin_cases k
      · simpa using hk
      · have h01 : (0 : Fin 2) = 1 := h1zero.symm.trans (by simpa using hk)
        exact False.elim (fin2_zero_ne_one h01)
    ext i
    fin_cases i
    · simpa [Equiv.swap] using congrArg Fin.val h0one
    · simpa [Equiv.swapCore] using congrArg Fin.val h1zero

theorem signToPerm2Hom_eq_one_or_swap (τ : Perm3) :
    signToPerm2Hom τ = 1 ∨ signToPerm2Hom τ = Equiv.swap 0 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · left
    simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hs]
  · right
    simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hs]

theorem signToPerm2Hom_apply_zero (τ : Perm3) :
    (signToPerm2Hom τ) 0 = (if Equiv.Perm.sign τ = 1 then 0 else 1) := by
  by_cases hs : Equiv.Perm.sign τ = 1
  · simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hs]
  · have hs' : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
      · exact False.elim (hs h1)
      · exact hm1
    simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hs, hs']

theorem one_ne_negOne_unit_int : (1 : ℤˣ) ≠ -1 := by
  intro h
  have hval : ((1 : ℤˣ) : ℤ) = ((-1 : ℤˣ) : ℤ) := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at hval

theorem perm3_fix0_sign_one_eq_one
    (τ : Perm3)
    (h0 : τ 0 = 0)
    (hsign : Equiv.Perm.sign τ = 1) :
    τ = 1 := by
  by_cases h1 : τ 1 = 1
  · have h2 : τ 2 = 2 := by
      rcases τ.surjective (2 : Fin 3) with ⟨k, hk⟩
      fin_cases k
      · have h02 : (0 : Fin 3) = 2 := h0.symm.trans (by simpa using hk)
        exact False.elim (fin3_two_ne_zero h02.symm)
      · have h12 : (1 : Fin 3) = 2 := h1.symm.trans (by simpa using hk)
        exact False.elim (fin3_two_ne_one h12.symm)
      · simpa using hk
    ext i
    fin_cases i
    · simpa using congrArg Fin.val h0
    · simpa using congrArg Fin.val h1
    · simpa using congrArg Fin.val h2
  · have h1' : τ 1 = 2 := by
      rcases τ.surjective (2 : Fin 3) with ⟨k, hk⟩
      fin_cases k
      · have h02 : (0 : Fin 3) = 2 := h0.symm.trans (by simpa using hk)
        exact False.elim (fin3_two_ne_zero h02.symm)
      · simpa using hk
      · have h22 : τ 2 = 2 := by simpa using hk
        rcases τ.surjective (1 : Fin 3) with ⟨k1, hk1⟩
        fin_cases k1
        · have h01 : (0 : Fin 3) = 1 := h0.symm.trans (by simpa using hk1)
          exact False.elim (fin3_one_ne_zero h01.symm)
        · exact False.elim (h1 (by simpa using hk1))
        · have h21 : (2 : Fin 3) = 1 := h22.symm.trans (by simpa using hk1)
          exact False.elim (fin3_two_ne_one h21)
    have h2 : τ 2 = 1 := by
      rcases τ.surjective (1 : Fin 3) with ⟨k, hk⟩
      fin_cases k
      · have h01 : (0 : Fin 3) = 1 := h0.symm.trans (by simpa using hk)
        exact False.elim (fin3_one_ne_zero h01.symm)
      · exact False.elim (h1 (by simpa using hk))
      · simpa using hk
    have hswap : τ = Equiv.swap 1 2 := by
      apply perm3_ext_of_apply_zero_one
      · simpa [Equiv.swap] using h0
      · simpa [Equiv.swap] using h1'
    have hneg : Equiv.Perm.sign τ = -1 := by
      simpa [hswap]
    exact False.elim (one_ne_negOne_unit_int (hsign.symm.trans hneg))

theorem piBySignAndZeroImage_unique
    (s : Fin 2) (j : Fin 3) (τ : Perm3)
    (hsign : Equiv.Perm.sign τ = bitSign s)
    (hzero : τ 0 = j) :
    τ = piBySignAndZeroImage s j := by
  let π : Perm3 := piBySignAndZeroImage s j
  have hη0 : (π⁻¹ * τ) 0 = 0 := by
    have hπ0 : π 0 = j := by simpa [π] using piBySignAndZeroImage_apply_zero s j
    have hπ0' : π⁻¹ j = 0 := ((Equiv.eq_symm_apply π).2 hπ0).symm
    simpa [Equiv.Perm.mul_apply, hzero, hπ0']
  have hηsign : Equiv.Perm.sign (π⁻¹ * τ) = 1 := by
    calc
      Equiv.Perm.sign (π⁻¹ * τ)
          = Equiv.Perm.sign π⁻¹ * Equiv.Perm.sign τ := by
              simp [Equiv.Perm.sign_mul]
      _ = (bitSign s)⁻¹ * bitSign s := by
            simp [π, hsign, piBySignAndZeroImage_sign]
      _ = 1 := by group
  have hη : (π⁻¹ * τ) = 1 := perm3_fix0_sign_one_eq_one (π⁻¹ * τ) hη0 hηsign
  have hmul := congrArg (fun p : Perm3 => π * p) hη
  simpa [π, mul_assoc] using hmul

theorem table_covariance_from_sign
    (τ : Perm3) (s : Fin 2) (j : Fin 3) :
    tableTarget ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j) = τ⁻¹ (tableTarget s j) := by
  have hτ :
      τ * piBySignAndZeroImage ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j)
        = piBySignAndZeroImage s j := by
    apply piBySignAndZeroImage_unique
    · have hsignPi :
        Equiv.Perm.sign (τ * piBySignAndZeroImage ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j))
          = Equiv.Perm.sign τ * bitSign ((signToPerm2Hom τ)⁻¹ s) := by
        simp [piBySignAndZeroImage_sign, Equiv.Perm.sign_mul]
      have hbit :
          bitSign ((signToPerm2Hom τ)⁻¹ s) =
            (Equiv.Perm.sign τ)⁻¹ * bitSign s := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
        · fin_cases s <;>
            simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, bitSign, hs]
        · fin_cases s <;>
            simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, bitSign, hs]
      calc
        Equiv.Perm.sign (τ * piBySignAndZeroImage ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j))
            = Equiv.Perm.sign τ * bitSign ((signToPerm2Hom τ)⁻¹ s) := hsignPi
        _ = Equiv.Perm.sign τ * ((Equiv.Perm.sign τ)⁻¹ * bitSign s) := by rw [hbit]
        _ = bitSign s := by group
    · calc
        (τ * piBySignAndZeroImage ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j)) 0
            = τ (piBySignAndZeroImage ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j) 0) := by rfl
        _ = τ (τ⁻¹ j) := by simp
        _ = j := by simp
  have hAt1 := congrArg (fun p : Perm3 => p 1) hτ
  have hAt1' : τ (tableTarget ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j)) = tableTarget s j := by
    simpa [tableTarget] using hAt1
  exact τ.injective (by simpa using hAt1')

theorem intransitiveSubdirectC2S3Group_le_sym :
    intransitiveSubdirectC2S3Group ≤ Sym intransitiveSubdirectC2S3Map := by
  intro σ hσ
  rcases hσ with ⟨τ, rfl⟩
  let p : Perm5 := signedBlockHom τ
  change p ∈ Sym intransitiveSubdirectC2S3Map
  intro x
  by_cases hx : x ∈ crossPairFamily
  · rcases (crossPairFamily_mem_iff x).1 hx with ⟨s, j, rfl⟩
    have hLeft :
        intransitiveSubdirectC2S3Map
          ((crossPairRow s j).rightAct p)
          = vSingletonRow (tableTarget ((signToPerm2Hom τ)⁻¹ s) (τ⁻¹ j)) := by
      simpa [p, signedBlockHom_eq_blockDiagPerm, crossPairRow_rightAct_blockDiag, map_crossPairRow]
    have hRight :
        (intransitiveSubdirectC2S3Map (crossPairRow s j)).rightAct p
          = vSingletonRow (τ⁻¹ (tableTarget s j)) := by
      simpa [p, signedBlockHom_eq_blockDiagPerm, map_crossPairRow, vSingletonRow_rightAct_blockDiag]
    rw [hLeft, hRight, table_covariance_from_sign]
  · have hxImg : x.rightAct p ∉ crossPairFamily := by
      intro hx'
      have hInv' : (x.rightAct p).rightAct p⁻¹ = x := by
        calc
          (x.rightAct p).rightAct p⁻¹ = x.rightAct (p * p⁻¹) := BoolSeq.rightAct_mul x p p⁻¹
          _ = x.rightAct 1 := by simp
          _ = x := BoolSeq.rightAct_one_perm x
      have hInv : x = (x.rightAct p).rightAct p⁻¹ := hInv'.symm
      have hxBack :
          (x.rightAct p).rightAct p⁻¹ ∈ crossPairFamily := by
        rcases (crossPairFamily_mem_iff _).1 hx' with ⟨s, j, hrow⟩
        have hstep :
            (crossPairRow s j).rightAct p⁻¹ =
              crossPairRow ((signToPerm2Hom τ) s) (τ j) := by
          simpa [p, signedBlockHom_eq_blockDiagPerm] using
            (crossPairRow_rightAct_blockDiag s j (signToPerm2Hom τ)⁻¹ τ⁻¹)
        refine (crossPairFamily_mem_iff _).2 ⟨(signToPerm2Hom τ) s, τ j, ?_⟩
        calc
          (x.rightAct p).rightAct p⁻¹ = (crossPairRow s j).rightAct p⁻¹ := by simpa [hrow]
          _ = crossPairRow ((signToPerm2Hom τ) s) (τ j) := hstep
      exact hx (hInv ▸ hxBack)
    calc
      intransitiveSubdirectC2S3Map (x.rightAct p) = (x.rightAct p).complement := by
        exact map_of_not_crossPair hxImg
      _ = x.complement.rightAct p := by
        simpa using (complement_rightAct x p)
      _ = (intransitiveSubdirectC2S3Map x).rightAct p := by
        simpa [map_of_not_crossPair hx]

theorem sym_le_intransitiveSubdirectC2S3Group :
    Sym intransitiveSubdirectC2S3Map ≤ intransitiveSubdirectC2S3Group := by
  intro σ hσ
  rcases decompose_mem_ambient_of_mem_Sym hσ with ⟨α, τ, hdecomp⟩
  have hcov :
      tableTarget (α 0) (τ 0) = τ (tableTarget 0 0) := by
    have hcomm := hσ (crossPairRow (α 0) (τ 0))
    have hLeft :
        intransitiveSubdirectC2S3Map
          ((crossPairRow (α 0) (τ 0)).rightAct σ) =
          vSingletonRow (tableTarget 0 0) := by
      rw [hdecomp]
      simpa [crossPairRow_rightAct_blockDiag, map_crossPairRow]
    have hRight :
        (intransitiveSubdirectC2S3Map (crossPairRow (α 0) (τ 0))).rightAct σ =
          vSingletonRow (τ⁻¹ (tableTarget (α 0) (τ 0))) := by
      rw [hdecomp]
      simpa [map_crossPairRow, vSingletonRow_rightAct_blockDiag]
    have hEqIndex :
        tableTarget 0 0 = τ⁻¹ (tableTarget (α 0) (τ 0)) := by
      have hEqRow : vSingletonRow (tableTarget 0 0) =
          vSingletonRow (τ⁻¹ (tableTarget (α 0) (τ 0))) := by
        simpa [hLeft, hRight] using hcomm
      have hAt : (vSingletonRow (tableTarget 0 0)) (vPoint (tableTarget 0 0)) =
          (vSingletonRow (τ⁻¹ (tableTarget (α 0) (τ 0)))) (vPoint (tableTarget 0 0)) := by
        simpa using congrFun hEqRow (vPoint (tableTarget 0 0))
      have : decide (tableTarget 0 0 = τ⁻¹ (tableTarget (α 0) (τ 0))) = true := by
        simpa [vSingletonRow_vPoint] using hAt
      exact decide_eq_true_iff.mp this
    calc
      tableTarget (α 0) (τ 0) = τ (τ⁻¹ (tableTarget (α 0) (τ 0))) := by simp
      _ = τ (tableTarget 0 0) := by simpa using (congrArg τ hEqIndex).symm
  have hτeq :
      τ = piBySignAndZeroImage (α 0) (τ 0) := by
    apply perm3_ext_of_apply_zero_one
    · simp [piBySignAndZeroImage_apply_zero]
    · have hτ1 : τ 1 = tableTarget (α 0) (τ 0) := by
        simpa [tableTarget] using hcov.symm
      simpa [tableTarget] using hτ1
  have hsign : Equiv.Perm.sign τ = bitSign (α 0) := by
    have hsignEq :
        Equiv.Perm.sign τ = Equiv.Perm.sign (piBySignAndZeroImage (α 0) (τ 0)) := by
      simpa using congrArg Equiv.Perm.sign hτeq
    calc
      Equiv.Perm.sign τ = Equiv.Perm.sign (piBySignAndZeroImage (α 0) (τ 0)) := hsignEq
      _ = bitSign (α 0) := piBySignAndZeroImage_sign (α 0) (τ 0)
  have hα :
      α = signToPerm2Hom τ := by
    rcases perm2_eq_one_or_swap α with hα1 | hαs
    · subst hα1
      have hs : Equiv.Perm.sign τ = 1 := by
        have hbit : bitSign (0 : Fin 2) = 1 := by simp [bitSign]
        simpa [hbit] using hsign
      have hsignPerm : signToPerm2Hom τ = 1 := by
        unfold signToPerm2Hom
        simp [unitToPerm2Hom, unitToPerm2, hs]
      simpa [hsignPerm]
    · subst hαs
      have hs : Equiv.Perm.sign τ = -1 := by
        have hbit : bitSign (1 : Fin 2) = -1 := by simp [bitSign]
        simpa [hbit] using hsign
      have hsignPerm : signToPerm2Hom τ = Equiv.swap 0 1 := by
        unfold signToPerm2Hom
        simp [unitToPerm2Hom, unitToPerm2, hs]
      simpa [hsignPerm]
  refine ⟨τ, ?_⟩
  calc
    signedBlockHom τ = blockDiagPerm (m := 2) (n := 3) (signToPerm2Hom τ) τ := by
      simpa [signedBlockHom_eq_blockDiagPerm]
    _ = blockDiagPerm (m := 2) (n := 3) α τ := by simpa [hα]
    _ = σ := hdecomp.symm

theorem Sym_intransitiveSubdirectC2S3Map_eq_group :
    Sym intransitiveSubdirectC2S3Map = intransitiveSubdirectC2S3Group := by
  exact le_antisymm sym_le_intransitiveSubdirectC2S3Group intransitiveSubdirectC2S3Group_le_sym

theorem intransitiveSubdirectC2S3Map_fixedPointFree :
    FixedPointFree intransitiveSubdirectC2S3Map := by
  intro x hx
  by_cases hxcp : x ∈ crossPairFamily
  · rcases (crossPairFamily_mem_iff x).1 hxcp with ⟨s, j, rfl⟩
    have hEval := congrFun hx (uPoint s)
    simp [map_crossPairRow, vSingletonRow_uPoint, crossPairRow_uPoint] at hEval
  · have hcomp : x.complement = x := by
      simpa [map_of_not_crossPair hxcp] using hx
    exact complement_ne_self (n := 5) x hcomp

def ambientOddElement : Perm5 :=
  blockDiagPerm (m := 2) (n := 3) (1 : Perm2) (Equiv.swap 0 1)

theorem ambientOddElement_mem_ambient :
    ambientOddElement ∈ intransitiveSubdirectC2S3Ambient := by
  rw [intransitiveSubdirectC2S3Ambient, mem_blockDiag_iff]
  exact ⟨1, trivial, Equiv.swap 0 1, trivial, rfl⟩

theorem ambientOddElement_not_mem_group :
    ambientOddElement ∉ intransitiveSubdirectC2S3Group := by
  intro h
  rcases h with ⟨τ, hτ⟩
  have hRight :
      τ = Equiv.swap 0 1 := by
    apply perm3_ext_of_apply_zero_one
    · have hv := congrArg (fun p : Perm5 => p (vPoint 0)) hτ
      have hL : (signedBlockHom τ) (vPoint 0) = vPoint (τ 0) := by
        simpa [signedBlockHom_eq_blockDiagPerm, vPoint] using
          (blockDiagPerm_apply_natAdd (σ := signToPerm2Hom τ) (τ := τ) (j := (0 : Fin 3)))
      have hR : ambientOddElement (vPoint 0) = vPoint 1 := by
        simpa [ambientOddElement, vPoint] using
          (blockDiagPerm_apply_natAdd (σ := (1 : Perm2)) (τ := (Equiv.swap 0 1 : Perm3))
            (j := (0 : Fin 3)))
      exact vPoint_injective (by simpa [hL, hR] using hv)
    · have hv := congrArg (fun p : Perm5 => p (vPoint 1)) hτ
      have hL : (signedBlockHom τ) (vPoint 1) = vPoint (τ 1) := by
        simpa [signedBlockHom_eq_blockDiagPerm, vPoint] using
          (blockDiagPerm_apply_natAdd (σ := signToPerm2Hom τ) (τ := τ) (j := (1 : Fin 3)))
      have hR : ambientOddElement (vPoint 1) = vPoint 0 := by
        simpa [ambientOddElement, vPoint] using
          (blockDiagPerm_apply_natAdd (σ := (1 : Perm2)) (τ := (Equiv.swap 0 1 : Perm3))
            (j := (1 : Fin 3)))
      exact vPoint_injective (by simpa [hL, hR] using hv)
  have hSign : Equiv.Perm.sign τ = -1 := by
    simpa [hRight]
  have hLeft := congrArg (fun p : Perm5 => p (uPoint 0)) hτ
  have hperm0 : (signToPerm2Hom τ) 0 = 1 := by
    simp [signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hSign]
  have hLeftSigned : (signedBlockHom τ) (uPoint 0) = uPoint ((signToPerm2Hom τ) 0) := by
    simpa [signedBlockHom_eq_blockDiagPerm, uPoint] using
      (blockDiagPerm_apply_castAdd (σ := signToPerm2Hom τ) (τ := τ) (i := (0 : Fin 2)))
  have hLeftAmbient : ambientOddElement (uPoint 0) = uPoint 0 := by
    simpa [ambientOddElement, uPoint] using
      (blockDiagPerm_apply_castAdd (σ := (1 : Perm2)) (τ := (Equiv.swap 0 1 : Perm3))
        (i := (0 : Fin 2)))
  have hfix : (signToPerm2Hom τ) 0 = 0 := by
    exact uPoint_injective (by simpa [hLeftSigned, hLeftAmbient] using hLeft)
  exact fin2_zero_ne_one (hfix.symm.trans hperm0)

theorem intransitiveSubdirectC2S3Group_proper_in_ambient :
    intransitiveSubdirectC2S3Group < intransitiveSubdirectC2S3Ambient := by
  refine lt_of_le_of_ne intransitiveSubdirectC2S3Group_le_ambient ?_
  intro hEq
  exact ambientOddElement_not_mem_group (hEq ▸ ambientOddElement_mem_ambient)

theorem intransitiveSubdirectC2S3_lift_to_V (τ : Perm3) :
    ∃ σ : Perm5, σ ∈ intransitiveSubdirectC2S3Group ∧
      ∃ α : Perm2, σ = blockDiagPerm (m := 2) (n := 3) α τ := by
  refine ⟨signedBlockHom τ, ⟨τ, rfl⟩, signToPerm2Hom τ, ?_⟩
  simpa [signedBlockHom_eq_blockDiagPerm]

theorem intransitiveSubdirectC2S3_lift_to_U (α : Perm2) :
    ∃ σ : Perm5, σ ∈ intransitiveSubdirectC2S3Group ∧
      ∃ τ : Perm3, σ = blockDiagPerm (m := 2) (n := 3) α τ := by
  rcases perm2_eq_one_or_swap α with hα | hα
  · subst hα
    refine ⟨signedBlockHom 1, ⟨1, rfl⟩, 1, ?_⟩
    simpa [signedBlockHom_eq_blockDiagPerm, signToPerm2Hom, unitToPerm2Hom, unitToPerm2]
  · subst hα
    refine ⟨signedBlockHom (Equiv.swap 0 1), ⟨Equiv.swap 0 1, rfl⟩, Equiv.swap 0 1, ?_⟩
    have hs : Equiv.Perm.sign (Equiv.swap 0 1 : Perm3) = -1 := by
      simpa using Equiv.Perm.sign_swap (0 : Fin 3) (1 : Fin 3)
    simpa [signedBlockHom_eq_blockDiagPerm, signToPerm2Hom, unitToPerm2Hom, unitToPerm2, hs]

theorem intransitiveSubdirectC2S3_fpfRepresentable :
    FPFRepresentable intransitiveSubdirectC2S3Group := by
  exact ⟨intransitiveSubdirectC2S3Map,
    Sym_intransitiveSubdirectC2S3Map_eq_group,
    intransitiveSubdirectC2S3Map_fixedPointFree⟩

end
