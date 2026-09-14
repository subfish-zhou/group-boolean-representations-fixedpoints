import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.ExtensionCellEndCl
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

open PermGroupBoolean
open scoped Matrix

namespace PermGroupBoolean.Q2fpf

namespace L10PGL29EndCl

noncomputable section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev F9 := GaloisField 3 2
abbrev P1 := OnePoint F9

local instance : DecidableEq F9 := Classical.decEq _
instance : Fintype F9 := Fintype.ofFinite F9
instance : MulAction (GL (Fin 2) F9) P1 := OnePoint.instGLAction

theorem card_F9 : Fintype.card F9 = 9 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  norm_num

theorem card_P1 : Fintype.card P1 = 10 := by
  change Fintype.card (Option F9) = 10
  rw [Fintype.card_option, card_F9]

abbrev point : Fin 9 ≃ F9 := (Fintype.equivFinOfCardEq card_F9).symm
abbrev coord : F9 ≃ Fin 9 := point.symm

def fin10EquivP1 : Fin 10 ≃ P1 :=
  { toFun := fun i => Fin.cases (none : Option F9) (fun j => some (point j)) i
    invFun := fun x => Option.casesOn x 0 fun z => (coord z).succ
    left_inv := by
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [coord]
    right_inv := by
      intro x
      cases x <;> simp [coord] }

abbrev liftPerm : Equiv.Perm P1 → Equiv.Perm (Fin 10) :=
  fin10EquivP1.symm.permCongr

noncomputable def pglActionHomP1 : GL (Fin 2) F9 →* Equiv.Perm P1 := by
  letI : MulAction (GL (Fin 2) F9) P1 := OnePoint.instGLAction
  exact MulAction.toPermHom (GL (Fin 2) F9) P1

noncomputable def pglActionHom : GL (Fin 2) F9 →* Equiv.Perm (Fin 10) :=
  fin10EquivP1.symm.permCongrHom.toMonoidHom.comp pglActionHomP1

noncomputable def G : Subgroup (Equiv.Perm (Fin 10)) :=
  MonoidHom.range pglActionHom

theorem mem_G_iff {τ : Equiv.Perm (Fin 10)} :
    τ ∈ G ↔ ∃ g : GL (Fin 2) F9, pglActionHom g = τ := by
  rfl

@[simp] theorem fin10EquivP1_zero : fin10EquivP1 0 = (none : Option F9) := by
  rfl

@[simp] theorem fin10EquivP1_succ (i : Fin 9) :
    fin10EquivP1 i.succ = (some (point i) : Option F9) := by
  rfl

@[simp] theorem fin10EquivP1_symm_infty :
    fin10EquivP1.symm (none : Option F9) = 0 := by
  rfl

@[simp] theorem fin10EquivP1_symm_coe (z : F9) :
    fin10EquivP1.symm (some z : Option F9) = (coord z).succ := by
  rfl

@[simp] theorem point_coord (z : F9) : point (coord z) = z := by
  simp [point, coord]

@[simp] theorem coord_point (i : Fin 9) : coord (point i) = i := by
  simp [point, coord]

@[simp] theorem pglActionHomP1_apply (g : GL (Fin 2) F9) (x : P1) :
    pglActionHomP1 g x = g • x := rfl

@[simp] theorem fin10EquivP1_pglActionHom_apply (g : GL (Fin 2) F9) (i : Fin 10) :
    fin10EquivP1 (pglActionHom g i) = pglActionHomP1 g (fin10EquivP1 i) := by
  simp [pglActionHom, Equiv.permCongr_apply]

@[simp] theorem fin10EquivP1_liftPerm_apply (τ : Equiv.Perm P1) (i : Fin 10) :
    fin10EquivP1 (liftPerm τ i) = τ (fin10EquivP1 i) := by
  simp [liftPerm, Equiv.permCongr_apply]

noncomputable def frobeniusField : F9 ≃ₐ[ZMod 3] F9 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (K := ZMod 3) (L := F9)

@[simp] theorem frobeniusField_apply (x : F9) :
    frobeniusField x = x ^ 3 := by
  simpa [frobeniusField, ZMod.card] using
    congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (K := ZMod 3) (L := F9)) x

@[simp] theorem frobeniusField_apply_apply (x : F9) :
    frobeniusField (frobeniusField x) = x := by
  calc
    frobeniusField (frobeniusField x) = (x ^ 3) ^ 3 := by simp
    _ = x ^ (3 * 3) := by rw [← pow_mul]
    _ = x ^ 9 := by norm_num
    _ = x := by simpa [card_F9] using (FiniteField.pow_card x)

noncomputable def frobeniusP1 : Equiv.Perm P1 :=
  Equiv.optionCongr frobeniusField.toEquiv

@[simp] theorem frobeniusP1_infty :
    frobeniusP1 (none : P1) = none := by
  rfl

@[simp] theorem frobeniusP1_some (x : F9) :
    frobeniusP1 (some x : P1) = some (x ^ 3) := by
  change some (frobeniusField x) = some (x ^ 3)
  simp

@[simp] theorem frobeniusP1_zero :
    frobeniusP1 ((0 : F9) : P1) = (0 : F9) := by
  change some ((0 : F9) ^ 3) = some (0 : F9)
  simp

@[simp] theorem frobeniusP1_one :
    frobeniusP1 ((1 : F9) : P1) = (1 : F9) := by
  change some ((1 : F9) ^ 3) = some (1 : F9)
  simp

noncomputable def frobenius : Equiv.Perm (Fin 10) :=
  liftPerm frobeniusP1

@[simp] theorem frobenius_apply_zero :
    frobenius 0 = 0 := by
  exact fin10EquivP1.injective <| by simp [frobenius]

@[simp] theorem fin10EquivP1_frobenius_apply (i : Fin 10) :
    fin10EquivP1 (frobenius i) = frobeniusP1 (fin10EquivP1 i) := by
  simpa [frobenius] using (fin10EquivP1_liftPerm_apply (τ := frobeniusP1) i)

def Gamma : Subgroup (Equiv.Perm (Fin 10)) :=
  Subgroup.closure ((G : Set (Equiv.Perm (Fin 10))) ∪ {frobenius})

theorem G_le_Gamma : G ≤ Gamma := by
  intro τ hτ
  exact Subgroup.subset_closure (Or.inl hτ)

theorem frobenius_mem_Gamma : frobenius ∈ Gamma := by
  exact Subgroup.subset_closure (Or.inr (by simp))

theorem frobeniusP1_pglActionHomP1_apply (g : GL (Fin 2) F9) (x : P1) :
    frobeniusP1 (pglActionHomP1 g x) =
      pglActionHomP1 (g.map frobeniusField.toRingHom) (frobeniusP1 x) := by
  simpa [frobeniusP1, pglActionHomP1_apply] using
    (OnePoint.map_smul (f := frobeniusField.toRingHom) g x)

theorem frobenius_mul_pglActionHom (g : GL (Fin 2) F9) :
    frobenius * pglActionHom g =
      pglActionHom (g.map frobeniusField.toRingHom) * frobenius := by
  apply Equiv.ext
  intro i
  exact fin10EquivP1.injective <| by
    simpa [frobenius, Equiv.Perm.mul_apply] using
      frobeniusP1_pglActionHomP1_apply g (fin10EquivP1 i)

theorem frobenius_conj_mem_G {τ : Equiv.Perm (Fin 10)} (hτ : τ ∈ G) :
    frobenius * τ * frobenius⁻¹ ∈ G := by
  rcases mem_G_iff.mp hτ with ⟨g, rfl⟩
  refine ⟨g.map frobeniusField.toRingHom, ?_⟩
  calc
    pglActionHom (g.map frobeniusField.toRingHom) =
        (pglActionHom (g.map frobeniusField.toRingHom) * frobenius) * frobenius⁻¹ := by
          simp [mul_assoc]
    _ = frobenius * pglActionHom g * frobenius⁻¹ := by
          rw [frobenius_mul_pglActionHom]

theorem exists_cube_ne_self : ∃ x : F9, x ^ 3 ≠ x := by
  by_contra h
  have hall : ∀ x : F9, x ^ 3 = x := by
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have hnat :
      ((((Polynomial.X : Polynomial F9) ^ 3) - Polynomial.X).natDegree) = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa [Polynomial.natDegree_X]
  have hdeg :
      ((((Polynomial.X : Polynomial F9) ^ 3) - Polynomial.X).natDegree) <
        (Finset.univ : Finset F9).card := by
    rw [Finset.card_univ, hnat, card_F9]
    decide
  have hzero :
      (((Polynomial.X : Polynomial F9) ^ 3) - Polynomial.X) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (Finset.univ : Finset F9) ?_ hdeg
    intro x hx
    simpa using sub_eq_zero.mpr (hall x)
  have : 3 = 0 := by
    calc
      3 = ((((Polynomial.X : Polynomial F9) ^ 3) - Polynomial.X).natDegree) := hnat.symm
      _ = 0 := by simpa [hzero]
  exact Nat.succ_ne_zero 2 this

theorem frobeniusP1_ne_one : frobeniusP1 ≠ 1 := by
  intro h
  rcases exists_cube_ne_self with ⟨x, hx⟩
  have := congrArg (fun τ : Equiv.Perm P1 => τ (some x : P1)) h
  have hSome : frobeniusP1 (some x : P1) = some x := by
    simpa using this
  have hSome' := hSome
  rw [frobeniusP1_some] at hSome'
  injection hSome' with hEq
  exact hx hEq

theorem pglActionHomP1_eq_one_of_fix_infty_zero_one
    (g : GL (Fin 2) F9)
    (hInf : pglActionHomP1 g (none : P1) = none)
    (h0 : pglActionHomP1 g ((0 : F9) : P1) = (0 : F9))
    (h1 : pglActionHomP1 g ((1 : F9) : P1) = (1 : F9)) :
    pglActionHomP1 g = 1 := by
  have hInf' := hInf
  rw [pglActionHomP1_apply] at hInf'
  have h10 : g 1 0 = 0 := by
    simpa using (OnePoint.smul_infty_eq_self_iff (g := g)).1 hInf'
  have h0' := h0
  rw [pglActionHomP1_apply] at h0'
  have h11 : g 1 1 ≠ 0 := by
    intro h11
    have hbad : g • ((0 : F9) : P1) = (none : P1) := by
      simpa [OnePoint.smul_some_eq_ite, h10, h11] using h0'
    have : ((0 : F9) : P1) = (none : P1) := h0'.symm.trans hbad
    cases this
  have h01 : g 0 1 = 0 := by
    have hEq : g 0 1 / g 1 1 = 0 := by
      simpa [OnePoint.smul_some_eq_ite, h10, h11] using h0'
    have hEq' := congrArg (fun t : F9 => t * g 1 1) hEq
    simpa [div_eq_mul_inv, h11, mul_assoc] using hEq'
  have h1' := h1
  rw [pglActionHomP1_apply] at h1'
  have h00eq11 : g 0 0 = g 1 1 := by
    have hEq : g 0 0 / g 1 1 = 1 := by
      simpa [OnePoint.smul_some_eq_ite, h10, h01, h11] using h1'
    have hEq' := congrArg (fun t : F9 => t * g 1 1) hEq
    simpa [div_eq_mul_inv, h11, mul_assoc] using hEq'
  apply Equiv.ext
  intro x
  cases x with
  | none =>
      simpa using hInf
  | some z =>
      have hzden : g 1 0 * z + g 1 1 ≠ 0 := by
        simpa [h10] using h11
      have hcancel : (g 1 1 * z) / g 1 1 = z := by
        simpa [mul_comm] using (mul_div_cancel_left₀ z h11)
      have hfix : g • ((z : F9) : P1) = ((z : F9) : P1) := by
        rw [OnePoint.smul_some_eq_ite]
        simp [h10, h01, h00eq11, h11, hzden, hcancel]
      simpa [pglActionHomP1_apply] using hfix

theorem frobenius_not_mem_G : frobenius ∉ G := by
  intro hfrob
  rcases mem_G_iff.mp hfrob with ⟨g, hg⟩
  have hp1 : pglActionHomP1 g = frobeniusP1 := by
    apply Equiv.ext
    intro x
    let i : Fin 10 := fin10EquivP1.symm x
    have hi : fin10EquivP1 i = x := by
      simp [i]
    have hperm : pglActionHom g i = frobenius i := by
      simpa [hg]
    have := congrArg fin10EquivP1 hperm
    simpa [i, hi, frobenius] using this
  have hId : pglActionHomP1 g = 1 := by
    refine pglActionHomP1_eq_one_of_fix_infty_zero_one g ?_ ?_ ?_
    · simpa [hp1] using frobeniusP1_infty
    · simpa [hp1] using frobeniusP1_zero
    · simpa [hp1] using frobeniusP1_one
  exact frobeniusP1_ne_one (hp1.symm.trans hId)

theorem frobenius_mem_EndCl_of_sameStabilizerPointCells
    (hcells : SameStabilizerPointCells G Gamma) :
    frobenius ∈ EndCl G :=
  mem_EndCl_of_extension_sameStabilizerPointCells hcells frobenius_mem_Gamma

theorem not_representable_of_sameStabilizerPointCells
    (hcells : SameStabilizerPointCells G Gamma) :
    ¬ Representable G :=
  outsider_EndCl_implies_not_representable
    (frobenius_mem_EndCl_of_sameStabilizerPointCells hcells)
    frobenius_not_mem_G

end

end L10PGL29EndCl

end PermGroupBoolean.Q2fpf
