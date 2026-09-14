import PermGroupBoolean.Q2fpf.EndClRepresentability
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open PermGroupBoolean
open scoped Matrix

namespace PermGroupBoolean.Q2fpf

namespace L02PGL25EndCl

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

open LowerShadowStorage

abbrev F5 := ZMod 5
abbrev P1 := OnePoint F5
instance : MulAction (GL (Fin 2) F5) P1 := OnePoint.instGLAction
abbrev point : Fin 5 ≃ F5 := (ZMod.finEquiv 5).toEquiv
abbrev coord : F5 ≃ Fin 5 := point.symm

def fin6EquivP1 : Fin 6 ≃ P1 :=
  { toFun := fun i => Fin.cases (none : Option F5) (fun j => some (point j)) i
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

abbrev liftPerm : Equiv.Perm P1 → Equiv.Perm (Fin 6) :=
  fin6EquivP1.symm.permCongr

noncomputable def pglActionHomP1 : GL (Fin 2) F5 →* Equiv.Perm P1 := by
  letI : MulAction (GL (Fin 2) F5) P1 := OnePoint.instGLAction
  exact MulAction.toPermHom (GL (Fin 2) F5) P1

noncomputable def pglActionHom : GL (Fin 2) F5 →* Equiv.Perm (Fin 6) :=
  fin6EquivP1.symm.permCongrHom.toMonoidHom.comp pglActionHomP1

noncomputable def G : Subgroup (Equiv.Perm (Fin 6)) :=
  MonoidHom.range pglActionHom

def sigma : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1

@[simp] theorem fin6EquivP1_zero : fin6EquivP1 0 = (none : Option F5) := by
  rfl

@[simp] theorem fin6EquivP1_succ (i : Fin 5) :
    fin6EquivP1 i.succ = (some (point i) : Option F5) := by
  rfl

@[simp] theorem fin6EquivP1_symm_infty :
    fin6EquivP1.symm (none : Option F5) = 0 := by
  rfl

@[simp] theorem fin6EquivP1_symm_coe (z : F5) :
    fin6EquivP1.symm (some z : Option F5) = (coord z).succ := by
  rfl

@[simp] theorem point_coord (z : F5) : point (coord z) = z := by
  simp [point, coord]

@[simp] theorem coord_point (i : Fin 5) : coord (point i) = i := by
  simp [point, coord]

theorem mem_G_iff {τ : Equiv.Perm (Fin 6)} :
    τ ∈ G ↔ ∃ g : GL (Fin 2) F5, pglActionHom g = τ := by
  rfl

noncomputable def gl2 (a b c d : F5) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) F5 :=
  Matrix.GeneralLinearGroup.mk'' !![a, b; c, d] <|
    isUnit_iff_ne_zero.mpr <| by
      simpa [Matrix.det_fin_two] using hdet

@[simp] theorem gl2_val_apply (a b c d : F5) (hdet) :
    ((gl2 a b c d hdet : GL (Fin 2) F5) : Matrix (Fin 2) (Fin 2) F5) = !![a, b; c, d] :=
  rfl

noncomputable def Tgl : GL (Fin 2) F5 := gl2 1 1 0 1 (by decide)
noncomputable def Dgl : GL (Fin 2) F5 := gl2 2 0 0 1 (by decide)
noncomputable def Jgl : GL (Fin 2) F5 := gl2 0 1 1 0 (by decide)
noncomputable def Rgl : GL (Fin 2) F5 := gl2 (-1) 1 0 1 (by decide)

@[simp] theorem pglActionHomP1_apply (g : GL (Fin 2) F5) (x : P1) :
    pglActionHomP1 g x = g • x := rfl

@[simp] theorem fin6EquivP1_pglActionHom_apply (g : GL (Fin 2) F5) (i : Fin 6) :
    fin6EquivP1 (pglActionHom g i) = pglActionHomP1 g (fin6EquivP1 i) := by
  simp [pglActionHom, Equiv.permCongr_apply]

@[simp] theorem fin6EquivP1_liftPerm_apply (τ : Equiv.Perm P1) (i : Fin 6) :
    fin6EquivP1 (liftPerm τ i) = τ (fin6EquivP1 i) := by
  simp [liftPerm, Equiv.permCongr_apply]

def p1T : Equiv.Perm P1 where
  toFun
    | none => none
    | some z => some (z + 1)
  invFun
    | none => none
    | some z => some (z - 1)
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp

def p1D : Equiv.Perm P1 where
  toFun
    | none => none
    | some z => some ((2 : F5) * z)
  invFun
    | none => none
    | some z => some ((3 : F5) * z)
  left_inv := by
    have h32 : (3 : F5) * 2 = 1 := by decide
    intro x
    cases x with
    | none =>
        simp
    | some z =>
        change some ((3 : F5) * ((2 : F5) * z)) = some z
        congr 1
        calc
          (3 : F5) * (2 * z) = ((3 : F5) * 2) * z := by ring
          _ = z := by simp [h32]
  right_inv := by
    have h23 : (2 : F5) * 3 = 1 := by decide
    intro x
    cases x with
    | none =>
        simp
    | some z =>
        change some ((2 : F5) * ((3 : F5) * z)) = some z
        congr 1
        calc
          (2 : F5) * (3 * z) = ((2 : F5) * 3) * z := by ring
          _ = z := by simp [h23]

def p1R : Equiv.Perm P1 where
  toFun
    | none => none
    | some z => some (1 - z)
  invFun
    | none => none
    | some z => some (1 - z)
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp

def p1J : Equiv.Perm P1 where
  toFun
    | none => some 0
    | some z => if z = 0 then none else some z⁻¹
  invFun
    | none => some 0
    | some z => if z = 0 then none else some z⁻¹
  left_inv := by
    intro x
    cases x with
    | none =>
        simp
    | some z =>
        by_cases hz : z = 0
        · simp [hz]
        · have hzinv : (z⁻¹ : F5) ≠ 0 := by
            intro hz0
            have hz' : (z : F5) = 0 := by
              simpa using (inv_eq_zero.mp hz0)
            exact hz hz'
          simp [hz, hzinv]
  right_inv := by
    intro x
    cases x with
    | none =>
        simp
    | some z =>
        by_cases hz : z = 0
        · simp [hz]
        · have hzinv : (z⁻¹ : F5) ≠ 0 := by
            intro hz0
            have hz' : (z : F5) = 0 := by
              simpa using (inv_eq_zero.mp hz0)
            exact hz hz'
          simp [hz, hzinv]

def T : Equiv.Perm (Fin 6) := liftPerm p1T
def D : Equiv.Perm (Fin 6) := liftPerm p1D
def R : Equiv.Perm (Fin 6) := liftPerm p1R
def J : Equiv.Perm (Fin 6) := liftPerm p1J

@[simp] theorem T_zero : T 0 = 0 := by rfl

@[simp] theorem T_succ (i : Fin 5) :
    fin6EquivP1 (T i.succ) = some (point i + 1) := by
  rfl

@[simp] theorem D_zero : D 0 = 0 := by rfl

@[simp] theorem D_succ (i : Fin 5) :
    fin6EquivP1 (D i.succ) = some ((2 : F5) * point i) := by
  rfl

@[simp] theorem R_zero : R 0 = 0 := by rfl

@[simp] theorem R_succ (i : Fin 5) :
    fin6EquivP1 (R i.succ) = some (1 - point i) := by
  rfl

@[simp] theorem J_zero : J 0 = 1 := by rfl

@[simp] theorem J_one : J 1 = 0 := by
  decide

@[simp] theorem fin6EquivP1_one : fin6EquivP1 1 = ((0 : F5) : P1) := by
  rfl

@[simp] theorem fin6EquivP1_two : fin6EquivP1 2 = ((1 : F5) : P1) := by
  rfl

@[simp] theorem fin6EquivP1_three : fin6EquivP1 3 = ((2 : F5) : P1) := by
  rfl

@[simp] theorem fin6EquivP1_four : fin6EquivP1 4 = ((3 : F5) : P1) := by
  rfl

@[simp] theorem sigma_zero : sigma 0 = 1 := by simp [sigma]

@[simp] theorem sigma_one : sigma 1 = 0 := by simp [sigma]

@[simp] theorem sigma_succ_succ (i : Fin 4) :
    sigma i.succ.succ = i.succ.succ := by
  have h0 : i.succ.succ ≠ (0 : Fin 6) := by simp
  have h1 : i.succ.succ ≠ (1 : Fin 6) := by
    intro h
    have hval : ((i.succ.succ : Fin 6) : Nat) = 1 := by
      simpa using congrArg Fin.val h
    have hi : 2 ≤ ((i.succ.succ : Fin 6) : Nat) := by
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    omega
  simp [sigma, Equiv.swap_apply_def, h0, h1]

@[simp] theorem sigma_two : sigma 2 = 2 := by
  simpa using sigma_succ_succ 0

@[simp] theorem sigma_three : sigma 3 = 3 := by
  simpa using sigma_succ_succ 1

@[simp] theorem sigma_four : sigma 4 = 4 := by
  simpa using sigma_succ_succ 2

lemma pglActionHomP1_Tgl : pglActionHomP1 Tgl = p1T := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [fin6EquivP1_zero, Tgl, gl2, p1T] using (OnePoint.smul_infty_eq_ite (g := Tgl))
  | some z =>
      rw [pglActionHomP1_apply]
      simpa [Tgl, gl2, p1T] using (OnePoint.smul_some_eq_ite (g := Tgl) (k := z))

lemma pglActionHomP1_Dgl : pglActionHomP1 Dgl = p1D := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [fin6EquivP1_zero, Dgl, gl2, p1D] using (OnePoint.smul_infty_eq_ite (g := Dgl))
  | some z =>
      rw [pglActionHomP1_apply]
      simpa [Dgl, gl2, p1D] using (OnePoint.smul_some_eq_ite (g := Dgl) (k := z))

lemma pglActionHomP1_Rgl : pglActionHomP1 Rgl = p1R := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [fin6EquivP1_zero, Rgl, gl2, p1R] using (OnePoint.smul_infty_eq_ite (g := Rgl))
  | some z =>
      rw [pglActionHomP1_apply]
      simpa [Rgl, gl2, p1R, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (OnePoint.smul_some_eq_ite (g := Rgl) (k := z))

lemma pglActionHomP1_Jgl : pglActionHomP1 Jgl = p1J := by
  ext x
  cases x with
  | none =>
      rw [pglActionHomP1_apply]
      simpa [fin6EquivP1_zero, Jgl, gl2, p1J] using (OnePoint.smul_infty_eq_ite (g := Jgl))
  | some z =>
      by_cases hz : z = 0
      · subst hz
        rw [pglActionHomP1_apply]
        simpa [Jgl, gl2, p1J] using (OnePoint.smul_some_eq_ite (g := Jgl) (k := (0 : F5)))
      · rw [pglActionHomP1_apply]
        simpa [Jgl, gl2, p1J, hz] using (OnePoint.smul_some_eq_ite (g := Jgl) (k := z))

lemma pglActionHom_Tgl : pglActionHom Tgl = T := by
  apply Equiv.ext
  intro i
  exact fin6EquivP1.injective <| by
    rw [fin6EquivP1_pglActionHom_apply, pglActionHomP1_Tgl]
    simpa [T] using (fin6EquivP1_liftPerm_apply (τ := p1T) i).symm

lemma pglActionHom_Dgl : pglActionHom Dgl = D := by
  apply Equiv.ext
  intro i
  exact fin6EquivP1.injective <| by
    rw [fin6EquivP1_pglActionHom_apply, pglActionHomP1_Dgl]
    simpa [D] using (fin6EquivP1_liftPerm_apply (τ := p1D) i).symm

lemma pglActionHom_Rgl : pglActionHom Rgl = R := by
  apply Equiv.ext
  intro i
  exact fin6EquivP1.injective <| by
    rw [fin6EquivP1_pglActionHom_apply, pglActionHomP1_Rgl]
    simpa [R] using (fin6EquivP1_liftPerm_apply (τ := p1R) i).symm

lemma pglActionHom_Jgl : pglActionHom Jgl = J := by
  apply Equiv.ext
  intro i
  exact fin6EquivP1.injective <| by
    rw [fin6EquivP1_pglActionHom_apply, pglActionHomP1_Jgl]
    simpa [J] using (fin6EquivP1_liftPerm_apply (τ := p1J) i).symm

lemma T_mem_G : T ∈ G := by
  exact ⟨Tgl, pglActionHom_Tgl⟩

lemma D_mem_G : D ∈ G := by
  exact ⟨Dgl, pglActionHom_Dgl⟩

lemma R_mem_G : R ∈ G := by
  exact ⟨Rgl, pglActionHom_Rgl⟩

lemma J_mem_G : J ∈ G := by
  exact ⟨Jgl, pglActionHom_Jgl⟩

theorem l02_swap_not_mem : sigma ∉ G := by
  intro hsigma
  rcases mem_G_iff.mp hsigma with ⟨g, hg⟩
  have hfixIndex2 : pglActionHom g 2 = 2 := by
    simpa [hg] using sigma_two
  have hfixIndex3 : pglActionHom g 3 = 3 := by
    simpa [hg] using sigma_three
  have hfixIndex4 : pglActionHom g 4 = 4 := by
    simpa [hg] using sigma_four
  have hfix1P1 : pglActionHomP1 g ((1 : F5) : P1) = (1 : F5) := by
    have := congrArg fin6EquivP1 hfixIndex2
    simpa using this
  have hfix2P1 : pglActionHomP1 g ((2 : F5) : P1) = (2 : F5) := by
    have := congrArg fin6EquivP1 hfixIndex3
    simpa using this
  have hfix3P1 : pglActionHomP1 g ((3 : F5) : P1) = (3 : F5) := by
    have := congrArg fin6EquivP1 hfixIndex4
    simpa using this
  have hfix1 : g • ((1 : F5) : P1) = (1 : F5) := by
    simpa [pglActionHomP1_apply] using hfix1P1
  have hfix2 : g • ((2 : F5) : P1) = (2 : F5) := by
    simpa [pglActionHomP1_apply] using hfix2P1
  have hfix3 : g • ((3 : F5) : P1) = (3 : F5) := by
    simpa [pglActionHomP1_apply] using hfix3P1
  have hroot1 : g.fixpointPolynomial.eval (1 : F5) = 0 := by
    simpa using
      (Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff (g := g) (c := (1 : F5))).2
        hfix1
  have hroot2 : g.fixpointPolynomial.eval (2 : F5) = 0 := by
    simpa using
      (Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff (g := g) (c := (2 : F5))).2
        hfix2
  have hroot3 : g.fixpointPolynomial.eval (3 : F5) = 0 := by
    simpa using
      (Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff (g := g) (c := (3 : F5))).2
        hfix3
  have hdeg : g.fixpointPolynomial.natDegree < 3 := by
    have hle : g.fixpointPolynomial.natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_degree_le]
      simpa [Matrix.GeneralLinearGroup.fixpointPolynomial, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (Polynomial.degree_quadratic_le (a := g 1 0) (b := g 1 1 - g 0 0) (c := -(g 0 1)))
    exact lt_of_le_of_lt hle (by decide)
  have hzero : g.fixpointPolynomial = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ({(1 : F5), 2, 3}) ?_ ?_
    · intro z hz
      simp at hz
      rcases hz with rfl | rfl | rfl
      · exact hroot1
      · exact hroot2
      · exact hroot3
    · simpa using hdeg
  rcases (Matrix.GeneralLinearGroup.fixpointPolynomial_eq_zero_iff (g := g)).1 hzero with ⟨a, ha⟩
  have h10' : ((Matrix.scalar (Fin 2) a : Matrix (Fin 2) (Fin 2) F5) 1 0) = g 1 0 := by
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) F5 => M 1 0) ha
  have h10 : g 1 0 = 0 := by
    simpa using h10'.symm
  have hfixInfP1 : pglActionHomP1 g (fin6EquivP1 0) = fin6EquivP1 0 := by
    have hfixInf : g • (fin6EquivP1 0) = fin6EquivP1 0 := by
      simpa [fin6EquivP1_zero] using (OnePoint.smul_infty_eq_self_iff (g := g)).2 h10
    simpa [pglActionHomP1_apply] using hfixInf
  have hmoveIndex0 : pglActionHom g 0 = 1 := by
    simpa [hg] using sigma_zero
  have hmoveInfP1 : pglActionHomP1 g (fin6EquivP1 0) = fin6EquivP1 1 := by
    have := congrArg fin6EquivP1 hmoveIndex0
    simpa using this
  have : fin6EquivP1 0 = fin6EquivP1 1 := by
    exact hfixInfP1.symm.trans hmoveInfP1
  exact Fin.zero_ne_one (fin6EquivP1.injective this)

def finsetSeq (s : Finset (Fin 6)) : BoolSeq 6 :=
  fun i => decide (i ∈ s)

@[simp] theorem finsetSeq_lambda (s : Finset (Fin 6)) :
    (finsetSeq s).lambda = s := by
  ext i
  simp [finsetSeq, BoolSeq.lambda]

@[simp] theorem finsetSeq_rightAct (s : Finset (Fin 6)) (τ : Equiv.Perm (Fin 6)) :
    (finsetSeq s).rightAct τ = finsetSeq (s.map τ.symm.toEmbedding) := by
  apply BoolSeq.ext_lambda
  simp [BoolSeq.lambda_rightAct]

@[simp] theorem finsetSeq_empty :
    finsetSeq (∅ : Finset (Fin 6)) = BoolSeq.zero := by
  funext i
  simp [finsetSeq, BoolSeq.zero]

@[simp] theorem finsetSeq_univ :
    finsetSeq (Finset.univ : Finset (Fin 6)) = BoolSeq.one := by
  funext i
  simp [finsetSeq, BoolSeq.one]

def singletonSeq6 (i : Fin 6) : BoolSeq 6 := finsetSeq {i}
def pairSeq6 (i j : Fin 6) : BoolSeq 6 := finsetSeq {i, j}
def tripleSeq6 (i j k : Fin 6) : BoolSeq 6 := finsetSeq {i, j, k}

@[simp] theorem singletonSeq6_lambda (i : Fin 6) :
    (singletonSeq6 i).lambda = {i} := by
  simp [singletonSeq6]

@[simp] theorem pairSeq6_lambda (i j : Fin 6) :
    (pairSeq6 i j).lambda = {i, j} := by
  simp [pairSeq6]

@[simp] theorem tripleSeq6_lambda (i j k : Fin 6) :
    (tripleSeq6 i j k).lambda = {i, j, k} := by
  simp [tripleSeq6]

@[simp] theorem singletonSeq6_rightAct (i : Fin 6) (τ : Equiv.Perm (Fin 6)) :
    (singletonSeq6 i).rightAct τ = singletonSeq6 (τ⁻¹ i) := by
  simpa [singletonSeq6] using finsetSeq_rightAct ({i} : Finset (Fin 6)) τ

@[simp] theorem pairSeq6_rightAct (i j : Fin 6) (τ : Equiv.Perm (Fin 6)) :
    (pairSeq6 i j).rightAct τ = pairSeq6 (τ⁻¹ i) (τ⁻¹ j) := by
  simpa [pairSeq6] using finsetSeq_rightAct ({i, j} : Finset (Fin 6)) τ

@[simp] theorem tripleSeq6_rightAct (i j k : Fin 6) (τ : Equiv.Perm (Fin 6)) :
    (tripleSeq6 i j k).rightAct τ = tripleSeq6 (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) := by
  simpa [tripleSeq6] using finsetSeq_rightAct ({i, j, k} : Finset (Fin 6)) τ

@[simp] theorem pairSeq6_comm (i j : Fin 6) :
    pairSeq6 i j = pairSeq6 j i := by
  apply BoolSeq.ext_lambda
  simp [pairSeq6, Finset.pair_comm]

@[simp] theorem tripleSeq6_swap₁₂ (i j k : Fin 6) :
    tripleSeq6 i j k = tripleSeq6 j i k := by
  simpa [tripleSeq6] using congrArg finsetSeq (Finset.insert_comm i j ({k} : Finset (Fin 6)))

@[simp] theorem tripleSeq6_swap₂₃ (i j k : Fin 6) :
    tripleSeq6 i j k = tripleSeq6 i k j := by
  have h1 : ({i, j, k} : Finset (Fin 6)) = insert i (insert k ({j} : Finset (Fin 6))) := by
    exact congrArg (insert i) (Finset.insert_comm j k (∅ : Finset (Fin 6)))
  simpa [tripleSeq6] using congrArg finsetSeq h1

@[simp] theorem tripleSeq6_swap₁₃ (i j k : Fin 6) :
    tripleSeq6 i j k = tripleSeq6 k j i := by
  have h1 : ({i, j, k} : Finset (Fin 6)) = insert i (insert k ({j} : Finset (Fin 6))) := by
    exact congrArg (insert i) (Finset.insert_comm j k (∅ : Finset (Fin 6)))
  have h2 : insert i (insert k ({j} : Finset (Fin 6))) = insert k (insert i ({j} : Finset (Fin 6))) :=
    Finset.insert_comm i k ({j} : Finset (Fin 6))
  have h3 : insert k (insert i ({j} : Finset (Fin 6))) = ({k, j, i} : Finset (Fin 6)) := by
    exact congrArg (insert k) (Finset.insert_comm i j (∅ : Finset (Fin 6)))
  simpa [tripleSeq6] using congrArg finsetSeq (h1.trans (h2.trans h3))

theorem rank_complement (A : BoolSeq 6) :
    rank A.complement = 6 - rank A := by
  unfold rank
  simpa [BoolSeq.lambda_complement] using Finset.card_compl (A.lambda)

theorem eq_zero_of_rank_zero {A : BoolSeq 6} (hA : rank A = 0) :
    A = BoolSeq.zero := by
  have hCard : A.lambda.card = 0 := by simpa [rank] using hA
  have hEmpty : A.lambda = ∅ := Finset.card_eq_zero.mp hCard
  apply BoolSeq.ext_lambda
  simpa [hEmpty] using (BoolSeq.lambda_zero : (BoolSeq.zero : BoolSeq 6).lambda = ∅).symm

theorem exists_singletonSeq6_of_rank_one {A : BoolSeq 6} (hA : rank A = 1) :
    ∃ i : Fin 6, A = singletonSeq6 i := by
  have hCard : A.lambda.card = 1 := by simpa [rank] using hA
  rcases Finset.card_eq_one.mp hCard with ⟨i, hi⟩
  exact ⟨i, BoolSeq.ext_lambda <| by simpa [singletonSeq6] using hi⟩

theorem exists_pairSeq6_of_rank_two {A : BoolSeq 6} (hA : rank A = 2) :
    ∃ i j : Fin 6, i ≠ j ∧ A = pairSeq6 i j := by
  have hCard : A.lambda.card = 2 := by simpa [rank] using hA
  rcases Finset.card_eq_two.mp hCard with ⟨i, j, hij, hijA⟩
  exact ⟨i, j, hij, BoolSeq.ext_lambda <| by simpa [pairSeq6] using hijA⟩

theorem exists_tripleSeq6_of_rank_three {A : BoolSeq 6} (hA : rank A = 3) :
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A = tripleSeq6 i j k := by
  have hCard : A.lambda.card = 3 := by simpa [rank] using hA
  rcases Finset.card_eq_three.mp hCard with ⟨i, j, k, hij, hik, hjk, hijkA⟩
  exact ⟨i, j, k, hij, hik, hjk, BoolSeq.ext_lambda <| by simpa [tripleSeq6] using hijkA⟩

theorem exists_point_not_mem_of_card_lt_six {s : Finset (Fin 6)} (hs : s.card < 6) :
    ∃ i : Fin 6, i ∉ s := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hsuniv : s = Finset.univ := by
    ext i
    simp [h i]
  have : ¬ s.card < 6 := by simpa [hsuniv]
  exact this hs

theorem exists_two_points_away (i : Fin 6) :
    ∃ j k : Fin 6, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  obtain ⟨j, hj⟩ := exists_point_not_mem_of_card_lt_six (s := ({i} : Finset (Fin 6))) (by simp)
  have hij : i ≠ j := by
    intro hij
    exact hj (by simpa [hij])
  obtain ⟨k, hk⟩ :=
    exists_point_not_mem_of_card_lt_six (s := ({i, j} : Finset (Fin 6))) (by simp [hij])
  refine ⟨j, k, ?_, ?_, ?_⟩
  · intro hkj
    exact hk (by simp [hkj])
  · intro hji
    exact hj (by simpa [hji])
  · intro hki
    exact hk (by simp [hki])

theorem exists_point_away_pair {i j : Fin 6} (hij : i ≠ j) :
    ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
  obtain ⟨k, hk⟩ :=
    exists_point_not_mem_of_card_lt_six (s := ({i, j} : Finset (Fin 6))) (by simp [hij])
  refine ⟨k, ?_, ?_⟩
  · intro hki
    exact hk (by simp [hki])
  · intro hkj
    exact hk (by simp [hkj])

theorem eq_of_complement_eq {A B : BoolSeq 6} (h : A.complement = B.complement) : A = B := by
  have h' := congrArg BoolSeq.complement h
  simpa using h'

theorem exists_gl_send_triple_to_std
    {p q r : P1} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ g : GL (Fin 2) F5,
      pglActionHomP1 g p = (none : P1) ∧
      pglActionHomP1 g q = ((0 : F5) : P1) ∧
      pglActionHomP1 g r = ((1 : F5) : P1) := by
  rcases p with _ | a
  · rcases q with _ | b
    · exact False.elim (hpq rfl)
    · rcases r with _ | c
      · exact False.elim (hpr rfl)
      · have hbc : b ≠ c := by
          intro h
          exact hqr (by simpa [h])
        have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
        let g : GL (Fin 2) F5 := gl2 1 (-b) 0 (c - b) (by simpa [sub_eq_add_neg] using hcb)
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [pglActionHomP1_apply]
          simpa [P1, g, gl2] using (OnePoint.smul_infty_eq_ite (g := g))
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * b + g 1 1 ≠ 0 := by
            simpa [g, gl2, sub_eq_add_neg] using hcb
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := b))
          rw [if_neg hden] at htmp
          have htmp' : g • ((b : F5) : P1) = ((0 : F5) : P1) := by
            simpa [P1, g, gl2, sub_eq_add_neg] using htmp
          simpa [P1] using htmp'
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * c + g 1 1 ≠ 0 := by
            simpa [g, gl2, sub_eq_add_neg] using hcb
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := c))
          rw [if_neg hden] at htmp
          have hnum : g 0 0 * c + g 0 1 = c - b := by
            simp [g, gl2, sub_eq_add_neg]
          have hdeneq : g 1 0 * c + g 1 1 = c - b := by
            simp [g, gl2, sub_eq_add_neg]
          rw [hnum, hdeneq] at htmp
          have htmp' : g • ((c : F5) : P1) = ((1 : F5) : P1) := by
            have hone : (c - b) / (c - b) = (1 : F5) := by
              field_simp [hcb]
            simpa [P1, hone] using htmp
          simpa [P1] using htmp'
  · rcases q with _ | b
    · rcases r with _ | c
      · exact False.elim (hqr rfl)
      · have hac : a ≠ c := by
          intro h
          exact hpr (by simpa [h])
        have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
        let g : GL (Fin 2) F5 := gl2 0 (c - a) 1 (-a) (by
          simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using neg_ne_zero.mpr hca)
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [pglActionHomP1_apply]
          have hzero : g 1 0 * a + g 1 1 = 0 := by
            simp [g, gl2, sub_eq_add_neg]
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := a))
          rw [if_pos hzero] at htmp
          simpa [P1] using htmp
        · rw [pglActionHomP1_apply]
          simpa [P1, g, gl2] using (OnePoint.smul_infty_eq_ite (g := g))
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * c + g 1 1 ≠ 0 := by
            simpa [g, gl2, sub_eq_add_neg] using hca
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := c))
          rw [if_neg hden] at htmp
          have hnum : g 0 0 * c + g 0 1 = c - a := by
            simp [g, gl2, sub_eq_add_neg]
          have hdeneq : g 1 0 * c + g 1 1 = c - a := by
            simp [g, gl2, sub_eq_add_neg]
          rw [hnum, hdeneq] at htmp
          have htmp' : g • ((c : F5) : P1) = ((1 : F5) : P1) := by
            have hone : (c - a) / (c - a) = (1 : F5) := by
              field_simp [hca]
            simpa [P1, hone] using htmp
          simpa [P1] using htmp'
    · rcases r with _ | c
      · have hab : a ≠ b := by
          intro h
          exact hpq (by simpa [h])
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        let g : GL (Fin 2) F5 := gl2 1 (-b) 1 (-a) (by
          simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, add_comm] using hba)
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [pglActionHomP1_apply]
          have hzero : g 1 0 * a + g 1 1 = 0 := by
            simp [g, gl2, sub_eq_add_neg]
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := a))
          rw [if_pos hzero] at htmp
          simpa [P1] using htmp
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * b + g 1 1 ≠ 0 := by
            simpa [g, gl2, sub_eq_add_neg, add_comm] using hba
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := b))
          rw [if_neg hden] at htmp
          have htmp' : g • ((b : F5) : P1) = ((0 : F5) : P1) := by
            simpa [P1, g, gl2, sub_eq_add_neg, hba, add_comm] using htmp
          simpa [P1] using htmp'
        · rw [pglActionHomP1_apply]
          simpa [P1, g, gl2] using (OnePoint.smul_infty_eq_ite (g := g))
      · have hab : a ≠ b := by
          intro h
          exact hpq (by simpa [h])
        have hac : a ≠ c := by
          intro h
          exact hpr (by simpa [h])
        have hbc : b ≠ c := by
          intro h
          exact hqr (by simpa [h])
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
        have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
        have hdet :
            (c - a) * (-(c - b) * a) - (-(c - a) * b) * (c - b) ≠ 0 := by
          have hmul :
              (c - a) * (-(c - b) * a) - (-(c - a) * b) * (c - b) =
                (c - a) * (c - b) * (b - a) := by
            ring
          rw [hmul]
          exact mul_ne_zero (mul_ne_zero hca hcb) hba
        let g : GL (Fin 2) F5 := gl2 (c - a) (-(c - a) * b) (c - b) (-(c - b) * a) hdet
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [pglActionHomP1_apply]
          have hzero : g 1 0 * a + g 1 1 = 0 := by
            have hcalc : g 1 0 * a + g 1 1 = a * (c - b) + a * (b - c) := by
              simp [g, gl2, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
            rw [hcalc]
            ring
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := a))
          rw [if_pos hzero] at htmp
          simpa [P1] using htmp
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * b + g 1 1 ≠ 0 := by
            have hcalc : g 1 0 * b + g 1 1 = (c - b) * (b - a) := by
              calc
                g 1 0 * b + g 1 1 = (c - b) * b + (-(c - b) * a) := by
                  simp [g, gl2]
                _ = (c - b) * (b - a) := by
                  ring
            rw [hcalc]
            exact mul_ne_zero hcb hba
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := b))
          rw [if_neg hden] at htmp
          have hnum : g 0 0 * b + g 0 1 = 0 := by
            calc
              g 0 0 * b + g 0 1 = (c - a) * b + (-(c - a) * b) := by
                simp [g, gl2]
              _ = 0 := by ring
          have hdeneq : g 1 0 * b + g 1 1 = (c - b) * (b - a) := by
            calc
              g 1 0 * b + g 1 1 = (c - b) * b + (-(c - b) * a) := by
                simp [g, gl2]
              _ = (c - b) * (b - a) := by ring
          rw [hnum, hdeneq] at htmp
          have htmp' : g • ((b : F5) : P1) = ((0 : F5) : P1) := by
            simpa [P1] using htmp
          simpa [P1] using htmp'
        · rw [pglActionHomP1_apply]
          have hden : g 1 0 * c + g 1 1 ≠ 0 := by
            have hcalc : g 1 0 * c + g 1 1 = (c - b) * (c - a) := by
              calc
                g 1 0 * c + g 1 1 = (c - b) * c + (-(c - b) * a) := by
                  simp [g, gl2]
                _ = (c - b) * (c - a) := by ring
            rw [hcalc]
            exact mul_ne_zero hcb hca
          have htmp := (OnePoint.smul_some_eq_ite (g := g) (k := c))
          rw [if_neg hden] at htmp
          have hnum : g 0 0 * c + g 0 1 = (c - a) * (c - b) := by
            calc
              g 0 0 * c + g 0 1 = (c - a) * c + (-(c - a) * b) := by
                simp [g, gl2]
              _ = (c - a) * (c - b) := by ring
          have hdeneq : g 1 0 * c + g 1 1 = (c - b) * (c - a) := by
            calc
              g 1 0 * c + g 1 1 = (c - b) * c + (-(c - b) * a) := by
                simp [g, gl2]
              _ = (c - b) * (c - a) := by ring
          rw [hnum, hdeneq] at htmp
          have htmp' : g • ((c : F5) : P1) = ((1 : F5) : P1) := by
            have hone : ((c - a) * (c - b)) / ((c - b) * (c - a)) = (1 : F5) := by
              rw [mul_comm (c - b) (c - a)]
              field_simp [mul_ne_zero hca hcb]
            simpa [P1, hone] using htmp
          simpa [P1] using htmp'

theorem exists_G_map_ordered_distinct_triple
    {i j k i' j' k' : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi'j' : i' ≠ j') (hi'k' : i' ≠ k') (hj'k' : j' ≠ k') :
    ∃ g : G, (g : Equiv.Perm (Fin 6)) i = i' ∧
      (g : Equiv.Perm (Fin 6)) j = j' ∧
      (g : Equiv.Perm (Fin 6)) k = k' := by
  obtain ⟨γ, hγi, hγj, hγk⟩ :=
    exists_gl_send_triple_to_std
      (p := fin6EquivP1 i) (q := fin6EquivP1 j) (r := fin6EquivP1 k)
      (by intro h; exact hij (fin6EquivP1.injective h))
      (by intro h; exact hik (fin6EquivP1.injective h))
      (by intro h; exact hjk (fin6EquivP1.injective h))
  obtain ⟨δ, hδi, hδj, hδk⟩ :=
    exists_gl_send_triple_to_std
      (p := fin6EquivP1 i') (q := fin6EquivP1 j') (r := fin6EquivP1 k')
      (by intro h; exact hi'j' (fin6EquivP1.injective h))
      (by intro h; exact hi'k' (fin6EquivP1.injective h))
      (by intro h; exact hj'k' (fin6EquivP1.injective h))
  have hδback_i : pglActionHomP1 δ⁻¹ (none : P1) = fin6EquivP1 i' := by
    apply (pglActionHomP1 δ).injective
    simp [MonoidHom.map_inv, hδi]
  have hδback_j : pglActionHomP1 δ⁻¹ (((0 : F5) : P1)) = fin6EquivP1 j' := by
    apply (pglActionHomP1 δ).injective
    simp [MonoidHom.map_inv, hδj]
  have hδback_k : pglActionHomP1 δ⁻¹ (((1 : F5) : P1)) = fin6EquivP1 k' := by
    apply (pglActionHomP1 δ).injective
    simp [MonoidHom.map_inv, hδk]
  refine ⟨⟨pglActionHom (δ⁻¹ * γ), ⟨δ⁻¹ * γ, rfl⟩⟩, ?_, ?_, ?_⟩
  · apply fin6EquivP1.injective
    rw [fin6EquivP1_pglActionHom_apply]
    simpa [MonoidHom.map_mul, hγi] using hδback_i
  · apply fin6EquivP1.injective
    rw [fin6EquivP1_pglActionHom_apply]
    simpa [MonoidHom.map_mul, hγj] using hδback_j
  · apply fin6EquivP1.injective
    rw [fin6EquivP1_pglActionHom_apply]
    simpa [MonoidHom.map_mul, hγk] using hδback_k

theorem exists_G_map_point (i j : Fin 6) :
    ∃ g : G, (g : Equiv.Perm (Fin 6)) i = j := by
  obtain ⟨a, b, hab, hai, hbi⟩ := exists_two_points_away i
  obtain ⟨a', b', hab', haj, hbj⟩ := exists_two_points_away j
  obtain ⟨g, hgi, -, -⟩ :=
    exists_G_map_ordered_distinct_triple
      (i := i) (j := a) (k := b) (i' := j) (j' := a') (k' := b')
      hai.symm hbi.symm hab haj.symm hbj.symm hab'
  exact ⟨g, hgi⟩

theorem exists_G_map_ordered_pair
    {i j i' j' : Fin 6} (hij : i ≠ j) (hi'j' : i' ≠ j') :
    ∃ g : G, (g : Equiv.Perm (Fin 6)) i = i' ∧
      (g : Equiv.Perm (Fin 6)) j = j' := by
  obtain ⟨k, hki, hkj⟩ := exists_point_away_pair hij
  obtain ⟨k', hk'i', hk'j'⟩ := exists_point_away_pair hi'j'
  obtain ⟨g, hgi, hgj, _⟩ :=
    exists_G_map_ordered_distinct_triple
      (i := i) (j := j) (k := k) (i' := i') (j' := j') (k' := k')
      hij hki.symm hkj.symm hi'j' hk'i'.symm hk'j'.symm
  exact ⟨g, hgi, hgj⟩

theorem transport_rank_zero {A B : BoolSeq 6}
    (hA : rank A = 0) (hB : rank B = 0) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = B := by
  rw [eq_zero_of_rank_zero hA, eq_zero_of_rank_zero hB]
  exact ⟨1, by simp⟩

theorem transport_rank_one {A B : BoolSeq 6}
    (hA : rank A = 1) (hB : rank B = 1) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = B := by
  rcases exists_singletonSeq6_of_rank_one hA with ⟨i, rfl⟩
  rcases exists_singletonSeq6_of_rank_one hB with ⟨j, rfl⟩
  rcases exists_G_map_point i j with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  simpa [hg]

theorem transport_rank_two {A B : BoolSeq 6}
    (hA : rank A = 2) (hB : rank B = 2) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = B := by
  rcases exists_pairSeq6_of_rank_two hA with ⟨i, j, hij, rfl⟩
  rcases exists_pairSeq6_of_rank_two hB with ⟨i', j', hi'j', rfl⟩
  rcases exists_G_map_ordered_pair hij hi'j' with ⟨g, hgi, hgj⟩
  refine ⟨g⁻¹, ?_⟩
  simpa [hgi, hgj]

theorem transport_rank_three {A B : BoolSeq 6}
    (hA : rank A = 3) (hB : rank B = 3) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = B := by
  rcases exists_tripleSeq6_of_rank_three hA with ⟨i, j, k, hij, hik, hjk, rfl⟩
  rcases exists_tripleSeq6_of_rank_three hB with ⟨i', j', k', hi'j', hi'k', hj'k', rfl⟩
  rcases exists_G_map_ordered_distinct_triple hij hik hjk hi'j' hi'k' hj'k' with
    ⟨g, hgi, hgj, hgk⟩
  refine ⟨g⁻¹, ?_⟩
  simpa [hgi, hgj, hgk]

theorem exists_G_transport_of_same_rank {A B : BoolSeq 6}
    (hAB : rank A = rank B) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = B := by
  have hAmax : rank A ≤ 6 := by
    simpa [rank] using Finset.card_le_univ A.lambda
  interval_cases hA : rank A
  · have hB : rank B = 0 := by omega
    exact transport_rank_zero hA hB
  · have hB : rank B = 1 := by omega
    exact transport_rank_one hA hB
  · have hB : rank B = 2 := by omega
    exact transport_rank_two hA hB
  · have hB : rank B = 3 := by omega
    exact transport_rank_three hA hB
  · have hAc : rank A.complement = 2 := by
      calc
        rank A.complement = 6 - rank A := rank_complement A
        _ = 2 := by omega
    have hBc : rank B.complement = 2 := by
      calc
        rank B.complement = 6 - rank B := rank_complement B
        _ = 2 := by omega
    rcases transport_rank_two hAc hBc with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    exact eq_of_complement_eq (A := A.rightAct (g : Equiv.Perm (Fin 6))) (B := B) <|
      by simpa [complement_rightAct] using hg
  · have hAc : rank A.complement = 1 := by
      calc
        rank A.complement = 6 - rank A := rank_complement A
        _ = 1 := by omega
    have hBc : rank B.complement = 1 := by
      calc
        rank B.complement = 6 - rank B := rank_complement B
        _ = 1 := by omega
    rcases transport_rank_one hAc hBc with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    exact eq_of_complement_eq (A := A.rightAct (g : Equiv.Perm (Fin 6))) (B := B) <|
      by simpa [complement_rightAct] using hg
  · have hAc : rank A.complement = 0 := by
      calc
        rank A.complement = 6 - rank A := rank_complement A
        _ = 0 := by omega
    have hBc : rank B.complement = 0 := by
      calc
        rank B.complement = 6 - rank B := rank_complement B
        _ = 0 := by omega
    rcases transport_rank_zero hAc hBc with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    exact eq_of_complement_eq (A := A.rightAct (g : Equiv.Perm (Fin 6))) (B := B) <|
      by simpa [complement_rightAct] using hg

theorem eq_one_of_rank_six {A : BoolSeq 6} (hA : rank A = 6) :
    A = BoolSeq.one := by
  apply eq_of_complement_eq (A := A) (B := BoolSeq.one)
  have hAc : rank A.complement = 0 := by
    calc
      rank A.complement = 6 - rank A := rank_complement A
      _ = 0 := by omega
  simpa using (eq_zero_of_rank_zero hAc : A.complement = BoolSeq.zero)

theorem exists_point_mem_of_rank_pos {A : BoolSeq 6} (hA : 0 < rank A) :
    ∃ i : Fin 6, A i = true := by
  have hCard : 0 < A.lambda.card := by
    simpa [rank] using hA
  rcases Finset.card_pos.mp hCard with ⟨i, hi⟩
  exact ⟨i, by simpa [BoolSeq.lambda] using hi⟩

theorem exists_point_not_mem_of_rank_lt_six {A : BoolSeq 6} (hA : rank A < 6) :
    ∃ i : Fin 6, A i = false := by
  obtain ⟨i, hi⟩ := exists_point_not_mem_of_card_lt_six (s := A.lambda) (by simpa [rank] using hA)
  exact ⟨i, by simpa [BoolSeq.lambda] using hi⟩

theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp at h ⊢

theorem exists_stabilizer_map_mem {A : BoolSeq 6} {i j : Fin 6}
    (hi : A i = true) (hj : A j = true) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = A ∧ (g : Equiv.Perm (Fin 6)) i = j := by
  have hAmax : rank A ≤ 6 := by
    simpa [rank] using Finset.card_le_univ A.lambda
  interval_cases hA : rank A
  · have hA0 : A = BoolSeq.zero := eq_zero_of_rank_zero hA
    exfalso
    have hi0 : BoolSeq.zero i = true := by simpa [hA0] using hi
    simp [BoolSeq.zero] at hi0
  · rcases exists_singletonSeq6_of_rank_one hA with ⟨a, rfl⟩
    have hi' : i = a := by simpa [singletonSeq6, finsetSeq] using hi
    have hj' : j = a := by simpa [singletonSeq6, finsetSeq] using hj
    subst i
    subst j
    exact ⟨1, by simp, by simp⟩
  · rcases exists_pairSeq6_of_rank_two hA with ⟨a, b, hab, rfl⟩
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp, by simp⟩
    · have hi' : i = a ∨ i = b := by
        simpa [pairSeq6, finsetSeq, hab] using hi
      have hj' : j = a ∨ j = b := by
        simpa [pairSeq6, finsetSeq, hab] using hj
      obtain ⟨u, hua, hub⟩ := exists_point_away_pair hab
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := b) (k := u) (i' := b) (j' := a) (k' := u)
          hab hua.symm hub.symm hab.symm hub.symm hua.symm with
        ⟨g, hga, hgb, _⟩
      have hginv_a : (g : Equiv.Perm (Fin 6))⁻¹ a = b := by
        apply (g : Equiv.Perm (Fin 6)).injective
        simpa using hgb.symm
      have hginv_b : (g : Equiv.Perm (Fin 6))⁻¹ b = a := by
        apply (g : Equiv.Perm (Fin 6)).injective
        simpa using hga.symm
      have hstab : (pairSeq6 a b).rightAct (g : Equiv.Perm (Fin 6)) = pairSeq6 a b := by
        simpa [hginv_a, hginv_b] using
          (pairSeq6_rightAct a b (g : Equiv.Perm (Fin 6)))
      rcases hi' with hia | hib <;> rcases hj' with hja | hjb
      · exact False.elim (hij (hia.trans hja.symm))
      · subst i; subst j; exact ⟨g, hstab, hga⟩
      · subst i; subst j; exact ⟨g, hstab, hgb⟩
      · exact False.elim (hij (hib.trans hjb.symm))
  · rcases exists_tripleSeq6_of_rank_three hA with ⟨a, b, c, hab, hac, hbc, rfl⟩
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp, by simp⟩
    · have hi' : i = a ∨ i = b ∨ i = c := by
        simpa [tripleSeq6, finsetSeq, hab, hac, hbc] using hi
      have hj' : j = a ∨ j = b ∨ j = c := by
        simpa [tripleSeq6, finsetSeq, hab, hac, hbc] using hj
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := b) (k := c) (i' := b) (j' := a) (k' := c)
          hab hac hbc hab.symm hbc hac with
        ⟨gab, hab_a, hab_b, hab_c⟩
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := b) (k := c) (i' := c) (j' := b) (k' := a)
          hab hac hbc hbc.symm hac.symm hab.symm with
        ⟨gac, hac_a, hac_b, hac_c⟩
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := b) (k := c) (i' := a) (j' := c) (k' := b)
          hab hac hbc hac hab hbc.symm with
        ⟨gbc, hbc_a, hbc_b, hbc_c⟩
      have hstab_ab : (tripleSeq6 a b c).rightAct (gab : Equiv.Perm (Fin 6)) = tripleSeq6 a b c := by
        have hginv_a : (gab : Equiv.Perm (Fin 6))⁻¹ a = b := by
          apply (gab : Equiv.Perm (Fin 6)).injective
          simpa using hab_b.symm
        have hginv_b : (gab : Equiv.Perm (Fin 6))⁻¹ b = a := by
          apply (gab : Equiv.Perm (Fin 6)).injective
          simpa using hab_a.symm
        have hginv_c : (gab : Equiv.Perm (Fin 6))⁻¹ c = c := by
          apply (gab : Equiv.Perm (Fin 6)).injective
          simpa using hab_c.symm
        simpa [hginv_a, hginv_b, hginv_c] using
          (tripleSeq6_rightAct a b c (gab : Equiv.Perm (Fin 6)))
      have hstab_ac : (tripleSeq6 a b c).rightAct (gac : Equiv.Perm (Fin 6)) = tripleSeq6 a b c := by
        have hginv_a : (gac : Equiv.Perm (Fin 6))⁻¹ a = c := by
          apply (gac : Equiv.Perm (Fin 6)).injective
          simpa using hac_c.symm
        have hginv_b : (gac : Equiv.Perm (Fin 6))⁻¹ b = b := by
          apply (gac : Equiv.Perm (Fin 6)).injective
          simpa using hac_b.symm
        have hginv_c : (gac : Equiv.Perm (Fin 6))⁻¹ c = a := by
          apply (gac : Equiv.Perm (Fin 6)).injective
          simpa using hac_a.symm
        simpa [hginv_a, hginv_b, hginv_c] using
          (tripleSeq6_rightAct a b c (gac : Equiv.Perm (Fin 6)))
      have hstab_bc : (tripleSeq6 a b c).rightAct (gbc : Equiv.Perm (Fin 6)) = tripleSeq6 a b c := by
        have hginv_a : (gbc : Equiv.Perm (Fin 6))⁻¹ a = a := by
          apply (gbc : Equiv.Perm (Fin 6)).injective
          simpa using hbc_a.symm
        have hginv_b : (gbc : Equiv.Perm (Fin 6))⁻¹ b = c := by
          apply (gbc : Equiv.Perm (Fin 6)).injective
          simpa using hbc_c.symm
        have hginv_c : (gbc : Equiv.Perm (Fin 6))⁻¹ c = b := by
          apply (gbc : Equiv.Perm (Fin 6)).injective
          simpa using hbc_b.symm
        simpa [hginv_a, hginv_b, hginv_c] using
          (tripleSeq6_rightAct a b c (gbc : Equiv.Perm (Fin 6)))
      rcases hi' with hia | hib | hic <;> rcases hj' with hja | hjb | hjc
      · exact False.elim (hij (hia.trans hja.symm))
      · subst i; subst j; exact ⟨gab, hstab_ab, hab_a⟩
      · subst i; subst j; exact ⟨gac, hstab_ac, hac_a⟩
      · subst i; subst j; exact ⟨gab, hstab_ab, hab_b⟩
      · exact False.elim (hij (hib.trans hjb.symm))
      · subst i; subst j; exact ⟨gbc, hstab_bc, hbc_b⟩
      · subst i; subst j; exact ⟨gac, hstab_ac, hac_c⟩
      · subst i; subst j; exact ⟨gbc, hstab_bc, hbc_c⟩
      · exact False.elim (hij (hic.trans hjc.symm))
  · have hAc : rank A.complement = 2 := by
      calc
        rank A.complement = 6 - rank A := rank_complement A
        _ = 2 := by omega
    rcases exists_pairSeq6_of_rank_two hAc with ⟨a, b, hab, hAcEq⟩
    have hAeq : A = (pairSeq6 a b).complement := by
      apply eq_of_complement_eq (A := A) (B := (pairSeq6 a b).complement)
      simpa [hAcEq]
    rw [hAeq] at hi hj ⊢
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp, by simp⟩
    · have hia : i ≠ a ∧ i ≠ b := by
        simpa [BoolSeq.complement, pairSeq6, finsetSeq, hab] using hi
      have hja : j ≠ a ∧ j ≠ b := by
        simpa [BoolSeq.complement, pairSeq6, finsetSeq, hab] using hj
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := b) (k := i) (i' := a) (j' := b) (k' := j)
          hab hia.1.symm hia.2.symm hab hja.1.symm hja.2.symm with
        ⟨g, hga, hgb, hgi⟩
      have hginv_a : (g : Equiv.Perm (Fin 6))⁻¹ a = a := by
        apply (g : Equiv.Perm (Fin 6)).injective
        simpa using hga.symm
      have hginv_b : (g : Equiv.Perm (Fin 6))⁻¹ b = b := by
        apply (g : Equiv.Perm (Fin 6)).injective
        simpa using hgb.symm
      have hpair : (pairSeq6 a b).rightAct (g : Equiv.Perm (Fin 6)) = pairSeq6 a b := by
        simpa [hginv_a, hginv_b] using
          (pairSeq6_rightAct a b (g : Equiv.Perm (Fin 6)))
      refine ⟨g, ?_, hgi⟩
      apply eq_of_complement_eq
      simpa [complement_rightAct] using hpair
  · have hAc : rank A.complement = 1 := by
      calc
        rank A.complement = 6 - rank A := rank_complement A
        _ = 1 := by omega
    rcases exists_singletonSeq6_of_rank_one hAc with ⟨a, hAcEq⟩
    have hAeq : A = (singletonSeq6 a).complement := by
      apply eq_of_complement_eq (A := A) (B := (singletonSeq6 a).complement)
      simpa [hAcEq]
    rw [hAeq] at hi hj ⊢
    by_cases hij : i = j
    · subst j
      exact ⟨1, by simp, by simp⟩
    · have hia : i ≠ a := by
        intro h
        subst i
        simpa [BoolSeq.complement, singletonSeq6, finsetSeq] using hi
      have hja : j ≠ a := by
        intro h
        subst j
        simpa [BoolSeq.complement, singletonSeq6, finsetSeq] using hj
      obtain ⟨u, hu⟩ :=
        exists_point_not_mem_of_card_lt_six (s := ({a, i, j} : Finset (Fin 6))) (by
          have hcard : ({a, i, j} : Finset (Fin 6)).card ≤ 3 := by
            simpa using (Finset.card_le_three : ({a, i, j} : Finset (Fin 6)).card ≤ 3)
          exact lt_of_le_of_lt hcard (by decide))
      have hua : u ≠ a := by
        intro h
        exact hu (by simp [h])
      have hui : u ≠ i := by
        intro h
        exact hu (by simp [h])
      have huj : u ≠ j := by
        intro h
        exact hu (by simp [h])
      rcases exists_G_map_ordered_distinct_triple
          (i := a) (j := i) (k := u) (i' := a) (j' := j) (k' := u)
          hia.symm hua.symm hui.symm hja.symm hua.symm huj.symm with
        ⟨g, hga, hgi, _⟩
      have hginv_a : (g : Equiv.Perm (Fin 6))⁻¹ a = a := by
        apply (g : Equiv.Perm (Fin 6)).injective
        simpa using hga.symm
      have hsing : (singletonSeq6 a).rightAct (g : Equiv.Perm (Fin 6)) = singletonSeq6 a := by
        simpa [hginv_a] using
          (singletonSeq6_rightAct a (g : Equiv.Perm (Fin 6)))
      refine ⟨g, ?_, hgi⟩
      apply eq_of_complement_eq
      simpa [complement_rightAct] using hsing
  · have hA1 : A = BoolSeq.one := eq_one_of_rank_six hA
    rw [hA1] at hi hj ⊢
    rcases exists_G_map_point i j with ⟨g, hgi⟩
    exact ⟨g, by simp, hgi⟩

theorem exists_stabilizer_map_complement {A : BoolSeq 6} {i j : Fin 6}
    (hi : A i = false) (hj : A j = false) :
    ∃ g : G, A.rightAct (g : Equiv.Perm (Fin 6)) = A ∧ (g : Equiv.Perm (Fin 6)) i = j := by
  have hi' : A.complement i = true := by simpa [BoolSeq.complement] using hi
  have hj' : A.complement j = true := by simpa [BoolSeq.complement] using hj
  rcases exists_stabilizer_map_mem (A := A.complement) hi' hj' with ⟨g, hg, hgi⟩
  refine ⟨g, ?_, hgi⟩
  apply eq_of_complement_eq
  simpa [complement_rightAct] using hg

theorem le_fixed_on_mem {A B : BoolSeq 6} (hAB : BoolSeq.le G A B)
    {i j : Fin 6} (hi : A i = true) (hj : A j = true) :
    B i = B j := by
  rcases exists_stabilizer_map_mem (A := A) hi hj with ⟨g, hgA, hgi⟩
  have hfix := (BoolSeq.le_iff_rightAct G A B).1 hAB g hgA
  have hval := congrArg (fun x => x i) hfix
  simpa [BoolSeq.rightAct, hgi] using hval.symm

theorem le_fixed_on_complement {A B : BoolSeq 6} (hAB : BoolSeq.le G A B)
    {i j : Fin 6} (hi : A i = false) (hj : A j = false) :
    B i = B j := by
  rcases exists_stabilizer_map_complement (A := A) hi hj with ⟨g, hgA, hgi⟩
  have hfix := (BoolSeq.le_iff_rightAct G A B).1 hAB g hgA
  have hval := congrArg (fun x => x i) hfix
  simpa [BoolSeq.rightAct, hgi] using hval.symm

theorem fixed_target_four_cells {A B : BoolSeq 6} (hAB : BoolSeq.le G A B) :
    B = BoolSeq.zero ∨ B = BoolSeq.one ∨ B = A ∨ B = A.complement := by
  have hAmax : rank A ≤ 6 := by
    simpa [rank] using Finset.card_le_univ A.lambda
  by_cases hA0 : rank A = 0
  · have hAzero : A = BoolSeq.zero := eq_zero_of_rank_zero hA0
    by_cases hB0 : B 0 = true
    · exact Or.inr <| Or.inl <| by
        funext x
        calc
          B x = B 0 := le_fixed_on_complement (A := BoolSeq.zero) (B := B)
            (by simpa [hAzero] using hAB) (by simp [BoolSeq.zero]) (by simp [BoolSeq.zero])
          _ = true := hB0
          _ = BoolSeq.one x := by simp [BoolSeq.one]
    · exact Or.inl <| by
        have hB0f : B 0 = false := bool_eq_false_of_ne_true hB0
        funext x
        calc
          B x = B 0 := le_fixed_on_complement (A := BoolSeq.zero) (B := B)
            (by simpa [hAzero] using hAB) (by simp [BoolSeq.zero]) (by simp [BoolSeq.zero])
          _ = false := hB0f
          _ = BoolSeq.zero x := by simp [BoolSeq.zero]
  · by_cases hA6 : rank A = 6
    · have hAone : A = BoolSeq.one := eq_one_of_rank_six hA6
      by_cases hB0 : B 0 = true
      · exact Or.inr <| Or.inl <| by
          funext x
          calc
            B x = B 0 := le_fixed_on_mem (A := BoolSeq.one) (B := B)
              (by simpa [hAone] using hAB) (by simp [BoolSeq.one]) (by simp [BoolSeq.one])
            _ = true := hB0
            _ = BoolSeq.one x := by simp [BoolSeq.one]
      · exact Or.inl <| by
          have hB0f : B 0 = false := bool_eq_false_of_ne_true hB0
          funext x
          calc
            B x = B 0 := le_fixed_on_mem (A := BoolSeq.one) (B := B)
              (by simpa [hAone] using hAB) (by simp [BoolSeq.one]) (by simp [BoolSeq.one])
            _ = false := hB0f
            _ = BoolSeq.zero x := by simp [BoolSeq.zero]
    · have hApos : 0 < rank A := by omega
      have hAlt : rank A < 6 := by omega
      obtain ⟨iA, hiA⟩ := exists_point_mem_of_rank_pos hApos
      obtain ⟨jC, hjC⟩ := exists_point_not_mem_of_rank_lt_six hAlt
      by_cases hBi : B iA = true
      · by_cases hBj : B jC = true
        · exact Or.inr <| Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hAB hAx hiA
                _ = BoolSeq.one x := by simp [BoolSeq.one, hBi]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hAB hAxF hjC
                _ = BoolSeq.one x := by simp [BoolSeq.one, hBj]
        · have hBjF : B jC = false := by
            exact bool_eq_false_of_ne_true hBj
          exact Or.inr <| Or.inr <| Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hAB hAx hiA
                _ = A x := by simp [hAx, hBi]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hAB hAxF hjC
                _ = A x := by simp [hAxF, hBjF]
      · by_cases hBj : B jC = true
        · have hBiF : B iA = false := by
            exact bool_eq_false_of_ne_true hBi
          exact Or.inr <| Or.inr <| Or.inr <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hAB hAx hiA
                _ = A.complement x := by simp [BoolSeq.complement, hAx, hBiF]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hAB hAxF hjC
                _ = A.complement x := by simp [BoolSeq.complement, hAxF, hBj]
        · have hBiF : B iA = false := by
            exact bool_eq_false_of_ne_true hBi
          have hBjF : B jC = false := by
            exact bool_eq_false_of_ne_true hBj
          exact Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hAB hAx hiA
                _ = BoolSeq.zero x := by simp [BoolSeq.zero, hBiF]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hAB hAxF hjC
                _ = BoolSeq.zero x := by simp [BoolSeq.zero, hBjF]

theorem l02_swap_mem_EndCl : sigma ∈ EndCl G := by
  apply mem_EndCl_of_stabilizerFixed_transport
  intro A
  have hRank : rank (A.rightAct sigma) = rank A := by
    simpa using (rank_rightAct A sigma)
  rcases exists_G_transport_of_same_rank (A := A.rightAct sigma) (B := A) hRank with ⟨γ, hγA⟩
  refine ⟨(γ : Equiv.Perm (Fin 6)), γ.property, hγA, ?_⟩
  intro B hAB
  rcases fixed_target_four_cells hAB with hB | hB | hB | hB
  · simpa [hB]
  · simpa [hB]
  · simpa [hB, BoolSeq.rightAct_mul] using hγA
  · apply eq_of_complement_eq
    simpa [hB, complement_rightAct, BoolSeq.rightAct_mul] using hγA

theorem l02_pgl25_not_representable : ¬ Representable G := by
  exact outsider_EndCl_implies_not_representable l02_swap_mem_EndCl l02_swap_not_mem

end L02PGL25EndCl

end PermGroupBoolean.Q2fpf
