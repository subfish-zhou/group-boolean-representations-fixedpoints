import PermGroupBoolean.Core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open PermGroupBoolean
open BoolSeq

namespace SZCEight

abbrev B := BoolSeq 8
abbrev P := Equiv.Perm (Fin 8)

def A1 : B := ![false, false, false, false, true, true, true, true]
def A2 : B := ![false, false, true, true, false, false, true, true]
def A3 : B := ![false, true, false, true, false, true, false, true]

def involPerm (f : Fin 8 → Fin 8) (h : Function.Involutive f) : P :=
  ⟨f, f, h, h⟩

def flip1 : P := involPerm
  ![4, 5, 6, 7, 0, 1, 2, 3] (by intro i; fin_cases i <;> decide)
def flip2 : P := involPerm
  ![2, 3, 0, 1, 6, 7, 4, 5] (by intro i; fin_cases i <;> decide)
def flip3 : P := involPerm
  ![1, 0, 3, 2, 5, 4, 7, 6] (by intro i; fin_cases i <;> decide)
def swap12 : P := involPerm
  ![0, 1, 4, 5, 2, 3, 6, 7] (by intro i; fin_cases i <;> decide)
def swap13 : P := involPerm
  ![0, 4, 2, 6, 1, 5, 3, 7] (by intro i; fin_cases i <;> decide)
def shear : P := involPerm
  ![0, 1, 6, 7, 4, 5, 2, 3] (by intro i; fin_cases i <;> decide)

def family (a x : B) : Prop := x = a ∨ x = a.complement
def O1 := family A1
def O2 := family A2
def O3 := family A3

noncomputable def t (x : B) : B := by
  classical
  exact if O1 x then zero else if O2 x then x else if O3 x then x.complement else one

noncomputable def table (I C : B → Prop) (x : B) : B := by
  classical
  exact if I x then x else if C x then x.complement else one

noncomputable def patchId := table (fun x => O1 x ∨ O2 x) O3
noncomputable def patchComp := table O2 (fun x => O1 x ∨ O3 x)
noncomputable def patchTop := table O2 O3

@[simp] theorem act_zero (s : P) : (zero : B).rightAct s = zero := rfl
@[simp] theorem act_one (s : P) : (one : B).rightAct s = one := rfl
@[simp] theorem act_comp (x : B) (s : P) :
    x.complement.rightAct s = (x.rightAct s).complement := rfl

theorem act_invol (s : P) (hs : Function.Involutive s) (x : B) :
    (x.rightAct s).rightAct s = x := by
  funext i
  exact congrArg x (hs i)

theorem family_cov (s : P) (hs : Function.Involutive s) (a x : B) :
    family a (x.rightAct s) ↔ family (a.rightAct s) x := by
  have he (b : B) : x.rightAct s = b ↔ x = b.rightAct s := by
    constructor
    · intro h
      simpa only [act_invol s hs] using congrArg (fun y => y.rightAct s) h
    · intro h
      simpa only [act_invol s hs] using congrArg (fun y => y.rightAct s) h
  simp only [family, he, act_comp]

@[simp] theorem family_comp (a x : B) :
    family a.complement x ↔ family a x := by
  simp only [family, complement_complement, or_comm]

theorem flip1_rows :
    A1.rightAct flip1 = A1.complement ∧
    A2.rightAct flip1 = A2 ∧ A3.rightAct flip1 = A3 := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> decide

theorem flip2_rows :
    A1.rightAct flip2 = A1 ∧
    A2.rightAct flip2 = A2.complement ∧ A3.rightAct flip2 = A3 := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> decide

theorem flip3_rows :
    A1.rightAct flip3 = A1 ∧
    A2.rightAct flip3 = A2 ∧ A3.rightAct flip3 = A3.complement := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> decide

theorem swap12_rows :
    A1.rightAct swap12 = A2 ∧
    A2.rightAct swap12 = A1 ∧ A3.rightAct swap12 = A3 := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> decide

theorem swap13_rows :
    A1.rightAct swap13 = A3 ∧
    A2.rightAct swap13 = A2 ∧ A3.rightAct swap13 = A1 := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> decide

theorem shear_rows : A2.rightAct shear = A2 ∧ A3.rightAct shear = A3 := by
  constructor
  all_goals funext i; fin_cases i <;> decide

theorem flip1_families (x : B) :
    (O1 (x.rightAct flip1) ↔ O1 x) ∧
    (O2 (x.rightAct flip1) ↔ O2 x) ∧
    (O3 (x.rightAct flip1) ↔ O3 x) := by
  have hs : Function.Involutive flip1 := by intro i; fin_cases i <;> decide
  simp only [O1, O2, O3, family_cov flip1 hs, flip1_rows.1,
    flip1_rows.2.1, flip1_rows.2.2, family_comp, and_self]

theorem flip2_families (x : B) :
    (O1 (x.rightAct flip2) ↔ O1 x) ∧
    (O2 (x.rightAct flip2) ↔ O2 x) ∧
    (O3 (x.rightAct flip2) ↔ O3 x) := by
  have hs : Function.Involutive flip2 := by intro i; fin_cases i <;> decide
  simp only [O1, O2, O3, family_cov flip2 hs, flip2_rows.1,
    flip2_rows.2.1, flip2_rows.2.2, family_comp, and_self]

theorem flip3_families (x : B) :
    (O1 (x.rightAct flip3) ↔ O1 x) ∧
    (O2 (x.rightAct flip3) ↔ O2 x) ∧
    (O3 (x.rightAct flip3) ↔ O3 x) := by
  have hs : Function.Involutive flip3 := by intro i; fin_cases i <;> decide
  simp only [O1, O2, O3, family_cov flip3 hs, flip3_rows.1,
    flip3_rows.2.1, flip3_rows.2.2, family_comp, and_self]

theorem swap12_families (x : B) :
    (O1 (x.rightAct swap12) ↔ O2 x) ∧
    (O2 (x.rightAct swap12) ↔ O1 x) ∧
    (O3 (x.rightAct swap12) ↔ O3 x) := by
  have hs : Function.Involutive swap12 := by intro i; fin_cases i <;> decide
  simp only [O1, O2, O3, family_cov swap12 hs, swap12_rows.1,
    swap12_rows.2.1, swap12_rows.2.2, and_self]

theorem swap13_families (x : B) :
    (O1 (x.rightAct swap13) ↔ O3 x) ∧
    (O2 (x.rightAct swap13) ↔ O2 x) ∧
    (O3 (x.rightAct swap13) ↔ O1 x) := by
  have hs : Function.Involutive swap13 := by intro i; fin_cases i <;> decide
  simp only [O1, O2, O3, family_cov swap13 hs, swap13_rows.1,
    swap13_rows.2.1, swap13_rows.2.2, and_self]

theorem shear_families (x : B) :
    (O2 (x.rightAct shear) ↔ O2 x) ∧
    (O3 (x.rightAct shear) ↔ O3 x) := by
  have hs : Function.Involutive shear := by intro i; fin_cases i <;> decide
  simp only [O2, O3, family_cov shear hs, shear_rows.1, shear_rows.2, and_self]

theorem t_cov (s : P)
    (h : ∀ x, (O1 (x.rightAct s) ↔ O1 x) ∧
      (O2 (x.rightAct s) ↔ O2 x) ∧ (O3 (x.rightAct s) ↔ O3 x)) :
    s ∈ Sym t := by
  classical
  intro x
  simp only [t, (h x).1, (h x).2.1, (h x).2.2]
  split_ifs <;> rfl

theorem flip1_mem : flip1 ∈ Sym t := t_cov flip1 flip1_families
theorem flip2_mem : flip2 ∈ Sym t := t_cov flip2 flip2_families
theorem flip3_mem : flip3 ∈ Sym t := t_cov flip3 flip3_families

theorem table_cov (s : P) (I C : B → Prop)
    (hi : ∀ x, I (x.rightAct s) ↔ I x)
    (hc : ∀ x, C (x.rightAct s) ↔ C x) :
    s ∈ Sym (table I C) := by
  classical
  intro x
  simp only [table, hi x, hc x]
  split_ifs <;> rfl

theorem swap12_mem : swap12 ∈ Sym patchId := by
  apply table_cov
  · intro x
    rw [(swap12_families x).1, (swap12_families x).2.1, or_comm]
  · intro x
    exact (swap12_families x).2.2

theorem swap13_mem : swap13 ∈ Sym patchComp := by
  apply table_cov
  · intro x
    exact (swap13_families x).2.1
  · intro x
    rw [(swap13_families x).1, (swap13_families x).2.2, or_comm]

theorem shear_mem : shear ∈ Sym patchTop :=
  table_cov shear O2 O3 (fun x => (shear_families x).1)
    (fun x => (shear_families x).2)

theorem row_separation :
    ¬ O2 A1 ∧ ¬ O2 A1.complement ∧
    ¬ O3 A1 ∧ ¬ O3 A1.complement ∧
    ¬ O1 A2 ∧ ¬ O1 A3 ∧ ¬ O1 (A1.rightAct shear) := by
  unfold O1 O2 O3 family
  decide

theorem disjoint12 (x : B) (h : O1 x) : ¬ O2 x := by
  rcases h with rfl | rfl
  · exact row_separation.1
  · exact row_separation.2.1

theorem disjoint13 (x : B) (h : O1 x) : ¬ O3 x := by
  rcases h with rfl | rfl
  · exact row_separation.2.2.1
  · exact row_separation.2.2.2.1

theorem row_nonzero :
    A2 ≠ zero ∧ A2.complement ≠ zero ∧
    A3 ≠ zero ∧ A3.complement ≠ zero ∧ (one : B) ≠ zero := by
  decide

theorem zero_fibre (x : B) : t x = zero ↔ O1 x := by
  classical
  by_cases h1 : O1 x
  · simp [t, h1]
  · have hn : t x ≠ zero := by
      by_cases h2 : O2 x
      · rw [t, if_neg h1, if_pos h2]
        rcases h2 with rfl | rfl
        · exact row_nonzero.1
        · exact row_nonzero.2.1
      · by_cases h3 : O3 x
        · rw [t, if_neg h1, if_neg h2, if_pos h3]
          rcases h3 with rfl | rfl
          · exact row_nonzero.2.2.2.1
          · simpa only [complement_complement] using row_nonzero.2.2.1
        · simpa only [t, if_neg h1, if_neg h2, if_neg h3] using
            row_nonzero.2.2.2.2
    simp only [hn, h1]

theorem zero_A1 : t A1 = zero := (zero_fibre A1).2 (Or.inl rfl)

theorem outsider (s : P) (h : ¬ O1 (A1.rightAct s)) : s ∉ Sym t := by
  intro hs
  apply h
  apply (zero_fibre _).1
  rw [hs A1, zero_A1, act_zero]

theorem swap12_not_mem : swap12 ∉ Sym t := by
  apply outsider
  rw [swap12_rows.1]
  exact row_separation.2.2.2.2.1

theorem swap13_not_mem : swap13 ∉ Sym t := by
  apply outsider
  rw [swap13_rows.1]
  exact row_separation.2.2.2.2.2.1

theorem shear_not_mem : shear ∉ Sym t :=
  outsider shear row_separation.2.2.2.2.2.2

theorem sym_nontrivial : Sym t ≠ ⊥ := by
  intro h
  have hf := flip1_mem
  rw [h, Subgroup.mem_bot] at hf
  have hi := congrArg (fun s : P => s 0) hf
  change (4 : Fin 8) = 0 at hi
  contradiction

theorem zero_single_orbit (x : B) :
    t x = zero ↔ ∃ s : P, s ∈ Sym t ∧ A1.rightAct s = x := by
  constructor
  · intro hx
    rcases (zero_fibre x).1 hx with rfl | rfl
    · exact ⟨1, (Sym t).one_mem, rfl⟩
    · exact ⟨flip1, flip1_mem, flip1_rows.1⟩
  · rintro ⟨s, hs, rfl⟩
    rw [hs A1, zero_A1, act_zero]

theorem fixed_halves (y : B)
    (h2 : y.rightAct flip2 = y) (h3 : y.rightAct flip3 = y) :
    y = zero ∨ y = A1 ∨ y = A1.complement ∨ y = one := by
  have h20 : y 2 = y 0 := congrFun h2 0
  have h21 : y 3 = y 1 := congrFun h2 1
  have h24 : y 6 = y 4 := congrFun h2 4
  have h25 : y 7 = y 5 := congrFun h2 5
  have h30 : y 1 = y 0 := congrFun h3 0
  have h34 : y 5 = y 4 := congrFun h3 4
  have hy (i : Fin 8) : y i = if A1 i then y 4 else y 0 := by
    fin_cases i <;> dsimp [A1]
    all_goals first
      | rfl
      | exact h20
      | exact h30
      | exact h21.trans h30
      | exact h24
      | exact h34
      | exact h25.trans h34
  cases h0 : y 0 <;> cases h4 : y 4
  · left
    funext i
    simpa [h0, h4, zero] using hy i
  · right; left
    funext i
    simpa [h0, h4] using hy i
  · right; right; left
    funext i
    simpa [h0, h4, complement] using hy i
  · right; right; right
    funext i
    simpa [h0, h4, one] using hy i

theorem patchId_on (x : B) (h : O1 x) : patchId x = x := by
  classical
  simp [patchId, table, h]

theorem patchComp_on (x : B) (h : O1 x) : patchComp x = x.complement := by
  classical
  simp [patchComp, table, h, disjoint12 x h]

theorem patchTop_on (x : B) (h : O1 x) : patchTop x = one := by
  classical
  simp [patchTop, table, disjoint12 x h, disjoint13 x h]

theorem patches_off (x : B) (h : ¬ O1 x) :
    patchId x = t x ∧ patchComp x = t x ∧ patchTop x = t x := by
  classical
  simp [patchId, patchComp, patchTop, table, t, h]

theorem patch_classification (q : B → B)
    (hn : ∀ x, q x ≠ zero)
    (ha : ∀ x, t x ≠ zero → q x = t x)
    (hs : Sym t ≤ Sym q) :
    q = patchId ∨ q = patchComp ∨ q = patchTop := by
  have h2 : (q A1).rightAct flip2 = q A1 := by
    have he := hs flip2_mem A1
    rw [flip2_rows.1] at he
    exact he.symm
  have h3 : (q A1).rightAct flip3 = q A1 := by
    have he := hs flip3_mem A1
    rw [flip3_rows.1] at he
    exact he.symm
  have hc : q A1.complement = (q A1).rightAct flip1 := by
    have he := hs flip1_mem A1
    rwa [flip1_rows.1] at he
  have hoff (x : B) (hx : ¬ O1 x) : q x = t x :=
    ha x (fun h => hx ((zero_fibre x).1 h))
  rcases fixed_halves (q A1) h2 h3 with hz | hi | hb | ht
  · exact (hn A1 hz).elim
  · left
    funext x
    by_cases hx : O1 x
    · rw [patchId_on x hx]
      rcases hx with rfl | rfl
      · exact hi
      · rw [hc, hi, flip1_rows.1]
    · rw [(patches_off x hx).1, hoff x hx]
  · right; left
    funext x
    by_cases hx : O1 x
    · rw [patchComp_on x hx]
      rcases hx with rfl | rfl
      · exact hb
      · rw [hc, hb, act_comp, flip1_rows.1]
    · rw [(patches_off x hx).2.1, hoff x hx]
  · right; right
    funext x
    by_cases hx : O1 x
    · rw [patchTop_on x hx]
      rcases hx with rfl | rfl
      · exact ht
      · rw [hc, ht, act_one]
    · rw [(patches_off x hx).2.2, hoff x hx]

theorem no_repair :
    ¬ ∃ q : B → B, (∀ x, q x ≠ zero) ∧
      (∀ x, t x ≠ zero → q x = t x) ∧ Sym q = Sym t := by
  rintro ⟨q, hn, ha, hs⟩
  have hle : Sym t ≤ Sym q := by rw [hs]
  rcases patch_classification q hn ha hle with rfl | rfl | rfl
  · exact swap12_not_mem (hs ▸ swap12_mem)
  · exact swap13_not_mem (hs ▸ swap13_mem)
  · exact shear_not_mem (hs ▸ shear_mem)

theorem exact_counterexample :
    Sym t ≠ ⊥ ∧
    (∀ x : BoolSeq 8, t x = zero ↔ O1 x) ∧
    (∀ x : BoolSeq 8, t x = zero ↔
      ∃ s : Equiv.Perm (Fin 8), s ∈ Sym t ∧ A1.rightAct s = x) ∧
    ¬ ∃ q : BoolSeq 8 → BoolSeq 8, (∀ x, q x ≠ zero) ∧
      (∀ x, t x ≠ zero → q x = t x) ∧ Sym q = Sym t :=
  ⟨sym_nontrivial, zero_fibre, zero_single_orbit, no_repair⟩

#print axioms exact_counterexample
#check exact_counterexample

end SZCEight
