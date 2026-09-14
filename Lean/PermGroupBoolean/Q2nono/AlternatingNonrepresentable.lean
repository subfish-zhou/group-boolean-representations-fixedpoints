import PermGroupBoolean.Core
import Mathlib.GroupTheory.SpecificGroups.Alternating

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

private theorem exists_two_fresh {n : Nat} (hn : 4 ≤ n)
    (a b : Fin n) (hab : a ≠ b) :
    ∃ c d : Fin n,
      c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have hc : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
      intro i _hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hia : i = a
      · exact Or.inl hia
      · exact Or.inr (h i hia)
    have hcard := Finset.card_le_card hsub
    simp [hab] at hcard
    omega
  obtain ⟨c, hca, hcb⟩ := hc
  have hd : ∃ d : Fin n, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b, c} := by
      intro i _hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hia : i = a
      · exact Or.inl hia
      by_cases hib : i = b
      · exact Or.inr (Or.inl hib)
      · exact Or.inr (Or.inr (h i hia hib))
    have hcard := Finset.card_le_card hsub
    have hncard : n ≤ ({a, b, c} : Finset (Fin n)).card := by
      simpa using hcard
    have hthree : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
      Finset.card_le_three
    omega
  obtain ⟨d, hda, hdb, hdc⟩ := hd
  exact ⟨c, d, hca, hcb, hda, hdb, hdc⟩

private theorem exists_equal_pair {n : Nat} (hn : 4 ≤ n)
    (x : BoolSeq n) :
    ∃ a b : Fin n, a ≠ b ∧ x a = x b := by
  by_contra! h
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    exact h a b hne hab
  have hcard := Fintype.card_le_of_injective x hinj
  simp only [Fintype.card_fin, Fintype.card_bool] at hcard
  omega

private theorem rightAct_swap_eq_self {n : Nat} (x : BoolSeq n)
    {a b : Fin n} (hab : x a = x b) :
    x.rightAct (Equiv.swap a b) = x := by
  funext i
  exact Equiv.apply_swap_eq_self hab i

private theorem image_equal_of_three_cycle {n : Nat}
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (alternatingGroup (Fin n)) f)
    (x : BoolSeq n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxab : x a = x b) (hxac : x a = x c) :
    f x a = f x b := by
  let ρ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap a c
  have hρmem : ρ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [ρ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hac]
  have hxρ : x.rightAct ρ = x := by
    simp only [ρ, BoolSeq.rightAct_mul]
    rw [rightAct_swap_eq_self x hxab, rightAct_swap_eq_self x hxac]
  have hfixed := hf ρ hρmem x
  rw [hxρ] at hfixed
  have hcoord := congrFun hfixed b
  have hρb : ρ b = a := by
    change Equiv.swap a b (Equiv.swap a c b) = a
    rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    exact Equiv.swap_apply_right a b
  change f x b = f x (ρ b) at hcoord
  rw [hρb] at hcoord
  exact hcoord.symm

private theorem image_equal_of_double_swap {n : Nat}
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (alternatingGroup (Fin n)) f)
    (x : BoolSeq n) {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hxab : x a = x b) (hxcd : x c = x d)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    f x a = f x b := by
  let ρ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap c d
  have hρmem : ρ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [ρ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hcd]
  have hxρ : x.rightAct ρ = x := by
    simp only [ρ, BoolSeq.rightAct_mul]
    rw [rightAct_swap_eq_self x hxab, rightAct_swap_eq_self x hxcd]
  have hfixed := hf ρ hρmem x
  rw [hxρ] at hfixed
  have hcoord := congrFun hfixed b
  have hρb : ρ b = a := by
    change Equiv.swap a b (Equiv.swap c d b) = a
    rw [Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm]
    exact Equiv.swap_apply_right a b
  change f x b = f x (ρ b) at hcoord
  rw [hρb] at hcoord
  exact hcoord.symm

/-- An alternating-equivariant Boolean map cannot distinguish two coordinates
on which its input has the same value. -/
theorem alternating_image_eq_of_input_eq {n : Nat} (hn : 4 ≤ n)
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (alternatingGroup (Fin n)) f)
    (x : BoolSeq n) {a b : Fin n} (hab : a ≠ b)
    (hxab : x a = x b) :
    f x a = f x b := by
  obtain ⟨c, d, hca, hcb, hda, hdb, hdc⟩ :=
    exists_two_fresh hn a b hab
  by_cases hxac : x a = x c
  · exact image_equal_of_three_cycle hf x hab hca.symm hcb.symm hxab hxac
  by_cases hxad : x a = x d
  · exact image_equal_of_three_cycle hf x hab hda.symm hdb.symm hxab hxad
  have hcnot : x c = !(x a) := Bool.eq_not_iff.mpr (Ne.symm hxac)
  have hdnot : x d = !(x a) := Bool.eq_not_iff.mpr (Ne.symm hxad)
  have hxcd : x c = x d := hcnot.trans hdnot.symm
  exact image_equal_of_double_swap hf x hab hdc.symm hxab hxcd
    hcb hdb

/-- For degree at least four, alternating equivariance of a Boolean map already
implies full symmetric equivariance. -/
theorem alternating_isGMap_implies_symmetric_isGMap {n : Nat} (hn : 4 ≤ n)
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (alternatingGroup (Fin n)) f) :
    IsGMap (⊤ : Subgroup (Equiv.Perm (Fin n))) f := by
  intro σ _hσ x
  by_cases hσeven : Equiv.Perm.sign σ = 1
  · exact hf σ (Equiv.Perm.mem_alternatingGroup.mpr hσeven) x
  have hσodd : Equiv.Perm.sign σ = -1 :=
    (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hσeven
  obtain ⟨a, b, hab, hxab⟩ := exists_equal_pair hn x
  have hfxab : f x a = f x b :=
    alternating_image_eq_of_input_eq hn hf x hab hxab
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  let τ : Equiv.Perm (Fin n) := s * σ
  have hsx : x.rightAct s = x :=
    rightAct_swap_eq_self x hxab
  have hsf : (f x).rightAct s = f x :=
    rightAct_swap_eq_self (f x) hfxab
  have hτmem : τ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [τ, s, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, hσodd]
  calc
    f (x.rightAct σ) = f (x.rightAct τ) := by
      simp only [τ, BoolSeq.rightAct_mul, hsx]
    _ = (f x).rightAct τ := hf τ hτmem x
    _ = ((f x).rightAct s).rightAct σ := by
      simp only [τ, BoolSeq.rightAct_mul]
    _ = (f x).rightAct σ := by rw [hsf]

/-- The natural alternating group in every degree at least four is not the
exact symmetry group of a Boolean self-referential system. -/
theorem alternatingGroup_not_representable {n : Nat} (hn : 4 ≤ n) :
    ¬ Representable (alternatingGroup (Fin n)) := by
  rintro ⟨f, hsym⟩
  have hfAlt : IsGMap (alternatingGroup (Fin n)) f := by
    rw [← hsym]
    exact isGMap_Sym f
  have hfTop := alternating_isGMap_implies_symmetric_isGMap hn hfAlt
  have htop : Sym f = (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
    le_antisymm le_top hfTop.le_Sym
  have haltTop : alternatingGroup (Fin n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := hsym.symm.trans htop
  obtain ⟨a, b, hab, _hxab⟩ := exists_equal_pair hn (BoolSeq.zero : BoolSeq n)
  have hswap : Equiv.swap a b ∈ alternatingGroup (Fin n) := by
    rw [haltTop]
    exact Subgroup.mem_top _
  rw [Equiv.Perm.mem_alternatingGroup,
    Equiv.Perm.sign_swap hab] at hswap
  norm_num at hswap

end PermGroupBoolean.Q2nono
