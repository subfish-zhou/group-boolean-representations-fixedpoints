import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveD2Small
import PermGroupBoolean.Q2nono.DanusTransitive.RelationTerminal
import PermGroupBoolean.Q2nono.CyclicNoNo_Polymorphic
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# The transitive two-block branch

This file treats a transitive imprimitive action with two blocks without
classifying subgroups of `S₄`.  Faithful wreath coordinates bound the
block-system stabilizer by eight.  Transitivity then leaves orders four and
eight.  The order-eight group is the full relation stabilizer; an order-four
group is either cyclic or a regular Klein four group.
-/

open scoped Pointwise IsKleinFour

open Equiv Equiv.Perm
open PermGroupBoolean

namespace BooleanQ2
namespace DanusTransitive

section CardinalBound

variable {n : ℕ} (G : Subgroup (Perm (Fin n))) (himp : ImprimitiveOn G)

noncomputable local instance twoBlocksStabilizerFintype :
    Fintype (blockSystemStabilizer G himp) := Fintype.ofFinite _

noncomputable local instance twoBlocksSubgroupFintype
    (A : Type*) [Group A] [Fintype A] (K : Subgroup A) : Fintype K :=
  Fintype.ofFinite K

/-- With exactly two blocks of size two, the block-system stabilizer has order
at most eight. -/
theorem blockSystemStabilizer_card_le_eight_of_two_blocks
    (hblocks : Fintype.card (MinimalBlockIndex G himp) = 2)
    (hblockSize : (minimalBlock G himp).ncard = 2) :
    Fintype.card (blockSystemStabilizer G himp) ≤ 8 := by
  let W := blockSystemStabilizer G himp
  let ρ := blockActionHom G himp
  let K := ρ.ker
  have hKcard :
      Fintype.card K ≤
        Fintype.card (MinimalBlockIndex G himp → Perm (Fin 2)) :=
    Fintype.card_le_of_injective
      (blockActionKernelBaseHom G himp hblockSize)
      (blockActionKernelBaseHom_injective G himp hblockSize)
  have hbaseCard :
      Fintype.card (MinimalBlockIndex G himp → Perm (Fin 2)) = 4 := by
    rw [Fintype.card_fun, Fintype.card_perm, hblocks]
    norm_num
  have hK : Fintype.card K ≤ 4 := hbaseCard ▸ hKcard
  have hrange :
      Fintype.card ρ.range ≤ Fintype.card (Perm (MinimalBlockIndex G himp)) :=
    Fintype.card_subtype_le _
  have hpermCard : Fintype.card (Perm (MinimalBlockIndex G himp)) = 2 := by
    rw [Fintype.card_perm, hblocks]
    norm_num
  have hR : Fintype.card ρ.range ≤ 2 := hpermCard ▸ hrange
  have hquot :
      Fintype.card (W ⧸ K) = Fintype.card ρ.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ)
  have hcard :
      Fintype.card W = Fintype.card (W ⧸ K) * Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using
      Subgroup.card_eq_card_quotient_mul_card_subgroup K
  calc
    Fintype.card W = Fintype.card (W ⧸ K) * Fintype.card K := hcard
    _ = Fintype.card ρ.range * Fintype.card K := by rw [hquot]
    _ ≤ 2 * 4 := Nat.mul_le_mul hR hK
    _ = 8 := by norm_num

end CardinalBound

section KleinFourWitness

abbrev Perm4 := Perm (Fin 4)

private def pairRelation (a : Perm4) (x : BoolSeq 4) : Prop :=
  x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one ∧ x.rightAct a = x

/-- A relation-colored map for two fixed-point-free involutions.  The fixed
points mark the pairs of `a`; complement points mark the pairs of `b`. -/
private noncomputable def kleinFourMap (a b : Perm4) (x : BoolSeq 4) : BoolSeq 4 := by
  classical
  exact
    if x = BoolSeq.zero then BoolSeq.one
    else if x = BoolSeq.one then BoolSeq.zero
    else if pairRelation a x then x
    else if pairRelation b x then x.complement
    else BoolSeq.zero

private theorem rightAct_eq_zero_iff (x : BoolSeq 4) (σ : Perm4) :
    x.rightAct σ = BoolSeq.zero ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.zero] using hi
  · rintro rfl
    funext i
    rfl

private theorem rightAct_eq_one_iff (x : BoolSeq 4) (σ : Perm4) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [BoolSeq.rightAct, BoolSeq.one] using hi
  · rintro rfl
    funext i
    rfl

private theorem complement_rightAct (x : BoolSeq 4) (σ : Perm4) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  rfl

private theorem complement_ne_self (x : BoolSeq 4) :
    x.complement ≠ x := by
  intro h
  have h0 := congrFun h 0
  cases hx : x 0 <;> simp [BoolSeq.complement, hx] at h0

private theorem zero_ne_one :
    (BoolSeq.zero : BoolSeq 4) ≠ BoolSeq.one := by
  intro h
  have h0 := congrFun h 0
  simp [BoolSeq.zero, BoolSeq.one] at h0

private theorem one_ne_zero :
    (BoolSeq.one : BoolSeq 4) ≠ BoolSeq.zero :=
  fun h => zero_ne_one h.symm

private theorem rightAct_injective (σ : Perm4) :
    Function.Injective (fun x : BoolSeq 4 => x.rightAct σ) := by
  intro x y h
  have h' := congrArg (fun z : BoolSeq 4 => z.rightAct σ⁻¹) h
  simpa [← BoolSeq.rightAct_mul] using h'

private theorem closure_pair_eq_top_of_klein_four
    (G : Subgroup Perm4) [IsKleinFour G]
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    Subgroup.closure ({a, b} : Set G) = ⊤ := by
  letI : Fintype G := Fintype.ofFinite G
  let H := Subgroup.closure ({a, b} : Set G)
  letI : Fintype H := Fintype.ofFinite H
  have hprodNot : a * b ∉ ({a, b, 1} : Finset G) := by
    simpa using
      (mul_notMem_of_exponent_two (by simp) ha hb hab)
  have hfour : ({a * b, a, b, 1} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem hprodNot]
    simp [ha, hb, hab]
  have haH : a ∈ H :=
    Subgroup.subset_closure (by simp)
  have hbH : b ∈ H :=
    Subgroup.subset_closure (by simp)
  have hsubset :
      ∀ g ∈ ({a * b, a, b, 1} : Finset G), g ∈ H := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact H.mul_mem haH hbH
    · exact haH
    · exact hbH
    · exact H.one_mem
  have hle : 4 ≤ Fintype.card H := by
    let s : Finset G := {a * b, a, b, 1}
    let f : ↥s → H := fun g => ⟨g.1, hsubset g.1 g.2⟩
    have hle' : Fintype.card ↥s ≤ Fintype.card H :=
      Fintype.card_le_of_injective f (by
        intro g h hgh
        apply Subtype.ext
        exact congrArg (fun z : H => (z : G)) hgh)
    rw [Fintype.card_coe] at hle'
    change ({a * b, a, b, 1} : Finset G).card ≤ Fintype.card H at hle'
    rwa [hfour] at hle'
  apply Subgroup.eq_top_of_le_card
  rw [IsKleinFour.card_four, Nat.card_eq_fintype_card]
  exact hle

private theorem pairRelation_rightAct_iff_of_commute
    {a σ : Perm4} (hcomm : Commute σ a) (x : BoolSeq 4) :
    pairRelation a (x.rightAct σ) ↔ pairRelation a x := by
  have hzero := rightAct_eq_zero_iff x σ
  have hone := rightAct_eq_one_iff x σ
  constructor
  · rintro ⟨hx0, hx1, hfix⟩
    refine ⟨hzero.not.mp hx0, hone.not.mp hx1, ?_⟩
    apply rightAct_injective σ
    calc
      (x.rightAct a).rightAct σ = x.rightAct (a * σ) := by
        rw [BoolSeq.rightAct_mul]
      _ = x.rightAct (σ * a) := by rw [hcomm.eq]
      _ = (x.rightAct σ).rightAct a := by rw [BoolSeq.rightAct_mul]
      _ = x.rightAct σ := hfix
  · rintro ⟨hx0, hx1, hfix⟩
    refine ⟨hzero.not.mpr hx0, hone.not.mpr hx1, ?_⟩
    calc
      (x.rightAct σ).rightAct a = x.rightAct (σ * a) := by
        rw [BoolSeq.rightAct_mul]
      _ = x.rightAct (a * σ) := by rw [hcomm.eq]
      _ = (x.rightAct a).rightAct σ := by rw [BoolSeq.rightAct_mul]
      _ = x.rightAct σ := congrArg (fun y => y.rightAct σ) hfix

private theorem pairRelation_disjoint
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    ∀ x, pairRelation (a : Perm4) x → pairRelation (b : Perm4) x → False := by
  intro x hax hbx
  let Fix : Subgroup G :=
    { carrier := {g | x.rightAct (g : Perm4) = x}
      one_mem' := by
        funext i
        rfl
      mul_mem' := by
        intro g h hg hh
        calc
          x.rightAct ((g * h : G) : Perm4) =
              (x.rightAct (g : Perm4)).rightAct (h : Perm4) := by
                change x.rightAct ((g : Perm4) * (h : Perm4)) =
                  (x.rightAct (g : Perm4)).rightAct (h : Perm4)
                rw [BoolSeq.rightAct_mul]
          _ = x := by rw [hg, hh]
      inv_mem' := by
        intro g hg
        change x.rightAct ((g⁻¹ : G) : Perm4) = x
        rw [IsKleinFour.inv_eq_self]
        exact hg }
  have hclosure : Subgroup.closure ({a, b} : Set G) ≤ Fix := by
    apply (Subgroup.closure_le Fix).2
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hax.2.2
    · exact hbx.2.2
  have hfix (g : G) : x.rightAct (g : Perm4) = x := by
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by
      rw [closure_pair_eq_top_of_klein_four G ha hb hab]
      simp
    exact hclosure hg
  by_cases hx : x 0 = false
  · apply hax.1
    funext j
    obtain ⟨g, hg, hgj⟩ := htrans 0 j
    have hj := congrFun (hfix ⟨g, hg⟩) 0
    simpa [BoolSeq.rightAct, BoolSeq.zero, hgj, hx] using hj
  · apply hax.2.1
    funext j
    obtain ⟨g, hg, hgj⟩ := htrans 0 j
    have hj := congrFun (hfix ⟨g, hg⟩) 0
    have hx' : x 0 = true := Bool.eq_true_of_not_eq_false hx
    simpa [BoolSeq.rightAct, BoolSeq.one, hgj, hx'] using hj

private theorem kleinFourMap_fixed_iff
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (x : BoolSeq 4) :
    kleinFourMap (a : Perm4) (b : Perm4) x = x ↔
      pairRelation (a : Perm4) x := by
  have hdisj := pairRelation_disjoint G htrans ha hb hab x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    simp [kleinFourMap, pairRelation, zero_ne_one, one_ne_zero]
  by_cases hx1 : x = BoolSeq.one
  · subst x
    simp [kleinFourMap, pairRelation, zero_ne_one, one_ne_zero]
  by_cases hxa : pairRelation (a : Perm4) x
  · simp [kleinFourMap, hx0, hx1, hxa]
  by_cases hxb : pairRelation (b : Perm4) x
  · simp [kleinFourMap, hx0, hx1, hxa, hxb, complement_ne_self]
  · constructor
    · intro h
      have hz : BoolSeq.zero = x := by
        simpa [kleinFourMap, hx0, hx1, hxa, hxb] using h
      exact (hx0 hz.symm).elim
    · intro h
      exact (hxa h).elim

private theorem kleinFourMap_complement_iff
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    {x : BoolSeq 4} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    kleinFourMap (a : Perm4) (b : Perm4) x = x.complement ↔
      ¬pairRelation (a : Perm4) x ∧ pairRelation (b : Perm4) x := by
  have hdisj := pairRelation_disjoint G htrans ha hb hab x
  by_cases hxa : pairRelation (a : Perm4) x
  · constructor
    · intro h
      have heq : x = x.complement := by
        simpa [kleinFourMap, hx0, hx1, hxa] using h
      exact (complement_ne_self x heq.symm).elim
    · intro h
      exact (h.1 hxa).elim
  by_cases hxb : pairRelation (b : Perm4) x
  · simp [kleinFourMap, hx0, hx1, hxa, hxb]
  · constructor
    · intro h
      have : x.complement = BoolSeq.zero := by
        simpa [kleinFourMap, hx0, hx1, hxa, hxb] using h.symm
      exfalso
      apply hx1
      funext i
      have hi := congrFun this i
      cases hxi : x i <;>
        simp [BoolSeq.complement, BoolSeq.zero, BoolSeq.one, hxi] at hi ⊢
    · intro h
      exact (hxb h.2).elim

private theorem kleinFourMap_mem_sym
    (G : Subgroup Perm4) [IsKleinFour G]
    {a b : G}
    {g : Perm4} (hg : g ∈ G) :
    g ∈ Sym (kleinFourMap (a : Perm4) (b : Perm4)) := by
  let gG : G := ⟨g, hg⟩
  have hca : Commute g (a : Perm4) := by
    exact congrArg Subtype.val (mul_comm_of_exponent_two (by simp) gG a)
  have hcb : Commute g (b : Perm4) := by
    exact congrArg Subtype.val (mul_comm_of_exponent_two (by simp) gG b)
  intro x
  have haRel := pairRelation_rightAct_iff_of_commute hca x
  have hbRel := pairRelation_rightAct_iff_of_commute hcb x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    funext i
    rfl
  by_cases hx1 : x = BoolSeq.one
  · subst x
    funext i
    rfl
  by_cases hxa : pairRelation (a : Perm4) x
  · simp only [kleinFourMap, hx0, hx1, if_false, hxa, if_true]
    rw [if_neg (rightAct_eq_zero_iff x g |>.not.mpr hx0),
      if_neg (rightAct_eq_one_iff x g |>.not.mpr hx1), if_pos (haRel.mpr hxa)]
  by_cases hxb : pairRelation (b : Perm4) x
  · simp only [kleinFourMap, hx0, hx1, if_false, hxa, hxb, if_true]
    rw [if_neg (rightAct_eq_zero_iff x g |>.not.mpr hx0),
      if_neg (rightAct_eq_one_iff x g |>.not.mpr hx1),
      if_neg (not_congr haRel |>.mpr hxa), if_pos (hbRel.mpr hxb)]
    exact complement_rightAct x g
  · simp only [kleinFourMap, hx0, hx1, if_false, hxa, hxb]
    rw [if_neg (rightAct_eq_zero_iff x g |>.not.mpr hx0),
      if_neg (rightAct_eq_one_iff x g |>.not.mpr hx1),
      if_neg (not_congr haRel |>.mpr hxa), if_neg (not_congr hbRel |>.mpr hxb)]
    funext i
    rfl

private def pairIndicator (a : Perm4) (i : Fin 4) : BoolSeq 4 :=
  fun j => decide (j = i ∨ j = a i)

private theorem pairIndicator_relation
    {a : Perm4} (ha2 : a * a = 1) (hfixfree : ∀ i, a i ≠ i)
    (i : Fin 4) :
    pairRelation a (pairIndicator a i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have hi := congrFun hx i
    simp [pairIndicator, BoolSeq.zero] at hi
  · intro hx
    have hcard : ({i, a i} : Finset (Fin 4)).card < Fintype.card (Fin 4) := by
      rw [Finset.card_pair (hfixfree i).symm]
      simp
    have hcard' :
        ({i, a i} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      simpa using hcard
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
    have hj' : j ≠ i ∧ j ≠ a i := by simpa using hj
    have hjx := congrFun hx j
    simp [pairIndicator, BoolSeq.one, hj'.1, hj'.2] at hjx
  · funext j
    have haa (i : Fin 4) : a (a i) = i := by
      have hi := DFunLike.congr_fun ha2 i
      simpa using hi
    apply Bool.eq_iff_iff.mpr
    simp only [BoolSeq.rightAct, pairIndicator, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · right
        calc
          j = a (a j) := (haa j).symm
          _ = a i := congrArg a h
      · left
        exact a.injective h
    · rintro (h | h)
      · right
        exact congrArg a h
      · left
        calc
          a j = a (a i) := congrArg a h
          _ = i := haa i

private theorem pairRelation_preserved_by_sym
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    {σ : Perm4}
    (hσ : σ ∈ Sym (kleinFourMap (a : Perm4) (b : Perm4))) :
    (∀ x, pairRelation (a : Perm4) (x.rightAct σ) ↔ pairRelation (a : Perm4) x) ∧
    (∀ x, pairRelation (b : Perm4) (x.rightAct σ) ↔ pairRelation (b : Perm4) x) := by
  have haPres (x : BoolSeq 4) :
      pairRelation (a : Perm4) (x.rightAct σ) ↔ pairRelation (a : Perm4) x := by
    constructor
    · intro hx
      have h := (kleinFourMap_fixed_iff G htrans ha hb hab (x.rightAct σ)).2 hx
      apply (kleinFourMap_fixed_iff G htrans ha hb hab x).1
      apply rightAct_injective σ
      change
        (kleinFourMap (a : Perm4) (b : Perm4) x).rightAct σ =
          x.rightAct σ
      rw [← hσ x]
      exact h
    · intro hx
      apply (kleinFourMap_fixed_iff G htrans ha hb hab (x.rightAct σ)).1
      rw [hσ x, (kleinFourMap_fixed_iff G htrans ha hb hab x).2 hx]
  have hbForward (τ : Perm4)
      (hτ : τ ∈ Sym (kleinFourMap (a : Perm4) (b : Perm4)))
      (x : BoolSeq 4) (hx : pairRelation (b : Perm4) x) :
      pairRelation (b : Perm4) (x.rightAct τ) := by
    have hx0 : x ≠ BoolSeq.zero := hx.1
    have hx1 : x ≠ BoolSeq.one := hx.2.1
    have hnotA : ¬pairRelation (a : Perm4) x :=
      fun hax => pairRelation_disjoint G htrans ha hb hab x hax hx
    have hmark :
        kleinFourMap (a : Perm4) (b : Perm4) x = x.complement :=
      (kleinFourMap_complement_iff G htrans ha hb hab hx0 hx1).2 ⟨hnotA, hx⟩
    have hxτ0 : x.rightAct τ ≠ BoolSeq.zero :=
      (rightAct_eq_zero_iff x τ).not.mpr hx0
    have hxτ1 : x.rightAct τ ≠ BoolSeq.one :=
      (rightAct_eq_one_iff x τ).not.mpr hx1
    exact ((kleinFourMap_complement_iff G htrans ha hb hab hxτ0 hxτ1).1 (by
      rw [hτ x, hmark, complement_rightAct])).2
  refine ⟨haPres, fun x => ⟨?_, hbForward σ hσ x⟩⟩
  intro hx
  have hinv := (Sym (kleinFourMap (a : Perm4) (b : Perm4))).inv_mem hσ
  have hback := hbForward σ⁻¹ hinv (x.rightAct σ) hx
  simpa [← BoolSeq.rightAct_mul] using hback

private theorem commute_of_pairRelation_preserved
    {a σ : Perm4} (ha2 : a * a = 1) (hfixfree : ∀ i, a i ≠ i)
    (hpres : ∀ x, pairRelation a (x.rightAct σ) ↔ pairRelation a x) :
    Commute σ a := by
  apply Equiv.ext
  intro k
  let i := σ k
  have hxi := pairIndicator_relation ha2 hfixfree i
  have hσxi := (hpres (pairIndicator a i)).2 hxi
  have heval := congrFun hσxi.2.2 k
  have hor : σ (a k) = i ∨ σ (a k) = a i := by
    simpa [BoolSeq.rightAct, pairIndicator, i] using heval
  rcases hor with hbad | hgood
  · exfalso
    apply hfixfree k
    apply σ.injective
    simpa [i] using hbad
  · simpa [i] using hgood

private theorem fixedPointFree_of_nontrivial_klein_element
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a : G} (ha : a ≠ 1) :
    ∀ i, (a : Perm4) i ≠ i := by
  intro i hai
  apply ha
  apply Subtype.ext
  apply Equiv.ext
  intro j
  obtain ⟨g, hg, hgij⟩ := htrans i j
  let gG : G := ⟨g, hg⟩
  have hcomm : a * gG = gG * a :=
    mul_comm_of_exponent_two (by simp) a gG
  calc
    (a : Perm4) j = (a : Perm4) (g i) := by rw [hgij]
    _ = g ((a : Perm4) i) := DFunLike.congr_fun
      (congrArg Subtype.val hcomm) i
    _ = g i := by rw [hai]
    _ = j := hgij
    _ = (1 : Perm4) j := by rfl

private theorem mem_of_commute_klein_generators
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    {σ : Perm4} (hca : Commute σ (a : Perm4))
    (hcb : Commute σ (b : Perm4)) :
    σ ∈ G := by
  let Centralizes : Subgroup G :=
    { carrier := {g | Commute σ (g : Perm4)}
      one_mem' := Commute.one_right σ
      mul_mem' := by
        intro g h hg hh
        exact hg.mul_right hh
      inv_mem' := by
        intro g hg
        exact hg.inv_right }
  have hclosure : Subgroup.closure ({a, b} : Set G) ≤ Centralizes := by
    apply (Subgroup.closure_le Centralizes).2
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hca
    · exact hcb
  have hcommAll (h : G) : Commute σ (h : Perm4) := by
    have hh : h ∈ Subgroup.closure ({a, b} : Set G) := by
      rw [closure_pair_eq_top_of_klein_four G ha hb hab]
      simp
    have hh' := hclosure hh
    exact hh'
  obtain ⟨g, hg, hg0⟩ := htrans 0 (σ 0)
  let gG : G := ⟨g, hg⟩
  have hσg : σ = g := by
    apply Equiv.ext
    intro j
    obtain ⟨h, hh, hh0⟩ := htrans 0 j
    let hG : G := ⟨h, hh⟩
    have hgh : gG * hG = hG * gG :=
      mul_comm_of_exponent_two (by simp) gG hG
    calc
      σ j = σ (h 0) := by rw [hh0]
      _ = h (σ 0) := DFunLike.congr_fun (hcommAll hG).eq 0
      _ = h (g 0) := by rw [hg0]
      _ = g (h 0) := by
        exact DFunLike.congr_fun (congrArg Subtype.val hgh.symm) 0
      _ = g j := by rw [hh0]
  rw [hσg]
  exact hg

/-- A transitive Klein four subgroup of `S₄` has an intrinsic no-no witness,
obtained by coloring the two pair relations of two independent involutions. -/
theorem noNoRepresentable_of_transitive_klein_four
    (G : Subgroup Perm4) [IsKleinFour G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j) :
    NoNoRepresentable G := by
  letI : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = 4 := IsKleinFour.card_four'
  have haCard :
      ({1} : Finset G).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_singleton, Finset.card_univ, hcard]
    norm_num
  obtain ⟨a, -, haNot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card haCard
  have ha : a ≠ 1 := by simpa using haNot
  have hbCard :
      ({1, a} : Finset G).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_pair ha.symm, Finset.card_univ, hcard]
    norm_num
  obtain ⟨b, -, hbNot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbCard
  have hbPair : b ≠ 1 ∧ b ≠ a := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hbNot
  have hb : b ≠ 1 := by
    exact hbPair.1
  have hab : a ≠ b := by
    intro hab
    apply hbNot
    simp [← hab]
  have ha2 : (a : Perm4) * (a : Perm4) = 1 :=
    congrArg Subtype.val (IsKleinFour.mul_self a)
  have hb2 : (b : Perm4) * (b : Perm4) = 1 :=
    congrArg Subtype.val (IsKleinFour.mul_self b)
  have hafree := fixedPointFree_of_nontrivial_klein_element G htrans ha
  have hbfree := fixedPointFree_of_nontrivial_klein_element G htrans hb
  let q := kleinFourMap (a : Perm4) (b : Perm4)
  have hsym : Sym q = G := by
    apply le_antisymm
    · intro σ hσ
      have hpres :=
        pairRelation_preserved_by_sym G htrans ha hb hab hσ
      exact mem_of_commute_klein_generators G htrans ha hb hab
        (commute_of_pairRelation_preserved ha2 hafree hpres.1)
        (commute_of_pairRelation_preserved hb2 hbfree hpres.2)
    · intro σ hσ
      exact kleinFourMap_mem_sym G hσ
  refine ⟨q, hsym, ?_⟩
  constructor
  · let x := pairIndicator (a : Perm4) 0
    refine ⟨x, ?_⟩
    exact (kleinFourMap_fixed_iff G htrans ha hb hab x).2
      (pairIndicator_relation ha2 hafree 0)
  · intro x hx
    have hxA :=
      (kleinFourMap_fixed_iff G htrans ha hb hab x).1 hx
    have hxFalse : ∃ i, x i = false := by
      classical
      by_contra hnone
      push_neg at hnone
      apply hxA.2.1
      funext i
      specialize hnone i
      cases hxi : x i <;> simp [BoolSeq.one, hxi] at hnone ⊢
    have hxTrue : ∃ i, x i = true := by
      classical
      by_contra hnone
      push_neg at hnone
      apply hxA.1
      funext i
      specialize hnone i
      cases hxi : x i <;> simp [BoolSeq.zero, hxi] at hnone ⊢
    obtain ⟨σ, hσG, hσne, hσx⟩ :=
      exists_mover_of_transitive_of_nonconstant G htrans x hxFalse hxTrue
    exact ⟨σ, by simpa [hsym] using hσG, hσne, hσx⟩

end KleinFourWitness

section CyclicFour

private theorem fixedPointFree_of_cyclic_generator
    (G : Subgroup Perm4) [IsCyclic G]
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    {a : G} (ha : a ≠ 1) :
    ∀ i, (a : Perm4) i ≠ i := by
  intro i hai
  apply ha
  apply Subtype.ext
  apply Equiv.ext
  intro j
  obtain ⟨g, hg, hgij⟩ := htrans i j
  let gG : G := ⟨g, hg⟩
  have hcomm : a * gG = gG * a := mul_comm a gG
  calc
    (a : Perm4) j = (a : Perm4) (g i) := by rw [hgij]
    _ = g ((a : Perm4) i) := DFunLike.congr_fun
      (congrArg Subtype.val hcomm) i
    _ = g i := by rw [hai]
    _ = j := hgij
    _ = (1 : Perm4) j := by rfl

/-- Every transitive cyclic subgroup of `S₄` of order four is transported from
the polymorphic full-cycle witness. -/
theorem noNoRepresentable_of_transitive_cyclic_four
    (G : Subgroup Perm4) [Fintype G] (hcard : Fintype.card G = 4)
    (hcyclic : IsCyclic G)
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j) :
    NoNoRepresentable G := by
  letI : IsCyclic G := hcyclic
  obtain ⟨a, haGen⟩ := IsCyclic.exists_generator (α := G)
  have horder : orderOf a = 4 := by
    calc
      orderOf a = Nat.card G :=
        orderOf_eq_card_of_forall_mem_zpowers haGen
      _ = Fintype.card G := Nat.card_eq_fintype_card
      _ = 4 := hcard
  have ha : a ≠ 1 := by
    intro ha
    subst a
    simp at horder
  have hafree := fixedPointFree_of_cyclic_generator G htrans ha
  have hG : G = Subgroup.zpowers (a : Perm4) := by
    apply le_antisymm
    · intro σ hσ
      obtain ⟨z, hz⟩ := haGen ⟨σ, hσ⟩
      rw [Subgroup.mem_zpowers_iff]
      exact ⟨z, congrArg Subtype.val hz⟩
    · exact Subgroup.zpowers_le.mpr a.property
  have hcycle : IsCycle (a : Perm4) := by
    refine ⟨0, hafree 0, ?_⟩
    intro y hy
    obtain ⟨g, hg, hgy⟩ := htrans 0 y
    obtain ⟨z, hz⟩ := haGen ⟨g, hg⟩
    refine ⟨z, ?_⟩
    have hz0 := congrArg (fun q : G => (q : Perm4) 0) hz
    simpa [hgy] using hz0
  have hsupp : (a : Perm4).support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    exact mem_support.mpr (hafree i)
  have hctype :
      (finRotate 4).cycleType = (a : Perm4).cycleType := by
    rw [cycleType_finRotate_of_le (by norm_num), hcycle.cycleType, hsupp]
    simp
  have hconj : IsConj (finRotate 4) (a : Perm4) :=
    isConj_iff_cycleType_eq.2 hctype
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hbase :
      NoNoRepresentable (Subgroup.zpowers (finRotate 4)) := by
    simpa [Subgroup.zpowers_eq_closure] using
      NoNoRepresentable_C_n_polymorphic 4 (by norm_num)
  have htransport :=
    NoNoRepresentable_conjMap (Subgroup.zpowers (finRotate 4)) c hbase
  rw [MonoidHom.map_zpowers] at htransport
  have hc' :
      ((MulAut.conj c : MulAut Perm4) : Perm4 →* Perm4) (finRotate 4) =
        (a : Perm4) := by
    simpa [MulAut.conj_apply] using hc
  rw [hc', ← hG] at htransport
  exact htransport

end CyclicFour

section TwoBlocks

private theorem noNoRepresentable_of_full_two_block_stabilizer
    (G : Subgroup Perm4) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hfull : G = blockSystemStabilizer G himp) :
    NoNoRepresentable G := by
  let R := blockRelation G himp
  apply noNoRepresentable_of_moving_relation G R
  · simpa [R, blockSystemStabilizer] using hfull.symm
  · refine ⟨incidenceRow (minimalBlock G himp), ?_⟩
    exact ⟨minimalBlock G himp, ⟨1, G.one_mem, by simp⟩, rfl⟩
  · intro x hx
    obtain ⟨C, hC, rfl⟩ := hx
    have hCcard :
        C.ncard = 2 :=
      minimalBlockIndex_ncard_eq G himp h2 ⟨C, hC⟩
    obtain ⟨i, hiC⟩ := (Set.ncard_pos).mp (by omega : 0 < C.ncard)
    have hlt : C.ncard < (Set.univ : Set (Fin 4)).ncard := by
      simp [hCcard]
    obtain ⟨j, -, hjC⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard
        (s := C) (t := Set.univ) hlt
    have hi : incidenceRow C i = true :=
      (incidenceRow_apply_eq_true_iff C i).2 hiC
    have hj : incidenceRow C j = false := by
      cases hval : incidenceRow C j
      · rfl
      · exact (hjC ((incidenceRow_apply_eq_true_iff C j).1 hval)).elim
    exact exists_mover_of_transitive_of_nonconstant G himp.1
      (incidenceRow C) ⟨j, hj⟩ ⟨i, hi⟩

/-- Structural terminal for the transitive `2 + 2` block branch.  It uses only
the faithful `S₂ ≀ S₂` bound and the cyclic/Klein dichotomy at order four. -/
theorem imprimitive_d2_noNo_of_two_blocks_structural
    (G : Subgroup Perm4) (himp : ImprimitiveOn G)
    (h2 : (minimalBlock G himp).ncard = 2)
    (hs : blockCount G himp = 2) :
    NoNoRepresentable G := by
  classical
  let W := blockSystemStabilizer G himp
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype W := Fintype.ofFinite W
  have hblocks :
      Fintype.card (MinimalBlockIndex G himp) = 2 := by
    exact hs
  have hWle : Fintype.card W ≤ 8 :=
    blockSystemStabilizer_card_le_eight_of_two_blocks G himp hblocks h2
  have hGW : G ≤ W := le_blockSystemStabilizer G himp
  have hGleW : Fintype.card G ≤ Fintype.card W := by
    apply Fintype.card_le_of_injective
      (fun g : G => (⟨g.1, hGW g.2⟩ : W))
    intro g h hgh
    apply Subtype.ext
    exact congrArg (fun w : W => (w : Perm4)) hgh
  have hdvd : 4 ∣ Fintype.card G :=
    degree_dvd_card_of_transitive G himp
  have hcardCases : Fintype.card G = 4 ∨ Fintype.card G = 8 := by
    obtain ⟨k, hk⟩ := hdvd
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have hbound : Fintype.card G ≤ 8 := hGleW.trans hWle
    omega
  rcases hcardCases with hcard4 | hcard8
  · by_cases hcyclic : IsCyclic G
    · exact noNoRepresentable_of_transitive_cyclic_four G hcard4 hcyclic himp.1
    · have hnatCard : Nat.card G = 2 ^ 2 := by
        rw [Nat.card_eq_fintype_card, hcard4]
        norm_num
      letI : IsKleinFour G :=
        { card_four := by
            rw [Nat.card_eq_fintype_card, hcard4]
          exponent_two :=
            (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hnatCard).1 hcyclic }
      exact noNoRepresentable_of_transitive_klein_four G himp.1
  · have hWcard : Fintype.card W = 8 := by omega
    have hfull : G = W := by
      apply Subgroup.eq_of_le_of_card_ge hGW
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hWcard, hcard8]
    exact noNoRepresentable_of_full_two_block_stabilizer G himp h2 hfull

end TwoBlocks

end DanusTransitive
end BooleanQ2
