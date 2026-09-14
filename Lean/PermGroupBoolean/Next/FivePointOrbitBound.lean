import PermGroupBoolean.Next.RankSourceOrbits
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace LayerRepair
open PermGroupBoolean

namespace FivePointOrbitBound

/-- The actual Boolean rank sources are equivalent to subsets of the given size. -/
noncomputable def rankSourceEquivPowersetCard (n k : ℕ) :
    RankSource n k ≃
      {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k} := by
  classical
  refine Equiv.ofBijective
    (fun A => ⟨A.val.lambda,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property⟩⟩) ⟨?_, ?_⟩
  · intro A B h
    exact Subtype.ext (BoolSeq.ext_lambda (congrArg Subtype.val h))
  · intro s
    have hsupport : BoolSeq.lambda (fun i : Fin n => if i ∈ s.val then true else false) =
        s.val := by
      ext i
      simp
    refine ⟨⟨(fun i => if i ∈ s.val then true else false), ?_⟩, ?_⟩
    · rw [hsupport]
      exact (Finset.mem_powersetCard.mp s.property).2
    · exact Subtype.ext hsupport

theorem card_rankSource (n k : ℕ) :
    Fintype.card (RankSource n k) = n.choose k := by
  classical
  rw [Fintype.card_congr (rankSourceEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard]
  simp

/-- Restriction of the existing right action to rank sources. -/
def rankSourceRightAct {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (A : RankSource n k) : RankSource n k :=
  ⟨A.val.rightAct σ, by
    rw [BoolSeq.lambda_rightAct, Finset.card_map]
    exact A.property⟩

theorem rankSourceRightAct_injective {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (rankSourceRightAct (k := k) σ) := by
  intro A B h
  apply Subtype.ext
  have hval : A.val.rightAct σ = B.val.rightAct σ := congrArg Subtype.val h
  have hinv := congrArg (fun C : BoolSeq n => C.rightAct σ⁻¹) hval
  simpa only [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    using hinv

/-- Moving representatives give distinct points outside the representative set. -/
theorem two_mul_card_quotient_le {X : Type*} [Fintype X] (s : Setoid X)
    (f : X → X) (hf : Function.Injective f)
    (hq : ∀ a, Quotient.mk s (f a) = Quotient.mk s a) :
    2 * Nat.card (Quotient s) ≤
      Nat.card X + Nat.card {a : X // f a = a} := by
  classical
  letI : Fintype (Quotient s) := Quotient.fintype s
  simp only [Nat.card_eq_fintype_card]
  let R : Finset X := Finset.univ.image (Quotient.out : Quotient s → X)
  let M : Finset X := R.filter (fun a => f a ≠ a)
  have hR : R.card = Fintype.card (Quotient s) := by
    simp only [R, Finset.card_image_of_injective _ Quotient.out_injective,
      Finset.card_univ]
  have hrep : ∀ a ∈ R, ∀ b ∈ R,
      Quotient.mk s a = Quotient.mk s b → a = b := by
    intro a ha b hb hab
    obtain ⟨qa, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨qb, _, rfl⟩ := Finset.mem_image.mp hb
    simpa only [Quotient.out_eq] using congrArg Quotient.out hab
  have hd : Disjoint R (M.image f) := by
    apply Finset.disjoint_left.mpr
    intro b hb hbm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbm
    obtain ⟨haR, hmove⟩ := Finset.mem_filter.mp ha
    exact hmove (hrep (f a) hb a haR (hq a))
  have hspace : R.card + M.card ≤ Fintype.card X := by
    have h := Finset.card_le_univ (R ∪ M.image f)
    rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hf] at h
  have hfixed : (R.filter (fun a => f a = a)).card ≤
      Fintype.card {a : X // f a = a} := by
    rw [Fintype.card_subtype]
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (fun a => f a = a)
  change (R.filter (fun a => f a = a)).card + M.card = R.card at hsplit
  omega

/-- A moved pair either is the whole fixed support or is disjoint from it. -/
theorem fixed_rankTwo_support_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n) (hx : σ x ≠ x) (A : RankSource n 2)
    (hA : A.val.rightAct σ = A.val) :
    A.val.lambda ∈ insert ({x, σ x} : Finset (Fin n))
      (((Finset.univ : Finset (Fin n)) \ {x, σ x}).powersetCard 2) := by
  classical
  have hxy : x ≠ σ x := Ne.symm hx
  have hmem : σ x ∈ A.val.lambda ↔ x ∈ A.val.lambda := by
    simp only [BoolSeq.mem_lambda]
    exact Iff.of_eq (congrArg (fun b : Bool => b = true) (congrFun hA x))
  by_cases h : x ∈ A.val.lambda
  · apply Finset.mem_insert.mpr
    left
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h
      · exact hmem.mpr h
    · simp [A.property, hxy]
  · apply Finset.mem_insert.mpr
    right
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, A.property⟩
    intro z hz
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · exact h hz
    · exact h (hmem.mp hz)

end FivePointOrbitBound

open FivePointOrbitBound

/-- Every nonidentity permutation of five points fixes at most four rank-two sources. -/
theorem fivePoint_fixed_rankTwo_le_four (σ : Equiv.Perm (Fin 5)) (hσ : σ ≠ 1) :
    Nat.card {A : RankSource 5 2 // A.val.rightAct σ = A.val} ≤ 4 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin 5, σ x ≠ x := by
    by_contra h
    apply hσ
    apply Equiv.ext
    intro x
    simpa using not_exists.mp h x
  let T : Finset (Finset (Fin 5)) :=
    insert {x, σ x} (((Finset.univ : Finset (Fin 5)) \ {x, σ x}).powersetCard 2)
  let F := {A : RankSource 5 2 // A.val.rightAct σ = A.val}
  let toSupport : F → T := fun A =>
    ⟨A.val.val.lambda, fixed_rankTwo_support_mem σ x hx A.val A.property⟩
  have hinj : Function.Injective toSupport := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    exact BoolSeq.ext_lambda (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective toSupport hinj
  have hrest : ((Finset.univ : Finset (Fin 5)) \ {x, σ x}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Ne.symm hx]
  have hT : T.card ≤ 4 := by
    have hi := Finset.card_insert_le ({x, σ x} : Finset (Fin 5))
      (((Finset.univ : Finset (Fin 5)) \ {x, σ x}).powersetCard 2)
    rw [Finset.card_powersetCard, hrest] at hi
    norm_num at hi
    exact hi
  rw [Nat.card_eq_fintype_card]
  exact hcard.trans (by simpa only [Fintype.card_coe] using hT)

/-- The raw group-theoretic bound for the actual shared rank-two source quotient. -/
theorem fivePoint_sourceOrbit_le_seven
    (G : Subgroup (Equiv.Perm (Fin 5))) (hG : G ≠ ⊥) :
    Nat.card (SourceOrbit G 2) ≤ 7 := by
  classical
  obtain ⟨σ, hσ⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hG
  have hσval : (σ : Equiv.Perm (Fin 5)) ≠ 1 := by
    intro h
    exact hσ (Subtype.ext h)
  have hcount := two_mul_card_quotient_le (sourceSetoid G 2)
    (rankSourceRightAct (k := 2) σ.val) (rankSourceRightAct_injective σ.val)
    (fun A => (sourceClass_eq_iff G 2 _ _).mpr
      ⟨σ.val⁻¹, G.inv_mem σ.property, by
        change (A.val.rightAct σ.val).rightAct σ.val⁻¹ = A.val
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]⟩)
  have hfix := fivePoint_fixed_rankTwo_le_four σ.val hσval
  have hfixed_eq :
      Nat.card {A : RankSource 5 2 // rankSourceRightAct σ.val A = A} =
      Nat.card {A : RankSource 5 2 // A.val.rightAct σ.val = A.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun A => Subtype.ext_iff)
  have htotal : Nat.card (RankSource 5 2) = 10 := by
    rw [Nat.card_eq_fintype_card, card_rankSource]
    norm_num [Nat.choose]
  rw [hfixed_eq, htotal] at hcount
  change 2 * Nat.card (SourceOrbit G 2) ≤
    10 + Nat.card {A : RankSource 5 2 // A.val.rightAct σ.val = A.val} at hcount
  omega

#check fivePoint_fixed_rankTwo_le_four
#check fivePoint_sourceOrbit_le_seven
#print axioms rankSourceEquivPowersetCard
#print axioms card_rankSource
#print axioms two_mul_card_quotient_le
#print axioms fivePoint_fixed_rankTwo_le_four
#print axioms fivePoint_sourceOrbit_le_seven

end LayerRepair
