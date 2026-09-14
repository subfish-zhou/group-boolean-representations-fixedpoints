import Mathlib

namespace PermGroupBoolean.Q2fpf

noncomputable section

open Set

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- A finite generating family which is irredundant even after identifying a
generator with the inverse of another one, together with its sharp elementary
capacity bound. -/
structure MinimalGeneratorData (H : Type*) [Group H] [Fintype H] [DecidableEq H] where
  d : ℕ
  gen : Fin d → H
  gens_generate : Subgroup.closure (Set.range gen) = ⊤
  generator_ne_one : ∀ i, gen i ≠ 1
  generator_eq_or_inv_imp_same :
    ∀ i j, gen i = gen j ∨ gen i = (gen j)⁻¹ → i = j
  capacity : 2 ^ d ≤ Fintype.card H

namespace MinimalGeneratorData

variable (D : MinimalGeneratorData H)

/-- The direct inversion-separated form used by the regular generator lane
interfaces. -/
theorem inversionSeparated :
    ∀ i j, D.gen i = (D.gen j)⁻¹ → i = j := by
  intro i j hij
  exact D.generator_eq_or_inv_imp_same i j (Or.inr hij)

end MinimalGeneratorData

private def generatingCardWitness :
    ∃ n : ℕ, ∃ s : Finset H,
      Subgroup.closure (s : Set H) = ⊤ ∧ s.card = n := by
  refine ⟨Fintype.card H, Finset.univ, ?_, Finset.card_univ⟩
  apply top_unique
  intro x _
  exact Subgroup.subset_closure (by simp)

private def generatingCardPredicate (n : ℕ) : Prop :=
  ∃ s : Finset H, Subgroup.closure (s : Set H) = ⊤ ∧ s.card = n

private def minimalGeneratingCard : ℕ :=
  by
    classical
    exact Nat.find (show ∃ n, generatingCardPredicate (H := H) n from
      generatingCardWitness (H := H))

private def minimalGeneratingFinset : Finset H :=
  by
    classical
    exact Classical.choose
      (Nat.find_spec (show ∃ n, generatingCardPredicate (H := H) n from
        generatingCardWitness (H := H)))

private theorem minimalGeneratingFinset_spec :
    Subgroup.closure (minimalGeneratingFinset (H := H) : Set H) = ⊤ ∧
      (minimalGeneratingFinset (H := H)).card = minimalGeneratingCard (H := H) := by
  classical
  exact Classical.choose_spec
    (Nat.find_spec (show ∃ n, generatingCardPredicate (H := H) n from
      generatingCardWitness (H := H)))

private theorem minimalGeneratingFinset_card_le
    (s : Finset H) (hs : Subgroup.closure (s : Set H) = ⊤) :
    (minimalGeneratingFinset (H := H)).card ≤ s.card := by
  have hw :
      generatingCardPredicate (H := H) s.card :=
    ⟨s, hs, rfl⟩
  have hfind : minimalGeneratingCard (H := H) ≤ s.card := by
    classical
    exact Nat.find_min'
      (show ∃ n, generatingCardPredicate (H := H) n from
        generatingCardWitness (H := H)) hw
  rw [(minimalGeneratingFinset_spec (H := H)).2]
  exact hfind

private theorem minimalGeneratingFinset_irredundant
    {x : H} (hx : x ∈ minimalGeneratingFinset (H := H)) :
    x ∉ Subgroup.closure
      ((minimalGeneratingFinset (H := H)).erase x : Set H) := by
  intro hxclosure
  have herase :
      Subgroup.closure
          ((minimalGeneratingFinset (H := H)).erase x : Set H) = ⊤ := by
    apply top_unique
    rw [← (minimalGeneratingFinset_spec (H := H)).1,
      Subgroup.closure_le]
    intro y hy
    by_cases hyx : y = x
    · simpa [hyx] using hxclosure
    · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  have hle := minimalGeneratingFinset_card_le
    ((minimalGeneratingFinset (H := H)).erase x) herase
  have hlt := Finset.card_erase_lt_of_mem hx
  omega

private def chosenGen :
    Fin (minimalGeneratingFinset (H := H)).card → H :=
  fun i => ((minimalGeneratingFinset (H := H)).equivFin.symm i).1

private theorem chosenGen_mem (i) :
    chosenGen (H := H) i ∈ minimalGeneratingFinset (H := H) :=
  ((minimalGeneratingFinset (H := H)).equivFin.symm i).2

private theorem chosenGen_injective :
    Function.Injective (chosenGen (H := H)) := by
  intro i j hij
  apply (minimalGeneratingFinset (H := H)).equivFin.symm.injective
  exact Subtype.ext hij

private theorem chosenGen_range :
    Set.range (chosenGen (H := H)) =
      (minimalGeneratingFinset (H := H) : Set H) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact chosenGen_mem (H := H) i
  · intro hx
    let y : ↥(minimalGeneratingFinset (H := H)) := ⟨x, hx⟩
    refine ⟨(minimalGeneratingFinset (H := H)).equivFin y, ?_⟩
    simp [chosenGen, y]

private theorem chosenGen_not_mem_others (i) :
    chosenGen (H := H) i ∉
      Subgroup.closure {x | ∃ j, j ≠ i ∧ chosenGen (H := H) j = x} := by
  intro hi
  apply minimalGeneratingFinset_irredundant (chosenGen_mem (H := H) i)
  exact (Subgroup.closure_mono (by
    rintro x ⟨j, hji, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h => hji (chosenGen_injective (H := H) h), chosenGen_mem (H := H) j⟩)) hi

private def prefixSubgroup {d : ℕ} (gen : Fin d → H) (k : ℕ) : Subgroup H :=
  Subgroup.closure (gen '' {i | i.val < k})

private theorem prefixSubgroup_mono {d : ℕ} (gen : Fin d → H) {k l : ℕ}
    (hkl : k ≤ l) :
    prefixSubgroup gen k ≤ prefixSubgroup gen l :=
  Subgroup.closure_mono (Set.image_mono (by
    intro i hi
    exact lt_of_lt_of_le hi hkl))

private theorem generator_mem_next_prefix {d : ℕ} (gen : Fin d → H)
    {k : ℕ} (hk : k < d) :
    gen ⟨k, hk⟩ ∈ prefixSubgroup gen (k + 1) := by
  apply Subgroup.subset_closure
  exact ⟨⟨k, hk⟩, by simp, rfl⟩

private theorem generator_not_mem_prefix_of_irredundant
    {d : ℕ} (gen : Fin d → H)
    (hirr : ∀ i, gen i ∉ Subgroup.closure {x | ∃ j, j ≠ i ∧ gen j = x})
    {k : ℕ} (hk : k < d) :
    gen ⟨k, hk⟩ ∉ prefixSubgroup gen k := by
  intro hmem
  apply hirr ⟨k, hk⟩
  exact (Subgroup.closure_mono (by
    rintro x ⟨j, hjk, rfl⟩
    exact ⟨j, Fin.ne_of_lt hjk, rfl⟩)) hmem

private def twoCosetMap (K L : Subgroup H) (g : H)
    (hKL : K ≤ L) (hgL : g ∈ L) : Bool × K → L
  | (false, k) => ⟨k, hKL k.2⟩
  | (true, k) => ⟨g * k, L.mul_mem hgL (hKL k.2)⟩

private theorem twoCosetMap_injective (K L : Subgroup H) (g : H)
    (hKL : K ≤ L) (hgL : g ∈ L) (hgK : g ∉ K) :
    Function.Injective (twoCosetMap K L g hKL hgL) := by
  rintro ⟨b, k⟩ ⟨c, l⟩ h
  cases b <;> cases c
  · have hkl : (k : H) = l := by
      simpa [twoCosetMap] using congrArg ((↑) : L → H) h
    apply Prod.ext
    · rfl
    · exact Subtype.ext hkl
  · exfalso
    apply hgK
    have hmul : g * (l : H) ∈ K := by
      have hv : (k : H) = g * l := by
        simpa [twoCosetMap] using congrArg ((↑) : L → H) h
      rw [← hv]
      exact k.2
    have := K.mul_mem hmul (K.inv_mem l.2)
    simpa [mul_assoc] using this
  · exfalso
    apply hgK
    have hmul : g * (k : H) ∈ K := by
      have hv : g * (k : H) = l := by
        simpa [twoCosetMap] using congrArg ((↑) : L → H) h
      rw [hv]
      exact l.2
    have := K.mul_mem hmul (K.inv_mem k.2)
    simpa [mul_assoc] using this
  · have hkl : g * (k : H) = g * l := by
      simpa [twoCosetMap] using congrArg ((↑) : L → H) h
    have hkl' : (k : H) = l := mul_left_cancel hkl
    apply Prod.ext
    · rfl
    · exact Subtype.ext hkl'

/-- The cardinality bound for any finite irredundant ordered generating family.
The proof constructs, at every prefix, the two disjoint cosets `K` and `gK`
inside the next prefix subgroup. -/
theorem capacity_of_irredundant_generating_family
    {d : ℕ} (gen : Fin d → H)
    (hgenerate : Subgroup.closure (Set.range gen) = ⊤)
    (hirr : ∀ i, gen i ∉
      Subgroup.closure {x | ∃ j, j ≠ i ∧ gen j = x}) :
    2 ^ d ≤ Fintype.card H := by
  letI (K : Subgroup H) : Fintype K := Fintype.ofFinite K
  have hprefix : ∀ k : ℕ, k ≤ d →
      2 ^ k ≤ Fintype.card (prefixSubgroup gen k) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using
          (Fintype.card_pos :
            0 < Fintype.card (prefixSubgroup gen 0))
    | succ k ih =>
        intro hk
        have hklt : k < d := Nat.lt_of_succ_le hk
        let K := prefixSubgroup gen k
        let L := prefixSubgroup gen (k + 1)
        let g := gen ⟨k, hklt⟩
        have hKL : K ≤ L :=
          prefixSubgroup_mono gen (Nat.le_succ k)
        have hgL : g ∈ L :=
          generator_mem_next_prefix gen hklt
        have hgK : g ∉ K :=
          generator_not_mem_prefix_of_irredundant gen hirr hklt
        have hdouble : 2 * Fintype.card K ≤ Fintype.card L := by
          simpa [Fintype.card_prod, Fintype.card_bool] using
            Fintype.card_le_of_injective
              (twoCosetMap K L g hKL hgL)
              (twoCosetMap_injective K L g hKL hgL hgK)
        have hprev := ih (Nat.le_trans (Nat.le_succ k) hk)
        simpa [Nat.pow_succ, Nat.mul_comm] using
          Nat.mul_le_mul_left 2 hprev |>.trans hdouble
  have hend := hprefix d le_rfl
  have hprefix_top : prefixSubgroup gen d = ⊤ := by
    rw [← hgenerate]
    apply congrArg Subgroup.closure
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
  simpa [hprefix_top] using hend

/-- Every nontrivial finite group has a canonical (choice-based) finite
generating family satisfying nonidentity, inverse separation, and the
`2^d ≤ |H|` capacity bound. -/
def minimalGeneratorData [Nontrivial H] : MinimalGeneratorData H where
  d := (minimalGeneratingFinset (H := H)).card
  gen := chosenGen (H := H)
  gens_generate := by
    rw [chosenGen_range]
    exact (minimalGeneratingFinset_spec (H := H)).1
  generator_ne_one := by
    intro i hi
    apply chosenGen_not_mem_others (H := H) i
    simpa [hi] using
      (Subgroup.one_mem
        (Subgroup.closure
          {x | ∃ j, j ≠ i ∧ chosenGen (H := H) j = x}))
  generator_eq_or_inv_imp_same := by
    intro i j hij
    rcases hij with hij | hij
    · exact chosenGen_injective (H := H) hij
    · by_contra hne
      apply chosenGen_not_mem_others (H := H) i
      have hj :
          chosenGen (H := H) j ∈
            Subgroup.closure
              {x | ∃ k, k ≠ i ∧ chosenGen (H := H) k = x} :=
        Subgroup.subset_closure ⟨j, Ne.symm hne, rfl⟩
      have hinv := Subgroup.inv_mem
        (Subgroup.closure
          {x | ∃ k, k ≠ i ∧ chosenGen (H := H) k = x}) hj
      simpa [hij] using hinv
  capacity := capacity_of_irredundant_generating_family
    (chosenGen (H := H))
    (by
      rw [chosenGen_range]
      exact (minimalGeneratingFinset_spec (H := H)).1)
    (chosenGen_not_mem_others (H := H))

private theorem others_set_eq_range_subtype
    {d : ℕ} (gen : Fin d → H) (i : Fin d) :
    {x | ∃ j, j ≠ i ∧ gen j = x} =
      Set.range (fun j : {j : Fin d // j ≠ i} => gen j) := by
  ext x
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact ⟨⟨j, hji⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, j.2, rfl⟩

theorem minimalGeneratorData_subgroup_irredundant [Nontrivial H] :
    ∀ i, (minimalGeneratorData (H := H)).gen i ∉
      Subgroup.closure
        (Set.range
          (fun j : {j : Fin (minimalGeneratorData (H := H)).d // j ≠ i} =>
            (minimalGeneratorData (H := H)).gen j)) := by
  intro i
  simpa [minimalGeneratorData, others_set_eq_range_subtype] using
    (chosenGen_not_mem_others (H := H) i)

universe u

/-- Allocator-independent front-half data for a universal regular action. It
contains only honest group coordinates and the automatically constructed
generator package. -/
structure UniversalRegularGeneratorFrontHalf where
  H : Type u
  [instGroup : Group H]
  [instFintype : Fintype H]
  [instDecidableEq : DecidableEq H]
  [instNontrivial : Nontrivial H]
  n : ℕ
  coord : H ≃ Fin n
  generators : MinimalGeneratorData H

attribute [instance] UniversalRegularGeneratorFrontHalf.instGroup
attribute [instance] UniversalRegularGeneratorFrontHalf.instFintype
attribute [instance] UniversalRegularGeneratorFrontHalf.instDecidableEq
attribute [instance] UniversalRegularGeneratorFrontHalf.instNontrivial

namespace UniversalRegularGeneratorFrontHalf

variable (D : UniversalRegularGeneratorFrontHalf)

abbrev d : ℕ := D.generators.d
abbrev gen : Fin D.d → D.H := D.generators.gen

theorem gens_generate : Subgroup.closure (Set.range D.gen) = ⊤ :=
  D.generators.gens_generate

theorem generator_ne_one : ∀ i, D.gen i ≠ 1 :=
  D.generators.generator_ne_one

theorem generator_eq_or_inv_imp_same :
    ∀ i j, D.gen i = D.gen j ∨ D.gen i = (D.gen j)⁻¹ → i = j :=
  D.generators.generator_eq_or_inv_imp_same

theorem inversionSeparated :
    ∀ i j, D.gen i = (D.gen j)⁻¹ → i = j :=
  D.generators.inversionSeparated

theorem capacity : 2 ^ D.d ≤ Fintype.card D.H :=
  D.generators.capacity

end UniversalRegularGeneratorFrontHalf

/-- Produce the complete regular-action generator front half from genuine
coordinates; no source templates, target weights, allocator, or FPF conclusion
is required. -/
def universalRegularGeneratorFrontHalf
    {n : ℕ} [Nontrivial H] (coord : H ≃ Fin n) :
    UniversalRegularGeneratorFrontHalf where
  H := H
  instGroup := inferInstance
  instFintype := inferInstance
  instDecidableEq := inferInstance
  instNontrivial := inferInstance
  n := n
  coord := coord
  generators := minimalGeneratorData (H := H)

theorem universalRegularGeneratorFrontHalf_subgroup_irredundant
    {n : ℕ} [Nontrivial H] (coord : H ≃ Fin n) :
    ∀ i, (universalRegularGeneratorFrontHalf (H := H) coord).gen i ∉
      Subgroup.closure
        (Set.range
          (fun j :
            {j : Fin (universalRegularGeneratorFrontHalf (H := H) coord).d // j ≠ i} =>
            (universalRegularGeneratorFrontHalf (H := H) coord).gen j)) := by
  simpa [universalRegularGeneratorFrontHalf, UniversalRegularGeneratorFrontHalf.gen,
    UniversalRegularGeneratorFrontHalf.d] using
    (minimalGeneratorData_subgroup_irredundant (H := H))

end

end PermGroupBoolean.Q2fpf
