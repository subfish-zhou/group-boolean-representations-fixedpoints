import PermGroupBoolean.Q2fpf.SetTransitiveFourTargetEndCl
import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Logic.Equiv.Fintype

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

private abbrev altGroup (n : Nat) : Subgroup (Equiv.Perm (Fin n)) :=
  alternatingGroup (Fin n)

private theorem rank_le_dimension {n : Nat} (A : BoolSeq n) :
    rank A ≤ n := by
  simpa [rank] using Finset.card_le_univ A.lambda

private theorem eq_zero_of_rank_zero {n : Nat} {A : BoolSeq n} (hA : rank A = 0) :
    A = BoolSeq.zero := by
  apply BoolSeq.ext_lambda
  have hEmpty : A.lambda = ∅ := by
    exact Finset.card_eq_zero.mp (by simpa [rank] using hA)
  simpa using hEmpty

private theorem eq_one_of_rank_full {n : Nat} {A : BoolSeq n} (hA : rank A = n) :
    A = BoolSeq.one := by
  apply BoolSeq.ext_lambda
  have hUniv : A.lambda = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [rank] using hA
  simpa using hUniv

private theorem bool_eq_false_of_ne_true {b : Bool} (hb : b ≠ true) : b = false := by
  cases b <;> simp at hb <;> simp [hb]

private theorem exists_point_mem_of_rank_pos {n : Nat} {A : BoolSeq n} (hA : 0 < rank A) :
    ∃ i : Fin n, A i = true := by
  have hCard : 0 < A.lambda.card := by
    simpa [rank] using hA
  rcases Finset.card_pos.mp hCard with ⟨i, hi⟩
  exact ⟨i, (BoolSeq.mem_lambda A i).1 hi⟩

private theorem exists_point_not_mem_of_rank_lt_full {n : Nat} {A : BoolSeq n} (hA : rank A < n) :
    ∃ i : Fin n, A i = false := by
  have hCompCard : 0 < A.lambdaᶜ.card := by
    have hComp : A.lambdaᶜ.card = n - rank A := by
      simpa [rank] using Finset.card_compl A.lambda
    omega
  rcases Finset.card_pos.mp hCompCard with ⟨i, hi⟩
  have hiNot : i ∉ A.lambda := by
    simpa using hi
  exact ⟨i, bool_eq_false_of_ne_true fun hTrue =>
    hiNot ((BoolSeq.mem_lambda A i).2 hTrue)⟩

private theorem exists_distinct_points_of_card_ge_two {n : Nat} {s : Finset (Fin n)}
    (hs : 2 ≤ s.card) :
    ∃ i j : Fin n, i ∈ s ∧ j ∈ s ∧ i ≠ j := by
  have hsPos : 0 < s.card := by omega
  rcases Finset.card_pos.mp hsPos with ⟨i, hi⟩
  have hErasePos : 0 < (s.erase i).card := by
    have hErase : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi
    omega
  rcases Finset.card_pos.mp hErasePos with ⟨j, hj⟩
  exact ⟨i, j, hi, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩

private theorem exists_third_point_of_card_ge_three {n : Nat} {s : Finset (Fin n)}
    (hs : 3 ≤ s.card) {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ k : Fin n, k ∈ s ∧ k ≠ i ∧ k ≠ j := by
  have hjErase : j ∈ s.erase i := by
    simp [hj, hij.symm]
  have hErasePos : 0 < ((s.erase i).erase j).card := by
    have hiErase : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi
    have hjEraseCard : ((s.erase i).erase j).card + 1 = (s.erase i).card :=
      Finset.card_erase_add_one hjErase
    omega
  rcases Finset.card_pos.mp hErasePos with ⟨k, hk⟩
  have hkErase : k ∈ s.erase i := Finset.mem_of_mem_erase hk
  exact ⟨k, Finset.mem_of_mem_erase hkErase,
    (Finset.ne_of_mem_erase hkErase), Finset.ne_of_mem_erase hk⟩

private theorem rightAct_swap_eq_self_of_eq {n : Nat} {A : BoolSeq n} {i j : Fin n}
    (hij : A i = A j) :
    A.rightAct (Equiv.swap i j) = A := by
  funext x
  by_cases hxi : x = i
  · subst hxi
    simpa [BoolSeq.rightAct] using hij.symm
  · by_cases hxj : x = j
    · subst hxj
      simpa [BoolSeq.rightAct] using hij
    · simp [BoolSeq.rightAct, Equiv.swap_apply_of_ne_of_ne, hxi, hxj]

private noncomputable def sameRankTransportPerm {n : Nat} {A C : BoolSeq n}
    (hAC : rank A = rank C) : Equiv.Perm (Fin n) :=
  Equiv.extendSubtype
    (Finset.equivOfCardEq (s := C.lambda) (t := A.lambda)
      (by simpa [rank] using hAC.symm))

private theorem sameRankTransportPerm_rightAct {n : Nat} {A C : BoolSeq n}
    (hAC : rank A = rank C) :
    A.rightAct (sameRankTransportPerm hAC) = C := by
  classical
  let e : C.lambda ≃ A.lambda :=
    Finset.equivOfCardEq (s := C.lambda) (t := A.lambda)
      (by simpa [rank] using hAC.symm)
  let σ : Equiv.Perm (Fin n) := Equiv.extendSubtype e
  change A.rightAct σ = C
  funext i
  by_cases hi : i ∈ C.lambda
  · have hσ : σ i ∈ A.lambda := Equiv.extendSubtype_mem e i hi
    have hA : A (σ i) = true := (BoolSeq.mem_lambda A (σ i)).1 hσ
    have hC : C i = true := (BoolSeq.mem_lambda C i).1 hi
    simp [BoolSeq.rightAct, hA, hC]
  · have hσ : σ i ∉ A.lambda := Equiv.extendSubtype_not_mem e i hi
    have hA : A (σ i) = false := bool_eq_false_of_ne_true fun hTrue =>
      hσ ((BoolSeq.mem_lambda A (σ i)).2 hTrue)
    have hC : C i = false := bool_eq_false_of_ne_true fun hTrue =>
      hi ((BoolSeq.mem_lambda C i).2 hTrue)
    simp [BoolSeq.rightAct, hA, hC]

private theorem sign_eq_neg_one_of_not_mem_alt {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∉ altGroup n) :
    Equiv.Perm.sign σ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hSign | hSign
  · exact False.elim (hσ (Equiv.Perm.mem_alternatingGroup.mpr hSign))
  · exact hSign

private theorem exists_alt_stabilizer_map_mem {n : Nat} (hn : 4 ≤ n)
    {A : BoolSeq n} {i j : Fin n}
    (hi : A i = true) (hj : A j = true) :
    ∃ g : Equiv.Perm (Fin n),
      g ∈ altGroup n ∧ A.rightAct g = A ∧ g i = j := by
  classical
  by_cases hij : i = j
  · subst hij
    exact ⟨1, by simp [altGroup, Equiv.Perm.mem_alternatingGroup],
      BoolSeq.rightAct_one_perm A, rfl⟩
  · by_cases hComp2 : 2 ≤ A.lambdaᶜ.card
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_distinct_points_of_card_ge_two hComp2
      have haNot : a ∉ A.lambda := by simpa using ha
      have hbNot : b ∉ A.lambda := by simpa using hb
      have haA : A a = false := bool_eq_false_of_ne_true fun hTrue =>
        haNot ((BoolSeq.mem_lambda A a).2 hTrue)
      have hbA : A b = false := bool_eq_false_of_ne_true fun hTrue =>
        hbNot ((BoolSeq.mem_lambda A b).2 hTrue)
      let g : Equiv.Perm (Fin n) := Equiv.swap i j * Equiv.swap a b
      have hswap_ij : A.rightAct (Equiv.swap i j) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hi, hj])
      have hswap_ab : A.rightAct (Equiv.swap a b) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [haA, hbA])
      have hgFix : A.rightAct g = A := by
        dsimp [g]
        calc
          A.rightAct (Equiv.swap i j * Equiv.swap a b)
              = (A.rightAct (Equiv.swap i j)).rightAct (Equiv.swap a b) :=
                  BoolSeq.rightAct_mul A _ _
          _ = A.rightAct (Equiv.swap a b) := by rw [hswap_ij]
          _ = A := hswap_ab
      have hia : i ≠ a := by
        intro hia
        subst hia
        simp [hi] at haA
      have hib : i ≠ b := by
        intro hib
        subst hib
        simp [hi] at hbA
      have hgij : g i = j := by
        dsimp [g]
        have hsab : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
        calc
          (Equiv.swap i j * Equiv.swap a b) i
              = Equiv.swap i j ((Equiv.swap a b) i) := rfl
          _ = Equiv.swap i j i := by rw [hsab]
          _ = j := by simp
      have hgAlt : g ∈ altGroup n := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hab]
        simp
      exact ⟨g, hgAlt, hgFix, hgij⟩
    · have hSupp3 : 3 ≤ A.lambda.card := by
        have hComp : A.lambdaᶜ.card = n - A.lambda.card := by
          simpa using Finset.card_compl A.lambda
        omega
      obtain ⟨k, hk, hki, hkj⟩ :=
        exists_third_point_of_card_ge_three hSupp3
          ((BoolSeq.mem_lambda A i).2 hi) ((BoolSeq.mem_lambda A j).2 hj) hij
      have hkA : A k = true := (BoolSeq.mem_lambda A k).1 hk
      let g : Equiv.Perm (Fin n) := Equiv.swap i j * Equiv.swap j k
      have hswap_ij : A.rightAct (Equiv.swap i j) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hi, hj])
      have hswap_jk : A.rightAct (Equiv.swap j k) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hj, hkA])
      have hgFix : A.rightAct g = A := by
        dsimp [g]
        calc
          A.rightAct (Equiv.swap i j * Equiv.swap j k)
              = (A.rightAct (Equiv.swap i j)).rightAct (Equiv.swap j k) :=
                  BoolSeq.rightAct_mul A _ _
          _ = A.rightAct (Equiv.swap j k) := by rw [hswap_ij]
          _ = A := hswap_jk
      have hgij : g i = j := by
        dsimp [g]
        have hsjk : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hki.symm
        calc
          (Equiv.swap i j * Equiv.swap j k) i
              = Equiv.swap i j ((Equiv.swap j k) i) := rfl
          _ = Equiv.swap i j i := by rw [hsjk]
          _ = j := by simp
      have hgAlt : g ∈ altGroup n := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkj.symm]
        simp
      exact ⟨g, hgAlt, hgFix, hgij⟩

private theorem exists_alt_stabilizer_map_complement {n : Nat} (hn : 4 ≤ n)
    {A : BoolSeq n} {i j : Fin n}
    (hi : A i = false) (hj : A j = false) :
    ∃ g : Equiv.Perm (Fin n),
      g ∈ altGroup n ∧ A.rightAct g = A ∧ g i = j := by
  classical
  by_cases hij : i = j
  · subst hij
    exact ⟨1, by simp [altGroup, Equiv.Perm.mem_alternatingGroup],
      BoolSeq.rightAct_one_perm A, rfl⟩
  · by_cases hSupp2 : 2 ≤ A.lambda.card
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_distinct_points_of_card_ge_two hSupp2
      have haA : A a = true := (BoolSeq.mem_lambda A a).1 ha
      have hbA : A b = true := (BoolSeq.mem_lambda A b).1 hb
      let g : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap i j
      have hswap_ab : A.rightAct (Equiv.swap a b) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [haA, hbA])
      have hswap_ij : A.rightAct (Equiv.swap i j) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hi, hj])
      have hgFix : A.rightAct g = A := by
        dsimp [g]
        calc
          A.rightAct (Equiv.swap a b * Equiv.swap i j)
              = (A.rightAct (Equiv.swap a b)).rightAct (Equiv.swap i j) :=
                  BoolSeq.rightAct_mul A _ _
          _ = A.rightAct (Equiv.swap i j) := by rw [hswap_ab]
          _ = A := hswap_ij
      have hja : j ≠ a := by
        intro hja
        subst hja
        simp [hj] at haA
      have hjb : j ≠ b := by
        intro hjb
        subst hjb
        simp [hj] at hbA
      have hgij : g i = j := by
        dsimp [g]
        have hsab : Equiv.swap a b j = j := Equiv.swap_apply_of_ne_of_ne hja hjb
        calc
          (Equiv.swap a b * Equiv.swap i j) i
              = Equiv.swap a b ((Equiv.swap i j) i) := rfl
          _ = Equiv.swap a b j := by simp
          _ = j := hsab
      have hgAlt : g ∈ altGroup n := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hij]
        simp
      exact ⟨g, hgAlt, hgFix, hgij⟩
    · have hComp3 : 3 ≤ A.lambdaᶜ.card := by
        have hComp : A.lambdaᶜ.card = n - A.lambda.card := by
          simpa using Finset.card_compl A.lambda
        omega
      have hiComp : i ∈ A.lambdaᶜ := by simpa [BoolSeq.mem_lambda, hi]
      have hjComp : j ∈ A.lambdaᶜ := by simpa [BoolSeq.mem_lambda, hj]
      obtain ⟨k, hk, hki, hkj⟩ :=
        exists_third_point_of_card_ge_three hComp3 hiComp hjComp hij
      have hkNot : k ∉ A.lambda := by simpa using hk
      have hkA : A k = false := bool_eq_false_of_ne_true fun hTrue =>
        hkNot ((BoolSeq.mem_lambda A k).2 hTrue)
      let g : Equiv.Perm (Fin n) := Equiv.swap i j * Equiv.swap j k
      have hswap_ij : A.rightAct (Equiv.swap i j) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hi, hj])
      have hswap_jk : A.rightAct (Equiv.swap j k) = A := by
        exact rightAct_swap_eq_self_of_eq (by simpa [hj, hkA])
      have hgFix : A.rightAct g = A := by
        dsimp [g]
        calc
          A.rightAct (Equiv.swap i j * Equiv.swap j k)
              = (A.rightAct (Equiv.swap i j)).rightAct (Equiv.swap j k) :=
                  BoolSeq.rightAct_mul A _ _
          _ = A.rightAct (Equiv.swap j k) := by rw [hswap_ij]
          _ = A := hswap_jk
      have hgij : g i = j := by
        dsimp [g]
        have hsjk : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hki.symm
        calc
          (Equiv.swap i j * Equiv.swap j k) i
              = Equiv.swap i j ((Equiv.swap j k) i) := rfl
          _ = Equiv.swap i j i := by rw [hsjk]
          _ = j := by simp
      have hgAlt : g ∈ altGroup n := by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkj.symm]
        simp
      exact ⟨g, hgAlt, hgFix, hgij⟩

private theorem le_fixed_on_mem {n : Nat} (hn : 4 ≤ n)
    {A B : BoolSeq n} (hAB : BoolSeq.le (altGroup n) A B)
    {i j : Fin n} (hi : A i = true) (hj : A j = true) :
    B i = B j := by
  rcases exists_alt_stabilizer_map_mem hn hi hj with ⟨g, hgAlt, hgA, hgi⟩
  have hfix :=
    (BoolSeq.le_iff_rightAct (altGroup n) A B).1 hAB ⟨g, hgAlt⟩ hgA
  have hval := congrArg (fun x => x i) hfix
  simpa [BoolSeq.rightAct, hgi] using hval.symm

private theorem le_fixed_on_complement {n : Nat} (hn : 4 ≤ n)
    {A B : BoolSeq n} (hAB : BoolSeq.le (altGroup n) A B)
    {i j : Fin n} (hi : A i = false) (hj : A j = false) :
    B i = B j := by
  rcases exists_alt_stabilizer_map_complement hn hi hj with ⟨g, hgAlt, hgA, hgi⟩
  have hfix :=
    (BoolSeq.le_iff_rightAct (altGroup n) A B).1 hAB ⟨g, hgAlt⟩ hgA
  have hval := congrArg (fun x => x i) hfix
  simpa [BoolSeq.rightAct, hgi] using hval.symm

/-- Same-rank Boolean sources lie in one natural `A_n`-orbit for `n ≥ 4`. -/
theorem naturalAlternating_rankTransport (n : Nat) (hn : 4 ≤ n) :
    RankTransport
      (alternatingGroup (Fin n) : Subgroup (Equiv.Perm (Fin n))) := by
  classical
  intro A C hAC
  by_cases hA0 : rank A = 0
  · have hC0 : rank C = 0 := by
      exact hAC.symm.trans hA0
    have hAzero : A = BoolSeq.zero := eq_zero_of_rank_zero hA0
    have hCzero : C = BoolSeq.zero := eq_zero_of_rank_zero hC0
    exact ⟨1, by simp [altGroup, Equiv.Perm.mem_alternatingGroup],
      by simpa [hAzero, hCzero]⟩
  · by_cases hAfull : rank A = n
    · have hCfull : rank C = n := by
        exact hAC.symm.trans hAfull
      have hAone : A = BoolSeq.one := eq_one_of_rank_full hAfull
      have hCone : C = BoolSeq.one := eq_one_of_rank_full hCfull
      exact ⟨1, by simp [altGroup, Equiv.Perm.mem_alternatingGroup],
        by simpa [hAone, hCone]⟩
    · let σ : Equiv.Perm (Fin n) := sameRankTransportPerm hAC
      have hσTransport : A.rightAct σ = C := sameRankTransportPerm_rightAct hAC
      by_cases hσAlt : σ ∈ altGroup n
      · exact ⟨σ, hσAlt, hσTransport⟩
      · have hσSign : Equiv.Perm.sign σ = -1 :=
          sign_eq_neg_one_of_not_mem_alt hσAlt
        have hApos : 0 < rank A := by
          have hAmax : rank A ≤ n := rank_le_dimension A
          omega
        by_cases hA1 : rank A = 1
        · have hComp2 : 2 ≤ A.lambdaᶜ.card := by
            have hComp : A.lambdaᶜ.card = n - rank A := by
              simpa [rank] using Finset.card_compl A.lambda
            omega
          obtain ⟨i, j, hi, hj, hij⟩ := exists_distinct_points_of_card_ge_two hComp2
          have hiNot : i ∉ A.lambda := by simpa using hi
          have hjNot : j ∉ A.lambda := by simpa using hj
          have hiA : A i = false := bool_eq_false_of_ne_true fun hTrue =>
            hiNot ((BoolSeq.mem_lambda A i).2 hTrue)
          have hjA : A j = false := bool_eq_false_of_ne_true fun hTrue =>
            hjNot ((BoolSeq.mem_lambda A j).2 hTrue)
          let τ : Equiv.Perm (Fin n) := Equiv.swap i j
          have hτFix : A.rightAct τ = A := by
            exact rightAct_swap_eq_self_of_eq (by simpa [hiA, hjA])
          have hτσAlt : τ * σ ∈ altGroup n := by
            rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
              Equiv.Perm.sign_swap hij, hσSign]
            simp
          exact ⟨τ * σ, hτσAlt, by
            calc
              A.rightAct (τ * σ) = (A.rightAct τ).rightAct σ := BoolSeq.rightAct_mul A _ _
              _ = A.rightAct σ := by rw [hτFix]
              _ = C := hσTransport⟩
        · have hSupp2 : 2 ≤ A.lambda.card := by
            simpa [rank] using (show 2 ≤ rank A by omega)
          obtain ⟨i, j, hi, hj, hij⟩ := exists_distinct_points_of_card_ge_two hSupp2
          have hiA : A i = true := (BoolSeq.mem_lambda A i).1 hi
          have hjA : A j = true := (BoolSeq.mem_lambda A j).1 hj
          let τ : Equiv.Perm (Fin n) := Equiv.swap i j
          have hτFix : A.rightAct τ = A := by
            exact rightAct_swap_eq_self_of_eq (by simpa [hiA, hjA])
          have hτσAlt : τ * σ ∈ altGroup n := by
            rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
              Equiv.Perm.sign_swap hij, hσSign]
            simp
          exact ⟨τ * σ, hτσAlt, by
            calc
              A.rightAct (τ * σ) = (A.rightAct τ).rightAct σ := BoolSeq.rightAct_mul A _ _
              _ = A.rightAct σ := by rw [hτFix]
              _ = C := hσTransport⟩

/-- A Boolean target fixed by the natural `A_n` source stabilizer is one of the
four rank-compatible values `0`, `1`, `A`, `Aᶜ` when `n ≥ 4`. -/
theorem naturalAlternating_fourTargetFixedLocus (n : Nat) (hn : 4 ≤ n) :
    FourTargetFixedLocus
      (alternatingGroup (Fin n) : Subgroup (Equiv.Perm (Fin n))) := by
  intro A B hAB
  have hAmax : rank A ≤ n := rank_le_dimension A
  by_cases hA0 : rank A = 0
  · have hAzero : A = BoolSeq.zero := eq_zero_of_rank_zero hA0
    let i0 : Fin n := ⟨0, by omega⟩
    by_cases hB0 : B i0 = true
    · exact Or.inr <| Or.inl <| by
        funext x
        calc
          B x = B i0 := le_fixed_on_complement hn
            (A := BoolSeq.zero) (B := B)
            (by simpa [hAzero] using hAB)
            (by simp [BoolSeq.zero]) (by simp [BoolSeq.zero])
          _ = true := hB0
          _ = BoolSeq.one x := by simp [BoolSeq.one]
    · exact Or.inl <| by
        have hB0f : B i0 = false := bool_eq_false_of_ne_true hB0
        funext x
        calc
          B x = B i0 := le_fixed_on_complement hn
            (A := BoolSeq.zero) (B := B)
            (by simpa [hAzero] using hAB)
            (by simp [BoolSeq.zero]) (by simp [BoolSeq.zero])
          _ = false := hB0f
          _ = BoolSeq.zero x := by simp [BoolSeq.zero]
  · by_cases hAfull : rank A = n
    · have hAone : A = BoolSeq.one := eq_one_of_rank_full hAfull
      let i0 : Fin n := ⟨0, by omega⟩
      by_cases hB0 : B i0 = true
      · exact Or.inr <| Or.inl <| by
          funext x
          calc
            B x = B i0 := le_fixed_on_mem hn
              (A := BoolSeq.one) (B := B)
              (by simpa [hAone] using hAB)
              (by simp [BoolSeq.one]) (by simp [BoolSeq.one])
            _ = true := hB0
            _ = BoolSeq.one x := by simp [BoolSeq.one]
      · exact Or.inl <| by
          have hB0f : B i0 = false := bool_eq_false_of_ne_true hB0
          funext x
          calc
            B x = B i0 := le_fixed_on_mem hn
              (A := BoolSeq.one) (B := B)
              (by simpa [hAone] using hAB)
              (by simp [BoolSeq.one]) (by simp [BoolSeq.one])
            _ = false := hB0f
            _ = BoolSeq.zero x := by simp [BoolSeq.zero]
    · have hApos : 0 < rank A := by omega
      have hAlt : rank A < n := by omega
      obtain ⟨iA, hiA⟩ := exists_point_mem_of_rank_pos hApos
      obtain ⟨jC, hjC⟩ := exists_point_not_mem_of_rank_lt_full hAlt
      by_cases hBi : B iA = true
      · by_cases hBj : B jC = true
        · exact Or.inr <| Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hn hAB hAx hiA
                _ = BoolSeq.one x := by simp [BoolSeq.one, hBi]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hn hAB hAxF hjC
                _ = BoolSeq.one x := by simp [BoolSeq.one, hBj]
        · have hBjF : B jC = false := bool_eq_false_of_ne_true hBj
          exact Or.inr <| Or.inr <| Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hn hAB hAx hiA
                _ = A x := by simp [hAx, hBi]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hn hAB hAxF hjC
                _ = A x := by simp [hAxF, hBjF]
      · by_cases hBj : B jC = true
        · have hBiF : B iA = false := bool_eq_false_of_ne_true hBi
          exact Or.inr <| Or.inr <| Or.inr <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hn hAB hAx hiA
                _ = A.complement x := by simp [BoolSeq.complement, hAx, hBiF]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hn hAB hAxF hjC
                _ = A.complement x := by simp [BoolSeq.complement, hAxF, hBj]
        · have hBiF : B iA = false := bool_eq_false_of_ne_true hBi
          have hBjF : B jC = false := bool_eq_false_of_ne_true hBj
          exact Or.inl <| by
            funext x
            by_cases hAx : A x = true
            · calc
                B x = B iA := le_fixed_on_mem hn hAB hAx hiA
                _ = BoolSeq.zero x := by simp [BoolSeq.zero, hBiF]
            · have hAxF : A x = false := bool_eq_false_of_ne_true hAx
              calc
                B x = B jC := le_fixed_on_complement hn hAB hAxF hjC
                _ = BoolSeq.zero x := by simp [BoolSeq.zero, hBjF]

/-- For `n ≥ 4`, the natural action of `A_n` has full symmetric endomorphism
closure on Boolean sources, so it is not representable. -/
theorem not_representable_natural_alternating_of_ge_four
    (n : Nat) (hn : 4 ≤ n) :
    ¬ Representable
      (alternatingGroup (Fin n) : Subgroup (Equiv.Perm (Fin n))) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    simp [i0, i1]
  have hEnd : Equiv.swap i0 i1 ∈ EndCl (altGroup n) := by
    exact mem_EndCl_of_rankTransport_fourTargetFixedLocus
      (naturalAlternating_rankTransport n hn)
      (naturalAlternating_fourTargetFixedLocus n hn)
      (Equiv.swap i0 i1)
  have hOut : Equiv.swap i0 i1 ∉ altGroup n := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hi01]
    simp
  exact outsider_EndCl_implies_not_representable hEnd hOut

end PermGroupBoolean.Q2fpf
