import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu2

/-!
# Mathieu `M_22` Witt-block reserve data

This file records the concrete 77-block orbit of the ATLAS base block
`{1, 2, 3, 10, 18, 20}` under the degree-22 standard generators and proves
the forward half of the stabilizer certificate: both generators preserve the
reserve, hence the whole generator closure `Mathieu_M22_subgroup` preserves it.

The reverse inclusion, that every ambient permutation preserving these 77
blocks lies in the generator closure, is exposed below as the exact remaining
finite certificate statement.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Local right-action image helpers -/

private theorem m22_rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : Equiv.Perm (Fin n)) A = A := by
  ext x
  simp [rightActImage]

private theorem m22_rightActImage_mul {n : Nat} (σ τ : Equiv.Perm (Fin n))
    (A : Finset (BoolSeq n)) :
    rightActImage (σ * τ) A =
      rightActImage τ (rightActImage σ A) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr
      ⟨a.rightAct σ, Finset.mem_image.mpr ⟨a, ha, rfl⟩, by
        rw [← BoolSeq.rightAct_mul]⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨a, ha, by
      rw [← BoolSeq.rightAct_mul]⟩

/-! ## The 77 Witt 6-blocks on 22 points -/

/-- The M22 orbit of `maskSeq 655879`, encoded as bit masks. -/
def M22WittOrbitMasks : List Nat :=
  [3972, 4834, 12429, 19568, 20758, 33125, 39939, 41738, 49809,
    68137, 75846, 79136, 99528, 132377, 145936, 156802, 182284,
    196788, 213824, 262748, 270387, 278952, 323648, 345093, 362768,
    395457, 427552, 462858, 526490, 546312, 551169, 566292, 594001,
    639010, 655879, 663656, 692608, 787778, 792612, 860800, 1057232,
    1065035, 1073700, 1085496, 1115666, 1136768, 1181986, 1184836,
    1286145, 1315585, 1321992, 1343622, 1574049, 1608256, 1638668,
    1982480, 2098222, 2103624, 2106945, 2140320, 2163075, 2187288,
    2200068, 2248737, 2261074, 2364560, 2378242, 2498820, 2622256,
    2638020, 2821120, 2916361, 3147797, 3196160, 3277448, 3473504,
    3682306]

/-- The 77 Witt 6-block orbit of `maskSeq 655879`. -/
def M22WittOrbit : Finset (BoolSeq 22) :=
  (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).toFinset

/-- The ATLAS base block support `{1, 2, 3, 10, 18, 20}` in 0-based form. -/
def M22WittSupport : Finset (Fin 22) :=
  ({0, 1, 2, 9, 17, 19} : Finset (Fin 22))

/-- The ATLAS base block as a Boolean sequence. -/
def M22_Witt_candidate_base : BoolSeq 22 :=
  maskSeq (n := 22) 655879

theorem M22WittOrbitMasks_length :
    M22WittOrbitMasks.length = 77 := by
  native_decide

theorem M22WittOrbit_card :
    M22WittOrbit.card = 77 := by
  native_decide

theorem M22WittSupport_card :
    M22WittSupport.card = 6 := by
  native_decide

theorem M22_Witt_candidate_base_support :
    M22_Witt_candidate_base.lambda = M22WittSupport := by
  native_decide

theorem M22_Witt_candidate_base_mem :
    M22_Witt_candidate_base ∈ M22WittOrbit := by
  native_decide

private theorem M22WittOrbit_all_blocks_weight_six_list :
    (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).all
      (fun x => decide (x.lambda.card = 6)) = true := by
  native_decide

theorem M22WittOrbit_all_blocks_weight_six :
    ∀ x : BoolSeq 22, x ∈ M22WittOrbit → x.lambda.card = 6 := by
  intro x hx
  change x ∈ (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).toFinset at hx
  have hxList : x ∈ M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M22WittOrbit_all_blocks_weight_six_list) x hxList)

/-! ## Generator verification -/

theorem M22WittOrbit_gen_standard_a_stable :
    rightActImage M22_gen_standard_a M22WittOrbit = M22WittOrbit := by
  native_decide

theorem M22WittOrbit_gen_standard_b_stable :
    rightActImage M22_gen_standard_b M22WittOrbit = M22WittOrbit := by
  native_decide

/-- The ambient setwise stabilizer of the listed Witt blocks. -/
def M22WittOrbitStabilizer : Subgroup (ConcretePerm 22) where
  carrier := {σ | rightActImage σ M22WittOrbit = M22WittOrbit}
  one_mem' := by
    exact m22_rightActImage_one M22WittOrbit
  mul_mem' := by
    intro σ τ hσ hτ
    change rightActImage (σ * τ) M22WittOrbit = M22WittOrbit
    change rightActImage σ M22WittOrbit = M22WittOrbit at hσ
    change rightActImage τ M22WittOrbit = M22WittOrbit at hτ
    rw [m22_rightActImage_mul, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change rightActImage σ⁻¹ M22WittOrbit = M22WittOrbit
    change rightActImage σ M22WittOrbit = M22WittOrbit at hσ
    have h := m22_rightActImage_mul σ σ⁻¹ M22WittOrbit
    rw [hσ] at h
    simpa [m22_rightActImage_one] using h.symm

theorem Mathieu_M22_le_M22WittOrbitStabilizer :
    Mathieu_M22_subgroup ≤ M22WittOrbitStabilizer := by
  rw [Mathieu_M22_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · exact M22WittOrbit_gen_standard_a_stable
  · exact M22WittOrbit_gen_standard_b_stable

theorem M22WittOrbit_stabilized_by_Mathieu_M22 :
    ∀ σ : ConcretePerm 22, σ ∈ Mathieu_M22_subgroup →
      rightActImage σ M22WittOrbit = M22WittOrbit := by
  intro σ hσ
  exact Mathieu_M22_le_M22WittOrbitStabilizer hσ

/-! ## Moved-reserve verification for the listed blocks -/

theorem M22_gen_standard_a_ne_one :
    M22_gen_standard_a ≠ (1 : ConcretePerm 22) := by
  native_decide

theorem M22_gen_standard_b_ne_one :
    M22_gen_standard_b ≠ (1 : ConcretePerm 22) := by
  native_decide

private theorem M22WittOrbit_moved_by_a_generator_list :
    (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).all
      (fun x =>
        decide
          (x.rightAct M22_gen_standard_a ≠ x ∨
            x.rightAct M22_gen_standard_b ≠ x)) = true := by
  native_decide

theorem M22WittOrbit_moved_by_a_generator :
    ∀ x : BoolSeq 22, x ∈ M22WittOrbit →
      x.rightAct M22_gen_standard_a ≠ x ∨
        x.rightAct M22_gen_standard_b ≠ x := by
  intro x hx
  change x ∈ (M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m)).toFinset at hx
  have hxList : x ∈ M22WittOrbitMasks.map (fun m => maskSeq (n := 22) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M22WittOrbit_moved_by_a_generator_list) x hxList)

theorem M22WittOrbit_moved_by_Mathieu_M22 :
    ∀ x : BoolSeq 22, x ∈ M22WittOrbit →
      ∃ σ : ConcretePerm 22, σ ∈ Mathieu_M22_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases M22WittOrbit_moved_by_a_generator x hx with hmove | hmove
  · exact
      ⟨M22_gen_standard_a, M22_gen_standard_a_mem,
        M22_gen_standard_a_ne_one, hmove⟩
  · exact
      ⟨M22_gen_standard_b, M22_gen_standard_b_mem,
        M22_gen_standard_b_ne_one, hmove⟩

/-- Nontriviality statement requested for the M22 Witt reserve. -/
theorem moved_by_Mathieu_M22 :
    ∀ x : BoolSeq 22, x ∈ M22WittOrbit →
      ∃ σ : ConcretePerm 22, σ ∈ Mathieu_M22_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x :=
  M22WittOrbit_moved_by_Mathieu_M22

/-! ## Exact stabilizer certificate still missing -/

/-- Exact statement needed to close the M22 reserve reduction. -/
def M22WittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : ConcretePerm 22,
    rightActImage σ M22WittOrbit = M22WittOrbit ↔
      σ ∈ Mathieu_M22_subgroup

/-- The only unproved direction after the generator certificate above. -/
def M22WittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : ConcretePerm 22,
    rightActImage σ M22WittOrbit = M22WittOrbit →
      σ ∈ Mathieu_M22_subgroup

theorem M22WittOrbit_stabilizer_exact_of_reverse
    (hrev : M22WittOrbit_stabilizer_reverse_statement) :
    M22WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact hrev σ
  · exact M22WittOrbit_stabilized_by_Mathieu_M22 σ

theorem NoNoRepresentable_Mathieu_M22_of_M22WittOrbit_stabilizer_reverse
    (hrev : M22WittOrbit_stabilizer_reverse_statement) :
    NoNoRepresentable Mathieu_M22_subgroup := by
  exact
    NoNoRepresentable_of_exact_moved_reserve
      (by decide : 0 < 22)
      Mathieu_M22_subgroup
      M22WittOrbit
      (M22WittOrbit_stabilizer_exact_of_reverse hrev)
      ⟨M22_Witt_candidate_base, M22_Witt_candidate_base_mem⟩
      M22WittOrbit_moved_by_Mathieu_M22

end PermGroupBoolean.Q2nono
