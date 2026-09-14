import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu2

/-!
# Mathieu `M_12` Witt-block reserve data

This file records the concrete 132-block orbit of `maskSeq 95` under the
degree-12 Mathieu generators and proves the cheap, reusable half of the
stabilizer certificate: all three generators preserve the reserve, hence the
whole generator closure `Mathieu_M12_subgroup` preserves it.

The reverse inclusion, that every ambient permutation preserving these 132
blocks lies in the generator closure, is exposed below as the exact remaining
finite certificate statement.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Local right-action image helpers -/

private theorem m12_rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : Equiv.Perm (Fin n)) A = A := by
  ext x
  simp [rightActImage]

private theorem m12_rightActImage_mul {n : Nat} (σ τ : Equiv.Perm (Fin n))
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

/-! ## The 132 Witt 6-blocks on 12 points -/

/-- The M12 orbit of `maskSeq 95`, encoded as bit masks. -/
def M12WittOrbitMasks : List Nat :=
  [95, 190, 237, 243, 311, 363, 380, 399, 441, 469, 474, 486, 571,
    622, 629, 669, 679, 715, 726, 760, 798, 813, 839, 857, 882,
    915, 938, 948, 972, 993, 1071, 1142, 1145, 1179, 1205, 1223,
    1244, 1258, 1309, 1338, 1358, 1363, 1381, 1430, 1443, 1452,
    1481, 1520, 1559, 1596, 1613, 1626, 1635, 1678, 1705, 1714,
    1745, 1764, 1803, 1830, 1841, 1876, 1896, 1925, 1944, 1986,
    2109, 2151, 2170, 2199, 2219, 2254, 2265, 2292, 2331, 2350,
    2381, 2390, 2417, 2460, 2469, 2482, 2499, 2536, 2575, 2614,
    2643, 2652, 2665, 2714, 2732, 2737, 2757, 2786, 2837, 2851,
    2872, 2890, 2916, 2950, 2953, 3024, 3102, 3123, 3147, 3157,
    3180, 3213, 3238, 3256, 3282, 3297, 3335, 3369, 3380, 3416,
    3426, 3466, 3473, 3524, 3609, 3621, 3626, 3654, 3696, 3715,
    3732, 3784, 3852, 3858, 3905, 4000]

/-- The 132 Witt 6-block orbit of `maskSeq 95`. -/
def M12WittOrbit : Finset (BoolSeq 12) :=
  (M12WittOrbitMasks.map (fun m => maskSeq (n := 12) m)).toFinset

/-- The support of the base mask `95`. -/
def M12WittSupport : Finset (Fin 12) :=
  ({0, 1, 2, 3, 4, 6} : Finset (Fin 12))

theorem M12WittOrbitMasks_length :
    M12WittOrbitMasks.length = 132 := by
  native_decide

theorem M12WittOrbit_card :
    M12WittOrbit.card = 132 := by
  native_decide

theorem M12WittSupport_card :
    M12WittSupport.card = 6 := by
  native_decide

theorem M12_Witt_candidate_base_support :
    M12_Witt_candidate_base.lambda = M12WittSupport := by
  native_decide

theorem M12_Witt_candidate_base_mem :
    M12_Witt_candidate_base ∈ M12WittOrbit := by
  native_decide

theorem M12WittOrbit_all_blocks_weight_six :
    ∀ x : BoolSeq 12, x ∈ M12WittOrbit → x.lambda.card = 6 := by
  native_decide

/-- Finite check that the listed blocks form the small Witt `S(5,6,12)` design. -/
theorem M12WittOrbit_unique_block_through_five (T : Finset (Fin 12)) :
    T.card = 5 →
      (M12WittOrbit.filter (fun x => T ⊆ x.lambda)).card = 1 := by
  native_decide +revert

/-! ## Generator verification -/

theorem M12WittOrbit_gen_cycle_stable :
    rightActImage M12_gen_cycle M12WittOrbit = M12WittOrbit := by
  native_decide

theorem M12WittOrbit_gen_fourcycles_stable :
    rightActImage M12_gen_fourcycles M12WittOrbit = M12WittOrbit := by
  native_decide

theorem M12WittOrbit_gen_involution_stable :
    rightActImage M12_gen_involution M12WittOrbit = M12WittOrbit := by
  native_decide

/-- The ambient setwise stabilizer of the listed Witt blocks. -/
def M12WittOrbitStabilizer : Subgroup S12Perm where
  carrier := {σ | rightActImage σ M12WittOrbit = M12WittOrbit}
  one_mem' := by
    exact m12_rightActImage_one M12WittOrbit
  mul_mem' := by
    intro σ τ hσ hτ
    change rightActImage (σ * τ) M12WittOrbit = M12WittOrbit
    change rightActImage σ M12WittOrbit = M12WittOrbit at hσ
    change rightActImage τ M12WittOrbit = M12WittOrbit at hτ
    rw [m12_rightActImage_mul, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change rightActImage σ⁻¹ M12WittOrbit = M12WittOrbit
    change rightActImage σ M12WittOrbit = M12WittOrbit at hσ
    have h := m12_rightActImage_mul σ σ⁻¹ M12WittOrbit
    rw [hσ] at h
    simpa [m12_rightActImage_one] using h.symm

theorem Mathieu_M12_le_M12WittOrbitStabilizer :
    Mathieu_M12_subgroup ≤ M12WittOrbitStabilizer := by
  rw [Mathieu_M12_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | hσ
  · exact M12WittOrbit_gen_cycle_stable
  · rcases hσ with rfl | rfl
    · exact M12WittOrbit_gen_fourcycles_stable
    · exact M12WittOrbit_gen_involution_stable

theorem M12WittOrbit_stabilized_by_Mathieu_M12 :
    ∀ σ : S12Perm, σ ∈ Mathieu_M12_subgroup →
      rightActImage σ M12WittOrbit = M12WittOrbit := by
  intro σ hσ
  exact Mathieu_M12_le_M12WittOrbitStabilizer hσ

/-! ## Moved-reserve verification for the listed blocks -/

theorem M12_gen_cycle_ne_one :
    M12_gen_cycle ≠ (1 : S12Perm) := by
  native_decide

theorem M12_gen_fourcycles_ne_one :
    M12_gen_fourcycles ≠ (1 : S12Perm) := by
  native_decide

theorem M12_gen_involution_ne_one :
    M12_gen_involution ≠ (1 : S12Perm) := by
  native_decide

theorem M12WittOrbit_moved_by_a_generator :
    ∀ x : BoolSeq 12, x ∈ M12WittOrbit →
      x.rightAct M12_gen_cycle ≠ x ∨
        x.rightAct M12_gen_fourcycles ≠ x ∨
          x.rightAct M12_gen_involution ≠ x := by
  native_decide

theorem M12WittOrbit_moved_by_Mathieu_M12 :
    ∀ x : BoolSeq 12, x ∈ M12WittOrbit →
      ∃ σ : S12Perm, σ ∈ Mathieu_M12_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases M12WittOrbit_moved_by_a_generator x hx with hmove | hmove
  · exact ⟨M12_gen_cycle, M12_gen_cycle_mem, M12_gen_cycle_ne_one, hmove⟩
  · rcases hmove with hmove | hmove
    · exact
        ⟨M12_gen_fourcycles, M12_gen_fourcycles_mem,
          M12_gen_fourcycles_ne_one, hmove⟩
    · exact
        ⟨M12_gen_involution, M12_gen_involution_mem,
          M12_gen_involution_ne_one, hmove⟩

/-! ## Exact stabilizer certificate still missing -/

/-- Exact statement needed to close the round-37b M12 reserve reduction. -/
def M12WittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : S12Perm,
    rightActImage σ M12WittOrbit = M12WittOrbit ↔
      σ ∈ Mathieu_M12_subgroup

/-- The only unproved direction after the generator certificate above. -/
def M12WittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : S12Perm,
    rightActImage σ M12WittOrbit = M12WittOrbit →
      σ ∈ Mathieu_M12_subgroup

theorem M12WittOrbit_stabilizer_exact_of_reverse
    (hrev : M12WittOrbit_stabilizer_reverse_statement) :
    M12WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact hrev σ
  · exact M12WittOrbit_stabilized_by_Mathieu_M12 σ

theorem NoNoRepresentable_Mathieu_M12_of_M12WittOrbit_stabilizer_reverse
    (hrev : M12WittOrbit_stabilizer_reverse_statement) :
    NoNoRepresentable Mathieu_M12_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M12_of_exact_moved_reserve
      M12WittOrbit
      (M12WittOrbit_stabilizer_exact_of_reverse hrev)
      ⟨M12_Witt_candidate_base, M12_Witt_candidate_base_mem⟩
      M12WittOrbit_moved_by_Mathieu_M12

end PermGroupBoolean.Q2nono
