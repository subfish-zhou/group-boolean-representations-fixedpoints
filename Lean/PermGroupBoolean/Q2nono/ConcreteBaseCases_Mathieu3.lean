import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu2

/-!
# Mathieu `M_11` Witt-block reserve data

This file records the concrete 66-block orbit of `maskSeq 527` under the
degree-11 Mathieu generators and proves the cheap, reusable half of the
stabilizer certificate: both generators preserve the reserve, hence the whole
generator closure `Mathieu_M11_subgroup` preserves it.

The reverse inclusion, that every ambient permutation preserving these 66
blocks lies in the generator closure, is exposed below as the exact remaining
finite certificate statement.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Generic right-action image helpers -/

theorem rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : Equiv.Perm (Fin n)) A = A := by
  ext x
  simp [rightActImage]

theorem rightActImage_mul {n : Nat} (σ τ : Equiv.Perm (Fin n))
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

/-! ## The 66 Witt 5-blocks on 11 points -/

/-- The M11 orbit of `maskSeq 527`, encoded as bit masks. -/
def M11WittOrbitMasks : List Nat :=
  [61, 103, 122, 151, 171, 206, 217, 244, 283, 302, 333, 342, 369,
    412, 421, 434, 451, 488, 527, 566, 595, 604, 617, 666, 684, 689,
    709, 738, 789, 803, 824, 842, 868, 902, 905, 976, 1054, 1075,
    1099, 1109, 1132, 1165, 1190, 1208, 1234, 1249, 1287, 1321,
    1332, 1368, 1378, 1418, 1425, 1476, 1561, 1573, 1578, 1606,
    1648, 1667, 1684, 1736, 1804, 1810, 1857, 1952]

/-- The 66 Witt 5-block orbit of `maskSeq 527`. -/
def M11WittOrbit : Finset (BoolSeq 11) :=
  (M11WittOrbitMasks.map (fun m => maskSeq (n := 11) m)).toFinset

/-- The support of the base mask `527`. -/
def M11WittSupport : Finset (Fin 11) :=
  ({0, 1, 2, 3, 9} : Finset (Fin 11))

theorem M11WittOrbitMasks_length :
    M11WittOrbitMasks.length = 66 := by
  native_decide

theorem M11WittOrbit_card :
    M11WittOrbit.card = 66 := by
  native_decide

theorem M11WittSupport_card :
    M11WittSupport.card = 5 := by
  native_decide

theorem M11_Witt_candidate_base_support :
    M11_Witt_candidate_base.lambda = M11WittSupport := by
  native_decide

theorem M11_Witt_candidate_base_mem :
    M11_Witt_candidate_base ∈ M11WittOrbit := by
  native_decide

theorem M11WittOrbit_all_blocks_weight_five :
    ∀ x : BoolSeq 11, x ∈ M11WittOrbit → x.lambda.card = 5 := by
  native_decide

/-- Finite check that the listed blocks form the small Witt `S(4,5,11)` design. -/
theorem M11WittOrbit_unique_block_through_four (T : Finset (Fin 11)) :
    T.card = 4 →
      (M11WittOrbit.filter (fun x => T ⊆ x.lambda)).card = 1 := by
  native_decide +revert

/-! ## Generator verification -/

theorem M11WittOrbit_gen_cycle_stable :
    rightActImage M11_gen_cycle M11WittOrbit = M11WittOrbit := by
  native_decide

theorem M11WittOrbit_gen_fourcycles_stable :
    rightActImage M11_gen_fourcycles M11WittOrbit = M11WittOrbit := by
  native_decide

/-- The ambient setwise stabilizer of the listed Witt blocks. -/
def M11WittOrbitStabilizer : Subgroup S11Perm where
  carrier := {σ | rightActImage σ M11WittOrbit = M11WittOrbit}
  one_mem' := by
    exact rightActImage_one M11WittOrbit
  mul_mem' := by
    intro σ τ hσ hτ
    change rightActImage (σ * τ) M11WittOrbit = M11WittOrbit
    change rightActImage σ M11WittOrbit = M11WittOrbit at hσ
    change rightActImage τ M11WittOrbit = M11WittOrbit at hτ
    rw [rightActImage_mul, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change rightActImage σ⁻¹ M11WittOrbit = M11WittOrbit
    change rightActImage σ M11WittOrbit = M11WittOrbit at hσ
    have h := rightActImage_mul σ σ⁻¹ M11WittOrbit
    rw [hσ] at h
    simpa [rightActImage_one] using h.symm

theorem Mathieu_M11_le_M11WittOrbitStabilizer :
    Mathieu_M11_subgroup ≤ M11WittOrbitStabilizer := by
  rw [Mathieu_M11_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · exact M11WittOrbit_gen_cycle_stable
  · exact M11WittOrbit_gen_fourcycles_stable

theorem M11WittOrbit_stabilized_by_Mathieu_M11 :
    ∀ σ : S11Perm, σ ∈ Mathieu_M11_subgroup →
      rightActImage σ M11WittOrbit = M11WittOrbit := by
  intro σ hσ
  exact Mathieu_M11_le_M11WittOrbitStabilizer hσ

/-! ## Moved-reserve verification for the listed blocks -/

theorem M11_gen_cycle_ne_one :
    M11_gen_cycle ≠ (1 : S11Perm) := by
  native_decide

theorem M11_gen_fourcycles_ne_one :
    M11_gen_fourcycles ≠ (1 : S11Perm) := by
  native_decide

theorem M11WittOrbit_moved_by_a_generator :
    ∀ x : BoolSeq 11, x ∈ M11WittOrbit →
      x.rightAct M11_gen_cycle ≠ x ∨
        x.rightAct M11_gen_fourcycles ≠ x := by
  native_decide

theorem M11WittOrbit_moved_by_Mathieu_M11 :
    ∀ x : BoolSeq 11, x ∈ M11WittOrbit →
      ∃ σ : S11Perm, σ ∈ Mathieu_M11_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases M11WittOrbit_moved_by_a_generator x hx with hmove | hmove
  · exact ⟨M11_gen_cycle, M11_gen_cycle_mem, M11_gen_cycle_ne_one, hmove⟩
  · exact
      ⟨M11_gen_fourcycles, M11_gen_fourcycles_mem,
        M11_gen_fourcycles_ne_one, hmove⟩

/-! ## Exact stabilizer certificate still missing -/

/-- Exact statement needed to close the round-37b M11 reserve reduction. -/
def M11WittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : S11Perm,
    rightActImage σ M11WittOrbit = M11WittOrbit ↔
      σ ∈ Mathieu_M11_subgroup

/-- The only unproved direction after the generator certificate above. -/
def M11WittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : S11Perm,
    rightActImage σ M11WittOrbit = M11WittOrbit →
      σ ∈ Mathieu_M11_subgroup

end PermGroupBoolean.Q2nono
