import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu2

/-!
# Mathieu `M_23` Witt-block reserve data

This file records the concrete 253-block orbit of `maskSeq 3189` under the
degree-23 standard Mathieu generators and proves the forward half of the
stabilizer certificate: both generators preserve the reserve, hence the whole
generator closure `Mathieu_M23_subgroup` preserves it.

The reverse inclusion, that every ambient permutation preserving these 253
blocks lies in the generator closure, is exposed below as the exact remaining
finite certificate statement.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Local right-action image helpers -/

private theorem m23_rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : Equiv.Perm (Fin n)) A = A := by
  ext x
  simp [rightActImage]

private theorem m23_rightActImage_mul {n : Nat} (σ τ : Equiv.Perm (Fin n))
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

/-! ## The 253 Witt 7-blocks on 23 points -/

/-- The M23 orbit of `maskSeq 3189`, encoded as bit masks. -/
def M23WittOrbitMasks : List Nat :=
  [3189, 6378, 9547, 12756, 19094, 24073, 25512, 33203,
    38188, 43149, 48146, 51024, 66406, 76376, 83333, 86298,
    96292, 102048, 111361, 116803, 132812, 135763, 147503, 152752,
    157969, 166666, 172596, 192584, 204096, 205025, 222722, 230425,
    233606, 265624, 268551, 271526, 274489, 287301, 295006, 300225,
    305504, 315938, 328331, 333332, 345192, 385168, 395041, 408192,
    410050, 445444, 460850, 467212, 531248, 534161, 537102, 543052,
    548978, 557673, 574602, 577557, 590012, 594979, 600450, 611008,
    631876, 656662, 659849, 666664, 690384, 723461, 770336, 790082,
    805025, 816384, 820100, 852305, 890888, 921700, 934424, 958467,
    1051585, 1062496, 1068322, 1074204, 1077379, 1082887, 1086104, 1097956,
    1115346, 1118285, 1131057, 1149204, 1155114, 1180024, 1189958, 1200900,
    1218593, 1222016, 1263752, 1313324, 1319698, 1333328, 1360137, 1380768,
    1387521, 1441941, 1446922, 1540672, 1574939, 1580164, 1581349, 1610050,
    1632768, 1640200, 1704610, 1721409, 1781776, 1843400, 1868848, 1916934,
    2097949, 2103170, 2107939, 2117985, 2124992, 2136644, 2148408, 2154758,
    2165774, 2168977, 2172208, 2195912, 2230692, 2236570, 2241541, 2262114,
    2278017, 2298408, 2310228, 2360048, 2376723, 2379916, 2401800, 2437186,
    2444032, 2457637, 2492489, 2527504, 2621639, 2626648, 2639396, 2657537,
    2666656, 2711561, 2720274, 2761536, 2775042, 2883882, 2893844, 3081344,
    3146921, 3149878, 3160328, 3162698, 3186769, 3220100, 3265536, 3280400,
    3342595, 3409220, 3442818, 3563552, 3686800, 3737696, 3833868, 3936769,
    4195898, 4199077, 4206340, 4210905, 4215878, 4235970, 4249984, 4252705,
    4262185, 4268055, 4273288, 4296816, 4309516, 4328579, 4331548, 4337954,
    4344416, 4358469, 4391824, 4461384, 4473140, 4483082, 4491793, 4524228,
    4556034, 4596816, 4620456, 4673537, 4720096, 4732993, 4735747, 4753446,
    4759832, 4803600, 4874372, 4888064, 4915274, 4981773, 4984978, 5055008,
    5243278, 5248273, 5253296, 5278792, 5315074, 5333312, 5382665, 5423122,
    5440548, 5505123, 5523072, 5550084, 5767764, 5787688, 5865601, 6162688,
    6293842, 6299756, 6320656, 6325396, 6328331, 6358593, 6373538, 6440200,
    6531072, 6560800, 6562177, 6685190, 6818440, 6885636, 6946865, 7127104,
    7358469, 7373600, 7475392, 7667736, 7873538]

/-- The 253 Witt 7-block orbit of `maskSeq 3189`. -/
def M23WittOrbit : Finset (BoolSeq 23) :=
  (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).toFinset

/-- The base Witt heptad support of `maskSeq 3189`. -/
def M23WittSupport : Finset (Fin 23) :=
  ({0, 2, 4, 5, 6, 10, 11} : Finset (Fin 23))

/-- The base Witt heptad as a Boolean sequence. -/
def M23_Witt_candidate_base : BoolSeq 23 :=
  maskSeq (n := 23) 3189

theorem M23WittOrbitMasks_length :
    M23WittOrbitMasks.length = 253 := by
  native_decide

theorem M23WittOrbit_card :
    M23WittOrbit.card = 253 := by
  native_decide

theorem M23WittSupport_card :
    M23WittSupport.card = 7 := by
  native_decide

theorem M23_Witt_candidate_base_support :
    M23_Witt_candidate_base.lambda = M23WittSupport := by
  native_decide

theorem M23_Witt_candidate_base_mem :
    M23_Witt_candidate_base ∈ M23WittOrbit := by
  native_decide

private theorem M23WittOrbit_all_blocks_weight_seven_list :
    (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).all
      (fun x => decide (x.lambda.card = 7)) = true := by
  native_decide

theorem M23WittOrbit_all_blocks_weight_seven :
    ∀ x : BoolSeq 23, x ∈ M23WittOrbit → x.lambda.card = 7 := by
  intro x hx
  change x ∈ (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).toFinset at hx
  have hxList : x ∈ M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M23WittOrbit_all_blocks_weight_seven_list) x hxList)

/-! ## Generator verification -/

theorem M23WittOrbit_gen_cycle_stable :
    rightActImage M23_gen_cycle M23WittOrbit = M23WittOrbit := by
  native_decide

theorem M23WittOrbit_gen_fivecycles_stable :
    rightActImage M23_gen_fivecycles M23WittOrbit = M23WittOrbit := by
  native_decide

/-- The ambient setwise stabilizer of the listed Witt blocks. -/
def M23WittOrbitStabilizer : Subgroup (ConcretePerm 23) where
  carrier := {σ | rightActImage σ M23WittOrbit = M23WittOrbit}
  one_mem' := by
    exact m23_rightActImage_one M23WittOrbit
  mul_mem' := by
    intro σ τ hσ hτ
    change rightActImage (σ * τ) M23WittOrbit = M23WittOrbit
    change rightActImage σ M23WittOrbit = M23WittOrbit at hσ
    change rightActImage τ M23WittOrbit = M23WittOrbit at hτ
    rw [m23_rightActImage_mul, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change rightActImage σ⁻¹ M23WittOrbit = M23WittOrbit
    change rightActImage σ M23WittOrbit = M23WittOrbit at hσ
    have h := m23_rightActImage_mul σ σ⁻¹ M23WittOrbit
    rw [hσ] at h
    simpa [m23_rightActImage_one] using h.symm

theorem Mathieu_M23_le_M23WittOrbitStabilizer :
    Mathieu_M23_subgroup ≤ M23WittOrbitStabilizer := by
  rw [Mathieu_M23_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · exact M23WittOrbit_gen_cycle_stable
  · exact M23WittOrbit_gen_fivecycles_stable

theorem M23WittOrbit_stabilized_by_Mathieu_M23 :
    ∀ σ : ConcretePerm 23, σ ∈ Mathieu_M23_subgroup →
      rightActImage σ M23WittOrbit = M23WittOrbit := by
  intro σ hσ
  exact Mathieu_M23_le_M23WittOrbitStabilizer hσ

/-! ## Moved-reserve verification for the listed blocks -/

theorem M23_gen_cycle_ne_one :
    M23_gen_cycle ≠ (1 : ConcretePerm 23) := by
  native_decide

theorem M23_gen_fivecycles_ne_one :
    M23_gen_fivecycles ≠ (1 : ConcretePerm 23) := by
  native_decide

private theorem M23WittOrbit_moved_by_a_generator_list :
    (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).all
      (fun x =>
        decide
          (x.rightAct M23_gen_cycle ≠ x ∨
            x.rightAct M23_gen_fivecycles ≠ x)) = true := by
  native_decide

theorem M23WittOrbit_moved_by_a_generator :
    ∀ x : BoolSeq 23, x ∈ M23WittOrbit →
      x.rightAct M23_gen_cycle ≠ x ∨
        x.rightAct M23_gen_fivecycles ≠ x := by
  intro x hx
  change x ∈ (M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m)).toFinset at hx
  have hxList : x ∈ M23WittOrbitMasks.map (fun m => maskSeq (n := 23) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M23WittOrbit_moved_by_a_generator_list) x hxList)

theorem M23WittOrbit_moved_by_Mathieu_M23 :
    ∀ x : BoolSeq 23, x ∈ M23WittOrbit →
      ∃ σ : ConcretePerm 23, σ ∈ Mathieu_M23_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases M23WittOrbit_moved_by_a_generator x hx with hmove | hmove
  · exact
      ⟨M23_gen_cycle, M23_gen_cycle_mem,
        M23_gen_cycle_ne_one, hmove⟩
  · exact
      ⟨M23_gen_fivecycles, M23_gen_fivecycles_mem,
        M23_gen_fivecycles_ne_one, hmove⟩

/-- Nontriviality statement requested for the M23 Witt reserve. -/
theorem moved_by_Mathieu_M23 :
    ∀ x : BoolSeq 23, x ∈ M23WittOrbit →
      ∃ σ : ConcretePerm 23, σ ∈ Mathieu_M23_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x :=
  M23WittOrbit_moved_by_Mathieu_M23

/-! ## Exact stabilizer certificate still missing -/

/-- Exact statement needed to close the M23 reserve reduction. -/
def M23WittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : ConcretePerm 23,
    rightActImage σ M23WittOrbit = M23WittOrbit ↔
      σ ∈ Mathieu_M23_subgroup

/-- The only unproved direction after the generator certificate above. -/
def M23WittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : ConcretePerm 23,
    rightActImage σ M23WittOrbit = M23WittOrbit →
      σ ∈ Mathieu_M23_subgroup

theorem M23WittOrbit_stabilizer_exact_of_reverse
    (hrev : M23WittOrbit_stabilizer_reverse_statement) :
    M23WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact hrev σ
  · exact M23WittOrbit_stabilized_by_Mathieu_M23 σ

theorem NoNoRepresentable_Mathieu_M23_of_M23WittOrbit_stabilizer_reverse
    (hrev : M23WittOrbit_stabilizer_reverse_statement) :
    NoNoRepresentable Mathieu_M23_subgroup := by
  exact
    NoNoRepresentable_of_exact_moved_reserve
      (by decide : 0 < 23)
      Mathieu_M23_subgroup
      M23WittOrbit
      (M23WittOrbit_stabilizer_exact_of_reverse hrev)
      ⟨M23_Witt_candidate_base, M23_Witt_candidate_base_mem⟩
      M23WittOrbit_moved_by_Mathieu_M23

end PermGroupBoolean.Q2nono
