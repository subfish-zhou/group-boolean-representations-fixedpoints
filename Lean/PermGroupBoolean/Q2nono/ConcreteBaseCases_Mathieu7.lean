import PermGroupBoolean.Q2nono.ConcreteBaseCases_Mathieu2

/-!
# Mathieu `M_24` Witt-block reserve data

This file records the concrete 759-block orbit of `maskSeq 5279` under the
degree-24 standard Mathieu generators and proves the forward half of the
stabilizer certificate: all three generators preserve the reserve, hence the
whole generator closure `Mathieu_M24_subgroup` preserves it.

The reverse inclusion, that every ambient permutation preserving these 759
blocks lies in the generator closure, is exposed below as the exact remaining
finite certificate statement.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Local right-action image helpers -/

private theorem m24_rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : Equiv.Perm (Fin n)) A = A := by
  ext x
  simp [rightActImage]

private theorem m24_rightActImage_mul {n : Nat} (σ τ : Equiv.Perm (Fin n))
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

/-! ## The 759 Witt 8-blocks on 24 points -/

/-- The M24 orbit of `maskSeq 5279`, encoded as bit masks. -/
def M24WittOrbitMasks : List Nat :=
  [5279, 10558, 15777, 18147, 21116, 31554, 36294, 39257,
    42232, 45159, 52005, 57883, 63108, 69395, 72588, 75309,
    78514, 84464, 90318, 95313, 99029, 104010, 115766, 118953,
    126216, 133817, 138790, 140167, 145176, 150618, 153797, 157028,
    168928, 175681, 180636, 185603, 190626, 198058, 201013, 208020,
    210955, 213833, 231532, 237906, 252432, 262637, 267634, 272595,
    277580, 280334, 283537, 290352, 298027, 301236, 304405, 307594,
    314056, 334433, 337856, 346141, 351362, 352547, 361272, 371206,
    381252, 396116, 402026, 416040, 418953, 421910, 427666, 430605,
    442481, 459847, 463064, 475812, 493953, 504864, 525274, 530245,
    535268, 542009, 545190, 551943, 555160, 560668, 563843, 567074,
    580704, 582081, 593097, 596054, 602472, 608810, 615188, 622863,
    628112, 632881, 657763, 663645, 668866, 675712, 684577, 689317,
    692282, 702724, 705094, 722544, 737427, 742412, 762504, 786999,
    792232, 797449, 804052, 806987, 832080, 837906, 843820, 855332,
    861210, 864389, 884962, 902657, 919694, 924689, 926128, 951624,
    987906, 1009728, 1050548, 1053483, 1060490, 1063445, 1065303, 1070536,
    1075305, 1084018, 1090380, 1100945, 1103886, 1110320, 1116327, 1121336,
    1122713, 1127686, 1134148, 1148257, 1161408, 1164162, 1182989, 1186194,
    1188915, 1192108, 1204944, 1212619, 1217620, 1230376, 1245726, 1250945,
    1256224, 1265762, 1302533, 1312345, 1315526, 1327290, 1332261, 1337732,
    1351424, 1352353, 1369154, 1378634, 1384564, 1405448, 1410188, 1413139,
    1445088, 1454401, 1460739, 1474854, 1484824, 1525008, 1573998, 1577201,
    1584464, 1589901, 1594898, 1608104, 1613974, 1618953, 1647171, 1661185,
    1664160, 1675812, 1687640, 1710664, 1722420, 1728778, 1737489, 1769924,
    1805314, 1836419, 1839388, 1849378, 1852256, 1869893, 1903248, 1975812,
    2019456, 2031657, 2101096, 2106966, 2110153, 2115979, 2120980, 2121909,
    2126890, 2130606, 2135601, 2141072, 2147405, 2150610, 2162811, 2168036,
    2173253, 2180760, 2183687, 2201890, 2204803, 2207772, 2220640, 2229713,
    2232654, 2242672, 2245426, 2255372, 2263063, 2268296, 2269481, 2296514,
    2313249, 2322816, 2328324, 2363013, 2365978, 2372388, 2377830, 2384216,
    2392899, 2409888, 2422785, 2425238, 2430217, 2435240, 2460752, 2491452,
    2494627, 2501890, 2512448, 2531524, 2564625, 2605066, 2624690, 2627629,
    2631052, 2634003, 2640465, 2654580, 2664522, 2675464, 2687905, 2702848,
    2704706, 2738308, 2754059, 2757268, 2769128, 2810896, 2820376, 2826278,
    2854977, 2890176, 2892897, 2908802, 2916505, 2921478, 2949708, 2969648,
    3031301, 3050016, 3147996, 3152963, 3154402, 3168928, 3172097, 3179802,
    3182981, 3189796, 3216208, 3227948, 3237906, 3246601, 3277413, 3294342,
    3297305, 3322370, 3328320, 3351624, 3375280, 3410225, 3416079, 3421328,
    3444840, 3457556, 3474978, 3489985, 3539848, 3610628, 3672838, 3678776,
    3698756, 3704512, 3719203, 3736597, 3739786, 3806496, 3811457, 3951624,
    4038912, 4063314, 4196943, 4202192, 4203377, 4213932, 4216883, 4220306,
    4223245, 4229001, 4231958, 4241960, 4243818, 4253780, 4261212, 4264387,
    4271202, 4282144, 4287105, 4294810, 4299781, 4301220, 4325622, 4330601,
    4336072, 4343317, 4346506, 4361520, 4367374, 4370577, 4403780, 4409606,
    4415544, 4424227, 4441280, 4459426, 4465308, 4470275, 4476225, 4485344,
    4490852, 4505735, 4510744, 4523185, 4526126, 4536592, 4538962, 4563017,
    4587803, 4593028, 4597797, 4626498, 4645632, 4656648, 4721045, 4726026,
    4726955, 4731956, 4744776, 4752467, 4755660, 4768432, 4785798, 4788761,
    4800613, 4819776, 4845570, 4850476, 4860434, 4870480, 4900873, 4921504,
    4924673, 4982904, 4989254, 5003780, 5017889, 5024896, 5063048, 5112513,
    5129250, 5210132, 5249380, 5252293, 5255258, 5262104, 5268006, 5275709,
    5280930, 5286147, 5296705, 5309160, 5325835, 5329044, 5350928, 5375810,
    5390753, 5405696, 5409412, 5441617, 5476616, 5508118, 5511305, 5514536,
    5538256, 5571333, 5621792, 5640752, 5652556, 5709954, 5770785, 5780352,
    5785794, 5817604, 5833010, 5842956, 5899416, 5902343, 5939296, 6053905,
    6062602, 6100032, 6292775, 6295992, 6302745, 6305926, 6308804, 6326497,
    6337856, 6344194, 6359604, 6365962, 6379592, 6406417, 6429441, 6432416,
    6447171, 6455896, 6475812, 6488205, 6493202, 6554826, 6557781, 6570537,
    6588684, 6594610, 6644740, 6656640, 6703248, 6750560, 6820450, 6832158,
    6837377, 6842656, 6857221, 6889680, 6915112, 6949956, 6979970, 7079696,
    7145475, 7221256, 7340691, 7345676, 7357552, 7397512, 7409024, 7417889,
    7438406, 7473194, 7479572, 7612992, 7622914, 7767041, 7864649, 7903248,
    8077824, 8126628, 8391797, 8394986, 8398155, 8401364, 8407702, 8412681,
    8414120, 8421811, 8426796, 8431757, 8436754, 8439632, 8455014, 8464984,
    8471941, 8474906, 8484900, 8490656, 8499969, 8505411, 8521420, 8524371,
    8536111, 8541360, 8546577, 8555274, 8561204, 8581192, 8592704, 8593633,
    8611330, 8619033, 8622214, 8654232, 8657159, 8660134, 8663097, 8675909,
    8683614, 8688833, 8694112, 8704546, 8716939, 8721940, 8733800, 8773776,
    8783649, 8796800, 8798658, 8834052, 8849458, 8855820, 8919856, 8922769,
    8925710, 8931660, 8937586, 8946281, 8963210, 8966165, 8978620, 8983587,
    8989058, 8999616, 9020484, 9045270, 9048457, 9055272, 9078992, 9112069,
    9158944, 9178690, 9193633, 9204992, 9208708, 9240913, 9279496, 9310308,
    9323032, 9347075, 9440193, 9451104, 9456930, 9462812, 9465987, 9471495,
    9474712, 9486564, 9503954, 9506893, 9519665, 9537812, 9543722, 9568632,
    9578566, 9589508, 9607201, 9610624, 9652360, 9701932, 9708306, 9721936,
    9748745, 9769376, 9776129, 9830549, 9835530, 9929280, 9963547, 9968772,
    9969957, 9998658, 10021376, 10028808, 10093218, 10110017, 10170384, 10232008,
    10257456, 10305542, 10486557, 10491778, 10496547, 10506593, 10513600, 10525252,
    10537016, 10543366, 10554382, 10557585, 10560816, 10584520, 10619300, 10625178,
    10630149, 10650722, 10666625, 10687016, 10698836, 10748656, 10765331, 10768524,
    10790408, 10825794, 10832640, 10846245, 10881097, 10916112, 11010247, 11015256,
    11028004, 11046145, 11055264, 11100169, 11108882, 11150144, 11163650, 11272490,
    11282452, 11469952, 11535529, 11538486, 11548936, 11551306, 11575377, 11608708,
    11654144, 11669008, 11731203, 11797828, 11831426, 11952160, 12075408, 12126304,
    12222476, 12325377, 12584506, 12587685, 12594948, 12599513, 12604486, 12624578,
    12638592, 12641313, 12650793, 12656663, 12661896, 12685424, 12698124, 12717187,
    12720156, 12726562, 12733024, 12747077, 12780432, 12849992, 12861748, 12871690,
    12880401, 12912836, 12944642, 12985424, 13009064, 13062145, 13108704, 13121601,
    13124355, 13142054, 13148440, 13192208, 13262980, 13276672, 13303882, 13370381,
    13373586, 13443616, 13631886, 13636881, 13641904, 13667400, 13703682, 13721920,
    13771273, 13811730, 13829156, 13893731, 13911680, 13938692, 14156372, 14176296,
    14254209, 14551296, 14682450, 14688364, 14709264, 14714004, 14716939, 14747201,
    14762146, 14828808, 14919680, 14949408, 14950785, 15073798, 15207048, 15274244,
    15335473, 15515712, 15747077, 15762208, 15864000, 16056344, 16262146]

/-- The 759 Witt 8-block orbit of `maskSeq 5279`. -/
def M24WittOrbit : Finset (BoolSeq 24) :=
  (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).toFinset

/-- The base Witt octad support of `maskSeq 5279`. -/
def M24WittSupport : Finset (Fin 24) :=
  ({0, 1, 2, 3, 4, 7, 10, 12} : Finset (Fin 24))

/-- The base Witt octad as a Boolean sequence. -/
def M24_Witt_candidate_base : BoolSeq 24 :=
  maskSeq (n := 24) 5279

theorem M24WittOrbitMasks_length :
    M24WittOrbitMasks.length = 759 := by
  native_decide

theorem M24WittOrbit_card :
    M24WittOrbit.card = 759 := by
  native_decide

theorem M24WittSupport_card :
    M24WittSupport.card = 8 := by
  native_decide

theorem M24_Witt_candidate_base_support :
    M24_Witt_candidate_base.lambda = M24WittSupport := by
  native_decide

theorem M24_Witt_candidate_base_mem :
    M24_Witt_candidate_base ∈ M24WittOrbit := by
  native_decide

private theorem M24WittOrbit_all_blocks_weight_eight_list :
    (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).all
      (fun x => decide (x.lambda.card = 8)) = true := by
  native_decide

theorem M24WittOrbit_all_blocks_weight_eight :
    ∀ x : BoolSeq 24, x ∈ M24WittOrbit → x.lambda.card = 8 := by
  intro x hx
  change x ∈ (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).toFinset at hx
  have hxList : x ∈ M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M24WittOrbit_all_blocks_weight_eight_list) x hxList)

/-! ## Generator verification -/

theorem M24WittOrbit_gen_cycle_stable :
    rightActImage M24_gen_cycle M24WittOrbit = M24WittOrbit := by
  native_decide

theorem M24WittOrbit_gen_fivecycles_stable :
    rightActImage M24_gen_fivecycles M24WittOrbit = M24WittOrbit := by
  native_decide

theorem M24WittOrbit_gen_involution_stable :
    rightActImage M24_gen_involution M24WittOrbit = M24WittOrbit := by
  native_decide

/-- The ambient setwise stabilizer of the listed Witt blocks. -/
def M24WittOrbitStabilizer : Subgroup (ConcretePerm 24) where
  carrier := {σ | rightActImage σ M24WittOrbit = M24WittOrbit}
  one_mem' := by
    exact m24_rightActImage_one M24WittOrbit
  mul_mem' := by
    intro σ τ hσ hτ
    change rightActImage (σ * τ) M24WittOrbit = M24WittOrbit
    change rightActImage σ M24WittOrbit = M24WittOrbit at hσ
    change rightActImage τ M24WittOrbit = M24WittOrbit at hτ
    rw [m24_rightActImage_mul, hσ, hτ]
  inv_mem' := by
    intro σ hσ
    change rightActImage σ⁻¹ M24WittOrbit = M24WittOrbit
    change rightActImage σ M24WittOrbit = M24WittOrbit at hσ
    have h := m24_rightActImage_mul σ σ⁻¹ M24WittOrbit
    rw [hσ] at h
    simpa [m24_rightActImage_one] using h.symm

theorem Mathieu_M24_le_M24WittOrbitStabilizer :
    Mathieu_M24_subgroup ≤ M24WittOrbitStabilizer := by
  rw [Mathieu_M24_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | hσ
  · exact M24WittOrbit_gen_cycle_stable
  · rcases hσ with rfl | rfl
    · exact M24WittOrbit_gen_fivecycles_stable
    · exact M24WittOrbit_gen_involution_stable

theorem M24WittOrbit_stabilized_by_Mathieu_M24 :
    ∀ σ : ConcretePerm 24, σ ∈ Mathieu_M24_subgroup →
      rightActImage σ M24WittOrbit = M24WittOrbit := by
  intro σ hσ
  exact Mathieu_M24_le_M24WittOrbitStabilizer hσ

/-! ## Moved-reserve verification for the listed blocks -/

theorem M24_gen_cycle_ne_one :
    M24_gen_cycle ≠ (1 : ConcretePerm 24) := by
  native_decide

theorem M24_gen_fivecycles_ne_one :
    M24_gen_fivecycles ≠ (1 : ConcretePerm 24) := by
  native_decide

theorem M24_gen_involution_ne_one :
    M24_gen_involution ≠ (1 : ConcretePerm 24) := by
  native_decide

private theorem M24WittOrbit_moved_by_a_generator_list :
    (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).all
      (fun x =>
        decide
          (x.rightAct M24_gen_cycle ≠ x ∨
            x.rightAct M24_gen_fivecycles ≠ x ∨
              x.rightAct M24_gen_involution ≠ x)) = true := by
  native_decide

theorem M24WittOrbit_moved_by_a_generator :
    ∀ x : BoolSeq 24, x ∈ M24WittOrbit →
      x.rightAct M24_gen_cycle ≠ x ∨
        x.rightAct M24_gen_fivecycles ≠ x ∨
          x.rightAct M24_gen_involution ≠ x := by
  intro x hx
  change x ∈ (M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m)).toFinset at hx
  have hxList : x ∈ M24WittOrbitMasks.map (fun m => maskSeq (n := 24) m) :=
    List.mem_toFinset.mp hx
  exact of_decide_eq_true
    ((List.all_eq_true.mp M24WittOrbit_moved_by_a_generator_list) x hxList)

theorem M24WittOrbit_moved_by_Mathieu_M24 :
    ∀ x : BoolSeq 24, x ∈ M24WittOrbit →
      ∃ σ : ConcretePerm 24, σ ∈ Mathieu_M24_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  rcases M24WittOrbit_moved_by_a_generator x hx with hmove | hmove
  · exact
      ⟨M24_gen_cycle, M24_gen_cycle_mem,
        M24_gen_cycle_ne_one, hmove⟩
  · rcases hmove with hmove | hmove
    · exact
        ⟨M24_gen_fivecycles, M24_gen_fivecycles_mem,
          M24_gen_fivecycles_ne_one, hmove⟩
    · exact
        ⟨M24_gen_involution, M24_gen_involution_mem,
          M24_gen_involution_ne_one, hmove⟩

/-- Nontriviality statement requested for the M24 Witt reserve. -/
theorem moved_by_Mathieu_M24 :
    ∀ x : BoolSeq 24, x ∈ M24WittOrbit →
      ∃ σ : ConcretePerm 24, σ ∈ Mathieu_M24_subgroup ∧
        σ ≠ 1 ∧ x.rightAct σ ≠ x :=
  M24WittOrbit_moved_by_Mathieu_M24

/-! ## Exact stabilizer certificate still missing -/

/-- Exact statement needed to close the M24 reserve reduction. -/
def M24WittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : ConcretePerm 24,
    rightActImage σ M24WittOrbit = M24WittOrbit ↔
      σ ∈ Mathieu_M24_subgroup

/-- The only unproved direction after the generator certificate above. -/
def M24WittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : ConcretePerm 24,
    rightActImage σ M24WittOrbit = M24WittOrbit →
      σ ∈ Mathieu_M24_subgroup

theorem M24WittOrbit_stabilizer_exact_of_reverse
    (hrev : M24WittOrbit_stabilizer_reverse_statement) :
    M24WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact hrev σ
  · exact M24WittOrbit_stabilized_by_Mathieu_M24 σ

theorem NoNoRepresentable_Mathieu_M24_of_M24WittOrbit_stabilizer_reverse
    (hrev : M24WittOrbit_stabilizer_reverse_statement) :
    NoNoRepresentable Mathieu_M24_subgroup := by
  exact
    NoNoRepresentable_of_exact_moved_reserve
      (by decide : 0 < 24)
      Mathieu_M24_subgroup
      M24WittOrbit
      (M24WittOrbit_stabilizer_exact_of_reverse hrev)
      ⟨M24_Witt_candidate_base, M24_Witt_candidate_base_mem⟩
      M24WittOrbit_moved_by_Mathieu_M24

end PermGroupBoolean.Q2nono
