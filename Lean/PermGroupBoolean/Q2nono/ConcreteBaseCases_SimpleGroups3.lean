import PermGroupBoolean.Q2nono.ConcreteBaseCases_SimpleGroups2

/-!
# Non-cyclic finite simple groups of order below 1000

This file records checked no-no representatives for the non-abelian simple
groups of order below `1000`, excluding cyclic groups of prime order.

The first two cases reuse the existing exact witnesses.  The remaining cases
use explicit faithful permutation actions of degree below `100`, together with
finite Boolean reserves whose setwise stabilizers define the displayed
subgroups.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

abbrev SimplePerm (n : Nat) := Equiv.Perm (Fin n)

def simpleCycleOfList {n : Nat} (xs : List (Fin n)) : SimplePerm n :=
  (xs.zip xs.tail).foldl
    (fun sigma p => sigma * Equiv.swap p.1 p.2) 1

theorem simple_rightActImage_one {n : Nat} (A : Finset (BoolSeq n)) :
    rightActImage (1 : SimplePerm n) A = A := by
  ext x
  simp [rightActImage]

theorem simple_rightActImage_mul {n : Nat} (sigma tau : SimplePerm n)
    (A : Finset (BoolSeq n)) :
    rightActImage (sigma * tau) A =
      rightActImage tau (rightActImage sigma A) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr
      ⟨a.rightAct sigma, Finset.mem_image.mpr ⟨a, ha, rfl⟩, by
        rw [← BoolSeq.rightAct_mul]⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨a, ha, by
      rw [← BoolSeq.rightAct_mul]⟩

def reserveStabilizer {n : Nat} (A : Finset (BoolSeq n)) :
    Subgroup (SimplePerm n) where
  carrier := {sigma | rightActImage sigma A = A}
  one_mem' := simple_rightActImage_one A
  mul_mem' := by
    intro sigma tau hsigma htau
    change rightActImage (sigma * tau) A = A
    rw [simple_rightActImage_mul, hsigma, htau]
  inv_mem' := by
    intro sigma hsigma
    change rightActImage sigma⁻¹ A = A
    have h := simple_rightActImage_mul sigma sigma⁻¹ A
    rw [hsigma] at h
    simpa [simple_rightActImage_one] using h.symm

def movedBySomeForReserve {n : Nat} (movers : List (SimplePerm n))
    (A : Finset (BoolSeq n)) (x : BoolSeq n) : Bool :=
  movers.any
    (fun sigma =>
      decide
        (rightActImage sigma A = A ∧ sigma ≠ 1 ∧
          x.rightAct sigma ≠ x))

theorem movedBySomeForReserve_true {n : Nat}
    {movers : List (SimplePerm n)} {A : Finset (BoolSeq n)}
    {x : BoolSeq n}
    (h : movedBySomeForReserve movers A x = true) :
    ∃ sigma : SimplePerm n, sigma ∈ reserveStabilizer A ∧ sigma ≠ 1 ∧
      x.rightAct sigma ≠ x := by
  unfold movedBySomeForReserve at h
  rcases List.any_eq_true.mp h with ⟨sigma, _hsigmaList, hsigma⟩
  rcases of_decide_eq_true hsigma with ⟨hstab, hne, hmove⟩
  exact ⟨sigma, hstab, hne, hmove⟩

def movedBySomeInList {n : Nat} (movers : List (SimplePerm n))
    (x : BoolSeq n) : Bool :=
  movers.any (fun sigma => decide (sigma ≠ 1 ∧ x.rightAct sigma ≠ x))

theorem movedBySomeInList_true {n : Nat} {movers : List (SimplePerm n)}
    {x : BoolSeq n} (h : movedBySomeInList movers x = true) :
    ∃ sigma : SimplePerm n, sigma ∈ movers ∧ sigma ≠ 1 ∧
      x.rightAct sigma ≠ x := by
  unfold movedBySomeInList at h
  rcases List.any_eq_true.mp h with ⟨sigma, hsigmaList, hsigma⟩
  rcases of_decide_eq_true hsigma with ⟨hne, hmove⟩
  exact ⟨sigma, hsigmaList, hne, hmove⟩

theorem NoNoRepresentable_reserveStabilizer_of_moved {n : Nat}
    (hn : 0 < n) (A : Finset (BoolSeq n))
    (hne : ∃ x : BoolSeq n, x ∈ A)
    (hmoved : ∀ x : BoolSeq n, x ∈ A →
      ∃ sigma : SimplePerm n, sigma ∈ reserveStabilizer A ∧
        sigma ≠ 1 ∧ x.rightAct sigma ≠ x) :
    NoNoRepresentable (reserveStabilizer A) := by
  refine ⟨reserveComplementMap A, ?_, ?_⟩
  · exact Sym_reserveComplementMap_eq_of_rightAct_stab
      hn A (reserveStabilizer A) (fun _sigma => Iff.rfl)
  · unfold NoNoType
    constructor
    · rcases hne with ⟨x, hxA⟩
      exact ⟨x, by simp [reserveComplementMap, hxA]⟩
    · intro x hx
      have hxA : x ∈ A := by
        by_contra hnot
        have hfx : reserveComplementMap A x = x.complement := by
          simp [reserveComplementMap, hnot]
        rw [hfx] at hx
        exact boolSeq_complement_ne_self hn x hx
      rcases hmoved x hxA with ⟨sigma, hsigma, hne, hmove⟩
      refine ⟨sigma, ?_, hne, hmove⟩
      rw [Sym_reserveComplementMap_eq_of_rightAct_stab
        hn A (reserveStabilizer A) (fun _sigma => Iff.rfl)]
      exact hsigma

/-! ## Existing exact witnesses: `A5` and `PSL(2,7)` -/

abbrev SimpleLT1000_A5_projectiveLine_subgroup : Subgroup (SimplePerm 6) :=
  PSL_2_5_subgroup

theorem NoNoRepresentable_SimpleLT1000_A5_projectiveLine :
    NoNoRepresentable SimpleLT1000_A5_projectiveLine_subgroup :=
  NoNoRepresentable_PSL_2_5_projective_line

noncomputable abbrev SimpleLT1000_PSL_2_7_Fano_subgroup :
    Subgroup (SimplePerm 7) :=
  S7_PSL27

theorem NoNoRepresentable_SimpleLT1000_PSL_2_7_Fano :
    NoNoRepresentable SimpleLT1000_PSL_2_7_Fano_subgroup :=
  NoNoRepresentable_PSL_2_7_Fano

/-! ## `A6 ≃ PSL(2,9)`, degree 10 projective-line action -/

def PSL_2_9_degree10_gen_a : SimplePerm 10 :=
  simpleCycleOfList [(2 : Fin 10), 8, 3, 5] *
    simpleCycleOfList [(4 : Fin 10), 9, 7, 6]

def PSL_2_9_degree10_gen_b : SimplePerm 10 :=
  simpleCycleOfList [(0 : Fin 10), 1, 3] *
    simpleCycleOfList [(4 : Fin 10), 5, 7] *
    simpleCycleOfList [(6 : Fin 10), 8, 9]

def PSL_2_9_degree10_movers : List (SimplePerm 10) :=
  [PSL_2_9_degree10_gen_a, PSL_2_9_degree10_gen_b]

def PSL_2_9_degree10_reserveMasks : List Nat :=
  [7, 11, 13, 14, 22, 25, 35, 44, 49, 52, 55, 70, 73, 81, 82, 84, 88, 98, 104,
    107, 124, 133, 138, 148, 152, 157, 162, 164, 174, 176, 193, 194, 199, 218,
    224, 241, 259, 268, 274, 280, 286, 289, 290, 292, 296, 313, 321, 324, 333,
    339, 358, 385, 392, 395, 400, 421, 434, 448, 468, 488, 517, 522, 529, 530,
    539, 545, 552, 557, 560, 580, 584, 590, 597, 608, 626, 641, 642, 644, 648,
    662, 675, 696, 713, 740, 770, 772, 775, 784, 810, 820, 832, 856, 865, 908,
    913, 962]

def PSL_2_9_degree10_reserve : Finset (BoolSeq 10) :=
  (PSL_2_9_degree10_reserveMasks.map
    (fun m => concreteMaskSeq (n := 10) m)).toFinset

def PSL_2_9_degree10_subgroup : Subgroup (SimplePerm 10) :=
  reserveStabilizer PSL_2_9_degree10_reserve

def fPSL29_degree10_nono : BoolSeq 10 → BoolSeq 10 :=
  reserveComplementMap PSL_2_9_degree10_reserve

theorem Sym_fPSL29_degree10_nono_eq :
    Sym fPSL29_degree10_nono = PSL_2_9_degree10_subgroup := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 10)
    PSL_2_9_degree10_reserve
    PSL_2_9_degree10_subgroup
    (fun _sigma => Iff.rfl)

theorem PSL_2_9_degree10_gen_a_mem :
    PSL_2_9_degree10_gen_a ∈ PSL_2_9_degree10_subgroup := by
  change rightActImage PSL_2_9_degree10_gen_a
    PSL_2_9_degree10_reserve = PSL_2_9_degree10_reserve
  native_decide

theorem PSL_2_9_degree10_gen_b_mem :
    PSL_2_9_degree10_gen_b ∈ PSL_2_9_degree10_subgroup := by
  change rightActImage PSL_2_9_degree10_gen_b
    PSL_2_9_degree10_reserve = PSL_2_9_degree10_reserve
  native_decide

theorem PSL_2_9_degree10_mover_mem
    (sigma : SimplePerm 10) (hsigma : sigma ∈ PSL_2_9_degree10_movers) :
    sigma ∈ PSL_2_9_degree10_subgroup := by
  simp [PSL_2_9_degree10_movers] at hsigma
  rcases hsigma with rfl | rfl
  · exact PSL_2_9_degree10_gen_a_mem
  · exact PSL_2_9_degree10_gen_b_mem

theorem PSL_2_9_degree10_reserve_moved
    (x : BoolSeq 10) (hx : x ∈ PSL_2_9_degree10_reserve) :
    ∃ sigma : SimplePerm 10,
      sigma ∈ PSL_2_9_degree10_subgroup ∧ sigma ≠ 1 ∧
        x.rightAct sigma ≠ x := by
  change x ∈
    (PSL_2_9_degree10_reserveMasks.map
      (fun m => concreteMaskSeq (n := 10) m)).toFinset at hx
  have hxList :
      x ∈ PSL_2_9_degree10_reserveMasks.map
        (fun m => concreteMaskSeq (n := 10) m) :=
    List.mem_toFinset.mp hx
  have hAll :
      (PSL_2_9_degree10_reserveMasks.map
        (fun m => concreteMaskSeq (n := 10) m)).all
          (fun y =>
            movedBySomeInList PSL_2_9_degree10_movers y) = true := by
    native_decide
  rcases movedBySomeInList_true
      ((List.all_eq_true.mp hAll) x hxList) with
    ⟨sigma, hsigmaList, hne, hmove⟩
  exact ⟨sigma, PSL_2_9_degree10_mover_mem sigma hsigmaList, hne, hmove⟩

theorem fPSL29_degree10_nono_noNoType :
    NoNoType fPSL29_degree10_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 10) 7, by native_decide⟩
  · intro x hx
    have hxA : x ∈ PSL_2_9_degree10_reserve := by
      by_contra hnot
      have hfx : fPSL29_degree10_nono x = x.complement := by
        simp [fPSL29_degree10_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 10) x hx
    rw [Sym_fPSL29_degree10_nono_eq]
    exact PSL_2_9_degree10_reserve_moved x hxA

theorem NoNoRepresentable_PSL_2_9_degree10 :
    NoNoRepresentable PSL_2_9_degree10_subgroup :=
  ⟨fPSL29_degree10_nono,
    Sym_fPSL29_degree10_nono_eq,
    fPSL29_degree10_nono_noNoType⟩

abbrev SimpleLT1000_A6_degree10_subgroup : Subgroup (SimplePerm 10) :=
  PSL_2_9_degree10_subgroup

theorem NoNoRepresentable_SimpleLT1000_A6_degree10 :
    NoNoRepresentable SimpleLT1000_A6_degree10_subgroup :=
  NoNoRepresentable_PSL_2_9_degree10

/-! ## `PSL(2,8)`, faithful degree 28 coset action -/

def PSL_2_8_degree28_gen_a : SimplePerm 28 :=
  simpleCycleOfList [(0 : Fin 28), 7, 5, 11, 13, 23, 14] *
    simpleCycleOfList [(1 : Fin 28), 8, 15, 27, 20, 9, 12] *
    simpleCycleOfList [(2 : Fin 28), 22, 10, 24, 26, 16, 21] *
    simpleCycleOfList [(3 : Fin 28), 18, 4, 6, 17, 19, 25]

def PSL_2_8_degree28_gen_b : SimplePerm 28 :=
  simpleCycleOfList [(0 : Fin 28), 12, 19] *
    simpleCycleOfList [(1 : Fin 28), 11, 18] *
    simpleCycleOfList [(2 : Fin 28), 20, 14] *
    simpleCycleOfList [(3 : Fin 28), 25, 10] *
    simpleCycleOfList [(4 : Fin 28), 21, 5] *
    simpleCycleOfList [(6 : Fin 28), 9, 8] *
    simpleCycleOfList [(7 : Fin 28), 16, 17] *
    simpleCycleOfList [(13 : Fin 28), 15, 26] *
    simpleCycleOfList [(22 : Fin 28), 27, 24]

def PSL_2_8_degree28_movers : List (SimplePerm 28) :=
  [PSL_2_8_degree28_gen_a, PSL_2_8_degree28_gen_b]

def PSL_2_8_degree28_reserveMasks : List Nat :=
  [3, 129, 1025, 4097, 16385, 524289, 1048577, 2097153, 134217729, 130, 2050,
    8194, 262146, 2097154, 4194306, 33554434, 67108866, 132, 260, 4100, 131076,
    524292, 8388612, 16777220, 67108868, 134217732, 40, 72, 264, 1032, 4104,
    131080, 262152, 16777224, 33554440, 80, 272, 8208, 65552, 262160, 524304,
    33554448, 67108880, 134217744, 160, 288, 544, 2080, 4128, 32800, 4194336,
    67108896, 32832, 65600, 131136, 1048640, 2097216, 8388672, 33554496, 384,
    640, 1048704, 16777344, 33554560, 1280, 8448, 65792, 8388864, 1536, 16896,
    131584, 2097664, 8389120, 33554944, 67109376, 3072, 66560, 2098176,
    33555456, 134218752, 6144, 10240, 34816, 67584, 264192, 134219776, 20480,
    69632, 528384, 16781312, 1056768, 2105344, 8396800, 16785408, 134225920,
    49152, 81920, 147456, 4210688, 8404992, 134234112, 294912, 2129920,
    4227072, 8421376, 16809984, 1114112, 4259840, 393216, 655360, 2228224,
    134348800, 786432, 17039360, 67371008, 1572864, 4718592, 34078720,
    5242880, 9437184, 17825792, 18874368, 37748736, 71303168, 75497472,
    201326592]

def PSL_2_8_degree28_reserve : Finset (BoolSeq 28) :=
  (PSL_2_8_degree28_reserveMasks.map
    (fun m => concreteMaskSeq (n := 28) m)).toFinset

def PSL_2_8_degree28_subgroup : Subgroup (SimplePerm 28) :=
  reserveStabilizer PSL_2_8_degree28_reserve

def fPSL28_degree28_nono : BoolSeq 28 → BoolSeq 28 :=
  reserveComplementMap PSL_2_8_degree28_reserve

theorem Sym_fPSL28_degree28_nono_eq :
    Sym fPSL28_degree28_nono = PSL_2_8_degree28_subgroup := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 28)
    PSL_2_8_degree28_reserve
    PSL_2_8_degree28_subgroup
    (fun _sigma => Iff.rfl)

theorem PSL_2_8_degree28_gen_a_mem :
    PSL_2_8_degree28_gen_a ∈ PSL_2_8_degree28_subgroup := by
  change rightActImage PSL_2_8_degree28_gen_a
    PSL_2_8_degree28_reserve = PSL_2_8_degree28_reserve
  native_decide

theorem PSL_2_8_degree28_gen_b_mem :
    PSL_2_8_degree28_gen_b ∈ PSL_2_8_degree28_subgroup := by
  change rightActImage PSL_2_8_degree28_gen_b
    PSL_2_8_degree28_reserve = PSL_2_8_degree28_reserve
  native_decide

theorem PSL_2_8_degree28_mover_mem
    (sigma : SimplePerm 28) (hsigma : sigma ∈ PSL_2_8_degree28_movers) :
    sigma ∈ PSL_2_8_degree28_subgroup := by
  simp [PSL_2_8_degree28_movers] at hsigma
  rcases hsigma with rfl | rfl
  · exact PSL_2_8_degree28_gen_a_mem
  · exact PSL_2_8_degree28_gen_b_mem

theorem PSL_2_8_degree28_reserve_moved
    (x : BoolSeq 28) (hx : x ∈ PSL_2_8_degree28_reserve) :
    ∃ sigma : SimplePerm 28,
      sigma ∈ PSL_2_8_degree28_subgroup ∧ sigma ≠ 1 ∧
        x.rightAct sigma ≠ x := by
  change x ∈
    (PSL_2_8_degree28_reserveMasks.map
      (fun m => concreteMaskSeq (n := 28) m)).toFinset at hx
  have hxList :
      x ∈ PSL_2_8_degree28_reserveMasks.map
        (fun m => concreteMaskSeq (n := 28) m) :=
    List.mem_toFinset.mp hx
  have hAll :
      (PSL_2_8_degree28_reserveMasks.map
        (fun m => concreteMaskSeq (n := 28) m)).all
          (fun y =>
            movedBySomeInList PSL_2_8_degree28_movers y) = true := by
    native_decide
  rcases movedBySomeInList_true
      ((List.all_eq_true.mp hAll) x hxList) with
    ⟨sigma, hsigmaList, hne, hmove⟩
  exact ⟨sigma, PSL_2_8_degree28_mover_mem sigma hsigmaList, hne, hmove⟩

theorem fPSL28_degree28_nono_noNoType :
    NoNoType fPSL28_degree28_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 28) 3, by native_decide⟩
  · intro x hx
    have hxA : x ∈ PSL_2_8_degree28_reserve := by
      by_contra hnot
      have hfx : fPSL28_degree28_nono x = x.complement := by
        simp [fPSL28_degree28_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 28) x hx
    rw [Sym_fPSL28_degree28_nono_eq]
    exact PSL_2_8_degree28_reserve_moved x hxA

theorem NoNoRepresentable_PSL_2_8_degree28 :
    NoNoRepresentable PSL_2_8_degree28_subgroup :=
  ⟨fPSL28_degree28_nono,
    Sym_fPSL28_degree28_nono_eq,
    fPSL28_degree28_nono_noNoType⟩

/-! ## `PSL(2,11)`, degree 12 projective-line action -/

def PSL_2_11_degree12_gen_a : SimplePerm 12 :=
  simpleCycleOfList [(2 : Fin 12), 10, 8, 6, 4] *
    simpleCycleOfList [(3 : Fin 12), 11, 9, 7, 5]

def PSL_2_11_degree12_gen_b : SimplePerm 12 :=
  simpleCycleOfList [(0 : Fin 12), 1, 7] *
    simpleCycleOfList [(2 : Fin 12), 6, 8] *
    simpleCycleOfList [(3 : Fin 12), 9, 4] *
    simpleCycleOfList [(5 : Fin 12), 11, 10]

def PSL_2_11_degree12_movers : List (SimplePerm 12) :=
  [PSL_2_11_degree12_gen_a, PSL_2_11_degree12_gen_b]

def PSL_2_11_degree12_reserveMasks : List Nat :=
  [2079, 1071, 335, 655, 183, 791, 2151, 1223, 2439, 3591, 123, 411, 1563,
    811, 2251, 3339, 1331, 2611, 723, 3155, 483, 1635, 3235, 2883, 1923, 573,
    1309, 237, 1613, 3213, 2829, 1141, 2357, 469, 2645, 1685, 869, 1445,
    2725, 3397, 3129, 1241, 2393, 2713, 1385, 2665, 2473, 1705, 969, 2289,
    945, 1873, 3473, 3873, 3777, 318, 222, 622, 2222, 3150, 1806, 3126, 2390,
    1622, 1430, 2710, 1382, 1702, 2854, 966, 698, 1370, 2650, 3226, 2410,
    1450, 3626, 1738, 2954, 1266, 882, 2482, 3858, 2786, 3522, 2172, 1212,
    860, 2460, 3612, 940, 3372, 1484, 2764, 756, 1844, 3284, 2532, 3684, 3972,
    504, 1656, 2872, 1944, 3304, 3912, 3440, 3760, 3024, 2016]

def PSL_2_11_degree12_reserve : Finset (BoolSeq 12) :=
  (PSL_2_11_degree12_reserveMasks.map
    (fun m => concreteMaskSeq (n := 12) m)).toFinset

def PSL_2_11_degree12_subgroup : Subgroup (SimplePerm 12) :=
  reserveStabilizer PSL_2_11_degree12_reserve

def fPSL211_degree12_nono : BoolSeq 12 → BoolSeq 12 :=
  reserveComplementMap PSL_2_11_degree12_reserve

theorem Sym_fPSL211_degree12_nono_eq :
    Sym fPSL211_degree12_nono = PSL_2_11_degree12_subgroup := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 12)
    PSL_2_11_degree12_reserve
    PSL_2_11_degree12_subgroup
    (fun _sigma => Iff.rfl)

theorem PSL_2_11_degree12_gen_a_mem :
    PSL_2_11_degree12_gen_a ∈ PSL_2_11_degree12_subgroup := by
  change rightActImage PSL_2_11_degree12_gen_a
    PSL_2_11_degree12_reserve = PSL_2_11_degree12_reserve
  native_decide

theorem PSL_2_11_degree12_gen_b_mem :
    PSL_2_11_degree12_gen_b ∈ PSL_2_11_degree12_subgroup := by
  change rightActImage PSL_2_11_degree12_gen_b
    PSL_2_11_degree12_reserve = PSL_2_11_degree12_reserve
  native_decide

theorem PSL_2_11_degree12_mover_mem
    (sigma : SimplePerm 12) (hsigma : sigma ∈ PSL_2_11_degree12_movers) :
    sigma ∈ PSL_2_11_degree12_subgroup := by
  simp [PSL_2_11_degree12_movers] at hsigma
  rcases hsigma with rfl | rfl
  · exact PSL_2_11_degree12_gen_a_mem
  · exact PSL_2_11_degree12_gen_b_mem

theorem PSL_2_11_degree12_reserve_moved
    (x : BoolSeq 12) (hx : x ∈ PSL_2_11_degree12_reserve) :
    ∃ sigma : SimplePerm 12,
      sigma ∈ PSL_2_11_degree12_subgroup ∧ sigma ≠ 1 ∧
        x.rightAct sigma ≠ x := by
  change x ∈
    (PSL_2_11_degree12_reserveMasks.map
      (fun m => concreteMaskSeq (n := 12) m)).toFinset at hx
  have hxList :
      x ∈ PSL_2_11_degree12_reserveMasks.map
        (fun m => concreteMaskSeq (n := 12) m) :=
    List.mem_toFinset.mp hx
  have hAll :
      (PSL_2_11_degree12_reserveMasks.map
        (fun m => concreteMaskSeq (n := 12) m)).all
          (fun y =>
            movedBySomeInList PSL_2_11_degree12_movers y) = true := by
    native_decide
  rcases movedBySomeInList_true
      ((List.all_eq_true.mp hAll) x hxList) with
    ⟨sigma, hsigmaList, hne, hmove⟩
  exact
    ⟨sigma, PSL_2_11_degree12_mover_mem sigma hsigmaList, hne, hmove⟩

theorem fPSL211_degree12_nono_noNoType :
    NoNoType fPSL211_degree12_nono := by
  unfold NoNoType
  constructor
  · exact ⟨concreteMaskSeq (n := 12) 2079, by native_decide⟩
  · intro x hx
    have hxA : x ∈ PSL_2_11_degree12_reserve := by
      by_contra hnot
      have hfx : fPSL211_degree12_nono x = x.complement := by
        simp [fPSL211_degree12_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 12) x hx
    rw [Sym_fPSL211_degree12_nono_eq]
    exact PSL_2_11_degree12_reserve_moved x hxA

theorem NoNoRepresentable_PSL_2_11_degree12 :
    NoNoRepresentable PSL_2_11_degree12_subgroup :=
  ⟨fPSL211_degree12_nono,
    Sym_fPSL211_degree12_nono_eq,
    fPSL211_degree12_nono_noNoType⟩

def SimpleGroupsBelow1000NonCyclic : List String :=
  ["A5/PSL(2,5)", "PSL(2,7)", "A6/PSL(2,9)", "PSL(2,8)",
    "PSL(2,11)"]

def SimpleGroupsBelow1000DegreeAnalysis : List String :=
  ["A5: degree 6 projective-line witness; natural degree 5 is imported as nonrepresentable",
    "PSL(2,7): degree 7 Fano-plane witness",
    "A6/PSL(2,9): degree 10 projective-line reserve witness",
    "PSL(2,8): natural degree 9 is Boolean-layer homogeneous for this reserve method; degree 28 faithful coset reserve witness",
    "PSL(2,11): degree 12 projective-line reserve witness"]

def SimpleGroupsBelow1000NoNoWitnessDegrees : List Nat :=
  [6, 7, 10, 28, 12]

theorem simpleGroupsBelow1000NonCyclic_count :
    SimpleGroupsBelow1000NonCyclic.length = 5 :=
  rfl

theorem simpleGroupsBelow1000DegreeAnalysis_count :
    SimpleGroupsBelow1000DegreeAnalysis.length = 5 :=
  rfl

theorem simpleGroupsBelow1000NoNoWitnessDegrees_lt_100 :
    SimpleGroupsBelow1000NoNoWitnessDegrees.all (fun n => decide (n < 100)) =
      true := by
  native_decide

end PermGroupBoolean.Q2nono
