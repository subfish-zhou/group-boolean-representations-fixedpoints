import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import PermGroupBoolean.Q2fpf.FiniteCerts.C2_4Setup
import Mathlib.Tactic

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2fpf.FiniteCerts

/-! ## The concrete C₂⁴ Hom-pair -/

/-- Encoded `X = {0, 2, 5, 10, 11, 12, 14}` as a Boolean sequence. -/
def X_c24 : BoolSeq 16 :=
  fun i => decide (i = 0) || decide (i = 2) || decide (i = 5) ||
    decide (i = 10) || decide (i = 11) || decide (i = 12) || decide (i = 14)

/-- Encoded `Y = {0, 3, 6, 7, 9}` as a Boolean sequence. -/
def Y_c24 : BoolSeq 16 :=
  fun i => decide (i = 0) || decide (i = 3) || decide (i = 6) ||
    decide (i = 7) || decide (i = 9)

/-- The C₂⁴ orbit graph on `(X_c24, Y_c24)`. -/
def C24_Graph : Set (BoolSeq 16 × BoolSeq 16) :=
  orbitPairGraph C24 X_c24 Y_c24

/-! ## Right-action normal forms -/

theorem rightAct_X_c24 (σ : Equiv.Perm (Fin 16)) :
    X_c24.rightAct σ = fun i =>
      decide (i = σ⁻¹ 0) || decide (i = σ⁻¹ 2) || decide (i = σ⁻¹ 5) ||
      decide (i = σ⁻¹ 10) || decide (i = σ⁻¹ 11) ||
      decide (i = σ⁻¹ 12) || decide (i = σ⁻¹ 14) := by
  funext j
  simp only [BoolSeq.rightAct_apply, X_c24]
  have h0 : decide (σ j = 0) = decide (j = σ⁻¹ 0) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h2 : decide (σ j = 2) = decide (j = σ⁻¹ 2) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h5 : decide (σ j = 5) = decide (j = σ⁻¹ 5) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h10 : decide (σ j = 10) = decide (j = σ⁻¹ 10) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h11 : decide (σ j = 11) = decide (j = σ⁻¹ 11) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h12 : decide (σ j = 12) = decide (j = σ⁻¹ 12) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h14 : decide (σ j = 14) = decide (j = σ⁻¹ 14) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  rw [h0, h2, h5, h10, h11, h12, h14]

theorem rightAct_Y_c24 (σ : Equiv.Perm (Fin 16)) :
    Y_c24.rightAct σ = fun i =>
      decide (i = σ⁻¹ 0) || decide (i = σ⁻¹ 3) || decide (i = σ⁻¹ 6) ||
      decide (i = σ⁻¹ 7) || decide (i = σ⁻¹ 9) := by
  funext j
  simp only [BoolSeq.rightAct_apply, Y_c24]
  have h0 : decide (σ j = 0) = decide (j = σ⁻¹ 0) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h3 : decide (σ j = 3) = decide (j = σ⁻¹ 3) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h6 : decide (σ j = 6) = decide (j = σ⁻¹ 6) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h7 : decide (σ j = 7) = decide (j = σ⁻¹ 7) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  have h9 : decide (σ j = 9) = decide (j = σ⁻¹ 9) := by
    congr 1
    apply propext
    exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
      fun h => by rw [h]; exact σ.apply_symm_apply _⟩
  rw [h0, h3, h6, h7, h9]

/-! ## Certificate field discharges below the stabilizer calculation -/

theorem c24Right_source_inj_X (a b : Fin 16)
    (h : X_c24.rightAct (c24Right a) = X_c24.rightAct (c24Right b)) : a = b := by
  fin_cases a <;> fin_cases b <;>
    solve
    | rfl
    | exfalso; have hx := congrFun h 0; revert hx; decide
    | exfalso; have hx := congrFun h 1; revert hx; decide
    | exfalso; have hx := congrFun h 2; revert hx; decide
    | exfalso; have hx := congrFun h 3; revert hx; decide
    | exfalso; have hx := congrFun h 4; revert hx; decide
    | exfalso; have hx := congrFun h 5; revert hx; decide
    | exfalso; have hx := congrFun h 6; revert hx; decide
    | exfalso; have hx := congrFun h 7; revert hx; decide
    | exfalso; have hx := congrFun h 8; revert hx; decide
    | exfalso; have hx := congrFun h 9; revert hx; decide
    | exfalso; have hx := congrFun h 10; revert hx; decide
    | exfalso; have hx := congrFun h 11; revert hx; decide
    | exfalso; have hx := congrFun h 12; revert hx; decide
    | exfalso; have hx := congrFun h 13; revert hx; decide
    | exfalso; have hx := congrFun h 14; revert hx; decide
    | exfalso; have hx := congrFun h 15; revert hx; decide

theorem C24_wellDefined (g h : C24)
    (hEq : X_c24.rightAct (g : Equiv.Perm (Fin 16)) =
      X_c24.rightAct (h : Equiv.Perm (Fin 16))) :
    Y_c24.rightAct (g : Equiv.Perm (Fin 16)) =
      Y_c24.rightAct (h : Equiv.Perm (Fin 16)) := by
  obtain ⟨a, ha⟩ := C24_exists_c24Right g
  obtain ⟨b, hb⟩ := C24_exists_c24Right h
  rw [ha, hb] at hEq ⊢
  have hab : a = b := c24Right_source_inj_X a b hEq
  rw [hab]

theorem C24_fpf (g : C24) :
    X_c24.rightAct (g : Equiv.Perm (Fin 16)) ≠
      Y_c24.rightAct (g : Equiv.Perm (Fin 16)) := by
  intro h
  obtain ⟨a, ha⟩ := C24_exists_c24Right g
  rw [ha] at h
  fin_cases a <;>
    solve
    | have hx := congrFun h 0; revert hx; decide
    | have hx := congrFun h 1; revert hx; decide
    | have hx := congrFun h 2; revert hx; decide
    | have hx := congrFun h 3; revert hx; decide
    | have hx := congrFun h 4; revert hx; decide
    | have hx := congrFun h 5; revert hx; decide
    | have hx := congrFun h 6; revert hx; decide
    | have hx := congrFun h 7; revert hx; decide
    | have hx := congrFun h 8; revert hx; decide
    | have hx := congrFun h 9; revert hx; decide
    | have hx := congrFun h 10; revert hx; decide
    | have hx := congrFun h 11; revert hx; decide
    | have hx := congrFun h 12; revert hx; decide
    | have hx := congrFun h 13; revert hx; decide
    | have hx := congrFun h 14; revert hx; decide
    | have hx := congrFun h 15; revert hx; decide

theorem Y_c24_not_fullyFixed : Y_c24 ∉ fullyFixed C24 := by
  intro hFix
  have h := hFix (c24Right 1) (c24Right_mem_C24 1)
  have h0 := congrFun h 0
  simp only [BoolSeq.rightAct_apply, c24Right_apply, Y_c24] at h0
  revert h0
  decide

theorem C24_active (g : C24) :
    Y_c24.rightAct (g : Equiv.Perm (Fin 16)) ∉ fullyFixed C24 := by
  intro hFix
  apply Y_c24_not_fullyFixed
  intro g' hg'
  have hInv : (g : Equiv.Perm (Fin 16))⁻¹ ∈ C24 := C24.inv_mem g.property
  set g_val : Equiv.Perm (Fin 16) := (g : Equiv.Perm (Fin 16))
  set g'_val : Equiv.Perm (Fin 16) := g'
  have hConj : g_val⁻¹ * g'_val * g_val ∈ C24 :=
    C24.mul_mem (C24.mul_mem hInv hg') g.property
  have hStep := hFix (g_val⁻¹ * g'_val * g_val) hConj
  rw [← BoolSeq.rightAct_mul] at hStep
  have hSimp : g_val * (g_val⁻¹ * g'_val * g_val) = g'_val * g_val := by group
  rw [hSimp] at hStep
  have := congrArg (fun x : BoolSeq 16 => x.rightAct g_val⁻¹) hStep
  simp only [← BoolSeq.rightAct_mul] at this
  rw [mul_assoc, mul_inv_cancel, mul_one] at this
  simp only [BoolSeq.rightAct_one_perm] at this
  exact this

/-! ## Orbit graph lower bound and edge extraction -/

theorem C24_le_graphStabIn : C24 ≤ graphStabIn (outsideStab C24) C24_Graph := by
  intro g hg
  refine ⟨le_outsideStab C24 hg, ?_, ?_⟩
  · intro p hp
    change p ∈ orbitPairGraph C24 X_c24 Y_c24 at hp
    change (p.1.rightAct g, p.2.rightAct g) ∈ orbitPairGraph C24 X_c24 Y_c24
    obtain ⟨g', hg'p⟩ := hp
    refine ⟨g' * ⟨g, hg⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (X_c24.rightAct (g' : Equiv.Perm (Fin 16))).rightAct g =
        X_c24.rightAct ((g' * ⟨g, hg⟩ : C24) : Equiv.Perm (Fin 16))
      rw [← BoolSeq.rightAct_mul]
      rfl
    · show (Y_c24.rightAct (g' : Equiv.Perm (Fin 16))).rightAct g =
        Y_c24.rightAct ((g' * ⟨g, hg⟩ : C24) : Equiv.Perm (Fin 16))
      rw [← BoolSeq.rightAct_mul]
      rfl
  · intro p hp
    change p ∈ orbitPairGraph C24 X_c24 Y_c24 at hp
    change (p.1.rightAct g⁻¹, p.2.rightAct g⁻¹) ∈ orbitPairGraph C24 X_c24 Y_c24
    have h_g_inv : g⁻¹ ∈ C24 := C24.inv_mem hg
    obtain ⟨g', hg'p⟩ := hp
    refine ⟨g' * ⟨g⁻¹, h_g_inv⟩, ?_⟩
    rw [hg'p]
    apply Prod.ext
    · show (X_c24.rightAct (g' : Equiv.Perm (Fin 16))).rightAct g⁻¹ =
        X_c24.rightAct ((g' * ⟨g⁻¹, h_g_inv⟩ : C24) : Equiv.Perm (Fin 16))
      rw [← BoolSeq.rightAct_mul]
      rfl
    · show (Y_c24.rightAct (g' : Equiv.Perm (Fin 16))).rightAct g⁻¹ =
        Y_c24.rightAct ((g' * ⟨g⁻¹, h_g_inv⟩ : C24) : Equiv.Perm (Fin 16))
      rw [← BoolSeq.rightAct_mul]
      rfl

theorem sigma_maps_base_pair_C24
    (σ : Equiv.Perm (Fin 16))
    (hσ : preservesPairwise C24_Graph σ) :
    ∃ a : Fin 16,
      X_c24.rightAct σ = X_c24.rightAct (c24Right a) ∧
      Y_c24.rightAct σ = Y_c24.rightAct (c24Right a) := by
  have h_base_mem : (X_c24, Y_c24) ∈ C24_Graph := by
    change (X_c24, Y_c24) ∈ orbitPairGraph C24 X_c24 Y_c24
    exact ⟨1, by simp⟩
  have h := hσ _ h_base_mem
  change (X_c24.rightAct σ, Y_c24.rightAct σ) ∈
    orbitPairGraph C24 X_c24 Y_c24 at h
  obtain ⟨g, hg⟩ := h
  obtain ⟨a, ha⟩ := C24_exists_c24Right g
  rw [ha] at hg
  refine ⟨a, ?_, ?_⟩
  · exact (Prod.mk.injEq _ _ _ _).mp hg |>.1
  · exact (Prod.mk.injEq _ _ _ _).mp hg |>.2

theorem shifted_pair_mem_C24_Graph (v : Fin 16) :
    (X_c24.rightAct (c24Right v), Y_c24.rightAct (c24Right v)) ∈ C24_Graph := by
  change (X_c24.rightAct (c24Right v), Y_c24.rightAct (c24Right v)) ∈
    orbitPairGraph C24 X_c24 Y_c24
  exact ⟨⟨c24Right v, c24Right_mem_C24 v⟩, rfl⟩

theorem tau_maps_shifted_pair_C24
    (τ : Equiv.Perm (Fin 16))
    (hτ : preservesPairwise C24_Graph τ) (v : Fin 16) :
    ∃ w : Fin 16,
      X_c24.rightAct (c24Right v * τ) = X_c24.rightAct (c24Right w) ∧
      Y_c24.rightAct (c24Right v * τ) = Y_c24.rightAct (c24Right w) := by
  have h := hτ _ (shifted_pair_mem_C24_Graph v)
  change ((X_c24.rightAct (c24Right v)).rightAct τ,
      (Y_c24.rightAct (c24Right v)).rightAct τ) ∈
    orbitPairGraph C24 X_c24 Y_c24 at h
  obtain ⟨g, hg⟩ := h
  obtain ⟨w, hw⟩ := C24_exists_c24Right g
  rw [hw] at hg
  refine ⟨w, ?_, ?_⟩
  · have hx := (Prod.mk.injEq _ _ _ _).mp hg |>.1
    rw [← BoolSeq.rightAct_mul] at hx
    exact hx
  · have hy := (Prod.mk.injEq _ _ _ _).mp hg |>.2
    rw [← BoolSeq.rightAct_mul] at hy
    exact hy

/-! ## Point-forcing upper bound -/

/-- Local constraints from the base edge and shifted edges `2` and `4`. -/
def C24Local24 (w2 w4 z u : Fin 16) : Prop :=
  X_c24 u = X_c24 z ∧
  Y_c24 u = Y_c24 z ∧
  X_c24 (xor16 u w2) = X_c24 (xor16 z 2) ∧
  Y_c24 (xor16 u w2) = Y_c24 (xor16 z 2) ∧
  X_c24 (xor16 u w4) = X_c24 (xor16 z 4) ∧
  Y_c24 (xor16 u w4) = Y_c24 (xor16 z 4)

/-- Local constraints from the base edge and shifted edge `2`. -/
def C24Local2 (w z u : Fin 16) : Prop :=
  X_c24 u = X_c24 z ∧
  Y_c24 u = Y_c24 z ∧
  X_c24 (xor16 u w) = X_c24 (xor16 z 2) ∧
  Y_c24 (xor16 u w) = Y_c24 (xor16 z 2)

/-- Local constraints from the base edge and shifted edge `4`. -/
def C24Local4 (w z u : Fin 16) : Prop :=
  X_c24 u = X_c24 z ∧
  Y_c24 u = Y_c24 z ∧
  X_c24 (xor16 u w) = X_c24 (xor16 z 4) ∧
  Y_c24 (xor16 u w) = Y_c24 (xor16 z 4)

instance C24Local24_decidable (w2 w4 z u : Fin 16) :
    Decidable (C24Local24 w2 w4 z u) := by
  unfold C24Local24
  infer_instance

instance C24Local2_decidable (w z u : Fin 16) :
    Decidable (C24Local2 w z u) := by
  unfold C24Local2
  infer_instance

instance C24Local4_decidable (w z u : Fin 16) :
    Decidable (C24Local4 w z u) := by
  unfold C24Local4
  infer_instance

theorem C24_w2_of_local
    (w : Fin 16) (hAll : ∀ z : Fin 16, ∃ u : Fin 16, C24Local2 w z u) :
    w = 2 ∨ w = 11 := by
  fin_cases w
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exact Or.inl rfl
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 1; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 12; fin_cases u <;> revert hu <;> decide
  · exact Or.inr rfl
  · exfalso; obtain ⟨u, hu⟩ := hAll 8; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 5; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide

theorem C24_w4_of_local
    (w : Fin 16) (hAll : ∀ z : Fin 16, ∃ u : Fin 16, C24Local4 w z u) :
    w = 1 ∨ w = 4 ∨ w = 15 := by
  fin_cases w
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exact Or.inl rfl
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exact Or.inr (Or.inl rfl)
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 3; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 3; fin_cases u <;> revert hu <;> decide
  · exfalso; obtain ⟨u, hu⟩ := hAll 0; fin_cases u <;> revert hu <;> decide
  · exact Or.inr (Or.inr rfl)

theorem C24_w2_w4_of_local
    (w2 w4 : Fin 16) (hAll : ∀ z : Fin 16, ∃ u : Fin 16, C24Local24 w2 w4 z u) :
    w2 = 2 ∧ w4 = 4 := by
  have hAll2 : ∀ z : Fin 16, ∃ u : Fin 16, C24Local2 w2 z u := by
    intro z
    obtain ⟨u, hu⟩ := hAll z
    rcases hu with ⟨hx, hy, hx2, hy2, hx4, hy4⟩
    exact ⟨u, hx, hy, hx2, hy2⟩
  have hAll4 : ∀ z : Fin 16, ∃ u : Fin 16, C24Local4 w4 z u := by
    intro z
    obtain ⟨u, hu⟩ := hAll z
    rcases hu with ⟨hx, hy, hx2, hy2, hx4, hy4⟩
    exact ⟨u, hx, hy, hx4, hy4⟩
  rcases C24_w2_of_local w2 hAll2 with h2 | h11
  · subst h2
    rcases C24_w4_of_local w4 hAll4 with h1 | h4 | h15
    · subst h1
      exfalso
      obtain ⟨u, hu⟩ := hAll 8
      fin_cases u <;> revert hu <;> decide
    · subst h4
      exact ⟨rfl, rfl⟩
    · subst h15
      exfalso
      obtain ⟨u, hu⟩ := hAll 2
      fin_cases u <;> revert hu <;> decide
  · subst h11
    rcases C24_w4_of_local w4 hAll4 with h1 | h4 | h15
    · subst h1
      exfalso
      obtain ⟨u, hu⟩ := hAll 2
      fin_cases u <;> revert hu <;> decide
    · subst h4
      exfalso
      obtain ⟨u, hu⟩ := hAll 2
      fin_cases u <;> revert hu <;> decide
    · subst h15
      exfalso
      obtain ⟨u, hu⟩ := hAll 2
      fin_cases u <;> revert hu <;> decide

theorem C24_local24_point (z u : Fin 16) (h : C24Local24 2 4 z u) :
    (z = 5 ∧ u = 11) ∨ (z = 11 ∧ u = 5) ∨ u = z := by
  fin_cases z <;> fin_cases u <;> revert h <;> decide

def swap5_11 : Equiv.Perm (Fin 16) := Equiv.swap 5 11

theorem C24_local24_of_shift
    (τ : Equiv.Perm (Fin 16)) (w2 w4 z : Fin 16)
    (hX : X_c24.rightAct τ = X_c24)
    (hY : Y_c24.rightAct τ = Y_c24)
    (hX2 : X_c24.rightAct (c24Right 2 * τ) = X_c24.rightAct (c24Right w2))
    (hY2 : Y_c24.rightAct (c24Right 2 * τ) = Y_c24.rightAct (c24Right w2))
    (hX4 : X_c24.rightAct (c24Right 4 * τ) = X_c24.rightAct (c24Right w4))
    (hY4 : Y_c24.rightAct (c24Right 4 * τ) = Y_c24.rightAct (c24Right w4)) :
    C24Local24 w2 w4 z (τ⁻¹ z) := by
  constructor
  · have h := congrFun hX (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply] using h.symm
  constructor
  · have h := congrFun hY (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply] using h.symm
  constructor
  · have h := congrFun hX2 (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply, Equiv.Perm.mul_apply, c24Right_apply] using h.symm
  constructor
  · have h := congrFun hY2 (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply, Equiv.Perm.mul_apply, c24Right_apply] using h.symm
  constructor
  · have h := congrFun hX4 (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply, Equiv.Perm.mul_apply, c24Right_apply] using h.symm
  · have h := congrFun hY4 (τ⁻¹ z)
    simpa [BoolSeq.rightAct_apply, Equiv.Perm.mul_apply, c24Right_apply] using h.symm

theorem tau_base_shift2_shift4_C24
    (τ : Equiv.Perm (Fin 16))
    (hX : X_c24.rightAct τ = X_c24)
    (hY : Y_c24.rightAct τ = Y_c24)
    (hτ : preservesPairwise C24_Graph τ) :
    τ = 1 ∨ τ = swap5_11 := by
  obtain ⟨w2, hX2, hY2⟩ := tau_maps_shifted_pair_C24 τ hτ 2
  obtain ⟨w4, hX4, hY4⟩ := tau_maps_shifted_pair_C24 τ hτ 4
  have hAll : ∀ z : Fin 16, ∃ u : Fin 16, C24Local24 w2 w4 z u := by
    intro z
    exact ⟨τ⁻¹ z, C24_local24_of_shift τ w2 w4 z hX hY hX2 hY2 hX4 hY4⟩
  obtain ⟨hw2, hw4⟩ := C24_w2_w4_of_local w2 w4 hAll
  subst w2
  subst w4
  have hlocal : ∀ z : Fin 16, C24Local24 2 4 z (τ⁻¹ z) := by
    intro z
    exact C24_local24_of_shift τ 2 4 z hX hY hX2 hY2 hX4 hY4
  have h0 : τ⁻¹ 0 = 0 := by simpa using C24_local24_point 0 (τ⁻¹ 0) (hlocal 0)
  have h1 : τ⁻¹ 1 = 1 := by simpa using C24_local24_point 1 (τ⁻¹ 1) (hlocal 1)
  have h2 : τ⁻¹ 2 = 2 := by simpa using C24_local24_point 2 (τ⁻¹ 2) (hlocal 2)
  have h3 : τ⁻¹ 3 = 3 := by simpa using C24_local24_point 3 (τ⁻¹ 3) (hlocal 3)
  have h4 : τ⁻¹ 4 = 4 := by simpa using C24_local24_point 4 (τ⁻¹ 4) (hlocal 4)
  have h5 : τ⁻¹ 5 = 11 ∨ τ⁻¹ 5 = 5 := by
    simpa using C24_local24_point 5 (τ⁻¹ 5) (hlocal 5)
  have h6 : τ⁻¹ 6 = 6 := by simpa using C24_local24_point 6 (τ⁻¹ 6) (hlocal 6)
  have h7 : τ⁻¹ 7 = 7 := by simpa using C24_local24_point 7 (τ⁻¹ 7) (hlocal 7)
  have h8 : τ⁻¹ 8 = 8 := by simpa using C24_local24_point 8 (τ⁻¹ 8) (hlocal 8)
  have h9 : τ⁻¹ 9 = 9 := by simpa using C24_local24_point 9 (τ⁻¹ 9) (hlocal 9)
  have h10 : τ⁻¹ 10 = 10 := by simpa using C24_local24_point 10 (τ⁻¹ 10) (hlocal 10)
  have h11 : τ⁻¹ 11 = 5 ∨ τ⁻¹ 11 = 11 := by
    simpa using C24_local24_point 11 (τ⁻¹ 11) (hlocal 11)
  have h12 : τ⁻¹ 12 = 12 := by simpa using C24_local24_point 12 (τ⁻¹ 12) (hlocal 12)
  have h13 : τ⁻¹ 13 = 13 := by simpa using C24_local24_point 13 (τ⁻¹ 13) (hlocal 13)
  have h14 : τ⁻¹ 14 = 14 := by simpa using C24_local24_point 14 (τ⁻¹ 14) (hlocal 14)
  have h15 : τ⁻¹ 15 = 15 := by simpa using C24_local24_point 15 (τ⁻¹ 15) (hlocal 15)
  rcases h5 with h5swap | h5id
  · have h11swap : τ⁻¹ 11 = 5 := by
      rcases h11 with h11swap | h11id
      · exact h11swap
      · exfalso
        have heq : τ⁻¹ 5 = τ⁻¹ 11 := by rw [h5swap, h11id]
        exact (by decide : (5 : Fin 16) ≠ 11) ((τ⁻¹).injective heq)
    right
    have hInvSwap : τ⁻¹ = swap5_11 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i <;> simp [swap5_11, h0, h1, h2, h3, h4, h5swap, h6, h7, h8,
        h9, h10, h11swap, h12, h13, h14, h15] <;> decide
    have h := congrArg (fun σ : Equiv.Perm (Fin 16) => σ⁻¹) hInvSwap
    simpa [swap5_11] using h
  · have h11id : τ⁻¹ 11 = 11 := by
      rcases h11 with h11swap | h11id
      · exfalso
        have heq : τ⁻¹ 5 = τ⁻¹ 11 := by rw [h5id, h11swap]
        exact (by decide : (5 : Fin 16) ≠ 11) ((τ⁻¹).injective heq)
      · exact h11id
    left
    have hInvId : τ⁻¹ = 1 := by
      apply Equiv.Perm.ext
      intro i
      fin_cases i <;> simp [h0, h1, h2, h3, h4, h5id, h6, h7, h8, h9, h10,
        h11id, h12, h13, h14, h15] <;> decide
    have h := congrArg (fun σ : Equiv.Perm (Fin 16) => σ⁻¹) hInvId
    simpa using h

theorem swap5_11_not_preserve_shift1_C24 :
    ¬ preservesPairwise C24_Graph swap5_11 := by
  intro hPres
  have h := hPres _ (shifted_pair_mem_C24_Graph 1)
  change ((X_c24.rightAct (c24Right 1)).rightAct swap5_11,
      (Y_c24.rightAct (c24Right 1)).rightAct swap5_11) ∈
    orbitPairGraph C24 X_c24 Y_c24 at h
  obtain ⟨g, hg⟩ := h
  obtain ⟨w, hw⟩ := C24_exists_c24Right g
  rw [hw] at hg
  have hX := (Prod.mk.injEq _ _ _ _).mp hg |>.1
  have hY := (Prod.mk.injEq _ _ _ _).mp hg |>.2
  rw [← BoolSeq.rightAct_mul] at hX hY
  revert hX hY
  fin_cases w <;> decide

theorem tau_eq_one_of_base_and_preserves_C24
    (τ : Equiv.Perm (Fin 16))
    (hX : X_c24.rightAct τ = X_c24)
    (hY : Y_c24.rightAct τ = Y_c24)
    (hτ : preservesPairwise C24_Graph τ) :
    τ = 1 := by
  rcases tau_base_shift2_shift4_C24 τ hX hY hτ with hτone | hτswap
  · exact hτone
  · subst hτswap
    exact absurd hτ swap5_11_not_preserve_shift1_C24

theorem sigma_mem_C24_of_preserves
    (σ : Equiv.Perm (Fin 16))
    (hσ_stab : σ ∈ graphStabIn (outsideStab C24) C24_Graph) :
    σ ∈ C24 := by
  obtain ⟨_, hPres, _⟩ := hσ_stab
  obtain ⟨a, hXa, hYa⟩ := sigma_maps_base_pair_C24 σ hPres
  set τ := σ * (c24Right a)⁻¹ with hτ_def
  have hτX : X_c24.rightAct τ = X_c24 := by
    show X_c24.rightAct (σ * (c24Right a)⁻¹) = X_c24
    rw [BoolSeq.rightAct_mul, hXa]
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have hτY : Y_c24.rightAct τ = Y_c24 := by
    show Y_c24.rightAct (σ * (c24Right a)⁻¹) = Y_c24
    rw [BoolSeq.rightAct_mul, hYa]
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have h_ca_inv_mem : (c24Right a)⁻¹ ∈ C24 :=
    C24.inv_mem (c24Right_mem_C24 a)
  have h_ca_inv_stab := C24_le_graphStabIn h_ca_inv_mem
  have hτPres : preservesPairwise C24_Graph τ := by
    show preservesPairwise C24_Graph (σ * (c24Right a)⁻¹)
    exact preservesPairwise_mul hPres h_ca_inv_stab.2.1
  have hτ_eq : τ = 1 := tau_eq_one_of_base_and_preserves_C24 τ hτX hτY hτPres
  have hσ_eq : σ = c24Right a := by
    have h_id : σ * (c24Right a)⁻¹ = 1 := by
      simpa [hτ_def] using hτ_eq
    have h2 : σ * (c24Right a)⁻¹ * c24Right a = 1 * c24Right a := by rw [h_id]
    rw [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h2
    exact h2
  rw [hσ_eq]
  exact c24Right_mem_C24 a

theorem C24_graphStab_exact :
    graphStabIn (outsideStab C24) C24_Graph = C24 := by
  apply le_antisymm
  · intro σ hσ
    exact sigma_mem_C24_of_preserves σ hσ
  · exact C24_le_graphStabIn

/-- The main C₂⁴ Hom-pair certificate. -/
def C24_homPairCert : HomPairCert C24 where
  A := X_c24
  B := Y_c24
  wellDefined := C24_wellDefined
  fpf := C24_fpf
  active := C24_active
  graphStab_exact := C24_graphStab_exact

/-- C₂⁴ is recoverable from the concrete Hom-pair certificate. -/
theorem C24_recoverable : RecoverableActiveBaseSelection C24 :=
  homPair_to_recoverable_from_homPair C24_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts
