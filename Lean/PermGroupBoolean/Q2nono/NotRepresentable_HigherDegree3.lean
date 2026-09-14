import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree2

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-!
# Higher-degree non-representable alternating obstructions, n = 13..16

This file packages the round-24b embedded-`A₄` template into a polymorphic
obstruction for every natural alternating subgroup in degree `n ≥ 4`.  The
concrete degree-13 through degree-16 declarations below are thin named
specializations of that all-degree theorem.
-/

abbrev S13Perm := Equiv.Perm (Fin 13)
abbrev S14Perm := Equiv.Perm (Fin 14)
abbrev S15Perm := Equiv.Perm (Fin 15)
abbrev S16Perm := Equiv.Perm (Fin 16)

abbrev A_n_natural_subgroup {n : Nat} : Subgroup (Equiv.Perm (Fin n)) :=
  alternatingNaturalSubgroup n

/-! ## Generic embedded `A₄` forcing subgroup -/

def embeddedS4PermHom {n : Nat} (h : 4 ≤ n) : S4Perm →* ConcretePerm n where
  toFun := embeddedS4Perm h
  map_one' := by
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    · rcases hi with ⟨j, rfl⟩
      change embeddedS4Perm h (1 : S4Perm) (Fin.castLE h j) = Fin.castLE h j
      rw [embeddedS4Perm_apply_finCastLE]
      rfl
    · have hfix : embeddedS4Perm h (1 : S4Perm) i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := (1 : S4Perm)) (f := Fin.castLEEmb h) hi
      exact hfix
  map_mul' := by
    intro σ τ
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    · rcases hi with ⟨j, rfl⟩
      change embeddedS4Perm h (σ * τ) (Fin.castLE h j) =
        (embeddedS4Perm h σ * embeddedS4Perm h τ) (Fin.castLE h j)
      rw [embeddedS4Perm_apply_finCastLE]
      simp only [Equiv.Perm.mul_apply]
      rw [embeddedS4Perm_apply_finCastLE, embeddedS4Perm_apply_finCastLE]
    · have hστ : embeddedS4Perm h (σ * τ) i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := σ * τ) (f := Fin.castLEEmb h) hi
      have hσ : embeddedS4Perm h σ i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := σ) (f := Fin.castLEEmb h) hi
      have hτ : embeddedS4Perm h τ i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := τ) (f := Fin.castLEEmb h) hi
      simp [Equiv.Perm.mul_apply, hστ, hσ, hτ]

def embeddedA4Subgroup {n : Nat} (h : 4 ≤ n) : Subgroup (ConcretePerm n) :=
  DirectN4.S4_A4_subgroup.map (embeddedS4PermHom h)

theorem mem_embeddedA4Subgroup_iff {n : Nat} (h : 4 ≤ n)
    (σ : ConcretePerm n) :
    σ ∈ embeddedA4Subgroup h ↔ σ ∈ embeddedA4Set n h := by
  constructor
  · intro hσ
    rcases Subgroup.mem_map.mp hσ with ⟨σ4, hσ4, rfl⟩
    exact embeddedA4Set_mem_of_mem (n := n) (h := h) hσ4
  · intro hσ
    change σ ∈ (DirectN4.S4_A4_list.map (embeddedS4Perm h)).toFinset at hσ
    rcases List.mem_map.mp (List.mem_toFinset.mp hσ) with ⟨σ4, hσ4L, rfl⟩
    exact Subgroup.mem_map.mpr
      ⟨σ4,
        (by
          change σ4 ∈ DirectN4.S4_A4_set
          exact List.mem_toFinset.mpr hσ4L),
        rfl⟩

def tailFrom4 (n : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 4 ≤ i.1)

theorem tailFrom4_disjoint_castLEEmb {n : Nat} (h : 4 ≤ n) :
    ∀ i ∈ tailFrom4 n, i ∉ Set.range (Fin.castLEEmb h) := by
  intro i hi
  simp only [tailFrom4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rintro ⟨j, rfl⟩
  have hge : 4 ≤ (j : Nat) := by
    simpa using hi
  exact (Nat.not_le_of_gt j.isLt) hge

theorem embeddedA4Subgroup_le_evenFixingSubgroup {n : Nat} (h : 4 ≤ n)
    {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, i ∉ Set.range (Fin.castLEEmb h)) :
    embeddedA4Subgroup h ≤ evenFixingSubgroup n T := by
  intro σ hσ
  change σ ∈ evenFixingSet n T
  exact embeddedA4Set_subset_evenFixingSet (n := n) (h := h) (T := T) hT
    ((mem_embeddedA4Subgroup_iff h σ).mp hσ)

theorem embeddedA4Subgroup_le_alternatingNaturalSubgroup {n : Nat} (h : 4 ≤ n) :
    embeddedA4Subgroup h ≤ alternatingNaturalSubgroup n := by
  intro σ hσ
  exact evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := n) (T := tailFrom4 n)
    (embeddedA4Subgroup_le_evenFixingSubgroup h
      (tailFrom4_disjoint_castLEEmb h) hσ)

theorem embeddedS4Swap01_not_mem_evenFixingSubgroup {n : Nat} (h : 4 ≤ n)
    {T : Finset (Fin n)} :
    embeddedS4Swap01 h ∉ evenFixingSubgroup n T := by
  intro hτ
  exact embeddedS4Swap01_not_mem_alternating (n := n) h
    (evenFixingSubgroup_le_alternatingNaturalSubgroup (n := n) (T := T) hτ)

theorem isGMap_embeddedA4Subgroup_implies_swap01_mem_Sym {n : Nat}
    (h : 4 ≤ n) {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (embeddedA4Subgroup h) f) :
    embeddedS4Swap01 h ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := embeddedA4Subgroup h)
    (S := embeddedA4Set n h)
    (τ := embeddedS4Swap01 h)
    (mem_embeddedA4Subgroup_iff h)
    (embeddedA4_swap01_aux h)
    hf

theorem isGMap_A_n_natural_implies_swap01_mem_Sym
    (n : Nat) (hn : 4 ≤ n) {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap (A_n_natural_subgroup : Subgroup (Equiv.Perm (Fin n))) f) :
    embeddedS4Swap01 hn ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    (embeddedA4Subgroup_le_alternatingNaturalSubgroup hn)
    (fun hf => isGMap_embeddedA4Subgroup_implies_swap01_mem_Sym hn hf)
    hf

theorem not_representable_A_n_natural_of_ge_four
    (n : Nat) (hn : 4 ≤ n) :
    ¬ Representable (A_n_natural_subgroup : Subgroup (Equiv.Perm (Fin n))) :=
  not_representable_of_subgroup_forced_swap
    (embeddedA4Subgroup_le_alternatingNaturalSubgroup hn)
    (fun hf => isGMap_embeddedA4Subgroup_implies_swap01_mem_Sym hn hf)
    (embeddedS4Swap01_not_mem_alternating (n := n) hn)

theorem not_representable_evenFixingSubgroup_of_embeddedA4 {n : Nat}
    (h : 4 ≤ n) {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, i ∉ Set.range (Fin.castLEEmb h)) :
    ¬ Representable (evenFixingSubgroup n T) :=
  not_representable_of_subgroup_forced_swap
    (embeddedA4Subgroup_le_evenFixingSubgroup h hT)
    (fun hf => isGMap_embeddedA4Subgroup_implies_swap01_mem_Sym h hf)
    (embeddedS4Swap01_not_mem_evenFixingSubgroup h)

/-! ## Degree 13 -/

def S13_swap01_alt : S13Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 13)

abbrev A13_natural_subgroup : Subgroup S13Perm :=
  alternatingNaturalSubgroup 13

def A4_pointStabilizer_n13_subgroup : Subgroup S13Perm :=
  evenFixingSubgroup 13 (tailFrom4 13)

theorem A4_pointStabilizer_n13_le_A13_natural :
    A4_pointStabilizer_n13_subgroup ≤ A13_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 13) (T := tailFrom4 13)

theorem S13_swap01_not_mem_A13_natural :
    S13_swap01_alt ∉ A13_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 13) (by decide : 4 ≤ 13)

theorem S13_swap01_not_mem_A4_pointStabilizer_n13 :
    S13_swap01_alt ∉ A4_pointStabilizer_n13_subgroup :=
  embeddedS4Swap01_not_mem_evenFixingSubgroup (n := 13) (by decide : 4 ≤ 13)

theorem not_representable_A4_pointStabilizer_n13 :
    ¬ Representable A4_pointStabilizer_n13_subgroup :=
  not_representable_evenFixingSubgroup_of_embeddedA4
    (n := 13) (by decide : 4 ≤ 13)
    (T := tailFrom4 13)
    (tailFrom4_disjoint_castLEEmb (by decide : 4 ≤ 13))

theorem not_representable_A13_natural :
    ¬ Representable A13_natural_subgroup :=
  not_representable_A_n_natural_of_ge_four 13 (by decide)

/-! ## Degree 14 -/

def S14_swap01_alt : S14Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 14)

abbrev A14_natural_subgroup : Subgroup S14Perm :=
  alternatingNaturalSubgroup 14

def A4_pointStabilizer_n14_subgroup : Subgroup S14Perm :=
  evenFixingSubgroup 14 (tailFrom4 14)

theorem A4_pointStabilizer_n14_le_A14_natural :
    A4_pointStabilizer_n14_subgroup ≤ A14_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 14) (T := tailFrom4 14)

theorem S14_swap01_not_mem_A14_natural :
    S14_swap01_alt ∉ A14_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 14) (by decide : 4 ≤ 14)

theorem S14_swap01_not_mem_A4_pointStabilizer_n14 :
    S14_swap01_alt ∉ A4_pointStabilizer_n14_subgroup :=
  embeddedS4Swap01_not_mem_evenFixingSubgroup (n := 14) (by decide : 4 ≤ 14)

theorem not_representable_A4_pointStabilizer_n14 :
    ¬ Representable A4_pointStabilizer_n14_subgroup :=
  not_representable_evenFixingSubgroup_of_embeddedA4
    (n := 14) (by decide : 4 ≤ 14)
    (T := tailFrom4 14)
    (tailFrom4_disjoint_castLEEmb (by decide : 4 ≤ 14))

theorem not_representable_A14_natural :
    ¬ Representable A14_natural_subgroup :=
  not_representable_A_n_natural_of_ge_four 14 (by decide)

/-! ## Degree 15 -/

def S15_swap01_alt : S15Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 15)

abbrev A15_natural_subgroup : Subgroup S15Perm :=
  alternatingNaturalSubgroup 15

def A4_pointStabilizer_n15_subgroup : Subgroup S15Perm :=
  evenFixingSubgroup 15 (tailFrom4 15)

theorem A4_pointStabilizer_n15_le_A15_natural :
    A4_pointStabilizer_n15_subgroup ≤ A15_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 15) (T := tailFrom4 15)

theorem S15_swap01_not_mem_A15_natural :
    S15_swap01_alt ∉ A15_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 15) (by decide : 4 ≤ 15)

theorem S15_swap01_not_mem_A4_pointStabilizer_n15 :
    S15_swap01_alt ∉ A4_pointStabilizer_n15_subgroup :=
  embeddedS4Swap01_not_mem_evenFixingSubgroup (n := 15) (by decide : 4 ≤ 15)

theorem not_representable_A4_pointStabilizer_n15 :
    ¬ Representable A4_pointStabilizer_n15_subgroup :=
  not_representable_evenFixingSubgroup_of_embeddedA4
    (n := 15) (by decide : 4 ≤ 15)
    (T := tailFrom4 15)
    (tailFrom4_disjoint_castLEEmb (by decide : 4 ≤ 15))

theorem not_representable_A15_natural :
    ¬ Representable A15_natural_subgroup :=
  not_representable_A_n_natural_of_ge_four 15 (by decide)

/-! ## Degree 16 -/

def S16_swap01_alt : S16Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 16)

abbrev A16_natural_subgroup : Subgroup S16Perm :=
  alternatingNaturalSubgroup 16

def A4_pointStabilizer_n16_subgroup : Subgroup S16Perm :=
  evenFixingSubgroup 16 (tailFrom4 16)

theorem A4_pointStabilizer_n16_le_A16_natural :
    A4_pointStabilizer_n16_subgroup ≤ A16_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 16) (T := tailFrom4 16)

theorem S16_swap01_not_mem_A16_natural :
    S16_swap01_alt ∉ A16_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 16) (by decide : 4 ≤ 16)

theorem S16_swap01_not_mem_A4_pointStabilizer_n16 :
    S16_swap01_alt ∉ A4_pointStabilizer_n16_subgroup :=
  embeddedS4Swap01_not_mem_evenFixingSubgroup (n := 16) (by decide : 4 ≤ 16)

theorem not_representable_A4_pointStabilizer_n16 :
    ¬ Representable A4_pointStabilizer_n16_subgroup :=
  not_representable_evenFixingSubgroup_of_embeddedA4
    (n := 16) (by decide : 4 ≤ 16)
    (T := tailFrom4 16)
    (tailFrom4_disjoint_castLEEmb (by decide : 4 ≤ 16))

theorem not_representable_A16_natural :
    ¬ Representable A16_natural_subgroup :=
  not_representable_A_n_natural_of_ge_four 16 (by decide)

end PermGroupBoolean.Q2nono
