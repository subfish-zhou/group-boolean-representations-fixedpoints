import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree
import Mathlib.Logic.Equiv.Fintype

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-!
# Higher-degree non-representable alternating obstructions, n = 9..12

This file continues `NotRepresentable_HigherDegree.lean`.  Instead of asking
`native_decide` to enumerate all permutations in the ambient `Sₙ`, it embeds
the already-audited `A₄ ≤ S₄` forcing list into the first four coordinates of
`Sₙ`.  The only native audits below are over that 12-element list.
-/

abbrev S9Perm := Equiv.Perm (Fin 9)
abbrev S10Perm := Equiv.Perm (Fin 10)
abbrev S11Perm := Equiv.Perm (Fin 11)
abbrev S12Perm := Equiv.Perm (Fin 12)

/-! ## Embedded `A₄` forcing subgroup -/

def embeddedS4Perm {n : Nat} (h : 4 ≤ n) (σ : S4Perm) : ConcretePerm n :=
  σ.viaFintypeEmbedding (Fin.castLEEmb h)

@[simp] theorem embeddedS4Perm_apply_castLE {n : Nat} (h : 4 ≤ n)
    (σ : S4Perm) (i : Fin 4) :
    embeddedS4Perm h σ ((Fin.castLEEmb h) i) =
      (Fin.castLEEmb h) (σ i) := by
  simpa [embeddedS4Perm] using
    Equiv.Perm.viaFintypeEmbedding_apply_image (e := σ)
      (f := Fin.castLEEmb h) i

@[simp] theorem embeddedS4Perm_apply_finCastLE {n : Nat} (h : 4 ≤ n)
    (σ : S4Perm) (i : Fin 4) :
    embeddedS4Perm h σ (Fin.castLE h i) = Fin.castLE h (σ i) :=
  embeddedS4Perm_apply_castLE h σ i

def embeddedS4Swap01 {n : Nat} (h : 4 ≤ n) : ConcretePerm n :=
  embeddedS4Perm h DirectN4.S4_swap01

def embeddedA4List (n : Nat) (h : 4 ≤ n) : List (ConcretePerm n) :=
  DirectN4.S4_A4_list.map (embeddedS4Perm h)

def embeddedA4Set (n : Nat) (h : 4 ≤ n) : Finset (ConcretePerm n) :=
  (embeddedA4List n h).toFinset

theorem embeddedA4Set_mem_of_mem {n : Nat} {h : 4 ≤ n} {σ : S4Perm}
    (hσ : σ ∈ DirectN4.S4_A4_set) :
    embeddedS4Perm h σ ∈ embeddedA4Set n h := by
  change embeddedS4Perm h σ ∈
    (DirectN4.S4_A4_list.map (embeddedS4Perm h)).toFinset
  exact List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨σ, List.mem_toFinset.mp hσ, rfl⟩)

theorem DirectN4_S4_A4_set_subset_alternatingSet :
    ∀ σ : S4Perm, σ ∈ DirectN4.S4_A4_set → σ ∈ alternatingSet 4 := by
  native_decide

theorem DirectN4_S4_A4_set_sign {σ : S4Perm}
    (hσ : σ ∈ DirectN4.S4_A4_set) :
    Equiv.Perm.sign σ = 1 := by
  have hAlt := DirectN4_S4_A4_set_subset_alternatingSet σ hσ
  simpa [alternatingSet] using hAlt

def first4Seq {n : Nat} (h : 4 ≤ n) (x : BoolSeq n) : BoolSeq 4 :=
  fun i => x ((Fin.castLEEmb h) i)

@[simp] theorem first4Seq_rightAct_embedded {n : Nat} (h : 4 ≤ n)
    (x : BoolSeq n) (σ : S4Perm) :
    first4Seq h (x.rightAct (embeddedS4Perm h σ)) =
      (first4Seq h x).rightAct σ := by
  funext i
  change x (embeddedS4Perm h σ (Fin.castLE h i)) = x (Fin.castLE h (σ i))
  rw [embeddedS4Perm_apply_finCastLE]

theorem rightAct_embedded_eq_iff_first4 {n : Nat} (h : 4 ≤ n)
    (x : BoolSeq n) (σ : S4Perm) :
    x.rightAct (embeddedS4Perm h σ) = x ↔
      (first4Seq h x).rightAct σ = first4Seq h x := by
  constructor
  · intro hx
    funext i
    have hcoord := congrFun hx (Fin.castLE h i)
    change x (embeddedS4Perm h σ (Fin.castLE h i)) = x (Fin.castLE h i) at hcoord
    rw [embeddedS4Perm_apply_finCastLE] at hcoord
    simpa [first4Seq, BoolSeq.rightAct] using hcoord
  · intro hx
    funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun hx j
      change x (embeddedS4Perm h σ (Fin.castLE h j)) = x (Fin.castLE h j)
      rw [embeddedS4Perm_apply_finCastLE]
      simpa [first4Seq, BoolSeq.rightAct] using hcoord
    · have hfix :
          embeddedS4Perm h σ i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := σ) (f := Fin.castLEEmb h) hi
      simp [BoolSeq.rightAct, hfix]

theorem embeddedA4_swap01_aux {n : Nat} (h : 4 ≤ n) (x : BoolSeq n) :
    ∃ a : {a : ConcretePerm n // a ∈ embeddedA4Set n h},
      x.rightAct (embeddedS4Swap01 h) = x.rightAct (a : ConcretePerm n) ∧
      ∀ y : BoolSeq n,
        (∀ γ : {γ : ConcretePerm n // γ ∈ embeddedA4Set n h},
          x.rightAct (γ : ConcretePerm n) = x →
            y.rightAct (γ : ConcretePerm n) = y) →
        y.rightAct (a : ConcretePerm n) = y.rightAct (embeddedS4Swap01 h) := by
  let x4 : BoolSeq 4 := first4Seq h x
  rcases DirectN4.S4_A4_swap01_aux x4 with ⟨a4, hxa4, hstab4⟩
  refine ⟨⟨embeddedS4Perm h (a4 : S4Perm),
    embeddedA4Set_mem_of_mem (n := n) (h := h) a4.property⟩, ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun hxa4 j
      change
        x (embeddedS4Perm h DirectN4.S4_swap01 (Fin.castLE h j)) =
          x (embeddedS4Perm h (a4 : S4Perm) (Fin.castLE h j))
      rw [embeddedS4Perm_apply_finCastLE, embeddedS4Perm_apply_finCastLE]
      simpa [x4, first4Seq, BoolSeq.rightAct] using hcoord
    · have hswap :
          embeddedS4Swap01 h i = i := by
        simpa [embeddedS4Swap01, embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := DirectN4.S4_swap01) (f := Fin.castLEEmb h) hi
      have ha :
          embeddedS4Perm h (a4 : S4Perm) i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := (a4 : S4Perm)) (f := Fin.castLEEmb h) hi
      simp [BoolSeq.rightAct, hswap, ha]
  · intro y hy
    let y4 : BoolSeq 4 := first4Seq h y
    have hy4 :
        ∀ γ : {γ : S4Perm // γ ∈ DirectN4.S4_A4_set},
          x4.rightAct (γ : S4Perm) = x4 →
            y4.rightAct (γ : S4Perm) = y4 := by
      intro γ hxγ
      have hγmem :
          embeddedS4Perm h (γ : S4Perm) ∈ embeddedA4Set n h :=
        embeddedA4Set_mem_of_mem (n := n) (h := h) γ.property
      have hxemb :
          x.rightAct (embeddedS4Perm h (γ : S4Perm)) = x :=
        (rightAct_embedded_eq_iff_first4 h x (γ : S4Perm)).mpr
          (by simpa [x4] using hxγ)
      have hyemb := hy
        ⟨embeddedS4Perm h (γ : S4Perm), hγmem⟩ hxemb
      exact (rightAct_embedded_eq_iff_first4 h y (γ : S4Perm)).mp
        (by simpa using hyemb)
    have h4 := hstab4 y4 hy4
    funext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb h)
    · rcases hi with ⟨j, rfl⟩
      have hcoord := congrFun h4 j
      change
        y (embeddedS4Perm h (a4 : S4Perm) (Fin.castLE h j)) =
          y (embeddedS4Perm h DirectN4.S4_swap01 (Fin.castLE h j))
      rw [embeddedS4Perm_apply_finCastLE, embeddedS4Perm_apply_finCastLE]
      simpa [y4, first4Seq, BoolSeq.rightAct] using hcoord
    · have hswap :
          embeddedS4Swap01 h i = i := by
        simpa [embeddedS4Swap01, embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := DirectN4.S4_swap01) (f := Fin.castLEEmb h) hi
      have ha :
          embeddedS4Perm h (a4 : S4Perm) i = i := by
        simpa [embeddedS4Perm] using
          Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
            (e := (a4 : S4Perm)) (f := Fin.castLEEmb h) hi
      simp [BoolSeq.rightAct, hswap, ha]

theorem embeddedA4Set_subset_evenFixingSet {n : Nat} (h : 4 ≤ n)
    {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, i ∉ Set.range (Fin.castLEEmb h)) :
    ∀ {σ : ConcretePerm n}, σ ∈ embeddedA4Set n h → σ ∈ evenFixingSet n T := by
  intro σ hσ
  change σ ∈ (embeddedA4List n h).toFinset at hσ
  rw [embeddedA4List] at hσ
  rcases List.mem_map.mp (List.mem_toFinset.mp hσ) with ⟨σ4, hσ4L, rfl⟩
  simp only [evenFixingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro i hi
    have hfix :
        embeddedS4Perm h σ4 i = i := by
      simpa [embeddedS4Perm] using
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
          (e := σ4) (f := Fin.castLEEmb h) (hT i hi)
    exact hfix
  · have hσ4set : σ4 ∈ DirectN4.S4_A4_set :=
      List.mem_toFinset.mpr hσ4L
    simp [embeddedS4Perm, DirectN4_S4_A4_set_sign hσ4set]

theorem embeddedS4Swap01_not_mem_alternating {n : Nat} (h : 4 ≤ n) :
    embeddedS4Swap01 h ∉ alternatingNaturalSubgroup n := by
  change embeddedS4Swap01 h ∉ alternatingSet n
  simp [alternatingSet, embeddedS4Swap01, embeddedS4Perm]
  native_decide

/-! ## Degree 9 -/

def S9_swap01_alt : S9Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 9)

abbrev A9_natural_subgroup : Subgroup S9Perm :=
  alternatingNaturalSubgroup 9

def A4_forcing_n9_subgroup : Subgroup S9Perm :=
  concreteSubgroupOfFinset (embeddedA4Set 9 (by decide : 4 ≤ 9))
    (by native_decide)
    (concrete_mul_mem_of_list_audit (embeddedA4List 9 (by decide : 4 ≤ 9))
      (by native_decide))
    (concrete_inv_mem_of_list_audit (embeddedA4List 9 (by decide : 4 ≤ 9))
      (by native_decide))

def A4_pointStabilizer_n9_subgroup : Subgroup S9Perm :=
  evenFixingSubgroup 9
    ({(4 : Fin 9), (5 : Fin 9), (6 : Fin 9), (7 : Fin 9), (8 : Fin 9)} :
      Finset (Fin 9))

def A5_pointStabilizer_n9_subgroup : Subgroup S9Perm :=
  evenFixingSubgroup 9
    ({(5 : Fin 9), (6 : Fin 9), (7 : Fin 9), (8 : Fin 9)} : Finset (Fin 9))

theorem isGMap_A4_forcing_n9_implies_swap01_mem_Sym
    {f : BoolSeq 9 → BoolSeq 9}
    (hf : IsGMap A4_forcing_n9_subgroup f) :
    S9_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_forcing_n9_subgroup)
    (S := embeddedA4Set 9 (by decide : 4 ≤ 9))
    (τ := S9_swap01_alt)
    (by intro σ; rfl)
    (embeddedA4_swap01_aux (by decide : 4 ≤ 9))
    hf

theorem A4_forcing_n9_le_A4_pointStabilizer_n9 :
    A4_forcing_n9_subgroup ≤ A4_pointStabilizer_n9_subgroup := by
  intro σ hσ
  exact embeddedA4Set_subset_evenFixingSet
    (n := 9) (h := (by decide : 4 ≤ 9))
    (T := ({(4 : Fin 9), (5 : Fin 9), (6 : Fin 9), (7 : Fin 9),
      (8 : Fin 9)} : Finset (Fin 9)))
    (by
      intro i hi
      rintro ⟨j, rfl⟩
      fin_cases j <;> simp at hi)
    hσ

theorem A4_pointStabilizer_n9_le_A5_pointStabilizer_n9 :
    A4_pointStabilizer_n9_subgroup ≤ A5_pointStabilizer_n9_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 9)
    (T := ({(4 : Fin 9), (5 : Fin 9), (6 : Fin 9), (7 : Fin 9),
      (8 : Fin 9)} : Finset (Fin 9)))
    (U := ({(5 : Fin 9), (6 : Fin 9), (7 : Fin 9), (8 : Fin 9)} :
      Finset (Fin 9)))
    (by decide)

theorem A4_pointStabilizer_n9_le_A9_natural :
    A4_pointStabilizer_n9_subgroup ≤ A9_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 9)
    (T := ({(4 : Fin 9), (5 : Fin 9), (6 : Fin 9), (7 : Fin 9),
      (8 : Fin 9)} : Finset (Fin 9)))

theorem A5_pointStabilizer_n9_le_A9_natural :
    A5_pointStabilizer_n9_subgroup ≤ A9_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 9)
    (T := ({(5 : Fin 9), (6 : Fin 9), (7 : Fin 9), (8 : Fin 9)} :
      Finset (Fin 9)))

theorem A4_forcing_n9_le_A5_pointStabilizer_n9 :
    A4_forcing_n9_subgroup ≤ A5_pointStabilizer_n9_subgroup :=
  le_trans A4_forcing_n9_le_A4_pointStabilizer_n9
    A4_pointStabilizer_n9_le_A5_pointStabilizer_n9

theorem A4_forcing_n9_le_A9_natural :
    A4_forcing_n9_subgroup ≤ A9_natural_subgroup :=
  le_trans A4_forcing_n9_le_A4_pointStabilizer_n9
    A4_pointStabilizer_n9_le_A9_natural

theorem S9_swap01_not_mem_A9_natural :
    S9_swap01_alt ∉ A9_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 9) (by decide : 4 ≤ 9)

theorem S9_swap01_not_mem_A4_pointStabilizer_n9 :
    S9_swap01_alt ∉ A4_pointStabilizer_n9_subgroup := by
  intro h
  exact S9_swap01_not_mem_A9_natural (A4_pointStabilizer_n9_le_A9_natural h)

theorem S9_swap01_not_mem_A5_pointStabilizer_n9 :
    S9_swap01_alt ∉ A5_pointStabilizer_n9_subgroup := by
  intro h
  exact S9_swap01_not_mem_A9_natural (A5_pointStabilizer_n9_le_A9_natural h)

theorem isGMap_A4_pointStabilizer_n9_implies_swap01_mem_Sym
    {f : BoolSeq 9 → BoolSeq 9}
    (hf : IsGMap A4_pointStabilizer_n9_subgroup f) :
    S9_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n9_le_A4_pointStabilizer_n9
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A5_pointStabilizer_n9_implies_swap01_mem_Sym
    {f : BoolSeq 9 → BoolSeq 9}
    (hf : IsGMap A5_pointStabilizer_n9_subgroup f) :
    S9_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n9_le_A5_pointStabilizer_n9
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A9_natural_implies_swap01_mem_Sym
    {f : BoolSeq 9 → BoolSeq 9}
    (hf : IsGMap A9_natural_subgroup f) :
    S9_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n9_le_A9_natural
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    hf

theorem not_representable_A4_pointStabilizer_n9 :
    ¬ Representable A4_pointStabilizer_n9_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n9_le_A4_pointStabilizer_n9
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    S9_swap01_not_mem_A4_pointStabilizer_n9

theorem not_representable_A5_pointStabilizer_n9 :
    ¬ Representable A5_pointStabilizer_n9_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n9_le_A5_pointStabilizer_n9
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    S9_swap01_not_mem_A5_pointStabilizer_n9

theorem not_representable_A9_natural :
    ¬ Representable A9_natural_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n9_le_A9_natural
    (fun hf => isGMap_A4_forcing_n9_implies_swap01_mem_Sym hf)
    S9_swap01_not_mem_A9_natural

/-! ## Degree 10 -/

def S10_swap01_alt : S10Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 10)

abbrev A10_natural_subgroup : Subgroup S10Perm :=
  alternatingNaturalSubgroup 10

def A4_forcing_n10_subgroup : Subgroup S10Perm :=
  concreteSubgroupOfFinset (embeddedA4Set 10 (by decide : 4 ≤ 10))
    (by native_decide)
    (concrete_mul_mem_of_list_audit (embeddedA4List 10 (by decide : 4 ≤ 10))
      (by native_decide))
    (concrete_inv_mem_of_list_audit (embeddedA4List 10 (by decide : 4 ≤ 10))
      (by native_decide))

def A4_pointStabilizer_n10_subgroup : Subgroup S10Perm :=
  evenFixingSubgroup 10
    ({(4 : Fin 10), (5 : Fin 10), (6 : Fin 10), (7 : Fin 10), (8 : Fin 10),
      (9 : Fin 10)} : Finset (Fin 10))

def A5_pointStabilizer_n10_subgroup : Subgroup S10Perm :=
  evenFixingSubgroup 10
    ({(5 : Fin 10), (6 : Fin 10), (7 : Fin 10), (8 : Fin 10), (9 : Fin 10)} :
      Finset (Fin 10))

theorem isGMap_A4_forcing_n10_implies_swap01_mem_Sym
    {f : BoolSeq 10 → BoolSeq 10}
    (hf : IsGMap A4_forcing_n10_subgroup f) :
    S10_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_forcing_n10_subgroup)
    (S := embeddedA4Set 10 (by decide : 4 ≤ 10))
    (τ := S10_swap01_alt)
    (by intro σ; rfl)
    (embeddedA4_swap01_aux (by decide : 4 ≤ 10))
    hf

theorem A4_forcing_n10_le_A4_pointStabilizer_n10 :
    A4_forcing_n10_subgroup ≤ A4_pointStabilizer_n10_subgroup := by
  intro σ hσ
  exact embeddedA4Set_subset_evenFixingSet
    (n := 10) (h := (by decide : 4 ≤ 10))
    (T := ({(4 : Fin 10), (5 : Fin 10), (6 : Fin 10), (7 : Fin 10),
      (8 : Fin 10), (9 : Fin 10)} : Finset (Fin 10)))
    (by
      intro i hi
      rintro ⟨j, rfl⟩
      fin_cases j <;> simp at hi)
    hσ

theorem A4_pointStabilizer_n10_le_A5_pointStabilizer_n10 :
    A4_pointStabilizer_n10_subgroup ≤ A5_pointStabilizer_n10_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 10)
    (T := ({(4 : Fin 10), (5 : Fin 10), (6 : Fin 10), (7 : Fin 10),
      (8 : Fin 10), (9 : Fin 10)} : Finset (Fin 10)))
    (U := ({(5 : Fin 10), (6 : Fin 10), (7 : Fin 10), (8 : Fin 10),
      (9 : Fin 10)} : Finset (Fin 10)))
    (by decide)

theorem A4_pointStabilizer_n10_le_A10_natural :
    A4_pointStabilizer_n10_subgroup ≤ A10_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 10)
    (T := ({(4 : Fin 10), (5 : Fin 10), (6 : Fin 10), (7 : Fin 10),
      (8 : Fin 10), (9 : Fin 10)} : Finset (Fin 10)))

theorem A5_pointStabilizer_n10_le_A10_natural :
    A5_pointStabilizer_n10_subgroup ≤ A10_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 10)
    (T := ({(5 : Fin 10), (6 : Fin 10), (7 : Fin 10), (8 : Fin 10),
      (9 : Fin 10)} : Finset (Fin 10)))

theorem A4_forcing_n10_le_A5_pointStabilizer_n10 :
    A4_forcing_n10_subgroup ≤ A5_pointStabilizer_n10_subgroup :=
  le_trans A4_forcing_n10_le_A4_pointStabilizer_n10
    A4_pointStabilizer_n10_le_A5_pointStabilizer_n10

theorem A4_forcing_n10_le_A10_natural :
    A4_forcing_n10_subgroup ≤ A10_natural_subgroup :=
  le_trans A4_forcing_n10_le_A4_pointStabilizer_n10
    A4_pointStabilizer_n10_le_A10_natural

theorem S10_swap01_not_mem_A10_natural :
    S10_swap01_alt ∉ A10_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 10) (by decide : 4 ≤ 10)

theorem S10_swap01_not_mem_A4_pointStabilizer_n10 :
    S10_swap01_alt ∉ A4_pointStabilizer_n10_subgroup := by
  intro h
  exact S10_swap01_not_mem_A10_natural (A4_pointStabilizer_n10_le_A10_natural h)

theorem S10_swap01_not_mem_A5_pointStabilizer_n10 :
    S10_swap01_alt ∉ A5_pointStabilizer_n10_subgroup := by
  intro h
  exact S10_swap01_not_mem_A10_natural (A5_pointStabilizer_n10_le_A10_natural h)

theorem isGMap_A4_pointStabilizer_n10_implies_swap01_mem_Sym
    {f : BoolSeq 10 → BoolSeq 10}
    (hf : IsGMap A4_pointStabilizer_n10_subgroup f) :
    S10_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n10_le_A4_pointStabilizer_n10
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A5_pointStabilizer_n10_implies_swap01_mem_Sym
    {f : BoolSeq 10 → BoolSeq 10}
    (hf : IsGMap A5_pointStabilizer_n10_subgroup f) :
    S10_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n10_le_A5_pointStabilizer_n10
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A10_natural_implies_swap01_mem_Sym
    {f : BoolSeq 10 → BoolSeq 10}
    (hf : IsGMap A10_natural_subgroup f) :
    S10_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n10_le_A10_natural
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    hf

theorem not_representable_A4_pointStabilizer_n10 :
    ¬ Representable A4_pointStabilizer_n10_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n10_le_A4_pointStabilizer_n10
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    S10_swap01_not_mem_A4_pointStabilizer_n10

theorem not_representable_A5_pointStabilizer_n10 :
    ¬ Representable A5_pointStabilizer_n10_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n10_le_A5_pointStabilizer_n10
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    S10_swap01_not_mem_A5_pointStabilizer_n10

theorem not_representable_A10_natural :
    ¬ Representable A10_natural_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n10_le_A10_natural
    (fun hf => isGMap_A4_forcing_n10_implies_swap01_mem_Sym hf)
    S10_swap01_not_mem_A10_natural

/-! ## Degree 11 -/

def S11_swap01_alt : S11Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 11)

abbrev A11_natural_subgroup : Subgroup S11Perm :=
  alternatingNaturalSubgroup 11

def A4_forcing_n11_subgroup : Subgroup S11Perm :=
  concreteSubgroupOfFinset (embeddedA4Set 11 (by decide : 4 ≤ 11))
    (by native_decide)
    (concrete_mul_mem_of_list_audit (embeddedA4List 11 (by decide : 4 ≤ 11))
      (by native_decide))
    (concrete_inv_mem_of_list_audit (embeddedA4List 11 (by decide : 4 ≤ 11))
      (by native_decide))

def A4_pointStabilizer_n11_subgroup : Subgroup S11Perm :=
  evenFixingSubgroup 11
    ({(4 : Fin 11), (5 : Fin 11), (6 : Fin 11), (7 : Fin 11), (8 : Fin 11),
      (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11))

def A5_pointStabilizer_n11_subgroup : Subgroup S11Perm :=
  evenFixingSubgroup 11
    ({(5 : Fin 11), (6 : Fin 11), (7 : Fin 11), (8 : Fin 11), (9 : Fin 11),
      (10 : Fin 11)} : Finset (Fin 11))

theorem isGMap_A4_forcing_n11_implies_swap01_mem_Sym
    {f : BoolSeq 11 → BoolSeq 11}
    (hf : IsGMap A4_forcing_n11_subgroup f) :
    S11_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_forcing_n11_subgroup)
    (S := embeddedA4Set 11 (by decide : 4 ≤ 11))
    (τ := S11_swap01_alt)
    (by intro σ; rfl)
    (embeddedA4_swap01_aux (by decide : 4 ≤ 11))
    hf

theorem A4_forcing_n11_le_A4_pointStabilizer_n11 :
    A4_forcing_n11_subgroup ≤ A4_pointStabilizer_n11_subgroup := by
  intro σ hσ
  exact embeddedA4Set_subset_evenFixingSet
    (n := 11) (h := (by decide : 4 ≤ 11))
    (T := ({(4 : Fin 11), (5 : Fin 11), (6 : Fin 11), (7 : Fin 11),
      (8 : Fin 11), (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11)))
    (by
      intro i hi
      rintro ⟨j, rfl⟩
      fin_cases j <;> simp at hi)
    hσ

theorem A4_pointStabilizer_n11_le_A5_pointStabilizer_n11 :
    A4_pointStabilizer_n11_subgroup ≤ A5_pointStabilizer_n11_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 11)
    (T := ({(4 : Fin 11), (5 : Fin 11), (6 : Fin 11), (7 : Fin 11),
      (8 : Fin 11), (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11)))
    (U := ({(5 : Fin 11), (6 : Fin 11), (7 : Fin 11), (8 : Fin 11),
      (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11)))
    (by decide)

theorem A4_pointStabilizer_n11_le_A11_natural :
    A4_pointStabilizer_n11_subgroup ≤ A11_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 11)
    (T := ({(4 : Fin 11), (5 : Fin 11), (6 : Fin 11), (7 : Fin 11),
      (8 : Fin 11), (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11)))

theorem A5_pointStabilizer_n11_le_A11_natural :
    A5_pointStabilizer_n11_subgroup ≤ A11_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 11)
    (T := ({(5 : Fin 11), (6 : Fin 11), (7 : Fin 11), (8 : Fin 11),
      (9 : Fin 11), (10 : Fin 11)} : Finset (Fin 11)))

theorem A4_forcing_n11_le_A5_pointStabilizer_n11 :
    A4_forcing_n11_subgroup ≤ A5_pointStabilizer_n11_subgroup :=
  le_trans A4_forcing_n11_le_A4_pointStabilizer_n11
    A4_pointStabilizer_n11_le_A5_pointStabilizer_n11

theorem A4_forcing_n11_le_A11_natural :
    A4_forcing_n11_subgroup ≤ A11_natural_subgroup :=
  le_trans A4_forcing_n11_le_A4_pointStabilizer_n11
    A4_pointStabilizer_n11_le_A11_natural

theorem S11_swap01_not_mem_A11_natural :
    S11_swap01_alt ∉ A11_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 11) (by decide : 4 ≤ 11)

theorem S11_swap01_not_mem_A4_pointStabilizer_n11 :
    S11_swap01_alt ∉ A4_pointStabilizer_n11_subgroup := by
  intro h
  exact S11_swap01_not_mem_A11_natural (A4_pointStabilizer_n11_le_A11_natural h)

theorem S11_swap01_not_mem_A5_pointStabilizer_n11 :
    S11_swap01_alt ∉ A5_pointStabilizer_n11_subgroup := by
  intro h
  exact S11_swap01_not_mem_A11_natural (A5_pointStabilizer_n11_le_A11_natural h)

theorem isGMap_A4_pointStabilizer_n11_implies_swap01_mem_Sym
    {f : BoolSeq 11 → BoolSeq 11}
    (hf : IsGMap A4_pointStabilizer_n11_subgroup f) :
    S11_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n11_le_A4_pointStabilizer_n11
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A5_pointStabilizer_n11_implies_swap01_mem_Sym
    {f : BoolSeq 11 → BoolSeq 11}
    (hf : IsGMap A5_pointStabilizer_n11_subgroup f) :
    S11_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n11_le_A5_pointStabilizer_n11
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A11_natural_implies_swap01_mem_Sym
    {f : BoolSeq 11 → BoolSeq 11}
    (hf : IsGMap A11_natural_subgroup f) :
    S11_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n11_le_A11_natural
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    hf

theorem not_representable_A4_pointStabilizer_n11 :
    ¬ Representable A4_pointStabilizer_n11_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n11_le_A4_pointStabilizer_n11
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    S11_swap01_not_mem_A4_pointStabilizer_n11

theorem not_representable_A5_pointStabilizer_n11 :
    ¬ Representable A5_pointStabilizer_n11_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n11_le_A5_pointStabilizer_n11
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    S11_swap01_not_mem_A5_pointStabilizer_n11

theorem not_representable_A11_natural :
    ¬ Representable A11_natural_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n11_le_A11_natural
    (fun hf => isGMap_A4_forcing_n11_implies_swap01_mem_Sym hf)
    S11_swap01_not_mem_A11_natural

/-! ## Degree 12 -/

def S12_swap01_alt : S12Perm :=
  embeddedS4Swap01 (by decide : 4 ≤ 12)

abbrev A12_natural_subgroup : Subgroup S12Perm :=
  alternatingNaturalSubgroup 12

def A4_forcing_n12_subgroup : Subgroup S12Perm :=
  concreteSubgroupOfFinset (embeddedA4Set 12 (by decide : 4 ≤ 12))
    (by native_decide)
    (concrete_mul_mem_of_list_audit (embeddedA4List 12 (by decide : 4 ≤ 12))
      (by native_decide))
    (concrete_inv_mem_of_list_audit (embeddedA4List 12 (by decide : 4 ≤ 12))
      (by native_decide))

def A4_pointStabilizer_n12_subgroup : Subgroup S12Perm :=
  evenFixingSubgroup 12
    ({(4 : Fin 12), (5 : Fin 12), (6 : Fin 12), (7 : Fin 12), (8 : Fin 12),
      (9 : Fin 12), (10 : Fin 12), (11 : Fin 12)} : Finset (Fin 12))

theorem isGMap_A4_forcing_n12_implies_swap01_mem_Sym
    {f : BoolSeq 12 → BoolSeq 12}
    (hf : IsGMap A4_forcing_n12_subgroup f) :
    S12_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_forcing_n12_subgroup)
    (S := embeddedA4Set 12 (by decide : 4 ≤ 12))
    (τ := S12_swap01_alt)
    (by intro σ; rfl)
    (embeddedA4_swap01_aux (by decide : 4 ≤ 12))
    hf

theorem A4_forcing_n12_le_A4_pointStabilizer_n12 :
    A4_forcing_n12_subgroup ≤ A4_pointStabilizer_n12_subgroup := by
  intro σ hσ
  exact embeddedA4Set_subset_evenFixingSet
    (n := 12) (h := (by decide : 4 ≤ 12))
    (T := ({(4 : Fin 12), (5 : Fin 12), (6 : Fin 12), (7 : Fin 12),
      (8 : Fin 12), (9 : Fin 12), (10 : Fin 12), (11 : Fin 12)} :
      Finset (Fin 12)))
    (by
      intro i hi
      rintro ⟨j, rfl⟩
      fin_cases j <;> simp at hi)
    hσ

theorem A4_pointStabilizer_n12_le_A12_natural :
    A4_pointStabilizer_n12_subgroup ≤ A12_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 12)
    (T := ({(4 : Fin 12), (5 : Fin 12), (6 : Fin 12), (7 : Fin 12),
      (8 : Fin 12), (9 : Fin 12), (10 : Fin 12), (11 : Fin 12)} :
      Finset (Fin 12)))

theorem A4_forcing_n12_le_A12_natural :
    A4_forcing_n12_subgroup ≤ A12_natural_subgroup :=
  le_trans A4_forcing_n12_le_A4_pointStabilizer_n12
    A4_pointStabilizer_n12_le_A12_natural

theorem S12_swap01_not_mem_A12_natural :
    S12_swap01_alt ∉ A12_natural_subgroup :=
  embeddedS4Swap01_not_mem_alternating (n := 12) (by decide : 4 ≤ 12)

theorem S12_swap01_not_mem_A4_pointStabilizer_n12 :
    S12_swap01_alt ∉ A4_pointStabilizer_n12_subgroup := by
  intro h
  exact S12_swap01_not_mem_A12_natural (A4_pointStabilizer_n12_le_A12_natural h)

theorem isGMap_A4_pointStabilizer_n12_implies_swap01_mem_Sym
    {f : BoolSeq 12 → BoolSeq 12}
    (hf : IsGMap A4_pointStabilizer_n12_subgroup f) :
    S12_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n12_le_A4_pointStabilizer_n12
    (fun hf => isGMap_A4_forcing_n12_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A12_natural_implies_swap01_mem_Sym
    {f : BoolSeq 12 → BoolSeq 12}
    (hf : IsGMap A12_natural_subgroup f) :
    S12_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_forcing_n12_le_A12_natural
    (fun hf => isGMap_A4_forcing_n12_implies_swap01_mem_Sym hf)
    hf

theorem not_representable_A4_pointStabilizer_n12 :
    ¬ Representable A4_pointStabilizer_n12_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n12_le_A4_pointStabilizer_n12
    (fun hf => isGMap_A4_forcing_n12_implies_swap01_mem_Sym hf)
    S12_swap01_not_mem_A4_pointStabilizer_n12

theorem not_representable_A12_natural :
    ¬ Representable A12_natural_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_forcing_n12_le_A12_natural
    (fun hf => isGMap_A4_forcing_n12_implies_swap01_mem_Sym hf)
    S12_swap01_not_mem_A12_natural

end PermGroupBoolean.Q2nono
