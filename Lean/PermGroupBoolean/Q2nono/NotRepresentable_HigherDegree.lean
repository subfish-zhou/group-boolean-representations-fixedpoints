import PermGroupBoolean.Q2nono.NotRepresentable_AlternatingAndCo

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-!
# Higher-degree non-representable alternating obstructions

This file extends the round-22a swap-forcing sweep to degree `8`.

Only the smallest new finite certificate is checked directly: the padded
`A₄` point-stabilizer in `S₈`.  The `A₅`, `A₆`, `A₇` point-stabilizers and
the natural `A₈` case then inherit the same forced transposition because every
map equivariant for a larger group is equivariant for this forcing subgroup.
-/

abbrev S8Perm := Equiv.Perm (Fin 8)

/-! ## Reusable subgroup propagation -/

theorem evenFixingSubgroup_le_of_subset {n : Nat} {T U : Finset (Fin n)}
    (hUT : U ⊆ T) :
    evenFixingSubgroup n T ≤ evenFixingSubgroup n U := by
  intro σ hσ
  change σ ∈ evenFixingSet n U
  change σ ∈ evenFixingSet n T at hσ
  simp only [evenFixingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  exact ⟨fun i hi => hσ.1 i (hUT hi), hσ.2⟩

theorem evenFixingSubgroup_le_alternatingNaturalSubgroup {n : Nat}
    {T : Finset (Fin n)} :
    evenFixingSubgroup n T ≤ alternatingNaturalSubgroup n := by
  intro σ hσ
  change σ ∈ alternatingSet n
  change σ ∈ evenFixingSet n T at hσ
  simp only [alternatingSet, evenFixingSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at hσ ⊢
  exact hσ.2

theorem swap_mem_Sym_of_subgroup_forcing {n : Nat}
    {H G : Subgroup (ConcretePerm n)} {τ : ConcretePerm n}
    (hHG : H ≤ G)
    (hforce : ∀ {f : BoolSeq n → BoolSeq n}, IsGMap H f → τ ∈ Sym f)
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) :
    τ ∈ Sym f :=
  hforce (by
    intro σ hσ x
    exact hf σ (hHG hσ) x)

theorem not_representable_of_subgroup_forced_swap {n : Nat}
    {H G : Subgroup (ConcretePerm n)} {τ : ConcretePerm n}
    (hHG : H ≤ G)
    (hforce : ∀ {f : BoolSeq n → BoolSeq n}, IsGMap H f → τ ∈ Sym f)
    (hτ : τ ∉ G) :
    ¬ Representable G :=
  not_representable_of_forced_swap
    (G := G) (τ := τ)
    (fun hf => swap_mem_Sym_of_subgroup_forcing hHG hforce hf)
    hτ

/-! ## Degree-8 groups -/

def S8_swap01_alt : S8Perm :=
  Equiv.swap (0 : Fin 8) 1

abbrev A8_natural_subgroup : Subgroup S8Perm :=
  alternatingNaturalSubgroup 8

def A4_pointStabilizer_n8_subgroup : Subgroup S8Perm :=
  evenFixingSubgroup 8
    ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8))

def A5_pointStabilizer_n8_subgroup : Subgroup S8Perm :=
  evenFixingSubgroup 8
    ({(5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8))

def A6_pointStabilizer_n8_subgroup : Subgroup S8Perm :=
  evenFixingSubgroup 8 ({(6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8))

def A7_pointStabilizer_n8_subgroup : Subgroup S8Perm :=
  evenFixingSubgroup 8 ({(7 : Fin 8)} : Finset (Fin 8))

theorem A8_natural_card :
    (alternatingSet 8).card = 20160 := by
  native_decide

theorem A4_pointStabilizer_n8_card :
    (evenFixingSet 8
      ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
        Finset (Fin 8))).card = 12 := by
  native_decide

theorem A5_pointStabilizer_n8_card :
    (evenFixingSet 8
      ({(5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8))).card = 60 := by
  native_decide

theorem A6_pointStabilizer_n8_card :
    (evenFixingSet 8 ({(6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8))).card = 360 := by
  native_decide

theorem A7_pointStabilizer_n8_card :
    (evenFixingSet 8 ({(7 : Fin 8)} : Finset (Fin 8))).card = 2520 := by
  native_decide

/-! ## The direct forcing certificate: padded `A₄ ≤ S₈` -/

theorem A4_pointStabilizer_n8_swap01_aux (x : BoolSeq 8) :
    ∃ a : {a : S8Perm //
        a ∈ evenFixingSet 8
          ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
            Finset (Fin 8))},
      x.rightAct S8_swap01_alt = x.rightAct (a : S8Perm) ∧
      ∀ y : BoolSeq 8,
        (∀ γ : {γ : S8Perm //
            γ ∈ evenFixingSet 8
              ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
                Finset (Fin 8))},
          x.rightAct (γ : S8Perm) = x → y.rightAct (γ : S8Perm) = y) →
        y.rightAct (a : S8Perm) = y.rightAct S8_swap01_alt := by
  native_decide +revert

theorem isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym
    {f : BoolSeq 8 → BoolSeq 8}
    (hf : IsGMap A4_pointStabilizer_n8_subgroup f) :
    S8_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_pointStabilizer_n8_subgroup)
    (S := evenFixingSet 8
      ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)))
    (τ := S8_swap01_alt)
    (by intro σ; rfl) A4_pointStabilizer_n8_swap01_aux hf

/-! ## Containment of the forcing subgroup -/

theorem A4_pointStabilizer_n8_le_A5_pointStabilizer_n8 :
    A4_pointStabilizer_n8_subgroup ≤ A5_pointStabilizer_n8_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 8)
    (T := ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
      Finset (Fin 8)))
    (U := ({(5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)))
    (by decide)

theorem A4_pointStabilizer_n8_le_A6_pointStabilizer_n8 :
    A4_pointStabilizer_n8_subgroup ≤ A6_pointStabilizer_n8_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 8)
    (T := ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
      Finset (Fin 8)))
    (U := ({(6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)))
    (by decide)

theorem A4_pointStabilizer_n8_le_A7_pointStabilizer_n8 :
    A4_pointStabilizer_n8_subgroup ≤ A7_pointStabilizer_n8_subgroup :=
  evenFixingSubgroup_le_of_subset
    (n := 8)
    (T := ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
      Finset (Fin 8)))
    (U := ({(7 : Fin 8)} : Finset (Fin 8)))
    (by decide)

theorem A4_pointStabilizer_n8_le_A8_natural :
    A4_pointStabilizer_n8_subgroup ≤ A8_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 8)
    (T := ({(4 : Fin 8), (5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} :
      Finset (Fin 8)))

theorem A5_pointStabilizer_n8_le_A8_natural :
    A5_pointStabilizer_n8_subgroup ≤ A8_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 8)
    (T := ({(5 : Fin 8), (6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)))

theorem A6_pointStabilizer_n8_le_A8_natural :
    A6_pointStabilizer_n8_subgroup ≤ A8_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 8)
    (T := ({(6 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)))

theorem A7_pointStabilizer_n8_le_A8_natural :
    A7_pointStabilizer_n8_subgroup ≤ A8_natural_subgroup :=
  evenFixingSubgroup_le_alternatingNaturalSubgroup
    (n := 8)
    (T := ({(7 : Fin 8)} : Finset (Fin 8)))

/-! ## Forced swap for the larger degree-8 groups -/

theorem isGMap_A5_pointStabilizer_n8_implies_swap01_mem_Sym
    {f : BoolSeq 8 → BoolSeq 8}
    (hf : IsGMap A5_pointStabilizer_n8_subgroup f) :
    S8_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_pointStabilizer_n8_le_A5_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A6_pointStabilizer_n8_implies_swap01_mem_Sym
    {f : BoolSeq 8 → BoolSeq 8}
    (hf : IsGMap A6_pointStabilizer_n8_subgroup f) :
    S8_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_pointStabilizer_n8_le_A6_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A7_pointStabilizer_n8_implies_swap01_mem_Sym
    {f : BoolSeq 8 → BoolSeq 8}
    (hf : IsGMap A7_pointStabilizer_n8_subgroup f) :
    S8_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_pointStabilizer_n8_le_A7_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    hf

theorem isGMap_A8_natural_implies_swap01_mem_Sym
    {f : BoolSeq 8 → BoolSeq 8}
    (hf : IsGMap A8_natural_subgroup f) :
    S8_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_subgroup_forcing
    A4_pointStabilizer_n8_le_A8_natural
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    hf

/-! ## Non-membership of the odd swap -/

theorem S8_swap01_not_mem_A8_natural :
    S8_swap01_alt ∉ A8_natural_subgroup := by
  change S8_swap01_alt ∉ alternatingSet 8
  native_decide

theorem S8_swap01_not_mem_A4_pointStabilizer_n8 :
    S8_swap01_alt ∉ A4_pointStabilizer_n8_subgroup := by
  intro h
  exact S8_swap01_not_mem_A8_natural (A4_pointStabilizer_n8_le_A8_natural h)

theorem S8_swap01_not_mem_A5_pointStabilizer_n8 :
    S8_swap01_alt ∉ A5_pointStabilizer_n8_subgroup := by
  intro h
  exact S8_swap01_not_mem_A8_natural (A5_pointStabilizer_n8_le_A8_natural h)

theorem S8_swap01_not_mem_A6_pointStabilizer_n8 :
    S8_swap01_alt ∉ A6_pointStabilizer_n8_subgroup := by
  intro h
  exact S8_swap01_not_mem_A8_natural (A6_pointStabilizer_n8_le_A8_natural h)

theorem S8_swap01_not_mem_A7_pointStabilizer_n8 :
    S8_swap01_alt ∉ A7_pointStabilizer_n8_subgroup := by
  intro h
  exact S8_swap01_not_mem_A8_natural (A7_pointStabilizer_n8_le_A8_natural h)

/-! ## Five new non-representability theorems -/

theorem not_representable_A4_pointStabilizer_n8 :
    ¬ Representable A4_pointStabilizer_n8_subgroup :=
  not_representable_of_forced_swap
    (G := A4_pointStabilizer_n8_subgroup) (τ := S8_swap01_alt)
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    S8_swap01_not_mem_A4_pointStabilizer_n8

theorem not_representable_A5_pointStabilizer_n8 :
    ¬ Representable A5_pointStabilizer_n8_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_pointStabilizer_n8_le_A5_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    S8_swap01_not_mem_A5_pointStabilizer_n8

theorem not_representable_A6_pointStabilizer_n8 :
    ¬ Representable A6_pointStabilizer_n8_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_pointStabilizer_n8_le_A6_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    S8_swap01_not_mem_A6_pointStabilizer_n8

theorem not_representable_A7_pointStabilizer_n8 :
    ¬ Representable A7_pointStabilizer_n8_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_pointStabilizer_n8_le_A7_pointStabilizer_n8
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    S8_swap01_not_mem_A7_pointStabilizer_n8

theorem not_representable_A8_natural :
    ¬ Representable A8_natural_subgroup :=
  not_representable_of_subgroup_forced_swap
    A4_pointStabilizer_n8_le_A8_natural
    (fun hf => isGMap_A4_pointStabilizer_n8_implies_swap01_mem_Sym hf)
    S8_swap01_not_mem_A8_natural

end PermGroupBoolean.Q2nono
