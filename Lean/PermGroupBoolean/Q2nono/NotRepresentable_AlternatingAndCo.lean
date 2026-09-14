import PermGroupBoolean.Q2nono.Q2NonoDirect_n6
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2

/-!
# Non-representable alternating and point-stabilizer sweep

This file records concrete vacuity results for the natural alternating
subgroups in degrees `4`, `5`, `6`, and `7`, plus the padded natural
alternating point stabilizers visible in the same degree range.

The proof pattern is the round-21a obstruction: every `G`-map commutes with
the odd transposition `(0 1)`, while `(0 1) ∉ G`.
-/

abbrev S7Perm := Equiv.Perm (Fin 7)

/-! ## Reusable obstruction wrapper -/

def alternatingSet (n : Nat) : Finset (ConcretePerm n) :=
  Finset.univ.filter (fun σ : ConcretePerm n => Equiv.Perm.sign σ = 1)

def alternatingNaturalSubgroup (n : Nat) : Subgroup (ConcretePerm n) :=
  concreteSubgroupOfFinset (alternatingSet n)
    (by simp [alternatingSet])
    (by
      intro a b ha hb
      simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      simp [Equiv.Perm.sign_mul, ha, hb])
    (by
      intro a ha
      simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simp [Equiv.Perm.sign_inv, ha])

def evenFixingSet (n : Nat) (T : Finset (Fin n)) : Finset (ConcretePerm n) :=
  Finset.univ.filter (fun σ : ConcretePerm n =>
    (∀ i ∈ T, σ i = i) ∧ Equiv.Perm.sign σ = 1)

def evenFixingSubgroup (n : Nat) (T : Finset (Fin n)) :
    Subgroup (ConcretePerm n) :=
  concreteSubgroupOfFinset (evenFixingSet n T)
    (by simp [evenFixingSet])
    (by
      intro a b ha hb
      simp only [evenFixingSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      constructor
      · intro i hi
        rw [Equiv.Perm.mul_apply, hb.1 i hi, ha.1 i hi]
      · simp [Equiv.Perm.sign_mul, ha.2, hb.2])
    (by
      intro a ha
      simp only [evenFixingSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      constructor
      · intro i hi
        exact Equiv.Perm.inv_eq_iff_eq.mpr (ha.1 i hi).symm
      · simp [Equiv.Perm.sign_inv, ha.2])

theorem swap_mem_Sym_of_forcingAux {n : Nat}
    {S : Finset (ConcretePerm n)} {G : Subgroup (ConcretePerm n)}
    {τ : ConcretePerm n}
    (hG : ∀ σ : ConcretePerm n, σ ∈ G ↔ σ ∈ S)
    (haux :
      ∀ x : BoolSeq n,
        ∃ a : {a : ConcretePerm n // a ∈ S},
          x.rightAct τ = x.rightAct (a : ConcretePerm n) ∧
          ∀ y : BoolSeq n,
            (∀ γ : {γ : ConcretePerm n // γ ∈ S},
              x.rightAct (γ : ConcretePerm n) = x →
                y.rightAct (γ : ConcretePerm n) = y) →
            y.rightAct (a : ConcretePerm n) = y.rightAct τ)
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) :
    τ ∈ Sym f :=
  rowCommand_mem_sym hG haux hf

theorem not_representable_of_forced_swap {n : Nat}
    {G : Subgroup (ConcretePerm n)} {τ : ConcretePerm n}
    (hforce : ∀ {f : BoolSeq n → BoolSeq n}, IsGMap G f → τ ∈ Sym f)
    (hτ : τ ∉ G) :
    ¬ Representable G := by
  rintro ⟨f, hSym⟩
  have hf : IsGMap G f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hmem : τ ∈ G := by
    rw [← hSym]
    exact hforce hf
  exact hτ hmem

theorem q2nono_vacuous_of_not_representable {n : Nat}
    {G : Subgroup (ConcretePerm n)} :
    ¬ Representable G → G ≠ ⊥ → Representable G → NoNoRepresentable G := by
  intro hnot _hG hRep
  exact False.elim (hnot hRep)

/-! ## Natural alternating groups `A₄`, `A₅`, `A₆`, `A₇` -/

abbrev A4_natural_subgroup : Subgroup S4Perm :=
  alternatingNaturalSubgroup 4

abbrev A5_natural_subgroup : Subgroup S5Perm :=
  alternatingNaturalSubgroup 5

abbrev A6_natural_subgroup : Subgroup S6Perm :=
  alternatingNaturalSubgroup 6

abbrev A7_natural_subgroup : Subgroup S7Perm :=
  alternatingNaturalSubgroup 7

def S4_swap01_alt : S4Perm :=
  Equiv.swap (0 : Fin 4) 1

def S5_swap01_alt : S5Perm :=
  Equiv.swap (0 : Fin 5) 1

def S6_swap01_alt : S6Perm :=
  Equiv.swap (0 : Fin 6) 1

def S7_swap01_alt : S7Perm :=
  Equiv.swap (0 : Fin 7) 1

theorem A4_natural_card : (alternatingSet 4).card = 12 := by
  native_decide

theorem A5_natural_card : (alternatingSet 5).card = 60 := by
  native_decide

theorem A6_natural_card : (alternatingSet 6).card = 360 := by
  native_decide

theorem A7_natural_card : (alternatingSet 7).card = 2520 := by
  native_decide

theorem A4_natural_swap01_aux (x : BoolSeq 4) :
    ∃ a : {a : S4Perm // a ∈ alternatingSet 4},
      x.rightAct S4_swap01_alt = x.rightAct (a : S4Perm) ∧
      ∀ y : BoolSeq 4,
        (∀ γ : {γ : S4Perm // γ ∈ alternatingSet 4},
          x.rightAct (γ : S4Perm) = x → y.rightAct (γ : S4Perm) = y) →
        y.rightAct (a : S4Perm) = y.rightAct S4_swap01_alt := by
  native_decide +revert

theorem A5_natural_swap01_aux (x : BoolSeq 5) :
    ∃ a : {a : S5Perm // a ∈ alternatingSet 5},
      x.rightAct S5_swap01_alt = x.rightAct (a : S5Perm) ∧
      ∀ y : BoolSeq 5,
        (∀ γ : {γ : S5Perm // γ ∈ alternatingSet 5},
          x.rightAct (γ : S5Perm) = x → y.rightAct (γ : S5Perm) = y) →
        y.rightAct (a : S5Perm) = y.rightAct S5_swap01_alt := by
  native_decide +revert

theorem A6_natural_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm // a ∈ alternatingSet 6},
      x.rightAct S6_swap01_alt = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm // γ ∈ alternatingSet 6},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_swap01_alt := by
  native_decide +revert

theorem A7_natural_swap01_aux (x : BoolSeq 7) :
    ∃ a : {a : S7Perm // a ∈ alternatingSet 7},
      x.rightAct S7_swap01_alt = x.rightAct (a : S7Perm) ∧
      ∀ y : BoolSeq 7,
        (∀ γ : {γ : S7Perm // γ ∈ alternatingSet 7},
          x.rightAct (γ : S7Perm) = x → y.rightAct (γ : S7Perm) = y) →
        y.rightAct (a : S7Perm) = y.rightAct S7_swap01_alt := by
  native_decide +revert

theorem isGMap_A4_natural_implies_swap01_mem_Sym
    {f : BoolSeq 4 → BoolSeq 4}
    (hf : IsGMap A4_natural_subgroup f) :
    S4_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_natural_subgroup) (S := alternatingSet 4)
    (τ := S4_swap01_alt)
    (by intro σ; rfl) A4_natural_swap01_aux hf

theorem isGMap_A5_natural_implies_swap01_mem_Sym
    {f : BoolSeq 5 → BoolSeq 5}
    (hf : IsGMap A5_natural_subgroup f) :
    S5_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A5_natural_subgroup) (S := alternatingSet 5)
    (τ := S5_swap01_alt)
    (by intro σ; rfl) A5_natural_swap01_aux hf

theorem isGMap_A6_natural_implies_swap01_mem_Sym
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap A6_natural_subgroup f) :
    S6_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A6_natural_subgroup) (S := alternatingSet 6)
    (τ := S6_swap01_alt)
    (by intro σ; rfl) A6_natural_swap01_aux hf

theorem isGMap_A7_natural_implies_swap01_mem_Sym
    {f : BoolSeq 7 → BoolSeq 7}
    (hf : IsGMap A7_natural_subgroup f) :
    S7_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A7_natural_subgroup) (S := alternatingSet 7)
    (τ := S7_swap01_alt)
    (by intro σ; rfl) A7_natural_swap01_aux hf

theorem S4_swap01_not_mem_A4_natural :
    S4_swap01_alt ∉ A4_natural_subgroup := by
  change S4_swap01_alt ∉ alternatingSet 4
  native_decide

theorem S5_swap01_not_mem_A5_natural :
    S5_swap01_alt ∉ A5_natural_subgroup := by
  change S5_swap01_alt ∉ alternatingSet 5
  native_decide

theorem S6_swap01_not_mem_A6_natural :
    S6_swap01_alt ∉ A6_natural_subgroup := by
  change S6_swap01_alt ∉ alternatingSet 6
  native_decide

theorem S7_swap01_not_mem_A7_natural :
    S7_swap01_alt ∉ A7_natural_subgroup := by
  change S7_swap01_alt ∉ alternatingSet 7
  native_decide

theorem not_representable_A4_natural :
    ¬ Representable A4_natural_subgroup :=
  not_representable_of_forced_swap
    (G := A4_natural_subgroup) (τ := S4_swap01_alt)
    (fun hf => isGMap_A4_natural_implies_swap01_mem_Sym hf)
    S4_swap01_not_mem_A4_natural

theorem not_representable_A5_natural :
    ¬ Representable A5_natural_subgroup :=
  not_representable_of_forced_swap
    (G := A5_natural_subgroup) (τ := S5_swap01_alt)
    (fun hf => isGMap_A5_natural_implies_swap01_mem_Sym hf)
    S5_swap01_not_mem_A5_natural

theorem not_representable_A6_natural :
    ¬ Representable A6_natural_subgroup :=
  not_representable_of_forced_swap
    (G := A6_natural_subgroup) (τ := S6_swap01_alt)
    (fun hf => isGMap_A6_natural_implies_swap01_mem_Sym hf)
    S6_swap01_not_mem_A6_natural

theorem not_representable_A7_natural :
    ¬ Representable A7_natural_subgroup :=
  not_representable_of_forced_swap
    (G := A7_natural_subgroup) (τ := S7_swap01_alt)
    (fun hf => isGMap_A7_natural_implies_swap01_mem_Sym hf)
    S7_swap01_not_mem_A7_natural

/-! ## Padded natural alternating point stabilizers -/

def A4_pointStabilizer_n5_subgroup : Subgroup S5Perm :=
  evenFixingSubgroup 5 ({(4 : Fin 5)} : Finset (Fin 5))

def A4_pointStabilizer_n6_subgroup : Subgroup S6Perm :=
  evenFixingSubgroup 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6))

def A5_pointStabilizer_n6_subgroup : Subgroup S6Perm :=
  evenFixingSubgroup 6 ({(5 : Fin 6)} : Finset (Fin 6))

def A4_pointStabilizer_n7_subgroup : Subgroup S7Perm :=
  evenFixingSubgroup 7
    ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))

def A5_pointStabilizer_n7_subgroup : Subgroup S7Perm :=
  evenFixingSubgroup 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))

def A6_pointStabilizer_n7_subgroup : Subgroup S7Perm :=
  evenFixingSubgroup 7 ({(6 : Fin 7)} : Finset (Fin 7))

theorem A4_pointStabilizer_n5_card :
    (evenFixingSet 5 ({(4 : Fin 5)} : Finset (Fin 5))).card = 12 := by
  native_decide

theorem A4_pointStabilizer_n6_card :
    (evenFixingSet 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6))).card = 12 := by
  native_decide

theorem A5_pointStabilizer_n6_card :
    (evenFixingSet 6 ({(5 : Fin 6)} : Finset (Fin 6))).card = 60 := by
  native_decide

theorem A4_pointStabilizer_n7_card :
    (evenFixingSet 7
      ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))).card = 12 := by
  native_decide

theorem A5_pointStabilizer_n7_card :
    (evenFixingSet 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))).card = 60 := by
  native_decide

theorem A6_pointStabilizer_n7_card :
    (evenFixingSet 7 ({(6 : Fin 7)} : Finset (Fin 7))).card = 360 := by
  native_decide

theorem A4_pointStabilizer_n5_swap01_aux (x : BoolSeq 5) :
    ∃ a : {a : S5Perm //
        a ∈ evenFixingSet 5 ({(4 : Fin 5)} : Finset (Fin 5))},
      x.rightAct S5_swap01_alt = x.rightAct (a : S5Perm) ∧
      ∀ y : BoolSeq 5,
        (∀ γ : {γ : S5Perm //
            γ ∈ evenFixingSet 5 ({(4 : Fin 5)} : Finset (Fin 5))},
          x.rightAct (γ : S5Perm) = x → y.rightAct (γ : S5Perm) = y) →
        y.rightAct (a : S5Perm) = y.rightAct S5_swap01_alt := by
  native_decide +revert

theorem A4_pointStabilizer_n6_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm //
        a ∈ evenFixingSet 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6))},
      x.rightAct S6_swap01_alt = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm //
            γ ∈ evenFixingSet 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6))},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_swap01_alt := by
  native_decide +revert

theorem A5_pointStabilizer_n6_swap01_aux (x : BoolSeq 6) :
    ∃ a : {a : S6Perm //
        a ∈ evenFixingSet 6 ({(5 : Fin 6)} : Finset (Fin 6))},
      x.rightAct S6_swap01_alt = x.rightAct (a : S6Perm) ∧
      ∀ y : BoolSeq 6,
        (∀ γ : {γ : S6Perm //
            γ ∈ evenFixingSet 6 ({(5 : Fin 6)} : Finset (Fin 6))},
          x.rightAct (γ : S6Perm) = x → y.rightAct (γ : S6Perm) = y) →
        y.rightAct (a : S6Perm) = y.rightAct S6_swap01_alt := by
  native_decide +revert

theorem A4_pointStabilizer_n7_swap01_aux (x : BoolSeq 7) :
    ∃ a : {a : S7Perm //
        a ∈ evenFixingSet 7
          ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))},
      x.rightAct S7_swap01_alt = x.rightAct (a : S7Perm) ∧
      ∀ y : BoolSeq 7,
        (∀ γ : {γ : S7Perm //
            γ ∈ evenFixingSet 7
              ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))},
          x.rightAct (γ : S7Perm) = x → y.rightAct (γ : S7Perm) = y) →
        y.rightAct (a : S7Perm) = y.rightAct S7_swap01_alt := by
  native_decide +revert

theorem A5_pointStabilizer_n7_swap01_aux (x : BoolSeq 7) :
    ∃ a : {a : S7Perm //
        a ∈ evenFixingSet 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))},
      x.rightAct S7_swap01_alt = x.rightAct (a : S7Perm) ∧
      ∀ y : BoolSeq 7,
        (∀ γ : {γ : S7Perm //
            γ ∈ evenFixingSet 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))},
          x.rightAct (γ : S7Perm) = x → y.rightAct (γ : S7Perm) = y) →
        y.rightAct (a : S7Perm) = y.rightAct S7_swap01_alt := by
  native_decide +revert

theorem A6_pointStabilizer_n7_swap01_aux (x : BoolSeq 7) :
    ∃ a : {a : S7Perm //
        a ∈ evenFixingSet 7 ({(6 : Fin 7)} : Finset (Fin 7))},
      x.rightAct S7_swap01_alt = x.rightAct (a : S7Perm) ∧
      ∀ y : BoolSeq 7,
        (∀ γ : {γ : S7Perm //
            γ ∈ evenFixingSet 7 ({(6 : Fin 7)} : Finset (Fin 7))},
          x.rightAct (γ : S7Perm) = x → y.rightAct (γ : S7Perm) = y) →
        y.rightAct (a : S7Perm) = y.rightAct S7_swap01_alt := by
  native_decide +revert

theorem isGMap_A4_pointStabilizer_n5_implies_swap01_mem_Sym
    {f : BoolSeq 5 → BoolSeq 5}
    (hf : IsGMap A4_pointStabilizer_n5_subgroup f) :
    S5_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_pointStabilizer_n5_subgroup)
    (S := evenFixingSet 5 ({(4 : Fin 5)} : Finset (Fin 5)))
    (τ := S5_swap01_alt)
    (by intro σ; rfl) A4_pointStabilizer_n5_swap01_aux hf

theorem isGMap_A4_pointStabilizer_n6_implies_swap01_mem_Sym
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap A4_pointStabilizer_n6_subgroup f) :
    S6_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_pointStabilizer_n6_subgroup)
    (S := evenFixingSet 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6)))
    (τ := S6_swap01_alt)
    (by intro σ; rfl) A4_pointStabilizer_n6_swap01_aux hf

theorem isGMap_A5_pointStabilizer_n6_implies_swap01_mem_Sym
    {f : BoolSeq 6 → BoolSeq 6}
    (hf : IsGMap A5_pointStabilizer_n6_subgroup f) :
    S6_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A5_pointStabilizer_n6_subgroup)
    (S := evenFixingSet 6 ({(5 : Fin 6)} : Finset (Fin 6)))
    (τ := S6_swap01_alt)
    (by intro σ; rfl) A5_pointStabilizer_n6_swap01_aux hf

theorem isGMap_A4_pointStabilizer_n7_implies_swap01_mem_Sym
    {f : BoolSeq 7 → BoolSeq 7}
    (hf : IsGMap A4_pointStabilizer_n7_subgroup f) :
    S7_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A4_pointStabilizer_n7_subgroup)
    (S := evenFixingSet 7
      ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7)))
    (τ := S7_swap01_alt)
    (by intro σ; rfl) A4_pointStabilizer_n7_swap01_aux hf

theorem isGMap_A5_pointStabilizer_n7_implies_swap01_mem_Sym
    {f : BoolSeq 7 → BoolSeq 7}
    (hf : IsGMap A5_pointStabilizer_n7_subgroup f) :
    S7_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A5_pointStabilizer_n7_subgroup)
    (S := evenFixingSet 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7)))
    (τ := S7_swap01_alt)
    (by intro σ; rfl) A5_pointStabilizer_n7_swap01_aux hf

theorem isGMap_A6_pointStabilizer_n7_implies_swap01_mem_Sym
    {f : BoolSeq 7 → BoolSeq 7}
    (hf : IsGMap A6_pointStabilizer_n7_subgroup f) :
    S7_swap01_alt ∈ Sym f :=
  swap_mem_Sym_of_forcingAux
    (G := A6_pointStabilizer_n7_subgroup)
    (S := evenFixingSet 7 ({(6 : Fin 7)} : Finset (Fin 7)))
    (τ := S7_swap01_alt)
    (by intro σ; rfl) A6_pointStabilizer_n7_swap01_aux hf

theorem S5_swap01_not_mem_A4_pointStabilizer_n5 :
    S5_swap01_alt ∉ A4_pointStabilizer_n5_subgroup := by
  change S5_swap01_alt ∉ evenFixingSet 5 ({(4 : Fin 5)} : Finset (Fin 5))
  native_decide

theorem S6_swap01_not_mem_A4_pointStabilizer_n6 :
    S6_swap01_alt ∉ A4_pointStabilizer_n6_subgroup := by
  change S6_swap01_alt ∉
    evenFixingSet 6 ({(4 : Fin 6), (5 : Fin 6)} : Finset (Fin 6))
  native_decide

theorem S6_swap01_not_mem_A5_pointStabilizer_n6 :
    S6_swap01_alt ∉ A5_pointStabilizer_n6_subgroup := by
  change S6_swap01_alt ∉ evenFixingSet 6 ({(5 : Fin 6)} : Finset (Fin 6))
  native_decide

theorem S7_swap01_not_mem_A4_pointStabilizer_n7 :
    S7_swap01_alt ∉ A4_pointStabilizer_n7_subgroup := by
  change S7_swap01_alt ∉ evenFixingSet 7
    ({(4 : Fin 7), (5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))
  native_decide

theorem S7_swap01_not_mem_A5_pointStabilizer_n7 :
    S7_swap01_alt ∉ A5_pointStabilizer_n7_subgroup := by
  change S7_swap01_alt ∉
    evenFixingSet 7 ({(5 : Fin 7), (6 : Fin 7)} : Finset (Fin 7))
  native_decide

theorem S7_swap01_not_mem_A6_pointStabilizer_n7 :
    S7_swap01_alt ∉ A6_pointStabilizer_n7_subgroup := by
  change S7_swap01_alt ∉ evenFixingSet 7 ({(6 : Fin 7)} : Finset (Fin 7))
  native_decide

theorem not_representable_A4_pointStabilizer_n5 :
    ¬ Representable A4_pointStabilizer_n5_subgroup :=
  not_representable_of_forced_swap
    (G := A4_pointStabilizer_n5_subgroup) (τ := S5_swap01_alt)
    (fun hf => isGMap_A4_pointStabilizer_n5_implies_swap01_mem_Sym hf)
    S5_swap01_not_mem_A4_pointStabilizer_n5

theorem not_representable_A4_pointStabilizer_n6 :
    ¬ Representable A4_pointStabilizer_n6_subgroup :=
  not_representable_of_forced_swap
    (G := A4_pointStabilizer_n6_subgroup) (τ := S6_swap01_alt)
    (fun hf => isGMap_A4_pointStabilizer_n6_implies_swap01_mem_Sym hf)
    S6_swap01_not_mem_A4_pointStabilizer_n6

theorem not_representable_A5_pointStabilizer_n6 :
    ¬ Representable A5_pointStabilizer_n6_subgroup :=
  not_representable_of_forced_swap
    (G := A5_pointStabilizer_n6_subgroup) (τ := S6_swap01_alt)
    (fun hf => isGMap_A5_pointStabilizer_n6_implies_swap01_mem_Sym hf)
    S6_swap01_not_mem_A5_pointStabilizer_n6

theorem not_representable_A4_pointStabilizer_n7 :
    ¬ Representable A4_pointStabilizer_n7_subgroup :=
  not_representable_of_forced_swap
    (G := A4_pointStabilizer_n7_subgroup) (τ := S7_swap01_alt)
    (fun hf => isGMap_A4_pointStabilizer_n7_implies_swap01_mem_Sym hf)
    S7_swap01_not_mem_A4_pointStabilizer_n7

theorem not_representable_A5_pointStabilizer_n7 :
    ¬ Representable A5_pointStabilizer_n7_subgroup :=
  not_representable_of_forced_swap
    (G := A5_pointStabilizer_n7_subgroup) (τ := S7_swap01_alt)
    (fun hf => isGMap_A5_pointStabilizer_n7_implies_swap01_mem_Sym hf)
    S7_swap01_not_mem_A5_pointStabilizer_n7

theorem not_representable_A6_pointStabilizer_n7 :
    ¬ Representable A6_pointStabilizer_n7_subgroup :=
  not_representable_of_forced_swap
    (G := A6_pointStabilizer_n7_subgroup) (τ := S7_swap01_alt)
    (fun hf => isGMap_A6_pointStabilizer_n7_implies_swap01_mem_Sym hf)
    S7_swap01_not_mem_A6_pointStabilizer_n7

end PermGroupBoolean.Q2nono
