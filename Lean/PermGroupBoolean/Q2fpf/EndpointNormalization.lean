import PermGroupBoolean.Core
import PermGroupBoolean.Q2.TailFSurgery
import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

namespace PermGroupBoolean.Q2fpf
open BoolSeq IsGMap Q2fpf BooleanQ2

variable {n : Nat}

theorem boolSeq_zero_ne_one [NeZero n] : (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
  intro h
  have h' : (BoolSeq.zero : BoolSeq n) ⟨0, NeZero.pos n⟩ = BoolSeq.one ⟨0, NeZero.pos n⟩ := congrFun h _
  contradiction

@[simp] theorem BoolSeq.rightAct_zero (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := by
  funext i
  rfl

@[simp] theorem BoolSeq.rightAct_one (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
  funext i
  rfl

/-- Normalize endpoint values by only repairing bad fixed endpoints.
At source `0`, replace `f 0 = 0` by the ground-global `1`; otherwise keep
`f 0`. At source `1`, replace `f 1 = 1` by the ground-global `0`; otherwise
keep `f 1`. Other values are unchanged. -/
def endpointSwapNormalize (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x =>
    if x = BoolSeq.zero then
      if f BoolSeq.zero = BoolSeq.zero then BoolSeq.one else f BoolSeq.zero
    else if x = BoolSeq.one then
      if f BoolSeq.one = BoolSeq.one then BoolSeq.zero else f BoolSeq.one
    else f x

theorem endpointSwapNormalize_zero (f : BoolSeq n → BoolSeq n) :
    endpointSwapNormalize f BoolSeq.zero =
      (if f BoolSeq.zero = BoolSeq.zero then BoolSeq.one else f BoolSeq.zero) := by
  simp [endpointSwapNormalize]

theorem endpointSwapNormalize_one [NeZero n] (f : BoolSeq n → BoolSeq n) :
    endpointSwapNormalize f BoolSeq.one =
      (if f BoolSeq.one = BoolSeq.one then BoolSeq.zero else f BoolSeq.one) := by
  have h : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := boolSeq_zero_ne_one.symm
  simp [endpointSwapNormalize, h]

theorem endpointSwapNormalize_other (f : BoolSeq n → BoolSeq n) {x : BoolSeq n}
    (h0 : x ≠ BoolSeq.zero) (h1 : x ≠ BoolSeq.one) :
    endpointSwapNormalize f x = f x := by
  simp [endpointSwapNormalize, h0, h1]

theorem endpointSwapNormalize_no_fixed_endpoints [NeZero n] (f : BoolSeq n → BoolSeq n) :
    endpointSwapNormalize f BoolSeq.zero ≠ BoolSeq.zero ∧
    endpointSwapNormalize f BoolSeq.one ≠ BoolSeq.one := by
  constructor
  · by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simpa [endpointSwapNormalize, h0] using (boolSeq_zero_ne_one (n := n)).symm
    · simp [endpointSwapNormalize, h0]
  · by_cases h1 : f BoolSeq.one = BoolSeq.one
    · simpa [endpointSwapNormalize, boolSeq_zero_ne_one.symm, h1] using
        (boolSeq_zero_ne_one (n := n))
    · simp [endpointSwapNormalize, boolSeq_zero_ne_one.symm, h1]

theorem isGMap_endpointSwapNormalize [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) :
    IsGMap G (endpointSwapNormalize f) := by
  intro σ hσ x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    have hZero : f BoolSeq.zero = (f BoolSeq.zero).rightAct σ := by
      simpa [BoolSeq.rightAct_zero] using hf σ hσ BoolSeq.zero
    by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simp [endpointSwapNormalize, h0]
    · simpa [endpointSwapNormalize, h0] using hZero
  by_cases hx1 : x = BoolSeq.one
  · subst x
    have hOne : f BoolSeq.one = (f BoolSeq.one).rightAct σ := by
      simpa [BoolSeq.rightAct_one] using hf σ hσ BoolSeq.one
    by_cases h1 : f BoolSeq.one = BoolSeq.one
    · simp [endpointSwapNormalize, boolSeq_zero_ne_one.symm, h1]
    · simpa [endpointSwapNormalize, boolSeq_zero_ne_one.symm, h1] using hOne
  · have hx0_act : x.rightAct σ ≠ BoolSeq.zero := by
      intro h
      have : (x.rightAct σ).rightAct σ⁻¹ = BoolSeq.zero.rightAct σ⁻¹ := congrArg (·.rightAct σ⁻¹) h
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm, BoolSeq.rightAct_zero] at this
      exact hx0 this
    have hx1_act : x.rightAct σ ≠ BoolSeq.one := by
      intro h
      have : (x.rightAct σ).rightAct σ⁻¹ = BoolSeq.one.rightAct σ⁻¹ := congrArg (·.rightAct σ⁻¹) h
      rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm, BoolSeq.rightAct_one] at this
      exact hx1 this
    rw [endpointSwapNormalize_other _ hx0_act hx1_act]
    rw [endpointSwapNormalize_other _ hx0 hx1]
    exact hf σ hσ x

theorem mem_Sym_original_of_mem_Sym_endpointSwapNormalize [NeZero n]
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (endpointSwapNormalize f)) :
    σ ∈ Sym f := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simp [h0, BoolSeq.rightAct_zero]
    · have hNorm :
          endpointSwapNormalize f BoolSeq.zero =
            (endpointSwapNormalize f BoolSeq.zero).rightAct σ := by
        simpa [BoolSeq.rightAct_zero] using hσ BoolSeq.zero
      simpa [endpointSwapNormalize, h0] using hNorm
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      by_cases h1 : f BoolSeq.one = BoolSeq.one
      · simp [h1, BoolSeq.rightAct_one]
      · have hNorm :
            endpointSwapNormalize f BoolSeq.one =
              (endpointSwapNormalize f BoolSeq.one).rightAct σ := by
          simpa [BoolSeq.rightAct_one] using hσ BoolSeq.one
        simpa [endpointSwapNormalize, boolSeq_zero_ne_one.symm, h1] using hNorm
    · have hx0_act : x.rightAct σ ≠ BoolSeq.zero := by
        intro h
        have : (x.rightAct σ).rightAct σ⁻¹ = BoolSeq.zero.rightAct σ⁻¹ := congrArg (·.rightAct σ⁻¹) h
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm, BoolSeq.rightAct_zero] at this
        exact hx0 this
      have hx1_act : x.rightAct σ ≠ BoolSeq.one := by
        intro h
        have : (x.rightAct σ).rightAct σ⁻¹ = BoolSeq.one.rightAct σ⁻¹ := congrArg (·.rightAct σ⁻¹) h
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm, BoolSeq.rightAct_one] at this
        exact hx1 this
      have hEq := hσ x
      rw [endpointSwapNormalize_other _ hx0_act hx1_act,
        endpointSwapNormalize_other _ hx0 hx1] at hEq
      exact hEq

theorem Sym_endpointSwapNormalize_unrestricted [NeZero n] {f : BoolSeq n → BoolSeq n} :
    Sym (endpointSwapNormalize f) = Sym f := by
  ext σ
  constructor
  · intro hσ
    exact mem_Sym_original_of_mem_Sym_endpointSwapNormalize hσ
  · intro hσ
    have hG : IsGMap (Sym f) f := fun τ hτ x => hτ x
    exact isGMap_endpointSwapNormalize hG σ hσ

theorem Sym_endpointSwapNormalize [NeZero n] {f : BoolSeq n → BoolSeq n}
    (_h0 : f BoolSeq.zero ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)))
    (_h1 : f BoolSeq.one ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n))) :
    Sym (endpointSwapNormalize f) = Sym f := by
  exact Sym_endpointSwapNormalize_unrestricted (f := f)

theorem endpoint_image_of_fullyFixed_eq_endpoints [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))} {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f)
    (hFF : BooleanQ2.fullyFixed G = {BoolSeq.zero, BoolSeq.one}) :
    f BoolSeq.zero ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)) ∧
    f BoolSeq.one ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)) := by
  constructor
  · have : f BoolSeq.zero ∈ BooleanQ2.fullyFixed G := BooleanQ2.TailFSurgery.isGMap_image_fullyFixed_subset_fullyFixed hf (by rw [hFF]; exact Set.mem_insert _ _)
    rw [hFF] at this
    exact this
  · have : f BoolSeq.one ∈ BooleanQ2.fullyFixed G := BooleanQ2.TailFSurgery.isGMap_image_fullyFixed_subset_fullyFixed hf (by rw [hFF]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hFF] at this
    exact this


theorem FPFRepresentable_of_conflictFreeRankPair_on_Sym [NeZero n]
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA)
    (hB : RankPairComplementInvariant εB)
    (_h0 : f BoolSeq.zero ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)))
    (_h1 : f BoolSeq.one ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)))
    (hConflict : ∀ x : BoolSeq n, boolRank (endpointSwapNormalize f (rankwiseComplementSwitch εB x)) ≠ boolRank (rankwiseComplementSwitch εA x)) :
    FPFRepresentable (Sym f) := by
  have hSym : Sym (endpointSwapNormalize f) = Sym f :=
    Sym_endpointSwapNormalize_unrestricted (f := f)
  rw [← hSym]
  apply FPFRepresentable_of_rankwiseSwitch_on_Sym hA hB
  intro x hEq
  have hRank : boolRank (endpointSwapNormalize f (rankwiseComplementSwitch εB x)) = boolRank (rankwiseComplementSwitch εA x) := congrArg boolRank hEq
  exact hConflict x hRank

theorem FPFRepresentable_of_conflictFreeRankPair [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA)
    (hB : RankPairComplementInvariant εB)
    (h0 : f BoolSeq.zero ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)))
    (h1 : f BoolSeq.one ∈ ({BoolSeq.zero, BoolSeq.one} : Set (BoolSeq n)))
    (hSym : Sym f = G)
    (hConflict : ∀ x : BoolSeq n, boolRank (endpointSwapNormalize f (rankwiseComplementSwitch εB x)) ≠ boolRank (rankwiseComplementSwitch εA x)) :
    FPFRepresentable G := by
  rw [← hSym]
  exact FPFRepresentable_of_conflictFreeRankPair_on_Sym hA hB h0 h1 hConflict
end PermGroupBoolean.Q2fpf
