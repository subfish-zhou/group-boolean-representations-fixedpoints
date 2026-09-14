import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Direct global relation seal for an arbitrary Boolean relation `Z`.
It maps:
* `x ∈ Z` to `x.complement`,
* `x = 0` (outside `Z`) to `1`,
* every remaining point to `0`. -/
noncomputable def globalRelationLocusSeal (Z : Set (BoolSeq n)) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if x ∈ Z then x.complement
    else if x = BoolSeq.zero then BoolSeq.one
    else BoolSeq.zero

theorem globalRelationLocusSeal_fixedPointFree [NeZero n]
    (Z : Set (BoolSeq n)) :
    FixedPointFree (globalRelationLocusSeal Z) := by
  intro x
  by_cases hxZ : x ∈ Z
  · simpa [globalRelationLocusSeal, hxZ] using (complement_ne_self (n := n) x)
  · by_cases hx0 : x = BoolSeq.zero
    · subst hx0
      simpa [globalRelationLocusSeal, hxZ] using (one_ne_zero (n := n))
    · simpa [globalRelationLocusSeal, hxZ, hx0, eq_comm] using hx0

theorem relationStabilizer_le_Sym_globalRelationLocusSeal
    (Z : Set (BoolSeq n)) :
    relationStabilizer Z ≤ Sym (globalRelationLocusSeal Z) := by
  intro σ hσ x
  by_cases hxZ : x ∈ Z
  · have hxσZ : x.rightAct σ ∈ Z := (hσ x).1 hxZ
    calc
      globalRelationLocusSeal Z (x.rightAct σ)
          = (x.rightAct σ).complement := by
              simp [globalRelationLocusSeal, hxσZ]
      _ = x.complement.rightAct σ := complement_rightAct x σ
      _ = (globalRelationLocusSeal Z x).rightAct σ := by
            simp [globalRelationLocusSeal, hxZ]
  · have hxσZ : x.rightAct σ ∉ Z := by
      intro hxσZ
      exact hxZ ((hσ x).2 hxσZ)
    by_cases hx0 : x = BoolSeq.zero
    · subst hx0
      simpa [globalRelationLocusSeal, hxZ, zero_rightAct] using (one_rightAct σ).symm
    · have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
        intro h0
        exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
      simp [globalRelationLocusSeal, hxZ, hxσZ, hx0, hxσ0]

theorem globalRelationLocusSeal_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Z : Set (BoolSeq n)}
    (hG : G ≤ relationStabilizer Z) :
    IsGMap G (globalRelationLocusSeal Z) := by
  intro σ hσ x
  exact relationStabilizer_le_Sym_globalRelationLocusSeal (Z := Z) (hG hσ) x

theorem mem_of_globalRelationLocusSeal_eq_complement
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hEq : globalRelationLocusSeal Z x = x.complement) :
    x ∈ Z := by
  by_cases hxZ : x ∈ Z
  · exact hxZ
  · have hCompZero : x.complement = BoolSeq.zero := by
      have hZero : globalRelationLocusSeal Z x = BoolSeq.zero := by
        simp [globalRelationLocusSeal, hxZ, hx0]
      rw [hZero] at hEq
      exact hEq.symm
    have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hCompZero
    exact (hx1 hxOne).elim

theorem nonendpoint_mem_iff_globalRelationLocusSeal_eq_complement
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    x ∈ Z ↔ globalRelationLocusSeal Z x = x.complement := by
  constructor
  · intro hxZ
    simp [globalRelationLocusSeal, hxZ]
  · intro hEq
    exact mem_of_globalRelationLocusSeal_eq_complement (Z := Z) hx0 hx1 hEq

theorem mem_rightAct_of_mem_Sym_globalRelationLocusSeal
    {Z : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (globalRelationLocusSeal Z))
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxZ : x ∈ Z) :
    x.rightAct σ ∈ Z := by
  have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
    intro h0
    exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
  have hxσ1 : x.rightAct σ ≠ BoolSeq.one := by
    intro h1
    exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
  have hComm : globalRelationLocusSeal Z (x.rightAct σ) =
      (globalRelationLocusSeal Z x).rightAct σ := hσ x
  have hEval : globalRelationLocusSeal Z x = x.complement := by
    simp [globalRelationLocusSeal, hxZ]
  have hCompAct : globalRelationLocusSeal Z (x.rightAct σ) =
      x.complement.rightAct σ := by
    simpa [hEval] using hComm
  have hComp :
      globalRelationLocusSeal Z (x.rightAct σ) =
        (x.rightAct σ).complement := by
    simpa [complement_rightAct x σ] using hCompAct
  exact (nonendpoint_mem_iff_globalRelationLocusSeal_eq_complement
      (Z := Z) (x := x.rightAct σ) hxσ0 hxσ1).2 hComp

theorem nonendpoint_mem_iff_rightAct_mem_of_mem_Sym_globalRelationLocusSeal
    {Z : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (globalRelationLocusSeal Z))
    {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    x ∈ Z ↔ x.rightAct σ ∈ Z := by
  constructor
  · intro hxZ
    exact mem_rightAct_of_mem_Sym_globalRelationLocusSeal (Z := Z) hσ hx0 hx1 hxZ
  · intro hxσZ
    have hσinv : σ⁻¹ ∈ Sym (globalRelationLocusSeal Z) := (Sym _).inv_mem hσ
    have hxσ0 : x.rightAct σ ≠ BoolSeq.zero := by
      intro h0
      exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
    have hxσ1 : x.rightAct σ ≠ BoolSeq.one := by
      intro h1
      exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ Z :=
      mem_rightAct_of_mem_Sym_globalRelationLocusSeal
        (Z := Z) hσinv hxσ0 hxσ1 hxσZ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_globalRelationLocusSeal_le_relationStabilizer
    (Z : Set (BoolSeq n)) :
    Sym (globalRelationLocusSeal Z) ≤ relationStabilizer Z := by
  intro σ hσ x
  by_cases hx0 : x = BoolSeq.zero
  · subst hx0
    simpa [zero_rightAct]
  · by_cases hx1 : x = BoolSeq.one
    · subst hx1
      simpa [one_rightAct]
    · exact nonendpoint_mem_iff_rightAct_mem_of_mem_Sym_globalRelationLocusSeal
        (Z := Z) hσ hx0 hx1

theorem Sym_globalRelationLocusSeal_eq_relationStabilizer
    (Z : Set (BoolSeq n)) :
    Sym (globalRelationLocusSeal Z) = relationStabilizer Z := by
  exact le_antisymm
    (Sym_globalRelationLocusSeal_le_relationStabilizer (Z := Z))
    (relationStabilizer_le_Sym_globalRelationLocusSeal (Z := Z))

theorem FPFRepresentable_of_relationStabilizer_eq_globalRelationLocusSeal [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Z : Set (BoolSeq n)}
    (hInvariant : G ≤ relationStabilizer Z)
    (hEq : relationStabilizer Z = G) :
    FPFRepresentable G := by
  have _ : IsGMap G (globalRelationLocusSeal Z) :=
    globalRelationLocusSeal_isGMap (G := G) (Z := Z) hInvariant
  refine ⟨globalRelationLocusSeal Z, ?_, globalRelationLocusSeal_fixedPointFree (n := n) Z⟩
  rw [Sym_globalRelationLocusSeal_eq_relationStabilizer (Z := Z), hEq]

end PermGroupBoolean.Q2fpf
