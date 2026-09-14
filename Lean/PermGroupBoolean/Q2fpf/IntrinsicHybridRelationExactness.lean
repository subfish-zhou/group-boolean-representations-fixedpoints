import PermGroupBoolean.Q2fpf.FixedLocusComplementRepair
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The zero locus of a Boolean self-map. -/
def zeroLocus (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = BoolSeq.zero}

/-- The one locus of a Boolean self-map. -/
def oneLocus (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = BoolSeq.one}

/-- The complement locus of a Boolean self-map. -/
def complementLocus (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = x.complement}

/-- Directed edges recording the genuinely nontrivial discrepancy part of `f`:
exclude zero, one, fixed, and complement targets. -/
def nontrivialDiscrepancyGraph (f : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | f p.1 = p.2 ∧
      p.2 ≠ BoolSeq.zero ∧
      p.2 ≠ BoolSeq.one ∧
      p.2 ≠ p.1 ∧
      p.2 ≠ p.1.complement}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa using h

theorem mem_zeroLocus_iff_rightAct_mem_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    x ∈ zeroLocus f ↔ x.rightAct σ ∈ zeroLocus f := by
  constructor
  · intro hx
    calc
      f (x.rightAct σ) = (f x).rightAct σ := hσ x
      _ = BoolSeq.zero.rightAct σ := by rw [hx]
      _ = BoolSeq.zero := by simp
  · intro hx
    have hσinv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    have hBack := hσinv (x.rightAct σ)
    calc
      f x = (f (x.rightAct σ)).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using hBack
      _ = BoolSeq.zero.rightAct σ⁻¹ := by rw [hx]
      _ = BoolSeq.zero := by simp

theorem mem_oneLocus_iff_rightAct_mem_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    x ∈ oneLocus f ↔ x.rightAct σ ∈ oneLocus f := by
  constructor
  · intro hx
    calc
      f (x.rightAct σ) = (f x).rightAct σ := hσ x
      _ = BoolSeq.one.rightAct σ := by rw [hx]
      _ = BoolSeq.one := by simp
  · intro hx
    have hσinv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    have hBack := hσinv (x.rightAct σ)
    calc
      f x = (f (x.rightAct σ)).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using hBack
      _ = BoolSeq.one.rightAct σ⁻¹ := by rw [hx]
      _ = BoolSeq.one := by simp

theorem mem_fixedLocus_iff_rightAct_mem_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    x ∈ fixedLocus f ↔ x.rightAct σ ∈ fixedLocus f := by
  constructor
  · intro hx
    calc
      f (x.rightAct σ) = (f x).rightAct σ := hσ x
      _ = x.rightAct σ := by rw [hx]
  · intro hx
    have hσinv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    have hBack := hσinv (x.rightAct σ)
    calc
      f x = (f (x.rightAct σ)).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using hBack
      _ = (x.rightAct σ).rightAct σ⁻¹ := by rw [hx]
      _ = x := by simp [← BoolSeq.rightAct_mul]

theorem mem_complementLocus_iff_rightAct_mem_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    x ∈ complementLocus f ↔ x.rightAct σ ∈ complementLocus f := by
  constructor
  · intro hx
    calc
      f (x.rightAct σ) = (f x).rightAct σ := hσ x
      _ = x.complement.rightAct σ := by rw [hx]
      _ = (x.rightAct σ).complement := (complement_rightAct x σ).symm
  · intro hx
    have hσinv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    have hBack := hσinv (x.rightAct σ)
    calc
      f x = (f (x.rightAct σ)).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using hBack
      _ = ((x.rightAct σ).complement).rightAct σ⁻¹ := by rw [hx]
      _ = (x.complement.rightAct σ).rightAct σ⁻¹ := by rw [complement_rightAct]
      _ = x.complement := by simp [← BoolSeq.rightAct_mul]

theorem Sym_le_relationStabilizer_zeroLocus
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ relationStabilizer (zeroLocus f) := by
  intro σ hσ x
  exact mem_zeroLocus_iff_rightAct_mem_of_mem_Sym hσ x

theorem Sym_le_relationStabilizer_oneLocus
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ relationStabilizer (oneLocus f) := by
  intro σ hσ x
  exact mem_oneLocus_iff_rightAct_mem_of_mem_Sym hσ x

theorem Sym_le_relationStabilizer_fixedLocus
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ relationStabilizer (fixedLocus f) := by
  intro σ hσ x
  exact mem_fixedLocus_iff_rightAct_mem_of_mem_Sym hσ x

theorem Sym_le_relationStabilizer_complementLocus
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ relationStabilizer (complementLocus f) := by
  intro σ hσ x
  exact mem_complementLocus_iff_rightAct_mem_of_mem_Sym hσ x

theorem preservesPairwise_nontrivialDiscrepancyGraph_of_mem_Sym
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) :
    preservesPairwise (nontrivialDiscrepancyGraph f) σ := by
  intro p hp
  rcases hp with ⟨hEval, hNonzero, hNonone, hNonloop, hNoncomp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hEval] using hσ p.1
  · intro hZero
    exact hNonzero ((rightAct_eq_zero_iff p.2 σ).1 hZero)
  · intro hOne
    exact hNonone ((rightAct_eq_one_iff p.2 σ).1 hOne)
  · intro hLoop
    exact hNonloop (rightAct_injective σ hLoop)
  · intro hComp
    apply hNoncomp
    apply rightAct_injective σ
    simpa [complement_rightAct] using hComp

theorem Sym_le_graphStabIn_nontrivialDiscrepancyGraph
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ graphStabIn ⊤ (nontrivialDiscrepancyGraph f) := by
  intro σ hσ
  refine ⟨by simp, preservesPairwise_nontrivialDiscrepancyGraph_of_mem_Sym hσ, ?_⟩
  exact preservesPairwise_nontrivialDiscrepancyGraph_of_mem_Sym ((Sym f).inv_mem hσ)

theorem mem_Sym_of_mem_intrinsicHybridStabilizers
    {f : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hZero : σ ∈ relationStabilizer (zeroLocus f))
    (hOne : σ ∈ relationStabilizer (oneLocus f))
    (hFixed : σ ∈ relationStabilizer (fixedLocus f))
    (hComp : σ ∈ relationStabilizer (complementLocus f))
    (hGraph : σ ∈ graphStabIn ⊤ (nontrivialDiscrepancyGraph f)) :
    σ ∈ Sym f := by
  intro x
  by_cases hxZero : f x = BoolSeq.zero
  · have hxσZero : x.rightAct σ ∈ zeroLocus f := (hZero x).1 hxZero
    calc
      f (x.rightAct σ) = BoolSeq.zero := hxσZero
      _ = BoolSeq.zero.rightAct σ := by simp
      _ = (f x).rightAct σ := by rw [hxZero]
  · by_cases hxOne : f x = BoolSeq.one
    · have hxσOne : x.rightAct σ ∈ oneLocus f := (hOne x).1 hxOne
      calc
        f (x.rightAct σ) = BoolSeq.one := hxσOne
        _ = BoolSeq.one.rightAct σ := by simp
        _ = (f x).rightAct σ := by rw [hxOne]
    · by_cases hxFixed : f x = x
      · have hxσFixed : x.rightAct σ ∈ fixedLocus f := (hFixed x).1 hxFixed
        calc
          f (x.rightAct σ) = x.rightAct σ := hxσFixed
          _ = (f x).rightAct σ := by rw [hxFixed]
      · by_cases hxComp : f x = x.complement
        · have hxσComp : x.rightAct σ ∈ complementLocus f := (hComp x).1 hxComp
          calc
            f (x.rightAct σ) = (x.rightAct σ).complement := hxσComp
            _ = x.complement.rightAct σ := complement_rightAct x σ
            _ = (f x).rightAct σ := by rw [hxComp]
        · have hGraphData :=
            (graphStabIn_mem_iff
              (⊤ : Subgroup (Equiv.Perm (Fin n)))
              (nontrivialDiscrepancyGraph f) σ).1 hGraph
          have hForw : preservesPairwise (nontrivialDiscrepancyGraph f) σ := hGraphData.2.1
          have hp : (x, f x) ∈ nontrivialDiscrepancyGraph f :=
            ⟨rfl, hxZero, hxOne, hxFixed, hxComp⟩
          exact (hForw (x, f x) hp).1

/-- The meet of the four unary intrinsic stabilizers and the directed
nontrivial discrepancy-graph stabilizer attached to `f`. -/
def intrinsicHybridStabilizer (f : BoolSeq n → BoolSeq n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  relationStabilizer (zeroLocus f) ⊓
    (relationStabilizer (oneLocus f) ⊓
      (relationStabilizer (fixedLocus f) ⊓
        (relationStabilizer (complementLocus f) ⊓
          graphStabIn ⊤ (nontrivialDiscrepancyGraph f))))

theorem intrinsicHybridStabilizer_eq_Sym
    (f : BoolSeq n → BoolSeq n) :
    intrinsicHybridStabilizer f = Sym f := by
  apply le_antisymm
  · intro σ hσ
    rcases hσ with ⟨hZero, hRest⟩
    rcases hRest with ⟨hOne, hRest⟩
    rcases hRest with ⟨hFixed, hRest⟩
    rcases hRest with ⟨hComp, hGraph⟩
    exact mem_Sym_of_mem_intrinsicHybridStabilizers hZero hOne hFixed hComp hGraph
  · intro σ hσ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Sym_le_relationStabilizer_zeroLocus f hσ
    · exact Sym_le_relationStabilizer_oneLocus f hσ
    · exact Sym_le_relationStabilizer_fixedLocus f hσ
    · exact Sym_le_relationStabilizer_complementLocus f hσ
    · exact Sym_le_graphStabIn_nontrivialDiscrepancyGraph f hσ

end PermGroupBoolean.Q2fpf
