import PermGroupBoolean.Q2fpf.SourceStabilizerTargetSupply
import PermGroupBoolean.Q2fpf.IncidenceTwoRelationFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- `SameStabilizerPointCells G H` says that `G ≤ H` and, for every Boolean
source `A`, the source stabilizers `H_A` and `G_A` induce the same actual orbit
relation on ground points. -/
def SameStabilizerPointCells
    (G H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  G ≤ H ∧
    ∀ (A : BoolSeq n) (x y : Fin n),
      sourceStabilizerGroundOrbitRel H A x y ↔
        sourceStabilizerGroundOrbitRel G A x y

/-- Equality of source-stabilizer point cells forces the same Boolean targets
to be fixed by the source stabilizer. -/
theorem stabilizerFixed_iff_of_sameStabilizerPointCells
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hcells : SameStabilizerPointCells G H)
    (A B : BoolSeq n) :
    (∀ σ ∈ sourceStabilizer H A, B.rightAct σ = B) ↔
      ∀ σ ∈ sourceStabilizer G A, B.rightAct σ = B := by
  rw [fixedTargets_iff_orbit_constant (G := H) (x := A) (t := B)]
  rw [fixedTargets_iff_orbit_constant (G := G) (x := A) (t := B)]
  constructor
  · intro h i j hij
    exact h ((hcells.2 A i j).2 hij)
  · intro h i j hij
    exact h ((hcells.2 A i j).1 hij)

/-- Same actual source-stabilizer point cells imply the same actual `BoolSeq`
orbits: every `H`-transport of a source can be matched by a `G`-transport. -/
theorem same_boolSeq_orbits_of_sameStabilizerPointCells
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hcells : SameStabilizerPointCells G H) :
    ∀ A : BoolSeq n, ∀ σ : Equiv.Perm (Fin n), σ ∈ H →
      ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ A.rightAct σ = A.rightAct g := by
  let P : ℕ → Prop := fun m =>
    ∀ A : BoolSeq n, rank A = m →
      ∀ σ : Equiv.Perm (Fin n), σ ∈ H →
        ∃ g : Equiv.Perm (Fin n), g ∈ G ∧ A.rightAct σ = A.rightAct g
  have hP : ∀ m, P m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih A hRankA σ hσ
    by_cases hm : m = 0
    · have hCardZero : A.lambda.card = 0 := by
        simpa [rank, hm] using hRankA
      have hLambdaZero : A.lambda = ∅ := Finset.card_eq_zero.mp hCardZero
      have hAZero : A = BoolSeq.zero := by
        apply BoolSeq.ext_lambda
        simpa using hLambdaZero
      refine ⟨1, G.one_mem, ?_⟩
      simp [hAZero]
    · have hRankPos : 0 < rank A := by
        rw [hRankA]
        exact Nat.pos_of_ne_zero hm
      have hCardPos : 0 < A.lambda.card := by
        simpa [rank] using hRankPos
      obtain ⟨i, hiMem⟩ := Finset.card_pos.mp hCardPos
      have hi : A i = true := (BoolSeq.mem_lambda A i).1 hiMem
      let B := eraseBit A i
      have hBlt : rank B < m := by
        have hlt : rank B < rank A := by
          simpa [B] using rank_lt_of_eraseBit_of_true A i hi
        exact hRankA ▸ hlt
      obtain ⟨γ, hγG, hBσγ⟩ := ih (rank B) hBlt B rfl σ hσ
      let C := B.rightAct σ
      let j : Fin n := σ⁻¹ i
      let k : Fin n := γ⁻¹ i
      have hγH : γ ∈ H := hcells.1 hγG
      have hδH : γ⁻¹ * σ ∈ H := H.mul_mem (H.inv_mem hγH) hσ
      have hCfix : C.rightAct (γ⁻¹ * σ) = C := by
        calc
          C.rightAct (γ⁻¹ * σ)
              = ((B.rightAct γ).rightAct (γ⁻¹ * σ)) := by
                  rw [show C = B.rightAct γ by simpa [C] using hBσγ]
          _ = B.rightAct (γ * (γ⁻¹ * σ)) := by
                rw [← BoolSeq.rightAct_mul]
          _ = B.rightAct σ := by
                simp
          _ = C := rfl
      have hHrel : sourceStabilizerGroundOrbitRel H C j k := by
        refine ⟨⟨γ⁻¹ * σ, ⟨hδH, hCfix⟩⟩, ?_⟩
        change (γ⁻¹ * σ) (σ⁻¹ i) = γ⁻¹ i
        simp
      have hGrel : sourceStabilizerGroundOrbitRel G C j k :=
        (hcells.2 C j k).1 hHrel
      rcases hGrel with ⟨τ, hτjk⟩
      have hτG : (τ : Equiv.Perm (Fin n)) ∈ G := τ.property.1
      have hCfixτ : C.rightAct (τ : Equiv.Perm (Fin n)) = C := τ.property.2
      have hτinvk : ((τ : Equiv.Perm (Fin n))⁻¹) k = j := by
        rw [← hτjk]
        simp
      have hAdd : A = addBit B i := by
        simpa [B] using (addBit_eraseBit_of_true (x := A) (i := i) hi).symm
      have hAσ : A.rightAct σ = addBit C j := by
        calc
          A.rightAct σ = (addBit B i).rightAct σ := by
            rw [hAdd]
          _ = addBit (B.rightAct σ) (σ⁻¹ i) := rightAct_addBit B σ i
          _ = addBit C j := rfl
      have hAγ : A.rightAct γ = addBit C k := by
        calc
          A.rightAct γ = (addBit B i).rightAct γ := by
            rw [hAdd]
          _ = addBit (B.rightAct γ) (γ⁻¹ i) := rightAct_addBit B γ i
          _ = addBit C k := by
            rw [← hBσγ]
      have hAγτ : A.rightAct (γ * (τ : Equiv.Perm (Fin n))) = addBit C j := by
        calc
          A.rightAct (γ * (τ : Equiv.Perm (Fin n)))
              = (A.rightAct γ).rightAct (τ : Equiv.Perm (Fin n)) := by
                  rw [BoolSeq.rightAct_mul]
          _ = (addBit C k).rightAct (τ : Equiv.Perm (Fin n)) := by
                rw [hAγ]
          _ = addBit (C.rightAct (τ : Equiv.Perm (Fin n)))
                (((τ : Equiv.Perm (Fin n))⁻¹) k) := by
                  rw [rightAct_addBit]
          _ = addBit C j := by
                rw [hCfixτ, hτinvk]
      refine ⟨γ * (τ : Equiv.Perm (Fin n)), G.mul_mem hγG hτG, ?_⟩
      exact hAσ.trans hAγτ.symm
  intro A σ hσ
  exact hP (rank A) A rfl σ hσ

/-- Every `G`-equivariant Boolean endomap is automatically `H`-equivariant once
the source stabilizers of `G` and `H` have the same point cells. -/
theorem isGMap_mono_of_sameStabilizerPointCells
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hcells : SameStabilizerPointCells G H)
    {f : BoolSeq n → BoolSeq n} :
    IsGMap G f → IsGMap H f := by
  intro hf σ hσ A
  obtain ⟨g, hgG, hAσg⟩ :=
    same_boolSeq_orbits_of_sameStabilizerPointCells hcells A σ hσ
  have hgH : g ∈ H := hcells.1 hgG
  have hFixG : ∀ τ ∈ sourceStabilizer G A, (f A).rightAct τ = f A := by
    intro τ hτ
    have hEq := hf τ hτ.1 A
    rw [hτ.2] at hEq
    exact hEq.symm
  have hFixH : ∀ τ ∈ sourceStabilizer H A, (f A).rightAct τ = f A :=
    (stabilizerFixed_iff_of_sameStabilizerPointCells hcells A (f A)).2 hFixG
  have huFix : (f A).rightAct (σ * g⁻¹) = f A := by
    apply hFixH
    refine ⟨H.mul_mem hσ (H.inv_mem hgH), ?_⟩
    calc
      A.rightAct (σ * g⁻¹) = (A.rightAct σ).rightAct g⁻¹ := by
        rw [BoolSeq.rightAct_mul]
      _ = (A.rightAct g).rightAct g⁻¹ := by
        rw [hAσg]
      _ = A := by
        rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have hRightActEq : (f A).rightAct σ = (f A).rightAct g := by
    calc
      (f A).rightAct σ = (f A).rightAct ((σ * g⁻¹) * g) := by
        simp [mul_assoc]
      _ = ((f A).rightAct (σ * g⁻¹)).rightAct g := by
        rw [BoolSeq.rightAct_mul]
      _ = (f A).rightAct g := by
        rw [huFix]
  calc
    f (A.rightAct σ) = f (A.rightAct g) := by
      rw [hAσg]
    _ = (f A).rightAct g := hf g hgG A
    _ = (f A).rightAct σ := hRightActEq.symm

/-- Same source-stabilizer point cells force the whole extension subgroup `H`
into the endomorphism closure of `G`. -/
theorem le_EndCl_of_sameStabilizerPointCells
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hcells : SameStabilizerPointCells G H) :
    H ≤ EndCl G := by
  intro σ hσ f hf A
  exact isGMap_mono_of_sameStabilizerPointCells hcells hf σ hσ A

/-- Any chosen generator or element of the extension subgroup `H` lies in
`EndCl G` once the two source-stabilizer point-cell systems agree. -/
theorem mem_EndCl_of_extension_sameStabilizerPointCells
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (hcells : SameStabilizerPointCells G H)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H) :
    σ ∈ EndCl G :=
  le_EndCl_of_sameStabilizerPointCells hcells hσ

end PermGroupBoolean.Q2fpf
