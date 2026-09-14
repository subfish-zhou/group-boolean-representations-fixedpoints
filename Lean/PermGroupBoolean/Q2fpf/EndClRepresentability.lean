import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- Every element of `G` commutes with every `G`-equivariant Boolean self-map,
so `G ≤ EndCl G`. -/
theorem le_EndCl (G : Subgroup (Equiv.Perm (Fin n))) :
    G ≤ EndCl G := by
  intro σ hσ f hf A
  exact hf σ hσ A

/-- An exact representability witness `f` with `Sym f = G` forces every
endomorphism-closure element to lie back in `G`. -/
theorem EndCl_le_of_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G) :
    EndCl G ≤ G := by
  intro σ hσ
  rcases hRep with ⟨f, hSym⟩
  have hf : IsGMap G f := by
    rw [← hSym]
    exact isGMap_Sym f
  have hσSym : σ ∈ Sym f := by
    intro A
    exact hσ f hf A
  simpa [hSym] using hσSym

/-- Representability makes the endomorphism closure exact. -/
theorem EndCl_eq_of_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hRep : Representable G) :
    EndCl G = G := by
  exact le_antisymm (EndCl_le_of_representable hRep) (le_EndCl G)

/-- A concrete outsider in `EndCl G` rules out representability. -/
theorem outsider_EndCl_implies_not_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσEnd : σ ∈ EndCl G) (hσOut : σ ∉ G) :
    ¬ Representable G := by
  intro hRep
  exact hσOut (EndCl_le_of_representable hRep hσEnd)

/-- A transport-back witness into the source together with preservation of every
target fixed by the source stabilizer forces membership in `EndCl G`. The
stabilizer-fixed condition is phrased using the stabilizer preorder
`BoolSeq.le G A B`, which every `G`-map target `f A` satisfies. -/
theorem mem_EndCl_of_stabilizerFixed_transport
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (htransport :
      ∀ A : BoolSeq n,
        ∃ γ : Equiv.Perm (Fin n), γ ∈ G ∧
          (A.rightAct σ).rightAct γ = A ∧
          ∀ B : BoolSeq n, BoolSeq.le G A B → B.rightAct (σ * γ) = B) :
    σ ∈ EndCl G := by
  intro f hf A
  rcases htransport A with ⟨γ, hγG, hAγ, hfix⟩
  have hle : BoolSeq.le G A (f A) := hf.le_apply A
  have hFixFA : (f A).rightAct (σ * γ) = f A := hfix (f A) hle
  have hLeft : f A = (f (A.rightAct σ)).rightAct γ := by
    simpa [hAγ] using hf γ hγG (A.rightAct σ)
  have hRight : f A = ((f A).rightAct σ).rightAct γ := by
    simpa [BoolSeq.rightAct_mul] using hFixFA.symm
  have hEq :
      (f (A.rightAct σ)).rightAct γ = ((f A).rightAct σ).rightAct γ :=
    hLeft.symm.trans hRight
  have hCancel := congrArg (fun x => x.rightAct γ⁻¹) hEq
  have hLeftCancel :
      ((f (A.rightAct σ)).rightAct γ).rightAct γ⁻¹ = f (A.rightAct σ) := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  have hRightCancel :
      (((f A).rightAct σ).rightAct γ).rightAct γ⁻¹ = (f A).rightAct σ := by
    rw [← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
  exact hLeftCancel ▸ hRightCancel ▸ hCancel

/-- Any existential outsider for `EndCl G` rules out representability. -/
theorem exists_outsider_EndCl_implies_not_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOut : ∃ σ : Equiv.Perm (Fin n), σ ∈ EndCl G ∧ σ ∉ G) :
    ¬ Representable G := by
  rcases hOut with ⟨σ, hσEnd, hσOut⟩
  exact outsider_EndCl_implies_not_representable hσEnd hσOut

/-- A strict enlargement `G < EndCl G` yields an outsider in `EndCl G`, hence
`G` is not representable. -/
theorem lt_EndCl_implies_not_representable
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hLt : G < EndCl G) :
    ¬ Representable G := by
  obtain ⟨σ, hσEnd, hσOut⟩ := SetLike.exists_of_lt hLt
  exact outsider_EndCl_implies_not_representable hσEnd hσOut

end PermGroupBoolean.Q2fpf
