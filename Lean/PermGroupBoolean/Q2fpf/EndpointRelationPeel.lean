import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The canonical uncoloured endpoint relation:
`{f 0 ∩ f 1, f 0, f 0 ∪ f 1}` with the middle element fixed as `f 0`. -/
def endpointRelation (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x = f BoolSeq.zero ⊓ f BoolSeq.one ∨
      x = f BoolSeq.zero ∨
      x = f BoolSeq.zero ⊔ f BoolSeq.one}

/-- Functional graph with the two endpoint source rows removed. -/
def nonendpointGraph (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ≠ BoolSeq.zero ∧ p.1 ≠ BoolSeq.one ∧ p.2 = f p.1}

@[simp] theorem mem_endpointRelation (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    x ∈ endpointRelation f ↔
      x = f BoolSeq.zero ⊓ f BoolSeq.one ∨
      x = f BoolSeq.zero ∨
      x = f BoolSeq.zero ⊔ f BoolSeq.one :=
  Iff.rfl

@[simp] theorem mem_nonendpointGraph (f : BoolSeq n → BoolSeq n) (p : BoolSeq n × BoolSeq n) :
    p ∈ nonendpointGraph f ↔
      p.1 ≠ BoolSeq.zero ∧ p.1 ≠ BoolSeq.one ∧ p.2 = f p.1 :=
  Iff.rfl

private theorem rightAct_inf
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x ⊓ y).rightAct σ = x.rightAct σ ⊓ y.rightAct σ := by
  funext i
  rfl

private theorem rightAct_sup
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x ⊔ y).rightAct σ = x.rightAct σ ⊔ y.rightAct σ := by
  funext i
  rfl

private theorem le_rightAct
    {x y : BoolSeq n} (hxy : x ≤ y) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ ≤ y.rightAct σ := by
  intro i
  exact hxy (σ i)

private theorem endpoint_inf_le_of_mem
    {f : BoolSeq n → BoolSeq n} {A : BoolSeq n}
    (hA : A ∈ endpointRelation f) :
    f BoolSeq.zero ⊓ f BoolSeq.one ≤ A := by
  rcases hA with rfl | rfl | rfl
  · exact le_rfl
  · exact inf_le_left
  · exact le_trans inf_le_left le_sup_left

private theorem le_endpoint_sup_of_mem
    {f : BoolSeq n → BoolSeq n} {A : BoolSeq n}
    (hA : A ∈ endpointRelation f) :
    A ≤ f BoolSeq.zero ⊔ f BoolSeq.one := by
  rcases hA with rfl | rfl | rfl
  · exact le_trans inf_le_left le_sup_left
  · exact le_sup_left
  · exact le_rfl

private theorem endpointRelation_mem_rightAct_of_fixEndpoints
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (ha : (f BoolSeq.zero).rightAct σ = f BoolSeq.zero)
    (hb : (f BoolSeq.one).rightAct σ = f BoolSeq.one)
    {A : BoolSeq n}
    (hA : A ∈ endpointRelation f) :
    A.rightAct σ ∈ endpointRelation f := by
  rcases hA with hA | hA | hA
  · subst hA
    exact Or.inl (by simp [rightAct_inf, ha, hb])
  · subst hA
    exact Or.inr (Or.inl ha)
  · subst hA
    exact Or.inr (Or.inr (by simp [rightAct_sup, ha, hb]))

theorem stabPointwise_pair_le_endpointRelation_relationStabilizer
    (f : BoolSeq n → BoolSeq n) :
    stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) ≤
      relationStabilizer (endpointRelation f) := by
  intro σ hσ A
  have ha : (f BoolSeq.zero).rightAct σ = f BoolSeq.zero := by
    exact hσ (f BoolSeq.zero) (by simp)
  have hb : (f BoolSeq.one).rightAct σ = f BoolSeq.one := by
    exact hσ (f BoolSeq.one) (by simp)
  constructor
  · intro hA
    exact endpointRelation_mem_rightAct_of_fixEndpoints (f := f) ha hb hA
  · intro hAσ
    have haInv : (f BoolSeq.zero).rightAct σ⁻¹ = f BoolSeq.zero := by
      have h :=
        congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) ha
      have h' : f BoolSeq.zero = (f BoolSeq.zero).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using h
      exact h'.symm
    have hbInv : (f BoolSeq.one).rightAct σ⁻¹ = f BoolSeq.one := by
      have h :=
        congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) hb
      have h' : f BoolSeq.one = (f BoolSeq.one).rightAct σ⁻¹ := by
        simpa [← BoolSeq.rightAct_mul] using h
      exact h'.symm
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ endpointRelation f :=
      endpointRelation_mem_rightAct_of_fixEndpoints
        (f := f) haInv hbInv hAσ
    simpa [← BoolSeq.rightAct_mul] using hBack

private theorem endpoint_inf_fixed_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (endpointRelation f)) :
    (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ =
      f BoolSeq.zero ⊓ f BoolSeq.one := by
  have hσinv : σ⁻¹ ∈ relationStabilizer (endpointRelation f) :=
    (relationStabilizer (endpointRelation f)).inv_mem hσ
  have hMem :
      (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ ∈ endpointRelation f := by
    exact (hσ (f BoolSeq.zero ⊓ f BoolSeq.one)).1 (by simp [endpointRelation])
  have hGe :
      f BoolSeq.zero ⊓ f BoolSeq.one ≤
        (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ :=
    endpoint_inf_le_of_mem (f := f) hMem
  have hLowerAll :
      ∀ z : BoolSeq n, z ∈ endpointRelation f →
        (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ ≤ z := by
    intro z hz
    have hzInv : z.rightAct σ⁻¹ ∈ endpointRelation f := (hσinv z).1 hz
    have hBase :
        f BoolSeq.zero ⊓ f BoolSeq.one ≤ z.rightAct σ⁻¹ :=
      endpoint_inf_le_of_mem (f := f) hzInv
    have hAct :
        (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ ≤
          (z.rightAct σ⁻¹).rightAct σ :=
      le_rightAct hBase σ
    simpa [← BoolSeq.rightAct_mul] using hAct
  have hLe :
      (f BoolSeq.zero ⊓ f BoolSeq.one).rightAct σ ≤
        f BoolSeq.zero ⊓ f BoolSeq.one :=
    hLowerAll _ (by simp [endpointRelation])
  exact le_antisymm hLe hGe

private theorem endpoint_sup_fixed_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (endpointRelation f)) :
    (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ =
      f BoolSeq.zero ⊔ f BoolSeq.one := by
  have hσinv : σ⁻¹ ∈ relationStabilizer (endpointRelation f) :=
    (relationStabilizer (endpointRelation f)).inv_mem hσ
  have hMem :
      (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ ∈ endpointRelation f := by
    exact (hσ (f BoolSeq.zero ⊔ f BoolSeq.one)).1 (by simp [endpointRelation])
  have hLe :
      (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ ≤
        f BoolSeq.zero ⊔ f BoolSeq.one :=
    le_endpoint_sup_of_mem (f := f) hMem
  have hUpperAll :
      ∀ z : BoolSeq n, z ∈ endpointRelation f →
        z ≤ (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ := by
    intro z hz
    have hzInv : z.rightAct σ⁻¹ ∈ endpointRelation f := (hσinv z).1 hz
    have hBase :
        z.rightAct σ⁻¹ ≤ f BoolSeq.zero ⊔ f BoolSeq.one :=
      le_endpoint_sup_of_mem (f := f) hzInv
    have hAct :
        (z.rightAct σ⁻¹).rightAct σ ≤
          (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ :=
      le_rightAct hBase σ
    simpa [← BoolSeq.rightAct_mul] using hAct
  have hGe :
      f BoolSeq.zero ⊔ f BoolSeq.one ≤
        (f BoolSeq.zero ⊔ f BoolSeq.one).rightAct σ :=
    hUpperAll _ (by simp [endpointRelation])
  exact le_antisymm hLe hGe

private theorem endpoint_middle_fixed_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (endpointRelation f)) :
    (f BoolSeq.zero).rightAct σ = f BoolSeq.zero := by
  let a : BoolSeq n := f BoolSeq.zero
  let b : BoolSeq n := f BoolSeq.one
  let c0 : BoolSeq n := a ⊓ b
  let c2 : BoolSeq n := a ⊔ b
  have hc0 : c0.rightAct σ = c0 := by
    simpa [a, b, c0] using endpoint_inf_fixed_of_mem_relationStabilizer (f := f) hσ
  have hc2 : c2.rightAct σ = c2 := by
    simpa [a, b, c2] using endpoint_sup_fixed_of_mem_relationStabilizer (f := f) hσ
  have hc0Inv : c0.rightAct σ⁻¹ = c0 := by
    have h :=
      congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) hc0
    have h' : c0 = c0.rightAct σ⁻¹ := by
      simpa [← BoolSeq.rightAct_mul] using h
    exact h'.symm
  have hc2Inv : c2.rightAct σ⁻¹ = c2 := by
    have h :=
      congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) hc2
    have h' : c2 = c2.rightAct σ⁻¹ := by
      simpa [← BoolSeq.rightAct_mul] using h
    exact h'.symm
  by_cases hEq0 : a = c0
  · calc
      a.rightAct σ = c0.rightAct σ := by simp [hEq0]
      _ = c0 := hc0
      _ = a := hEq0.symm
  · by_cases hEq2 : a = c2
    · calc
        a.rightAct σ = c2.rightAct σ := by simp [hEq2]
        _ = c2 := hc2
        _ = a := hEq2.symm
    · have hAσMem : a.rightAct σ ∈ endpointRelation f := by
        exact (hσ a).1 (by simp [endpointRelation, a])
      rcases hAσMem with hAσ0 | hAσa | hAσ2
      · exfalso
        have hTmp :=
          congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) hAσ0
        have hEq : a = c0 := by
          have hEq' : a = c0.rightAct σ⁻¹ := by
            simpa [a, b, c0, c2, ← BoolSeq.rightAct_mul] using hTmp
          simpa [hc0Inv] using hEq'
        exact hEq0 hEq
      · exact hAσa
      · exfalso
        have hTmp :=
          congrArg (fun x : BoolSeq n => x.rightAct σ⁻¹) hAσ2
        have hEq : a = c2 := by
          have hEq' : a = c2.rightAct σ⁻¹ := by
            simpa [a, b, c0, c2, ← BoolSeq.rightAct_mul] using hTmp
          simpa [hc2Inv] using hEq'
        exact hEq2 hEq

private theorem inf_sup_sup_inf_complement_eq_right
    (a b : BoolSeq n) :
    (a ⊓ b) ⊔ ((a ⊔ b) ⊓ a.complement) = b := by
  funext i
  by_cases hai : a i <;> by_cases hbi : b i <;> simp [BoolSeq.complement, hai, hbi]

private theorem endpoint_right_fixed_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer (endpointRelation f)) :
    (f BoolSeq.one).rightAct σ = f BoolSeq.one := by
  let a : BoolSeq n := f BoolSeq.zero
  let b : BoolSeq n := f BoolSeq.one
  have ha : a.rightAct σ = a := by
    simpa [a] using endpoint_middle_fixed_of_mem_relationStabilizer (f := f) hσ
  have hc0 : (a ⊓ b).rightAct σ = a ⊓ b := by
    simpa [a, b] using endpoint_inf_fixed_of_mem_relationStabilizer (f := f) hσ
  have hc2 : (a ⊔ b).rightAct σ = a ⊔ b := by
    simpa [a, b] using endpoint_sup_fixed_of_mem_relationStabilizer (f := f) hσ
  have haComp : a.complement.rightAct σ = a.complement := by
    have h := congrArg BoolSeq.complement ha
    simpa [complement_rightAct] using h
  have hbExpr : (a ⊓ b) ⊔ ((a ⊔ b) ⊓ a.complement) = b :=
    inf_sup_sup_inf_complement_eq_right a b
  calc
    b.rightAct σ = ((a ⊓ b) ⊔ ((a ⊔ b) ⊓ a.complement)).rightAct σ := by
      exact (congrArg (fun x : BoolSeq n => x.rightAct σ) hbExpr).symm
    _ = (a ⊓ b).rightAct σ ⊔ (((a ⊔ b) ⊓ a.complement).rightAct σ) := by
      simp [rightAct_sup]
    _ = (a ⊓ b).rightAct σ ⊔ ((a ⊔ b).rightAct σ ⊓ (a.complement.rightAct σ)) := by
      simp [rightAct_inf]
    _ = (a ⊓ b) ⊔ ((a ⊔ b) ⊓ a.complement) := by
      simp [hc0, hc2, haComp]
    _ = b := hbExpr

/-- Endpoint relation exactness:
`relationStabilizer E_f = stabPointwise {f 0, f 1}` with no distinctness
assumptions on endpoint payloads. -/
theorem endpointRelation_relationStabilizer_eq_stabPointwise
    (f : BoolSeq n → BoolSeq n) :
    relationStabilizer (endpointRelation f) =
      stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) := by
  apply le_antisymm
  · intro σ hσ
    intro x hx
    have hx' : x = f BoolSeq.zero ∨ x = f BoolSeq.one := by
      simpa using hx
    rcases hx' with rfl | rfl
    · exact endpoint_middle_fixed_of_mem_relationStabilizer (f := f) hσ
    · exact endpoint_right_fixed_of_mem_relationStabilizer (f := f) hσ
  · exact stabPointwise_pair_le_endpointRelation_relationStabilizer f

/-- Direct-FPF corollary for the endpoint relation, reusing
`Sym_relationDirectFPF_eq_relationStabilizer`. -/
theorem Sym_relationDirectFPF_endpointRelation_eq [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    Sym (relationDirectFPF (endpointRelation f)) =
      stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) := by
  rw [Sym_relationDirectFPF_eq_relationStabilizer]
  exact endpointRelation_relationStabilizer_eq_stabPointwise f

private theorem preservesPairwise_nonendpointGraph_of_mem_Sym
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym f) :
    preservesPairwise (nonendpointGraph f) σ := by
  intro p hp
  rcases hp with ⟨hp0, hp1, hp2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact hp0 ((rightAct_eq_zero_iff p.1 σ).1 h0)
  · intro h1
    exact hp1 ((rightAct_eq_one_iff p.1 σ).1 h1)
  · calc
      p.2.rightAct σ = (f p.1).rightAct σ := by simp [hp2]
      _ = f (p.1.rightAct σ) := (hσ p.1).symm

theorem graphStabIn_le_left
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (Γ : Set (BoolSeq n × BoolSeq n)) :
    graphStabIn Δ Γ ≤ Δ := by
  intro σ hσ
  exact (graphStabIn_mem_iff Δ Γ σ).1 hσ |>.1

theorem Sym_le_graphStabIn_top_nonendpointGraph
    (f : BoolSeq n → BoolSeq n) :
    Sym f ≤ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) := by
  intro σ hσ
  refine ⟨by simp, ?_, ?_⟩
  · exact preservesPairwise_nonendpointGraph_of_mem_Sym (f := f) hσ
  · have hσInv : σ⁻¹ ∈ Sym f := (Sym f).inv_mem hσ
    exact preservesPairwise_nonendpointGraph_of_mem_Sym (f := f) hσInv

/-- Membership form of endpoint relation peel. -/
theorem EndpointRelationPeel_mem_iff
    (f : BoolSeq n → BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ Sym f ↔
      σ ∈ relationStabilizer (endpointRelation f) ∧
        σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) := by
  constructor
  · intro hσ
    have hRel : σ ∈ relationStabilizer (endpointRelation f) := by
      have hPoint : σ ∈ stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) := by
        intro x hx
        have hx' : x = f BoolSeq.zero ∨ x = f BoolSeq.one := by
          simpa using hx
        rcases hx' with rfl | rfl
        · simpa [zero_rightAct] using (hσ BoolSeq.zero).symm
        · simpa [one_rightAct] using (hσ BoolSeq.one).symm
      simpa [endpointRelation_relationStabilizer_eq_stabPointwise (f := f)] using hPoint
    exact ⟨hRel, Sym_le_graphStabIn_top_nonendpointGraph f hσ⟩
  · rintro ⟨hRel, hGraph⟩
    have hPoint : σ ∈ stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) := by
      simpa [endpointRelation_relationStabilizer_eq_stabPointwise (f := f)] using hRel
    have hZero : (f BoolSeq.zero).rightAct σ = f BoolSeq.zero := by
      exact hPoint _ (by simp)
    have hOne : (f BoolSeq.one).rightAct σ = f BoolSeq.one := by
      exact hPoint _ (by simp)
    have hForward :
        preservesPairwise (nonendpointGraph f) σ :=
      (graphStabIn_mem_iff (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) σ).1 hGraph |>.2.1
    intro A
    by_cases hA0 : A = BoolSeq.zero
    · simpa [hA0, zero_rightAct] using hZero.symm
    · by_cases hA1 : A = BoolSeq.one
      · simpa [hA1, one_rightAct] using hOne.symm
      · have hPair : (A, f A) ∈ nonendpointGraph f := ⟨hA0, hA1, rfl⟩
        have hImage : (A.rightAct σ, (f A).rightAct σ) ∈ nonendpointGraph f :=
          hForward (A, f A) hPair
        exact hImage.2.2.symm

/-- **EndpointRelationPeel** headline theorem:
full symmetry = endpoint relation cut ⊓ nonendpoint graph stabilizer. -/
theorem EndpointRelationPeel
    (f : BoolSeq n → BoolSeq n) :
    Sym f =
      relationStabilizer (endpointRelation f) ⊓
        graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) := by
  ext σ
  exact EndpointRelationPeel_mem_iff f σ

/-- Sector membership form of endpoint relation peel. -/
theorem EndpointRelationPeel_sector_mem_iff
    (f : BoolSeq n → BoolSeq n)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ Δ ⊓ Sym f ↔
      σ ∈ (Δ ⊓ relationStabilizer (endpointRelation f)) ∧
        σ ∈ graphStabIn Δ (nonendpointGraph f) := by
  constructor
  · rintro ⟨hΔ, hSym⟩
    rcases (EndpointRelationPeel_mem_iff f σ).1 hSym with ⟨hRel, hGraphTop⟩
    have hForward :
        preservesPairwise (nonendpointGraph f) σ :=
      (graphStabIn_mem_iff (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) σ).1 hGraphTop |>.2.1
    have hBackward :
        preservesPairwise (nonendpointGraph f) σ⁻¹ :=
      (graphStabIn_mem_iff (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) σ).1 hGraphTop |>.2.2
    refine ⟨⟨hΔ, hRel⟩, ⟨hΔ, hForward, hBackward⟩⟩
  · rintro ⟨hΔRel, hGraphΔ⟩
    rcases hΔRel with ⟨hΔ, hRel⟩
    have hForward :
        preservesPairwise (nonendpointGraph f) σ :=
      (graphStabIn_mem_iff Δ (nonendpointGraph f) σ).1 hGraphΔ |>.2.1
    have hBackward :
        preservesPairwise (nonendpointGraph f) σ⁻¹ :=
      (graphStabIn_mem_iff Δ (nonendpointGraph f) σ).1 hGraphΔ |>.2.2
    have hGraphTop :
        σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (nonendpointGraph f) := by
      exact ⟨by simp, hForward, hBackward⟩
    have hSym : σ ∈ Sym f := (EndpointRelationPeel_mem_iff f σ).2 ⟨hRel, hGraphTop⟩
    exact ⟨hΔ, hSym⟩

/-- Sector form:
`Δ ⊓ Sym f = (Δ ⊓ endpoint-cut) ⊓ graphStabIn Δ Γ°`. -/
theorem EndpointRelationPeel_sector
    (f : BoolSeq n → BoolSeq n)
    (Δ : Subgroup (Equiv.Perm (Fin n))) :
    Δ ⊓ Sym f =
      (Δ ⊓ relationStabilizer (endpointRelation f)) ⊓
        graphStabIn Δ (nonendpointGraph f) := by
  ext σ
  constructor
  · intro hσ
    exact EndpointRelationPeel_sector_mem_iff f Δ σ |>.1 hσ
  · intro hσ
    rcases hσ with ⟨hΔRel, hGraph⟩
    exact (EndpointRelationPeel_sector_mem_iff f Δ σ).2 ⟨hΔRel, hGraph⟩

/-- Residual exactness inside the endpoint sector:
if `Sym f = G` and `H := relationStabilizer E_f`, then `graphStabIn H Γ_f° = G`. -/
theorem EndpointRelationPeel_residual_exact
    (f : BoolSeq n → BoolSeq n)
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hSym : Sym f = G) :
    graphStabIn (relationStabilizer (endpointRelation f)) (nonendpointGraph f) = G := by
  let H : Subgroup (Equiv.Perm (Fin n)) := relationStabilizer (endpointRelation f)
  have hSector :
      H ⊓ Sym f =
        (H ⊓ relationStabilizer (endpointRelation f)) ⊓
          graphStabIn H (nonendpointGraph f) :=
    EndpointRelationPeel_sector (f := f) H
  have hSymLeH : Sym f ≤ H := by
    intro σ hσ
    exact (EndpointRelationPeel_mem_iff f σ).1 hσ |>.1
  have hLeft : H ⊓ Sym f = Sym f := inf_eq_right.mpr hSymLeH
  have hGraphLeH : graphStabIn H (nonendpointGraph f) ≤ H :=
    graphStabIn_le_left H (nonendpointGraph f)
  have hRight :
      (H ⊓ relationStabilizer (endpointRelation f)) ⊓
          graphStabIn H (nonendpointGraph f) =
        graphStabIn H (nonendpointGraph f) := by
    have hHH : H ⊓ relationStabilizer (endpointRelation f) = H := by
      simp [H]
    rw [hHH]
    exact inf_eq_right.mpr hGraphLeH
  calc
    graphStabIn (relationStabilizer (endpointRelation f)) (nonendpointGraph f)
        = graphStabIn H (nonendpointGraph f) := by simp [H]
    _ = Sym f := by
      have hEq : Sym f = graphStabIn H (nonendpointGraph f) := by
        calc
          Sym f = H ⊓ Sym f := hLeft.symm
          _ = (H ⊓ relationStabilizer (endpointRelation f)) ⊓
                graphStabIn H (nonendpointGraph f) := hSector
          _ = graphStabIn H (nonendpointGraph f) := hRight
      exact hEq.symm
    _ = G := hSym

/-- Strict-cut/no-contribution dichotomy for endpoint peel in any ambient `Δ`. -/
theorem EndpointRelationPeel_strictCut_or_noContribution
    (f : BoolSeq n → BoolSeq n)
    (Δ : Subgroup (Equiv.Perm (Fin n))) :
    (Δ ⊓ relationStabilizer (endpointRelation f)) < Δ ∨
      Δ ≤ relationStabilizer (endpointRelation f) := by
  by_cases hEq : Δ ⊓ relationStabilizer (endpointRelation f) = Δ
  · right
    intro σ hσΔ
    have hσ : σ ∈ Δ ⊓ relationStabilizer (endpointRelation f) := by
      simpa [hEq] using hσΔ
    exact hσ.2
  · left
    exact lt_of_le_of_ne inf_le_left hEq

/-- No-contribution branch: if endpoint cut leaves ambient unchanged, residual
sector is exactly the nonendpoint graph stabilizer in that ambient. -/
theorem EndpointRelationPeel_noContribution_residual
    (f : BoolSeq n → BoolSeq n)
    (Δ : Subgroup (Equiv.Perm (Fin n)))
    (hΔ : Δ ≤ relationStabilizer (endpointRelation f)) :
    Δ ⊓ Sym f = graphStabIn Δ (nonendpointGraph f) := by
  calc
    Δ ⊓ Sym f
        = (Δ ⊓ relationStabilizer (endpointRelation f)) ⊓
            graphStabIn Δ (nonendpointGraph f) :=
      EndpointRelationPeel_sector (f := f) Δ
    _ = Δ ⊓ graphStabIn Δ (nonendpointGraph f) := by
      rw [inf_eq_left.mpr hΔ]
    _ = graphStabIn Δ (nonendpointGraph f) := by
      exact inf_eq_right.mpr (graphStabIn_le_left Δ (nonendpointGraph f))

private theorem zero_in_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.zero : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  funext i
  simp [BoolSeq.zero, BoolSeq.rightAct]

private theorem one_in_fullyFixed
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (BoolSeq.one : BoolSeq n) ∈ fullyFixed G := by
  intro σ hσ
  funext i
  simp [BoolSeq.one, BoolSeq.rightAct]

private theorem isGMap_image_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f)
    {x : BoolSeq n}
    (hx : x ∈ fullyFixed G) :
    f x ∈ fullyFixed G := by
  intro σ hσ
  have h := hf σ hσ x
  rw [hx σ hσ] at h
  exact h.symm

/-- Outside boundary: for a `G`-map, endpoint payload stabilizer contains
`outsideStab G`, so once recursion enters outside sector the endpoint cut no
longer shrinks ambient. -/
theorem EndpointRelationPeel_outside_boundary
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hf : IsGMap G f) :
    outsideStab G ≤ relationStabilizer (endpointRelation f) := by
  intro σ hσU
  have hZeroImg : f BoolSeq.zero ∈ fullyFixed G :=
    isGMap_image_fullyFixed hf (zero_in_fullyFixed G)
  have hOneImg : f BoolSeq.one ∈ fullyFixed G :=
    isGMap_image_fullyFixed hf (one_in_fullyFixed G)
  have hPoint :
      σ ∈ stabPointwise ({f BoolSeq.zero, f BoolSeq.one} : Set (BoolSeq n)) := by
    intro x hx
    have hx' : x = f BoolSeq.zero ∨ x = f BoolSeq.one := by
      simpa using hx
    rcases hx' with rfl | rfl
    · exact hσU _ hZeroImg
    · exact hσU _ hOneImg
  simpa [endpointRelation_relationStabilizer_eq_stabPointwise (f := f)] using hPoint

end PermGroupBoolean.Q2fpf
