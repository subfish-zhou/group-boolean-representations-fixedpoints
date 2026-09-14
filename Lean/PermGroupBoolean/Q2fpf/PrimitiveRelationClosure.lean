import PermGroupBoolean.Q2fpf.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

@[simp] theorem zero_rightAct (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := by
  funext i
  simp [BoolSeq.zero, BoolSeq.rightAct]

@[simp] theorem one_rightAct (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
  funext i
  simp [BoolSeq.one, BoolSeq.rightAct]

theorem complement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).complement = x.complement.rightAct σ := by
  funext i
  simp [BoolSeq.complement, BoolSeq.rightAct]

theorem rightAct_eq_zero_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.zero ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using h'
  · intro h
    simp [h]

theorem rightAct_eq_one_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ = BoolSeq.one ↔ x = BoolSeq.one := by
  constructor
  · intro h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using h'
  · intro h
    simp [h]

theorem complement_eq_zero_iff (x : BoolSeq n) :
    x.complement = BoolSeq.zero ↔ x = BoolSeq.one := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    simpa [h]

theorem complement_ne_self [NeZero n] (x : BoolSeq n) :
    x.complement ≠ x := by
  intro h
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hi := congrFun h i
  simp [BoolSeq.complement] at hi

theorem one_ne_zero [NeZero n] : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
  intro h
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hi := congrFun h i
  simp [BoolSeq.one, BoolSeq.zero] at hi

/-- Setwise stabilizer of a Boolean relation `R ⊆ 2^Ω`. -/
def relationStabilizer (R : Set (BoolSeq n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ A : BoolSeq n, A ∈ R ↔ A.rightAct σ ∈ R}
  one_mem' := by
    intro A; exact Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ A
    constructor
    · intro hA
      have hAσ : A.rightAct σ ∈ R := (hσ A).1 hA
      have hAστ : (A.rightAct σ).rightAct τ ∈ R := (hτ (A.rightAct σ)).1 hAσ
      simpa [BoolSeq.rightAct_mul] using hAστ
    · intro hAστ
      have hAστ' : (A.rightAct σ).rightAct τ ∈ R := by
        simpa [BoolSeq.rightAct_mul] using hAστ
      have hAσ : A.rightAct σ ∈ R := (hτ (A.rightAct σ)).2 hAστ'
      exact (hσ A).2 hAσ
  inv_mem' := by
    intro σ hσ A
    constructor
    · intro hA
      have hA' : (A.rightAct σ⁻¹).rightAct σ ∈ R := by
        simpa [← BoolSeq.rightAct_mul] using hA
      exact (hσ (A.rightAct σ⁻¹)).2 hA'
    · intro hAinv
      have hA' : (A.rightAct σ⁻¹).rightAct σ ∈ R := (hσ (A.rightAct σ⁻¹)).1 hAinv
      simpa [← BoolSeq.rightAct_mul] using hA'

/-- Endpoint-pruned part `R° = R \ {0, 1}`. -/
def relationInterior (R : Set (BoolSeq n)) : Set (BoolSeq n) :=
  {A | A ∈ R ∧ A ≠ BoolSeq.zero ∧ A ≠ BoolSeq.one}

/-- Explicit ordinary-relation compiler:
`F_R(A) = 0` on `R°`, `F_R(0) = 1`, and `F_R(A) = Aᶜ` otherwise. -/
noncomputable def relationDirectFPF (R : Set (BoolSeq n)) : BoolSeq n → BoolSeq n := by
  classical
  intro A
  exact
    if hR : A ∈ relationInterior R then BoolSeq.zero
    else if h0 : A = BoolSeq.zero then BoolSeq.one
    else A.complement

theorem mem_relationInterior_of_relationDirectFPF_eq_zero
    (R : Set (BoolSeq n)) {A : BoolSeq n}
    (hA0 : A ≠ BoolSeq.zero) (hA1 : A ≠ BoolSeq.one)
    (hF : relationDirectFPF R A = BoolSeq.zero) :
    A ∈ relationInterior R := by
  classical
  unfold relationDirectFPF at hF
  by_cases hIn : A ∈ relationInterior R
  · exact hIn
  · by_cases h0 : A = BoolSeq.zero
    · exact (hA0 h0).elim
    · have hComp : A.complement = BoolSeq.zero := by
        simpa [hIn, h0] using hF
      have hAone : A = BoolSeq.one := (complement_eq_zero_iff A).1 hComp
      exact (hA1 hAone).elim

theorem relationDirectFPF_fixedPointFree [NeZero n]
    (R : Set (BoolSeq n)) :
    FixedPointFree (relationDirectFPF R) := by
  classical
  intro A
  by_cases hIn : A ∈ relationInterior R
  · have hA0 : A ≠ BoolSeq.zero := hIn.2.1
    simpa [relationDirectFPF, hIn, eq_comm] using hA0
  · by_cases h0 : A = BoolSeq.zero
    · subst h0
      simpa [relationDirectFPF, hIn] using (one_ne_zero (n := n))
    · simpa [relationDirectFPF, hIn, h0] using complement_ne_self (n := n) A

theorem relationInterior_mem_of_mem_relationStabilizer
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer R) {A : BoolSeq n}
    (hA : A ∈ relationInterior R) :
    A.rightAct σ ∈ relationInterior R := by
  refine ⟨(hσ A).1 hA.1, ?_, ?_⟩
  · intro hZero
    exact hA.2.1 ((rightAct_eq_zero_iff A σ).1 hZero)
  · intro hOne
    exact hA.2.2 ((rightAct_eq_one_iff A σ).1 hOne)

theorem relationInterior_mem_iff_of_mem_relationStabilizer
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ relationStabilizer R) (A : BoolSeq n) :
    A ∈ relationInterior R ↔ A.rightAct σ ∈ relationInterior R := by
  constructor
  · exact relationInterior_mem_of_mem_relationStabilizer hσ
  · intro hAσ
    have hσinv : σ⁻¹ ∈ relationStabilizer R := (relationStabilizer R).inv_mem hσ
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ relationInterior R :=
      relationInterior_mem_of_mem_relationStabilizer hσinv hAσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem relationStabilizer_le_Sym_relationDirectFPF
    (R : Set (BoolSeq n)) :
    relationStabilizer R ≤ Sym (relationDirectFPF R) := by
  classical
  intro σ hσ A
  have hInt :
      A ∈ relationInterior R ↔ A.rightAct σ ∈ relationInterior R :=
    relationInterior_mem_iff_of_mem_relationStabilizer hσ A
  by_cases hAIn : A ∈ relationInterior R
  · have hAσIn : A.rightAct σ ∈ relationInterior R := hInt.1 hAIn
    calc
      relationDirectFPF R (A.rightAct σ)
          = BoolSeq.zero := by simp [relationDirectFPF, hAσIn]
      _ = (relationDirectFPF R A).rightAct σ := by simp [relationDirectFPF, hAIn]
  · by_cases hA0 : A = BoolSeq.zero
    · subst hA0
      have hAσ0 : (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := zero_rightAct σ
      simpa [relationDirectFPF, hAIn, hAσ0]
    · have hAσIn : A.rightAct σ ∉ relationInterior R := by
        intro h
        exact hAIn (hInt.2 h)
      have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
        intro h
        exact hA0 ((rightAct_eq_zero_iff A σ).1 h)
      have hAeval : relationDirectFPF R A = A.complement := by
        simp [relationDirectFPF, hAIn, hA0]
      have hAσeval : relationDirectFPF R (A.rightAct σ) = (A.rightAct σ).complement := by
        simp [relationDirectFPF, hAσIn, hAσ0]
      calc
        relationDirectFPF R (A.rightAct σ)
            = (A.rightAct σ).complement := hAσeval
        _ = (A.complement).rightAct σ := complement_rightAct A σ
        _ = (relationDirectFPF R A).rightAct σ := by rw [hAeval]

theorem relationInterior_mem_image_of_mem_Sym
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (relationDirectFPF R)) {A : BoolSeq n}
    (hA : A ∈ relationInterior R) :
    A.rightAct σ ∈ relationInterior R := by
  classical
  have hMap : relationDirectFPF R (A.rightAct σ) = BoolSeq.zero := by
    have hσA : relationDirectFPF R (A.rightAct σ) = (relationDirectFPF R A).rightAct σ :=
      hσ A
    have hAeval : relationDirectFPF R A = BoolSeq.zero := by
      simp [relationDirectFPF, hA]
    calc
      relationDirectFPF R (A.rightAct σ)
          = (relationDirectFPF R A).rightAct σ := hσA
      _ = BoolSeq.zero.rightAct σ := by rw [hAeval]
      _ = BoolSeq.zero := by simp
  have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
    intro hZero
    exact hA.2.1 ((rightAct_eq_zero_iff A σ).1 hZero)
  have hAσ1 : A.rightAct σ ≠ BoolSeq.one := by
    intro hOne
    exact hA.2.2 ((rightAct_eq_one_iff A σ).1 hOne)
  exact mem_relationInterior_of_relationDirectFPF_eq_zero R hAσ0 hAσ1 hMap

theorem relationInterior_mem_iff_of_mem_Sym
    {R : Set (BoolSeq n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (relationDirectFPF R)) (A : BoolSeq n) :
    A ∈ relationInterior R ↔ A.rightAct σ ∈ relationInterior R := by
  constructor
  · exact relationInterior_mem_image_of_mem_Sym hσ
  · intro hAσ
    have hσinv : σ⁻¹ ∈ Sym (relationDirectFPF R) := (Sym (relationDirectFPF R)).inv_mem hσ
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ relationInterior R :=
      relationInterior_mem_image_of_mem_Sym hσinv hAσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_relationDirectFPF_le_relationStabilizer
    (R : Set (BoolSeq n)) :
    Sym (relationDirectFPF R) ≤ relationStabilizer R := by
  intro σ hσ A
  by_cases hA0 : A = BoolSeq.zero
  · subst hA0
    simp
  · by_cases hA1 : A = BoolSeq.one
    · subst hA1
      simp
    · have hAσ0 : A.rightAct σ ≠ BoolSeq.zero := by
        intro hZero
        exact hA0 ((rightAct_eq_zero_iff A σ).1 hZero)
      have hAσ1 : A.rightAct σ ≠ BoolSeq.one := by
        intro hOne
        exact hA1 ((rightAct_eq_one_iff A σ).1 hOne)
      have hInt :
          A ∈ relationInterior R ↔ A.rightAct σ ∈ relationInterior R :=
        relationInterior_mem_iff_of_mem_Sym hσ A
      have hAinR :
          A ∈ R ↔ A ∈ relationInterior R := by
        simp [relationInterior, hA0, hA1]
      have hAσinR :
          A.rightAct σ ∈ R ↔ A.rightAct σ ∈ relationInterior R := by
        simp [relationInterior, hAσ0, hAσ1]
      exact hAinR.trans (hInt.trans hAσinR.symm)

/-- Exact symmetry of the direct primitive relation compiler. -/
theorem Sym_relationDirectFPF_eq_relationStabilizer
    (R : Set (BoolSeq n)) :
    Sym (relationDirectFPF R) = relationStabilizer R := by
  exact le_antisymm
    (Sym_relationDirectFPF_le_relationStabilizer R)
    (relationStabilizer_le_Sym_relationDirectFPF R)

/-- Final direct compiler endpoint from an exact ordinary relation:
`relationStabilizer R = G` gives genuine `FPFRepresentable G`. -/
theorem FPFRepresentable_of_relationStabilizer_eq [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {R : Set (BoolSeq n)}
    (hR : relationStabilizer R = G) :
    FPFRepresentable G := by
  refine ⟨relationDirectFPF R, ?_, relationDirectFPF_fixedPointFree (n := n) R⟩
  rw [Sym_relationDirectFPF_eq_relationStabilizer, hR]

/-- Endomorphism-closure of `G`: permutations commuting with every
`G`-equivariant Boolean self-map. -/
def EndCl (G : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ f : BoolSeq n → BoolSeq n, IsGMap G f →
    ∀ A : BoolSeq n, f (A.rightAct σ) = (f A).rightAct σ}
  one_mem' := by
    intro f hf A
    simp
  mul_mem' := by
    intro σ τ hσ hτ f hf A
    rw [BoolSeq.rightAct_mul]
    rw [hτ f hf (A.rightAct σ)]
    rw [hσ f hf A]
    rw [← BoolSeq.rightAct_mul]
  inv_mem' := by
    intro σ hσ f hf A
    have h := hσ f hf (A.rightAct σ⁻¹)
    have hA : f A = (f (A.rightAct σ⁻¹)).rightAct σ := by
      simpa [← BoolSeq.rightAct_mul] using h
    have h' := congrArg (fun y => y.rightAct σ⁻¹) hA
    have h'' : (f A).rightAct σ⁻¹ = f (A.rightAct σ⁻¹) := by
      simpa [← BoolSeq.rightAct_mul] using h'
    exact h''.symm

theorem EndCl_mem_outsideStab
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ EndCl G) :
    σ ∈ outsideStab G := by
  intro C hC
  let f : BoolSeq n → BoolSeq n := fun _ => C
  have hf : IsGMap G f := IsGMap.const_isGMap G C hC
  have hComm : f (C.rightAct σ) = (f C).rightAct σ := hσ f hf C
  simpa [f] using hComm.symm

theorem EndCl_le_outsideStab (G : Subgroup (Equiv.Perm (Fin n))) :
    EndCl G ≤ outsideStab G := by
  intro σ hσ
  exact EndCl_mem_outsideStab hσ

/-- Extend one active label to a total map by identity off its source. -/
noncomputable def extendActiveLabelMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) : BoolSeq n → BoolSeq n := by
  classical
  intro A
  exact if A ∈ α.source then α.label A else A

theorem source_mem_iff_rightAct_mem
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) {σ : Equiv.Perm (Fin n)} (hσG : σ ∈ G)
    (A : BoolSeq n) :
    A ∈ α.source ↔ A.rightAct σ ∈ α.source := by
  constructor
  · intro hA
    exact α.source_invariant A hA σ hσG
  · intro hAσ
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσG
    have hBack :
        (A.rightAct σ).rightAct σ⁻¹ ∈ α.source :=
      α.source_invariant (A.rightAct σ) hAσ σ⁻¹ hσinv
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem extendActiveLabelMap_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (α : ActiveFPFLabel G) :
    IsGMap G (extendActiveLabelMap α) := by
  classical
  intro σ hσG A
  have hIff := source_mem_iff_rightAct_mem α hσG A
  by_cases hA : A ∈ α.source
  · have hAσ : A.rightAct σ ∈ α.source := hIff.1 hA
    calc
      extendActiveLabelMap α (A.rightAct σ)
          = α.label (A.rightAct σ) := by simp [extendActiveLabelMap, hAσ]
      _ = (α.label A).rightAct σ := α.equivariant σ hσG A hA
      _ = (extendActiveLabelMap α A).rightAct σ := by simp [extendActiveLabelMap, hA]
  · have hAσ : A.rightAct σ ∉ α.source := by
      intro hAσ
      exact hA (hIff.2 hAσ)
    simp [extendActiveLabelMap, hA, hAσ]

theorem preservesLabel_of_mem_EndCl
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ EndCl G) (α : ActiveFPFLabel G) :
    preservesLabel α σ := by
  classical
  have hCommAll :
      ∀ A : BoolSeq n,
        extendActiveLabelMap α (A.rightAct σ) =
          (extendActiveLabelMap α A).rightAct σ :=
    hσ (extendActiveLabelMap α) (extendActiveLabelMap_isGMap α)
  have hSource : ∀ A ∈ α.source, A.rightAct σ ∈ α.source := by
    intro A hA
    by_contra hAσ
    have hEq :
        A.rightAct σ = (α.label A).rightAct σ := by
      have hCommA := hCommAll A
      simpa [extendActiveLabelMap, hA, hAσ] using hCommA
    have hEq' := congrArg (fun y => y.rightAct σ⁻¹) hEq
    have hFix : A = α.label A := by
      simpa [← BoolSeq.rightAct_mul] using hEq'
    exact (α.fpf A hA) hFix.symm
  have hLabel :
      ∀ A ∈ α.source,
        α.label (A.rightAct σ) = (α.label A).rightAct σ := by
    intro A hA
    have hAσ : A.rightAct σ ∈ α.source := hSource A hA
    have hCommA := hCommAll A
    simpa [extendActiveLabelMap, hA, hAσ] using hCommA
  exact ⟨hSource, hLabel⟩

theorem outsider_EndCl_implies_not_KActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hσEnd : σ ∈ EndCl G) (hσOut : σ ∉ G) :
    ¬ KActExact G := by
  intro hK
  have hσU : σ ∈ outsideStab G := EndCl_mem_outsideStab hσEnd
  have hσG : σ ∈ G := hK σ hσU (fun α => preservesLabel_of_mem_EndCl hσEnd α)
  exact hσOut hσG

theorem exists_outsider_EndCl_implies_not_KActExact
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hOut : ∃ σ : Equiv.Perm (Fin n), σ ∈ EndCl G ∧ σ ∉ G) :
    ¬ KActExact G := by
  rcases hOut with ⟨σ, hσEnd, hσOut⟩
  exact outsider_EndCl_implies_not_KActExact hσEnd hσOut

end PermGroupBoolean.Q2fpf
