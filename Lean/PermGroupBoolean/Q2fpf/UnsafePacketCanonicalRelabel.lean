import PermGroupBoolean.Q2fpf.FixedOrbitReplacement

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {n : ℕ}

/-- The directed literal graph carried by a single packet `Z` with label `t`. -/
def packetLiteralGraph
    (Z : Set (BoolSeq n))
    (t : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ Z ∧ p.2 = t p.1}

@[simp] theorem mem_packetLiteralGraph
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    {x y : BoolSeq n} :
    (x, y) ∈ packetLiteralGraph Z t ↔ x ∈ Z ∧ y = t x :=
  Iff.rfl

/-- Single-packet identity literal graph. -/
def identityPacketGraph (Z : Set (BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  packetLiteralGraph Z id

/-- Single-packet complement literal graph. -/
def complementPacketGraph (Z : Set (BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  packetLiteralGraph Z BoolSeq.complement

/-- Single-packet constant-zero literal graph. -/
def zeroPacketGraph (Z : Set (BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  packetLiteralGraph Z (fun _ => BoolSeq.zero)

/-- Single-packet constant-one literal graph. -/
def onePacketGraph (Z : Set (BoolSeq n)) : Set (BoolSeq n × BoolSeq n) :=
  packetLiteralGraph Z (fun _ => BoolSeq.one)

theorem groundNaturalTarget_id :
    GroundNaturalTarget (id : BoolSeq n → BoolSeq n) := by
  intro x σ
  rfl

private theorem source_mem_of_mem_graphStabIn_top_packetLiteralGraph
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (packetLiteralGraph Z t))
    {x : BoolSeq n}
    (hx : x ∈ Z) :
    x.rightAct σ ∈ Z := by
  have hForward := (graphStabIn_mem_iff ⊤ (packetLiteralGraph Z t) σ).1 hσ |>.2.1
  have hMem : (x, t x) ∈ packetLiteralGraph Z t := by
    exact ⟨hx, rfl⟩
  exact (hForward (x, t x) hMem).1

theorem source_mem_iff_rightAct_mem_of_mem_graphStabIn_top_packetLiteralGraph
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (packetLiteralGraph Z t))
    (x : BoolSeq n) :
    x ∈ Z ↔ x.rightAct σ ∈ Z := by
  constructor
  · exact source_mem_of_mem_graphStabIn_top_packetLiteralGraph hσ
  · intro hxσ
    have hBackward := (graphStabIn_mem_iff ⊤ (packetLiteralGraph Z t) σ).1 hσ |>.2.2
    have hMem : (x.rightAct σ, t (x.rightAct σ)) ∈ packetLiteralGraph Z t := by
      exact ⟨hxσ, rfl⟩
    have hBack :
        ((x.rightAct σ).rightAct σ⁻¹, (t (x.rightAct σ)).rightAct σ⁻¹) ∈
          packetLiteralGraph Z t :=
      hBackward (x.rightAct σ, t (x.rightAct σ)) hMem
    simpa [← BoolSeq.rightAct_mul] using hBack.1

theorem graphStabIn_top_packetLiteralGraph_le_relationStabilizer
    (Z : Set (BoolSeq n))
    (t : BoolSeq n → BoolSeq n) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (packetLiteralGraph Z t) ≤
      relationStabilizer Z := by
  intro σ hσ x
  exact source_mem_iff_rightAct_mem_of_mem_graphStabIn_top_packetLiteralGraph hσ x

theorem relationStabilizer_le_graphStabIn_top_packetLiteralGraph
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t) :
    relationStabilizer Z ≤
      graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (packetLiteralGraph Z t) := by
  intro σ hσ
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hx, hp⟩
    refine ⟨(hσ p.1).1 hx, ?_⟩
    simpa [hp] using (hNat p.1 σ).symm
  · intro p hp
    have hσinv : σ⁻¹ ∈ relationStabilizer Z := (relationStabilizer Z).inv_mem hσ
    rcases hp with ⟨hx, hp⟩
    refine ⟨(hσinv p.1).1 hx, ?_⟩
    simpa [hp] using (hNat p.1 σ⁻¹).symm

theorem graphStabIn_top_packetLiteralGraph_eq_relationStabilizer
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (packetLiteralGraph Z t) =
      relationStabilizer Z := by
  exact le_antisymm
    (graphStabIn_top_packetLiteralGraph_le_relationStabilizer Z t)
    (relationStabilizer_le_graphStabIn_top_packetLiteralGraph hNat)

theorem graphStabIn_top_identityPacketGraph_eq_relationStabilizer
    (Z : Set (BoolSeq n)) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (identityPacketGraph Z) =
      relationStabilizer Z := by
  simpa [identityPacketGraph] using
    (graphStabIn_top_packetLiteralGraph_eq_relationStabilizer
      (Z := Z) (t := id) groundNaturalTarget_id)

theorem graphStabIn_top_complementPacketGraph_eq_relationStabilizer
    (Z : Set (BoolSeq n)) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (complementPacketGraph Z) =
      relationStabilizer Z := by
  simpa [complementPacketGraph] using
    (graphStabIn_top_packetLiteralGraph_eq_relationStabilizer
      (Z := Z) (t := BoolSeq.complement) groundNaturalTarget_complement)

theorem graphStabIn_top_zeroPacketGraph_eq_relationStabilizer
    (Z : Set (BoolSeq n)) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (zeroPacketGraph Z) =
      relationStabilizer Z := by
  simpa [zeroPacketGraph] using
    (graphStabIn_top_packetLiteralGraph_eq_relationStabilizer
      (Z := Z) (t := fun _ => (BoolSeq.zero : BoolSeq n)) groundNaturalTarget_zero)

theorem graphStabIn_top_onePacketGraph_eq_relationStabilizer
    (Z : Set (BoolSeq n)) :
    graphStabIn (⊤ : Subgroup (Equiv.Perm (Fin n))) (onePacketGraph Z) =
      relationStabilizer Z := by
  simpa [onePacketGraph] using
    (graphStabIn_top_packetLiteralGraph_eq_relationStabilizer
      (Z := Z) (t := fun _ => (BoolSeq.one : BoolSeq n)) groundNaturalTarget_one)

/-- Total safe relabel: use packet label `t` on `Z`, complement off `Z`. -/
noncomputable def packetSafeComplementRelabel
    (Z : Set (BoolSeq n))
    (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact if x ∈ Z then t x else x.complement

@[simp] theorem packetSafeComplementRelabel_of_mem
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ Z) :
    packetSafeComplementRelabel Z t x = t x := by
  simp [packetSafeComplementRelabel, hx]

@[simp] theorem packetSafeComplementRelabel_of_not_mem
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ Z) :
    packetSafeComplementRelabel Z t x = x.complement := by
  simp [packetSafeComplementRelabel, hx]

theorem packetSafeComplementRelabel_fixedPointFree
    [NeZero n]
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hFPF : ∀ x, x ∈ Z → t x ≠ x) :
    FixedPointFree (packetSafeComplementRelabel Z t) := by
  intro x
  by_cases hx : x ∈ Z
  · rw [packetSafeComplementRelabel_of_mem hx]
    exact hFPF x hx
  · rw [packetSafeComplementRelabel_of_not_mem hx]
    exact complement_ne_self (n := n) x

theorem relationStabilizer_le_Sym_packetSafeComplementRelabel
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t) :
    relationStabilizer Z ≤ Sym (packetSafeComplementRelabel Z t) := by
  intro σ hσ x
  have hZ : x ∈ Z ↔ x.rightAct σ ∈ Z := hσ x
  by_cases hx : x ∈ Z
  · have hxσ : x.rightAct σ ∈ Z := hZ.1 hx
    simp [packetSafeComplementRelabel, hx, hxσ, hNat x σ]
  · have hxσ : x.rightAct σ ∉ Z := by
      intro hxσ
      exact hx (hZ.2 hxσ)
    simp [packetSafeComplementRelabel, hx, hxσ, complement_rightAct]

theorem packetSafeComplementRelabel_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hG : G ≤ relationStabilizer Z)
    (hNat : GroundNaturalTarget t) :
    IsGMap G (packetSafeComplementRelabel Z t) := by
  intro σ hσ x
  exact relationStabilizer_le_Sym_packetSafeComplementRelabel
    (Z := Z) (t := t) hNat (hG hσ) x

theorem packetSafeComplementRelabel_groundNatural_of_relationStabilizer_eq_top
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hTop : relationStabilizer Z = ⊤)
    (hNat : GroundNaturalTarget t) :
    GroundNaturalTarget (packetSafeComplementRelabel Z t) := by
  intro x σ
  have hσ : σ ∈ relationStabilizer Z := by
    rw [hTop]
    simp
  exact relationStabilizer_le_Sym_packetSafeComplementRelabel
    (Z := Z) (t := t) hNat hσ x

theorem packetSafeComplementRelabel_mem_iff_ne_complement
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement)
    {x : BoolSeq n} :
    x ∈ Z ↔ packetSafeComplementRelabel Z t x ≠ x.complement := by
  constructor
  · intro hx
    rw [packetSafeComplementRelabel_of_mem hx]
    exact hNoncomp x hx
  · intro hx
    by_contra hxZ
    rw [packetSafeComplementRelabel_of_not_mem hxZ] at hx
    exact hx rfl

theorem source_mem_rightAct_of_mem_Sym_packetSafeComplementRelabel
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (packetSafeComplementRelabel Z t))
    {x : BoolSeq n}
    (hx : x ∈ Z) :
    x.rightAct σ ∈ Z := by
  rw [packetSafeComplementRelabel_mem_iff_ne_complement hNoncomp]
  intro hEq
  have hxNe :
      packetSafeComplementRelabel Z t x ≠ x.complement :=
    (packetSafeComplementRelabel_mem_iff_ne_complement (Z := Z) (t := t) hNoncomp).1 hx
  apply hxNe
  have hAct :
      (packetSafeComplementRelabel Z t x).rightAct σ =
        x.complement.rightAct σ := by
    calc
      (packetSafeComplementRelabel Z t x).rightAct σ
          = packetSafeComplementRelabel Z t (x.rightAct σ) := by
              simpa using (hσ x).symm
      _ = (x.rightAct σ).complement := hEq
      _ = x.complement.rightAct σ := complement_rightAct x σ
  have hBack := congrArg (fun y => y.rightAct σ⁻¹) hAct
  simpa [← BoolSeq.rightAct_mul] using hBack

theorem source_mem_iff_rightAct_mem_of_mem_Sym_packetSafeComplementRelabel
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (packetSafeComplementRelabel Z t))
    (x : BoolSeq n) :
    x ∈ Z ↔ x.rightAct σ ∈ Z := by
  constructor
  · exact source_mem_rightAct_of_mem_Sym_packetSafeComplementRelabel hNoncomp hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym (packetSafeComplementRelabel Z t) := (Sym _).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ Z :=
      source_mem_rightAct_of_mem_Sym_packetSafeComplementRelabel
        (Z := Z) (t := t) hNoncomp hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

theorem Sym_packetSafeComplementRelabel_le_relationStabilizer
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement) :
    Sym (packetSafeComplementRelabel Z t) ≤ relationStabilizer Z := by
  intro σ hσ x
  exact source_mem_iff_rightAct_mem_of_mem_Sym_packetSafeComplementRelabel
    (Z := Z) (t := t) hNoncomp hσ x

theorem Sym_packetSafeComplementRelabel_eq_relationStabilizer
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t)
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement) :
    Sym (packetSafeComplementRelabel Z t) = relationStabilizer Z := by
  exact le_antisymm
    (Sym_packetSafeComplementRelabel_le_relationStabilizer
      (Z := Z) (t := t) hNoncomp)
    (relationStabilizer_le_Sym_packetSafeComplementRelabel
      (Z := Z) (t := t) hNat)

theorem FPFRepresentable_of_relationStabilizer_eq_packetSafeComplementRelabel
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {Z : Set (BoolSeq n)} {t : BoolSeq n → BoolSeq n}
    (hNat : GroundNaturalTarget t)
    (hFPF : ∀ x, x ∈ Z → t x ≠ x)
    (hNoncomp : ∀ x, x ∈ Z → t x ≠ x.complement)
    (hZ : relationStabilizer Z = G) :
    FPFRepresentable G := by
  refine ⟨packetSafeComplementRelabel Z t, ?_, ?_⟩
  · rw [Sym_packetSafeComplementRelabel_eq_relationStabilizer
      (Z := Z) (t := t) hNat hNoncomp, hZ]
  · exact packetSafeComplementRelabel_fixedPointFree
      (Z := Z) (t := t) hFPF

/-- Safe zero relabel on a single packet: zero on `Z`, complement off `Z`. -/
noncomputable def zeroSafePacketRelabel
    (Z : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  packetSafeComplementRelabel Z (fun _ => BoolSeq.zero)

/-- Safe one relabel on a single packet: one on `Z`, complement off `Z`. -/
noncomputable def oneSafePacketRelabel
    (Z : Set (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  packetSafeComplementRelabel Z (fun _ => BoolSeq.one)

@[simp] theorem zeroSafePacketRelabel_of_mem
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ Z) :
    zeroSafePacketRelabel Z x = BoolSeq.zero := by
  simp [zeroSafePacketRelabel, hx]

@[simp] theorem zeroSafePacketRelabel_of_not_mem
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ Z) :
    zeroSafePacketRelabel Z x = x.complement := by
  simp [zeroSafePacketRelabel, packetSafeComplementRelabel, hx]

@[simp] theorem oneSafePacketRelabel_of_mem
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∈ Z) :
    oneSafePacketRelabel Z x = BoolSeq.one := by
  simp [oneSafePacketRelabel, hx]

@[simp] theorem oneSafePacketRelabel_of_not_mem
    {Z : Set (BoolSeq n)} {x : BoolSeq n}
    (hx : x ∉ Z) :
    oneSafePacketRelabel Z x = x.complement := by
  simp [oneSafePacketRelabel, packetSafeComplementRelabel, hx]

theorem zeroSafePacketRelabel_groundNatural_of_relationStabilizer_eq_top
    {Z : Set (BoolSeq n)}
    (hTop : relationStabilizer Z = ⊤) :
    GroundNaturalTarget (zeroSafePacketRelabel Z) := by
  exact packetSafeComplementRelabel_groundNatural_of_relationStabilizer_eq_top
    (Z := Z) (t := fun _ => BoolSeq.zero) hTop groundNaturalTarget_zero

theorem oneSafePacketRelabel_groundNatural_of_relationStabilizer_eq_top
    {Z : Set (BoolSeq n)}
    (hTop : relationStabilizer Z = ⊤) :
    GroundNaturalTarget (oneSafePacketRelabel Z) := by
  exact packetSafeComplementRelabel_groundNatural_of_relationStabilizer_eq_top
    (Z := Z) (t := fun _ => BoolSeq.one) hTop groundNaturalTarget_one

theorem zeroSafePacketRelabel_fixedPointFree
    [NeZero n]
    {Z : Set (BoolSeq n)}
    (hZero : (BoolSeq.zero : BoolSeq n) ∉ Z) :
    FixedPointFree (zeroSafePacketRelabel Z) := by
  exact packetSafeComplementRelabel_fixedPointFree
    (Z := Z) (t := fun _ => BoolSeq.zero)
    (fun x hx =>
      by
        intro hEq
        exact hZero (by simpa [hEq] using hx))

theorem oneSafePacketRelabel_fixedPointFree
    [NeZero n]
    {Z : Set (BoolSeq n)}
    (hOne : (BoolSeq.one : BoolSeq n) ∉ Z) :
    FixedPointFree (oneSafePacketRelabel Z) := by
  exact packetSafeComplementRelabel_fixedPointFree
    (Z := Z) (t := fun _ => BoolSeq.one)
    (fun x hx =>
      by
        intro hEq
        exact hOne (by simpa [hEq] using hx))

theorem zeroSafePacketRelabel_noncollision
    {Z : Set (BoolSeq n)}
    (hOne : (BoolSeq.one : BoolSeq n) ∉ Z) :
    ∀ x, x ∈ Z → BoolSeq.zero ≠ x.complement := by
  intro x hx hEq
  have hxOne : x = BoolSeq.one := (complement_eq_zero_iff x).1 hEq.symm
  exact hOne (hxOne ▸ hx)

private theorem complement_eq_one_iff_zero
    (x : BoolSeq n) :
    x.complement = BoolSeq.one ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    simp [h]

theorem oneSafePacketRelabel_noncollision
    {Z : Set (BoolSeq n)}
    (hZero : (BoolSeq.zero : BoolSeq n) ∉ Z) :
    ∀ x, x ∈ Z → BoolSeq.one ≠ x.complement := by
  intro x hx hEq
  have hxZero : x = BoolSeq.zero := (complement_eq_one_iff_zero x).1 hEq.symm
  exact hZero (hxZero ▸ hx)

theorem Sym_zeroSafePacketRelabel_eq_relationStabilizer
    {Z : Set (BoolSeq n)}
    (hOne : (BoolSeq.one : BoolSeq n) ∉ Z) :
    Sym (zeroSafePacketRelabel Z) = relationStabilizer Z := by
  exact Sym_packetSafeComplementRelabel_eq_relationStabilizer
    (Z := Z) (t := fun _ => BoolSeq.zero)
    groundNaturalTarget_zero
    (zeroSafePacketRelabel_noncollision (Z := Z) hOne)

theorem Sym_oneSafePacketRelabel_eq_relationStabilizer
    {Z : Set (BoolSeq n)}
    (hZero : (BoolSeq.zero : BoolSeq n) ∉ Z) :
    Sym (oneSafePacketRelabel Z) = relationStabilizer Z := by
  exact Sym_packetSafeComplementRelabel_eq_relationStabilizer
    (Z := Z) (t := fun _ => BoolSeq.one)
    groundNaturalTarget_one
    (oneSafePacketRelabel_noncollision (Z := Z) hZero)

end

end PermGroupBoolean.Q2fpf
