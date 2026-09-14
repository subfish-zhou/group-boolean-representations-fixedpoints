import PermGroupBoolean.Q2fpf.VariableZeroPatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  have h := congrArg (fun z => z.rightAct σ⁻¹) hxy
  simpa [← BoolSeq.rightAct_mul] using h

private theorem rightAct_ne_one_of_ne_one
    {x : BoolSeq n} (hx : x ≠ BoolSeq.one) (σ : Equiv.Perm (Fin n)) :
    x.rightAct σ ≠ BoolSeq.one := by
  intro hxσ
  exact hx ((rightAct_eq_one_iff x σ).1 hxσ)

/-- Transport a target along the witness-side route
`source -> source^σ -> representative(source^σ)`. -/
noncomputable def mergeTransportAlongWitness
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) (y : BoolSeq n) :
    BoolSeq n :=
  ((((y.rightAct (w.sourceTransporter : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
    (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))))

theorem mergeTransportAlongWitness_injective
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    Function.Injective (mergeTransportAlongWitness (n := n) w) := by
  intro x y hxy
  unfold mergeTransportAlongWitness at hxy
  have hxy₂ :
      ((x.rightAct (w.sourceTransporter : Equiv.Perm (Fin n))).rightAct w.sigma) =
        ((y.rightAct (w.sourceTransporter : Equiv.Perm (Fin n))).rightAct w.sigma) := by
    exact rightAct_injective (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) hxy
  have hxy₁ :
      x.rightAct (w.sourceTransporter : Equiv.Perm (Fin n)) =
        y.rightAct (w.sourceTransporter : Equiv.Perm (Fin n)) := by
    exact rightAct_injective w.sigma hxy₂
  exact rightAct_injective (w.sourceTransporter : Equiv.Perm (Fin n)) hxy₁

theorem mergeTransportAlongWitness_ne_one
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    {y : BoolSeq n}
    (hy : y ≠ BoolSeq.one) :
    mergeTransportAlongWitness (n := n) w y ≠ BoolSeq.one := by
  unfold mergeTransportAlongWitness
  exact rightAct_ne_one_of_ne_one
    (rightAct_ne_one_of_ne_one
      (rightAct_ne_one_of_ne_one hy (w.sourceTransporter : Equiv.Perm (Fin n)))
      w.sigma)
    (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))

theorem VariableZeroPatchMergeWitness.sourceOrbitRepresentative_q1_ne_zero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    sourceOrbitRepresentative (n := n) G
        (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) ≠ BoolSeq.zero := by
  intro hRep
  have hSource : w.source = BoolSeq.zero := by
    rw [w.sourceTransporter_spec, hRep]
    simp
  apply w.source_merge
  simpa [hSource] using
    (show SameGOrbit G (BoolSeq.zero : BoolSeq n)
        (BoolSeq.zero.rightAct w.sigma) from ⟨1, by simp⟩)

theorem VariableZeroPatchMergeWitness.sourceOrbitRepresentative_q1_ne_one
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    sourceOrbitRepresentative (n := n) G
        (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) ≠ BoolSeq.one := by
  intro hRep
  have hSource : w.source = BoolSeq.one := by
    rw [w.sourceTransporter_spec, hRep]
    simp
  apply w.source_merge
  simpa [hSource] using
    (show SameGOrbit G (BoolSeq.one : BoolSeq n)
        (BoolSeq.one.rightAct w.sigma) from ⟨1, by simp⟩)

theorem VariableZeroPatchMergeWitness.sourceOrbitRepresentative_q2_ne_zero
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    sourceOrbitRepresentative (n := n) G
        (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G) ≠
      BoolSeq.zero := by
  intro hRep
  have hImageAct :
      (w.source.rightAct w.sigma).rightAct
        (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) =
        BoolSeq.zero := by
    exact w.imageRepresentativeTransporter_spec.symm.trans hRep
  have hImage : w.source.rightAct w.sigma = BoolSeq.zero :=
    (rightAct_eq_zero_iff _ _).1 hImageAct
  have hSource : w.source = BoolSeq.zero :=
    (rightAct_eq_zero_iff _ _).1 hImage
  apply w.source_merge
  simpa [hSource, hImage] using
    (show SameGOrbit G (BoolSeq.zero : BoolSeq n)
        (BoolSeq.zero.rightAct w.sigma) from ⟨1, by simp⟩)

theorem VariableZeroPatchMergeWitness.sourceOrbitRepresentative_q2_ne_one
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    sourceOrbitRepresentative (n := n) G
        (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G) ≠
      BoolSeq.one := by
  intro hRep
  have hImageAct :
      (w.source.rightAct w.sigma).rightAct
        (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) =
        BoolSeq.one := by
    exact w.imageRepresentativeTransporter_spec.symm.trans hRep
  have hImage : w.source.rightAct w.sigma = BoolSeq.one :=
    (rightAct_eq_one_iff _ _).1 hImageAct
  have hSource : w.source = BoolSeq.one :=
    (rightAct_eq_one_iff _ _).1 hImage
  apply w.source_merge
  simpa [hSource, hImage] using
    (show SameGOrbit G (BoolSeq.one : BoolSeq n)
        (BoolSeq.one.rightAct w.sigma) from ⟨1, by simp⟩)

/-- Three-way orbitwise compiler:
zero orbits are patched by `D`, selected nonzero source orbits are complemented,
and all remaining nonzero orbits keep `t`. -/
noncomputable def commonRootAnchorComplementEscapeMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected] :
    BoolSeq n → BoolSeq n :=
  fun x =>
    if _hxZero : t x = BoolSeq.zero then
      variableZeroPatchNowhereZeroGMap D x
    else if _hSel : selected (⟦x⟧ : SourceOrbitQuotient (n := n) G) then
      (t x).complement
    else
      t x

theorem commonRootAnchorComplementEscapeMap_apply_of_eq_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    {x : BoolSeq n}
    (hxZero : t x = BoolSeq.zero) :
    commonRootAnchorComplementEscapeMap (n := n) D selected x =
      variableZeroPatchNowhereZeroGMap D x := by
  simp [commonRootAnchorComplementEscapeMap, hxZero]

theorem commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    {x : BoolSeq n}
    (hxNe : t x ≠ BoolSeq.zero)
    (hSel : selected (⟦x⟧ : SourceOrbitQuotient (n := n) G)) :
    commonRootAnchorComplementEscapeMap (n := n) D selected x =
      (t x).complement := by
  simp [commonRootAnchorComplementEscapeMap, hxNe, hSel]

theorem commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    {x : BoolSeq n}
    (hxNe : t x ≠ BoolSeq.zero)
    (hSel : ¬ selected (⟦x⟧ : SourceOrbitQuotient (n := n) G)) :
    commonRootAnchorComplementEscapeMap (n := n) D selected x = t x := by
  simp [commonRootAnchorComplementEscapeMap, hxNe, hSel]

theorem commonRootAnchorComplementEscapeMap_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected] :
    IsGMap G (commonRootAnchorComplementEscapeMap (n := n) D selected) := by
  intro σ hσ x
  have hq :
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
    exact Quotient.sound (sameGOrbit_symm (sameGOrbit_rightAct_self x hσ))
  by_cases hxZero : t x = BoolSeq.zero
  · have hxσZero : t (x.rightAct σ) = BoolSeq.zero := by
      simpa [hxZero, zero_rightAct] using D.isGMap σ hσ x
    calc
      commonRootAnchorComplementEscapeMap (n := n) D selected (x.rightAct σ)
          = variableZeroPatchNowhereZeroGMap D (x.rightAct σ) := by
              simp [commonRootAnchorComplementEscapeMap, hxσZero]
      _ = (variableZeroPatchNowhereZeroGMap D x).rightAct σ :=
            (variableZeroPatchNowhereZeroGMap D).isGMap σ hσ x
      _ = (commonRootAnchorComplementEscapeMap (n := n) D selected x).rightAct σ := by
            simp [commonRootAnchorComplementEscapeMap, hxZero]
  · have hxσNe : t (x.rightAct σ) ≠ BoolSeq.zero := by
      intro hxσZero
      exact hxZero ((rightAct_eq_zero_iff (t x) σ).1 (by simpa using (D.isGMap σ hσ x).symm.trans hxσZero))
    by_cases hSel : selected (⟦x⟧ : SourceOrbitQuotient (n := n) G)
    · have hSelσ : selected (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) := by
        simpa [hq] using hSel
      have htσ : t (x.rightAct σ) = (t x).rightAct σ := D.isGMap σ hσ x
      calc
        commonRootAnchorComplementEscapeMap (n := n) D selected (x.rightAct σ)
            = (t (x.rightAct σ)).complement := by
                exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
                  (n := n) D selected hxσNe hSelσ
        _ = ((t x).rightAct σ).complement := by simp [htσ]
        _ = ((t x).complement).rightAct σ := by
              exact (complement_rightAct (t x) σ).symm
        _ = (commonRootAnchorComplementEscapeMap (n := n) D selected x).rightAct σ := by
              simp [commonRootAnchorComplementEscapeMap, hxZero, hSel]
    · have hSelσ :
          ¬ selected (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) := by
        simpa [hq] using hSel
      calc
        commonRootAnchorComplementEscapeMap (n := n) D selected (x.rightAct σ)
            = t (x.rightAct σ) := by
                exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
                  (n := n) D selected hxσNe hSelσ
        _ = (t x).rightAct σ := D.isGMap σ hσ x
        _ = (commonRootAnchorComplementEscapeMap (n := n) D selected x).rightAct σ := by
              simp [commonRootAnchorComplementEscapeMap, hxZero, hSel]

private theorem gMap_ne_one_of_rep_ne_one
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    {x : BoolSeq n}
    (hRepNeOne :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) ≠ BoolSeq.one) :
    t x ≠ BoolSeq.one := by
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
  have hTx :
      t x =
        (t (sourceOrbitRepresentative (n := n) G q)).rightAct
          (τ : Equiv.Perm (Fin n)) := by
    calc
      t x = t ((sourceOrbitRepresentative (n := n) G q).rightAct (τ : Equiv.Perm (Fin n))) := by
        rw [hτ]
      _ =
          (t (sourceOrbitRepresentative (n := n) G q)).rightAct
            (τ : Equiv.Perm (Fin n)) := D.isGMap _ τ.property _
  intro hxOne
  have hRepOne :
      t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.one := by
    apply (rightAct_eq_one_iff
      (t (sourceOrbitRepresentative (n := n) G q))
      (τ : Equiv.Perm (Fin n))).1
    simpa [hTx] using hxOne
  exact hRepNeOne hRepOne

theorem commonRootAnchorComplementEscapeMap_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hSelectedRepNeOne :
      ∀ q : SourceOrbitQuotient (n := n) G,
        selected q →
          t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one)
    (x : BoolSeq n) :
    commonRootAnchorComplementEscapeMap (n := n) D selected x ≠ BoolSeq.zero := by
  by_cases hxZero : t x = BoolSeq.zero
  · rw [commonRootAnchorComplementEscapeMap_apply_of_eq_zero (n := n) D selected hxZero]
    exact variableZeroPatchNowhereZeroGMap_ne_zero (n := n) D x
  · by_cases hSel : selected (⟦x⟧ : SourceOrbitQuotient (n := n) G)
    · rw [commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
        (n := n) D selected hxZero hSel]
      have hxNeOne : t x ≠ BoolSeq.one :=
        gMap_ne_one_of_rep_ne_one (n := n) D (hSelectedRepNeOne _ hSel)
      intro hZero
      exact hxNeOne ((complement_eq_zero_iff (t x)).1 hZero)
    · rw [commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
        (n := n) D selected hxZero hSel]
      exact hxZero

/-- Bundled nowhere-zero `G`-map obtained from the common-root
anchor-complement compiler. -/
noncomputable def commonRootAnchorComplementEscapeNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hSelectedRepNeOne :
      ∀ q : SourceOrbitQuotient (n := n) G,
        selected q →
          t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one) :
    NowhereZeroGMap G where
  toFun := commonRootAnchorComplementEscapeMap (n := n) D selected
  isGMap := commonRootAnchorComplementEscapeMap_isGMap (n := n) D selected
  nowhereZero := commonRootAnchorComplementEscapeMap_ne_zero
    (n := n) D selected hSelectedRepNeOne

/-- No-merge recovery for the common-root anchor-complement compiler. -/
theorem isGMap_of_commonRootAnchorComplementEscape_isGMap_of_noSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (_hGH : G ≤ H)
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (hEscH : IsGMap H (commonRootAnchorComplementEscapeMap (n := n) D selected)) :
    IsGMap H t := by
  intro σ hσH x
  obtain ⟨τ, hτ⟩ :=
    sameGOrbit_rightAct_of_not_sourceOrbitMerge
      (n := n) hNoMerge hσH x
  have hq :
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
    have hqτ :
        (⟦x.rightAct (τ : Equiv.Perm (Fin n))⟧ :
            SourceOrbitQuotient (n := n) G) =
          (⟦x⟧ : SourceOrbitQuotient (n := n) G) := by
      exact Quotient.sound (sameGOrbit_symm (sameGOrbit_rightAct_self x τ.property))
    calc
      (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
          (⟦x.rightAct (τ : Equiv.Perm (Fin n))⟧ :
            SourceOrbitQuotient (n := n) G) := by
              simp [hτ]
      _ = (⟦x⟧ : SourceOrbitQuotient (n := n) G) := hqτ
  have htOrbit : t (x.rightAct σ) = (t x).rightAct (τ : Equiv.Perm (Fin n)) := by
    calc
      t (x.rightAct σ) = t (x.rightAct (τ : Equiv.Perm (Fin n))) := by
        rw [hτ.symm]
      _ = (t x).rightAct (τ : Equiv.Perm (Fin n)) := D.isGMap _ τ.property x
  by_cases hxZero : t x = BoolSeq.zero
  · have hxσZero : t (x.rightAct σ) = BoolSeq.zero := by
      simpa [hxZero, zero_rightAct] using htOrbit
    calc
      t (x.rightAct σ) = BoolSeq.zero := hxσZero
      _ = (t x).rightAct σ := by simp [hxZero, zero_rightAct]
  · have hxσNe : t (x.rightAct σ) ≠ BoolSeq.zero := by
      intro hxσZero
      rw [htOrbit] at hxσZero
      exact hxZero ((rightAct_eq_zero_iff (t x) (τ : Equiv.Perm (Fin n))).1 hxσZero)
    by_cases hSel : selected (⟦x⟧ : SourceOrbitQuotient (n := n) G)
    · have hSelσ : selected (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) := by
        simpa [hq] using hSel
      have hEqEsc := hEscH σ hσH x
      have hComp :
          (t (x.rightAct σ)).complement = ((t x).complement).rightAct σ := by
        calc
          (t (x.rightAct σ)).complement =
              commonRootAnchorComplementEscapeMap (n := n) D selected (x.rightAct σ) := by
                symm
                exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
                  (n := n) D selected hxσNe hSelσ
          _ = (commonRootAnchorComplementEscapeMap (n := n) D selected x).rightAct σ := hEqEsc
          _ = ((t x).complement).rightAct σ := by
                rw [commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
                  (n := n) D selected hxZero hSel]
      have htσ :
          t (x.rightAct σ) = (t x).rightAct σ := by
        have hComp' := congrArg BoolSeq.complement hComp
        simpa [complement_rightAct] using hComp'
      exact htσ
    · have hSelσ :
          ¬ selected (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) := by
        simpa [hq] using hSel
      calc
        t (x.rightAct σ)
            = commonRootAnchorComplementEscapeMap (n := n) D selected (x.rightAct σ) := by
                symm
                exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
                  (n := n) D selected hxσNe hSelσ
        _ = (commonRootAnchorComplementEscapeMap (n := n) D selected x).rightAct σ := hEscH σ hσH x
        _ = (t x).rightAct σ := by
              rw [commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
                (n := n) D selected hxZero hSel]

/-- Necessary witness-level anchor equation for any `H`-equivariant
common-root anchor-complement compiler output. -/
theorem commonRootAnchorComplementEscape_necessaryEquation_of_isGMap
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (hEscH : IsGMap H (commonRootAnchorComplementEscapeMap (n := n) D selected)) :
    let q1 : SourceOrbitQuotient (n := n) G := ⟦w.source⟧
    let q2 : SourceOrbitQuotient (n := n) G := ⟦w.source.rightAct w.sigma⟧
    commonRootAnchorComplementEscapeMap (n := n) D selected
      (sourceOrbitRepresentative (n := n) G q2) =
        mergeTransportAlongWitness (n := n) w
          (commonRootAnchorComplementEscapeMap (n := n) D selected
            (sourceOrbitRepresentative (n := n) G q1)) := by
  let q1 : SourceOrbitQuotient (n := n) G := ⟦w.source⟧
  let q2 : SourceOrbitQuotient (n := n) G := ⟦w.source.rightAct w.sigma⟧
  have hEscG : IsGMap G (commonRootAnchorComplementEscapeMap (n := n) D selected) :=
    commonRootAnchorComplementEscapeMap_isGMap (n := n) D selected
  have hSource :
      commonRootAnchorComplementEscapeMap (n := n) D selected w.source =
        (commonRootAnchorComplementEscapeMap (n := n) D selected
          (sourceOrbitRepresentative (n := n) G q1)).rightAct
            (w.sourceTransporter : Equiv.Perm (Fin n)) := by
    calc
      commonRootAnchorComplementEscapeMap (n := n) D selected w.source
          =
            commonRootAnchorComplementEscapeMap (n := n) D selected
              ((sourceOrbitRepresentative (n := n) G q1).rightAct
                (w.sourceTransporter : Equiv.Perm (Fin n))) := by
                  rw [w.sourceTransporter_spec]
      _ =
            (commonRootAnchorComplementEscapeMap (n := n) D selected
              (sourceOrbitRepresentative (n := n) G q1)).rightAct
                (w.sourceTransporter : Equiv.Perm (Fin n)) := by
                  exact hEscG _ (w.sourceTransporter).property _
  have hRep :
      commonRootAnchorComplementEscapeMap (n := n) D selected
          (sourceOrbitRepresentative (n := n) G q2) =
        (commonRootAnchorComplementEscapeMap (n := n) D selected
          (w.source.rightAct w.sigma)).rightAct
            (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := by
    calc
      commonRootAnchorComplementEscapeMap (n := n) D selected
          (sourceOrbitRepresentative (n := n) G q2)
          =
            commonRootAnchorComplementEscapeMap (n := n) D selected
              ((w.source.rightAct w.sigma).rightAct
                (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))) := by
                  rw [w.imageRepresentativeTransporter_spec]
      _ =
            (commonRootAnchorComplementEscapeMap (n := n) D selected
              (w.source.rightAct w.sigma)).rightAct
                (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := by
                  exact hEscG _ (w.imageRepresentativeTransporter).property _
  calc
    commonRootAnchorComplementEscapeMap (n := n) D selected
        (sourceOrbitRepresentative (n := n) G q2)
        =
          (commonRootAnchorComplementEscapeMap (n := n) D selected
            (w.source.rightAct w.sigma)).rightAct
              (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) := hRep
    _ =
          (((commonRootAnchorComplementEscapeMap (n := n) D selected w.source).rightAct
              w.sigma).rightAct
                (w.imageRepresentativeTransporter : Equiv.Perm (Fin n))) := by
                  rw [hEscH w.sigma w.sigma_mem w.source]
    _ =
          mergeTransportAlongWitness (n := n) w
            (commonRootAnchorComplementEscapeMap (n := n) D selected
              (sourceOrbitRepresentative (n := n) G q1)) := by
                simp [mergeTransportAlongWitness, hSource]

/-- Strong oriented anchored data for one witness-level boundary pin. -/
structure OrientedAnchoredBoundaryPinData
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (qRoot : SourceOrbitQuotient (n := n) G) where
  root_eq_q1 :
    qRoot = (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)
  rootRepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G qRoot) = BoolSeq.zero
  q2RepresentativeNonzero :
    t (sourceOrbitRepresentative (n := n) G
      (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)) ≠ BoolSeq.zero
  pinned : LocalFactor (n := n) G qRoot
  orientedTargetEquation :
    t (sourceOrbitRepresentative (n := n) G
      (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)) =
        mergeTransportAlongWitness (n := n) w pinned.target

namespace OrientedAnchoredBoundaryPinData

variable {G H : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}
variable {w : VariableZeroPatchMergeWitness (n := n) G H}
variable {qRoot : SourceOrbitQuotient (n := n) G}

abbrev q2 :
    SourceOrbitQuotient (n := n) G :=
  (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)

noncomputable def canonicalRootLocalFactor
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot) :
    LocalFactor (n := n) G qRoot where
  target := sourceOrbitRepresentative (n := n) G qRoot
  nonzero := by
    simpa [d.root_eq_q1] using
      w.sourceOrbitRepresentative_q1_ne_zero
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    exact hσ.2

theorem canonicalRootLocalFactor_target
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot) :
    d.canonicalRootLocalFactor.target =
      sourceOrbitRepresentative (n := n) G qRoot :=
  rfl

theorem canonicalRootLocalFactor_target_ne_one
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot) :
    d.canonicalRootLocalFactor.target ≠ BoolSeq.one := by
  simpa [canonicalRootLocalFactor_target, d.root_eq_q1] using
    w.sourceOrbitRepresentative_q1_ne_one

/-- The oriented transport equation pins the root choice for every `D`
satisfying the witness merge constraint. -/
theorem rootChoice_eq_pinned_of_mergeConstraint
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    {D : VariableZeroPatchData (n := n) G t}
    (hConstraint : D ∈ variableZeroPatchMergeConstraintSet (n := n) t w) :
    D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero = d.pinned := by
  cases d with
  | mk root_eq rootZero q2Nonzero pinned orientedEq =>
      cases root_eq
      have hConstraint' :
          (D.localFactorFamily (q2 (n := n) (w := w))).target =
            mergeTransportAlongWitness (n := n) w
              ((D.localFactorFamily
                (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)).target) := by
        simpa [variableZeroPatchMergeConstraintSet, mergeTransportAlongWitness, q2]
          using hConstraint
      have hQ2Target :
          (D.localFactorFamily (q2 (n := n) (w := w))).target =
            t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
        calc
          (D.localFactorFamily (q2 (n := n) (w := w))).target =
              variableZeroPatchNowhereZeroGMap D
                (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
                  symm
                  exact
                    variableZeroPatchNowhereZeroGMap_apply_rep
                      (n := n) D (q2 (n := n) (w := w))
          _ = t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
                exact
                  variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
                    (n := n) (D := D) q2Nonzero
      have hRootTarget :
          (D.localFactorFamily (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)).target =
            (D.zeroOrbitLocalFactor
              (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) rootZero).target := by
        exact congrArg LocalFactor.target
          (VariableZeroPatchData.localFactorFamily_of_rep_zero
            (n := n) D rootZero)
      have hTransportRoot :
          mergeTransportAlongWitness (n := n) w
            ((D.zeroOrbitLocalFactor
              (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) rootZero).target) =
              t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
        calc
          mergeTransportAlongWitness (n := n) w
              ((D.zeroOrbitLocalFactor
                (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) rootZero).target)
              =
                mergeTransportAlongWitness (n := n) w
                  ((D.localFactorFamily
                    (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)).target) := by
                      simp [hRootTarget]
          _ = (D.localFactorFamily (q2 (n := n) (w := w))).target := by
                exact hConstraint'.symm
          _ = t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := hQ2Target
      have hTransportEq :
          mergeTransportAlongWitness (n := n) w
            ((D.zeroOrbitLocalFactor
              (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) rootZero).target) =
              mergeTransportAlongWitness (n := n) w pinned.target := by
        exact hTransportRoot.trans orientedEq
      have hTargetEq :
          (D.zeroOrbitLocalFactor
            (⟦w.source⟧ : SourceOrbitQuotient (n := n) G) rootZero).target = pinned.target :=
        mergeTransportAlongWitness_injective (n := n) w hTransportEq
      exact LocalFactor.ext hTargetEq

/-- Certified boundary pin extracted from the oriented anchored data. -/
def toBoundaryPinCertificate
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot) :
    VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w where
  q := qRoot
  representativeZero := d.rootRepresentativeZero
  pinned := d.pinned
  pin := by
    intro D hConstraint
    exact d.rootChoice_eq_pinned_of_mergeConstraint hConstraint

/-- Necessary target equation at `(q1,q2)` anchors when the compiled map is
`H`-equivariant. -/
theorem necessaryTargetEquation_of_isGMap
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hEscH : IsGMap H (commonRootAnchorComplementEscapeMap (n := n) D selected)) :
    commonRootAnchorComplementEscapeMap (n := n) D selected
      (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
        mergeTransportAlongWitness (n := n) w
          ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) := by
  have hEq :=
    commonRootAnchorComplementEscape_necessaryEquation_of_isGMap
      (n := n) D selected w hEscH
  have hRootEval :
      commonRootAnchorComplementEscapeMap (n := n) D selected
        (sourceOrbitRepresentative (n := n) G qRoot) =
          (D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target := by
    calc
      commonRootAnchorComplementEscapeMap (n := n) D selected
          (sourceOrbitRepresentative (n := n) G qRoot)
          =
            variableZeroPatchNowhereZeroGMap D
              (sourceOrbitRepresentative (n := n) G qRoot) := by
                simp [commonRootAnchorComplementEscapeMap, d.rootRepresentativeZero]
      _ = (D.localFactorFamily qRoot).target := by
            exact variableZeroPatchNowhereZeroGMap_apply_rep (n := n) D qRoot
      _ = (D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target := by
            exact congrArg LocalFactor.target
              (VariableZeroPatchData.localFactorFamily_of_rep_zero
                (n := n) D d.rootRepresentativeZero)
  have hEqRoot :
      commonRootAnchorComplementEscapeMap (n := n) D selected
          (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
        mergeTransportAlongWitness (n := n) w
          (commonRootAnchorComplementEscapeMap (n := n) D selected
            (sourceOrbitRepresentative (n := n) G qRoot)) := by
    simpa [d.root_eq_q1] using hEq
  calc
    commonRootAnchorComplementEscapeMap (n := n) D selected
        (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)))
        =
          mergeTransportAlongWitness (n := n) w
            (commonRootAnchorComplementEscapeMap (n := n) D selected
              (sourceOrbitRepresentative (n := n) G qRoot)) := hEqRoot
    _ =
          mergeTransportAlongWitness (n := n) w
            ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) := by
              simp [hRootEval]

/-- If the owner `q2` anchor is *not* selected for complement, an `H`-map
forces the root choice to equal the owner pin. -/
theorem rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hEscH : IsGMap H (commonRootAnchorComplementEscapeMap (n := n) D selected))
    (hQ2NotSel : ¬ selected (q2 (n := n) (w := w))) :
    D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero = d.pinned := by
  have hNecessary :=
    d.necessaryTargetEquation_of_isGMap D selected hEscH
  have hQ2Eval :
      commonRootAnchorComplementEscapeMap (n := n) D selected
        (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
          t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
    have hQ2NotSelRep :
        ¬ selected (⟦sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))⟧ :
          SourceOrbitQuotient (n := n) G) := by
      simpa [sourceOrbitRepresentative_mk] using hQ2NotSel
    exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_not_selected
      (n := n) D selected d.q2RepresentativeNonzero hQ2NotSelRep
  have hTransportRoot :
      mergeTransportAlongWitness (n := n) w
        ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) =
          t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
    calc
      mergeTransportAlongWitness (n := n) w
          ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target)
          =
            commonRootAnchorComplementEscapeMap (n := n) D selected
              (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := hNecessary.symm
      _ = t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := hQ2Eval
  have hTransportEq :
      mergeTransportAlongWitness (n := n) w
        ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) =
          mergeTransportAlongWitness (n := n) w d.pinned.target := by
    exact hTransportRoot.trans d.orientedTargetEquation
  have hTargetEq :
      (D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target = d.pinned.target :=
    mergeTransportAlongWitness_injective (n := n) w hTransportEq
  exact LocalFactor.ext hTargetEq

/-- If `q2` is complemented while the root is already pinned to the owner value,
`H`-equivariance is impossible. -/
theorem not_isGMap_of_rootChoice_eq_pinned_of_q2_selected
    [NeZero n]
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (D : VariableZeroPatchData (n := n) G t)
    (selected : SourceOrbitQuotient (n := n) G → Prop)
    [DecidablePred selected]
    (hRootPinned :
      D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero = d.pinned)
    (hQ2Sel : selected (q2 (n := n) (w := w))) :
    ¬ IsGMap H (commonRootAnchorComplementEscapeMap (n := n) D selected) := by
  intro hEscH
  have hNecessary :=
    d.necessaryTargetEquation_of_isGMap D selected hEscH
  have hQ2Eval :
      commonRootAnchorComplementEscapeMap (n := n) D selected
        (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) =
          (t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)))).complement := by
    have hQ2SelRep :
        selected (⟦sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))⟧ :
          SourceOrbitQuotient (n := n) G) := by
      simpa [sourceOrbitRepresentative_mk] using hQ2Sel
    exact commonRootAnchorComplementEscapeMap_apply_of_ne_zero_of_selected
      (n := n) D selected d.q2RepresentativeNonzero hQ2SelRep
  have hTransportRoot :
      mergeTransportAlongWitness (n := n) w
        ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) =
          t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
    calc
      mergeTransportAlongWitness (n := n) w
          ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target)
          =
            mergeTransportAlongWitness (n := n) w d.pinned.target := by
              simp [hRootPinned]
      _ = t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := d.orientedTargetEquation.symm
  have hCompSelf :
      (t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)))).complement =
        t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
    calc
      (t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)))).complement
          =
            commonRootAnchorComplementEscapeMap (n := n) D selected
              (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := by
                symm
                exact hQ2Eval
      _ =
            mergeTransportAlongWitness (n := n) w
              ((D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero).target) := hNecessary
      _ = t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w))) := hTransportRoot
  exact (complement_ne_self (n := n)
    (t (sourceOrbitRepresentative (n := n) G (q2 (n := n) (w := w)))) hCompSelf)

end OrientedAnchoredBoundaryPinData

/-- Minimal proper overgroups that merge `G` source orbits. -/
abbrev MinimalMergeOvergroup
    (G : Subgroup (Equiv.Perm (Fin n))) :=
  {H : Subgroup (Equiv.Perm (Fin n)) //
    IsMinimalProperOvergroup G H ∧ SourceOrbitMerge G H}

/-- Orbit selector induced by owner inventory:
select exactly the `q2` orbits of owners pinned at the common root factor `a`. -/
def selectedAnchorOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {qRoot : SourceOrbitQuotient (n := n) G}
    (a : LocalFactor (n := n) G qRoot)
    (owner :
      (M : MinimalMergeOvergroup (n := n) G) →
        Σ w : VariableZeroPatchMergeWitness (n := n) G M.1,
          OrientedAnchoredBoundaryPinData (n := n) (t := t) w qRoot)
    (q : SourceOrbitQuotient (n := n) G) : Prop :=
  ∃ M : MinimalMergeOvergroup (n := n) G,
    (owner M).2.pinned = a ∧
      q =
        (⟦(owner M).1.source.rightAct (owner M).1.sigma⟧ :
          SourceOrbitQuotient (n := n) G)

theorem selectedAnchorOrbit_of_owner_pinned_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {qRoot : SourceOrbitQuotient (n := n) G}
    {a : LocalFactor (n := n) G qRoot}
    (owner :
      (M : MinimalMergeOvergroup (n := n) G) →
        Σ w : VariableZeroPatchMergeWitness (n := n) G M.1,
          OrientedAnchoredBoundaryPinData (n := n) (t := t) w qRoot)
    (M : MinimalMergeOvergroup (n := n) G)
    (hPinned : (owner M).2.pinned = a) :
    selectedAnchorOrbit (n := n) (t := t) a owner
      (⟦(owner M).1.source.rightAct (owner M).1.sigma⟧ :
        SourceOrbitQuotient (n := n) G) := by
  refine ⟨M, hPinned, rfl⟩

/-- Endpoint data for the common-root anchor-complement escape compiler. -/
structure CommonRootAnchorComplementEscapeEndpointData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  symm_eq : Sym t = G
  qRoot : SourceOrbitQuotient (n := n) G
  rootRepresentativeZero :
    t (sourceOrbitRepresentative (n := n) G qRoot) = BoolSeq.zero
  a : LocalFactor (n := n) G qRoot
  aTargetNeOne : a.target ≠ BoolSeq.one
  D : VariableZeroPatchData (n := n) G t
  DRootChoiceEqA :
    D.zeroOrbitLocalFactor qRoot rootRepresentativeZero = a
  owner :
    (M : MinimalMergeOvergroup (n := n) G) →
      Σ w : VariableZeroPatchMergeWitness (n := n) G M.1,
        OrientedAnchoredBoundaryPinData (n := n) (t := t) w qRoot
  selected_owner_q2_implies_pinned_eq_a :
    ∀ M : MinimalMergeOvergroup (n := n) G,
      selectedAnchorOrbit (n := n) (t := t) a owner
        (⟦(owner M).1.source.rightAct (owner M).1.sigma⟧ :
          SourceOrbitQuotient (n := n) G) →
      (owner M).2.pinned = a

noncomputable def CommonRootAnchorComplementEscapeEndpointData.of_canonicalRootLocalFactor
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {qRoot : SourceOrbitQuotient (n := n) G}
    {H : Subgroup (Equiv.Perm (Fin n))}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (symm_eq : Sym t = G)
    (d : OrientedAnchoredBoundaryPinData (n := n) t w qRoot)
    (D : VariableZeroPatchData (n := n) G t)
    (DRootChoiceEqA :
      D.zeroOrbitLocalFactor qRoot d.rootRepresentativeZero =
        d.canonicalRootLocalFactor)
    (owner :
      (M : MinimalMergeOvergroup (n := n) G) →
        Σ w : VariableZeroPatchMergeWitness (n := n) G M.1,
          OrientedAnchoredBoundaryPinData (n := n) (t := t) w qRoot)
    (selected_owner_q2_implies_pinned_eq_a :
      ∀ M : MinimalMergeOvergroup (n := n) G,
        selectedAnchorOrbit (n := n) (t := t) d.canonicalRootLocalFactor owner
          (⟦(owner M).1.source.rightAct (owner M).1.sigma⟧ :
            SourceOrbitQuotient (n := n) G) →
        (owner M).2.pinned = d.canonicalRootLocalFactor) :
    CommonRootAnchorComplementEscapeEndpointData (n := n) G t where
  symm_eq := symm_eq
  qRoot := qRoot
  rootRepresentativeZero := d.rootRepresentativeZero
  a := d.canonicalRootLocalFactor
  aTargetNeOne := d.canonicalRootLocalFactor_target_ne_one
  D := D
  DRootChoiceEqA := DRootChoiceEqA
  owner := owner
  selected_owner_q2_implies_pinned_eq_a :=
    selected_owner_q2_implies_pinned_eq_a

namespace CommonRootAnchorComplementEscapeEndpointData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {t : BoolSeq n → BoolSeq n}

def selectedOrbit
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    SourceOrbitQuotient (n := n) G → Prop :=
  selectedAnchorOrbit (n := n) (t := t) d.a d.owner

theorem selectedOrbit_rep_ne_one
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    ∀ q : SourceOrbitQuotient (n := n) G,
      d.selectedOrbit q →
        t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.one := by
  intro q hq
  rcases hq with ⟨M, hPinned, hqEq⟩
  subst hqEq
  let w := (d.owner M).1
  let o := (d.owner M).2
  have hTransportNeOne :
      mergeTransportAlongWitness (n := n) w d.a.target ≠ BoolSeq.one :=
    mergeTransportAlongWitness_ne_one (n := n) (w := w) d.aTargetNeOne
  have hEqTarget :
      t (sourceOrbitRepresentative (n := n) G
        (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)) =
          mergeTransportAlongWitness (n := n) w d.a.target := by
    simpa [w, o, hPinned] using o.orientedTargetEquation
  intro hOne
  apply hTransportNeOne
  calc
    mergeTransportAlongWitness (n := n) w d.a.target
        =
          t (sourceOrbitRepresentative (n := n) G
            (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G)) := hEqTarget.symm
    _ = BoolSeq.one := hOne

noncomputable def compiledMap
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    BoolSeq n → BoolSeq n := by
  classical
  exact commonRootAnchorComplementEscapeMap (n := n) d.D d.selectedOrbit

theorem compiledMap_isGMap
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    IsGMap G d.compiledMap := by
  classical
  simpa [compiledMap] using
    (commonRootAnchorComplementEscapeMap_isGMap
      (n := n) d.D d.selectedOrbit)

theorem compiledMap_ne_zero
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t)
    (x : BoolSeq n) :
    d.compiledMap x ≠ BoolSeq.zero := by
  classical
  simpa [compiledMap] using
    (commonRootAnchorComplementEscapeMap_ne_zero
      (n := n) d.D d.selectedOrbit d.selectedOrbit_rep_ne_one x)

noncomputable def compiledNowhereZeroGMap
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    NowhereZeroGMap G where
  toFun := d.compiledMap
  isGMap := d.compiledMap_isGMap
  nowhereZero := d.compiledMap_ne_zero

/-- Every minimal proper overgroup is excluded from the compiled map symmetry. -/
theorem minimalProperOvergroup_not_mem_overgroupEvent
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hHmin : IsMinimalProperOvergroup G H) :
    d.compiledNowhereZeroGMap ∉ overgroupEvent (n := n) (G := G) H := by
  classical
  intro hEvent
  have hEscH : IsGMap H d.compiledMap := by
    simpa [compiledNowhereZeroGMap, compiledMap] using hEvent
  by_cases hMerge : SourceOrbitMerge G H
  · let M : MinimalMergeOvergroup (n := n) G := ⟨H, ⟨hHmin, hMerge⟩⟩
    let w : VariableZeroPatchMergeWitness (n := n) G H := (d.owner M).1
    let o : OrientedAnchoredBoundaryPinData (n := n) (t := t) w d.qRoot := (d.owner M).2
    have hRootEq :
        d.D.zeroOrbitLocalFactor d.qRoot d.rootRepresentativeZero = d.a :=
      d.DRootChoiceEqA
    by_cases hPinnedEq : o.pinned = d.a
    · have hQ2Sel :
          d.selectedOrbit
            (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G) := by
        exact selectedAnchorOrbit_of_owner_pinned_eq
          (n := n) (t := t) d.owner M hPinnedEq
      have hRootPinned :
          d.D.zeroOrbitLocalFactor d.qRoot o.rootRepresentativeZero = o.pinned := by
        calc
          d.D.zeroOrbitLocalFactor d.qRoot o.rootRepresentativeZero = d.a := by
            simpa [o] using hRootEq
          _ = o.pinned := hPinnedEq.symm
      have hNot :=
        o.not_isGMap_of_rootChoice_eq_pinned_of_q2_selected
          (D := d.D) (selected := d.selectedOrbit) hRootPinned
            (by simpa [OrientedAnchoredBoundaryPinData.q2, o, w] using hQ2Sel)
      exact hNot (by simpa [compiledMap] using hEscH)
    · have hQ2NotSel :
          ¬ d.selectedOrbit
            (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G) := by
        intro hSel
        have hPinFromSel := d.selected_owner_q2_implies_pinned_eq_a M
          (by simpa [OrientedAnchoredBoundaryPinData.q2, o, w] using hSel)
        exact hPinnedEq hPinFromSel
      have hRootPinned :
          d.D.zeroOrbitLocalFactor d.qRoot o.rootRepresentativeZero = o.pinned :=
        o.rootChoice_eq_pinned_of_isGMap_of_q2_not_selected
          (D := d.D) (selected := d.selectedOrbit)
          (by simpa [compiledMap] using hEscH)
          (by simpa [OrientedAnchoredBoundaryPinData.q2, o, w] using hQ2NotSel)
      have : o.pinned = d.a := by
        calc
          o.pinned = d.D.zeroOrbitLocalFactor d.qRoot o.rootRepresentativeZero := by
            symm
            exact hRootPinned
          _ = d.a := by simpa [o] using hRootEq
      exact hPinnedEq this
  · have htH :
      IsGMap H t :=
        isGMap_of_commonRootAnchorComplementEscape_isGMap_of_noSourceOrbitMerge
          (n := n) hHmin.1.le d.D d.selectedOrbit hMerge
            (by simpa [compiledMap] using hEscH)
    have hHleG : H ≤ G := by
      have hHleSym : H ≤ Sym t := IsGMap.le_Sym htH
      simpa [d.symm_eq] using hHleSym
    exact hHmin.1.not_ge hHleG

theorem compiledNowhereZeroGMap_not_mem_minimalProperOvergroupEventUnion
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    d.compiledNowhereZeroGMap ∉ minimalProperOvergroupEventUnion (n := n) G := by
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨H, hHmin, hEvent⟩
  exact d.minimalProperOvergroup_not_mem_overgroupEvent H hHmin hEvent

theorem Sym_compiledMap_eq
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    Sym d.compiledNowhereZeroGMap.toFun = G := by
  exact
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n)
      (G := G)
      (t := d.compiledNowhereZeroGMap)).1
      (d.compiledNowhereZeroGMap_not_mem_minimalProperOvergroupEventUnion)

theorem fpfRepresentable
    [NeZero n]
    (d : CommonRootAnchorComplementEscapeEndpointData (n := n) G t) :
    FPFRepresentable G := by
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  exact ⟨d.compiledNowhereZeroGMap, d.Sym_compiledMap_eq⟩

end CommonRootAnchorComplementEscapeEndpointData

end PermGroupBoolean.Q2fpf
