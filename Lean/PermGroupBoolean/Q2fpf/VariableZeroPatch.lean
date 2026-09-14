import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import PermGroupBoolean.Q2fpf.AllMinimalNoSourceMergeZeroPatch

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open scoped BigOperators

variable {n : ℕ}

/-- Orbitwise variable zero-patch data for a `G`-equivariant map `t`.

For each `G`-source orbit whose canonical representative is sent to `0`, we
choose one concrete `LocalFactor` over that orbit.  On nonzero orbits the patch
reuses the original value of `t` at the representative. -/
structure VariableZeroPatchData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n) where
  isGMap : IsGMap G t
  zeroOrbitLocalFactor :
    ∀ q : SourceOrbitQuotient (n := n) G,
      t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero →
        LocalFactor (n := n) G q

private noncomputable def localFactorOfGMapAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (q : SourceOrbitQuotient (n := n) G)
    (hne : t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero) :
    LocalFactor (n := n) G q where
  target := t (sourceOrbitRepresentative (n := n) G q)
  nonzero := hne
  fixedByRepresentativeStabilizer := by
    intro σ hσ
    have hEq := ht σ hσ.1 (sourceOrbitRepresentative (n := n) G q)
    rw [hσ.2] at hEq
    exact hEq.symm

private theorem gMap_zero_of_eq_zero_of_sameOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {x y : BoolSeq n}
    (hxy : SameGOrbit G x y)
    (hx0 : t x = BoolSeq.zero) :
    t y = BoolSeq.zero := by
  rcases hxy with ⟨σ, hσ⟩
  calc
    t y = t (x.rightAct (σ : Equiv.Perm (Fin n))) := by rw [hσ]
    _ = (t x).rightAct (σ : Equiv.Perm (Fin n)) := ht σ σ.property x
    _ = BoolSeq.zero := by
      rw [hx0]
      simp [zero_rightAct]

private theorem gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    {q : SourceOrbitQuotient (n := n) G}
    (hne : t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero)
    {x : BoolSeq n}
    (hx : SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x) :
    t x =
      (sourceOrbitLabelOfFixedTarget
        (LocalFactor.toFixedTargets
          (localFactorOfGMapAt (n := n) ht q hne))).label x := by
  rcases hx with ⟨τ, hτ⟩
  rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
    (t := LocalFactor.toFixedTargets
      (localFactorOfGMapAt (n := n) ht q hne))
    (σ := τ) hτ.symm]
  calc
    t x = t ((sourceOrbitRepresentative (n := n) G q).rightAct
        (τ : Equiv.Perm (Fin n))) := by rw [hτ]
    _ = (t (sourceOrbitRepresentative (n := n) G q)).rightAct
        (τ : Equiv.Perm (Fin n)) := ht τ τ.property _

def VariableZeroPatchData.representativeZeroIff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (x : BoolSeq n) :
    t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero ↔
      t x = BoolSeq.zero := by
  constructor
  · intro hRepZero
    exact gMap_zero_of_eq_zero_of_sameOrbit
      (n := n) D.isGMap
      (sameGOrbit_sourceOrbitRepresentative (n := n) G x)
      hRepZero
  · intro hxZero
    exact gMap_zero_of_eq_zero_of_sameOrbit
      (n := n) D.isGMap
      (sameGOrbit_symm
        (sameGOrbit_sourceOrbitRepresentative (n := n) G x))
      hxZero

noncomputable def VariableZeroPatchData.localFactorFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t) :
    (q : SourceOrbitQuotient (n := n) G) → LocalFactor (n := n) G q :=
  fun q =>
    if hZero : t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero then
      D.zeroOrbitLocalFactor q hZero
    else
      localFactorOfGMapAt (n := n) D.isGMap q hZero

@[simp] theorem VariableZeroPatchData.localFactorFamily_of_rep_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    {q : SourceOrbitQuotient (n := n) G}
    (hZero : t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero) :
    D.localFactorFamily q = D.zeroOrbitLocalFactor q hZero := by
  simp [VariableZeroPatchData.localFactorFamily, hZero]

@[simp] theorem VariableZeroPatchData.localFactorFamily_of_rep_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    {q : SourceOrbitQuotient (n := n) G}
    (hNe : t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero) :
    D.localFactorFamily q = localFactorOfGMapAt (n := n) D.isGMap q hNe := by
  simp [VariableZeroPatchData.localFactorFamily, hNe]

noncomputable def VariableZeroPatchData.zeroOrbitLocalFactorAt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (x : BoolSeq n)
    (hxZero : t x = BoolSeq.zero) :
    LocalFactor (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G) :=
  D.zeroOrbitLocalFactor
    (⟦x⟧ : SourceOrbitQuotient (n := n) G)
    ((D.representativeZeroIff x).2 hxZero)

/-- The `G`-source orbit coordinates whose canonical representatives are zero
for `t`. -/
abbrev VariableZeroPatchZeroOrbit
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n) :=
  { q : SourceOrbitQuotient (n := n) G //
      t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero }

/-- Explicit parametrization of `VariableZeroPatchData G t` by the local-factor
choices on exactly the zero source-orbit coordinates of `t`. -/
noncomputable def variableZeroPatchDataEquivZeroOrbitFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t) :
    VariableZeroPatchData (n := n) G t ≃
      ((q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
        LocalFactor (n := n) G q.1) where
  toFun D := fun q => D.zeroOrbitLocalFactor q.1 q.2
  invFun f := {
    isGMap := ht
    zeroOrbitLocalFactor := fun q hZero => f ⟨q, hZero⟩ }
  left_inv D := by
    cases D with
    | mk hG hZero =>
        have hEq : ht = hG := Subsingleton.elim _ _
        cases hEq
        rfl
  right_inv f := by
    rfl

noncomputable instance variableZeroPatchDataDecidableEq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n) :
    DecidableEq (VariableZeroPatchData (n := n) G t) :=
  Classical.decEq _

noncomputable instance variableZeroPatchDataFintype
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n) :
    Fintype (VariableZeroPatchData (n := n) G t) := by
  classical
  by_cases ht : IsGMap G t
  · exact
      Fintype.ofEquiv
        ((q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
          LocalFactor (n := n) G q.1)
        (variableZeroPatchDataEquivZeroOrbitFamily
          (n := n) (G := G) (t := t) ht).symm
  · have hEmpty : IsEmpty (VariableZeroPatchData (n := n) G t) := by
      refine ⟨fun D => ht ?_⟩
      exact D.isGMap
    exact Fintype.ofIsEmpty

/-- The variable zero-patch selection space is the product of the local-factor
fibres over the zero source-orbit coordinates of `t`. -/
theorem card_variableZeroPatchData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t) :
    Fintype.card (VariableZeroPatchData (n := n) G t) =
      ∏ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
        Fintype.card (LocalFactor (n := n) G q.1) := by
  classical
  calc
    Fintype.card (VariableZeroPatchData (n := n) G t) =
        Fintype.card
          ((q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
            LocalFactor (n := n) G q.1) := by
              exact
                Fintype.card_congr
                  (variableZeroPatchDataEquivZeroOrbitFamily
                    (n := n) (G := G) (t := t) ht)
    _ = ∏ q : VariableZeroPatchZeroOrbit (n := n) (G := G) t,
          Fintype.card (LocalFactor (n := n) G q.1) := by
            exact Fintype.card_pi

noncomputable def VariableZeroPatchData.toOrbitwiseTargetFamily
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t) :
    OrbitwiseTargetFamily (n := n) (G := G) :=
  localFactorsToOrbitwiseTargetFamily (n := n) D.localFactorFamily

/-- The bundled nowhere-zero map obtained by patching the zero `G`-orbits of
`t` with the orbitwise local choices recorded in `D`. -/
noncomputable def variableZeroPatchNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t) :
    NowhereZeroGMap G :=
  orbitwiseTargetFamilyToNowhereZeroGMap (n := n) D.toOrbitwiseTargetFamily

@[simp] theorem commonPunctureOrbitwiseParametrization_variableZeroPatchNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t) :
    commonPunctureOrbitwiseParametrization (n := n) G
      (variableZeroPatchNowhereZeroGMap D) =
        D.localFactorFamily := by
  exact (commonPunctureOrbitwiseParametrization (n := n) G).apply_symm_apply D.localFactorFamily

@[simp] theorem variableZeroPatchNowhereZeroGMap_apply_rep
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (q : SourceOrbitQuotient (n := n) G) :
    variableZeroPatchNowhereZeroGMap D
      (sourceOrbitRepresentative (n := n) G q) =
        (D.localFactorFamily q).target := by
  exact orbitwiseTargetFamilyValue_apply_rep (n := n) D.toOrbitwiseTargetFamily q

theorem variableZeroPatchNowhereZeroGMap_apply_eq_label
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (x : BoolSeq n) :
    variableZeroPatchNowhereZeroGMap D x =
      (sourceOrbitLabelOfFixedTarget
        ((D.localFactorFamily
          (⟦x⟧ : SourceOrbitQuotient (n := n) G)).toFixedTargets)).label x := by
  simpa [variableZeroPatchNowhereZeroGMap, VariableZeroPatchData.toOrbitwiseTargetFamily]
    using orbitwiseTargetFamilyValue_eq_label
      (n := n) D.toOrbitwiseTargetFamily
      (x := x)
      (q := (⟦x⟧ : SourceOrbitQuotient (n := n) G))
      rfl

@[simp] theorem variableZeroPatchNowhereZeroGMap_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (x : BoolSeq n) :
    variableZeroPatchNowhereZeroGMap D x ≠ BoolSeq.zero :=
  (variableZeroPatchNowhereZeroGMap D).nowhereZero x

theorem variableZeroPatchNowhereZeroGMap_apply_of_eq_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    {x : BoolSeq n}
    (hxZero : t x = BoolSeq.zero) :
    variableZeroPatchNowhereZeroGMap D x =
      (sourceOrbitLabelOfFixedTarget
        ((D.zeroOrbitLocalFactorAt x hxZero).toFixedTargets)).label x := by
  have hRepZero :
      t (sourceOrbitRepresentative (n := n) G
        (⟦x⟧ : SourceOrbitQuotient (n := n) G)) = BoolSeq.zero :=
    (D.representativeZeroIff x).2 hxZero
  have hEq :
      D.localFactorFamily
        (⟦x⟧ : SourceOrbitQuotient (n := n) G) =
          D.zeroOrbitLocalFactorAt x hxZero := by
    simp [VariableZeroPatchData.zeroOrbitLocalFactorAt,
      VariableZeroPatchData.localFactorFamily, hRepZero]
  rw [variableZeroPatchNowhereZeroGMap_apply_eq_label]
  simp [hEq]

theorem variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    {x : BoolSeq n}
    (hxNe : t x ≠ BoolSeq.zero) :
    variableZeroPatchNowhereZeroGMap D x = t x := by
  let q : SourceOrbitQuotient (n := n) G := ⟦x⟧
  have hxOrbit :
      SameGOrbit G (sourceOrbitRepresentative (n := n) G q) x := by
    simpa [q] using sameGOrbit_sourceOrbitRepresentative (n := n) G x
  have hRepNe :
      t (sourceOrbitRepresentative (n := n) G q) ≠ BoolSeq.zero := by
    intro hRepZero
    exact hxNe <|
      gMap_zero_of_eq_zero_of_sameOrbit (n := n) D.isGMap hxOrbit hRepZero
  rw [variableZeroPatchNowhereZeroGMap_apply_eq_label]
  rw [D.localFactorFamily_of_rep_ne_zero hRepNe]
  exact
    (gMap_eq_sourceOrbitLabelOfFixedTarget_of_sameOrbit
      (n := n) D.isGMap hRepNe hxOrbit).symm

/-- Recovery for the variable orbitwise zero-patch: under no source-orbit merge,
any extra `H`-equivariance of the patched map was already present in `t`. -/
theorem isGMap_of_variableZeroPatch_isGMap_of_noSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (_hGH : G ≤ H)
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (hPatchedH : IsGMap H (variableZeroPatchNowhereZeroGMap D).toFun) :
    IsGMap H t := by
  intro σ hσH x
  obtain ⟨τ, hτ⟩ :=
    sameGOrbit_rightAct_of_not_sourceOrbitMerge
      (n := n) hNoMerge hσH x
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
      _ = (t x).rightAct σ := by
        simp [hxZero, zero_rightAct]
  · have hxσNe : t (x.rightAct σ) ≠ BoolSeq.zero := by
      intro hxσZero
      rw [htOrbit] at hxσZero
      exact hxZero ((rightAct_eq_zero_iff (t x) (τ : Equiv.Perm (Fin n))).1 hxσZero)
    calc
      t (x.rightAct σ)
          = variableZeroPatchNowhereZeroGMap D (x.rightAct σ) := by
              symm
              exact variableZeroPatchNowhereZeroGMap_apply_of_ne_zero D hxσNe
      _ = (variableZeroPatchNowhereZeroGMap D x).rightAct σ := hPatchedH σ hσH x
      _ = (t x).rightAct σ := by
            rw [variableZeroPatchNowhereZeroGMap_apply_of_ne_zero D hxZero]

/-- A variable orbitwise zero-patch cannot land in a strict no-source-merge
overgroup event when `t` already has exact symmetry `G`. -/
theorem variableZeroPatchNowhereZeroGMap_not_mem_overgroupEvent_of_symm_eq_of_noSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (hProper : G < H)
    (hSymt : Sym t = G)
    (hNoMerge : ¬ SourceOrbitMerge G H) :
    variableZeroPatchNowhereZeroGMap D ∉ overgroupEvent (n := n) (G := G) H := by
  intro hMem
  have htH :=
    isGMap_of_variableZeroPatch_isGMap_of_noSourceOrbitMerge
      (n := n) hProper.le D hNoMerge hMem
  have hHleG : H ≤ G := by
    have hHleSym : H ≤ Sym t := IsGMap.le_Sym htH
    simpa [hSymt] using hHleSym
  exact hProper.not_ge hHleG

/-- All minimal proper overgroup events with no source-orbit merge are excluded
simultaneously for every orbitwise variable zero-patch choice. -/
theorem variableZeroPatchNowhereZeroGMap_not_mem_minimalProperOvergroupEventUnion_of_symm_eq_of_forall_noSourceOrbitMerge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (hSymt : Sym t = G)
    (hNoMerge :
      ∀ H, IsMinimalProperOvergroup G H → ¬ SourceOrbitMerge G H) :
    variableZeroPatchNowhereZeroGMap D ∉
      minimalProperOvergroupEventUnion (n := n) G := by
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨H, hHmin, hEvent⟩
  exact
    variableZeroPatchNowhereZeroGMap_not_mem_overgroupEvent_of_symm_eq_of_noSourceOrbitMerge
      (n := n) D hHmin.1 hSymt (hNoMerge H hHmin) hEvent

/-- Exact symmetry survives every orbitwise variable zero-patch choice once all
minimal proper overgroups avoid source-orbit merges. -/
theorem Sym_variableZeroPatchNowhereZeroGMap_eq_of_symm_eq_of_forall_minimalProperOvergroup_noSourceOrbitMerge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (hSymt : Sym t = G)
    (hNoMerge :
      ∀ H, IsMinimalProperOvergroup G H → ¬ SourceOrbitMerge G H) :
    Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  exact
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n)
      (G := G)
      (t := variableZeroPatchNowhereZeroGMap D)).1 <|
      variableZeroPatchNowhereZeroGMap_not_mem_minimalProperOvergroupEventUnion_of_symm_eq_of_forall_noSourceOrbitMerge
        (n := n) D hSymt hNoMerge

/-- Concrete witness that `H` merges two distinct `G`-source orbits. -/
structure VariableZeroPatchMergeWitness
    (G H : Subgroup (Equiv.Perm (Fin n))) where
  sigma : Equiv.Perm (Fin n)
  sigma_mem : sigma ∈ H
  source : BoolSeq n
  source_merge : ¬ SameGOrbit G source (source.rightAct sigma)

private theorem exists_sourceOrbitRepresentative_transporters
    {G : Subgroup (Equiv.Perm (Fin n))}
    (σ : Equiv.Perm (Fin n))
    (x : BoolSeq n) :
    ∃ τ₁ τ₂ : G,
      x = (sourceOrbitRepresentative
            (n := n) G (⟦x⟧ : SourceOrbitQuotient (n := n) G)).rightAct
          (τ₁ : Equiv.Perm (Fin n)) ∧
      sourceOrbitRepresentative
          (n := n) G (⟦x.rightAct σ⟧ : SourceOrbitQuotient (n := n) G) =
        (x.rightAct σ).rightAct (τ₂ : Equiv.Perm (Fin n)) := by
  rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ₁, hτ₁⟩
  rcases sameGOrbit_symm
      (sameGOrbit_sourceOrbitRepresentative (n := n) G (x.rightAct σ)) with
    ⟨τ₂, hτ₂⟩
  exact ⟨τ₁, τ₂, hτ₁.symm, hτ₂.symm⟩

noncomputable def VariableZeroPatchMergeWitness.sourceTransporter
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) : G :=
  Classical.choose
    (exists_sourceOrbitRepresentative_transporters
      (n := n) (G := G) w.sigma w.source)

noncomputable def VariableZeroPatchMergeWitness.imageRepresentativeTransporter
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) : G :=
  Classical.choose <|
    Classical.choose_spec
      (exists_sourceOrbitRepresentative_transporters
        (n := n) (G := G) w.sigma w.source)

theorem VariableZeroPatchMergeWitness.sourceTransporter_spec
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    w.source =
      (sourceOrbitRepresentative
        (n := n) G (⟦w.source⟧ : SourceOrbitQuotient (n := n) G)).rightAct
        (w.sourceTransporter : Equiv.Perm (Fin n)) :=
  (Classical.choose_spec <|
    Classical.choose_spec
      (exists_sourceOrbitRepresentative_transporters
        (n := n) (G := G) w.sigma w.source)).1

theorem VariableZeroPatchMergeWitness.imageRepresentativeTransporter_spec
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    sourceOrbitRepresentative
        (n := n) G
        (⟦w.source.rightAct w.sigma⟧ : SourceOrbitQuotient (n := n) G) =
      (w.source.rightAct w.sigma).rightAct
        (w.imageRepresentativeTransporter : Equiv.Perm (Fin n)) :=
  (Classical.choose_spec <|
    Classical.choose_spec
      (exists_sourceOrbitRepresentative_transporters
        (n := n) (G := G) w.sigma w.source)).2

/-- The trace of the `H`-event on the variable zero-patch selection space. -/
def variableZeroPatchEventTrace
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Set (VariableZeroPatchData (n := n) G t) :=
  {D | variableZeroPatchNowhereZeroGMap D ∈ overgroupEvent (n := n) (G := G) H}

/-- Necessary witness-level compatibility constraint on the selection data for
a concrete source-orbit merge witness.  This is an honest necessary condition
on the selection-space trace; no cylinder/equality claim is made. -/
def variableZeroPatchMergeConstraintSet
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    Set (VariableZeroPatchData (n := n) G t) :=
  {D |
    let q₁ : SourceOrbitQuotient (n := n) G := ⟦w.source⟧
    let q₂ : SourceOrbitQuotient (n := n) G := ⟦w.source.rightAct w.sigma⟧
    let τ₁ : G := w.sourceTransporter
    let τ₂ : G := w.imageRepresentativeTransporter
    (D.localFactorFamily q₂).target =
      ((((D.localFactorFamily q₁).target).rightAct
          (τ₁ : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
        (τ₂ : Equiv.Perm (Fin n))}

theorem variableZeroPatch_mem_mergeConstraintSet_of_mem_overgroupEvent
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (D : VariableZeroPatchData (n := n) G t)
    (w : VariableZeroPatchMergeWitness (n := n) G H)
    (hEvent : variableZeroPatchNowhereZeroGMap D ∈ overgroupEvent (n := n) (G := G) H) :
    D ∈ variableZeroPatchMergeConstraintSet (n := n) t w := by
  let q₁ : SourceOrbitQuotient (n := n) G := ⟦w.source⟧
  let q₂ : SourceOrbitQuotient (n := n) G := ⟦w.source.rightAct w.sigma⟧
  let τ₁ : G := w.sourceTransporter
  let τ₂ : G := w.imageRepresentativeTransporter
  have hx :
      variableZeroPatchNowhereZeroGMap D w.source =
        ((D.localFactorFamily q₁).target).rightAct
          (τ₁ : Equiv.Perm (Fin n)) := by
    calc
      variableZeroPatchNowhereZeroGMap D w.source
          =
            (sourceOrbitLabelOfFixedTarget
              ((D.localFactorFamily q₁).toFixedTargets)).label w.source := by
                rw [variableZeroPatchNowhereZeroGMap_apply_eq_label]
      _ =
            (((D.localFactorFamily q₁).toFixedTargets).1).rightAct
              (τ₁ : Equiv.Perm (Fin n)) := by
                rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
                  (t := (D.localFactorFamily q₁).toFixedTargets)
                  (σ := τ₁)
                  (w.sourceTransporter_spec)]
      _ = ((D.localFactorFamily q₁).target).rightAct
            (τ₁ : Equiv.Perm (Fin n)) := rfl
  have hRep :
      variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q₂) =
        (variableZeroPatchNowhereZeroGMap D
            (w.source.rightAct w.sigma)).rightAct
          (τ₂ : Equiv.Perm (Fin n)) := by
    calc
      variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q₂)
          =
            variableZeroPatchNowhereZeroGMap D
              ((w.source.rightAct w.sigma).rightAct
                (τ₂ : Equiv.Perm (Fin n))) := by
                  rw [w.imageRepresentativeTransporter_spec]
      _ =
            (variableZeroPatchNowhereZeroGMap D
              (w.source.rightAct w.sigma)).rightAct
                (τ₂ : Equiv.Perm (Fin n)) := by
                  exact
                    (variableZeroPatchNowhereZeroGMap D).isGMap
                      τ₂ τ₂.property _
  have hRep' :
      variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q₂) =
        ((((D.localFactorFamily q₁).target).rightAct
            (τ₁ : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
          (τ₂ : Equiv.Perm (Fin n)) := by
    calc
      variableZeroPatchNowhereZeroGMap D
          (sourceOrbitRepresentative (n := n) G q₂)
          =
            (variableZeroPatchNowhereZeroGMap D
              (w.source.rightAct w.sigma)).rightAct
                (τ₂ : Equiv.Perm (Fin n)) := hRep
      _ =
            (((variableZeroPatchNowhereZeroGMap D w.source).rightAct
              w.sigma).rightAct (τ₂ : Equiv.Perm (Fin n))) := by
                rw [hEvent w.sigma w.sigma_mem w.source]
      _ =
            ((((D.localFactorFamily q₁).target).rightAct
              (τ₁ : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
                (τ₂ : Equiv.Perm (Fin n)) := by
                  rw [hx]
  change
    (D.localFactorFamily q₂).target =
      ((((D.localFactorFamily q₁).target).rightAct
          (τ₁ : Equiv.Perm (Fin n))).rightAct w.sigma).rightAct
        (τ₂ : Equiv.Perm (Fin n))
  rw [← variableZeroPatchNowhereZeroGMap_apply_rep D q₂]
  exact hRep'

theorem variableZeroPatchEventTrace_subset_mergeConstraintSet
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (w : VariableZeroPatchMergeWitness (n := n) G H) :
    variableZeroPatchEventTrace (n := n) (G := G) t H ⊆
      variableZeroPatchMergeConstraintSet (n := n) t w := by
  intro D hTrace
  exact
    variableZeroPatch_mem_mergeConstraintSet_of_mem_overgroupEvent
      (n := n) D w hTrace

/-- An explicit certificate that a concrete merge witness forces one boundary
zero-orbit coordinate of every compatible patch to take a unique local-factor
value. -/
structure VariableZeroPatchBoundaryPinCertificate
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (w : VariableZeroPatchMergeWitness (n := n) G H) where
  q : SourceOrbitQuotient (n := n) G
  representativeZero :
    t (sourceOrbitRepresentative (n := n) G q) = BoolSeq.zero
  pinned : LocalFactor (n := n) G q
  pin :
    ∀ ⦃D : VariableZeroPatchData (n := n) G t⦄,
      D ∈ variableZeroPatchMergeConstraintSet (n := n) t w →
        D.zeroOrbitLocalFactor q representativeZero = pinned

/-- Packaging of an overgroup together with a concrete merge witness and a
boundary-pin certificate for that witness. -/
structure VariableZeroPatchBoundaryPinData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) where
  witness : VariableZeroPatchMergeWitness (n := n) G H
  certificate :
    VariableZeroPatchBoundaryPinCertificate
      (n := n) (G := G) (t := t) witness

def VariableZeroPatchBoundaryPinCertificate.zeroOrbit
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    VariableZeroPatchZeroOrbit (n := n) (G := G) t :=
  ⟨c.q, c.representativeZero⟩

/-- The cylinder in `VariableZeroPatchData G t` where the certified zero-orbit
coordinate is pinned to the certificate's local-factor value. -/
def variableZeroPatchBoundaryPinnedPatchEvent
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    Set (VariableZeroPatchData (n := n) G t) :=
  {D | D.zeroOrbitLocalFactor c.q c.representativeZero = c.pinned}

/-- The actual `H`-event trace sits inside the certified boundary-pinned patch
event. -/
theorem variableZeroPatchEventTrace_subset_boundaryPinnedPatchEvent
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    variableZeroPatchEventTrace (n := n) (G := G) t H ⊆
      variableZeroPatchBoundaryPinnedPatchEvent c := by
  intro D hTrace
  exact
    c.pin <|
      variableZeroPatchEventTrace_subset_mergeConstraintSet
        (n := n) (t := t) w hTrace

noncomputable def variableZeroPatchBoundaryPinnedPatchEventFinset
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    Finset (VariableZeroPatchData (n := n) G t) := by
  classical
  exact Finset.univ.filter fun D => D ∈ variableZeroPatchBoundaryPinnedPatchEvent c

noncomputable def variableZeroPatchEventTraceFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Finset (VariableZeroPatchData (n := n) G t) := by
  classical
  exact Finset.univ.filter fun D => D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H

noncomputable def variableZeroPatchEventTraceFamilyUnionFinset
    {G : Subgroup (Equiv.Perm (Fin n))}
    (t : BoolSeq n → BoolSeq n)
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    Finset (VariableZeroPatchData (n := n) G t) := by
  classical
  exact Finset.univ.filter fun D => ∃ H ∈ S, D ∈ variableZeroPatchEventTrace (n := n) (G := G) t H

private noncomputable def variableZeroPatchBoundaryPinnedPatchEventEquivDroppedFamily
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (ht : IsGMap G t)
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    {D : VariableZeroPatchData (n := n) G t //
        D ∈ variableZeroPatchBoundaryPinnedPatchEvent c} ≃
      ((q : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t //
          q ≠ c.zeroOrbit}) → LocalFactor (n := n) G q.1.1) := by
  classical
  let e :=
    variableZeroPatchDataEquivZeroOrbitFamily
      (n := n) (G := G) (t := t) ht
  refine
    { toFun := fun D q => e D.1 q.1
      invFun := fun f =>
        let family :
            (q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
              LocalFactor (n := n) G q.1 :=
          fun q =>
            by
              by_cases hq : q = c.zeroOrbit
              · cases hq
                exact c.pinned
              · exact f ⟨q, hq⟩
        ⟨e.symm family, by
          change e (e.symm family) c.zeroOrbit = c.pinned
          rw [e.apply_symm_apply]
          simp [family]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro D
    apply Subtype.ext
    apply e.injective
    funext q
    by_cases hq : q = c.zeroOrbit
    · have hPinned : e D.1 c.zeroOrbit = c.pinned := by
        change D.1.zeroOrbitLocalFactor c.q c.representativeZero = c.pinned
        exact D.2
      subst hq
      simpa using hPinned.symm
    · simp [hq]
  · intro f
    funext q
    simp [q.2]

private theorem variableZeroPatchBoundaryPinnedPatchEventFinset_card_mul_localFactor
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (ht : IsGMap G t)
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    Fintype.card (LocalFactor (n := n) G c.q) *
        (variableZeroPatchBoundaryPinnedPatchEventFinset c).card =
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  let dropFam :=
    (q : {q : VariableZeroPatchZeroOrbit (n := n) (G := G) t //
        q ≠ c.zeroOrbit}) → LocalFactor (n := n) G q.1.1
  have hPinnedCard :
      (variableZeroPatchBoundaryPinnedPatchEventFinset c).card =
        Fintype.card dropFam := by
    calc
      (variableZeroPatchBoundaryPinnedPatchEventFinset c).card =
          Fintype.card
            {D : VariableZeroPatchData (n := n) G t //
              D ∈ variableZeroPatchBoundaryPinnedPatchEvent c} := by
                symm
                exact
                  Fintype.card_of_subtype
                    (variableZeroPatchBoundaryPinnedPatchEventFinset c)
                    (fun D => by
                      simp [variableZeroPatchBoundaryPinnedPatchEventFinset])
      _ = Fintype.card dropFam := by
            exact
              Fintype.card_congr
                (variableZeroPatchBoundaryPinnedPatchEventEquivDroppedFamily
                  (n := n) (G := G) (t := t) ht c)
  have hTotal :
      Fintype.card (VariableZeroPatchData (n := n) G t) =
        Fintype.card (LocalFactor (n := n) G c.q) *
          Fintype.card dropFam := by
    calc
      Fintype.card (VariableZeroPatchData (n := n) G t) =
          Fintype.card
            ((q : VariableZeroPatchZeroOrbit (n := n) (G := G) t) →
              LocalFactor (n := n) G q.1) := by
                exact
                  Fintype.card_congr
                    (variableZeroPatchDataEquivZeroOrbitFamily
                      (n := n) (G := G) (t := t) ht)
      _ = Fintype.card (LocalFactor (n := n) G c.q × dropFam) := by
            exact Fintype.card_congr (Equiv.piSplitAt c.zeroOrbit _)
      _ = Fintype.card (LocalFactor (n := n) G c.q) *
            Fintype.card dropFam := by
              exact Fintype.card_prod _ _
  calc
    Fintype.card (LocalFactor (n := n) G c.q) *
        (variableZeroPatchBoundaryPinnedPatchEventFinset c).card =
      Fintype.card (LocalFactor (n := n) G c.q) * Fintype.card dropFam := by
        rw [hPinnedCard]
    _ = Fintype.card (VariableZeroPatchData (n := n) G t) := hTotal.symm

/-- The certified boundary-pinned event occupies exactly a
`1 / |LocalFactor G q|` fraction of the total variable zero-patch space. -/
theorem card_variableZeroPatchBoundaryPinnedPatchEventFinset
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    {w : VariableZeroPatchMergeWitness (n := n) G H}
    (ht : IsGMap G t)
    (c : VariableZeroPatchBoundaryPinCertificate (n := n) (G := G) (t := t) w) :
    (variableZeroPatchBoundaryPinnedPatchEventFinset c).card =
      Fintype.card (VariableZeroPatchData (n := n) G t) /
        Fintype.card (LocalFactor (n := n) G c.q) := by
  have hPos : 0 < Fintype.card (LocalFactor (n := n) G c.q) := by
    exact Fintype.card_pos_iff.mpr ⟨c.pinned⟩
  exact
    Nat.eq_div_of_mul_eq_right hPos.ne'
      (variableZeroPatchBoundaryPinnedPatchEventFinset_card_mul_localFactor
        (n := n) (G := G) (t := t) ht c)

/-- Honest boundary-pin counting bound for the actual `H`-event trace. -/
theorem card_variableZeroPatchEventTraceFinset_le_boundaryPinQuota
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d : VariableZeroPatchBoundaryPinData (n := n) G t H) :
    (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) /
        Fintype.card (LocalFactor (n := n) G d.certificate.q) := by
  classical
  have hSubset :
      variableZeroPatchEventTraceFinset (n := n) (G := G) t H ⊆
        variableZeroPatchBoundaryPinnedPatchEventFinset d.certificate := by
    intro D hD
    simp [variableZeroPatchEventTraceFinset,
      variableZeroPatchBoundaryPinnedPatchEventFinset] at hD ⊢
    exact
      variableZeroPatchEventTrace_subset_boundaryPinnedPatchEvent
        (n := n) (c := d.certificate) hD
  exact
    le_trans
      (Finset.card_le_card hSubset)
      (le_of_eq
        (card_variableZeroPatchBoundaryPinnedPatchEventFinset
          (n := n) (G := G) (t := t) ht d.certificate))

/-- Non-endpoint third bound for the actual `H`-event trace, deduced from an
explicit boundary-pin certificate. -/
theorem third_mul_card_variableZeroPatchEventTraceFinset_le_card_variableZeroPatchData
    {G H : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d : VariableZeroPatchBoundaryPinData (n := n) G t H)
    (hThree : 3 ≤ Fintype.card (LocalFactor (n := n) G d.certificate.q)) :
    3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
      Fintype.card (VariableZeroPatchData (n := n) G t) := by
  classical
  have hSubset :
      variableZeroPatchEventTraceFinset (n := n) (G := G) t H ⊆
        variableZeroPatchBoundaryPinnedPatchEventFinset d.certificate := by
    intro D hD
    simp [variableZeroPatchEventTraceFinset,
      variableZeroPatchBoundaryPinnedPatchEventFinset] at hD ⊢
    exact
      variableZeroPatchEventTrace_subset_boundaryPinnedPatchEvent
        (n := n) (c := d.certificate) hD
  calc
    3 * (variableZeroPatchEventTraceFinset (n := n) (G := G) t H).card ≤
        3 * (variableZeroPatchBoundaryPinnedPatchEventFinset d.certificate).card := by
          exact Nat.mul_le_mul_left 3 (Finset.card_le_card hSubset)
    _ ≤ Fintype.card (LocalFactor (n := n) G d.certificate.q) *
          (variableZeroPatchBoundaryPinnedPatchEventFinset d.certificate).card := by
            exact Nat.mul_le_mul_right _ hThree
    _ = Fintype.card (VariableZeroPatchData (n := n) G t) := by
          exact
            variableZeroPatchBoundaryPinnedPatchEventFinset_card_mul_localFactor
              (n := n) (G := G) (t := t) ht d.certificate

private theorem variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (S : Finset (Subgroup (Equiv.Perm (Fin n)))) :
    variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S =
      S.attach.biUnion (fun H => variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1) := by
  classical
  ext D
  constructor
  · intro h
    simp [variableZeroPatchEventTraceFamilyUnionFinset] at h
    rcases h with ⟨H, hH, hTrace⟩
    refine Finset.mem_biUnion.mpr ?_
    refine ⟨⟨H, hH⟩, by simp, ?_⟩
    simpa [variableZeroPatchEventTraceFinset] using hTrace
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨H, -, hTrace⟩
    simp [variableZeroPatchEventTraceFamilyUnionFinset, variableZeroPatchEventTraceFinset] at hTrace ⊢
    exact ⟨H.1, H.2, hTrace⟩

/-- Finite-family Kraft bound for actual variable-zero-patch traces, with one
explicit boundary-pin certificate per overgroup in the family. -/
theorem card_variableZeroPatchEventTraceFamilyUnionFinset_le_sum_boundaryPinQuotas
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (d : (H : {H // H ∈ S}) → VariableZeroPatchBoundaryPinData (n := n) G t H.1) :
    (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card ≤
      Finset.sum S.attach (fun H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) /
          Fintype.card (LocalFactor (n := n) G (d H).certificate.q)) := by
  classical
  calc
    (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card
        = (S.attach.biUnion
            (fun H => variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1)).card := by
              rw [variableZeroPatchEventTraceFamilyUnionFinset_eq_biUnion
                (n := n) (G := G) (t := t) S]
    _ ≤ Finset.sum S.attach
          (fun H => (variableZeroPatchEventTraceFinset (n := n) (G := G) t H.1).card) := by
            exact Finset.card_biUnion_le
    _ ≤ Finset.sum S.attach (fun H =>
          Fintype.card (VariableZeroPatchData (n := n) G t) /
            Fintype.card (LocalFactor (n := n) G (d H).certificate.q)) := by
              exact Finset.sum_le_sum fun H hH =>
                card_variableZeroPatchEventTraceFinset_le_boundaryPinQuota
                  (n := n) (G := G) (t := t) (H := H.1) ht (d H)

/-- If the certified boundary-pin quotas sum to strictly less than the total
variable zero-patch space, some patch avoids every actual overgroup event in
the family. -/
theorem exists_variableZeroPatchData_avoiding_eventTraces_of_sum_boundaryPinQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (S : Finset (Subgroup (Equiv.Perm (Fin n))))
    (d : (H : {H // H ∈ S}) → VariableZeroPatchBoundaryPinData (n := n) G t H.1)
    (hSum :
      (Finset.sum S.attach (fun H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) /
          Fintype.card (LocalFactor (n := n) G (d H).certificate.q))) <
        Fintype.card (VariableZeroPatchData (n := n) G t)) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      ∀ H ∈ S,
        variableZeroPatchNowhereZeroGMap D ∉ overgroupEvent (n := n) (G := G) H := by
  classical
  have hUnionLt :
      (variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S).card <
        Fintype.card (VariableZeroPatchData (n := n) G t) :=
    lt_of_le_of_lt
      (card_variableZeroPatchEventTraceFamilyUnionFinset_le_sum_boundaryPinQuotas
        (n := n) (G := G) (t := t) ht S d)
      hSum
  obtain ⟨D, -, hDnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := variableZeroPatchEventTraceFamilyUnionFinset (n := n) (G := G) t S)
      (t := (Finset.univ : Finset (VariableZeroPatchData (n := n) G t))) (by
        simpa using hUnionLt)
  refine ⟨D, ?_⟩
  intro H hH hEvent
  exact hDnot (by
    simp [variableZeroPatchEventTraceFamilyUnionFinset,
      variableZeroPatchEventTrace]
    exact ⟨H, hH, hEvent⟩)

/-- Minimal-proper-overgroup endpoint: avoiding all certified actual traces
forces exact symmetry of the patched map. -/
theorem exists_exactSymmetry_variableZeroPatchData_of_sum_minimalProperOvergroup_boundaryPinQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        VariableZeroPatchBoundaryPinData (n := n) G t H.1)
    (hSum :
      (Finset.sum (minimalProperOvergroupsFinset (n := n) G).attach (fun H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) /
          Fintype.card (LocalFactor (n := n) G (d H).certificate.q))) <
        Fintype.card (VariableZeroPatchData (n := n) G t)) :
    ∃ D : VariableZeroPatchData (n := n) G t,
      Sym (variableZeroPatchNowhereZeroGMap D).toFun = G := by
  obtain ⟨D, hAvoid⟩ :=
    exists_variableZeroPatchData_avoiding_eventTraces_of_sum_boundaryPinQuotas_lt
      (n := n) (G := G) (t := t) ht
      (minimalProperOvergroupsFinset (n := n) G) d hSum
  refine ⟨D, ?_⟩
  refine
    (not_mem_minimalProperOvergroupEventUnion_iff_symm_eq
      (n := n)
      (G := G)
      (t := variableZeroPatchNowhereZeroGMap D)).1 ?_
  intro hMem
  rcases mem_minimalProperOvergroupEventUnion_iff.mp hMem with ⟨H, hHmin, hEvent⟩
  have hHmem : H ∈ minimalProperOvergroupsFinset (n := n) G := by
    exact (mem_minimalProperOvergroupsFinset_iff (n := n) (G := G) (H := H)).2 hHmin
  exact hAvoid H hHmem hEvent

/-- FPF endpoint of the certified boundary-pin Kraft noncover theorem. -/
theorem fpfRepresentable_of_variableZeroPatch_sum_minimalProperOvergroup_boundaryPinQuotas_lt
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t)
    (d :
      (H : {H // H ∈ minimalProperOvergroupsFinset (n := n) G}) →
        VariableZeroPatchBoundaryPinData (n := n) G t H.1)
    (hSum :
      (Finset.sum (minimalProperOvergroupsFinset (n := n) G).attach (fun H =>
        Fintype.card (VariableZeroPatchData (n := n) G t) /
          Fintype.card (LocalFactor (n := n) G (d H).certificate.q))) <
        Fintype.card (VariableZeroPatchData (n := n) G t)) :
    BooleanQ2.FPFRepresentable G := by
  rw [fpfRepresentable_iff_nonempty_exactNowhereZeroGMap]
  obtain ⟨D, hSym⟩ :=
    exists_exactSymmetry_variableZeroPatchData_of_sum_minimalProperOvergroup_boundaryPinQuotas_lt
      (n := n) (G := G) (t := t) ht d hSum
  exact ⟨⟨variableZeroPatchNowhereZeroGMap D, hSym⟩⟩

/-- Canonical constant-one orbitwise zero-patch data, showing the selection
space is nonempty whenever `1^n ≠ 0^n`. -/
noncomputable def constantOneVariableZeroPatchData
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t) :
    VariableZeroPatchData (n := n) G t where
  isGMap := ht
  zeroOrbitLocalFactor := by
    intro q hZero
    exact
      { target := BoolSeq.one
        nonzero := one_ne_zero (n := n)
        fixedByRepresentativeStabilizer := by
          intro σ hσ
          simp [one_rightAct] }

theorem constantOneVariableZeroPatchData_apply
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    [NeZero n]
    (ht : IsGMap G t)
    (x : BoolSeq n) :
    variableZeroPatchNowhereZeroGMap
        (constantOneVariableZeroPatchData (n := n) (G := G) (t := t) ht) x =
      zeroPatch t x := by
  by_cases hxZero : t x = BoolSeq.zero
  · have hPatch :=
      variableZeroPatchNowhereZeroGMap_apply_of_eq_zero
        (n := n)
        (D := constantOneVariableZeroPatchData (n := n) (G := G) (t := t) ht)
        hxZero
    rcases sameGOrbit_sourceOrbitRepresentative (n := n) G x with ⟨τ, hτ⟩
    rw [sourceOrbitLabelOfFixedTarget_apply_of_witness
      (t := ((constantOneVariableZeroPatchData
        (n := n) (G := G) (t := t) ht).zeroOrbitLocalFactorAt x hxZero).toFixedTargets)
      (σ := τ) hτ.symm] at hPatch
    simpa [zeroPatch, hxZero, one_rightAct] using hPatch
  · rw [variableZeroPatchNowhereZeroGMap_apply_of_ne_zero
      (n := n)
      (D := constantOneVariableZeroPatchData (n := n) (G := G) (t := t) ht)
      hxZero]
    simp [zeroPatch, hxZero]

end PermGroupBoolean.Q2fpf
