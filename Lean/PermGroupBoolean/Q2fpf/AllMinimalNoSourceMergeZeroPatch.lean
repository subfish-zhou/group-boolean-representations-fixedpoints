import PermGroupBoolean.Q2fpf.CommonPunctureTransform
import PermGroupBoolean.Q2fpf.MapClosureOvergroupPunctureLoss
import PermGroupBoolean.Q2fpf.MinimalOvergroupEventCover
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Replace every zero row of `t` by `1^n`, leaving nonzero rows unchanged. -/
def zeroPatch
    (t : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun A => if t A = BoolSeq.zero then BoolSeq.one else t A

@[simp] theorem zeroPatch_apply
    (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    zeroPatch t A = if t A = BoolSeq.zero then BoolSeq.one else t A :=
  rfl

/-- The common-puncture zero patch attached to `f`. -/
def commonPunctureZeroPatch
    (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  zeroPatch (commonPunctureTransform f)

@[simp] theorem commonPunctureZeroPatch_apply
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    commonPunctureZeroPatch f A =
      if commonPunctureTransform f A = BoolSeq.zero then
        BoolSeq.one
      else
        commonPunctureTransform f A :=
  rfl

theorem zeroPatch_ne_zero
    (t : BoolSeq n → BoolSeq n)
    [NeZero n] :
    ∀ A, zeroPatch t A ≠ BoolSeq.zero := by
  intro A
  by_cases hA : t A = BoolSeq.zero
  · simp [zeroPatch, hA, one_ne_zero]
  · simp [zeroPatch, hA]

theorem commonPunctureZeroPatch_ne_zero
    (f : BoolSeq n → BoolSeq n)
    [NeZero n] :
    ∀ A, commonPunctureZeroPatch f A ≠ BoolSeq.zero :=
  zeroPatch_ne_zero (commonPunctureTransform f)

theorem zeroPatch_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (ht : IsGMap G t) :
    IsGMap G (zeroPatch t) := by
  intro σ hσ A
  by_cases hA : t A = BoolSeq.zero
  · have hAσ : t (A.rightAct σ) = BoolSeq.zero := by
      simpa [hA, zero_rightAct] using ht σ hσ A
    simp [zeroPatch, hA, hAσ, one_rightAct]
  · have hRaw : t (A.rightAct σ) = (t A).rightAct σ := ht σ hσ A
    have hAσRaw : (t A).rightAct σ ≠ BoolSeq.zero := by
      intro hZero
      exact hA ((rightAct_eq_zero_iff (t A) σ).1 hZero)
    simp [zeroPatch, hA, hAσRaw, hRaw]

theorem commonPunctureZeroPatch_isGMap_of_symm_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G) :
    IsGMap G (commonPunctureZeroPatch f) := by
  apply zeroPatch_isGMap
  exact (isGMap_commonPunctureTransform_iff G f).2 (isGMap_of_Sym_eq hSymf)

/-- Recovery is only local to an overgroup with no source-orbit merge:
the zero/nonzero status of `t` propagates along each `H`-move because that move
stays inside a single `G`-orbit, where `t` is already `G`-equivariant.  This
does **not** assert any global containment such as `Sym (zeroPatch t) ≤ Sym t`. -/
theorem isGMap_of_zeroPatch_isGMap_of_noSourceOrbitMerge
    {G H : Subgroup (Equiv.Perm (Fin n))}
    (_hGH : G ≤ H)
    {t : BoolSeq n → BoolSeq n}
    (hNoMerge : ¬ SourceOrbitMerge G H)
    (htG : IsGMap G t)
    (hqH : IsGMap H (zeroPatch t)) :
    IsGMap H t := by
  intro σ hσH x
  obtain ⟨τ, hτ⟩ :=
    sameGOrbit_rightAct_of_not_sourceOrbitMerge
      (n := n) hNoMerge hσH x
  have htOrbit : t (x.rightAct σ) = (t x).rightAct (τ : Equiv.Perm (Fin n)) := by
    calc
      t (x.rightAct σ) = t (x.rightAct (τ : Equiv.Perm (Fin n))) := by
        rw [hτ.symm]
      _ = (t x).rightAct (τ : Equiv.Perm (Fin n)) := htG _ τ.property x
  by_cases htx0 : t x = BoolSeq.zero
  · have htxσ0 : t (x.rightAct σ) = BoolSeq.zero := by
      simpa [htx0, zero_rightAct] using htOrbit
    calc
      t (x.rightAct σ) = BoolSeq.zero := htxσ0
      _ = (t x).rightAct σ := by
        simp [htx0, zero_rightAct]
  · have htxσ0 : t (x.rightAct σ) ≠ BoolSeq.zero := by
      intro hZero
      rw [htOrbit] at hZero
      exact htx0 ((rightAct_eq_zero_iff (t x) (τ : Equiv.Perm (Fin n))).1 hZero)
    simpa [zeroPatch, htx0, htxσ0] using hqH σ hσH x

/-- If every minimal proper overgroup of `G` fails to recover new source
orbit identifications, then zero-patching preserves exact symmetry. -/
theorem Sym_zeroPatch_eq_of_forall_minimalProperOvergroup_noSourceOrbitMerge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {t : BoolSeq n → BoolSeq n}
    (hSymt : Sym t = G)
    (hNoMerge :
      ∀ H, IsMinimalProperOvergroup G H → ¬ SourceOrbitMerge G H) :
    Sym (zeroPatch t) = G := by
  have htG : IsGMap G t := isGMap_of_Sym_eq hSymt
  have hqG : IsGMap G (zeroPatch t) := zeroPatch_isGMap htG
  apply le_antisymm
  · by_contra hNotLe
    have hGLt : G < Sym (zeroPatch t) := by
      apply lt_of_le_of_ne (IsGMap.le_Sym hqG)
      intro hEq
      exact hNotLe (by simp [hEq])
    obtain ⟨H, hHmin, hHSym⟩ :=
      exists_minimalProperOvergroup_le_of_lt
        (n := n) (G := G) (K := Sym (zeroPatch t)) hGLt
    have hqH : IsGMap H (zeroPatch t) := isGMap_of_le_Sym hHSym
    have htH : IsGMap H t :=
      isGMap_of_zeroPatch_isGMap_of_noSourceOrbitMerge
        (n := n) hHmin.1.le (hNoMerge H hHmin) htG hqH
    have hHleG : H ≤ G := by
      have hHleSymt : H ≤ Sym t := IsGMap.le_Sym htH
      simpa [hSymt] using hHleSymt
    exact hHmin.1.not_ge hHleG
  · exact IsGMap.le_Sym hqG

/-- Specialization of the exactness criterion to the common puncture attached to
an exact representability witness. -/
theorem Sym_commonPunctureZeroPatch_eq_of_forall_minimalProperOvergroup_noSourceOrbitMerge
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hNoMerge :
      ∀ H, IsMinimalProperOvergroup G H → ¬ SourceOrbitMerge G H) :
    Sym (commonPunctureZeroPatch f) = G := by
  apply Sym_zeroPatch_eq_of_forall_minimalProperOvergroup_noSourceOrbitMerge
  · simpa [commonPunctureZeroPatch] using
      (Sym_commonPunctureTransform f).trans hSymf
  · exact hNoMerge

/-- The patched common puncture as a bundled nowhere-zero `G`-map. -/
def commonPunctureZeroPatchNowhereZeroGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BoolSeq n → BoolSeq n)
    [NeZero n]
    (hSymf : Sym f = G) :
    NowhereZeroGMap G where
  toFun := commonPunctureZeroPatch f
  isGMap := commonPunctureZeroPatch_isGMap_of_symm_eq hSymf
  nowhereZero := commonPunctureZeroPatch_ne_zero f

/-- Direct endpoint: an exact representability witness becomes fixed-point-free
after the common-puncture zero patch, provided every minimal proper overgroup
avoids source-orbit merges. -/
theorem fpfRepresentable_of_representable_of_forall_minimalProperOvergroup_noSourceOrbitMerge
    {G : Subgroup (Equiv.Perm (Fin n))}
    [NeZero n]
    (hRep : Representable G)
    (hNoMerge :
      ∀ H, IsMinimalProperOvergroup G H → ¬ SourceOrbitMerge G H) :
    FPFRepresentable G := by
  rcases hRep with ⟨f, hSymf⟩
  refine (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2 ?_
  refine ⟨commonPunctureZeroPatchNowhereZeroGMap (G := G) f hSymf, ?_⟩
  exact
    Sym_commonPunctureZeroPatch_eq_of_forall_minimalProperOvergroup_noSourceOrbitMerge
      hSymf hNoMerge

end PermGroupBoolean.Q2fpf
