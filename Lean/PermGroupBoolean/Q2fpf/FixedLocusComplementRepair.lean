import PermGroupBoolean.Q2fpf.FixedOrbitReplacement

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- The fixed locus of an exact-map candidate `f`. -/
def fixedLocus (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = x}

/-- Fixed-locus complement repair:
keep `f` off the fixed locus, and switch to complement on fixed points. -/
def fixedLocusComplementRepair (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x => if f x = x then x.complement else f x

@[simp] theorem mem_fixedLocus {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ fixedLocus f ↔ f x = x := Iff.rfl

@[simp] theorem fixedLocusComplementRepair_of_fixed
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : f x = x) :
    fixedLocusComplementRepair f x = x.complement := by
  simp [fixedLocusComplementRepair, hx]

@[simp] theorem fixedLocusComplementRepair_of_nonfixed
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : f x ≠ x) :
    fixedLocusComplementRepair f x = f x := by
  simp [fixedLocusComplementRepair, hx]

@[simp] theorem fixedLocusComplementRepair_of_mem_fixedLocus
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : x ∈ fixedLocus f) :
    fixedLocusComplementRepair f x = x.complement := by
  simpa [fixedLocus] using fixedLocusComplementRepair_of_fixed (f := f) (x := x) hx

@[simp] theorem fixedLocusComplementRepair_of_not_mem_fixedLocus
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} (hx : x ∉ fixedLocus f) :
    fixedLocusComplementRepair f x = f x := by
  have hfx : f x ≠ x := by
    intro hfx
    exact hx (show x ∈ fixedLocus f from hfx)
  exact fixedLocusComplementRepair_of_nonfixed (f := f) (x := x) hfx

theorem fixedLocusComplementRepair_eq_replaceFixedOrbit
    (f : BoolSeq n → BoolSeq n) :
    fixedLocusComplementRepair f = replaceFixedOrbit f (fixedLocus f) := by
  funext x
  by_cases hx : f x = x
  · simp [fixedLocusComplementRepair, replaceFixedOrbit, fixedLocus, hx]
  · simp [fixedLocusComplementRepair, replaceFixedOrbit, fixedLocus, hx]

/-- Explicitly names the genuine-complement collision branch:
outside the identity branch, `f x` itself is already `xᶜ`. -/
def GenuineComplementBranch (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) : Prop :=
  f x ≠ x ∧ f x = x.complement

theorem fixedLocusComplementRepair_eq_complement_of_genuineComplementBranch
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : GenuineComplementBranch f x) :
    fixedLocusComplementRepair f x = x.complement := by
  exact (fixedLocusComplementRepair_of_nonfixed (f := f) (x := x) hx.1).trans hx.2

/-- Precise branch classification for `repair f x = xᶜ`:
this equality comes from either the identity branch (`f x = x`) or a genuine
complement collision branch (`f x ≠ x ∧ f x = xᶜ`). -/
theorem fixedLocusComplementRepair_eq_complement_iff
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    fixedLocusComplementRepair f x = x.complement ↔
      f x = x ∨ GenuineComplementBranch f x := by
  by_cases hfix : f x = x
  · constructor
    · intro _
      exact Or.inl hfix
    · intro _
      simp [fixedLocusComplementRepair, hfix]
  · constructor
    · intro h
      right
      refine ⟨hfix, ?_⟩
      simpa [fixedLocusComplementRepair, hfix] using h
    · intro h
      rcases h with h | h
      · exact (hfix h).elim
      · exact fixedLocusComplementRepair_eq_complement_of_genuineComplementBranch h

theorem fixedLocusComplementRepair_eq_complement_cases
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (h : fixedLocusComplementRepair f x = x.complement) :
    f x = x ∨ GenuineComplementBranch f x :=
  (fixedLocusComplementRepair_eq_complement_iff (f := f) (x := x)).1 h

theorem fixedLocus_rightAct_mem_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    {x : BoolSeq n} (hx : x ∈ fixedLocus f) :
    x.rightAct σ ∈ fixedLocus f := by
  change f (x.rightAct σ) = x.rightAct σ
  calc
    f (x.rightAct σ) = (f x).rightAct σ := hGmap σ hσ x
    _ = x.rightAct σ := by simpa [fixedLocus] using congrArg (fun y => y.rightAct σ) hx

theorem fixedLocus_mem_of_rightAct_mem_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    {x : BoolSeq n} (hxσ : x.rightAct σ ∈ fixedLocus f) :
    x ∈ fixedLocus f := by
  have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
  have hInvMap := hGmap σ⁻¹ hσinv (x.rightAct σ)
  have hFixedσ : f (x.rightAct σ) = x.rightAct σ := hxσ
  have hEq :
      f ((x.rightAct σ).rightAct σ⁻¹) =
        (x.rightAct σ).rightAct σ⁻¹ := by
    calc
      f ((x.rightAct σ).rightAct σ⁻¹)
          = (f (x.rightAct σ)).rightAct σ⁻¹ := hInvMap
      _ = (x.rightAct σ).rightAct σ⁻¹ := by rw [hFixedσ]
  simpa [fixedLocus, ← BoolSeq.rightAct_mul] using hEq

theorem fixedLocus_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ fixedLocus f ↔ x.rightAct σ ∈ fixedLocus f := by
  constructor
  · exact fixedLocus_rightAct_mem_of_isGMap hGmap hσ
  · exact fixedLocus_mem_of_rightAct_mem_of_isGMap hGmap hσ

theorem fixedLocus_setwise_stable_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f) :
    ∀ σ ∈ G, ∀ x : BoolSeq n, x ∈ fixedLocus f ↔ x.rightAct σ ∈ fixedLocus f := by
  intro σ hσ x
  exact fixedLocus_rightAct_iff_of_isGMap hGmap hσ x

/-- Under `[NeZero n]`, fixed-locus complement repair is fixed-point-free
without any additional hypothesis on `f`. -/
theorem fixedLocusComplementRepair_fixedPointFree
    [NeZero n] (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (fixedLocusComplementRepair f) := by
  intro x
  by_cases hfix : f x = x
  · simpa [fixedLocusComplementRepair, hfix] using
      (complement_ne_self (n := n) x)
  · simp [fixedLocusComplementRepair, hfix]

theorem fixedLocusComplementRepair_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f) :
    IsGMap G (fixedLocusComplementRepair f) := by
  have hOinv : ∀ x ∈ fixedLocus f, ∀ σ ∈ G, x.rightAct σ ∈ fixedLocus f := by
    intro x hx σ hσ
    exact (fixedLocus_rightAct_iff_of_isGMap hGmap hσ x).1 hx
  simpa [fixedLocusComplementRepair_eq_replaceFixedOrbit] using
    (replaceFixedOrbit_G_equivariant
      (f := f) (O := fixedLocus f) hGmap hOinv)

theorem mem_Sym_of_mem_Sym_fixedLocusComplementRepair_of_mem_relationStabilizer
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσRepair : σ ∈ Sym (fixedLocusComplementRepair f))
    (hσFixed : σ ∈ relationStabilizer (fixedLocus f)) :
    σ ∈ Sym f := by
  have hσReplace : σ ∈ Sym (replaceFixedOrbit f (fixedLocus f)) := by
    simpa [fixedLocusComplementRepair_eq_replaceFixedOrbit] using hσRepair
  exact mem_Sym_of_mem_Sym_replaceFixedOrbit_of_mem_relationStabilizer
    (f := f) (O := fixedLocus f)
    (hIdOnO := by intro x hx; exact hx)
    hσReplace hσFixed

theorem mem_Sym_of_mem_Sym_fixedLocusComplementRepair_of_fixedLocus_stable_iff
    {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσRepair : σ ∈ Sym (fixedLocusComplementRepair f))
    (hStable : ∀ x : BoolSeq n, x ∈ fixedLocus f ↔ x.rightAct σ ∈ fixedLocus f) :
    σ ∈ Sym f := by
  exact mem_Sym_of_mem_Sym_fixedLocusComplementRepair_of_mem_relationStabilizer
    hσRepair hStable

theorem symm_fixedLocusComplementRepair_inf_relationStabilizer_le_symm
    (f : BoolSeq n → BoolSeq n) :
    Sym (fixedLocusComplementRepair f) ⊓ relationStabilizer (fixedLocus f) ≤ Sym f := by
  intro σ hσ
  exact mem_Sym_of_mem_Sym_fixedLocusComplementRepair_of_mem_relationStabilizer
    (f := f) hσ.1 hσ.2

/-- Fixed-locus seal: every symmetry of the repaired map must stabilize the
original fixed locus setwise. -/
def FixedLocusSeal (f : BoolSeq n → BoolSeq n) : Prop :=
  Sym (fixedLocusComplementRepair f) ≤ relationStabilizer (fixedLocus f)

theorem Sym_fixedLocusComplementRepair_eq_of_symm_eq_of_isGMap_of_seal
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hGmap : IsGMap G f)
    (hSeal : FixedLocusSeal f) :
    Sym (fixedLocusComplementRepair f) = G := by
  apply le_antisymm
  · intro σ hσ
    have hσf : σ ∈ Sym f :=
      mem_Sym_of_mem_Sym_fixedLocusComplementRepair_of_mem_relationStabilizer
        (f := f) hσ (hSeal hσ)
    simpa [hSymf] using hσf
  · exact IsGMap.le_Sym (fixedLocusComplementRepair_isGMap (f := f) hGmap)

theorem Sym_fixedLocusComplementRepair_eq_of_symm_eq_of_seal
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hSeal : FixedLocusSeal f) :
    Sym (fixedLocusComplementRepair f) = G := by
  have hGmap : IsGMap G f := by
    intro σ hσ x
    have hσf : σ ∈ Sym f := by simpa [hSymf] using hσ
    exact hσf x
  exact Sym_fixedLocusComplementRepair_eq_of_symm_eq_of_isGMap_of_seal hSymf hGmap hSeal

theorem FPFRepresentable_of_symm_eq_of_fixedLocusSeal
    [NeZero n]
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hSymf : Sym f = G)
    (hSeal : FixedLocusSeal f) :
    FPFRepresentable G := by
  refine ⟨fixedLocusComplementRepair f, ?_, fixedLocusComplementRepair_fixedPointFree (n := n) f⟩
  exact Sym_fixedLocusComplementRepair_eq_of_symm_eq_of_seal hSymf hSeal

end PermGroupBoolean.Q2fpf
