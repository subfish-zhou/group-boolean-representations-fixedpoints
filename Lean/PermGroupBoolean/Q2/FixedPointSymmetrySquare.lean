/-
Copyright (c) 2026 Ziyu Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Zhou
-/
import PermGroupBoolean.Q2.TailFSurgerySpliceCore
import PermGroupBoolean.Q2fpf.Q2fpfMain
import PermGroupBoolean.Q2nono.DanusQ2NonoConditional

/-!
# The fixed-point/symmetry realization square

This file refines the coarse fixed-point trichotomy into the two independent
incidences of a fixed point inside or outside `fullyFixed (Sym f)`.  It also
constructs a rooted-tail insertion on the fully-fixed locus and combines it with
the Q2fpf and Q2nono existence theorems to realize all four incidence patterns.
-/

open PermGroupBoolean

namespace BooleanQ2

open BoolSeq

variable {n : Nat}

/-! ## Semantic fixed-point classes -/

/-- A function has a fixed point, and every fixed point breaks at least one
exact symmetry of the function. -/
def AllFixedPointsBreakSymmetry (f : BoolSeq n → BoolSeq n) : Prop :=
  (∃ x, f x = x) ∧
    ∀ x, f x = x → x ∉ fullyFixed (Sym f)

/-- A fixed point preserving every exact symmetry of the function exists. -/
def HasSymmetryPreservingFixedPoint (f : BoolSeq n → BoolSeq n) : Prop :=
  ∃ x, f x = x ∧ x ∈ fullyFixed (Sym f)

/-- A fixed point breaking at least one exact symmetry of the function exists. -/
def HasSymmetryBreakingFixedPoint (f : BoolSeq n → BoolSeq n) : Prop :=
  ∃ x, f x = x ∧ x ∉ fullyFixed (Sym f)

/-- The old `NoNoType` name is exactly the symmetry-breaking fixed-point class. -/
theorem noNoType_iff_allFixedPointsBreakSymmetry
    {f : BoolSeq n → BoolSeq n} :
    NoNoType f ↔ AllFixedPointsBreakSymmetry f := by
  simpa [AllFixedPointsBreakSymmetry] using
    (NoNoType_iff_fix_disjoint_fullyFixed (f := f) (G := Sym f) rfl)

/-- The old `ThirdType` name is exactly the existence of a
symmetry-preserving fixed point. -/
theorem thirdType_iff_hasSymmetryPreservingFixedPoint
    {f : BoolSeq n → BoolSeq n} :
    ThirdType f ↔ HasSymmetryPreservingFixedPoint f := by
  simpa [HasSymmetryPreservingFixedPoint] using
    (thirdType_iff_exists_fullyFixed_fixed (f := f))

/-- The fixed points preserving all exact symmetries. -/
def insideFixedPoints (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  fixSet f ∩ fullyFixed (Sym f)

/-- The fixed points breaking at least one exact symmetry. -/
def outsideFixedPoints (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  fixSet f \ fullyFixed (Sym f)

theorem insideFixedPoints_nonempty_iff
    {f : BoolSeq n → BoolSeq n} :
    (insideFixedPoints f).Nonempty ↔ HasSymmetryPreservingFixedPoint f := by
  constructor
  · rintro ⟨x, hxFix, hxFullyFixed⟩
    exact ⟨x, hxFix, hxFullyFixed⟩
  · rintro ⟨x, hxFix, hxFullyFixed⟩
    exact ⟨x, hxFix, hxFullyFixed⟩

theorem outsideFixedPoints_nonempty_iff
    {f : BoolSeq n → BoolSeq n} :
    (outsideFixedPoints f).Nonempty ↔ HasSymmetryBreakingFixedPoint f := by
  constructor
  · rintro ⟨x, hxFix, hxNotFullyFixed⟩
    exact ⟨x, hxFix, hxNotFullyFixed⟩
  · rintro ⟨x, hxFix, hxNotFullyFixed⟩
    exact ⟨x, hxFix, hxNotFullyFixed⟩

/-- The coarse fixed-point/symmetry classification is an exact trichotomy. -/
theorem fixedPointSymmetry_exact_trichotomy
    (f : BoolSeq n → BoolSeq n) :
    (FixedPointFree f ∨ AllFixedPointsBreakSymmetry f ∨
        HasSymmetryPreservingFixedPoint f) ∧
      ¬ (FixedPointFree f ∧ AllFixedPointsBreakSymmetry f) ∧
      ¬ (FixedPointFree f ∧ HasSymmetryPreservingFixedPoint f) ∧
      ¬ (AllFixedPointsBreakSymmetry f ∧
        HasSymmetryPreservingFixedPoint f) := by
  classical
  have hExhaustive :
      FixedPointFree f ∨ AllFixedPointsBreakSymmetry f ∨
        HasSymmetryPreservingFixedPoint f := by
    by_cases hFPF : FixedPointFree f
    · exact Or.inl hFPF
    · have hHasFix : ∃ x, f x = x := by
        unfold FixedPointFree at hFPF
        push_neg at hFPF
        exact hFPF
      by_cases hInside : HasSymmetryPreservingFixedPoint f
      · exact Or.inr (Or.inr hInside)
      · exact Or.inr (Or.inl ⟨hHasFix, fun x hx hFullyFixed =>
          hInside ⟨x, hx, hFullyFixed⟩⟩)
  refine ⟨hExhaustive, ?_, ?_, ?_⟩
  · rintro ⟨hFPF, ⟨⟨x, hx⟩, _⟩⟩
    exact hFPF x hx
  · rintro ⟨hFPF, ⟨x, hx, _⟩⟩
    exact hFPF x hx
  · rintro ⟨⟨_, hOutside⟩, ⟨x, hx, hxFullyFixed⟩⟩
    exact hOutside x hx hxFullyFixed

/-- The two independent incidences give exactly four exhaustive patterns. -/
theorem fixedPointSymmetry_four_patterns
    (f : BoolSeq n → BoolSeq n) :
    (¬ (insideFixedPoints f).Nonempty ∧
        ¬ (outsideFixedPoints f).Nonempty) ∨
    (¬ (insideFixedPoints f).Nonempty ∧
        (outsideFixedPoints f).Nonempty) ∨
    ((insideFixedPoints f).Nonempty ∧
        ¬ (outsideFixedPoints f).Nonempty) ∨
    ((insideFixedPoints f).Nonempty ∧
        (outsideFixedPoints f).Nonempty) := by
  classical
  by_cases hInside : (insideFixedPoints f).Nonempty
  · by_cases hOutside : (outsideFixedPoints f).Nonempty
    · exact Or.inr (Or.inr (Or.inr ⟨hInside, hOutside⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hInside, hOutside⟩))
  · by_cases hOutside : (outsideFixedPoints f).Nonempty
    · exact Or.inr (Or.inl ⟨hInside, hOutside⟩)
    · exact Or.inl ⟨hInside, hOutside⟩

theorem fixedPointFree_iff_no_fixedPoint_incidence
    {f : BoolSeq n → BoolSeq n} :
    FixedPointFree f ↔
      ¬ (insideFixedPoints f).Nonempty ∧
      ¬ (outsideFixedPoints f).Nonempty := by
  classical
  constructor
  · intro hFPF
    constructor
    · rintro ⟨x, hxFix, _⟩
      exact hFPF x hxFix
    · rintro ⟨x, hxFix, _⟩
      exact hFPF x hxFix
  · rintro ⟨hNoInside, hNoOutside⟩ x hxFix
    by_cases hxFullyFixed : x ∈ fullyFixed (Sym f)
    · exact hNoInside ⟨x, hxFix, hxFullyFixed⟩
    · exact hNoOutside ⟨x, hxFix, hxFullyFixed⟩

theorem allFixedPointsBreakSymmetry_iff_outside_only
    {f : BoolSeq n → BoolSeq n} :
    AllFixedPointsBreakSymmetry f ↔
      ¬ (insideFixedPoints f).Nonempty ∧
      (outsideFixedPoints f).Nonempty := by
  constructor
  · rintro ⟨⟨x, hxFix⟩, hOutside⟩
    constructor
    · rintro ⟨y, hyFix, hyFullyFixed⟩
      exact hOutside y hyFix hyFullyFixed
    · exact ⟨x, hxFix, hOutside x hxFix⟩
  · rintro ⟨hNoInside, ⟨x, hxFix, hxOutside⟩⟩
    refine ⟨⟨x, hxFix⟩, ?_⟩
    intro y hyFix hyFullyFixed
    exact hNoInside ⟨y, hyFix, hyFullyFixed⟩

/-! ## What local surgery can and cannot change -/

/-- Exact representatives agreeing off `fullyFixed G` have the same outside
fixed-point set. -/
theorem outsideFixedPoints_eq_of_eq_on_compl_fullyFixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f f₀ : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hSym₀ : Sym f₀ = G)
    (hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x) :
    outsideFixedPoints f = outsideFixedPoints f₀ := by
  rw [outsideFixedPoints, outsideFixedPoints, hSym, hSym₀]
  ext x
  simp only [Set.mem_diff, fixSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxFix, hxOutside⟩
    exact ⟨by rw [← hOutside x hxOutside]; exact hxFix, hxOutside⟩
  · rintro ⟨hxFix, hxOutside⟩
    exact ⟨by rw [hOutside x hxOutside]; exact hxFix, hxOutside⟩

theorem hasSymmetryBreakingFixedPoint_iff_of_local_surgery
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f f₀ : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hSym₀ : Sym f₀ = G)
    (hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x) :
    HasSymmetryBreakingFixedPoint f ↔
      HasSymmetryBreakingFixedPoint f₀ := by
  rw [← outsideFixedPoints_nonempty_iff,
    ← outsideFixedPoints_nonempty_iff,
    outsideFixedPoints_eq_of_eq_on_compl_fullyFixed hSym hSym₀ hOutside]

theorem allFixedPointsBreakSymmetry_has_breaking_fixedPoint
    {f : BoolSeq n → BoolSeq n}
    (h : AllFixedPointsBreakSymmetry f) :
    HasSymmetryBreakingFixedPoint f := by
  obtain ⟨⟨x, hxFix⟩, hOutside⟩ := h
  exact ⟨x, hxFix, hOutside x hxFix⟩

/-- A local surgery on `fullyFixed G` cannot turn an FPF representative into a
symmetry-breaking fixed-point representative. -/
theorem local_surgery_cannot_create_breaking_type_from_fpf
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f f₀ : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hSym₀ : Sym f₀ = G)
    (hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x)
    (hFPF₀ : FixedPointFree f₀) :
    ¬ AllFixedPointsBreakSymmetry f := by
  intro hBreak
  have hOutsideF :=
    allFixedPointsBreakSymmetry_has_breaking_fixedPoint hBreak
  have hOutsideF₀ :=
    (hasSymmetryBreakingFixedPoint_iff_of_local_surgery
      hSym hSym₀ hOutside).mp hOutsideF
  obtain ⟨x, hxFix, _⟩ := hOutsideF₀
  exact hFPF₀ x hxFix

/-- A local surgery on `fullyFixed G` cannot remove the outside fixed point of
a symmetry-breaking representative. -/
theorem local_surgery_cannot_remove_breaking_type_to_fpf
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f f₀ : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hSym₀ : Sym f₀ = G)
    (hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x)
    (hBreak₀ : AllFixedPointsBreakSymmetry f₀) :
    ¬ FixedPointFree f := by
  intro hFPF
  have hOutsideF₀ :=
    allFixedPointsBreakSymmetry_has_breaking_fixedPoint hBreak₀
  have hOutsideF :=
    (hasSymmetryBreakingFixedPoint_iff_of_local_surgery
      hSym hSym₀ hOutside).mpr hOutsideF₀
  obtain ⟨x, hxFix, _⟩ := hOutsideF
  exact hFPF x hxFix

/-- Once a local surgery removes every inside fixed point, its coarse outcome is
completely determined by the original outside fixed-point incidence. -/
theorem local_surgery_no_inside_outcome_iff
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f f₀ : BoolSeq n → BoolSeq n}
    (hSym : Sym f = G) (hSym₀ : Sym f₀ = G)
    (hOutside : ∀ x, x ∉ fullyFixed G → f x = f₀ x)
    (hNoInside : ¬ HasSymmetryPreservingFixedPoint f) :
    (FixedPointFree f ↔
        ¬ HasSymmetryBreakingFixedPoint f₀) ∧
    (AllFixedPointsBreakSymmetry f ↔
        HasSymmetryBreakingFixedPoint f₀) := by
  have hBreaking :=
    hasSymmetryBreakingFixedPoint_iff_of_local_surgery
      hSym hSym₀ hOutside
  constructor
  · constructor
    · intro hFPF hBreaking₀
      obtain ⟨x, hxFix, _⟩ := hBreaking.mpr hBreaking₀
      exact hFPF x hxFix
    · intro hNoBreaking₀ x hxFix
      by_cases hxFullyFixed : x ∈ fullyFixed (Sym f)
      · exact hNoInside ⟨x, hxFix, hxFullyFixed⟩
      · exact hNoBreaking₀ (hBreaking.mp ⟨x, hxFix, hxFullyFixed⟩)
  · constructor
    · intro hAll
      exact hBreaking.mp
        (allFixedPointsBreakSymmetry_has_breaking_fixedPoint hAll)
    · rintro hBreaking₀
      obtain ⟨x, hxFix, hxOutside⟩ := hBreaking.mpr hBreaking₀
      refine ⟨⟨x, hxFix⟩, ?_⟩
      intro y hyFix hyFullyFixed
      exact hNoInside ⟨y, hyFix, hyFullyFixed⟩

/-! ## Rooted-tail insertion -/

namespace TailFSurgery

/-- The rooted chain on `Fin m`: `0` is fixed and every positive index maps to
its predecessor. -/
def rootedTailFin {m : Nat} (hm : 2 ≤ m) : Fin m → Fin m := fun i =>
  if hi : i.val = 0 then ⟨0, by omega⟩
  else ⟨i.val - 1, by omega⟩

@[simp] theorem rootedTailFin_zero {m : Nat} (hm : 2 ≤ m) :
    rootedTailFin hm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  unfold rootedTailFin
  simp

theorem rootedTailFin_pos {m : Nat} (hm : 2 ≤ m) (i : Fin m)
    (hi : i.val ≠ 0) :
    rootedTailFin hm i = ⟨i.val - 1, by omega⟩ := by
  unfold rootedTailFin
  simp [hi]

theorem rootedTailFin_fixed_iff {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    rootedTailFin hm i = i ↔ i.val = 0 := by
  constructor
  · intro hFix
    by_contra hi
    rw [rootedTailFin_pos hm i hi] at hFix
    have hVal := congrArg Fin.val hFix
    simp only [Fin.val_mk] at hVal
    omega
  · intro hi
    apply Fin.ext
    simp [rootedTailFin, hi]

/-- Starting at the top index, the rooted chain walks down one index per step. -/
theorem rootedTailFin_iter_tail {m : Nat} (hm : 2 ≤ m) :
    ∀ k : Nat, k ≤ m - 1 →
      (rootedTailFin hm)^[k] ⟨m - 1, by omega⟩ =
        ⟨m - 1 - k, by omega⟩ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ m - 1 := by omega
      rw [Function.iterate_succ', Function.comp_apply, ih hk']
      have hPos :
          (⟨m - 1 - k, by omega⟩ : Fin m).val ≠ 0 := by
        simp only [Fin.val_mk]
        omega
      rw [rootedTailFin_pos hm _ hPos]
      apply Fin.ext
      simp
      omega

/-- The forward orbit of the top index covers the whole rooted chain. -/
theorem rootedTailFin_orbit_covers {m : Nat} (hm : 2 ≤ m) :
    ∀ v : Fin m, ∃ k : Nat,
      (rootedTailFin hm)^[k] ⟨m - 1, by omega⟩ = v := by
  intro v
  refine ⟨m - 1 - v.val, ?_⟩
  have hk : m - 1 - v.val ≤ m - 1 := by omega
  rw [rootedTailFin_iter_tail hm _ hk]
  apply Fin.ext
  simp
  omega

/-- Transport a rooted finite chain to a finset and extend it by the identity
outside that finset. -/
noncomputable def buildRootedTailH {m : Nat} (hm : 2 ≤ m)
    (F : Finset (BoolSeq n)) (φ : Fin m ≃ F) :
    BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if hx : x ∈ F then
      (φ (rootedTailFin hm (φ.symm ⟨x, hx⟩))).val
    else x

theorem buildRootedTailH_mem {m : Nat} (hm : 2 ≤ m)
    (F : Finset (BoolSeq n)) (φ : Fin m ≃ F)
    (x : BoolSeq n) (hx : x ∈ F) :
    buildRootedTailH hm F φ x =
      (φ (rootedTailFin hm (φ.symm ⟨x, hx⟩))).val := by
  classical
  unfold buildRootedTailH
  simp [hx]

/-- Orbit coverage from the all-zero row implies the rigidity required by the
exact-symmetry splice core: every coordinate permutation fixes the start, hence
inductively fixes the whole orbit. -/
theorem orbit_from_zero_rigid
    {G : Subgroup (Equiv.Perm (Fin n))}
    {h : BoolSeq n → BoolSeq n}
    (hh_maps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G)
    (hh_orbit : ∀ y ∈ fullyFixed G,
      ∃ k : Nat, h^[k] (fun _ => false : BoolSeq n) = y) :
    ∀ τ : Equiv.Perm (Fin n),
      (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
      (∀ x ∈ fullyFixed G,
        h (x.rightAct τ) = (h x).rightAct τ) →
      (∀ x ∈ fullyFixed G, x.rightAct τ = x) := by
  intro τ _hSetwise hComm
  have hIterMem : ∀ k : Nat,
      h^[k] (fun _ => false : BoolSeq n) ∈ fullyFixed G := by
    intro k
    induction k with
    | zero =>
        simpa only [Function.iterate_zero, id_eq] using
          (zero_mem_fullyFixed (G := G))
    | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact hh_maps _ ih
  have hIterFixed : ∀ k : Nat,
      (h^[k] (fun _ => false : BoolSeq n)).rightAct τ =
        h^[k] (fun _ => false : BoolSeq n) := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq]
        funext _
        rfl
    | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        calc
          (h (h^[k] (fun _ => false : BoolSeq n))).rightAct τ =
              h ((h^[k] (fun _ => false : BoolSeq n)).rightAct τ) :=
            (hComm _ (hIterMem k)).symm
          _ = h (h^[k] (fun _ => false : BoolSeq n)) := by rw [ih]
  intro y hy
  obtain ⟨k, hk⟩ := hh_orbit y hy
  rw [← hk]
  exact hIterFixed k

/-- On every nonempty Boolean fully-fixed locus, there is a rooted tail whose
orbit starts at the all-zero row, covers the locus, and has exactly one fixed
point there. -/
theorem exists_rooted_tail_h
    (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n] :
    ∃ (h : BoolSeq n → BoolSeq n) (r : BoolSeq n),
      r ∈ fullyFixed G ∧
      (∀ x ∈ fullyFixed G, h x ∈ fullyFixed G) ∧
      (∀ y ∈ fullyFixed G,
        ∃ k : Nat, h^[k] (fun _ => false : BoolSeq n) = y) ∧
      (∀ τ : Equiv.Perm (Fin n),
        (∀ x ∈ fullyFixed G, x.rightAct τ ∈ fullyFixed G) →
        (∀ x ∈ fullyFixed G,
          h (x.rightAct τ) = (h x).rightAct τ) →
        (∀ x ∈ fullyFixed G, x.rightAct τ = x)) ∧
      h r = r ∧
      (∀ x ∈ fullyFixed G, h x = x → x = r) := by
  classical
  let F := fullyFixedFinset G
  let m := F.card
  have hm : 2 ≤ m := fullyFixedFinset_card_ge_2 G
  have hZero : (fun _ => false : BoolSeq n) ∈ F :=
    zero_in_fullyFixedFinset G
  set φ₀ : Fin m ≃ F := F.equivFin.symm with hφ₀
  set zeroIndex : Fin m := φ₀.symm ⟨(fun _ => false), hZero⟩ with hZeroIndex
  set swapTop : Equiv.Perm (Fin m) :=
    Equiv.swap zeroIndex ⟨m - 1, by omega⟩ with hSwapTop
  set φ : Fin m ≃ F := swapTop.trans φ₀ with hφDef
  set h : BoolSeq n → BoolSeq n := buildRootedTailH hm F φ with hhDef
  set r : BoolSeq n := (φ ⟨0, by omega⟩).val with hrDef
  have hφTop :
      φ ⟨m - 1, by omega⟩ = ⟨(fun _ => false), hZero⟩ := by
    rw [hφDef, Equiv.trans_apply, hSwapTop, Equiv.swap_apply_right,
      hZeroIndex, Equiv.apply_symm_apply]
  have hφ : ∀ i : Fin m,
      h ((φ i).val) = (φ (rootedTailFin hm i)).val := by
    intro i
    have hi : (φ i).val ∈ F := (φ i).property
    have hInv : φ.symm (⟨(φ i).val, hi⟩ : F) = i := by
      have hSubtype : (⟨(φ i).val, hi⟩ : F) = φ i := Subtype.ext rfl
      rw [hSubtype, Equiv.symm_apply_apply]
    rw [hhDef, buildRootedTailH_mem hm F φ _ hi, hInv]
  have hMaps : ∀ x ∈ fullyFixed G, h x ∈ fullyFixed G := by
    intro x hx
    have hxF : x ∈ F := (mem_fullyFixedFinset_iff G x).mpr hx
    rw [hhDef, buildRootedTailH_mem hm F φ x hxF]
    exact (mem_fullyFixedFinset_iff G _).mp
      (φ (rootedTailFin hm (φ.symm ⟨x, hxF⟩))).property
  have hIter : ∀ k : Nat,
      h^[k] (fun _ => false : BoolSeq n) =
        (φ ((rootedTailFin hm)^[k] ⟨m - 1, by omega⟩)).val := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq]
        rw [hφTop]
    | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply, ih,
          hφ ((rootedTailFin hm)^[k] ⟨m - 1, by omega⟩)]
        rw [Function.iterate_succ', Function.comp_apply]
  have hOrbit : ∀ y ∈ fullyFixed G,
      ∃ k : Nat, h^[k] (fun _ => false : BoolSeq n) = y := by
    intro y hy
    have hyF : y ∈ F := (mem_fullyFixedFinset_iff G y).mpr hy
    obtain ⟨k, hk⟩ :=
      rootedTailFin_orbit_covers hm (φ.symm ⟨y, hyF⟩)
    refine ⟨k, ?_⟩
    rw [hIter k, hk, Equiv.apply_symm_apply]
  have hrF : r ∈ fullyFixed G := by
    rw [hrDef]
    exact (mem_fullyFixedFinset_iff G _).mp (φ ⟨0, by omega⟩).property
  have hrFix : h r = r := by
    rw [hrDef, hφ, rootedTailFin_zero]
  have hUnique : ∀ x ∈ fullyFixed G, h x = x → x = r := by
    intro x hx hxFix
    have hxF : x ∈ F := (mem_fullyFixedFinset_iff G x).mpr hx
    let i : Fin m := φ.symm ⟨x, hxF⟩
    have hφi : φ i = ⟨x, hxF⟩ := Equiv.apply_symm_apply φ ⟨x, hxF⟩
    have hFiniteFix : rootedTailFin hm i = i := by
      apply φ.injective
      apply Subtype.ext
      rw [← hφ i, hφi]
      exact hxFix
    have hiZero : i.val = 0 :=
      (rootedTailFin_fixed_iff hm i).mp hFiniteFix
    have hi : i = ⟨0, by omega⟩ := Fin.ext hiZero
    have hRoot : φ i = φ ⟨0, by omega⟩ := by rw [hi]
    rw [hφi] at hRoot
    exact congrArg Subtype.val hRoot
  exact ⟨h, r, hrF, hMaps, hOrbit,
    orbit_from_zero_rigid hMaps hOrbit, hrFix, hUnique⟩

/-- Strong rooted-tail insertion: a local exact-symmetry replacement with a
unique fixed point on `fullyFixed G`. -/
theorem exists_relative_rooted_tail_normal_form
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (f₀ : BoolSeq n → BoolSeq n) (hSym₀ : Sym f₀ = G) :
    ∃ (f : BoolSeq n → BoolSeq n) (r : BoolSeq n),
      Sym f = G ∧
      (∀ x, x ∉ fullyFixed G → f x = f₀ x) ∧
      r ∈ fullyFixed G ∧
      f r = r ∧
      (∀ x ∈ fullyFixed G, f x = x → x = r) := by
  obtain ⟨h, r, hrF, hMaps, hOrbit, hRigid, hrFix, hUnique⟩ :=
    exists_rooted_tail_h G
  obtain ⟨f, hSym, hOutside, hOnF⟩ :=
    exists_relative_splice_of_aux f₀ hSym₀ hMaps hRigid hOrbit
  refine ⟨f, r, hSym, hOutside, hrF, ?_, ?_⟩
  · rw [hOnF r hrF]
    exact hrFix
  · intro x hx hxFix
    apply hUnique x hx
    rw [← hOnF x hx]
    exact hxFix

/-- Every exact representative admits a local replacement with the same exact
symmetry and a symmetry-preserving fixed point. -/
theorem exists_relative_symmetry_preserving_normal_form
    {G : Subgroup (Equiv.Perm (Fin n))}
    [Fintype G] [DecidableEq (Equiv.Perm (Fin n))] [NeZero n]
    (f₀ : BoolSeq n → BoolSeq n) (hSym₀ : Sym f₀ = G) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (∀ x, x ∉ fullyFixed G → f x = f₀ x) ∧
      HasSymmetryPreservingFixedPoint f := by
  obtain ⟨f, r, hSym, hOutside, hrF, hrFix, _hUnique⟩ :=
    exists_relative_rooted_tail_normal_form f₀ hSym₀
  refine ⟨f, hSym, hOutside, r, hrFix, ?_⟩
  rw [hSym]
  exact hrF

/-- Quantifier-normalized rooted-tail insertion relative to a chosen function. -/
theorem exists_relative_symmetry_preserving_normal_form_for
    [NeZero n] (f₀ : BoolSeq n → BoolSeq n) :
    ∃ f : BoolSeq n → BoolSeq n,
      Sym f = Sym f₀ ∧
      (∀ x, x ∉ fullyFixed (Sym f₀) → f x = f₀ x) ∧
      HasSymmetryPreservingFixedPoint f := by
  classical
  letI : Fintype (Sym f₀) := Fintype.ofFinite (Sym f₀)
  exact exists_relative_symmetry_preserving_normal_form f₀ rfl

end TailFSurgery

/-! ## Exact breaking and mixed realizations -/

/-- Every nontrivial Boolean-representable group has an exact
symmetry-breaking fixed-point representative (pattern `01`) and, after rooted-tail
insertion, an exact mixed symmetry-preserving representative (pattern `11`).  This
theorem is independent of the QCert recoverability hypothesis used by the `00`
branch. -/
theorem fixedPointSymmetry_breaking_and_mixed_realizations_of_literatureInputs
    (HB : DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (dvs : DanusTransitive.DallaVoltaSiemonsInput)
    (G : Subgroup (Equiv.Perm (Fin n))) [NeZero n]
    (hG : G ≠ ⊥) (hRep : Representable G) :
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      ¬ (insideFixedPoints f).Nonempty ∧
      (outsideFixedPoints f).Nonempty) ∧
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (insideFixedPoints f).Nonempty ∧
      (outsideFixedPoints f).Nonempty) := by
  classical
  obtain ⟨f01, hSym01, hNoNo01⟩ :=
    DanusQ2NonoConditional.q2nono_of_literatureInputs HB dvs n G hG hRep
  have hBreak01 : AllFixedPointsBreakSymmetry f01 :=
    noNoType_iff_allFixedPointsBreakSymmetry.mp hNoNo01
  have h01Pattern :=
    allFixedPointsBreakSymmetry_iff_outside_only.mp hBreak01
  obtain ⟨f11, hSym11to01, hOutside11, hInside11⟩ :=
    TailFSurgery.exists_relative_symmetry_preserving_normal_form_for f01
  have hSym11 : Sym f11 = G := hSym11to01.trans hSym01
  have hOutside11G :
      ∀ x, x ∉ fullyFixed G → f11 x = f01 x := by
    intro x hx
    apply hOutside11 x
    rw [hSym01]
    exact hx
  have hOutsideEq11 : outsideFixedPoints f11 = outsideFixedPoints f01 :=
    outsideFixedPoints_eq_of_eq_on_compl_fullyFixed
      hSym11 hSym01 hOutside11G
  have h11Inside : (insideFixedPoints f11).Nonempty :=
    insideFixedPoints_nonempty_iff.mpr hInside11
  have h11Outside : (outsideFixedPoints f11).Nonempty := by
    rw [hOutsideEq11]
    exact h01Pattern.2
  exact ⟨⟨f01, hSym01, h01Pattern⟩,
    ⟨f11, hSym11, h11Inside, h11Outside⟩⟩

/-! ## Four exact realizations for every nontrivial representable group -/

/-- Every nontrivial Boolean-representable group has exact representatives for
all four inside/outside fixed-point incidence patterns, **conditional on the
project-owned QCert recoverability hypothesis**. The first two witnesses come
from conditional Q2fpf and literature-relative Q2nono; rooted-tail insertion
supplies the last two while the local-surgery invariant preserves their outside
incidence. This is the canonical four-realization entry point. -/
theorem fixedPointSymmetry_four_realizations_of_explicit_inputs
    (HB : DanusIntransitive.HelfgottBabaiSymmetricChainBound)
    (dvs : DanusTransitive.DallaVoltaSiemonsInput)
    (hQCert : PermGroupBoolean.Q2fpf.QCertRecoverabilityHypothesis)
    (G : Subgroup (Equiv.Perm (Fin n))) [NeZero n]
    (hG : G ≠ ⊥) (hRep : Representable G) :
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      ¬ (insideFixedPoints f).Nonempty ∧
      ¬ (outsideFixedPoints f).Nonempty) ∧
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      ¬ (insideFixedPoints f).Nonempty ∧
      (outsideFixedPoints f).Nonempty) ∧
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (insideFixedPoints f).Nonempty ∧
      ¬ (outsideFixedPoints f).Nonempty) ∧
    (∃ f : BoolSeq n → BoolSeq n,
      Sym f = G ∧
      (insideFixedPoints f).Nonempty ∧
      (outsideFixedPoints f).Nonempty) := by
  classical
  obtain ⟨f00, hSym00, hFPF00⟩ :=
    PermGroupBoolean.Q2fpf.q2fpf_conditional hQCert n G hG hRep
  obtain ⟨f01, hSym01, hNoNo01⟩ :=
    DanusQ2NonoConditional.q2nono_of_literatureInputs HB dvs n G hG hRep
  have hBreak01 : AllFixedPointsBreakSymmetry f01 :=
    noNoType_iff_allFixedPointsBreakSymmetry.mp hNoNo01
  have h00Pattern :=
    fixedPointFree_iff_no_fixedPoint_incidence.mp hFPF00
  have h01Pattern :=
    allFixedPointsBreakSymmetry_iff_outside_only.mp hBreak01
  obtain ⟨f10, hSym10to00, hOutside10, hInside10⟩ :=
    TailFSurgery.exists_relative_symmetry_preserving_normal_form_for f00
  have hSym10 : Sym f10 = G := hSym10to00.trans hSym00
  have hOutside10G :
      ∀ x, x ∉ fullyFixed G → f10 x = f00 x := by
    intro x hx
    apply hOutside10 x
    rw [hSym00]
    exact hx
  have hOutsideEq10 : outsideFixedPoints f10 = outsideFixedPoints f00 :=
    outsideFixedPoints_eq_of_eq_on_compl_fullyFixed
      hSym10 hSym00 hOutside10G
  have h10Inside : (insideFixedPoints f10).Nonempty :=
    insideFixedPoints_nonempty_iff.mpr hInside10
  have h10NoOutside : ¬ (outsideFixedPoints f10).Nonempty := by
    rw [hOutsideEq10]
    exact h00Pattern.2
  obtain ⟨f11, hSym11to01, hOutside11, hInside11⟩ :=
    TailFSurgery.exists_relative_symmetry_preserving_normal_form_for f01
  have hSym11 : Sym f11 = G := hSym11to01.trans hSym01
  have hOutside11G :
      ∀ x, x ∉ fullyFixed G → f11 x = f01 x := by
    intro x hx
    apply hOutside11 x
    rw [hSym01]
    exact hx
  have hOutsideEq11 : outsideFixedPoints f11 = outsideFixedPoints f01 :=
    outsideFixedPoints_eq_of_eq_on_compl_fullyFixed
      hSym11 hSym01 hOutside11G
  have h11Inside : (insideFixedPoints f11).Nonempty :=
    insideFixedPoints_nonempty_iff.mpr hInside11
  have h11Outside : (outsideFixedPoints f11).Nonempty := by
    rw [hOutsideEq11]
    exact h01Pattern.2
  exact ⟨⟨f00, hSym00, h00Pattern⟩,
    ⟨f01, hSym01, h01Pattern⟩,
    ⟨f10, hSym10, h10Inside, h10NoOutside⟩,
    ⟨f11, hSym11, h11Inside, h11Outside⟩⟩

/- 原 QCert 公理实例化与旧兼容名仅存于 Archive/Legacy。 -/

end BooleanQ2
