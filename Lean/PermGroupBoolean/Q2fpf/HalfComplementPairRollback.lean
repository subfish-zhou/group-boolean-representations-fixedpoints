import PermGroupBoolean.Q2fpf.ComplementPairCollisionCycle
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Directed owner endpoint of a one-sided collision complement pair. -/
def halfCollisionCore (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∈ collisionCore f ∧ x.complement ∉ collisionCore f}

/-- Undirected locus of complement pairs with exactly one collision endpoint. -/
def halfCollisionPairLocus (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∈ halfCollisionCore f ∨ x.complement ∈ halfCollisionCore f}

@[simp] theorem mem_halfCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ halfCollisionCore f ↔
      x ∈ collisionCore f ∧ x.complement ∉ collisionCore f :=
  Iff.rfl

@[simp] theorem mem_halfCollisionPairLocus
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ halfCollisionPairLocus f ↔
      x ∈ halfCollisionCore f ∨ x.complement ∈ halfCollisionCore f :=
  Iff.rfl

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

private theorem image_ne_self_of_not_mem_collisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ collisionCore f) :
    f x ≠ x := by
  intro h
  exact hx (Or.inl h)

private theorem image_ne_complement_of_not_mem_collisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ collisionCore f) :
    f x ≠ x.complement := by
  intro h
  exact hx (Or.inr h)

private theorem complement_not_mem_halfCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ halfCollisionCore f) :
    x.complement ∉ halfCollisionCore f := by
  intro hxComp
  exact hx.2 hxComp.1

theorem halfCollisionCore_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ halfCollisionCore f ↔ x.rightAct σ ∈ halfCollisionCore f := by
  constructor
  · rintro ⟨hxCore, hxComp⟩
    refine ⟨?_, ?_⟩
    · exact (collisionCore_rightAct_iff_of_isGMap hGmap hσ x).1 hxCore
    · intro hxσComp
      have hxCompAct : x.complement.rightAct σ ∈ collisionCore f := by
        simpa [complement_rightAct] using hxσComp
      exact hxComp
        ((collisionCore_rightAct_iff_of_isGMap hGmap hσ x.complement).2 hxCompAct)
  · rintro ⟨hxσCore, hxσComp⟩
    refine ⟨?_, ?_⟩
    · exact (collisionCore_rightAct_iff_of_isGMap hGmap hσ x).2 hxσCore
    · intro hxComp
      have hxCompAct :
          (x.rightAct σ).complement ∈ collisionCore f := by
        simpa [complement_rightAct] using
          (collisionCore_rightAct_iff_of_isGMap hGmap hσ x.complement).1 hxComp
      exact hxσComp hxCompAct

/-- Whole-pair half-collision compiler: keep the safe partner literal and rewrite
the collision owner to that partner output or its complement according to the
fixed/complement bit. -/
noncomputable def halfComplementPairMap
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : x ∈ halfCollisionCore f then
      if hFix : f x = x then
        f x.complement
      else
        (f x.complement).complement
    else
      f x

@[simp] theorem halfComplementPairMap_of_not_mem_halfCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ halfCollisionCore f) :
    halfComplementPairMap f x = f x := by
  simp [halfComplementPairMap, hx]

@[simp] theorem halfComplementPairMap_of_mem_halfCollisionCore_of_fixed
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ halfCollisionCore f) (hFix : f x = x) :
    halfComplementPairMap f x = f x.complement := by
  simp [halfComplementPairMap, hx, hFix]

@[simp] theorem halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ halfCollisionCore f) (hFix : f x ≠ x) :
    halfComplementPairMap f x = (f x.complement).complement := by
  simp [halfComplementPairMap, hx, hFix]

/-- Fixed, local, ambient-natural directed triple codebook for owner recovery. -/
structure HalfPairCoherencePattern (n : ℕ) where
  holds : BoolSeq n → BoolSeq n → BoolSeq n → Prop
  decidable_holds : ∀ x y z, Decidable (holds x y z)
  rightAct_iff : ∀ (x y z : BoolSeq n) (σ : Equiv.Perm (Fin n)),
    holds (x.rightAct σ) (y.rightAct σ) (z.rightAct σ) ↔ holds x y z
  coherent : ∀ {x y z : BoolSeq n}, holds x y z → SameComplementPair y z

namespace HalfPairCoherencePattern

instance instDecidableHolds (P : HalfPairCoherencePattern n)
    (x y z : BoolSeq n) : Decidable (P.holds x y z) :=
  P.decidable_holds x y z

/-- Final-visible owner readout from one directed triple. -/
def ownerVisible (P : HalfPairCoherencePattern n)
    (u : BoolSeq n → BoolSeq n) (x : BoolSeq n) : Prop :=
  P.holds x (u x) (u x.complement)

/-- Intrinsic rollback for the half-pair compiler: read the owner bit from the
directed triple, then use equality/complement of the two outputs to recover the
original fixed/complement bit. -/
noncomputable def rollback (P : HalfPairCoherencePattern n)
    (u : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : P.ownerVisible u x then
      if hEq : u x = u x.complement then x else x.complement
    else
      u x

@[simp] theorem rollback_of_not_ownerVisible
    {P : HalfPairCoherencePattern n}
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : ¬ P.ownerVisible u x) :
    P.rollback u x = u x := by
  simp [rollback, hx]

@[simp] theorem rollback_of_ownerVisible_of_eq
    {P : HalfPairCoherencePattern n}
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : P.ownerVisible u x) (hEq : u x = u x.complement) :
    P.rollback u x = x := by
  simp [rollback, hx, hEq]

@[simp] theorem rollback_of_ownerVisible_of_ne
    {P : HalfPairCoherencePattern n}
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : P.ownerVisible u x) (hEq : u x ≠ u x.complement) :
    P.rollback u x = x.complement := by
  simp [rollback, hx, hEq]

theorem ownerVisible_iff_rightAct_of_mem_Sym
    {P : HalfPairCoherencePattern n}
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u) (x : BoolSeq n) :
    P.ownerVisible u (x.rightAct σ) ↔ P.ownerVisible u x := by
  unfold ownerVisible
  have hUx : u (x.rightAct σ) = (u x).rightAct σ := hσ x
  have hUComp :
      u ((x.rightAct σ).complement) = (u x.complement).rightAct σ := by
    calc
      u ((x.rightAct σ).complement)
          = u (x.complement.rightAct σ) := by rw [complement_rightAct]
      _ = (u x.complement).rightAct σ := hσ x.complement
  calc
    P.holds (x.rightAct σ) (u (x.rightAct σ)) (u ((x.rightAct σ).complement))
        ↔ P.holds (x.rightAct σ) ((u x).rightAct σ)
            ((u x.complement).rightAct σ) := by rw [hUx, hUComp]
    _ ↔ P.holds x (u x) (u x.complement) := P.rightAct_iff x (u x) (u x.complement) σ

theorem rollback_rightAct_of_mem_Sym
    {P : HalfPairCoherencePattern n}
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    (x : BoolSeq n) :
    P.rollback u (x.rightAct σ) = (P.rollback u x).rightAct σ := by
  have hOwnerIff :
      P.ownerVisible u (x.rightAct σ) ↔ P.ownerVisible u x :=
    P.ownerVisible_iff_rightAct_of_mem_Sym hσ x
  have hEqIff :
      u (x.rightAct σ) = u ((x.rightAct σ).complement) ↔
        u x = u x.complement := by
    have hUComp :
        u ((x.rightAct σ).complement) = (u x.complement).rightAct σ := by
      calc
        u ((x.rightAct σ).complement)
            = u (x.complement.rightAct σ) := by rw [complement_rightAct]
        _ = (u x.complement).rightAct σ := hσ x.complement
    constructor
    · intro hEq
      apply rightAct_injective σ
      calc
        (u x).rightAct σ = u (x.rightAct σ) := (hσ x).symm
        _ = u ((x.rightAct σ).complement) := hEq
        _ = (u x.complement).rightAct σ := hUComp
    · intro hEq
      calc
        u (x.rightAct σ) = (u x).rightAct σ := hσ x
        _ = (u x.complement).rightAct σ := by rw [hEq]
        _ = u ((x.rightAct σ).complement) := hUComp.symm
  by_cases hxOwner : P.ownerVisible u x
  · have hxσOwner : P.ownerVisible u (x.rightAct σ) := hOwnerIff.2 hxOwner
    by_cases hEq : u x = u x.complement
    · have hEqσ : u (x.rightAct σ) = u ((x.rightAct σ).complement) := hEqIff.2 hEq
      rw [rollback_of_ownerVisible_of_eq hxσOwner hEqσ,
        rollback_of_ownerVisible_of_eq hxOwner hEq]
    · have hEqσ : u (x.rightAct σ) ≠ u ((x.rightAct σ).complement) := by
        intro hEqσ
        exact hEq (hEqIff.1 hEqσ)
      rw [rollback_of_ownerVisible_of_ne hxσOwner hEqσ,
        rollback_of_ownerVisible_of_ne hxOwner hEq]
      simp [complement_rightAct]
  · have hxσOwner : ¬ P.ownerVisible u (x.rightAct σ) := by
      intro hxσOwner
      exact hxOwner (hOwnerIff.1 hxσOwner)
    rw [rollback_of_not_ownerVisible hxσOwner,
      rollback_of_not_ownerVisible hxOwner]
    exact hσ x

end HalfPairCoherencePattern

/-- Honest input data for the half-complement-pair rollback compiler:
only physical `G`-map / one-sided collision hypotheses and a fixed local
ambient-natural final-visible pattern. -/
structure HalfComplementPairRollbackData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  no_both_collision :
    ∀ x : BoolSeq n, x ∈ collisionCore f → x.complement ∉ collisionCore f
  pattern : HalfPairCoherencePattern n
  pattern_exact :
    ∀ x : BoolSeq n,
      pattern.ownerVisible (halfComplementPairMap f) x ↔ x ∈ halfCollisionCore f

namespace HalfComplementPairRollbackData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable (d : HalfComplementPairRollbackData (n := n) G f)

/-- Public abbreviation for the compiled half-pair map. -/
noncomputable def compiledMap
    (_d : HalfComplementPairRollbackData (n := n) G f) :
    BoolSeq n → BoolSeq n :=
  halfComplementPairMap f

theorem halfCollisionCore_rightAct_iff
    (d : HalfComplementPairRollbackData (n := n) G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    x ∈ halfCollisionCore f ↔ x.rightAct σ ∈ halfCollisionCore f :=
  halfCollisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x

@[simp] theorem compiledMap_of_not_mem_halfCollisionCore
    {x : BoolSeq n} (hx : x ∉ halfCollisionCore f) :
    d.compiledMap x = f x :=
  halfComplementPairMap_of_not_mem_halfCollisionCore hx

@[simp] theorem compiledMap_of_mem_halfCollisionCore_of_fixed
    {x : BoolSeq n} (hx : x ∈ halfCollisionCore f) (hFix : f x = x) :
    d.compiledMap x = f x.complement :=
  halfComplementPairMap_of_mem_halfCollisionCore_of_fixed hx hFix

@[simp] theorem compiledMap_of_mem_halfCollisionCore_of_nonfixed
    {x : BoolSeq n} (hx : x ∈ halfCollisionCore f) (hFix : f x ≠ x) :
    d.compiledMap x = (f x.complement).complement :=
  halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed hx hFix

theorem collisionCore_eq_halfCollisionCore
    (d : HalfComplementPairRollbackData (n := n) G f) :
    collisionCore f = halfCollisionCore f := by
  ext x
  constructor
  · intro hx
    exact ⟨hx, HalfComplementPairRollbackData.no_both_collision d x hx⟩
  · intro hx
    exact hx.1

theorem compiledMap_safe_partner_literal
    {c : BoolSeq n} (hc : c ∈ halfCollisionCore f) :
    d.compiledMap c.complement = f c.complement := by
  have hcComp : c.complement ∉ halfCollisionCore f :=
    complement_not_mem_halfCollisionCore hc
  simpa using d.compiledMap_of_not_mem_halfCollisionCore hcComp

theorem compiledMap_owner_eq_partner_iff_fixed [NeZero n]
    {c : BoolSeq n} (hc : c ∈ halfCollisionCore f) :
    d.compiledMap c = d.compiledMap c.complement ↔ f c = c := by
  constructor
  · intro hEq
    by_cases hFix : f c = c
    · exact hFix
    · rw [d.compiledMap_of_mem_halfCollisionCore_of_nonfixed hc hFix,
        d.compiledMap_safe_partner_literal hc] at hEq
      exact False.elim ((complement_ne_self (n := n) (f c.complement)) hEq)
  · intro hFix
    rw [d.compiledMap_of_mem_halfCollisionCore_of_fixed hc hFix,
      d.compiledMap_safe_partner_literal hc]

theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hx : x ∈ halfCollisionCore f
  · by_cases hFix : f x = x
    · rw [d.compiledMap_of_mem_halfCollisionCore_of_fixed hx hFix]
      intro hEq
      exact hx.2 (Or.inr <| by
        simpa using hEq)
    · rw [d.compiledMap_of_mem_halfCollisionCore_of_nonfixed hx hFix]
      intro hEq
      have hPartnerFix : f x.complement = x.complement := by
        have hComp := congrArg BoolSeq.complement hEq
        simpa using hComp
      exact hx.2 (Or.inl hPartnerFix)
  · rw [d.compiledMap_of_not_mem_halfCollisionCore hx]
    intro hFix
    exact hx ⟨Or.inl hFix, d.no_both_collision x (Or.inl hFix)⟩

theorem compiledMap_isGMap :
    IsGMap G d.compiledMap := by
  intro σ hσ x
  have hHalfIff :
      x ∈ halfCollisionCore f ↔ x.rightAct σ ∈ halfCollisionCore f :=
    d.halfCollisionCore_rightAct_iff hσ x
  by_cases hx : x ∈ halfCollisionCore f
  · have hxσ : x.rightAct σ ∈ halfCollisionCore f := hHalfIff.1 hx
    by_cases hFix : f x = x
    · have hFixσ : f (x.rightAct σ) = x.rightAct σ := by
        calc
          f (x.rightAct σ) = (f x).rightAct σ := d.isGMap_f σ hσ x
          _ = x.rightAct σ := by simp [hFix]
      calc
        d.compiledMap (x.rightAct σ)
            = f ((x.rightAct σ).complement) := d.compiledMap_of_mem_halfCollisionCore_of_fixed hxσ hFixσ
        _ = f (x.complement.rightAct σ) := by rw [complement_rightAct]
        _ = (f x.complement).rightAct σ := d.isGMap_f σ hσ x.complement
        _ = (d.compiledMap x).rightAct σ := by
              rw [d.compiledMap_of_mem_halfCollisionCore_of_fixed hx hFix]
    · have hFixσ : f (x.rightAct σ) ≠ x.rightAct σ := by
        intro hFixσ
        apply hFix
        apply rightAct_injective σ
        calc
          (f x).rightAct σ = f (x.rightAct σ) := (d.isGMap_f σ hσ x).symm
          _ = x.rightAct σ := hFixσ
      calc
        d.compiledMap (x.rightAct σ)
            = (f ((x.rightAct σ).complement)).complement :=
              d.compiledMap_of_mem_halfCollisionCore_of_nonfixed hxσ hFixσ
        _ = (f (x.complement.rightAct σ)).complement := by rw [complement_rightAct]
        _ = ((f x.complement).rightAct σ).complement := by rw [d.isGMap_f σ hσ x.complement]
        _ = ((f x.complement).complement).rightAct σ := by rw [complement_rightAct]
        _ = (d.compiledMap x).rightAct σ := by
              rw [d.compiledMap_of_mem_halfCollisionCore_of_nonfixed hx hFix]
  · have hxσ : x.rightAct σ ∉ halfCollisionCore f := by
      intro hxσ
      exact hx (hHalfIff.2 hxσ)
    rw [d.compiledMap_of_not_mem_halfCollisionCore hxσ,
      d.compiledMap_of_not_mem_halfCollisionCore hx]
    exact d.isGMap_f σ hσ x

theorem rollback_compiledMap_eq_original [NeZero n] :
    HalfPairCoherencePattern.rollback d.pattern d.compiledMap = f := by
  funext x
  by_cases hx : x ∈ halfCollisionCore f
  · have hxOwner :
        HalfPairCoherencePattern.ownerVisible d.pattern d.compiledMap x :=
      (d.pattern_exact x).2 hx
    by_cases hFix : f x = x
    · have hEq : d.compiledMap x = d.compiledMap x.complement := by
        exact (d.compiledMap_owner_eq_partner_iff_fixed hx).2 hFix
      rw [HalfPairCoherencePattern.rollback_of_ownerVisible_of_eq hxOwner hEq]
      exact hFix.symm
    · have hEq : d.compiledMap x ≠ d.compiledMap x.complement := by
        intro hEq
        exact hFix ((d.compiledMap_owner_eq_partner_iff_fixed hx).1 hEq)
      have hComp : f x = x.complement :=
        eq_complement_of_mem_collisionCore_of_ne_fixed hx.1 hFix
      rw [HalfPairCoherencePattern.rollback_of_ownerVisible_of_ne hxOwner hEq]
      exact hComp.symm
  · have hxOwner :
        ¬ HalfPairCoherencePattern.ownerVisible d.pattern d.compiledMap x := by
      intro hxOwner
      exact hx ((d.pattern_exact x).1 hxOwner)
    rw [HalfPairCoherencePattern.rollback_of_not_ownerVisible hxOwner,
      d.compiledMap_of_not_mem_halfCollisionCore hx]

theorem rollback_rightAct_of_mem_Sym
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    (x : BoolSeq n) :
    HalfPairCoherencePattern.rollback d.pattern u (x.rightAct σ) =
      (HalfPairCoherencePattern.rollback d.pattern u x).rightAct σ :=
  HalfPairCoherencePattern.rollback_rightAct_of_mem_Sym hσ x

theorem mem_Sym_original_of_mem_Sym_compiledMap [NeZero n]
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym f := by
  intro x
  have hRollback : HalfPairCoherencePattern.rollback d.pattern d.compiledMap = f :=
    d.rollback_compiledMap_eq_original
  calc
    f (x.rightAct σ)
        = HalfPairCoherencePattern.rollback d.pattern d.compiledMap (x.rightAct σ) := by
            simp [hRollback]
    _ = (HalfPairCoherencePattern.rollback d.pattern d.compiledMap x).rightAct σ :=
          d.rollback_rightAct_of_mem_Sym hσ x
    _ = (f x).rightAct σ := by
          simp [hRollback]

theorem Sym_compiledMap_le_original [NeZero n] :
    Sym d.compiledMap ≤ Sym f := by
  intro σ hσ
  exact d.mem_Sym_original_of_mem_Sym_compiledMap hσ

theorem Sym_compiledMap_eq [NeZero n]
    (hSymf : Sym f = G) :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσf : σ ∈ Sym f := d.mem_Sym_original_of_mem_Sym_compiledMap hσ
    simpa [hSymf] using hσf
  · exact IsGMap.le_Sym d.compiledMap_isGMap

theorem toFPFRepresentable
    (d : HalfComplementPairRollbackData (n := n) G f)
    [NeZero n]
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  exact ⟨compiledMap d, Sym_compiledMap_eq d hSymf, compiledMap_fixedPointFree d⟩

end HalfComplementPairRollbackData

end PermGroupBoolean.Q2fpf
