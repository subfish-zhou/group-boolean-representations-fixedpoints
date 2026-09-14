import PermGroupBoolean.Q2fpf.FixedLocusComplementRepair

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Two rows belong to the same complement pair. -/
def SameComplementPair (x y : BoolSeq n) : Prop :=
  y = x ∨ y = x.complement

@[simp] theorem sameComplementPair_refl (x : BoolSeq n) :
    SameComplementPair x x :=
  Or.inl rfl

@[symm] theorem sameComplementPair_symm {x y : BoolSeq n}
    (h : SameComplementPair x y) :
    SameComplementPair y x := by
  rcases h with rfl | hComp
  · exact Or.inl rfl
  · exact Or.inr <| by
      simpa [hComp] using (BoolSeq.complement_complement x).symm

@[trans] theorem sameComplementPair_trans {x y z : BoolSeq n}
    (hxy : SameComplementPair x y) (hyz : SameComplementPair y z) :
    SameComplementPair x z := by
  rcases hxy with rfl | hxyComp
  · simpa using hyz
  · rcases hyz with hyz | hyzComp
    · exact Or.inr (hyz.trans hxyComp)
    · exact Or.inl <| by
        calc
          z = y.complement := hyzComp
          _ = x := by simpa [hxyComp] using BoolSeq.complement_complement x

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

theorem sameComplementPair_rightAct {x y : BoolSeq n}
    (hxy : SameComplementPair x y) (σ : Equiv.Perm (Fin n)) :
    SameComplementPair (x.rightAct σ) (y.rightAct σ) := by
  rcases hxy with rfl | hComp
  · exact Or.inl rfl
  · exact Or.inr <| by
      calc
        y.rightAct σ = x.complement.rightAct σ := by simpa [hComp]
        _ = (x.rightAct σ).complement := by rw [← complement_rightAct x σ]

theorem sameComplementPair_rightAct_iff
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    SameComplementPair (x.rightAct σ) (y.rightAct σ) ↔
      SameComplementPair x y := by
  constructor
  · intro hxy
    rcases hxy with hEq | hComp
    · exact Or.inl (rightAct_injective σ hEq)
    · exact Or.inr <| rightAct_injective σ <| by
        calc
          y.rightAct σ = (x.rightAct σ).complement := hComp
          _ = x.complement.rightAct σ := by rw [complement_rightAct x σ]
  · intro hxy
    exact sameComplementPair_rightAct hxy σ

/-- Representative-level class of a complement pair. -/
def complementPairClass (x : BoolSeq n) : Set (BoolSeq n) :=
  {y | SameComplementPair x y}

@[simp] theorem mem_complementPairClass {x y : BoolSeq n} :
    y ∈ complementPairClass x ↔ SameComplementPair x y := Iff.rfl

theorem complementPairClass_eq_of_sameComplementPair
    {x y : BoolSeq n} (hxy : SameComplementPair x y) :
    complementPairClass x = complementPairClass y := by
  ext z
  constructor
  · intro hz
    exact sameComplementPair_trans (sameComplementPair_symm hxy) hz
  · intro hz
    exact sameComplementPair_trans hxy hz

/-- Fixed/complement collision core of `f`. -/
def collisionCore (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | f x = x ∨ f x = x.complement}

@[simp] theorem mem_collisionCore {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ collisionCore f ↔ f x = x ∨ f x = x.complement := Iff.rfl

theorem eq_complement_of_mem_collisionCore_of_ne_fixed
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ collisionCore f) (hFix : f x ≠ x) :
    f x = x.complement := by
  rcases hx with h | h
  · exact (hFix h).elim
  · exact h

theorem collisionCore_rightAct_mem_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    x.rightAct σ ∈ collisionCore f := by
  rcases hx with hFix | hComp
  · exact Or.inl <| by
      calc
        f (x.rightAct σ) = (f x).rightAct σ := hGmap σ hσ x
        _ = x.rightAct σ := by simpa [hFix]
  · exact Or.inr <| by
      calc
        f (x.rightAct σ) = (f x).rightAct σ := hGmap σ hσ x
        _ = x.complement.rightAct σ := by simpa [hComp]
        _ = (x.rightAct σ).complement := by rw [← complement_rightAct x σ]

theorem collisionCore_mem_of_rightAct_mem_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    {x : BoolSeq n} (hxσ : x.rightAct σ ∈ collisionCore f) :
    x ∈ collisionCore f := by
  have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
  have hBack :
      (x.rightAct σ).rightAct σ⁻¹ ∈ collisionCore f :=
    collisionCore_rightAct_mem_of_isGMap hGmap hσinv hxσ
  simpa [← BoolSeq.rightAct_mul] using hBack

theorem collisionCore_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ collisionCore f ↔ x.rightAct σ ∈ collisionCore f := by
  constructor
  · exact collisionCore_rightAct_mem_of_isGMap hGmap hσ
  · exact collisionCore_mem_of_rightAct_mem_of_isGMap hGmap hσ

/-- The single-map collision-cycle compiler:
on the collision core, route by identity/complement bit to `next`;
off core, keep `f`. -/
noncomputable def collisionCycleMap
    (f next : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : x ∈ collisionCore f then
      if hFix : f x = x then next x else (next x).complement
    else
      f x

@[simp] theorem collisionCycleMap_of_not_mem_collisionCore
    {f next : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ collisionCore f) :
    collisionCycleMap f next x = f x := by
  simp [collisionCycleMap, hx]

@[simp] theorem collisionCycleMap_of_mem_collisionCore_of_fixed
    {f next : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ collisionCore f) (hFix : f x = x) :
    collisionCycleMap f next x = next x := by
  simp [collisionCycleMap, hx, hFix]

@[simp] theorem collisionCycleMap_of_mem_collisionCore_of_nonfixed
    {f next : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ collisionCore f) (hFix : f x ≠ x) :
    collisionCycleMap f next x = (next x).complement := by
  simp [collisionCycleMap, hx, hFix]

/-- Final-visible coherence locus: rows whose complement partner maps into the
same complement pair. -/
def pairCoherenceLocus (u : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | SameComplementPair (u x) (u x.complement)}

@[simp] theorem mem_pairCoherenceLocus
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ pairCoherenceLocus u ↔
      SameComplementPair (u x) (u x.complement) := Iff.rfl

theorem pairCoherenceLocus_rightAct_mem_of_mem_Sym
    {u : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    {x : BoolSeq n} (hx : x ∈ pairCoherenceLocus u) :
    x.rightAct σ ∈ pairCoherenceLocus u := by
  have hAct :
      SameComplementPair ((u x).rightAct σ) ((u x.complement).rightAct σ) :=
    sameComplementPair_rightAct hx σ
  have hX : u (x.rightAct σ) = (u x).rightAct σ := hσ x
  have hComp :
      u ((x.rightAct σ).complement) = (u x.complement).rightAct σ := by
    calc
      u ((x.rightAct σ).complement)
          = u (x.complement.rightAct σ) := by rw [complement_rightAct]
      _ = (u x.complement).rightAct σ := hσ x.complement
  simpa [pairCoherenceLocus, hX, hComp] using hAct

theorem pairCoherenceLocus_mem_iff_rightAct_mem_of_mem_Sym
    {u : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u) (x : BoolSeq n) :
    x ∈ pairCoherenceLocus u ↔ x.rightAct σ ∈ pairCoherenceLocus u := by
  constructor
  · exact pairCoherenceLocus_rightAct_mem_of_mem_Sym hσ
  · intro hxσ
    have hσinv : σ⁻¹ ∈ Sym u := (Sym u).inv_mem hσ
    have hBack :
        (x.rightAct σ).rightAct σ⁻¹ ∈ pairCoherenceLocus u :=
      pairCoherenceLocus_rightAct_mem_of_mem_Sym hσinv hxσ
    simpa [← BoolSeq.rightAct_mul] using hBack

/-- Honest data surface for the coherence-separated collision-cycle compiler. -/
structure ComplementPairCollisionCycleData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  core_complement_saturated :
    ∀ x : BoolSeq n, x ∈ collisionCore f ↔ x.complement ∈ collisionCore f
  next : BoolSeq n → BoolSeq n
  next_core_closed :
    ∀ x : BoolSeq n, x ∈ collisionCore f → next x ∈ collisionCore f
  next_complement :
    ∀ x : BoolSeq n, next x.complement = (next x).complement
  next_not_samePair :
    ∀ x : BoolSeq n, x ∈ collisionCore f → ¬ SameComplementPair x (next x)
  /-- Representative-level predecessor supply for the core successor:
  every core row has a core predecessor modulo complement pair.
  This is the quotient-surjectivity side of cycle supply on core pairs. -/
  next_core_surjective_mod_pair :
    ∀ y : BoolSeq n, y ∈ collisionCore f →
      ∃ x : BoolSeq n, x ∈ collisionCore f ∧ SameComplementPair (next x) y
  next_not_self_complement :
    ∀ x : BoolSeq n, x ∈ collisionCore f → (next x).complement ≠ next x
  next_isGMap : IsGMap G next
  background_incoherent :
    ∀ x : BoolSeq n, x ∉ collisionCore f →
      ¬ SameComplementPair (f x) (f x.complement)
  recoveredNext_natural :
    ∀ σ : Equiv.Perm (Fin n), σ ∈ Sym (collisionCycleMap f next) →
      ∀ x : BoolSeq n, x ∈ pairCoherenceLocus (collisionCycleMap f next) →
        next (x.rightAct σ) = (next x).rightAct σ

namespace ComplementPairCollisionCycleData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable (d : ComplementPairCollisionCycleData (n := n) G f)

/-- Public API exposure of quotient-level cycle supply:
every core pair-representative has a predecessor under `next` modulo
`SameComplementPair`. -/
theorem exists_core_predecessor_mod_pair
    {y : BoolSeq n} (hy : y ∈ collisionCore f) :
    ∃ x : BoolSeq n, x ∈ collisionCore f ∧ SameComplementPair (d.next x) y :=
  d.next_core_surjective_mod_pair y hy

theorem collisionCycleMap_isGMap :
    IsGMap G (collisionCycleMap f d.next) := by
  intro σ hσ x
  have hCoreIff :
      x ∈ collisionCore f ↔ x.rightAct σ ∈ collisionCore f :=
    collisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x
  by_cases hxCore : x ∈ collisionCore f
  · have hxσCore : x.rightAct σ ∈ collisionCore f := hCoreIff.1 hxCore
    by_cases hFix : f x = x
    · have hFixσ : f (x.rightAct σ) = x.rightAct σ := by
        calc
          f (x.rightAct σ) = (f x).rightAct σ := d.isGMap_f σ hσ x
          _ = x.rightAct σ := by simpa [hFix]
      rw [collisionCycleMap_of_mem_collisionCore_of_fixed hxσCore hFixσ,
        collisionCycleMap_of_mem_collisionCore_of_fixed hxCore hFix]
      exact d.next_isGMap σ hσ x
    · have hFixσ : f (x.rightAct σ) ≠ x.rightAct σ := by
        intro hFixσ
        apply hFix
        apply rightAct_injective σ
        calc
          (f x).rightAct σ = f (x.rightAct σ) := (d.isGMap_f σ hσ x).symm
          _ = x.rightAct σ := hFixσ
      rw [collisionCycleMap_of_mem_collisionCore_of_nonfixed hxσCore hFixσ,
        collisionCycleMap_of_mem_collisionCore_of_nonfixed hxCore hFix]
      calc
        (d.next (x.rightAct σ)).complement
            = ((d.next x).rightAct σ).complement := by
                rw [d.next_isGMap σ hσ x]
        _ = ((d.next x).complement).rightAct σ := by
              rw [complement_rightAct]
  · have hxσCore : x.rightAct σ ∉ collisionCore f := by
      intro hxσCore
      exact hxCore (hCoreIff.2 hxσCore)
    rw [collisionCycleMap_of_not_mem_collisionCore hxσCore,
      collisionCycleMap_of_not_mem_collisionCore hxCore]
    exact d.isGMap_f σ hσ x

theorem collisionCycleMap_fixedPointFree :
    FixedPointFree (collisionCycleMap f d.next) := by
  intro x
  by_cases hxCore : x ∈ collisionCore f
  · by_cases hFix : f x = x
    · rw [collisionCycleMap_of_mem_collisionCore_of_fixed hxCore hFix]
      exact fun hEq => (d.next_not_samePair x hxCore) (Or.inl hEq)
    · rw [collisionCycleMap_of_mem_collisionCore_of_nonfixed hxCore hFix]
      intro hEq
      have hNextComp : d.next x = x.complement := by
        have hComp := congrArg BoolSeq.complement hEq
        simpa using hComp
      exact (d.next_not_samePair x hxCore) (Or.inr hNextComp)
  · rw [collisionCycleMap_of_not_mem_collisionCore hxCore]
    intro hFix
    exact hxCore (Or.inl hFix)

theorem mem_pairCoherenceLocus_collisionCycleMap_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    x ∈ pairCoherenceLocus (collisionCycleMap f d.next) := by
  have hxComp : x.complement ∈ collisionCore f :=
    (d.core_complement_saturated x).1 hx
  by_cases hFix : f x = x
  · by_cases hFixComp : f x.complement = x.complement
    · exact Or.inr <| by
        calc
          collisionCycleMap f d.next x.complement
              = d.next x.complement :=
                collisionCycleMap_of_mem_collisionCore_of_fixed hxComp hFixComp
          _ = (d.next x).complement := d.next_complement x
          _ = (collisionCycleMap f d.next x).complement := by
                rw [collisionCycleMap_of_mem_collisionCore_of_fixed hx hFix]
    · exact Or.inl <| by
        calc
          collisionCycleMap f d.next x.complement
              = (d.next x.complement).complement :=
                collisionCycleMap_of_mem_collisionCore_of_nonfixed hxComp hFixComp
          _ = d.next x := by rw [d.next_complement x, BoolSeq.complement_complement]
          _ = collisionCycleMap f d.next x := by
                rw [collisionCycleMap_of_mem_collisionCore_of_fixed hx hFix]
  · by_cases hFixComp : f x.complement = x.complement
    · exact Or.inl <| by
        calc
          collisionCycleMap f d.next x.complement
              = d.next x.complement :=
                collisionCycleMap_of_mem_collisionCore_of_fixed hxComp hFixComp
          _ = (d.next x).complement := d.next_complement x
          _ = collisionCycleMap f d.next x := by
                rw [collisionCycleMap_of_mem_collisionCore_of_nonfixed hx hFix]
    · exact Or.inr <| by
        calc
          collisionCycleMap f d.next x.complement
              = (d.next x.complement).complement :=
                collisionCycleMap_of_mem_collisionCore_of_nonfixed hxComp hFixComp
          _ = d.next x := by rw [d.next_complement x, BoolSeq.complement_complement]
          _ = (collisionCycleMap f d.next x).complement := by
                rw [collisionCycleMap_of_mem_collisionCore_of_nonfixed hx hFix,
                  BoolSeq.complement_complement]

theorem not_mem_pairCoherenceLocus_collisionCycleMap_of_not_mem_collisionCore
    {x : BoolSeq n} (hx : x ∉ collisionCore f) :
    x ∉ pairCoherenceLocus (collisionCycleMap f d.next) := by
  intro hxPair
  have hxComp : x.complement ∉ collisionCore f := by
    intro hxComp
    exact hx ((d.core_complement_saturated x).2 hxComp)
  have hSame :
      SameComplementPair (f x) (f x.complement) := by
    simpa [pairCoherenceLocus,
      collisionCycleMap_of_not_mem_collisionCore hx,
      collisionCycleMap_of_not_mem_collisionCore hxComp] using hxPair
  exact d.background_incoherent x hx hSame

theorem pairCoherenceLocus_collisionCycleMap_eq_collisionCore :
    pairCoherenceLocus (collisionCycleMap f d.next) = collisionCore f := by
  ext x
  constructor
  · intro hxPair
    by_cases hxCore : x ∈ collisionCore f
    · exact hxCore
    · exact False.elim
        ((d.not_mem_pairCoherenceLocus_collisionCycleMap_of_not_mem_collisionCore hxCore) hxPair)
  · intro hxCore
    exact d.mem_pairCoherenceLocus_collisionCycleMap_of_mem_collisionCore hxCore

theorem successor_pair_recovery_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    SameComplementPair (d.next x) (collisionCycleMap f d.next x) := by
  by_cases hFix : f x = x
  · exact Or.inl (collisionCycleMap_of_mem_collisionCore_of_fixed hx hFix)
  · exact Or.inr (collisionCycleMap_of_mem_collisionCore_of_nonfixed hx hFix)

theorem successor_pairClass_recovery_of_mem_pairCoherenceLocus
    {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus (collisionCycleMap f d.next)) :
    complementPairClass (collisionCycleMap f d.next x) =
      complementPairClass (d.next x) := by
  have hxCore : x ∈ collisionCore f := by
    simpa [d.pairCoherenceLocus_collisionCycleMap_eq_collisionCore] using hx
  exact (complementPairClass_eq_of_sameComplementPair
    (d.successor_pair_recovery_of_mem_collisionCore hxCore)).symm

theorem collisionCycleMap_eq_next_iff_fixed_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    collisionCycleMap f d.next x = d.next x ↔ f x = x := by
  constructor
  · intro hEq
    by_cases hFix : f x = x
    · exact hFix
    · have hMap :
        collisionCycleMap f d.next x = (d.next x).complement :=
          collisionCycleMap_of_mem_collisionCore_of_nonfixed hx hFix
      have hCompEq : (d.next x).complement = d.next x := by
        simpa [hMap] using hEq
      exact False.elim (d.next_not_self_complement x hx hCompEq)
  · intro hFix
    exact collisionCycleMap_of_mem_collisionCore_of_fixed hx hFix

theorem collisionCycleMap_ne_next_of_mem_collisionCore_of_nonfixed
    {x : BoolSeq n} (hx : x ∈ collisionCore f) (hFix : f x ≠ x) :
    collisionCycleMap f d.next x ≠ d.next x := by
  have hMap :
      collisionCycleMap f d.next x = (d.next x).complement :=
    collisionCycleMap_of_mem_collisionCore_of_nonfixed hx hFix
  intro hEq
  have hCompEq : (d.next x).complement = d.next x := by
    simpa [hMap] using hEq
  exact d.next_not_self_complement x hx hCompEq

/-- Final-visible row decoder. It uses only the compiled map, the visible
coherence locus, and the recovered successor representative `next`. -/
noncomputable def collisionCycleRollback : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : x ∈ pairCoherenceLocus (collisionCycleMap f d.next) then
      if collisionCycleMap f d.next x = d.next x then x else x.complement
    else
      collisionCycleMap f d.next x

@[simp] theorem collisionCycleRollback_of_not_mem_pairCoherence
    {x : BoolSeq n}
    (hx : x ∉ pairCoherenceLocus (collisionCycleMap f d.next)) :
    d.collisionCycleRollback x = collisionCycleMap f d.next x := by
  simp [collisionCycleRollback, hx]

@[simp] theorem collisionCycleRollback_of_mem_pairCoherence_of_eq_next
    {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus (collisionCycleMap f d.next))
    (hEq : collisionCycleMap f d.next x = d.next x) :
    d.collisionCycleRollback x = x := by
  simp [collisionCycleRollback, hx, hEq]

@[simp] theorem collisionCycleRollback_of_mem_pairCoherence_of_ne_next
    {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus (collisionCycleMap f d.next))
    (hEq : collisionCycleMap f d.next x ≠ d.next x) :
    d.collisionCycleRollback x = x.complement := by
  simp [collisionCycleRollback, hx, hEq]

theorem collisionCycleRollback_eq_original :
    d.collisionCycleRollback = f := by
  funext x
  by_cases hxCore : x ∈ collisionCore f
  · have hxPair : x ∈ pairCoherenceLocus (collisionCycleMap f d.next) := by
      simpa [d.pairCoherenceLocus_collisionCycleMap_eq_collisionCore] using hxCore
    by_cases hFix : f x = x
    · have hEq : collisionCycleMap f d.next x = d.next x :=
        collisionCycleMap_of_mem_collisionCore_of_fixed hxCore hFix
      rw [d.collisionCycleRollback_of_mem_pairCoherence_of_eq_next hxPair hEq]
      exact hFix.symm
    · have hComp : f x = x.complement :=
        eq_complement_of_mem_collisionCore_of_ne_fixed hxCore hFix
      have hNe : collisionCycleMap f d.next x ≠ d.next x :=
        d.collisionCycleMap_ne_next_of_mem_collisionCore_of_nonfixed hxCore hFix
      rw [d.collisionCycleRollback_of_mem_pairCoherence_of_ne_next hxPair hNe]
      exact hComp.symm
  · have hxPair : x ∉ pairCoherenceLocus (collisionCycleMap f d.next) :=
      d.not_mem_pairCoherenceLocus_collisionCycleMap_of_not_mem_collisionCore hxCore
    rw [d.collisionCycleRollback_of_not_mem_pairCoherence hxPair,
      collisionCycleMap_of_not_mem_collisionCore hxCore]

theorem collisionCycleMap_eq_next_iff_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (collisionCycleMap f d.next))
    {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus (collisionCycleMap f d.next)) :
    collisionCycleMap f d.next (x.rightAct σ) = d.next (x.rightAct σ) ↔
      collisionCycleMap f d.next x = d.next x := by
  have hNext : d.next (x.rightAct σ) = (d.next x).rightAct σ :=
    d.recoveredNext_natural σ hσ x hx
  constructor
  · intro hEq
    apply rightAct_injective σ
    calc
      (collisionCycleMap f d.next x).rightAct σ
          = collisionCycleMap f d.next (x.rightAct σ) := (hσ x).symm
      _ = d.next (x.rightAct σ) := hEq
      _ = (d.next x).rightAct σ := hNext
  · intro hEq
    calc
      collisionCycleMap f d.next (x.rightAct σ)
          = (collisionCycleMap f d.next x).rightAct σ := hσ x
      _ = (d.next x).rightAct σ := by simpa [hEq]
      _ = d.next (x.rightAct σ) := hNext.symm

theorem collisionCycleRollback_rightAct_of_mem_Sym
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (collisionCycleMap f d.next))
    (x : BoolSeq n) :
    d.collisionCycleRollback (x.rightAct σ) =
      (d.collisionCycleRollback x).rightAct σ := by
  have hPairIff :
      x ∈ pairCoherenceLocus (collisionCycleMap f d.next) ↔
        x.rightAct σ ∈ pairCoherenceLocus (collisionCycleMap f d.next) :=
    pairCoherenceLocus_mem_iff_rightAct_mem_of_mem_Sym
      (u := collisionCycleMap f d.next) hσ x
  by_cases hxPair : x ∈ pairCoherenceLocus (collisionCycleMap f d.next)
  · have hxσPair : x.rightAct σ ∈ pairCoherenceLocus (collisionCycleMap f d.next) :=
      hPairIff.1 hxPair
    have hBitIff :
        collisionCycleMap f d.next (x.rightAct σ) = d.next (x.rightAct σ) ↔
          collisionCycleMap f d.next x = d.next x :=
      d.collisionCycleMap_eq_next_iff_rightAct_of_mem_Sym hσ hxPair
    by_cases hBit : collisionCycleMap f d.next x = d.next x
    · have hBitσ : collisionCycleMap f d.next (x.rightAct σ) = d.next (x.rightAct σ) :=
        hBitIff.2 hBit
      rw [d.collisionCycleRollback_of_mem_pairCoherence_of_eq_next hxσPair hBitσ,
        d.collisionCycleRollback_of_mem_pairCoherence_of_eq_next hxPair hBit]
    · have hBitσ : collisionCycleMap f d.next (x.rightAct σ) ≠ d.next (x.rightAct σ) := by
        intro hBitσ
        exact hBit (hBitIff.1 hBitσ)
      rw [d.collisionCycleRollback_of_mem_pairCoherence_of_ne_next hxσPair hBitσ,
        d.collisionCycleRollback_of_mem_pairCoherence_of_ne_next hxPair hBit]
      simpa [complement_rightAct]
  · have hxσPair : x.rightAct σ ∉ pairCoherenceLocus (collisionCycleMap f d.next) := by
      intro hxσPair
      exact hxPair (hPairIff.2 hxσPair)
    rw [d.collisionCycleRollback_of_not_mem_pairCoherence hxσPair,
      d.collisionCycleRollback_of_not_mem_pairCoherence hxPair]
    exact hσ x

theorem mem_Sym_original_of_mem_Sym_collisionCycleMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym (collisionCycleMap f d.next)) :
    σ ∈ Sym f := by
  intro x
  have hRollback : d.collisionCycleRollback = f := d.collisionCycleRollback_eq_original
  calc
    f (x.rightAct σ)
        = d.collisionCycleRollback (x.rightAct σ) := by
            simpa [hRollback]
    _ = (d.collisionCycleRollback x).rightAct σ :=
          d.collisionCycleRollback_rightAct_of_mem_Sym hσ x
    _ = (f x).rightAct σ := by
          simpa [hRollback]

theorem Sym_collisionCycleMap_le_original :
    Sym (collisionCycleMap f d.next) ≤ Sym f := by
  intro σ hσ
  exact d.mem_Sym_original_of_mem_Sym_collisionCycleMap hσ

theorem Sym_collisionCycleMap_eq
    (hSymf : Sym f = G) :
    Sym (collisionCycleMap f d.next) = G := by
  apply le_antisymm
  · intro σ hσ
    have hσf : σ ∈ Sym f :=
      d.mem_Sym_original_of_mem_Sym_collisionCycleMap hσ
    simpa [hSymf] using hσf
  · exact IsGMap.le_Sym d.collisionCycleMap_isGMap

theorem toFPFRepresentable
    (d : ComplementPairCollisionCycleData (n := n) G f)
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  exact ⟨collisionCycleMap f d.next,
    d.Sym_collisionCycleMap_eq hSymf,
    d.collisionCycleMap_fixedPointFree⟩

end ComplementPairCollisionCycleData

end PermGroupBoolean.Q2fpf
