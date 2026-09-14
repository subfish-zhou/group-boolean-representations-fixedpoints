import PermGroupBoolean.Q2fpf.ComplementPairCollisionCycle
import PermGroupBoolean.Q2fpf.LowerShadowStorage
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open LowerShadowStorage

variable {n : ℕ}

/-- Strict low-rank orientation predicate used to decode collision loop/complement
bit intrinsically from the final map output. -/
def strictLow (y : BoolSeq n) : Prop :=
  2 * rank y < n

@[simp] theorem strictLow_rightAct_iff (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    strictLow (x.rightAct σ) ↔ strictLow x := by
  unfold strictLow
  constructor <;> intro h <;> simpa only [rank_rightAct] using h

/-- Canonical core-priority partition slices for one source map `f`. -/
def offCoreZeroSlice (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ collisionCore f ∧ f x = BoolSeq.zero}

def offCoreOneSlice (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ collisionCore f ∧ f x = BoolSeq.one}

def offCoreGoodDiscrepancySource (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ collisionCore f ∧
      f x ≠ BoolSeq.zero ∧
      f x ≠ BoolSeq.one ∧
      f x ≠ x ∧
      f x ≠ x.complement}

/-- Intrinsic readout slices from a compiled map `u`: all off-core channels are
read through final-visible non-coherence (`¬ pairCoherence`) to avoid endpoint
overlap with the collision core. -/
def intrinsicOffCoreZeroSlice (u : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ pairCoherenceLocus u ∧ u x = BoolSeq.zero}

def intrinsicOffCoreOneSlice (u : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∉ pairCoherenceLocus u ∧ u x = BoolSeq.one}

def intrinsicOffCoreGoodDiscrepancySource (u : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n) :=
  {x | x ∉ pairCoherenceLocus u ∧
      u x ≠ BoolSeq.zero ∧
      u x ≠ BoolSeq.one ∧
      u x ≠ x ∧
      u x ≠ x.complement}

def intrinsicOffCoreGoodDiscrepancyGraph (u : BoolSeq n → BoolSeq n) :
    Set (BoolSeq n × BoolSeq n) :=
  {p | p.1 ∈ intrinsicOffCoreGoodDiscrepancySource u ∧ p.2 = u p.1}

/-- Coherent + strict-low tag used as the intrinsic loop bit readout. -/
def intrinsicLoopTag (u : BoolSeq n → BoolSeq n) (x : BoolSeq n) : Prop :=
  x ∈ pairCoherenceLocus u ∧ strictLow (u x)

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

theorem rank_complement (x : BoolSeq n) :
    rank x.complement = n - rank x := by
  unfold rank
  simpa [BoolSeq.lambda_complement] using (Finset.card_compl (s := x.lambda))

theorem not_strictLow_complement_of_strictLow
    (x : BoolSeq n) (hLow : strictLow x) :
    ¬ strictLow x.complement := by
  intro hLowComp
  have h1 : 2 * rank x < n := hLow
  have h2' : 2 * rank x.complement < n := hLowComp
  have h2 : 2 * (n - rank x) < n := by
    rw [rank_complement (n := n) x] at h2'
    simpa using h2'
  omega

/-- Honest intrinsic tri-component conditional compiler data for one source map
`f`: only physical input-side conditions; no decoder/rollback/symmetry oracle
fields are stored. -/
structure TriComponentIntrinsicRollbackCompilerData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  core_complement_saturated :
    ∀ x : BoolSeq n, x ∈ collisionCore f ↔ x.complement ∈ collisionCore f
  router : BoolSeq n → BoolSeq n
  router_isGMap : IsGMap G router
  router_complement :
    ∀ x : BoolSeq n, router x.complement = router x
  router_not_samePair :
    ∀ x : BoolSeq n, x ∈ collisionCore f → ¬ SameComplementPair x (router x)
  router_strictLow :
    ∀ x : BoolSeq n, x ∈ collisionCore f → strictLow (router x)
  router_nonzero :
    ∀ x : BoolSeq n, x ∈ collisionCore f → router x ≠ BoolSeq.zero
  offCore_incoherent :
    ∀ x : BoolSeq n, x ∉ collisionCore f →
      ¬ SameComplementPair (f x) (f x.complement)

namespace TriComponentIntrinsicRollbackCompilerData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable (d : TriComponentIntrinsicRollbackCompilerData (n := n) G f)

/-- Intrinsic tri-component compiled map:
collision uses router with loop/complement bit from `f`;
off-core keeps `f` literally. -/
noncomputable def compiledMap
    (d : TriComponentIntrinsicRollbackCompilerData (n := n) G f) :
    BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : x ∈ collisionCore f then
      if hFix : f x = x then d.router x else (d.router x).complement
    else
      f x

@[simp] theorem compiledMap_of_not_mem_collisionCore
    {x : BoolSeq n} (hx : x ∉ collisionCore f) :
    d.compiledMap x = f x := by
  simp [compiledMap, hx]

@[simp] theorem compiledMap_of_mem_collisionCore_of_fixed
    {x : BoolSeq n} (hx : x ∈ collisionCore f) (hFix : f x = x) :
    d.compiledMap x = d.router x := by
  simp [compiledMap, hx, hFix]

@[simp] theorem compiledMap_of_mem_collisionCore_of_nonfixed
    {x : BoolSeq n} (hx : x ∈ collisionCore f) (hFix : f x ≠ x) :
    d.compiledMap x = (d.router x).complement := by
  simp [compiledMap, hx, hFix]

theorem router_ne_source_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    d.router x ≠ x := by
  intro hEq
  exact (d.router_not_samePair x hx) (Or.inl hEq)

theorem router_ne_source_complement_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    d.router x ≠ x.complement := by
  intro hEq
  exact (d.router_not_samePair x hx) (Or.inr hEq)

theorem collisionCore_rightAct_iff
    (d : TriComponentIntrinsicRollbackCompilerData (n := n) G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) (x : BoolSeq n) :
    x ∈ collisionCore f ↔ x.rightAct σ ∈ collisionCore f :=
  collisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x

theorem compiledMap_isGMap :
    IsGMap G d.compiledMap := by
  intro σ hσ x
  have hCoreIff : x ∈ collisionCore f ↔ x.rightAct σ ∈ collisionCore f :=
    d.collisionCore_rightAct_iff hσ x
  by_cases hxCore : x ∈ collisionCore f
  · have hxσCore : x.rightAct σ ∈ collisionCore f := hCoreIff.1 hxCore
    by_cases hFix : f x = x
    · have hFixσ : f (x.rightAct σ) = x.rightAct σ := by
        calc
          f (x.rightAct σ) = (f x).rightAct σ := d.isGMap_f σ hσ x
          _ = x.rightAct σ := by simpa [hFix]
      rw [d.compiledMap_of_mem_collisionCore_of_fixed hxσCore hFixσ,
        d.compiledMap_of_mem_collisionCore_of_fixed hxCore hFix]
      exact d.router_isGMap σ hσ x
    · have hFixσ : f (x.rightAct σ) ≠ x.rightAct σ := by
        intro hFixσ
        apply hFix
        apply rightAct_injective σ
        calc
          (f x).rightAct σ = f (x.rightAct σ) := (d.isGMap_f σ hσ x).symm
          _ = x.rightAct σ := hFixσ
      rw [d.compiledMap_of_mem_collisionCore_of_nonfixed hxσCore hFixσ,
        d.compiledMap_of_mem_collisionCore_of_nonfixed hxCore hFix]
      calc
        (d.router (x.rightAct σ)).complement
            = ((d.router x).rightAct σ).complement := by
                rw [d.router_isGMap σ hσ x]
        _ = ((d.router x).complement).rightAct σ := by
              rw [complement_rightAct]
  · have hxσCore : x.rightAct σ ∉ collisionCore f := by
      intro hxσCore
      exact hxCore (hCoreIff.2 hxσCore)
    rw [d.compiledMap_of_not_mem_collisionCore hxσCore,
      d.compiledMap_of_not_mem_collisionCore hxCore]
    exact d.isGMap_f σ hσ x

theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hxCore : x ∈ collisionCore f
  · by_cases hFix : f x = x
    · rw [d.compiledMap_of_mem_collisionCore_of_fixed hxCore hFix]
      exact d.router_ne_source_of_mem_collisionCore hxCore
    · rw [d.compiledMap_of_mem_collisionCore_of_nonfixed hxCore hFix]
      intro hEq
      have hRouter : d.router x = x.complement := by
        have := congrArg BoolSeq.complement hEq
        simpa using this
      exact (d.router_ne_source_complement_of_mem_collisionCore hxCore) hRouter
  · rw [d.compiledMap_of_not_mem_collisionCore hxCore]
    intro hFix
    exact hxCore (Or.inl hFix)

theorem mem_pairCoherenceLocus_compiledMap_of_mem_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    x ∈ pairCoherenceLocus d.compiledMap := by
  have hxComp : x.complement ∈ collisionCore f :=
    (d.core_complement_saturated x).1 hx
  by_cases hFix : f x = x
  · by_cases hFixComp : f x.complement = x.complement
    · exact Or.inl <| by
        calc
          d.compiledMap x.complement
              = d.router x.complement :=
                d.compiledMap_of_mem_collisionCore_of_fixed hxComp hFixComp
          _ = d.router x := d.router_complement x
          _ = d.compiledMap x := by
                rw [d.compiledMap_of_mem_collisionCore_of_fixed hx hFix]
    · exact Or.inr <| by
        calc
          d.compiledMap x.complement
              = (d.router x.complement).complement :=
                d.compiledMap_of_mem_collisionCore_of_nonfixed hxComp hFixComp
          _ = (d.router x).complement := by rw [d.router_complement x]
          _ = (d.compiledMap x).complement := by
                rw [d.compiledMap_of_mem_collisionCore_of_fixed hx hFix]
  · by_cases hFixComp : f x.complement = x.complement
    · exact Or.inr <| by
        calc
          d.compiledMap x.complement
              = d.router x.complement :=
                d.compiledMap_of_mem_collisionCore_of_fixed hxComp hFixComp
          _ = d.router x := d.router_complement x
          _ = (d.compiledMap x).complement := by
                calc
                  d.router x = ((d.router x).complement).complement := by
                    simp
                  _ = (d.compiledMap x).complement := by
                    simp [d.compiledMap_of_mem_collisionCore_of_nonfixed hx hFix]
    · exact Or.inl <| by
        calc
          d.compiledMap x.complement
              = (d.router x.complement).complement :=
                d.compiledMap_of_mem_collisionCore_of_nonfixed hxComp hFixComp
          _ = (d.router x).complement := by rw [d.router_complement x]
          _ = d.compiledMap x := by
                rw [d.compiledMap_of_mem_collisionCore_of_nonfixed hx hFix]

theorem not_mem_pairCoherenceLocus_compiledMap_of_not_mem_collisionCore
    {x : BoolSeq n} (hx : x ∉ collisionCore f) :
    x ∉ pairCoherenceLocus d.compiledMap := by
  intro hxPair
  have hxComp : x.complement ∉ collisionCore f := by
    intro hxComp
    exact hx ((d.core_complement_saturated x).2 hxComp)
  have hSame :
      SameComplementPair (f x) (f x.complement) := by
    simpa [pairCoherenceLocus,
      d.compiledMap_of_not_mem_collisionCore hx,
      d.compiledMap_of_not_mem_collisionCore hxComp] using hxPair
  exact d.offCore_incoherent x hx hSame

theorem pairCoherenceLocus_compiledMap_eq_collisionCore :
    pairCoherenceLocus d.compiledMap = collisionCore f := by
  ext x
  constructor
  · intro hxPair
    by_cases hxCore : x ∈ collisionCore f
    · exact hxCore
    · exact False.elim
        ((d.not_mem_pairCoherenceLocus_compiledMap_of_not_mem_collisionCore hxCore) hxPair)
  · intro hxCore
    exact d.mem_pairCoherenceLocus_compiledMap_of_mem_collisionCore hxCore

theorem intrinsicLoopTag_compiledMap_iff_fixed_on_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) :
    intrinsicLoopTag d.compiledMap x ↔ f x = x := by
  constructor
  · rintro ⟨hxPair, hLow⟩
    by_cases hFix : f x = x
    · exact hFix
    · have hLowComp : strictLow (d.router x).complement := by
        simpa [d.compiledMap_of_mem_collisionCore_of_nonfixed hx hFix] using hLow
      exact False.elim
        ((not_strictLow_complement_of_strictLow (d.router x)
          (d.router_strictLow x hx)) hLowComp)
  · intro hFix
    refine ⟨?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hx
    · simpa [d.compiledMap_of_mem_collisionCore_of_fixed hx hFix] using d.router_strictLow x hx

theorem not_intrinsicLoopTag_compiledMap_of_complement_bit_on_collisionCore
    {x : BoolSeq n} (hx : x ∈ collisionCore f) (hFix : f x ≠ x) :
    ¬ intrinsicLoopTag d.compiledMap x := by
  intro hTag
  exact hFix ((d.intrinsicLoopTag_compiledMap_iff_fixed_on_collisionCore hx).1 hTag)

theorem intrinsicOffCoreZeroSlice_compiledMap_eq :
    intrinsicOffCoreZeroSlice d.compiledMap = offCoreZeroSlice f := by
  ext x
  constructor
  · rintro ⟨hxOut, hxZero⟩
    refine ⟨?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxOut
    · have hxCore : x ∉ collisionCore f := by
        simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxOut
      simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hxZero
  · rintro ⟨hxCore, hxZero⟩
    refine ⟨?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxCore
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hxZero

theorem intrinsicOffCoreOneSlice_compiledMap_eq :
    intrinsicOffCoreOneSlice d.compiledMap = offCoreOneSlice f := by
  ext x
  constructor
  · rintro ⟨hxOut, hxOne⟩
    refine ⟨?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxOut
    · have hxCore : x ∉ collisionCore f := by
        simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxOut
      simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hxOne
  · rintro ⟨hxCore, hxOne⟩
    refine ⟨?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxCore
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hxOne

theorem intrinsicOffCoreGoodDiscrepancySource_compiledMap_eq :
    intrinsicOffCoreGoodDiscrepancySource d.compiledMap = offCoreGoodDiscrepancySource f := by
  ext x
  constructor
  · rintro ⟨hxOut, h0, h1, hLoop, hComp⟩
    have hxCore : x ∉ collisionCore f := by
      simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxOut
    refine ⟨hxCore, ?_, ?_, ?_, ?_⟩
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using h0
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using h1
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hLoop
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hComp
  · rintro ⟨hxCore, h0, h1, hLoop, hComp⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxCore
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using h0
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using h1
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hLoop
    · simpa [d.compiledMap_of_not_mem_collisionCore hxCore] using hComp

theorem intrinsicOffCoreGoodDiscrepancyGraph_compiledMap_eq :
    intrinsicOffCoreGoodDiscrepancyGraph d.compiledMap =
      {p | p.1 ∈ offCoreGoodDiscrepancySource f ∧ p.2 = f p.1} := by
  ext p
  constructor
  · rintro ⟨hpSrc, hpOut⟩
    exact ⟨by
      simpa [d.intrinsicOffCoreGoodDiscrepancySource_compiledMap_eq] using hpSrc,
      by
        rcases (d.intrinsicOffCoreGoodDiscrepancySource_compiledMap_eq ▸ hpSrc) with
          ⟨hpCore, -, -, -, -⟩
        simpa [d.compiledMap_of_not_mem_collisionCore hpCore] using hpOut⟩
  · rintro ⟨hpSrc, hpOut⟩
    refine ⟨?_, ?_⟩
    · simpa [d.intrinsicOffCoreGoodDiscrepancySource_compiledMap_eq] using hpSrc
    · rcases hpSrc with ⟨hpCore, -, -, -, -⟩
      simpa [d.compiledMap_of_not_mem_collisionCore hpCore] using hpOut

/-- Namespace-level intrinsic rollback: uses only final-visible coherence,
strict-low orientation and final map values. -/
noncomputable def intrinsicRollback (u : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx : x ∈ pairCoherenceLocus u then
      if strictLow (u x) then x else x.complement
    else
      u x

@[simp] theorem intrinsicRollback_of_not_mem_pairCoherence
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∉ pairCoherenceLocus u) :
    intrinsicRollback u x = u x := by
  simp [intrinsicRollback, hx]

@[simp] theorem intrinsicRollback_of_mem_pairCoherence_of_strictLow
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus u) (hLow : strictLow (u x)) :
    intrinsicRollback u x = x := by
  simp [intrinsicRollback, hx, hLow]

@[simp] theorem intrinsicRollback_of_mem_pairCoherence_of_not_strictLow
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ pairCoherenceLocus u) (hLow : ¬ strictLow (u x)) :
    intrinsicRollback u x = x.complement := by
  simp [intrinsicRollback, hx, hLow]

theorem strictLow_apply_rightAct_iff_of_mem_Sym
    {u : BoolSeq n → BoolSeq n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u) (x : BoolSeq n) :
    strictLow (u (x.rightAct σ)) ↔ strictLow (u x) := by
  calc
    strictLow (u (x.rightAct σ))
        ↔ strictLow ((u x).rightAct σ) := by simpa [hσ x]
    _ ↔ strictLow (u x) := strictLow_rightAct_iff (u x) σ

theorem intrinsicRollback_rightAct_of_mem_Sym
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    (x : BoolSeq n) :
    intrinsicRollback u (x.rightAct σ) =
      (intrinsicRollback u x).rightAct σ := by
  have hPairIff :
      x ∈ pairCoherenceLocus u ↔ x.rightAct σ ∈ pairCoherenceLocus u :=
    pairCoherenceLocus_mem_iff_rightAct_mem_of_mem_Sym (u := u) hσ x
  have hLowIff :
      strictLow (u (x.rightAct σ)) ↔ strictLow (u x) :=
    strictLow_apply_rightAct_iff_of_mem_Sym (n := n) hσ x
  by_cases hxPair : x ∈ pairCoherenceLocus u
  · have hxσPair : x.rightAct σ ∈ pairCoherenceLocus u := hPairIff.1 hxPair
    by_cases hLow : strictLow (u x)
    · have hLowσ : strictLow (u (x.rightAct σ)) := hLowIff.2 hLow
      rw [intrinsicRollback_of_mem_pairCoherence_of_strictLow hxσPair hLowσ,
        intrinsicRollback_of_mem_pairCoherence_of_strictLow hxPair hLow]
    · have hLowσ : ¬ strictLow (u (x.rightAct σ)) := by
        intro hLowσ
        exact hLow (hLowIff.1 hLowσ)
      rw [intrinsicRollback_of_mem_pairCoherence_of_not_strictLow hxσPair hLowσ,
        intrinsicRollback_of_mem_pairCoherence_of_not_strictLow hxPair hLow]
      simpa [complement_rightAct]
  · have hxσPair : x.rightAct σ ∉ pairCoherenceLocus u := by
      intro hxσPair
      exact hxPair (hPairIff.2 hxσPair)
    rw [intrinsicRollback_of_not_mem_pairCoherence hxσPair,
      intrinsicRollback_of_not_mem_pairCoherence hxPair]
    exact hσ x

theorem intrinsicRollback_compiledMap_eq_original :
    intrinsicRollback d.compiledMap = f := by
  funext x
  by_cases hxCore : x ∈ collisionCore f
  · have hxPair : x ∈ pairCoherenceLocus d.compiledMap := by
      simpa [d.pairCoherenceLocus_compiledMap_eq_collisionCore] using hxCore
    by_cases hFix : f x = x
    · have hLow : strictLow (d.compiledMap x) := by
        simpa [d.compiledMap_of_mem_collisionCore_of_fixed hxCore hFix] using
          d.router_strictLow x hxCore
      rw [intrinsicRollback_of_mem_pairCoherence_of_strictLow hxPair hLow]
      exact hFix.symm
    · have hLowComp : ¬ strictLow (d.compiledMap x) := by
        have hLowRouter : strictLow (d.router x) := d.router_strictLow x hxCore
        have hNot : ¬ strictLow (d.router x).complement :=
          not_strictLow_complement_of_strictLow (d.router x) hLowRouter
        simpa [d.compiledMap_of_mem_collisionCore_of_nonfixed hxCore hFix] using hNot
      have hComp : f x = x.complement :=
        eq_complement_of_mem_collisionCore_of_ne_fixed hxCore hFix
      rw [intrinsicRollback_of_mem_pairCoherence_of_not_strictLow hxPair hLowComp]
      exact hComp.symm
  · have hxPair : x ∉ pairCoherenceLocus d.compiledMap := by
      exact d.not_mem_pairCoherenceLocus_compiledMap_of_not_mem_collisionCore hxCore
    rw [intrinsicRollback_of_not_mem_pairCoherence hxPair,
      d.compiledMap_of_not_mem_collisionCore hxCore]

theorem mem_Sym_original_of_mem_Sym_compiledMap
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym f := by
  intro x
  have hRollback : intrinsicRollback d.compiledMap = f :=
    d.intrinsicRollback_compiledMap_eq_original
  calc
    f (x.rightAct σ)
        = intrinsicRollback d.compiledMap (x.rightAct σ) := by
            simpa [hRollback]
    _ = (intrinsicRollback d.compiledMap x).rightAct σ :=
          intrinsicRollback_rightAct_of_mem_Sym (n := n) hσ x
    _ = (f x).rightAct σ := by
          simpa [hRollback]

theorem Sym_compiledMap_le_original :
    Sym d.compiledMap ≤ Sym f := by
  intro σ hσ
  exact d.mem_Sym_original_of_mem_Sym_compiledMap hσ

theorem Sym_compiledMap_eq
    (hSymf : Sym f = G) :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσf : σ ∈ Sym f := d.mem_Sym_original_of_mem_Sym_compiledMap hσ
    simpa [hSymf] using hσf
  · exact IsGMap.le_Sym d.compiledMap_isGMap

theorem toFPFRepresentable
    (d : TriComponentIntrinsicRollbackCompilerData (n := n) G f)
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  exact ⟨d.compiledMap, d.Sym_compiledMap_eq hSymf, d.compiledMap_fixedPointFree⟩

end TriComponentIntrinsicRollbackCompilerData

end PermGroupBoolean.Q2fpf
