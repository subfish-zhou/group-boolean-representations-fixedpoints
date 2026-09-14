import PermGroupBoolean.Q2fpf.CommonPunctureZeroRelocation

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Routing data for sacrificed sources: either send them to the all-ones row,
or to a visible component representative already living in `BoolSeq n`. -/
inductive SacrificeRoute (n : ℕ) where
  | oneStar
  | component (value : BoolSeq n)

namespace SacrificeRoute

/-- Evaluate a route as its final target row. -/
def eval : SacrificeRoute n → BoolSeq n
  | .oneStar => BoolSeq.one
  | .component value => value

/-- Ambient action on routes: `oneStar` stays fixed; component labels act
componentwise. -/
def rightAct (r : SacrificeRoute n) (σ : Equiv.Perm (Fin n)) : SacrificeRoute n :=
  match r with
  | .oneStar => .oneStar
  | .component value => .component (value.rightAct σ)

@[simp] theorem eval_oneStar :
    (SacrificeRoute.oneStar : SacrificeRoute n).eval = BoolSeq.one := rfl

@[simp] theorem eval_component (value : BoolSeq n) :
    (SacrificeRoute.component value : SacrificeRoute n).eval = value := rfl

@[simp] theorem rightAct_oneStar (σ : Equiv.Perm (Fin n)) :
    (SacrificeRoute.oneStar : SacrificeRoute n).rightAct σ = .oneStar := rfl

@[simp] theorem rightAct_component (value : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (SacrificeRoute.component value).rightAct σ =
      SacrificeRoute.component (value.rightAct σ) := rfl

@[simp] theorem eval_rightAct
    (r : SacrificeRoute n) (σ : Equiv.Perm (Fin n)) :
    (r.rightAct σ).eval = (r.eval).rightAct σ := by
  cases r with
  | oneStar =>
      simp [rightAct, eval, PermGroupBoolean.Q2fpf.one_rightAct]
  | component value =>
      simp [rightAct, eval]

end SacrificeRoute

/-- Honest zero-storage component-coded sacrifice compiler input.

`compiledMap` literally keeps `p` on the safe domain `D` and uses a functional
route on the sacrificed domain `S`. The data enforces:

1. `zero_subset`: any zero row of `p` is sacrificed;
2. `retained_closed`: the retained graph `Γ(p|D)` stays inside `D`;
3. `route_closed`: sacrifice outputs stay inside `S`.

Hence the final functional graph splits into a retained block on `D` and a
sacrifice block on `S`, with no cross edges. -/
structure ComponentCodedSacrificeData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (p : BoolSeq n → BoolSeq n) where
  D : Set (BoolSeq n)
  S : Set (BoolSeq n)
  cover : ∀ A : BoolSeq n, A ∈ D ∨ A ∈ S
  D_S_disjoint : Disjoint D S
  zero_subset : ∀ A : BoolSeq n, p A = BoolSeq.zero → A ∈ S
  retained_closed : ∀ A : BoolSeq n, A ∈ D → p A ∈ D
  route : {A : BoolSeq n // A ∈ S} → SacrificeRoute n
  route_closed : ∀ z, (route z).eval ∈ S
  route_nonzero : ∀ z, (route z).eval ≠ BoolSeq.zero
  p_isGMap : IsGMap G p
  D_invariant : G ≤ relationStabilizer D
  S_invariant : G ≤ relationStabilizer S
  route_covariant :
    ∀ (σ : Equiv.Perm (Fin n)) (_hσ : σ ∈ G)
      (A : BoolSeq n) (hA : A ∈ S)
      (hAσ : A.rightAct σ ∈ S),
      route ⟨A.rightAct σ, hAσ⟩ =
        (route ⟨A, hA⟩).rightAct σ

namespace ComponentCodedSacrificeData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {p : BoolSeq n → BoolSeq n}
variable (d : ComponentCodedSacrificeData G p)

theorem mem_S_of_not_mem_D {A : BoolSeq n} (hD : A ∉ d.D) : A ∈ d.S := by
  rcases d.cover A with hA | hA
  · exact False.elim (hD hA)
  · exact hA

theorem not_mem_D_of_mem_S {A : BoolSeq n} (hS : A ∈ d.S) : A ∉ d.D := by
  intro hD
  exact (Set.disjoint_left.mp d.D_S_disjoint) hD hS

/-- Zero rows of `p` cannot occur on the retained side. -/
theorem p_ne_zero_of_mem_D {A : BoolSeq n} (hD : A ∈ d.D) :
    p A ≠ BoolSeq.zero := by
  intro hZero
  have hS : A ∈ d.S := d.zero_subset A hZero
  exact (Set.disjoint_left.mp d.D_S_disjoint) hD hS

def sacrificeSource {A : BoolSeq n} (hD : A ∉ d.D) : {B : BoolSeq n // B ∈ d.S} :=
  ⟨A, d.mem_S_of_not_mem_D hD⟩

/-- The literal zero-storage compiler: safe sources keep `p A`; sacrificed
sources are routed directly to their visible one-star/component targets. -/
noncomputable def compiledMap : BoolSeq n → BoolSeq n := by
  classical
  intro A
  exact
    if hD : A ∈ d.D then
      p A
    else
      (d.route (d.sacrificeSource hD)).eval

@[simp] theorem compiledMap_of_mem_D {A : BoolSeq n} (hD : A ∈ d.D) :
    d.compiledMap A = p A := by
  simp [compiledMap, hD]

@[simp] theorem compiledMap_of_not_mem_D {A : BoolSeq n} (hD : A ∉ d.D) :
    d.compiledMap A = (d.route (d.sacrificeSource hD)).eval := by
  simp [compiledMap, hD]

@[simp] theorem compiledMap_of_mem_S {A : BoolSeq n} (hS : A ∈ d.S) :
    d.compiledMap A = (d.route ⟨A, hS⟩).eval := by
  have hD : A ∉ d.D := d.not_mem_D_of_mem_S hS
  simp [compiledMap, sacrificeSource, hD]

theorem compiledMap_mem_D_of_mem_D {A : BoolSeq n} (hD : A ∈ d.D) :
    d.compiledMap A ∈ d.D := by
  simpa [d.compiledMap_of_mem_D hD] using d.retained_closed A hD

theorem compiledMap_mem_S_of_mem_S {A : BoolSeq n} (hS : A ∈ d.S) :
    d.compiledMap A ∈ d.S := by
  simpa [d.compiledMap_of_mem_S hS] using d.route_closed ⟨A, hS⟩

theorem compiledMap_ne_zero (A : BoolSeq n) :
    d.compiledMap A ≠ BoolSeq.zero := by
  by_cases hD : A ∈ d.D
  · simpa [d.compiledMap_of_mem_D hD] using d.p_ne_zero_of_mem_D hD
  · simpa [d.compiledMap_of_not_mem_D hD] using d.route_nonzero (d.sacrificeSource hD)

/-- The retained safe graph `Γ(p|D)`. -/
def retainedSafeGraph : Set (BoolSeq n × BoolSeq n) :=
  {q | q.1 ∈ d.D ∧ q.2 = p q.1}

@[simp] theorem mem_retainedSafeGraph {A B : BoolSeq n} :
    (A, B) ∈ d.retainedSafeGraph ↔ A ∈ d.D ∧ B = p A := Iff.rfl

theorem retainedSafeGraph_target_mem_D {A B : BoolSeq n}
    (hPair : (A, B) ∈ d.retainedSafeGraph) :
    B ∈ d.D := by
  rcases hPair with ⟨hAD, hB⟩
  have hAD' : A ∈ d.D := by
    simpa using hAD
  have hB' : B = p A := by
    simpa using hB
  have hClosed : p A ∈ d.D := d.retained_closed A hAD'
  simpa [hB'] using hClosed

theorem retainedSafeGraph_compiledMap_pair {A : BoolSeq n} (hD : A ∈ d.D) :
    (A, d.compiledMap A) ∈ d.retainedSafeGraph := by
  exact ⟨hD, d.compiledMap_of_mem_D hD⟩

theorem compiledMap_isGMap :
    IsGMap G d.compiledMap := by
  classical
  intro σ hσ A
  by_cases hD : A ∈ d.D
  · have hDσ : A.rightAct σ ∈ d.D := (d.D_invariant hσ A).1 hD
    simpa [compiledMap, hD, hDσ] using d.p_isGMap σ hσ A
  · have hS : A ∈ d.S := d.mem_S_of_not_mem_D hD
    have hSσ : A.rightAct σ ∈ d.S := (d.S_invariant hσ A).1 hS
    have hDσ : A.rightAct σ ∉ d.D := d.not_mem_D_of_mem_S hSσ
    have hRoute :
        d.route (d.sacrificeSource hDσ) =
          (d.route (d.sacrificeSource hD)).rightAct σ := by
      simpa [sacrificeSource] using d.route_covariant σ hσ A hS hSσ
    calc
      d.compiledMap (A.rightAct σ)
          = (d.route (d.sacrificeSource hDσ)).eval := by
              simp [compiledMap, hDσ]
      _ = ((d.route (d.sacrificeSource hD)).rightAct σ).eval := by
            rw [hRoute]
      _ = ((d.route (d.sacrificeSource hD)).eval).rightAct σ := by
            exact SacrificeRoute.eval_rightAct
              (d.route (d.sacrificeSource hD)) σ
      _ = (d.compiledMap A).rightAct σ := by
            rw [d.compiledMap_of_not_mem_D hD]

/-- The operational nowhere-zero `G`-map produced by the compiler data. -/
noncomputable def toNowhereZeroGMap : NowhereZeroGMap G where
  toFun := d.compiledMap
  isGMap := d.compiledMap_isGMap
  nowhereZero := d.compiledMap_ne_zero

end ComponentCodedSacrificeData

/-- Explicit coarse certificate carried by the final graph:
the sacrifice set `S` is preserved, and the retained graph `Γ(p|D)` is
preserved setwise. This says nothing about `p|S`. -/
structure CoarseCertificate
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ComponentCodedSacrificeData G p)
    (σ : Equiv.Perm (Fin n)) : Prop where
  preservesSacrifice : σ ∈ relationStabilizer d.S
  preservesRetainedGraph : σ ∈ graphStabIn ⊤ d.retainedSafeGraph

/-- Honest coarse-certificate exactness: inside the chosen ambient subgroup,
preserving `S` and `Γ(p|D)` already forces membership in `G`. -/
def HonestCoarseCertificateExactness
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ComponentCodedSacrificeData G p)
    (U : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ {σ : Equiv.Perm (Fin n)},
    σ ∈ U →
    CoarseCertificate d σ →
    σ ∈ G

/-- First decoder layer: from a symmetry of the compiled map, recover the
visible sacrifice component `S`. -/
structure ComponentVisibilityDecoder
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ComponentCodedSacrificeData G p) where
  componentVisibility :
    ∀ {σ : Equiv.Perm (Fin n)},
      σ ∈ Sym d.compiledMap →
      σ ∈ relationStabilizer d.S

/-- Second decoder layer: from final symmetry plus visibility of `S`, recover
preservation of the retained safe graph `Γ(p|D)`. -/
structure SafeGraphRecoveryDecoder
    {G : Subgroup (Equiv.Perm (Fin n))}
    {p : BoolSeq n → BoolSeq n}
    (d : ComponentCodedSacrificeData G p) where
  safeGraphRecovery :
    ∀ {σ : Equiv.Perm (Fin n)},
      σ ∈ Sym d.compiledMap →
      σ ∈ relationStabilizer d.S →
      σ ∈ graphStabIn ⊤ d.retainedSafeGraph

namespace ComponentCodedSacrificeData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {p : BoolSeq n → BoolSeq n}
variable (d : ComponentCodedSacrificeData G p)

theorem Sym_compiledMap_eq
    (U : Subgroup (Equiv.Perm (Fin n)))
    (hAmbient : Sym d.compiledMap ≤ U)
    (visibility : ComponentVisibilityDecoder d)
    (recovery : SafeGraphRecoveryDecoder d)
    (hExact : HonestCoarseCertificateExactness d U) :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσU : σ ∈ U := hAmbient hσ
    have hS : σ ∈ relationStabilizer d.S :=
      visibility.componentVisibility hσ
    have hΓ : σ ∈ graphStabIn ⊤ d.retainedSafeGraph :=
      recovery.safeGraphRecovery hσ hS
    exact hExact hσU ⟨hS, hΓ⟩
  · exact IsGMap.le_Sym d.compiledMap_isGMap

theorem exists_exactNowhereZeroGMapConditional
    (U : Subgroup (Equiv.Perm (Fin n)))
    (hAmbient : Sym d.compiledMap ≤ U)
    (visibility : ComponentVisibilityDecoder d)
    (recovery : SafeGraphRecoveryDecoder d)
    (hExact : HonestCoarseCertificateExactness d U) :
    ∃ t : NowhereZeroGMap G, Sym t.toFun = G := by
  refine ⟨d.toNowhereZeroGMap, ?_⟩
  simpa [toNowhereZeroGMap] using
    d.Sym_compiledMap_eq U hAmbient visibility recovery hExact

theorem toFPFRepresentableConditional
    (U : Subgroup (Equiv.Perm (Fin n)))
    (hAmbient : Sym d.compiledMap ≤ U)
    (visibility : ComponentVisibilityDecoder d)
    (recovery : SafeGraphRecoveryDecoder d)
    (hExact : HonestCoarseCertificateExactness d U) :
    FPFRepresentable G := by
  exact (fpfRepresentable_iff_exists_exact_nowhereZeroGMap G).2
    (d.exists_exactNowhereZeroGMapConditional U hAmbient visibility recovery hExact)

end ComponentCodedSacrificeData

theorem fpfRepresentable_of_commonPuncture_componentCodedSacrificeConditional
    {G : Subgroup (Equiv.Perm (Fin n))}
    (f : BoolSeq n → BoolSeq n)
    (d :
      ComponentCodedSacrificeData
        G (commonPunctureTransform f))
    (U : Subgroup (Equiv.Perm (Fin n)))
    (hAmbient : Sym d.compiledMap ≤ U)
    (visibility : ComponentVisibilityDecoder d)
    (recovery : SafeGraphRecoveryDecoder d)
    (hExact : HonestCoarseCertificateExactness d U) :
    FPFRepresentable G := by
  exact d.toFPFRepresentableConditional U hAmbient visibility recovery hExact

end PermGroupBoolean.Q2fpf
