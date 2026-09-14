import PermGroupBoolean.Q2fpf.HalfComplementPairRollback
import PermGroupBoolean.Q2fpf.EndpointNormalization
import PermGroupBoolean.Q2fpf.PrimitiveRelationClosure
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

variable {n : ℕ}

/-- Complement-pair rows whose two endpoints are both collision rows. -/
def bothCollisionCore (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∈ collisionCore f ∧ x.complement ∈ collisionCore f}

/-- Non-endpoint both-halves collision rows. -/
def nonendpointBothCollisionCore (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∈ bothCollisionCore f ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one}

/-- Non-endpoint half-collision owners. -/
def nonendpointHalfCollisionCore (f : BoolSeq n → BoolSeq n) : Set (BoolSeq n) :=
  {x | x ∈ halfCollisionCore f ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one}

@[simp] theorem mem_bothCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ bothCollisionCore f ↔
      x ∈ collisionCore f ∧ x.complement ∈ collisionCore f :=
  Iff.rfl

@[simp] theorem mem_nonendpointBothCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ nonendpointBothCollisionCore f ↔
      x ∈ bothCollisionCore f ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one :=
  Iff.rfl

@[simp] theorem mem_nonendpointHalfCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n} :
    x ∈ nonendpointHalfCollisionCore f ↔
      x ∈ halfCollisionCore f ∧ x ≠ BoolSeq.zero ∧ x ≠ BoolSeq.one :=
  Iff.rfl

private theorem rightAct_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : BoolSeq n => x.rightAct σ) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (σ.symm i)
  simpa [BoolSeq.rightAct] using h

theorem complement_eq_one_iff (x : BoolSeq n) :
    x.complement = BoolSeq.one ↔ x = BoolSeq.zero := by
  constructor
  · intro h
    have h' := congrArg BoolSeq.complement h
    simpa using h'
  · intro h
    simpa [h]

theorem complement_ne_zero_of_ne_one {x : BoolSeq n} (hx : x ≠ BoolSeq.one) :
    x.complement ≠ BoolSeq.zero := by
  intro h
  exact hx ((complement_eq_zero_iff x).1 h)

theorem complement_ne_one_of_ne_zero {x : BoolSeq n} (hx : x ≠ BoolSeq.zero) :
    x.complement ≠ BoolSeq.one := by
  intro h
  exact hx ((complement_eq_one_iff x).1 h)

theorem complement_nonendpoint {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    x.complement ≠ BoolSeq.zero ∧ x.complement ≠ BoolSeq.one := by
  exact ⟨complement_ne_zero_of_ne_one hx1, complement_ne_one_of_ne_zero hx0⟩

private theorem complement_not_mem_halfCollisionCore
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ halfCollisionCore f) :
    x.complement ∉ halfCollisionCore f := by
  intro hxComp
  exact hx.2 hxComp.1

theorem bothCollisionCore_complement
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ bothCollisionCore f) :
    x.complement ∈ bothCollisionCore f := by
  refine ⟨hx.2, ?_⟩
  simpa using hx.1

theorem bothCollisionCore_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ bothCollisionCore f ↔ x.rightAct σ ∈ bothCollisionCore f := by
  constructor
  · rintro ⟨hx, hxComp⟩
    refine ⟨(collisionCore_rightAct_iff_of_isGMap hGmap hσ x).1 hx, ?_⟩
    simpa [complement_rightAct] using
      (collisionCore_rightAct_iff_of_isGMap hGmap hσ x.complement).1 hxComp
  · rintro ⟨hx, hxComp⟩
    refine ⟨(collisionCore_rightAct_iff_of_isGMap hGmap hσ x).2 hx, ?_⟩
    have hBack :=
      (collisionCore_rightAct_iff_of_isGMap hGmap hσ x.complement).2 ?_
    · simpa using hBack
    simpa [complement_rightAct] using hxComp

theorem nonendpointBothCollisionCore_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ nonendpointBothCollisionCore f ↔ x.rightAct σ ∈ nonendpointBothCollisionCore f := by
  constructor
  · rintro ⟨hxBoth, hx0, hx1⟩
    refine ⟨(bothCollisionCore_rightAct_iff_of_isGMap hGmap hσ x).1 hxBoth, ?_, ?_⟩
    · intro h0
      exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
    · intro h1
      exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
  · rintro ⟨hxBoth, hx0, hx1⟩
    refine ⟨(bothCollisionCore_rightAct_iff_of_isGMap hGmap hσ x).2 hxBoth, ?_, ?_⟩
    · intro h0
      have : x.rightAct σ = BoolSeq.zero := by simpa [h0]
      exact hx0 this
    · intro h1
      have : x.rightAct σ = BoolSeq.one := by simpa [h1]
      exact hx1 this

theorem nonendpointHalfCollisionCore_rightAct_iff_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    x ∈ nonendpointHalfCollisionCore f ↔ x.rightAct σ ∈ nonendpointHalfCollisionCore f := by
  constructor
  · rintro ⟨hxHalf, hx0, hx1⟩
    refine ⟨(halfCollisionCore_rightAct_iff_of_isGMap hGmap hσ x).1 hxHalf, ?_, ?_⟩
    · intro h0
      exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
    · intro h1
      exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
  · rintro ⟨hxHalf, hx0, hx1⟩
    refine ⟨(halfCollisionCore_rightAct_iff_of_isGMap hGmap hσ x).2 hxHalf, ?_, ?_⟩
    · intro h0
      have : x.rightAct σ = BoolSeq.zero := by simpa [h0]
      exact hx0 this
    · intro h1
      have : x.rightAct σ = BoolSeq.one := by simpa [h1]
      exact hx1 this

/-- The three literal physical labels available off endpoints. -/
inductive ComplementLabel
  | Z
  | O
  | C
  deriving DecidableEq, Repr, Fintype

namespace ComplementLabel

/-- Evaluate a physical label at source row `x`. -/
def eval (x : BoolSeq n) : ComplementLabel → BoolSeq n
  | Z => BoolSeq.zero
  | O => BoolSeq.one
  | C => x.complement

@[simp] theorem eval_Z (x : BoolSeq n) : eval x Z = BoolSeq.zero := rfl
@[simp] theorem eval_O (x : BoolSeq n) : eval x O = BoolSeq.one := rfl
@[simp] theorem eval_C (x : BoolSeq n) : eval x C = x.complement := rfl

theorem eval_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n))
    (ℓ : ComplementLabel) :
    eval (x.rightAct σ) ℓ = (eval x ℓ).rightAct σ := by
  cases ℓ <;> simp [eval, complement_rightAct]

theorem eval_ne_source [NeZero n]
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (ℓ : ComplementLabel) :
    eval x ℓ ≠ x := by
  cases ℓ
  · simpa [eval] using hx0.symm
  · simpa [eval] using hx1.symm
  · simpa [eval] using complement_ne_self (n := n) x

end ComplementLabel

/-- The six undirected physical patterns on a non-endpoint complement pair. -/
inductive PhysicalPattern
  | ZZ
  | OO
  | CC
  | ZO
  | ZC
  | OC
  deriving DecidableEq, Repr, Fintype

namespace PhysicalPattern

/-- Diagonal patterns use the same label on both endpoints. -/
def IsDiagonal : PhysicalPattern → Prop
  | ZZ | OO | CC => True
  | ZO | ZC | OC => False

/-- Asymmetric patterns use two distinct labels. -/
def IsAsymmetric (p : PhysicalPattern) : Prop :=
  ¬ p.IsDiagonal

@[simp] theorem isDiagonal_ZZ : PhysicalPattern.ZZ.IsDiagonal := trivial
@[simp] theorem isDiagonal_OO : PhysicalPattern.OO.IsDiagonal := trivial
@[simp] theorem isDiagonal_CC : PhysicalPattern.CC.IsDiagonal := trivial
@[simp] theorem not_isDiagonal_ZO : ¬ PhysicalPattern.ZO.IsDiagonal := by simp [IsDiagonal]
@[simp] theorem not_isDiagonal_ZC : ¬ PhysicalPattern.ZC.IsDiagonal := by simp [IsDiagonal]
@[simp] theorem not_isDiagonal_OC : ¬ PhysicalPattern.OC.IsDiagonal := by simp [IsDiagonal]

theorem exhaustive (p : PhysicalPattern) :
    p = ZZ ∨ p = OO ∨ p = CC ∨ p = ZO ∨ p = ZC ∨ p = OC := by
  cases p <;> simp

end PhysicalPattern

/-- Unoriented classification of the two endpoint labels. -/
def classifyPhysicalPattern :
    ComplementLabel → ComplementLabel → PhysicalPattern
  | .Z, .Z => .ZZ
  | .O, .O => .OO
  | .C, .C => .CC
  | .Z, .O => .ZO
  | .O, .Z => .ZO
  | .Z, .C => .ZC
  | .C, .Z => .ZC
  | .O, .C => .OC
  | .C, .O => .OC

theorem classifyPhysicalPattern_comm
    (ℓ₁ ℓ₂ : ComplementLabel) :
    classifyPhysicalPattern ℓ₁ ℓ₂ =
      classifyPhysicalPattern ℓ₂ ℓ₁ := by
  cases ℓ₁ <;> cases ℓ₂ <;> rfl

theorem classifyPhysicalPattern_exhaustive
    (ℓ₁ ℓ₂ : ComplementLabel) :
    classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.ZZ ∨
      classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.OO ∨
      classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.CC ∨
      classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.ZO ∨
      classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.ZC ∨
      classifyPhysicalPattern ℓ₁ ℓ₂ = PhysicalPattern.OC := by
  cases ℓ₁ <;> cases ℓ₂ <;> simp [classifyPhysicalPattern]

theorem classifyPhysicalPattern_diagonal_iff
    (ℓ₁ ℓ₂ : ComplementLabel) :
    (classifyPhysicalPattern ℓ₁ ℓ₂).IsDiagonal ↔ ℓ₁ = ℓ₂ := by
  cases ℓ₁ <;> cases ℓ₂ <;> simp [classifyPhysicalPattern, PhysicalPattern.IsDiagonal]

theorem classifyPhysicalPattern_asymmetric_iff
    (ℓ₁ ℓ₂ : ComplementLabel) :
    (classifyPhysicalPattern ℓ₁ ℓ₂).IsAsymmetric ↔ ℓ₁ ≠ ℓ₂ := by
  simp [PhysicalPattern.IsAsymmetric, classifyPhysicalPattern_diagonal_iff]

theorem diagonalPattern_capacity_ge_two :
    2 ≤ ({PhysicalPattern.ZZ, PhysicalPattern.OO, PhysicalPattern.CC} : Finset PhysicalPattern).card := by
  decide

theorem asymmetricPattern_capacity_ge_one :
    1 ≤ ({PhysicalPattern.ZO, PhysicalPattern.ZC, PhysicalPattern.OC} : Finset PhysicalPattern).card := by
  decide

/-- The four rooted source states on one both-halves complement pair. -/
inductive BothSourceState
  | II
  | IC
  | CI
  | CC
  deriving DecidableEq, Repr, Fintype

namespace BothSourceState

/-- Swap the root from `x` to `xᶜ`. -/
def flip : BothSourceState → BothSourceState
  | II => II
  | IC => CI
  | CI => IC
  | CC => CC

@[simp] theorem flip_flip (s : BothSourceState) : s.flip.flip = s := by
  cases s <;> rfl

/-- Row value recovered from a rooted source state. -/
def rowValue (s : BothSourceState) (x : BoolSeq n) : BoolSeq n :=
  match s with
  | II | IC => x
  | CI | CC => x.complement

theorem rowValue_rightAct (s : BothSourceState)
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    s.rowValue (x.rightAct σ) = (s.rowValue x).rightAct σ := by
  cases s <;> simp [rowValue, complement_rightAct]

end BothSourceState

/-- Computable rooted source-state classifier. -/
noncomputable def bothSourceStateOf
    (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) : BothSourceState := by
  classical
  by_cases hx : f x = x
  · by_cases hxComp : f x.complement = x.complement
    · exact .II
    · exact .IC
  · by_cases hxComp : f x.complement = x.complement
    · exact .CI
    · exact .CC

@[simp] theorem bothSourceStateOf_eq_II
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : f x = x) (hxComp : f x.complement = x.complement) :
    bothSourceStateOf f x = .II := by
  simp [bothSourceStateOf, hx, hxComp]

@[simp] theorem bothSourceStateOf_eq_IC
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : f x = x) (hxComp : f x.complement ≠ x.complement) :
    bothSourceStateOf f x = .IC := by
  simp [bothSourceStateOf, hx, hxComp]

@[simp] theorem bothSourceStateOf_eq_CI
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : f x ≠ x) (hxComp : f x.complement = x.complement) :
    bothSourceStateOf f x = .CI := by
  simp [bothSourceStateOf, hx, hxComp]

@[simp] theorem bothSourceStateOf_eq_CC
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : f x ≠ x) (hxComp : f x.complement ≠ x.complement) :
    bothSourceStateOf f x = .CC := by
  simp [bothSourceStateOf, hx, hxComp]

private theorem fixed_iff_rightAct_fixed_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    f (x.rightAct σ) = x.rightAct σ ↔ f x = x := by
  constructor
  · intro hFix
    apply rightAct_injective σ
    calc
      (f x).rightAct σ = f (x.rightAct σ) := (hGmap σ hσ x).symm
      _ = x.rightAct σ := hFix
  · intro hFix
    calc
      f (x.rightAct σ) = (f x).rightAct σ := hGmap σ hσ x
      _ = x.rightAct σ := by simpa [hFix]

theorem bothSourceStateOf_rightAct_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G)
    (x : BoolSeq n) :
    bothSourceStateOf f (x.rightAct σ) = bothSourceStateOf f x := by
  simp [bothSourceStateOf,
    fixed_iff_rightAct_fixed_of_isGMap hGmap hσ x,
    fixed_iff_rightAct_fixed_of_isGMap hGmap hσ x.complement,
    complement_rightAct]

theorem bothSourceStateOf_complement_of_mem_nonendpointBothCollisionCore [NeZero n]
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ nonendpointBothCollisionCore f) :
    bothSourceStateOf f x.complement =
      (bothSourceStateOf f x).flip := by
  rcases hx with ⟨hxBoth, hx0, hx1⟩
  have hNe : x ≠ x.complement := by
    exact fun h => complement_ne_self (n := n) x h.symm
  have hNe' : x.complement ≠ x := hNe.symm
  by_cases hFix : f x = x
  · have hxComp' : x.complement ∈ collisionCore f := hxBoth.2
    by_cases hFixComp : f x.complement = x.complement
    · simp [bothSourceStateOf, hFix, hFixComp, BothSourceState.flip]
    · have hComp : f x.complement = x := by
        have := eq_complement_of_mem_collisionCore_of_ne_fixed hxComp' hFixComp
        simpa using this
      simp [bothSourceStateOf, hFix, hFixComp, hComp, BothSourceState.flip, hNe]
  · have hx' : x ∈ collisionCore f := hxBoth.1
    have hComp : f x = x.complement :=
      eq_complement_of_mem_collisionCore_of_ne_fixed hx' hFix
    by_cases hFixComp : f x.complement = x.complement
    · simp [bothSourceStateOf, hFix, hFixComp, hComp, BothSourceState.flip, hNe']
    · simp [bothSourceStateOf, hFix, hFixComp, BothSourceState.flip]

/-- Honest both-halves codebook: two diagonal labels, two mixed labels,
with the mixed polarity read out directly from final labels. -/
structure BothCodebook where
  diagI : ComplementLabel
  diagC : ComplementLabel
  mixedI : ComplementLabel
  mixedC : ComplementLabel
  diag_distinct : diagI ≠ diagC
  mixed_distinct : mixedI ≠ mixedC

namespace BothCodebook

/-- Ordered label assignment for a rooted pair. -/
def codeLabels (κ : BothCodebook) : BothSourceState → ComplementLabel × ComplementLabel
  | .II => (κ.diagI, κ.diagI)
  | .IC => (κ.mixedI, κ.mixedC)
  | .CI => (κ.mixedC, κ.mixedI)
  | .CC => (κ.diagC, κ.diagC)

/-- Physical pattern used by a rooted source state. -/
def codePattern (κ : BothCodebook) (s : BothSourceState) : PhysicalPattern :=
  classifyPhysicalPattern (κ.codeLabels s).1 (κ.codeLabels s).2

@[simp] theorem codePattern_II_isDiagonal (κ : BothCodebook) :
    (κ.codePattern .II).IsDiagonal := by
  simp [codePattern, codeLabels, classifyPhysicalPattern_diagonal_iff]

@[simp] theorem codePattern_CC_isDiagonal (κ : BothCodebook) :
    (κ.codePattern .CC).IsDiagonal := by
  simp [codePattern, codeLabels, classifyPhysicalPattern_diagonal_iff]

theorem codePattern_IC_isAsymmetric (κ : BothCodebook) :
    (κ.codePattern .IC).IsAsymmetric := by
  simp [codePattern, codeLabels, classifyPhysicalPattern_asymmetric_iff,
    κ.mixed_distinct]

theorem codePattern_CI_isAsymmetric (κ : BothCodebook) :
    (κ.codePattern .CI).IsAsymmetric := by
  simp [codePattern, codeLabels, classifyPhysicalPattern_asymmetric_iff,
    κ.mixed_distinct.symm]

theorem codeLabels_flip (κ : BothCodebook) (s : BothSourceState) :
    κ.codeLabels s.flip = (κ.codeLabels s).swap := by
  cases s <;> rfl

/-- Exact label-level decoder for rooted source states. -/
def recoverStateFromLabels (κ : BothCodebook)
    (ℓ₁ ℓ₂ : ComplementLabel) : Option BothSourceState :=
  if hII : ℓ₁ = κ.diagI ∧ ℓ₂ = κ.diagI then
    some .II
  else if hCC : ℓ₁ = κ.diagC ∧ ℓ₂ = κ.diagC then
    some .CC
  else if hIC : ℓ₁ = κ.mixedI ∧ ℓ₂ = κ.mixedC then
    some .IC
  else if hCI : ℓ₁ = κ.mixedC ∧ ℓ₂ = κ.mixedI then
    some .CI
  else
    none

theorem recoverStateFromLabels_codeLabels
    (κ : BothCodebook) (s : BothSourceState) :
    κ.recoverStateFromLabels (κ.codeLabels s).1 (κ.codeLabels s).2 = some s := by
  cases s
  ·
    have hCC : ¬ (κ.diagI = κ.diagC ∧ κ.diagI = κ.diagC) := by
      rintro ⟨h, _⟩
      exact κ.diag_distinct h
    simp [recoverStateFromLabels, codeLabels, hCC]
  ·
    have hII : ¬ (κ.mixedI = κ.diagI ∧ κ.mixedC = κ.diagI) := by
      rintro ⟨h1, h2⟩
      exact κ.mixed_distinct (h1.trans h2.symm)
    have hCC : ¬ (κ.mixedI = κ.diagC ∧ κ.mixedC = κ.diagC) := by
      rintro ⟨h1, h2⟩
      exact κ.mixed_distinct (h1.trans h2.symm)
    simp [recoverStateFromLabels, codeLabels, hII, hCC]
  ·
    have hII : ¬ (κ.mixedC = κ.diagI ∧ κ.mixedI = κ.diagI) := by
      rintro ⟨h1, h2⟩
      exact κ.mixed_distinct.symm (h1.trans h2.symm)
    have hCC : ¬ (κ.mixedC = κ.diagC ∧ κ.mixedI = κ.diagC) := by
      rintro ⟨h1, h2⟩
      exact κ.mixed_distinct.symm (h1.trans h2.symm)
    have hIC : ¬ (κ.mixedC = κ.mixedI ∧ κ.mixedI = κ.mixedC) := by
      rintro ⟨h1, _⟩
      exact κ.mixed_distinct.symm h1
    simp [recoverStateFromLabels, codeLabels, hII, hCC, hIC]
  ·
    have hII : ¬ (κ.diagC = κ.diagI ∧ κ.diagC = κ.diagI) := by
      rintro ⟨h1, _⟩
      exact κ.diag_distinct h1.symm
    have hneq : κ.diagC ≠ κ.diagI := by
      intro h
      exact κ.diag_distinct h.symm
    simp [recoverStateFromLabels, codeLabels, hII, hneq]

/-- Row-local label reader from actual final outputs. -/
def decodeLabelAt (x y : BoolSeq n) : Option ComplementLabel :=
  if h0 : y = BoolSeq.zero then
    some .Z
  else if h1 : y = BoolSeq.one then
    some .O
  else if hC : y = x.complement then
    some .C
  else
    none

theorem decodeLabelAt_rightAct
    (x y : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    decodeLabelAt (x.rightAct σ) (y.rightAct σ) = decodeLabelAt x y := by
  unfold decodeLabelAt
  by_cases h0 : y = BoolSeq.zero
  · have h0' : y.rightAct σ = BoolSeq.zero := by simpa [h0]
    simp [h0, h0']
  · have h0' : y.rightAct σ ≠ BoolSeq.zero := by
      intro hy
      exact h0 ((rightAct_eq_zero_iff y σ).1 hy)
    by_cases h1 : y = BoolSeq.one
    · have h1' : y.rightAct σ = BoolSeq.one := by simpa [h1]
      simp [h0, h0', h1, h1']
    · have h1' : y.rightAct σ ≠ BoolSeq.one := by
        intro hy
        exact h1 ((rightAct_eq_one_iff y σ).1 hy)
      by_cases hC : y = x.complement
      · subst hC
        have hx0 : x.complement.rightAct σ ≠ BoolSeq.zero := by
          intro hy
          exact h0 ((rightAct_eq_zero_iff x.complement σ).1 hy)
        have hx1 : x.complement.rightAct σ ≠ BoolSeq.one := by
          intro hy
          exact h1 ((rightAct_eq_one_iff x.complement σ).1 hy)
        simp [h0, h1, hx0, hx1, complement_rightAct]
      · have hC' : y.rightAct σ ≠ x.complement.rightAct σ := by
          intro hy
          apply hC
          exact rightAct_injective σ hy
        simp [decodeLabelAt, h0, h1, hC, h0', h1', hC', complement_rightAct]

theorem decodeLabelAt_eval [NeZero n]
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (ℓ : ComplementLabel) :
    decodeLabelAt x (ComplementLabel.eval x ℓ) = some ℓ := by
  cases ℓ
  ·
    have h01 : (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := (one_ne_zero (n := n)).symm
    simp [decodeLabelAt, ComplementLabel.eval, h01]
  ·
    have h10 : ¬ ((BoolSeq.one : BoolSeq n) = BoolSeq.zero) := one_ne_zero (n := n)
    simp [decodeLabelAt, ComplementLabel.eval, h10]
  ·
    have hxC0 : x.complement ≠ BoolSeq.zero := complement_ne_zero_of_ne_one hx1
    have hxC1 : x.complement ≠ BoolSeq.one := complement_ne_one_of_ne_zero hx0
    simp [decodeLabelAt, ComplementLabel.eval, hxC0, hxC1]

/-- Output-level rooted state decoder using the actual pair outputs. -/
def recoverStateFromOutputs (κ : BothCodebook)
    (x y z : BoolSeq n) : Option BothSourceState := do
  let ℓ₁ ← decodeLabelAt x y
  let ℓ₂ ← decodeLabelAt x.complement z
  κ.recoverStateFromLabels ℓ₁ ℓ₂

theorem recoverStateFromOutputs_codeLabels [NeZero n]
    (κ : BothCodebook) {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (s : BothSourceState) :
    κ.recoverStateFromOutputs x
      (ComplementLabel.eval x (κ.codeLabels s).1)
      (ComplementLabel.eval x.complement (κ.codeLabels s).2) = some s := by
  have hxComp := complement_nonendpoint hx0 hx1
  simp [recoverStateFromOutputs, decodeLabelAt_eval, hx0, hx1, hxComp.1, hxComp.2,
    recoverStateFromLabels_codeLabels]

theorem recoverStateFromOutputs_rightAct
    (κ : BothCodebook) (x y z : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    κ.recoverStateFromOutputs (x.rightAct σ) (y.rightAct σ) (z.rightAct σ) =
      κ.recoverStateFromOutputs x y z := by
  simp [recoverStateFromOutputs, decodeLabelAt_rightAct]

/-- Final-output rollback on a detected both-halves pair. -/
def rollbackFromOutputs (κ : BothCodebook)
    (u : BoolSeq n → BoolSeq n) (x : BoolSeq n) : BoolSeq n :=
  match κ.recoverStateFromOutputs x (u x) (u x.complement) with
  | some s => s.rowValue x
  | none => u x

theorem rollbackFromOutputs_rightAct_of_mem_Sym
    (κ : BothCodebook)
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    (x : BoolSeq n) :
    κ.rollbackFromOutputs u (x.rightAct σ) =
      (κ.rollbackFromOutputs u x).rightAct σ := by
  have hComp :
      u (x.complement.rightAct σ) = (u x.complement).rightAct σ := by
    exact hσ x.complement
  have hComp' :
      u ((x.rightAct σ).complement) = (u x.complement).rightAct σ := by
    calc
      u ((x.rightAct σ).complement)
          = u (x.complement.rightAct σ) := by rw [complement_rightAct]
      _ = (u x.complement).rightAct σ := hComp
  have hRec :
      κ.recoverStateFromOutputs (x.rightAct σ)
        (u (x.rightAct σ))
        (u ((x.rightAct σ).complement)) =
      κ.recoverStateFromOutputs x (u x) (u x.complement) := by
    simpa [hσ x, hComp, hComp', complement_rightAct] using
      κ.recoverStateFromOutputs_rightAct x (u x) (u x.complement) σ
  unfold rollbackFromOutputs
  rw [hRec]
  cases hRec0 : κ.recoverStateFromOutputs x (u x) (u x.complement) <;>
    simp [BothSourceState.rowValue_rightAct, hσ x]

end BothCodebook

/-- Final-visible ambient-natural classifier for non-endpoint both-halves rows. -/
structure BothPairPattern (n : ℕ) where
  holds : BoolSeq n → BoolSeq n → BoolSeq n → Prop
  decidable_holds : ∀ x y z, Decidable (holds x y z)
  rightAct_iff : ∀ (x y z : BoolSeq n) (σ : Equiv.Perm (Fin n)),
    holds (x.rightAct σ) (y.rightAct σ) (z.rightAct σ) ↔ holds x y z

namespace BothPairPattern

instance instDecidableHolds (P : BothPairPattern n)
    (x y z : BoolSeq n) : Decidable (P.holds x y z) :=
  P.decidable_holds x y z

def visible (P : BothPairPattern n)
    (u : BoolSeq n → BoolSeq n) (x : BoolSeq n) : Prop :=
  P.holds x (u x) (u x.complement)

theorem visible_iff_rightAct_of_mem_Sym
    {P : BothPairPattern n}
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u) (x : BoolSeq n) :
    P.visible u (x.rightAct σ) ↔ P.visible u x := by
  unfold visible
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
    _ ↔ P.holds x (u x) (u x.complement) :=
      P.rightAct_iff x (u x) (u x.complement) σ

end BothPairPattern

theorem halfComplementPairMap_isGMap_of_isGMap
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f) :
    IsGMap G (halfComplementPairMap f) := by
  intro σ hσ x
  have hHalfIff :
      x ∈ halfCollisionCore f ↔ x.rightAct σ ∈ halfCollisionCore f :=
    halfCollisionCore_rightAct_iff_of_isGMap hGmap hσ x
  by_cases hx : x ∈ halfCollisionCore f
  · have hxσ : x.rightAct σ ∈ halfCollisionCore f := hHalfIff.1 hx
    by_cases hFix : f x = x
    · have hFixσ : f (x.rightAct σ) = x.rightAct σ := by
        calc
          f (x.rightAct σ) = (f x).rightAct σ := hGmap σ hσ x
          _ = x.rightAct σ := by simp [hFix]
      calc
        halfComplementPairMap f (x.rightAct σ)
            = f ((x.rightAct σ).complement) :=
              halfComplementPairMap_of_mem_halfCollisionCore_of_fixed hxσ hFixσ
        _ = f (x.complement.rightAct σ) := by rw [complement_rightAct]
        _ = (f x.complement).rightAct σ := hGmap σ hσ x.complement
        _ = (halfComplementPairMap f x).rightAct σ := by
              rw [halfComplementPairMap_of_mem_halfCollisionCore_of_fixed hx hFix]
    · have hFixσ : f (x.rightAct σ) ≠ x.rightAct σ := by
        intro hFixσ
        apply hFix
        apply rightAct_injective σ
        calc
          (f x).rightAct σ = f (x.rightAct σ) := (hGmap σ hσ x).symm
          _ = x.rightAct σ := hFixσ
      calc
        halfComplementPairMap f (x.rightAct σ)
            = (f ((x.rightAct σ).complement)).complement :=
              halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed hxσ hFixσ
        _ = (f (x.complement.rightAct σ)).complement := by rw [complement_rightAct]
        _ = ((f x.complement).rightAct σ).complement := by rw [hGmap σ hσ x.complement]
        _ = ((f x.complement).complement).rightAct σ := by rw [complement_rightAct]
        _ = (halfComplementPairMap f x).rightAct σ := by
              rw [halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed hx hFix]
  · have hxσ : x.rightAct σ ∉ halfCollisionCore f := by
      intro hxσ
      exact hx (hHalfIff.2 hxσ)
    rw [halfComplementPairMap_of_not_mem_halfCollisionCore hxσ,
      halfComplementPairMap_of_not_mem_halfCollisionCore hx]
    exact hGmap σ hσ x

theorem halfComplementPairMap_safe_partner_literal
    {f : BoolSeq n → BoolSeq n} {c : BoolSeq n}
    (hc : c ∈ halfCollisionCore f) :
    halfComplementPairMap f c.complement = f c.complement := by
  have hcComp : c.complement ∉ halfCollisionCore f :=
    complement_not_mem_halfCollisionCore hc
  simpa using halfComplementPairMap_of_not_mem_halfCollisionCore hcComp

theorem halfComplementPairMap_owner_eq_partner_iff_fixed [NeZero n]
    {f : BoolSeq n → BoolSeq n} {c : BoolSeq n}
    (hc : c ∈ halfCollisionCore f) :
    halfComplementPairMap f c = halfComplementPairMap f c.complement ↔ f c = c := by
  constructor
  · intro hEq
    by_cases hFix : f c = c
    · exact hFix
    · rw [halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed hc hFix,
        halfComplementPairMap_safe_partner_literal hc] at hEq
      exact False.elim ((complement_ne_self (n := n) (f c.complement)) hEq)
  · intro hFix
    rw [halfComplementPairMap_of_mem_halfCollisionCore_of_fixed hc hFix,
      halfComplementPairMap_safe_partner_literal hc]

/-- A `G`-swap witness on one complement pair. -/
def GSwapWitness (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ x.rightAct σ = x.complement

theorem swapWitness_identity_iff_identity
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {x : BoolSeq n}
    (hswap : GSwapWitness G x) :
    f x = x ↔ f x.complement = x.complement := by
  rcases hswap with ⟨σ, hσ, hswapσ⟩
  simpa [hswapσ] using
    (fixed_iff_rightAct_fixed_of_isGMap hGmap hσ x).symm

theorem swapWitness_sourceState_not_mixed
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {x : BoolSeq n}
    (hx : x ∈ bothCollisionCore f)
    (hswap : GSwapWitness G x) :
    bothSourceStateOf f x = .II ∨ bothSourceStateOf f x = .CC := by
  by_cases hFix : f x = x
  · have hFixComp : f x.complement = x.complement :=
      (swapWitness_identity_iff_identity hGmap hswap).1 hFix
    exact Or.inl (bothSourceStateOf_eq_II hFix hFixComp)
  · have hFixComp : f x.complement ≠ x.complement := by
      intro hContra
      exact hFix ((swapWitness_identity_iff_identity hGmap hswap).2 hContra)
    exact Or.inr (bothSourceStateOf_eq_CC hFix hFixComp)

theorem swapWitness_no_mixed_job
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (hGmap : IsGMap G f)
    {x : BoolSeq n}
    (hx : x ∈ bothCollisionCore f)
    (hswap : GSwapWitness G x) :
    bothSourceStateOf f x ≠ .IC ∧ bothSourceStateOf f x ≠ .CI := by
  rcases swapWitness_sourceState_not_mixed hGmap hx hswap with hII | hCC
  · constructor
    · intro h
      rw [hII] at h
      cases h
    · intro h
      rw [hII] at h
      cases h
  · constructor
    · intro h
      rw [hCC] at h
      cases h
    · intro h
      rw [hCC] at h
      cases h

theorem swapWitness_compiled_pattern_isDiagonal
    {G : Subgroup (Equiv.Perm (Fin n))}
    {f : BoolSeq n → BoolSeq n}
    (κ : BothCodebook)
    (hGmap : IsGMap G f)
    {x : BoolSeq n}
    (hx : x ∈ bothCollisionCore f)
    (hswap : GSwapWitness G x) :
    (κ.codePattern (bothSourceStateOf f x)).IsDiagonal := by
  rcases swapWitness_sourceState_not_mixed hGmap hx hswap with hII | hCC
  · simpa [hII] using κ.codePattern_II_isDiagonal
  · simpa [hCC] using κ.codePattern_CC_isDiagonal

/-- Whole-map both-halves compiler: endpoints only repair bad fixed endpoints,
non-endpoint both pairs use the local codebook, and all remaining rows reuse
the half compiler / literal behavior. -/
noncomputable def bothHalvesCompiledMap
    (κ : BothCodebook)
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hx0 : x = BoolSeq.zero then
      if f BoolSeq.zero = BoolSeq.zero then BoolSeq.one else f BoolSeq.zero
    else if hx1 : x = BoolSeq.one then
      if f BoolSeq.one = BoolSeq.one then BoolSeq.zero else f BoolSeq.one
    else if hxBoth : x ∈ bothCollisionCore f then
      ComplementLabel.eval x (κ.codeLabels (bothSourceStateOf f x)).1
    else
      halfComplementPairMap f x

@[simp] theorem bothHalvesCompiledMap_zero
    (κ : BothCodebook) (f : BoolSeq n → BoolSeq n) :
    bothHalvesCompiledMap κ f BoolSeq.zero =
      (if f BoolSeq.zero = BoolSeq.zero then BoolSeq.one else f BoolSeq.zero) := by
  simp [bothHalvesCompiledMap]

@[simp] theorem bothHalvesCompiledMap_one [NeZero n]
    (κ : BothCodebook) (f : BoolSeq n → BoolSeq n) :
    bothHalvesCompiledMap κ f BoolSeq.one =
      (if f BoolSeq.one = BoolSeq.one then BoolSeq.zero else f BoolSeq.one) := by
  simp [bothHalvesCompiledMap, one_ne_zero (n := n)]

theorem bothHalvesCompiledMap_of_nonendpoint_both
    (κ : BothCodebook)
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hx : x ∈ bothCollisionCore f) :
    bothHalvesCompiledMap κ f x =
      ComplementLabel.eval x (κ.codeLabels (bothSourceStateOf f x)).1 := by
  simp [bothHalvesCompiledMap, hx0, hx1, hx]

theorem bothHalvesCompiledMap_of_nonendpoint_not_both
    (κ : BothCodebook)
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hx : x ∉ bothCollisionCore f) :
    bothHalvesCompiledMap κ f x = halfComplementPairMap f x := by
  simp [bothHalvesCompiledMap, hx0, hx1, hx]

theorem bothHalvesCompiledMap_of_nonendpoint_not_both_not_half
    (κ : BothCodebook)
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one)
    (hxBoth : x ∉ bothCollisionCore f)
    (hxHalf : x ∉ halfCollisionCore f) :
    bothHalvesCompiledMap κ f x = f x := by
  rw [bothHalvesCompiledMap_of_nonendpoint_not_both κ hx0 hx1 hxBoth,
    halfComplementPairMap_of_not_mem_halfCollisionCore hxHalf]

theorem bothHalvesCompiledMap_pair_outputs
    [NeZero n]
    (κ : BothCodebook)
    {f : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : x ∈ nonendpointBothCollisionCore f) :
    bothHalvesCompiledMap κ f x =
      ComplementLabel.eval x (κ.codeLabels (bothSourceStateOf f x)).1 ∧
    bothHalvesCompiledMap κ f x.complement =
      ComplementLabel.eval x.complement (κ.codeLabels (bothSourceStateOf f x)).2 := by
  have hxNE := hx
  rcases hx with ⟨hxBoth, hx0, hx1⟩
  have hxCompBoth : x.complement ∈ bothCollisionCore f := bothCollisionCore_complement hxBoth
  have hxCompNE := complement_nonendpoint hx0 hx1
  constructor
  · exact bothHalvesCompiledMap_of_nonendpoint_both κ hx0 hx1 hxBoth
  · rw [bothHalvesCompiledMap_of_nonendpoint_both κ hxCompNE.1 hxCompNE.2 hxCompBoth]
    have hState :
        bothSourceStateOf f x.complement = (bothSourceStateOf f x).flip :=
      bothSourceStateOf_complement_of_mem_nonendpointBothCollisionCore hxNE
    rw [hState, κ.codeLabels_flip]
    rfl

/-- Honest conditional data surface: physical `G`-equivariance on the source
map, a concrete codebook for the both-halves branch, and ambient-natural
final-visible classifiers for the both and half rollback branches. -/
structure BothHalvesCollisionCompilerData
    (G : Subgroup (Equiv.Perm (Fin n)))
    (f : BoolSeq n → BoolSeq n) where
  isGMap_f : IsGMap G f
  codebook : BothCodebook
  bothPattern : BothPairPattern n
  bothPattern_exact :
    ∀ x : BoolSeq n,
      bothPattern.visible (bothHalvesCompiledMap codebook f) x ↔
        x ∈ nonendpointBothCollisionCore f
  halfPattern : HalfPairCoherencePattern n
  halfPattern_exact :
    ∀ x : BoolSeq n,
      halfPattern.ownerVisible (bothHalvesCompiledMap codebook f) x ↔
        x ∈ nonendpointHalfCollisionCore f

namespace BothHalvesCollisionCompilerData

variable {G : Subgroup (Equiv.Perm (Fin n))}
variable {f : BoolSeq n → BoolSeq n}
variable (d : BothHalvesCollisionCompilerData (n := n) G f)

noncomputable def compiledMap :
    BoolSeq n → BoolSeq n :=
  bothHalvesCompiledMap d.codebook f

@[simp] theorem compiledMap_apply (x : BoolSeq n) :
    d.compiledMap x = bothHalvesCompiledMap d.codebook f x := rfl

theorem endpoint_rows_symmetry_neutral [NeZero n] :
    Sym (endpointSwapNormalize f) = Sym f :=
  Sym_endpointSwapNormalize_unrestricted (f := f)

theorem compiledMap_isGMap :
    IsGMap G d.compiledMap := by
  have hHalfMap : IsGMap G (halfComplementPairMap f) :=
    halfComplementPairMap_isGMap_of_isGMap d.isGMap_f
  intro σ hσ x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    have hZero : f BoolSeq.zero = (f BoolSeq.zero).rightAct σ := by
      simpa [BoolSeq.rightAct_zero] using d.isGMap_f σ hσ BoolSeq.zero
    by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simp [compiledMap, bothHalvesCompiledMap, h0]
    · simpa [compiledMap, bothHalvesCompiledMap, h0] using hZero
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      have hOne : f BoolSeq.one = (f BoolSeq.one).rightAct σ := by
        simpa [BoolSeq.rightAct_one] using d.isGMap_f σ hσ BoolSeq.one
      by_cases h1 : f BoolSeq.one = BoolSeq.one
      · simp [compiledMap, bothHalvesCompiledMap, hx0, h1]
      · simpa [compiledMap, bothHalvesCompiledMap, hx0, h1] using hOne
    · have hx0σ : x.rightAct σ ≠ BoolSeq.zero := by
          intro h0
          exact hx0 ((rightAct_eq_zero_iff x σ).1 h0)
      have hx1σ : x.rightAct σ ≠ BoolSeq.one := by
          intro h1
          exact hx1 ((rightAct_eq_one_iff x σ).1 h1)
      by_cases hxBoth : x ∈ bothCollisionCore f
      · have hxσBoth :
            x.rightAct σ ∈ bothCollisionCore f :=
          (bothCollisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x).1 hxBoth
        have hState :
            bothSourceStateOf f (x.rightAct σ) = bothSourceStateOf f x :=
          bothSourceStateOf_rightAct_of_isGMap d.isGMap_f hσ x
        simpa [compiledMap,
          bothHalvesCompiledMap_of_nonendpoint_both d.codebook hx0σ hx1σ hxσBoth,
          bothHalvesCompiledMap_of_nonendpoint_both d.codebook hx0 hx1 hxBoth,
          hState] using ComplementLabel.eval_rightAct x σ _
      · have hxσBoth : x.rightAct σ ∉ bothCollisionCore f := by
          intro hxσBoth
          exact hxBoth ((bothCollisionCore_rightAct_iff_of_isGMap d.isGMap_f hσ x).2 hxσBoth)
        simpa [compiledMap,
          bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hx0σ hx1σ hxσBoth,
          bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hx0 hx1 hxBoth] using
          hHalfMap σ hσ x

theorem compiledMap_fixedPointFree [NeZero n] :
    FixedPointFree d.compiledMap := by
  intro x
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simpa [compiledMap, bothHalvesCompiledMap, h0] using (one_ne_zero (n := n))
    · simp [compiledMap, bothHalvesCompiledMap, h0]
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      by_cases h1 : f BoolSeq.one = BoolSeq.one
      · simpa [compiledMap, bothHalvesCompiledMap, one_ne_zero (n := n), h1] using
          (boolSeq_zero_ne_one (n := n))
      · simp [compiledMap, bothHalvesCompiledMap, one_ne_zero (n := n), h1]
    · by_cases hxBoth : x ∈ bothCollisionCore f
      · simpa [compiledMap,
          bothHalvesCompiledMap_of_nonendpoint_both d.codebook hx0 hx1 hxBoth] using
          (ComplementLabel.eval_ne_source (n := n) hx0 hx1 _)
      · rw [show d.compiledMap x = halfComplementPairMap f x by
              simpa [compiledMap] using
                bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hx0 hx1 hxBoth]
        by_cases hxHalf : x ∈ halfCollisionCore f
        · by_cases hFix : f x = x
          · rw [halfComplementPairMap_of_mem_halfCollisionCore_of_fixed hxHalf hFix]
            intro hEq
            exact hxHalf.2 (Or.inr <| by simpa using hEq)
          · rw [halfComplementPairMap_of_mem_halfCollisionCore_of_nonfixed hxHalf hFix]
            intro hEq
            have hPartnerFix : f x.complement = x.complement := by
              have hComp := congrArg BoolSeq.complement hEq
              simpa using hComp
            exact hxHalf.2 (Or.inl hPartnerFix)
        · rw [halfComplementPairMap_of_not_mem_halfCollisionCore hxHalf]
          intro hFix
          have hxComp : x.complement ∉ collisionCore f := by
            intro hxCompCore
            exact hxBoth ⟨Or.inl hFix, hxCompCore⟩
          exact hxHalf ⟨Or.inl hFix, hxComp⟩

theorem compiledMap_owner_eq_partner_iff_fixed [NeZero n]
    {x : BoolSeq n} (hx : x ∈ nonendpointHalfCollisionCore f) :
    d.compiledMap x = d.compiledMap x.complement ↔ f x = x := by
  rcases hx with ⟨hxHalf, hx0, hx1⟩
  have hxCompNE := complement_nonendpoint hx0 hx1
  have hxCompNotHalf : x.complement ∉ halfCollisionCore f :=
    complement_not_mem_halfCollisionCore hxHalf
  have hxBoth : x ∉ bothCollisionCore f := by
    intro hxBoth
    exact hxHalf.2 hxBoth.2
  have hxCompBoth : x.complement ∉ bothCollisionCore f := by
    intro hxCompBoth
    exact hxHalf.2 (by simpa using hxCompBoth.1)
  rw [show d.compiledMap x = halfComplementPairMap f x by
        simpa [compiledMap] using
          bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hx0 hx1 hxBoth,
      show d.compiledMap x.complement = halfComplementPairMap f x.complement by
        simpa [compiledMap] using
          bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hxCompNE.1 hxCompNE.2 hxCompBoth]
  exact halfComplementPairMap_owner_eq_partner_iff_fixed hxHalf

theorem halfRollback_exact_on_nonendpoint_owner [NeZero n]
    {x : BoolSeq n} (hx : x ∈ nonendpointHalfCollisionCore f) :
    d.halfPattern.rollback d.compiledMap x = f x := by
  have hxOwner :
      d.halfPattern.ownerVisible d.compiledMap x :=
    (d.halfPattern_exact x).2 hx
  rcases hx with ⟨hxHalf, hx0, hx1⟩
  by_cases hFix : f x = x
  · have hEq : d.compiledMap x = d.compiledMap x.complement :=
      (d.compiledMap_owner_eq_partner_iff_fixed ⟨hxHalf, hx0, hx1⟩).2 hFix
    rw [HalfPairCoherencePattern.rollback_of_ownerVisible_of_eq hxOwner hEq]
    exact hFix.symm
  · have hEq : d.compiledMap x ≠ d.compiledMap x.complement := by
      intro hEq
      exact hFix ((d.compiledMap_owner_eq_partner_iff_fixed ⟨hxHalf, hx0, hx1⟩).1 hEq)
    have hComp : f x = x.complement :=
      eq_complement_of_mem_collisionCore_of_ne_fixed hxHalf.1 hFix
    rw [HalfPairCoherencePattern.rollback_of_ownerVisible_of_ne hxOwner hEq]
    exact hComp.symm

theorem compiledMap_eq_endpointNormalize_of_not_visible_branches [NeZero n]
    {x : BoolSeq n}
    (hxBoth : x ∉ nonendpointBothCollisionCore f)
    (hxHalf : x ∉ nonendpointHalfCollisionCore f) :
    d.compiledMap x = endpointSwapNormalize f x := by
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    by_cases h0 : f BoolSeq.zero = BoolSeq.zero
    · simp [compiledMap, endpointSwapNormalize, bothHalvesCompiledMap, h0]
    · simp [compiledMap, endpointSwapNormalize, bothHalvesCompiledMap, h0]
  · by_cases hx1 : x = BoolSeq.one
    · subst x
      by_cases h1 : f BoolSeq.one = BoolSeq.one
      · simp [compiledMap, endpointSwapNormalize, bothHalvesCompiledMap, hx0,
          boolSeq_zero_ne_one.symm, h1]
      · simp [compiledMap, endpointSwapNormalize, bothHalvesCompiledMap, hx0,
          boolSeq_zero_ne_one.symm, h1]
    · have hxBothCore : x ∉ bothCollisionCore f := by
        intro hBothCore
        exact hxBoth ⟨hBothCore, hx0, hx1⟩
      have hxHalfCore : x ∉ halfCollisionCore f := by
        intro hHalfCore
        exact hxHalf ⟨hHalfCore, hx0, hx1⟩
      simpa [compiledMap,
        bothHalvesCompiledMap_of_nonendpoint_not_both d.codebook hx0 hx1 hxBothCore,
        halfComplementPairMap_of_not_mem_halfCollisionCore hxHalfCore,
        endpointSwapNormalize_other f hx0 hx1]

theorem bothRollback_exact_on_nonendpoint_both [NeZero n]
    {x : BoolSeq n} (hx : x ∈ nonendpointBothCollisionCore f) :
    d.codebook.rollbackFromOutputs d.compiledMap x = f x := by
  have hPair := bothHalvesCompiledMap_pair_outputs d.codebook hx
  rcases hPair with ⟨hLeft, hRight⟩
  rcases hx with ⟨hxBoth, hx0, hx1⟩
  have hRec :
      d.codebook.recoverStateFromOutputs x (d.compiledMap x) (d.compiledMap x.complement) =
        some (bothSourceStateOf f x) := by
    simpa [compiledMap, hLeft, hRight] using
      d.codebook.recoverStateFromOutputs_codeLabels hx0 hx1 (bothSourceStateOf f x)
  unfold BothCodebook.rollbackFromOutputs
  rw [hRec]
  by_cases hFix : f x = x
  · by_cases hFixComp : f x.complement = x.complement
    · rw [bothSourceStateOf_eq_II hFix hFixComp]
      exact hFix.symm
    · rw [bothSourceStateOf_eq_IC hFix hFixComp]
      exact hFix.symm
  · by_cases hFixComp : f x.complement = x.complement
    · rw [bothSourceStateOf_eq_CI hFix hFixComp]
      exact (eq_complement_of_mem_collisionCore_of_ne_fixed hxBoth.1 hFix).symm
    · rw [bothSourceStateOf_eq_CC hFix hFixComp]
      exact (eq_complement_of_mem_collisionCore_of_ne_fixed hxBoth.1 hFix).symm

noncomputable def intrinsicRollback (u : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  intro x
  exact
    if hxBoth : d.bothPattern.visible u x then
      d.codebook.rollbackFromOutputs u x
    else
      d.halfPattern.rollback u x

@[simp] theorem intrinsicRollback_of_bothVisible
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : d.bothPattern.visible u x) :
    d.intrinsicRollback u x = d.codebook.rollbackFromOutputs u x := by
  simp [intrinsicRollback, hx]

@[simp] theorem intrinsicRollback_of_not_bothVisible
    {u : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hx : ¬ d.bothPattern.visible u x) :
    d.intrinsicRollback u x = d.halfPattern.rollback u x := by
  simp [intrinsicRollback, hx]

theorem intrinsicRollback_rightAct_of_mem_Sym
    {u : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym u)
    (x : BoolSeq n) :
    d.intrinsicRollback u (x.rightAct σ) =
      (d.intrinsicRollback u x).rightAct σ := by
  have hBothIff :
      d.bothPattern.visible u (x.rightAct σ) ↔ d.bothPattern.visible u x :=
    d.bothPattern.visible_iff_rightAct_of_mem_Sym hσ x
  by_cases hxBoth : d.bothPattern.visible u x
  · have hxσBoth : d.bothPattern.visible u (x.rightAct σ) := hBothIff.2 hxBoth
    rw [d.intrinsicRollback_of_bothVisible hxσBoth,
      d.intrinsicRollback_of_bothVisible hxBoth]
    exact d.codebook.rollbackFromOutputs_rightAct_of_mem_Sym hσ x
  · have hxσBoth : ¬ d.bothPattern.visible u (x.rightAct σ) := by
      intro hxσBoth
      exact hxBoth (hBothIff.1 hxσBoth)
    rw [d.intrinsicRollback_of_not_bothVisible hxσBoth,
      d.intrinsicRollback_of_not_bothVisible hxBoth]
    exact d.halfPattern.rollback_rightAct_of_mem_Sym hσ x

theorem intrinsicRollback_compiledMap_eq_endpointNormalize [NeZero n] :
    d.intrinsicRollback d.compiledMap = endpointSwapNormalize f := by
  funext x
  by_cases hxBoth : x ∈ nonendpointBothCollisionCore f
  · have hxVisible : d.bothPattern.visible d.compiledMap x :=
      (d.bothPattern_exact x).2 hxBoth
    rw [d.intrinsicRollback_of_bothVisible hxVisible,
      d.bothRollback_exact_on_nonendpoint_both hxBoth]
    rcases hxBoth with ⟨_, hx0, hx1⟩
    exact (endpointSwapNormalize_other f hx0 hx1).symm
  · have hxVisible : ¬ d.bothPattern.visible d.compiledMap x := by
      intro hxVisible
      exact hxBoth ((d.bothPattern_exact x).1 hxVisible)
    rw [d.intrinsicRollback_of_not_bothVisible hxVisible]
    by_cases hxHalf : x ∈ nonendpointHalfCollisionCore f
    · have hxHalfVisible : d.halfPattern.ownerVisible d.compiledMap x :=
        (d.halfPattern_exact x).2 hxHalf
      rw [d.halfRollback_exact_on_nonendpoint_owner hxHalf]
      rcases hxHalf with ⟨_, hx0, hx1⟩
      exact (endpointSwapNormalize_other f hx0 hx1).symm
    · have hxHalfVisible : ¬ d.halfPattern.ownerVisible d.compiledMap x := by
          intro hxHalfVisible
          exact hxHalf ((d.halfPattern_exact x).1 hxHalfVisible)
      rw [HalfPairCoherencePattern.rollback_of_not_ownerVisible hxHalfVisible]
      exact d.compiledMap_eq_endpointNormalize_of_not_visible_branches hxBoth hxHalf

theorem mem_Sym_endpointNormalized_of_mem_Sym_compiledMap [NeZero n]
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym (endpointSwapNormalize f) := by
  intro x
  have hRollback : d.intrinsicRollback d.compiledMap = endpointSwapNormalize f :=
    d.intrinsicRollback_compiledMap_eq_endpointNormalize
  calc
    endpointSwapNormalize f (x.rightAct σ)
        = d.intrinsicRollback d.compiledMap (x.rightAct σ) := by
            simp [hRollback]
    _ = (d.intrinsicRollback d.compiledMap x).rightAct σ :=
          d.intrinsicRollback_rightAct_of_mem_Sym hσ x
    _ = (endpointSwapNormalize f x).rightAct σ := by
          simp [hRollback]

def EndpointSeal (σ : Equiv.Perm (Fin n)) : Prop :=
  (f BoolSeq.zero).rightAct σ = f BoolSeq.zero ∧
    (f BoolSeq.one).rightAct σ = f BoolSeq.one

/-- Explicit endpoint seal on the whole ambient route `outsideStab G`.  This is
the fallback gate used when the strong endpoint symmetry-neutral lemma is not
available for arbitrary endpoint outputs. -/
def OutsideStabEndpointSeal : Prop :=
  ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ outsideStab G → EndpointSeal (f := f) σ

theorem endpointSeal_of_mem_outsideStab
    (hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ outsideStab G) :
    EndpointSeal (f := f) σ :=
  hOutsideSeal hσ

theorem endpointSeal_of_compiledSymm_le_outsideStab
    (hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    (hCompiledOutside : Sym d.compiledMap ≤ outsideStab G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    EndpointSeal (f := f) σ :=
  endpointSeal_of_mem_outsideStab (G := G) (f := f) hOutsideSeal (hCompiledOutside hσ)

theorem mem_Sym_original_of_mem_Sym_compiledMap_noSeal [NeZero n]
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym f := by
  have hSym : Sym (endpointSwapNormalize f) = Sym f :=
    endpoint_rows_symmetry_neutral (f := f)
  have hσNorm : σ ∈ Sym (endpointSwapNormalize f) :=
    d.mem_Sym_endpointNormalized_of_mem_Sym_compiledMap hσ
  simpa [hSym] using hσNorm

theorem Sym_compiledMap_le_original_noSeal [NeZero n] :
    Sym d.compiledMap ≤ Sym f := by
  intro σ hσ
  exact d.mem_Sym_original_of_mem_Sym_compiledMap_noSeal hσ

theorem Sym_compiledMap_eq_noSeal [NeZero n]
    (hSymf : Sym f = G) :
    Sym d.compiledMap = G := by
  apply le_antisymm
  · intro σ hσ
    have hσf : σ ∈ Sym f :=
      d.mem_Sym_original_of_mem_Sym_compiledMap_noSeal hσ
    simpa [hSymf] using hσf
  · exact IsGMap.le_Sym d.compiledMap_isGMap

theorem toFPFRepresentable_noSeal
    (d : BothHalvesCollisionCompilerData (n := n) G f)
    [NeZero n]
    (hSymf : Sym f = G) :
    FPFRepresentable G := by
  exact ⟨compiledMap d, Sym_compiledMap_eq_noSeal d hSymf,
    compiledMap_fixedPointFree d⟩

theorem mem_Sym_original_of_mem_Sym_compiledMap [NeZero n]
    (_hEndpointSeal :
      ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ Sym d.compiledMap →
        EndpointSeal (f := f) σ)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym f :=
  d.mem_Sym_original_of_mem_Sym_compiledMap_noSeal hσ

theorem Sym_compiledMap_le_original [NeZero n]
    (_hEndpointSeal :
      ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ Sym d.compiledMap →
        EndpointSeal (f := f) σ) :
    Sym d.compiledMap ≤ Sym f := by
  exact Sym_compiledMap_le_original_noSeal d

theorem mem_Sym_original_of_mem_Sym_compiledMap_of_outsideStab [NeZero n]
    (_hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    (_hCompiledOutside : Sym d.compiledMap ≤ outsideStab G)
    {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ Sym d.compiledMap) :
    σ ∈ Sym f :=
  d.mem_Sym_original_of_mem_Sym_compiledMap_noSeal hσ

theorem Sym_compiledMap_le_original_of_outsideStab [NeZero n]
    (_hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    (_hCompiledOutside : Sym d.compiledMap ≤ outsideStab G) :
    Sym d.compiledMap ≤ Sym f := by
  exact Sym_compiledMap_le_original_noSeal d

theorem Sym_compiledMap_eq [NeZero n]
    (_hEndpointSeal :
      ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ Sym d.compiledMap →
        EndpointSeal (f := f) σ)
    (hSymf : Sym f = G) :
    Sym d.compiledMap = G :=
  Sym_compiledMap_eq_noSeal d hSymf

theorem Sym_compiledMap_eq_of_outsideStab [NeZero n]
    (_hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    (_hCompiledOutside : Sym d.compiledMap ≤ outsideStab G)
    (hSymf : Sym f = G) :
    Sym d.compiledMap = G :=
  Sym_compiledMap_eq_noSeal d hSymf

theorem toFPFRepresentable [NeZero n]
    (_hEndpointSeal :
      ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ Sym d.compiledMap →
        EndpointSeal (f := f) σ)
    (hSymf : Sym f = G) :
    FPFRepresentable G :=
  toFPFRepresentable_noSeal d hSymf

theorem toFPFRepresentable_of_outsideStab [NeZero n]
    (_hOutsideSeal : OutsideStabEndpointSeal (G := G) (f := f))
    (_hCompiledOutside : Sym d.compiledMap ≤ outsideStab G)
    (hSymf : Sym f = G) :
    FPFRepresentable G :=
  toFPFRepresentable_noSeal d hSymf

end BothHalvesCollisionCompilerData

end PermGroupBoolean.Q2fpf
