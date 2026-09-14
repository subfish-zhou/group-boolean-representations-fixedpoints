import PermGroupBoolean.Q2.Q2
import PermGroupBoolean.Q2fpf.Definitions
import PermGroupBoolean.Q2fpf.ProductDirectFPF
import PermGroupBoolean.Q2nono.StructuralComposition_Product
import Mathlib.GroupTheory.GroupAction.Transitive

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)

@[simp] theorem boolSeq_one_rightAct {k : ℕ} (σ : Perm k) :
    (BoolSeq.one : BoolSeq k).rightAct σ = BoolSeq.one := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.one]

@[simp] theorem boolSeq_complement_rightAct {k : ℕ}
    (x : BoolSeq k) (σ : Perm k) :
    (x.rightAct σ).complement = (x.complement).rightAct σ := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.complement]

theorem boolSeq_one_ne_zero {k : ℕ} (hk : k ≠ 0) :
    (BoolSeq.one : BoolSeq k) ≠ BoolSeq.zero := by
  intro h
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hi := congrFun h i0
  simp [BoolSeq.one, BoolSeq.zero] at hi

theorem boolSeq_complement_ne_self {k : ℕ}
    (hk : k ≠ 0) (x : BoolSeq k) :
    x.complement ≠ x := by
  intro h
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hi := congrFun h i0
  cases hxi : x i0 <;> simp [BoolSeq.complement, hxi] at hi

def pureLeftRows (m n : ℕ) : Set (BoolSeq (m + n)) :=
  {x | rightPart x = BoolSeq.zero ∧
    x ≠ BoolSeq.zero ∧ x ≠ leftBlockIndicator m n}

def pureRightRows (m n : ℕ) : Set (BoolSeq (m + n)) :=
  {x | leftPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero}

noncomputable def subdirectSeamCompiledCore
    (m n : ℕ)
    (leftEndpoint : BoolSeq m → BoolSeq m)
    (rightEndpoint : BoolSeq n → BoolSeq n)
    (seamSource : Set (BoolSeq (m + n)))
    (seamOutput : BoolSeq (m + n) → BoolSeq (m + n)) :
    BoolSeq (m + n) → BoolSeq (m + n) := by
  classical
  intro x
  exact if x = leftBlockIndicator m n then
    BoolSeq.zero
  else if x ∈ pureLeftRows m n then
    joinSeq (leftEndpoint (leftPart x)) BoolSeq.one
  else if x ∈ pureRightRows m n then
    joinSeq BoolSeq.one (rightEndpoint (rightPart x))
  else if x ∈ seamSource then
    seamOutput x
  else
    x.complement

theorem subdirectSeamCompiledCore_symm_le_ambient
    {m n : ℕ}
    {leftEndpoint : BoolSeq m → BoolSeq m}
    {rightEndpoint : BoolSeq n → BoolSeq n}
    {leftFactor : Subgroup (Perm m)}
    {rightFactor : Subgroup (Perm n)}
    {seamSource : Set (BoolSeq (m + n))}
    {seamOutput : BoolSeq (m + n) → BoolSeq (m + n)}
    (hm : m ≠ 0)
    (hn : n ≠ 0)
    (hLeftSwap : BooleanQ2.ProductDirectFPF.EndpointSwap leftEndpoint)
    (hRightSwap : BooleanQ2.ProductDirectFPF.EndpointSwap rightEndpoint)
    (hLeftSymm : Sym leftEndpoint = leftFactor)
    (hRightSymm : Sym rightEndpoint = rightFactor)
    (hSeamOutputNonzero : ∀ x ∈ seamSource, seamOutput x ≠ BoolSeq.zero) :
    Sym (subdirectSeamCompiledCore m n leftEndpoint rightEndpoint seamSource seamOutput) ≤
      leftFactor.blockDiag rightFactor := by
  intro σ hσ
  let core :=
    subdirectSeamCompiledCore m n leftEndpoint rightEndpoint seamSource seamOutput
  have hZeroAtMarker : core (leftBlockIndicator m n) = BoolSeq.zero := by
    simp [core, subdirectSeamCompiledCore]
  have hMarkerPreimage :
      core ((leftBlockIndicator m n).rightAct σ) = BoolSeq.zero := by
    have hAt := hσ (leftBlockIndicator m n)
    simpa [core, hZeroAtMarker, rightAct_zero_perm] using hAt
  have hMarkerFixed : (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n := by
    by_contra hneq
    have hneOne : (leftBlockIndicator m n).rightAct σ ≠ BoolSeq.one := by
      intro hOne
      have hback := congrArg (fun x => x.rightAct σ⁻¹) hOne
      have hEq : ((leftBlockIndicator m n).rightAct σ).rightAct σ⁻¹ =
          leftBlockIndicator m n := by
        ext i
        simp [BoolSeq.rightAct]
      have hOneFix : (BoolSeq.one : BoolSeq (m + n)).rightAct σ⁻¹ = BoolSeq.one := by
        exact boolSeq_one_rightAct (σ := σ⁻¹)
      have hcontra : leftBlockIndicator m n = BoolSeq.one := by
        simpa [hEq, hOneFix] using hback
      have hright := congrArg rightPart hcontra
      exact boolSeq_one_ne_zero hn (by simpa [leftBlockIndicator] using hright.symm)
    have hcases :
        (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n ∨
          (leftBlockIndicator m n).rightAct σ = BoolSeq.one := by
      classical
      let x := (leftBlockIndicator m n).rightAct σ
      have hprex : core x = BoolSeq.zero := by
        simpa [x] using hMarkerPreimage
      by_cases hxSeal : x = leftBlockIndicator m n
      · exact Or.inl (by simpa [x] using hxSeal)
      · by_cases hxPureLeft : x ∈ pureLeftRows m n
        · have hOut :
              core x =
                joinSeq (leftEndpoint (leftPart x)) BoolSeq.one := by
            simp [core, subdirectSeamCompiledCore, hxSeal, hxPureLeft]
          have hR := congrArg rightPart (hOut.symm.trans hprex)
          exact False.elim (boolSeq_one_ne_zero hn (by simpa using hR))
        · by_cases hxPureRight : x ∈ pureRightRows m n
          · have hOut :
                core x =
                  joinSeq BoolSeq.one (rightEndpoint (rightPart x)) := by
              simp [core, subdirectSeamCompiledCore, hxSeal, hxPureLeft, hxPureRight]
            have hL := congrArg leftPart (hOut.symm.trans hprex)
            exact False.elim (boolSeq_one_ne_zero hm (by simpa using hL))
          · by_cases hxSeam : x ∈ seamSource
            · have hOut : core x = seamOutput x := by
                simp [core, subdirectSeamCompiledCore, hxSeal, hxPureLeft, hxPureRight, hxSeam]
              exact False.elim (hSeamOutputNonzero x hxSeam (by simpa [hOut] using hprex))
            · have hOut : core x = x.complement := by
                simp [core, subdirectSeamCompiledCore, hxSeal, hxPureLeft, hxPureRight, hxSeam]
              have hxComp : x.complement = BoolSeq.zero := by
                simpa [hOut] using hprex
              exact Or.inr (by
                simpa [x] using
                  (BooleanQ2.ProductDirectFPF.complement_eq_zero_iff x).1 hxComp)
    rcases hcases with hfix | hone
    · exact hneq hfix
    · exact hneOne hone
  rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed (m := m) (n := n) hMarkerFixed with
    ⟨α, τ, hσeq⟩
  have hαsym : α ∈ Sym leftEndpoint := by
    intro xL
    by_cases hx0 : xL = BoolSeq.zero
    · subst hx0
      calc
        leftEndpoint ((BoolSeq.zero : BoolSeq m).rightAct α)
            = leftEndpoint BoolSeq.zero := by simp [rightAct_zero_perm]
        _ = BoolSeq.one := hLeftSwap.1
        _ = (BoolSeq.one : BoolSeq m).rightAct α := by
              simp [boolSeq_one_rightAct]
        _ = (leftEndpoint BoolSeq.zero).rightAct α := by rw [hLeftSwap.1]
    · by_cases hx1 : xL = BoolSeq.one
      · subst hx1
        calc
          leftEndpoint ((BoolSeq.one : BoolSeq m).rightAct α)
              = leftEndpoint BoolSeq.one := by simp [boolSeq_one_rightAct]
          _ = BoolSeq.zero := hLeftSwap.2
          _ = (BoolSeq.zero : BoolSeq m).rightAct α := by simp [rightAct_zero_perm]
          _ = (leftEndpoint BoolSeq.one).rightAct α := by rw [hLeftSwap.2]
      · let y : BoolSeq (m + n) := joinSeq xL BoolSeq.zero
        have hySeal : y ≠ leftBlockIndicator m n := by
          intro hy
          have hleft := congrArg leftPart hy
          exact hx1 (by simpa [y, leftBlockIndicator] using hleft)
        have hyPure : y ∈ pureLeftRows m n := by
          refine ⟨by simp [y], ?_, hySeal⟩
          exact joinSeq_ne_zero_of_left_ne_zero (n := n) hx0
        have hyActPure :
            y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ pureLeftRows m n := by
          refine ⟨by simpa [y, rightPart_rightAct_blockDiag], ?_, ?_⟩
          · intro h0
            exact hx0 ((rightAct_eq_zero_iff xL α).1 (by simpa [y] using congrArg leftPart h0))
          · intro hSeal
            have hleft : xL.rightAct α = BoolSeq.one := by
              simpa [y, leftBlockIndicator, leftPart_rightAct_blockDiag] using congrArg leftPart hSeal
            exact hx1
              ((BooleanQ2.ProductDirectFPF.rightAct_eq_one_iff xL α).1 hleft)
        have hEval :
            core (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
              (core y).rightAct (blockDiagPerm (m := m) (n := n) α τ) := by
          simpa [core, hσeq] using hσ y
        have hLHS :
            core (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
              joinSeq
                (leftEndpoint
                  (leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ))))
                BoolSeq.one := by
          simp [core, subdirectSeamCompiledCore, hyActPure.2.2, hyActPure]
        have hRHS :
            core y =
              joinSeq (leftEndpoint (leftPart y)) BoolSeq.one := by
          simp [core, subdirectSeamCompiledCore, hySeal, hyPure]
        have hComm :
            joinSeq
              (leftEndpoint
                (leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ))))
              BoolSeq.one =
            (joinSeq (leftEndpoint (leftPart y)) BoolSeq.one).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
          simpa [hLHS, hRHS] using hEval
        have hleft := congrArg leftPart hComm
        simpa [y, leftPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag] using hleft
  have hτsym : τ ∈ Sym rightEndpoint := by
    intro xR
    by_cases hx0 : xR = BoolSeq.zero
    · subst hx0
      calc
        rightEndpoint ((BoolSeq.zero : BoolSeq n).rightAct τ)
            = rightEndpoint BoolSeq.zero := by simp [rightAct_zero_perm]
        _ = BoolSeq.one := hRightSwap.1
        _ = (BoolSeq.one : BoolSeq n).rightAct τ := by
              simp [boolSeq_one_rightAct]
        _ = (rightEndpoint BoolSeq.zero).rightAct τ := by rw [hRightSwap.1]
    · let y : BoolSeq (m + n) := joinSeq BoolSeq.zero xR
      have hySeal : y ≠ leftBlockIndicator m n := by
        intro hy
        have hleft := congrArg leftPart hy
        exact boolSeq_one_ne_zero hm (by simpa [y, leftBlockIndicator] using hleft.symm)
      have hyPureRight : y ∈ pureRightRows m n := by
        refine ⟨by simp [y], ?_⟩
        exact joinSeq_ne_zero_of_right_ne_zero (m := m) hx0
      have hyNotPureLeft : y ∉ pureLeftRows m n := by
        intro hy
        exact hx0 (by simpa [y] using hy.1)
      have hyActPureRight :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ pureRightRows m n := by
        refine ⟨by simpa [y, leftPart_rightAct_blockDiag], ?_⟩
        intro h0
        exact hx0 ((rightAct_eq_zero_iff xR τ).1 (by simpa [y] using congrArg rightPart h0))
      have hyActNotPureLeft :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∉ pureLeftRows m n := by
        intro hy
        have hR0 : rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) = BoolSeq.zero :=
          hy.1
        have hxR0 : xR = BoolSeq.zero := by
          exact (rightAct_eq_zero_iff xR τ).1
            (by simpa [y, rightPart_rightAct_blockDiag] using hR0)
        exact hx0 hxR0
      have hyActSealFalse :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ≠ leftBlockIndicator m n := by
        intro hSealAct
        have hL0 : leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) = BoolSeq.zero :=
          hyActPureRight.1
        exact boolSeq_one_ne_zero hm
          (by simpa [leftBlockIndicator, hSealAct] using hL0)
      have hEval :
          core (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
            (core y).rightAct (blockDiagPerm (m := m) (n := n) α τ) := by
        simpa [core, hσeq] using hσ y
      have hLHS :
          core (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
            joinSeq BoolSeq.one
              (rightEndpoint
                (rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)))) := by
        simp [core, subdirectSeamCompiledCore, hyActPureRight, hyActNotPureLeft, hyActSealFalse]
      have hRHS :
          core y =
            joinSeq BoolSeq.one (rightEndpoint (rightPart y)) := by
        simp [core, subdirectSeamCompiledCore, hyPureRight, hyNotPureLeft, hySeal]
      have hComm :
          joinSeq BoolSeq.one
            (rightEndpoint
              (rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)))) =
          (joinSeq BoolSeq.one (rightEndpoint (rightPart y))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := by
        simpa [hLHS, hRHS] using hEval
      have hright := congrArg rightPart hComm
      simpa [y, rightPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag] using hright
  have hα : α ∈ leftFactor := by
    simpa [hLeftSymm] using hαsym
  have hτ : τ ∈ rightFactor := by
    simpa [hRightSymm] using hτsym
  rw [mem_blockDiag_iff]
  exact ⟨α, hα, τ, hτ, hσeq⟩

/--
Conditional two-block subdirect seam compiler data.

`Sym = G` is intentionally **not** a field. Exactness is recovered in two steps:
ambient containment (`symm_le_ambient`) then seam coupling membership
(`coupling_decoder`).
-/
structure SubdirectSeamCodecData (m n : ℕ)
    (G : Subgroup (Perm (m + n))) where
  left_nonempty : m ≠ 0
  right_nonempty : n ≠ 0

  leftFactor : Subgroup (Perm m)
  rightFactor : Subgroup (Perm n)

  leftEndpoint : BoolSeq m → BoolSeq m
  rightEndpoint : BoolSeq n → BoolSeq n
  leftEndpoint_fixedPointFree : FixedPointFree leftEndpoint
  rightEndpoint_fixedPointFree : FixedPointFree rightEndpoint
  leftEndpoint_isGMap : IsGMap leftFactor leftEndpoint
  rightEndpoint_isGMap : IsGMap rightFactor rightEndpoint
  leftEndpoint_symm : Sym leftEndpoint = leftFactor
  rightEndpoint_symm : Sym rightEndpoint = rightFactor
  leftEndpoint_transitive : MulAction.IsPretransitive leftFactor (Fin m)
  rightEndpoint_transitive : MulAction.IsPretransitive rightFactor (Fin n)

  seamSource : Set (BoolSeq (m + n))
  seamOutput : BoolSeq (m + n) → BoolSeq (m + n)
  seamSource_mixed :
    ∀ x ∈ seamSource,
      leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero
  seamOutput_ne_self : ∀ x ∈ seamSource, seamOutput x ≠ x
  seamOutput_ne_complement :
    ∀ x ∈ seamSource, seamOutput x ≠ x.complement

  directedSeam : Set (BoolSeq (m + n) × BoolSeq (m + n))
  directedSeam_spec :
    directedSeam = { p | p.1 ∈ seamSource ∧ p.2 = seamOutput p.1 }

  target_le_ambient : G ≤ leftFactor.blockDiag rightFactor
  symm_le_ambient : Sym (subdirectSeamCompiledCore m n leftEndpoint rightEndpoint
      seamSource seamOutput) ≤ leftFactor.blockDiag rightFactor

  coupling_decoder :
    ∀ σ, σ ∈ leftFactor.blockDiag rightFactor →
      (σ ∈ G ↔
        preservesPairwise directedSeam σ ∧ preservesPairwise directedSeam σ⁻¹)

namespace SubdirectSeamCodecData

variable {m n : ℕ}
variable {G : Subgroup (Perm (m + n))}

def ambientSubgroup (d : SubdirectSeamCodecData m n G) :
    Subgroup (Perm (m + n)) :=
  d.leftFactor.blockDiag d.rightFactor

def pureLeftDomain (_d : SubdirectSeamCodecData m n G) :
    Set (BoolSeq (m + n)) :=
  pureLeftRows m n

def pureRightDomain (_d : SubdirectSeamCodecData m n G) :
    Set (BoolSeq (m + n)) :=
  pureRightRows m n

noncomputable def subdirectSeamCompiled (d : SubdirectSeamCodecData m n G) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  subdirectSeamCompiledCore m n d.leftEndpoint d.rightEndpoint
    d.seamSource d.seamOutput

theorem ambient_decompose
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup) :
    ∃ α : Perm m, α ∈ d.leftFactor ∧
      ∃ τ : Perm n, τ ∈ d.rightFactor ∧
        σ = blockDiagPerm (m := m) (n := n) α τ := by
  change σ ∈ d.leftFactor.blockDiag d.rightFactor at hσ
  rw [mem_blockDiag_iff] at hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl⟩
  exact ⟨α, hα, τ, hτ, rfl⟩

theorem rightAct_injective (σ : Perm (m + n)) :
    Function.Injective (fun x : BoolSeq (m + n) => x.rightAct σ) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy (σ⁻¹ i)
  simpa [BoolSeq.rightAct] using hi

theorem blockSeal_fixed_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup) :
    (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n := by
  rcases d.ambient_decompose hσ with ⟨α, hα, τ, hτ, hσeq⟩
  simpa [hσeq] using
    (leftBlockIndicator_rightAct_blockDiag (m := m) (n := n) α τ)

theorem blockSeal_eq_iff_rightAct_eq_blockSeal_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    (x : BoolSeq (m + n)) :
    x = leftBlockIndicator m n ↔
      x.rightAct σ = leftBlockIndicator m n := by
  constructor
  · intro hx
    subst hx
    exact d.blockSeal_fixed_of_mem_ambient hσ
  · intro hx
    have hfix : (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n :=
      d.blockSeal_fixed_of_mem_ambient hσ
    apply rightAct_injective (m := m) (n := n) σ
    simpa [hfix] using hx

theorem pureLeft_mem_rightAct_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.pureLeftDomain) :
    x.rightAct σ ∈ d.pureLeftDomain := by
  change x ∈ pureLeftRows m n at hx
  change x.rightAct σ ∈ pureLeftRows m n
  rcases hx with ⟨hR0, hx0, hxSeal⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases d.ambient_decompose hσ with ⟨α, hα, τ, hτ, hσeq⟩
    simp [pureLeftRows, hσeq, hR0]
  · intro hZero
    exact hx0 ((rightAct_eq_zero_iff x σ).1 hZero)
  · intro hSealAct
    exact hxSeal ((d.blockSeal_eq_iff_rightAct_eq_blockSeal_of_mem_ambient hσ x).2 hSealAct)

theorem pureRight_mem_rightAct_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.pureRightDomain) :
    x.rightAct σ ∈ d.pureRightDomain := by
  change x ∈ pureRightRows m n at hx
  change x.rightAct σ ∈ pureRightRows m n
  rcases hx with ⟨hL0, hx0⟩
  refine ⟨?_, ?_⟩
  · rcases d.ambient_decompose hσ with ⟨α, hα, τ, hτ, hσeq⟩
    simp [pureRightRows, hσeq, hL0]
  · intro hZero
    exact hx0 ((rightAct_eq_zero_iff x σ).1 hZero)

theorem pureLeft_mem_iff_rightAct_mem_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    (x : BoolSeq (m + n)) :
    x ∈ d.pureLeftDomain ↔ x.rightAct σ ∈ d.pureLeftDomain := by
  constructor
  · intro hx
    exact d.pureLeft_mem_rightAct_of_mem_ambient hσ hx
  · intro hxAct
    have hσinv : σ⁻¹ ∈ d.ambientSubgroup := d.ambientSubgroup.inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.pureLeftDomain :=
      d.pureLeft_mem_rightAct_of_mem_ambient hσinv hxAct
    have hEq : (x.rightAct σ).rightAct σ⁻¹ = x := by
      ext i
      simp [BoolSeq.rightAct]
    exact hEq ▸ hBack

theorem pureRight_mem_iff_rightAct_mem_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    (x : BoolSeq (m + n)) :
    x ∈ d.pureRightDomain ↔ x.rightAct σ ∈ d.pureRightDomain := by
  constructor
  · intro hx
    exact d.pureRight_mem_rightAct_of_mem_ambient hσ hx
  · intro hxAct
    have hσinv : σ⁻¹ ∈ d.ambientSubgroup := d.ambientSubgroup.inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.pureRightDomain :=
      d.pureRight_mem_rightAct_of_mem_ambient hσinv hxAct
    have hEq : (x.rightAct σ).rightAct σ⁻¹ = x := by
      ext i
      simp [BoolSeq.rightAct]
    exact hEq ▸ hBack

theorem mixed_mem_rightAct_of_mem_ambient
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ d.ambientSubgroup)
    {x : BoolSeq (m + n)}
    (hx : leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero) :
    leftPart (x.rightAct σ) ≠ BoolSeq.zero ∧
      rightPart (x.rightAct σ) ≠ BoolSeq.zero := by
  rcases hx with ⟨hL0, hR0⟩
  rcases d.ambient_decompose hσ with ⟨α, hα, τ, hτ, hσeq⟩
  refine ⟨?_, ?_⟩
  · intro hZero
    apply hL0
    exact (rightAct_eq_zero_iff (leftPart x) α).1 (by simpa [hσeq] using hZero)
  · intro hZero
    apply hR0
    exact (rightAct_eq_zero_iff (rightPart x) τ).1 (by simpa [hσeq] using hZero)

theorem mixed_not_pureLeft
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hx : leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero) :
    x ∉ d.pureLeftDomain := by
  intro hxPure
  exact hx.2 hxPure.1

theorem mixed_not_pureRight
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hx : leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero) :
    x ∉ d.pureRightDomain := by
  intro hxPure
  exact hx.1 hxPure.1

theorem mixed_ne_blockSeal
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hx : leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero) :
    x ≠ leftBlockIndicator m n := by
  intro h
  apply hx.2
  have hRight : rightPart (leftBlockIndicator m n) = BoolSeq.zero := by
    funext j
    simp [rightPart, leftBlockIndicator, joinSeq]
  rw [h]
  exact hRight

theorem subdirectSeamCompiled_of_pureLeft
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hx : x ∈ d.pureLeftDomain) :
    d.subdirectSeamCompiled x =
      joinSeq (d.leftEndpoint (leftPart x)) BoolSeq.one := by
  classical
  change x ∈ pureLeftRows m n at hx
  rcases hx with ⟨hR0, hx0, _hxSeal⟩
  simp [subdirectSeamCompiled, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hR0, hx0]

theorem subdirectSeamCompiled_of_pureRight
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ d.pureLeftDomain)
    (hx : x ∈ d.pureRightDomain) :
    d.subdirectSeamCompiled x =
      joinSeq BoolSeq.one (d.rightEndpoint (rightPart x)) := by
  classical
  change x ∉ pureLeftRows m n at hNotPureLeft
  change x ∈ pureRightRows m n at hx
  rcases hx with ⟨hL0, hx0⟩
  have hRnon : rightPart x ≠ BoolSeq.zero := by
    intro hR0
    exact hNotPureLeft ⟨hR0, hx0, hSeal⟩
  simp [subdirectSeamCompiled, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hRnon, hL0, hx0]

theorem subdirectSeamCompiled_of_seam
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    d.subdirectSeamCompiled x = d.seamOutput x := by
  classical
  have hxMixed := d.seamSource_mixed x hx
  have hSeal : x ≠ leftBlockIndicator m n := d.mixed_ne_blockSeal hxMixed
  have hNotPureLeft : x ∉ d.pureLeftDomain := d.mixed_not_pureLeft hxMixed
  have hNotPureRight : x ∉ d.pureRightDomain := d.mixed_not_pureRight hxMixed
  have hNotPureLeft' : ¬ (rightPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    intro h
    exact hxMixed.2 h.1
  have hNotPureRight' : ¬ (leftPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    intro h
    exact hxMixed.1 h.1
  simp [subdirectSeamCompiled, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hNotPureLeft', hNotPureRight', hx]

theorem subdirectSeamCompiled_of_background
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ d.pureLeftDomain)
    (hNotPureRight : x ∉ d.pureRightDomain)
    (hNotSeam : x ∉ d.seamSource) :
    d.subdirectSeamCompiled x = x.complement := by
  classical
  change x ∉ pureLeftRows m n at hNotPureLeft
  change x ∉ pureRightRows m n at hNotPureRight
  have hNotPureLeft' : ¬ (rightPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    intro h
    exact hNotPureLeft ⟨h.1, h.2, hSeal⟩
  have hNotPureRight' : ¬ (leftPart x = BoolSeq.zero ∧ x ≠ BoolSeq.zero) := by
    exact hNotPureRight
  simp [subdirectSeamCompiled, subdirectSeamCompiledCore, pureLeftRows, pureRightRows,
    hSeal, hNotPureLeft', hNotPureRight', hNotSeam]

theorem seam_noncomplement_of_mem
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    d.subdirectSeamCompiled x ≠ x.complement := by
  rw [d.subdirectSeamCompiled_of_seam hx]
  exact d.seamOutput_ne_complement x hx

theorem seam_mem_of_mixed_noncomplement
    (d : SubdirectSeamCodecData m n G)
    {x : BoolSeq (m + n)}
    (hxMixed : leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero)
    (hNonComp : d.subdirectSeamCompiled x ≠ x.complement) :
    x ∈ d.seamSource := by
  by_contra hxSeam
  have hSeal : x ≠ leftBlockIndicator m n := d.mixed_ne_blockSeal hxMixed
  have hNotPureLeft : x ∉ d.pureLeftDomain := d.mixed_not_pureLeft hxMixed
  have hNotPureRight : x ∉ d.pureRightDomain := d.mixed_not_pureRight hxMixed
  have hbg :
      d.subdirectSeamCompiled x = x.complement :=
    d.subdirectSeamCompiled_of_background hSeal hNotPureLeft hNotPureRight hxSeam
  exact hNonComp hbg

theorem ambientContainment_of_mem_Sym
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ Sym d.subdirectSeamCompiled) :
    σ ∈ d.ambientSubgroup := by
  change σ ∈ Sym (subdirectSeamCompiledCore m n d.leftEndpoint d.rightEndpoint
    d.seamSource d.seamOutput) at hσ
  exact d.symm_le_ambient hσ

theorem preservesPairwise_directedSeam_of_mem_G
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ G) :
    preservesPairwise d.directedSeam σ ∧ preservesPairwise d.directedSeam σ⁻¹ := by
  have hAmbient : σ ∈ d.ambientSubgroup := d.target_le_ambient hσ
  exact (d.coupling_decoder σ hAmbient).1 hσ

theorem seam_mem_rightAct_of_mem_G
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    x.rightAct σ ∈ d.seamSource := by
  have hPres := d.preservesPairwise_directedSeam_of_mem_G hσ
  have hPair : (x, d.seamOutput x) ∈ d.directedSeam := by
    simpa [d.directedSeam_spec] using
      (show x ∈ d.seamSource ∧ d.seamOutput x = d.seamOutput x from ⟨hx, rfl⟩)
  have hMoved := hPres.1 (x, d.seamOutput x) hPair
  exact (by
    simpa [d.directedSeam_spec] using hMoved :
      x.rightAct σ ∈ d.seamSource ∧
        (d.seamOutput x).rightAct σ = d.seamOutput (x.rightAct σ)).1

theorem seam_mem_iff_rightAct_mem_of_mem_G
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ G)
    (x : BoolSeq (m + n)) :
    x ∈ d.seamSource ↔ x.rightAct σ ∈ d.seamSource := by
  constructor
  · intro hx
    exact d.seam_mem_rightAct_of_mem_G hσ hx
  · intro hxAct
    have hσinv : σ⁻¹ ∈ G := G.inv_mem hσ
    have hBack : (x.rightAct σ).rightAct σ⁻¹ ∈ d.seamSource :=
      d.seam_mem_rightAct_of_mem_G hσinv hxAct
    have hEq : (x.rightAct σ).rightAct σ⁻¹ = x := by
      ext i
      simp [BoolSeq.rightAct]
    exact hEq ▸ hBack

theorem subdirectSeamCompiled_fixedPointFree
    (d : SubdirectSeamCodecData m n G) :
    FixedPointFree d.subdirectSeamCompiled := by
  intro x hx
  by_cases hSeal : x = leftBlockIndicator m n
  · subst hSeal
    have hOneNeZero : (BoolSeq.one : BoolSeq m) ≠ BoolSeq.zero :=
      boolSeq_one_ne_zero d.left_nonempty
    have hMarkerNeZero :
        leftBlockIndicator m n ≠ BoolSeq.zero :=
      leftBlockIndicator_ne_zero_of_nonzero_left
        (m := m) (n := n) (x := (BoolSeq.one : BoolSeq m)) hOneNeZero
    have hZeroEq : (BoolSeq.zero : BoolSeq (m + n)) = leftBlockIndicator m n := by
      simpa [subdirectSeamCompiled, subdirectSeamCompiledCore] using hx
    exact hMarkerNeZero hZeroEq.symm
  · by_cases hPureLeft : x ∈ d.pureLeftDomain
    · have hOut : d.subdirectSeamCompiled x =
          joinSeq (d.leftEndpoint (leftPart x)) BoolSeq.one :=
        d.subdirectSeamCompiled_of_pureLeft hSeal hPureLeft
      have hRight := congrArg rightPart hx
      have hOneEq : (BoolSeq.one : BoolSeq n) = rightPart x := by
        simpa [hOut] using hRight
      have hOneNeZero : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero :=
        boolSeq_one_ne_zero d.right_nonempty
      exact hOneNeZero (hOneEq.trans hPureLeft.1)
    · by_cases hPureRight : x ∈ d.pureRightDomain
      · have hOut : d.subdirectSeamCompiled x =
            joinSeq BoolSeq.one (d.rightEndpoint (rightPart x)) :=
          d.subdirectSeamCompiled_of_pureRight hSeal hPureLeft hPureRight
        have hLeft := congrArg leftPart hx
        have hOneEq : (BoolSeq.one : BoolSeq m) = leftPart x := by
          simpa [hOut] using hLeft
        have hOneNeZero : (BoolSeq.one : BoolSeq m) ≠ BoolSeq.zero :=
          boolSeq_one_ne_zero d.left_nonempty
        exact hOneNeZero (hOneEq.trans hPureRight.1)
      · by_cases hSeam : x ∈ d.seamSource
        · have hOut : d.subdirectSeamCompiled x = d.seamOutput x :=
            d.subdirectSeamCompiled_of_seam hSeam
          have hFix : d.seamOutput x = x := by
            simpa [hOut] using hx
          exact (d.seamOutput_ne_self x hSeam) hFix
        · have hOut : d.subdirectSeamCompiled x = x.complement :=
            d.subdirectSeamCompiled_of_background hSeal hPureLeft hPureRight hSeam
          have hFix : x.complement = x := by simpa [hOut] using hx
          have hmn : m + n ≠ 0 := by
            intro hmn0
            exact d.left_nonempty (Nat.eq_zero_of_add_eq_zero_right hmn0)
          exact boolSeq_complement_ne_self hmn x hFix

theorem subdirectSeamCompiled_isGMap
    (d : SubdirectSeamCodecData m n G) :
    IsGMap G d.subdirectSeamCompiled := by
  intro σ hσ x
  have hAmbient : σ ∈ d.ambientSubgroup := d.target_le_ambient hσ
  rcases d.ambient_decompose hAmbient with ⟨α, hα, τ, hτ, hσeq⟩
  by_cases hSeal : x = leftBlockIndicator m n
  · subst hSeal
    have hSealAct : (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n := by
      simpa [hσeq] using
        (leftBlockIndicator_rightAct_blockDiag (m := m) (n := n) α τ)
    simp [subdirectSeamCompiled, subdirectSeamCompiledCore, hSealAct]
  · by_cases hPureLeft : x ∈ d.pureLeftDomain
    · have hPureLeftAct : x.rightAct σ ∈ d.pureLeftDomain :=
        d.pureLeft_mem_rightAct_of_mem_ambient hAmbient hPureLeft
      have hLHS : d.subdirectSeamCompiled (x.rightAct σ) =
          joinSeq (d.leftEndpoint (leftPart (x.rightAct σ))) BoolSeq.one :=
        d.subdirectSeamCompiled_of_pureLeft hPureLeftAct.2.2 hPureLeftAct
      have hRHS : d.subdirectSeamCompiled x =
          joinSeq (d.leftEndpoint (leftPart x)) BoolSeq.one :=
        d.subdirectSeamCompiled_of_pureLeft hSeal hPureLeft
      calc
        d.subdirectSeamCompiled (x.rightAct σ)
            = joinSeq (d.leftEndpoint (leftPart (x.rightAct σ))) BoolSeq.one := hLHS
        _ = joinSeq (d.leftEndpoint ((leftPart x).rightAct α)) BoolSeq.one := by
              simpa [hσeq]
        _ = joinSeq ((d.leftEndpoint (leftPart x)).rightAct α) BoolSeq.one := by
              simpa using congrArg (fun z => joinSeq z BoolSeq.one)
                (d.leftEndpoint_isGMap α hα (leftPart x))
        _ = (joinSeq (d.leftEndpoint (leftPart x)) BoolSeq.one).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
              simp [joinSeq_rightAct_blockDiag]
        _ = (d.subdirectSeamCompiled x).rightAct σ := by
              simpa [hσeq, hRHS]
    · by_cases hPureRight : x ∈ d.pureRightDomain
      · have hPureLeftActFalse : x.rightAct σ ∉ d.pureLeftDomain := by
          exact mt ((d.pureLeft_mem_iff_rightAct_mem_of_mem_ambient hAmbient x).2) hPureLeft
        have hPureRightAct : x.rightAct σ ∈ d.pureRightDomain :=
          d.pureRight_mem_rightAct_of_mem_ambient hAmbient hPureRight
        have hSealActFalse : x.rightAct σ ≠ leftBlockIndicator m n := by
          intro hEq
          exact hSeal ((d.blockSeal_eq_iff_rightAct_eq_blockSeal_of_mem_ambient hAmbient x).2 hEq)
        have hLHS : d.subdirectSeamCompiled (x.rightAct σ) =
            joinSeq BoolSeq.one (d.rightEndpoint (rightPart (x.rightAct σ))) :=
          d.subdirectSeamCompiled_of_pureRight hSealActFalse hPureLeftActFalse hPureRightAct
        have hRHS : d.subdirectSeamCompiled x =
            joinSeq BoolSeq.one (d.rightEndpoint (rightPart x)) :=
          d.subdirectSeamCompiled_of_pureRight hSeal hPureLeft hPureRight
        calc
          d.subdirectSeamCompiled (x.rightAct σ)
              = joinSeq BoolSeq.one (d.rightEndpoint (rightPart (x.rightAct σ))) := hLHS
          _ = joinSeq BoolSeq.one (d.rightEndpoint ((rightPart x).rightAct τ)) := by
                simpa [hσeq]
          _ = joinSeq BoolSeq.one ((d.rightEndpoint (rightPart x)).rightAct τ) := by
                simpa using congrArg (fun z => joinSeq BoolSeq.one z)
                  (d.rightEndpoint_isGMap τ hτ (rightPart x))
          _ = (joinSeq BoolSeq.one (d.rightEndpoint (rightPart x))).rightAct
                (blockDiagPerm (m := m) (n := n) α τ) := by
                simp [joinSeq_rightAct_blockDiag]
          _ = (d.subdirectSeamCompiled x).rightAct σ := by
                simpa [hσeq, hRHS]
      · by_cases hSeam : x ∈ d.seamSource
        · have hPres := d.preservesPairwise_directedSeam_of_mem_G hσ
          have hPair : (x, d.seamOutput x) ∈ d.directedSeam := by
            simpa [d.directedSeam_spec] using
              (show x ∈ d.seamSource ∧ d.seamOutput x = d.seamOutput x from ⟨hSeam, rfl⟩)
          have hMoved := hPres.1 (x, d.seamOutput x) hPair
          have hMovedData :
              x.rightAct σ ∈ d.seamSource ∧
                (d.seamOutput x).rightAct σ = d.seamOutput (x.rightAct σ) := by
            simpa [d.directedSeam_spec] using hMoved
          have hLHS : d.subdirectSeamCompiled (x.rightAct σ) =
              d.seamOutput (x.rightAct σ) :=
            d.subdirectSeamCompiled_of_seam hMovedData.1
          have hRHS : d.subdirectSeamCompiled x = d.seamOutput x :=
            d.subdirectSeamCompiled_of_seam hSeam
          calc
            d.subdirectSeamCompiled (x.rightAct σ)
                = d.seamOutput (x.rightAct σ) := hLHS
            _ = (d.seamOutput x).rightAct σ := hMovedData.2.symm
            _ = (d.subdirectSeamCompiled x).rightAct σ := by simpa [hRHS]
        · have hSealActFalse : x.rightAct σ ≠ leftBlockIndicator m n := by
            intro hEq
            exact hSeal ((d.blockSeal_eq_iff_rightAct_eq_blockSeal_of_mem_ambient hAmbient x).2 hEq)
          have hPureLeftActFalse : x.rightAct σ ∉ d.pureLeftDomain := by
            exact mt ((d.pureLeft_mem_iff_rightAct_mem_of_mem_ambient hAmbient x).2) hPureLeft
          have hPureRightActFalse : x.rightAct σ ∉ d.pureRightDomain := by
            exact mt ((d.pureRight_mem_iff_rightAct_mem_of_mem_ambient hAmbient x).2) hPureRight
          have hSeamActFalse : x.rightAct σ ∉ d.seamSource := by
            exact mt ((d.seam_mem_iff_rightAct_mem_of_mem_G hσ x).2) hSeam
          have hLHS : d.subdirectSeamCompiled (x.rightAct σ) = (x.rightAct σ).complement :=
            d.subdirectSeamCompiled_of_background
              hSealActFalse hPureLeftActFalse hPureRightActFalse hSeamActFalse
          have hRHS : d.subdirectSeamCompiled x = x.complement :=
            d.subdirectSeamCompiled_of_background hSeal hPureLeft hPureRight hSeam
          calc
            d.subdirectSeamCompiled (x.rightAct σ)
                = (x.rightAct σ).complement := hLHS
            _ = (x.complement).rightAct σ := by
                  simpa using (boolSeq_complement_rightAct x σ).symm
            _ = (d.subdirectSeamCompiled x).rightAct σ := by simpa [hRHS]

theorem preservesPairwise_directedSeam_of_mem_Sym
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ Sym d.subdirectSeamCompiled) :
    preservesPairwise d.directedSeam σ := by
  intro p hp
  have hPairData : p.1 ∈ d.seamSource ∧ p.2 = d.seamOutput p.1 := by
    simpa [d.directedSeam_spec] using hp
  have hxMixed := d.seamSource_mixed p.1 hPairData.1
  have hAmbient : σ ∈ d.ambientSubgroup := d.ambientContainment_of_mem_Sym hσ
  have hxMixedAct := d.mixed_mem_rightAct_of_mem_ambient hAmbient hxMixed
  have hxNonComp : d.subdirectSeamCompiled p.1 ≠ p.1.complement :=
    d.seam_noncomplement_of_mem hPairData.1
  have hxActNonComp :
      d.subdirectSeamCompiled (p.1.rightAct σ) ≠ (p.1.rightAct σ).complement := by
    intro hComp
    have hAct :
        (d.subdirectSeamCompiled p.1).rightAct σ = (p.1.complement).rightAct σ := by
      calc
        (d.subdirectSeamCompiled p.1).rightAct σ
            = d.subdirectSeamCompiled (p.1.rightAct σ) := by simpa using (hσ p.1).symm
        _ = (p.1.rightAct σ).complement := hComp
        _ = (p.1.complement).rightAct σ := by
              simpa using (boolSeq_complement_rightAct p.1 σ).symm
    exact hxNonComp (rightAct_injective (m := m) (n := n) σ hAct)
  have hxSeamAct : p.1.rightAct σ ∈ d.seamSource :=
    d.seam_mem_of_mixed_noncomplement hxMixedAct hxActNonComp
  have hOutAct : d.subdirectSeamCompiled (p.1.rightAct σ) =
      d.seamOutput (p.1.rightAct σ) :=
    d.subdirectSeamCompiled_of_seam hxSeamAct
  have hOutViaSym :
      d.subdirectSeamCompiled (p.1.rightAct σ) = (d.seamOutput p.1).rightAct σ := by
    calc
      d.subdirectSeamCompiled (p.1.rightAct σ)
          = (d.subdirectSeamCompiled p.1).rightAct σ := hσ p.1
      _ = (d.seamOutput p.1).rightAct σ := by
            simpa [d.subdirectSeamCompiled_of_seam hPairData.1]
  have hOut : p.2.rightAct σ = d.seamOutput (p.1.rightAct σ) := by
    have hOutEq : (d.seamOutput p.1).rightAct σ =
        d.seamOutput (p.1.rightAct σ) := by
      exact hOutViaSym.symm.trans hOutAct
    calc
      p.2.rightAct σ = (d.seamOutput p.1).rightAct σ := by simpa [hPairData.2]
      _ = d.seamOutput (p.1.rightAct σ) := hOutEq
  exact by
    simpa [d.directedSeam_spec] using
      (show p.1.rightAct σ ∈ d.seamSource ∧ p.2.rightAct σ = d.seamOutput (p.1.rightAct σ) from
        ⟨hxSeamAct, hOut⟩)

theorem symm_preserves_directedSeam
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ Sym d.subdirectSeamCompiled) :
    preservesPairwise d.directedSeam σ ∧ preservesPairwise d.directedSeam σ⁻¹ := by
  refine ⟨d.preservesPairwise_directedSeam_of_mem_Sym hσ, ?_⟩
  have hσinv : σ⁻¹ ∈ Sym d.subdirectSeamCompiled := (Sym _).inv_mem hσ
  exact d.preservesPairwise_directedSeam_of_mem_Sym hσinv

theorem couplingMembership_of_mem_Sym
    (d : SubdirectSeamCodecData m n G)
    {σ : Perm (m + n)}
    (hσ : σ ∈ Sym d.subdirectSeamCompiled) :
    σ ∈ G := by
  have hAmbient : σ ∈ d.ambientSubgroup := d.ambientContainment_of_mem_Sym hσ
  have hPres :
      preservesPairwise d.directedSeam σ ∧
        preservesPairwise d.directedSeam σ⁻¹ :=
    d.symm_preserves_directedSeam hσ
  exact (d.coupling_decoder σ hAmbient).2 hPres

theorem graphStabIn_ambient_directedSeam_eq
    (d : SubdirectSeamCodecData m n G) :
    graphStabIn d.ambientSubgroup d.directedSeam = G := by
  apply le_antisymm
  · intro σ hσ
    rcases (graphStabIn_mem_iff d.ambientSubgroup d.directedSeam σ).1 hσ with
      ⟨hAmbient, hForward, hBackward⟩
    exact (d.coupling_decoder σ hAmbient).2 ⟨hForward, hBackward⟩
  · intro σ hσ
    have hAmbient : σ ∈ d.ambientSubgroup := d.target_le_ambient hσ
    have hPres : preservesPairwise d.directedSeam σ ∧
        preservesPairwise d.directedSeam σ⁻¹ :=
      (d.coupling_decoder σ hAmbient).1 hσ
    exact (graphStabIn_mem_iff d.ambientSubgroup d.directedSeam σ).2
      ⟨hAmbient, hPres.1, hPres.2⟩

theorem sym_subdirectSeamCompiled_eq
    (d : SubdirectSeamCodecData m n G) :
    Sym d.subdirectSeamCompiled = G := by
  apply le_antisymm
  · intro σ hσ
    exact d.couplingMembership_of_mem_Sym hσ
  · exact IsGMap.le_Sym d.subdirectSeamCompiled_isGMap

theorem subdirectSeamCompiled_fpfRepresentable
    (d : SubdirectSeamCodecData m n G) :
    FPFRepresentable G := by
  exact ⟨d.subdirectSeamCompiled,
    d.sym_subdirectSeamCompiled_eq,
    d.subdirectSeamCompiled_fixedPointFree⟩

end SubdirectSeamCodecData

end PermGroupBoolean.Q2fpf
