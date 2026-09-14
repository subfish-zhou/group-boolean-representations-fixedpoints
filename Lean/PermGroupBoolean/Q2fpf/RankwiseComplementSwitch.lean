import PermGroupBoolean.Q2.Q2

open PermGroupBoolean
open BoolSeq
open BooleanQ2

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-- Rank of a Boolean sequence: `|λ(x)|`. -/
def boolRank (x : BoolSeq n) : ℕ :=
  x.lambda.card

@[simp] theorem boolRank_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    boolRank (x.rightAct σ) = boolRank x := by
  simp [boolRank, BoolSeq.lambda_rightAct]

theorem boolRank_complement (x : BoolSeq n) :
    boolRank x.complement = n - boolRank x := by
  unfold boolRank
  simpa [BoolSeq.lambda_complement] using Finset.card_compl (x.lambda)

@[simp] theorem boolRank_complement_complement (x : BoolSeq n) :
    boolRank x.complement.complement = boolRank x := by
  simp

@[simp] theorem complement_rightAct (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (x.rightAct σ).complement = (x.complement).rightAct σ := by
  funext i
  simp [BoolSeq.rightAct, BoolSeq.complement]

/-- Complement-invariance for a rank-pair predicate. -/
def RankPairComplementInvariant (ε : ℕ → ℕ → Prop) : Prop :=
  ∀ a b, ε a b ↔ ε b a

/-- Rankwise complement switch: complement exactly on selected rank pairs. -/
def rankwiseComplementSwitch (ε : ℕ → ℕ → Prop) [DecidableRel ε] :
    BoolSeq n → BoolSeq n := fun x =>
  if ε (boolRank x) (boolRank x.complement) then x.complement else x

/-- Right-action naturality (`S_n`-equivariance) of the rankwise complement switch. -/
theorem rankwiseComplementSwitch_rightAct
    (ε : ℕ → ℕ → Prop) [DecidableRel ε]
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    rankwiseComplementSwitch ε (x.rightAct σ) =
      (rankwiseComplementSwitch ε x).rightAct σ := by
  have hRank : boolRank (x.rightAct σ) = boolRank x := boolRank_rightAct x σ
  by_cases h : ε (boolRank x) (boolRank x.complement)
  · simp [rankwiseComplementSwitch, h, hRank, complement_rightAct]
  · simp [rankwiseComplementSwitch, h, hRank, complement_rightAct]

/-- Involutivity of the rankwise complement switch under complement-invariant `ε`. -/
theorem rankwiseComplementSwitch_involutive
    (ε : ℕ → ℕ → Prop) [DecidableRel ε]
    (hε : RankPairComplementInvariant ε) :
    Function.Involutive (rankwiseComplementSwitch (n := n) ε) := by
  intro x
  by_cases h : ε (boolRank x) (boolRank x.complement)
  · have hs : ε (boolRank x.complement) (boolRank x) := (hε _ _).1 h
    simp [rankwiseComplementSwitch, h, hs]
  · simp [rankwiseComplementSwitch, h]

theorem rankwiseComplementSwitch_bijective
    (ε : ℕ → ℕ → Prop) [DecidableRel ε]
    (hε : RankPairComplementInvariant ε) :
    Function.Bijective (rankwiseComplementSwitch (n := n) ε) :=
  (rankwiseComplementSwitch_involutive (n := n) ε hε).bijective

theorem rankwiseComplementSwitch_injective
    (ε : ℕ → ℕ → Prop) [DecidableRel ε]
    (hε : RankPairComplementInvariant ε) :
    Function.Injective (rankwiseComplementSwitch (n := n) ε) :=
  (rankwiseComplementSwitch_bijective (n := n) ε hε).1

theorem rankwiseComplementSwitch_surjective
    (ε : ℕ → ℕ → Prop) [DecidableRel ε]
    (hε : RankPairComplementInvariant ε) :
    Function.Surjective (rankwiseComplementSwitch (n := n) ε) :=
  (rankwiseComplementSwitch_bijective (n := n) ε hε).2

/-- Right-action naturality for endomaps on `BoolSeq n`. -/
def RightActNatural (s : BoolSeq n → BoolSeq n) : Prop :=
  ∀ x σ, s (x.rightAct σ) = (s x).rightAct σ

theorem rankwiseComplementSwitch_natural
    (ε : ℕ → ℕ → Prop) [DecidableRel ε] :
    RightActNatural (rankwiseComplementSwitch (n := n) ε) := by
  intro x σ
  exact rankwiseComplementSwitch_rightAct (n := n) ε x σ

/-- Two-sided switched composition `A ∘ f ∘ B` on `BoolSeq n`. -/
def switchedCompose
    (A : BoolSeq n → BoolSeq n) (f : BoolSeq n → BoolSeq n) (B : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x => A (f (B x))

theorem mem_Sym_switchedCompose_of_mem_Sym
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym f) :
    σ ∈ Sym (switchedCompose (n := n) A f B) := by
  intro x
  calc
    switchedCompose A f B (x.rightAct σ)
        = A (f (B (x.rightAct σ))) := rfl
    _ = A (f ((B x).rightAct σ)) := by rw [hB x σ]
    _ = A ((f (B x)).rightAct σ) := by rw [hσ (B x)]
    _ = (A (f (B x))).rightAct σ := by rw [hA (f (B x)) σ]
    _ = (switchedCompose A f B x).rightAct σ := rfl

theorem mem_Sym_of_mem_Sym_switchedCompose
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    (hAinv : Function.Involutive A) (hBinv : Function.Involutive B)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym (switchedCompose (n := n) A f B)) :
    σ ∈ Sym f := by
  intro y
  have hAtBy := hσ (B y)
  unfold switchedCompose at hAtBy
  have hBstep : B ((B y).rightAct σ) = y.rightAct σ := by
    simpa [hBinv y] using hB (B y) σ
  have hBcancel : B (B y) = y := hBinv y
  rw [hBstep, hBcancel] at hAtBy
  have hApplyA := congrArg A hAtBy
  rw [hA (A (f y)) σ] at hApplyA
  rw [hAinv (f (y.rightAct σ)), hAinv (f y)] at hApplyA
  exact hApplyA

theorem Sym_switchedCompose_le
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    (hAinv : Function.Involutive A) (hBinv : Function.Involutive B) :
    Sym (switchedCompose (n := n) A f B) ≤ Sym f := by
  intro σ hσ
  exact mem_Sym_of_mem_Sym_switchedCompose (n := n) hA hB hAinv hBinv hσ

theorem Sym_le_Sym_switchedCompose
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B) :
    Sym f ≤ Sym (switchedCompose (n := n) A f B) := by
  intro σ hσ
  exact mem_Sym_switchedCompose_of_mem_Sym (n := n) hA hB hσ

theorem Sym_switchedCompose_eq
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    (hAinv : Function.Involutive A) (hBinv : Function.Involutive B) :
    Sym (switchedCompose (n := n) A f B) = Sym f := by
  apply le_antisymm
  · exact Sym_switchedCompose_le (n := n) hA hB hAinv hBinv
  · exact Sym_le_Sym_switchedCompose (n := n) hA hB

theorem switchedCompose_fixed_iff
    {A B f : BoolSeq n → BoolSeq n}
    (hAinv : Function.Involutive A) (x : BoolSeq n) :
    switchedCompose (n := n) A f B x = x ↔ f (B x) = A x := by
  constructor
  · intro hx
    have h' : A (switchedCompose A f B x) = A x := congrArg A hx
    unfold switchedCompose at h'
    rw [hAinv (f (B x))] at h'
    exact h'
  · intro hx
    calc
      switchedCompose A f B x = A (A x) := by simpa [switchedCompose] using congrArg A hx
      _ = x := hAinv x

theorem FixedPointFree_switchedCompose_iff
    {A B f : BoolSeq n → BoolSeq n}
    (hAinv : Function.Involutive A) :
    FixedPointFree (switchedCompose (n := n) A f B) ↔
      (∀ x : BoolSeq n, f (B x) ≠ A x) := by
  constructor
  · intro h x hx
    exact h x ((switchedCompose_fixed_iff (n := n) (A := A) (B := B) (f := f) hAinv x).2 hx)
  · intro h x hx
    exact h x ((switchedCompose_fixed_iff (n := n) (A := A) (B := B) (f := f) hAinv x).1 hx)

theorem FPFRepresentable_of_switch_condition_on_Sym
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    (hAinv : Function.Involutive A) (hBinv : Function.Involutive B)
    (hNoFixed : ∀ x : BoolSeq n, f (B x) ≠ A x) :
    FPFRepresentable (Sym f) := by
  refine ⟨switchedCompose A f B, ?_, ?_⟩
  · exact Sym_switchedCompose_eq (n := n) hA hB hAinv hBinv
  · exact (FixedPointFree_switchedCompose_iff (n := n) (A := A) (B := B) (f := f) hAinv).2 hNoFixed

theorem FPFRepresentable_of_Sym_eq_and_switch_condition
    {G : Subgroup (Equiv.Perm (Fin n))}
    {A B f : BoolSeq n → BoolSeq n}
    (hA : RightActNatural A) (hB : RightActNatural B)
    (hAinv : Function.Involutive A) (hBinv : Function.Involutive B)
    (hSym : Sym f = G)
    (hNoFixed : ∀ x : BoolSeq n, f (B x) ≠ A x) :
    FPFRepresentable G := by
  rcases FPFRepresentable_of_switch_condition_on_Sym
      (n := n) (A := A) (B := B) (f := f) hA hB hAinv hBinv hNoFixed with
    ⟨q, hSymQ, hFpfQ⟩
  refine ⟨q, ?_, hFpfQ⟩
  rw [hSymQ, hSym]

/-- Rankwise-switched composition using independent left/right predicates. -/
def rankwiseSwitchedCompose
    (εA εB : ℕ → ℕ → Prop) [DecidableRel εA] [DecidableRel εB]
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  switchedCompose
    (rankwiseComplementSwitch (n := n) εA) f
    (rankwiseComplementSwitch (n := n) εB)

theorem Sym_rankwiseSwitchedCompose_eq
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA)
    (hB : RankPairComplementInvariant εB) :
    Sym (rankwiseSwitchedCompose (n := n) εA εB f) = Sym f := by
  unfold rankwiseSwitchedCompose
  exact Sym_switchedCompose_eq (n := n)
    (rankwiseComplementSwitch_natural (n := n) εA)
    (rankwiseComplementSwitch_natural (n := n) εB)
    (rankwiseComplementSwitch_involutive (n := n) εA hA)
    (rankwiseComplementSwitch_involutive (n := n) εB hB)

theorem rankwiseSwitchedCompose_fixed_iff
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA) (x : BoolSeq n) :
    rankwiseSwitchedCompose (n := n) εA εB f x = x ↔
      f (rankwiseComplementSwitch (n := n) εB x) =
        rankwiseComplementSwitch (n := n) εA x := by
  unfold rankwiseSwitchedCompose
  exact switchedCompose_fixed_iff (n := n)
    (A := rankwiseComplementSwitch (n := n) εA)
    (B := rankwiseComplementSwitch (n := n) εB)
    (f := f)
    (rankwiseComplementSwitch_involutive (n := n) εA hA)
    x

theorem FixedPointFree_rankwiseSwitchedCompose_iff
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA) :
    FixedPointFree (rankwiseSwitchedCompose (n := n) εA εB f) ↔
      (∀ x : BoolSeq n,
        f (rankwiseComplementSwitch (n := n) εB x) ≠
          rankwiseComplementSwitch (n := n) εA x) := by
  unfold rankwiseSwitchedCompose
  exact FixedPointFree_switchedCompose_iff (n := n)
    (A := rankwiseComplementSwitch (n := n) εA)
    (B := rankwiseComplementSwitch (n := n) εB)
    (f := f)
    (rankwiseComplementSwitch_involutive (n := n) εA hA)

theorem FPFRepresentable_of_rankwiseSwitch_on_Sym
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA)
    (hB : RankPairComplementInvariant εB)
    (hNoFixed :
      ∀ x : BoolSeq n,
        f (rankwiseComplementSwitch (n := n) εB x) ≠
          rankwiseComplementSwitch (n := n) εA x) :
    FPFRepresentable (Sym f) := by
  exact FPFRepresentable_of_switch_condition_on_Sym (n := n)
    (A := rankwiseComplementSwitch (n := n) εA)
    (B := rankwiseComplementSwitch (n := n) εB)
    (f := f)
    (rankwiseComplementSwitch_natural (n := n) εA)
    (rankwiseComplementSwitch_natural (n := n) εB)
    (rankwiseComplementSwitch_involutive (n := n) εA hA)
    (rankwiseComplementSwitch_involutive (n := n) εB hB)
    hNoFixed

theorem FPFRepresentable_of_rankwiseSwitch
    {G : Subgroup (Equiv.Perm (Fin n))}
    {εA εB : ℕ → ℕ → Prop} [DecidableRel εA] [DecidableRel εB]
    {f : BoolSeq n → BoolSeq n}
    (hA : RankPairComplementInvariant εA)
    (hB : RankPairComplementInvariant εB)
    (hSym : Sym f = G)
    (hNoFixed :
      ∀ x : BoolSeq n,
        f (rankwiseComplementSwitch (n := n) εB x) ≠
          rankwiseComplementSwitch (n := n) εA x) :
    FPFRepresentable G := by
  exact FPFRepresentable_of_Sym_eq_and_switch_condition (n := n)
    (A := rankwiseComplementSwitch (n := n) εA)
    (B := rankwiseComplementSwitch (n := n) εB)
    (f := f)
    (rankwiseComplementSwitch_natural (n := n) εA)
    (rankwiseComplementSwitch_natural (n := n) εB)
    (rankwiseComplementSwitch_involutive (n := n) εA hA)
    (rankwiseComplementSwitch_involutive (n := n) εB hB)
    hSym
    hNoFixed

end PermGroupBoolean.Q2fpf
