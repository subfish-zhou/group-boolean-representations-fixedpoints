import PermGroupBoolean.Q2fpf.RankwiseComplementSwitch

open PermGroupBoolean
open BoolSeq
open BooleanQ2

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

/-!
# Rankwise complement conjugacy from explicit bits

The bits in this module are caller-supplied data.  In particular, this module
does not construct complement-symmetric bits automatically: every result that
needs involutivity or exact preservation of `Sym` takes that symmetry premise
explicitly.
-/

/-- Caller-supplied bits select the same branch at complementary legal ranks. -/
def ComplementSymmetricBits (n : ℕ) (bits : ℕ → Bool) : Prop :=
  ∀ k, k ≤ n → bits k = bits (n - k)

/-- Complement a row exactly when its caller-supplied rank bit is true. -/
def rankwiseComplement (bits : ℕ → Bool) (x : BoolSeq n) : BoolSeq n :=
  if bits (boolRank x) then x.complement else x

@[simp] theorem rankwiseComplement_of_true
    (bits : ℕ → Bool) (x : BoolSeq n) (h : bits (boolRank x) = true) :
    rankwiseComplement bits x = x.complement := by
  simp [rankwiseComplement, h]

@[simp] theorem rankwiseComplement_of_false
    (bits : ℕ → Bool) (x : BoolSeq n) (h : bits (boolRank x) = false) :
    rankwiseComplement bits x = x := by
  simp [rankwiseComplement, h]

/-- Rankwise complement commutes with every ambient coordinate permutation. -/
@[simp] theorem rankwiseComplement_rightAct
    (bits : ℕ → Bool) (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    rankwiseComplement bits (x.rightAct σ) =
      (rankwiseComplement bits x).rightAct σ := by
  by_cases h : bits (boolRank x) = true
  · simp [rankwiseComplement, h, complement_rightAct]
  · have hf : bits (boolRank x) = false := Bool.eq_false_of_not_eq_true h
    simp [rankwiseComplement, hf]

theorem rankwiseComplement_natural (bits : ℕ → Bool) :
    RightActNatural (rankwiseComplement (n := n) bits) := by
  intro x σ
  exact rankwiseComplement_rightAct bits x σ

theorem boolRank_le (x : BoolSeq n) : boolRank x ≤ n := by
  simpa [boolRank] using x.lambda.card_le_univ

/-- Complement symmetry is explicit because it is exactly what makes the map involutive. -/
theorem rankwiseComplement_involutive
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) :
    Function.Involutive (rankwiseComplement (n := n) bits) := by
  intro x
  by_cases h : bits (boolRank x) = true
  · have hpair := hbits (boolRank x) (boolRank_le x)
    have hc : bits (boolRank x.complement) = true := by
      rw [boolRank_complement, ← hpair]
      exact h
    simp [rankwiseComplement, h, hc]
  · have hf : bits (boolRank x) = false := Bool.eq_false_of_not_eq_true h
    simp [rankwiseComplement, hf]

theorem rankwiseComplement_bijective
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) :
    Function.Bijective (rankwiseComplement (n := n) bits) :=
  (rankwiseComplement_involutive bits hbits).bijective

/-- The ambient-natural Boolean-cube equivalence induced by symmetric rank bits. -/
def rankwiseComplementEquiv
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) :
    BoolSeq n ≃ BoolSeq n where
  toFun := rankwiseComplement bits
  invFun := rankwiseComplement bits
  left_inv := rankwiseComplement_involutive bits hbits
  right_inv := rankwiseComplement_involutive bits hbits

@[simp] theorem rankwiseComplementEquiv_apply
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) (x : BoolSeq n) :
    rankwiseComplementEquiv bits hbits x = rankwiseComplement bits x := rfl

@[simp] theorem rankwiseComplementEquiv_symm_apply
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) (x : BoolSeq n) :
    (rankwiseComplementEquiv bits hbits).symm x = rankwiseComplement bits x := rfl

@[simp] theorem rankwiseComplementEquiv_self_apply
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits) (x : BoolSeq n) :
    rankwiseComplementEquiv bits hbits (rankwiseComplementEquiv bits hbits x) = x :=
  rankwiseComplement_involutive bits hbits x

@[simp] theorem rankwiseComplementEquiv_rightAct
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    rankwiseComplementEquiv bits hbits (x.rightAct σ) =
      (rankwiseComplementEquiv bits hbits x).rightAct σ :=
  rankwiseComplement_rightAct bits x σ

/-- Post-transform: apply `f`, then the rankwise complement. -/
def postRankwiseComplement
    (bits : ℕ → Bool) (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => rankwiseComplement bits (f x)

/-- Pre-transform: apply the rankwise complement, then `f`. -/
def preRankwiseComplement
    (bits : ℕ → Bool) (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => f (rankwiseComplement bits x)

/-- Two-sided composite with independently supplied post- and pre-bits. -/
def rankwiseComplementComposite
    (postBits preBits : ℕ → Bool) (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  fun x => rankwiseComplement postBits (f (rankwiseComplement preBits x))

theorem Sym_postRankwiseComplement_eq
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n) :
    Sym (postRankwiseComplement bits f) = Sym f := by
  change Sym (switchedCompose (rankwiseComplement bits) f id) = Sym f
  exact Sym_switchedCompose_eq
    (rankwiseComplement_natural bits)
    (by intro x σ; rfl)
    (rankwiseComplement_involutive bits hbits)
    (by intro x; rfl)

theorem Sym_preRankwiseComplement_eq
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n) :
    Sym (preRankwiseComplement bits f) = Sym f := by
  change Sym (switchedCompose id f (rankwiseComplement bits)) = Sym f
  exact Sym_switchedCompose_eq
    (by intro x σ; rfl)
    (rankwiseComplement_natural bits)
    (by intro x; rfl)
    (rankwiseComplement_involutive bits hbits)

theorem Sym_rankwiseComplementComposite_eq
    (postBits preBits : ℕ → Bool)
    (hpost : ComplementSymmetricBits n postBits)
    (hpre : ComplementSymmetricBits n preBits)
    (f : BoolSeq n → BoolSeq n) :
    Sym (rankwiseComplementComposite postBits preBits f) = Sym f := by
  change Sym (switchedCompose (rankwiseComplement postBits) f
    (rankwiseComplement preBits)) = Sym f
  exact Sym_switchedCompose_eq
    (rankwiseComplement_natural postBits)
    (rankwiseComplement_natural preBits)
    (rankwiseComplement_involutive postBits hpost)
    (rankwiseComplement_involutive preBits hpre)

theorem FixedPointFree_postRankwiseComplement_iff
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (postRankwiseComplement bits f) ↔
      ∀ x : BoolSeq n, f x ≠ rankwiseComplement bits x := by
  change FixedPointFree (switchedCompose (rankwiseComplement bits) f id) ↔ _
  simpa using
    (FixedPointFree_switchedCompose_iff
      (A := rankwiseComplement (n := n) bits) (B := id) (f := f)
      (rankwiseComplement_involutive bits hbits))

theorem FixedPointFree_preRankwiseComplement_iff
    (bits : ℕ → Bool) (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (preRankwiseComplement bits f) ↔
      ∀ x : BoolSeq n, f (rankwiseComplement bits x) ≠ x := by
  change FixedPointFree (switchedCompose id f (rankwiseComplement bits)) ↔ _
  simpa using
    (FixedPointFree_switchedCompose_iff
      (A := id) (B := rankwiseComplement (n := n) bits) (f := f)
      (by intro x; rfl))

theorem FixedPointFree_rankwiseComplementComposite_iff
    (postBits preBits : ℕ → Bool)
    (hpost : ComplementSymmetricBits n postBits)
    (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (rankwiseComplementComposite postBits preBits f) ↔
      ∀ x : BoolSeq n,
        f (rankwiseComplement preBits x) ≠ rankwiseComplement postBits x := by
  change FixedPointFree (switchedCompose (rankwiseComplement postBits) f
    (rankwiseComplement preBits)) ↔ _
  exact FixedPointFree_switchedCompose_iff
    (A := rankwiseComplement (n := n) postBits)
    (B := rankwiseComplement (n := n) preBits) (f := f)
    (rankwiseComplement_involutive postBits hpost)

theorem FixedPointFree_postRankwiseComplement_of_avoidance
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n, f x ≠ rankwiseComplement bits x) :
    FixedPointFree (postRankwiseComplement bits f) :=
  (FixedPointFree_postRankwiseComplement_iff bits hbits f).2 hAvoid

theorem FixedPointFree_preRankwiseComplement_of_avoidance
    (bits : ℕ → Bool) (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n, f (rankwiseComplement bits x) ≠ x) :
    FixedPointFree (preRankwiseComplement bits f) :=
  (FixedPointFree_preRankwiseComplement_iff bits f).2 hAvoid

theorem FixedPointFree_rankwiseComplementComposite_of_avoidance
    (postBits preBits : ℕ → Bool)
    (hpost : ComplementSymmetricBits n postBits)
    (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n,
      f (rankwiseComplement preBits x) ≠ rankwiseComplement postBits x) :
    FixedPointFree (rankwiseComplementComposite postBits preBits f) :=
  (FixedPointFree_rankwiseComplementComposite_iff postBits preBits hpost f).2 hAvoid

theorem FPFRepresentable_postRankwiseComplement_on_Sym
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n, f x ≠ rankwiseComplement bits x) :
    FPFRepresentable (Sym f) := by
  exact ⟨postRankwiseComplement bits f,
    Sym_postRankwiseComplement_eq bits hbits f,
    FixedPointFree_postRankwiseComplement_of_avoidance bits hbits f hAvoid⟩

theorem FPFRepresentable_preRankwiseComplement_on_Sym
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n, f (rankwiseComplement bits x) ≠ x) :
    FPFRepresentable (Sym f) := by
  exact ⟨preRankwiseComplement bits f,
    Sym_preRankwiseComplement_eq bits hbits f,
    FixedPointFree_preRankwiseComplement_of_avoidance bits f hAvoid⟩

theorem FPFRepresentable_rankwiseComplementComposite_on_Sym
    (postBits preBits : ℕ → Bool)
    (hpost : ComplementSymmetricBits n postBits)
    (hpre : ComplementSymmetricBits n preBits)
    (f : BoolSeq n → BoolSeq n)
    (hAvoid : ∀ x : BoolSeq n,
      f (rankwiseComplement preBits x) ≠ rankwiseComplement postBits x) :
    FPFRepresentable (Sym f) := by
  exact ⟨rankwiseComplementComposite postBits preBits f,
    Sym_rankwiseComplementComposite_eq postBits preBits hpost hpre f,
    FixedPointFree_rankwiseComplementComposite_of_avoidance
      postBits preBits hpost f hAvoid⟩

theorem FPFRepresentable_postRankwiseComplement_of_Sym_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n) (hSym : Sym f = G)
    (hAvoid : ∀ x : BoolSeq n, f x ≠ rankwiseComplement bits x) :
    FPFRepresentable G := by
  rw [← hSym]
  exact FPFRepresentable_postRankwiseComplement_on_Sym bits hbits f hAvoid

theorem FPFRepresentable_preRankwiseComplement_of_Sym_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (bits : ℕ → Bool) (hbits : ComplementSymmetricBits n bits)
    (f : BoolSeq n → BoolSeq n) (hSym : Sym f = G)
    (hAvoid : ∀ x : BoolSeq n, f (rankwiseComplement bits x) ≠ x) :
    FPFRepresentable G := by
  rw [← hSym]
  exact FPFRepresentable_preRankwiseComplement_on_Sym bits hbits f hAvoid

theorem FPFRepresentable_rankwiseComplementComposite_of_Sym_eq
    {G : Subgroup (Equiv.Perm (Fin n))}
    (postBits preBits : ℕ → Bool)
    (hpost : ComplementSymmetricBits n postBits)
    (hpre : ComplementSymmetricBits n preBits)
    (f : BoolSeq n → BoolSeq n) (hSym : Sym f = G)
    (hAvoid : ∀ x : BoolSeq n,
      f (rankwiseComplement preBits x) ≠ rankwiseComplement postBits x) :
    FPFRepresentable G := by
  rw [← hSym]
  exact FPFRepresentable_rankwiseComplementComposite_on_Sym
    postBits preBits hpost hpre f hAvoid

end PermGroupBoolean.Q2fpf
