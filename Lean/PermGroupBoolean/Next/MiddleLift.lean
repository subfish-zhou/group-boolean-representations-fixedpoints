import PermGroupBoolean.Next.MiddleSignedSwap
import PermGroupBoolean.Next.MiddleFolded

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf LayerRepair
variable {n m : ℕ}

noncomputable def middleLift (m : ℕ) (F : Triple n → Triple n)
    (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) : BoolSeq n := by
  classical
  exact if A.lambda.card = m then (F (row t A)).2.1 else t A

theorem middleLift_at (F : Triple n → Triple n) (t : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A.lambda.card = m) :
    middleLift m F t A = (F (row t A)).2.1 := by
  simp [middleLift, hA]

theorem middleLift_outside (F : Triple n → Triple n) (t : BoolSeq n → BoolSeq n)
    {A : BoolSeq n} (hA : A.lambda.card ≠ m) : middleLift m F t A = t A := by
  simp [middleLift, hA]

/-- Kappa compatibility, not an inequality between complementary ranks,
justifies reading the second output at the complementary source. -/
theorem middleLift_companion (hn : n = 2 * m) (F : Triple n → Triple n)
    (hκ : ∀ z, F (W.kappa z) = W.kappa (F z))
    (t : BoolSeq n → BoolSeq n) {A : BoolSeq n} (hA : A.lambda.card = m) :
    middleLift m F t A.complement = (F (row t A)).2.2 := by
  rw [middleLift_at F t (complement_rank hn hA), row_complement, hκ]
  rfl

theorem row_middleLift (hn : n = 2 * m) (F : Triple n → Triple n)
    (hroot : ∀ z, (F z).1 = z.1)
    (hκ : ∀ z, F (W.kappa z) = W.kappa (F z))
    (t : BoolSeq n → BoolSeq n) {A : BoolSeq n} (hA : A.lambda.card = m) :
    row (middleLift m F t) A = F (row t A) := by
  apply Prod.ext
  · exact (hroot (row t A)).symm
  · change (middleLift m F t A, middleLift m F t A.complement) = _
    rw [middleLift_at F t hA, middleLift_companion hn F hκ t hA]

theorem middleLift_involutive (hn : n = 2 * m) (F : Triple n → Triple n)
    (hroot : ∀ z, (F z).1 = z.1)
    (hκ : ∀ z, F (W.kappa z) = W.kappa (F z)) (hinv : Function.Involutive F) :
    Function.Involutive (middleLift m F) := by
  intro t
  funext A
  by_cases hA : A.lambda.card = m
  · rw [middleLift_at F _ hA, row_middleLift hn F hroot hκ t hA, hinv]
    rfl
  · rw [middleLift_outside F _ hA, middleLift_outside F t hA]

theorem sym_le_middleLift (F : Triple n → Triple n)
    (hσF : ∀ z σ, F (W.act z (σ, false)) = W.act (F z) (σ, false))
    (t : BoolSeq n → BoolSeq n) : Sym t ≤ Sym (middleLift m F t) := by
  intro σ hσ A
  have hc : (A.rightAct σ).lambda.card = A.lambda.card := by
    rw [BoolSeq.lambda_rightAct, Finset.card_map]
  by_cases hA : A.lambda.card = m
  · rw [middleLift_at F t (hc.trans hA), middleLift_at F t hA,
      row_perm t σ hσ, hσF]
    rfl
  · rw [middleLift_outside F t (fun h => hA (hc.symm.trans h)),
      middleLift_outside F t hA]
    exact hσ A

theorem sym_middleLift (hn : n = 2 * m) (F : Triple n → Triple n)
    (hroot : ∀ z, (F z).1 = z.1)
    (hκ : ∀ z, F (W.kappa z) = W.kappa (F z))
    (hσF : ∀ z σ, F (W.act z (σ, false)) = W.act (F z) (σ, false))
    (hinv : Function.Involutive F) (t : BoolSeq n → BoolSeq n) :
    Sym (middleLift m F t) = Sym t := by
  apply le_antisymm _ (sym_le_middleLift F hσF t)
  have h := sym_le_middleLift (m := m) F hσF (middleLift m F t)
  rwa [middleLift_involutive hn F hroot hκ hinv t] at h

noncomputable def swapLift (m : ℕ) (x y : Triple n) :
    (BoolSeq n → BoolSeq n) → (BoolSeq n → BoolSeq n) :=
  middleLift m (W.orbitSwap x y)

theorem swapLift_involutive (hn : n = 2 * m) {x y : Triple n}
    (hdis : ¬ W.Related x y) (hstab : W.SameStabilizer x y) (hroot : x.1 = y.1) :
    Function.Involutive (swapLift m x y) :=
  middleLift_involutive hn _ (W.orbitSwap_root hdis hstab hroot)
    (W.orbitSwap_kappa hdis hstab) (W.orbitSwap_involutive hdis hstab)

theorem sym_swapLift (hn : n = 2 * m) {x y : Triple n}
    (hdis : ¬ W.Related x y) (hstab : W.SameStabilizer x y) (hroot : x.1 = y.1)
    (t : BoolSeq n → BoolSeq n) : Sym (swapLift m x y t) = Sym t :=
  sym_middleLift hn _ (W.orbitSwap_root hdis hstab hroot)
    (W.orbitSwap_kappa hdis hstab)
    (fun z σ => W.orbitSwap_natural hdis hstab z (σ, false))
    (W.orbitSwap_involutive hdis hstab) t

theorem graph_swapLift (hn : n = 2 * m) {x y : Triple n}
    (hdis : ¬ W.Related x y) (hstab : W.SameStabilizer x y) (hroot : x.1 = y.1)
    (t : BoolSeq n → BoolSeq n) (A : RankSource n m) :
    graph (swapLift m x y t) A = W.orbitSwap x y (graph t A) :=
  row_middleLift hn _ (W.orbitSwap_root hdis hstab hroot)
    (W.orbitSwap_kappa hdis hstab) t A.property

theorem swapLift_outside (x y : Triple n) (t : BoolSeq n → BoolSeq n)
    (A : BoolSeq n) (hA : A.lambda.card ≠ m) : swapLift m x y t A = t A :=
  middleLift_outside _ _ hA

end MiddleThree
