import PermGroupBoolean.Next.MiddleFreshness
import PermGroupBoolean.Next.MiddleLift

namespace MiddleThree
open PermGroupBoolean LayerRepair W
variable {n m : ℕ}

noncomputable def badRoots (m : ℕ) (t : BoolSeq n → BoolSeq n) :
    Finset (RankSource n m) := by
  classical
  exact Finset.univ.filter (fun A => ¬ Safe (graph t A))

theorem mem_badRoots (t : BoolSeq n → BoolSeq n) (A : RankSource n m) :
    A ∈ badRoots m t ↔ ¬ Safe (graph t A) := by
  classical
  simp only [badRoots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem swapLift_safe_on_old_orbit (hn : n = 2 * m)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n m) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n m, ¬ Related y (graph t A))
    (A : RankSource n m) (hA : Related (graph t A0) (graph t A)) :
    Safe (graph (swapLift m (graph t A0) y t) A) := by
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  rw [graph_swapLift hn hdis hstab hyroot.symm]
  obtain ⟨s, hs⟩ := hA
  rw [← hs, orbitSwap_left hstab]
  exact (safe_act y s).mpr hysafe

theorem swapLift_badRoots_ssubset (hn : n = 2 * m)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n m)
    (hbad : ¬ Safe (graph t A0)) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n m, ¬ Related y (graph t A)) :
    badRoots m (swapLift m (graph t A0) y t) ⊂ badRoots m t := by
  classical
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  have hsub : badRoots m (swapLift m (graph t A0) y t) ⊆ badRoots m t := by
    intro A hA
    rw [mem_badRoots] at hA ⊢
    by_cases hrel : Related (graph t A0) (graph t A)
    · exact False.elim (hA (swapLift_safe_on_old_orbit hn t A0 hyroot hysafe
        hstab hfresh A hrel))
    · rw [graph_swapLift hn hdis hstab hyroot.symm,
        orbitSwap_outside hrel (hfresh A)] at hA
      exact hA
  refine ⟨hsub, ?_⟩
  intro hback
  have hnew := (mem_badRoots _ A0).mp (hback ((mem_badRoots t A0).mpr hbad))
  exact hnew (swapLift_safe_on_old_orbit hn t A0 hyroot hysafe hstab hfresh A0
    (related_refl _))

theorem swapLift_strict_decrease (hn : n = 2 * m)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n m)
    (hbad : ¬ Safe (graph t A0)) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n m, ¬ Related y (graph t A)) :
    (badRoots m (swapLift m (graph t A0) y t)).card < (badRoots m t).card :=
  Finset.card_lt_card (swapLift_badRoots_ssubset hn t A0 hbad hyroot hysafe hstab hfresh)

theorem exists_repair_step (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3)
    (A0 : RankSource n m) (hbad : ¬ Safe (graph t A0)) :
    ∃ v : BoolSeq n → BoolSeq n,
      Sym v = Sym t ∧
      (∀ A, A.lambda.card ≠ m → v A = t A) ∧
      (badRoots m v).card < (badRoots m t).card := by
  obtain ⟨y, hyroot, hysafe, hstab, hfresh⟩ :=
    exists_safe_fresh hn hm t hbound A0 hbad
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  exact ⟨swapLift m (graph t A0) y t, sym_swapLift hn hdis hstab hyroot.symm t,
    fun A hA => swapLift_outside _ _ t A hA,
    swapLift_strict_decrease hn t A0 hbad hyroot hysafe hstab hfresh⟩

end MiddleThree
