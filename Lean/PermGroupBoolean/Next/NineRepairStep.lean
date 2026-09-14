import PermGroupBoolean.Next.NineFreshness

namespace LayerRepair
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open Triple PairPaths

variable {n k : ℕ}

noncomputable def swapRule (x y : Triple n) : PairRule n :=
  fun A a b => (orbitSwap x y (A, a, b)).2

theorem swapRule_natural {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y)
    (σ : Equiv.Perm (Fin n)) (A a b : BoolSeq n) :
    swapRule x y (A.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (swapRule x y A a b) :=
  congrArg Prod.snd (orbitSwap_natural hdis hstab (A, a, b) σ)

theorem swapRule_involutive {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1)
    (A a b : BoolSeq n) :
    swapRule x y A (swapRule x y A a b).1 (swapRule x y A a b).2 = (a, b) := by
  have he : (A, (orbitSwap x y (A, a, b)).2) = orbitSwap x y (A, a, b) :=
    Prod.ext (orbitSwap_root hdis hstab hroot (A, a, b)).symm rfl
  change (orbitSwap x y (A, (orbitSwap x y (A, a, b)).2)).2 = (a, b)
  rw [he, orbitSwap_involutive hdis hstab]

/-- The public source/companion formulas give a full-domain inverse, including frozen rows. -/
theorem liftPair_involutive (hk : k ≠ n - k) (P : PairRule n)
    (hP : ∀ A a b, P A (P A a b).1 (P A a b).2 = (a, b)) :
    Function.Involutive (liftPair k P) := by
  intro t
  funext A
  by_cases hA : A.lambda.card = k
  · rw [liftPair_at_source k P _ hA, liftPair_at_source k P t hA,
      liftPair_at_companion hk P t hA, hP]
  · by_cases hC : A.complement.lambda.card = k
    · have h := liftPair_at_companion hk P (liftPair k P t) hC
      simp only [BoolSeq.complement_complement] at h
      rw [h, liftPair_at_source k P t hC]
      have hsecond := liftPair_at_companion hk P t hC
      simp only [BoolSeq.complement_complement] at hsecond
      rw [hsecond]
      simpa only [BoolSeq.complement_complement] using
        congrArg Prod.snd (hP A.complement (t A.complement) (t A))
    · rw [liftPair_outside k P _ hA hC, liftPair_outside k P t hA hC]

theorem sym_le_liftPair (P : PairRule n)
    (hP : ∀ σ A a b, P (A.rightAct σ) (a.rightAct σ) (b.rightAct σ) =
      pairAct σ (P A a b))
    (t : BoolSeq n → BoolSeq n) : Sym t ≤ Sym (liftPair k P t) := by
  intro σ hσ A
  exact liftPair_natural k P σ (hP σ) t t hσ A

noncomputable def swapLift (k : ℕ) (x y : Triple n)
    (t : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n :=
  liftPair k (swapRule x y) t

theorem swapLift_involutive (hk : k ≠ n - k) {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1) :
    Function.Involutive (swapLift k x y) :=
  liftPair_involutive hk (swapRule x y) (swapRule_involutive hdis hstab hroot)

theorem sym_swapLift (hk : k ≠ n - k) {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1)
    (t : BoolSeq n → BoolSeq n) : Sym (swapLift k x y t) = Sym t := by
  apply le_antisymm _ (sym_le_liftPair (swapRule x y) (swapRule_natural hdis hstab) t)
  have h := sym_le_liftPair (k := k) (swapRule x y) (swapRule_natural hdis hstab)
    (swapLift k x y t)
  change Sym (swapLift k x y t) ≤ Sym (swapLift k x y (swapLift k x y t)) at h
  rwa [swapLift_involutive hk hdis hstab hroot t] at h

theorem graph_swapLift (hk : k ≠ n - k) {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1)
    (t : BoolSeq n → BoolSeq n) (A : RankSource n k) :
    graph (swapLift k x y t) A = orbitSwap x y (graph t A) := by
  apply Prod.ext
  · exact (orbitSwap_root hdis hstab hroot (graph t A)).symm
  · change (liftPair k (swapRule x y) t A.val,
        liftPair k (swapRule x y) t A.val.complement) = _
    rw [liftPair_at_source k (swapRule x y) t A.property,
      liftPair_at_companion hk (swapRule x y) t A.property]
    rfl

theorem companion_rank_ne_of_outside {A : BoolSeq n}
    (hA : A.lambda.card ≠ n - k) : A.complement.lambda.card ≠ k := by
  intro hC
  apply hA
  have h := lambda_card_complement A.complement
  simpa only [BoolSeq.complement_complement, hC] using h

theorem swapLift_outside (x y : Triple n) (t : BoolSeq n → BoolSeq n)
    (A : BoolSeq n) (hA : A.lambda.card ≠ k) (hC : A.lambda.card ≠ n - k) :
    swapLift k x y t A = t A :=
  liftPair_outside k (swapRule x y) t hA (companion_rank_ne_of_outside hC)

noncomputable def badRoots (k : ℕ) (t : BoolSeq n → BoolSeq n) :
    Finset (RankSource n k) := by
  classical
  exact Finset.univ.filter (fun A => ¬ Safe (graph t A))

theorem mem_badRoots (t : BoolSeq n → BoolSeq n) (A : RankSource n k) :
    A ∈ badRoots k t ↔ ¬ Safe (graph t A) := by
  classical
  simp only [badRoots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem swapLift_safe_on_old_orbit (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n k) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n k, ¬ Related y (graph t A))
    (A : RankSource n k) (hA : Related (graph t A0) (graph t A)) :
    Safe (graph (swapLift k (graph t A0) y t) A) := by
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  rw [graph_swapLift hk hdis hstab hyroot.symm]
  obtain ⟨σ, hσ⟩ := hA
  rw [← hσ, orbitSwap_left hstab]
  exact (safe_act y σ).mpr hysafe

theorem swapLift_badRoots_ssubset (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n k)
    (hbad : ¬ Safe (graph t A0)) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n k, ¬ Related y (graph t A)) :
    badRoots k (swapLift k (graph t A0) y t) ⊂ badRoots k t := by
  classical
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  have hsub : badRoots k (swapLift k (graph t A0) y t) ⊆ badRoots k t := by
    intro A hA
    rw [mem_badRoots] at hA ⊢
    by_cases hrel : Related (graph t A0) (graph t A)
    · exact False.elim (hA (swapLift_safe_on_old_orbit hk t A0 hyroot hysafe
        hstab hfresh A hrel))
    · rw [graph_swapLift hk hdis hstab hyroot.symm,
        orbitSwap_outside hrel (hfresh A)] at hA
      exact hA
  refine ⟨hsub, ?_⟩
  intro hback
  have hnew := (mem_badRoots _ A0).mp (hback ((mem_badRoots t A0).mpr hbad))
  exact hnew (swapLift_safe_on_old_orbit hk t A0 hyroot hysafe hstab hfresh A0
    (related_refl _))

/-- The bad-root cardinal decreases strictly, not just the set of zero output colors. -/
theorem swapLift_strict_decrease (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n) (A0 : RankSource n k)
    (hbad : ¬ Safe (graph t A0)) {y : Triple n}
    (hyroot : y.1 = A0.val) (hysafe : Safe y)
    (hstab : SameStabilizer (graph t A0) y)
    (hfresh : ∀ A : RankSource n k, ¬ Related y (graph t A)) :
    (badRoots k (swapLift k (graph t A0) y t)).card < (badRoots k t).card :=
  Finset.card_lt_card (swapLift_badRoots_ssubset hk t A0 hbad hyroot hysafe hstab hfresh)

/-- No freshness or palette selector is an input to this repair step. -/
theorem exists_repair_step (hkpos : 0 < k) (hklt : k < n) (hk : k ≠ n - k)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (SourceOrbit (Sym t) k) ≤ 9)
    (A0 : RankSource n k) (hbad : ¬ Safe (graph t A0)) :
    ∃ v : BoolSeq n → BoolSeq n,
      Sym v = Sym t ∧
      (∀ A, A.lambda.card ≠ k → A.lambda.card ≠ n - k → v A = t A) ∧
      (badRoots k v).card < (badRoots k t).card := by
  obtain ⟨y, hyroot, hysafe, hstab, hfresh⟩ :=
    exists_safe_fresh t hkpos hklt hbound A0 hbad
  have hdis : ¬ Related (graph t A0) y := fun h => hfresh A0 (related_symm h)
  refine ⟨swapLift k (graph t A0) y t,
    sym_swapLift hk hdis hstab hyroot.symm t, ?_, ?_⟩
  · exact fun A hA hC => swapLift_outside _ _ t A hA hC
  · exact swapLift_strict_decrease hk t A0 hbad hyroot hysafe hstab hfresh

end LayerRepair
