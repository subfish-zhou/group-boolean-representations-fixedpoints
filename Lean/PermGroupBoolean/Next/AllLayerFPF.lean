import PermGroupBoolean.Next.AllLayerCore
import PermGroupBoolean.Next.BoundaryLoopCleanup

namespace AllLayer
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable def normalizedDisplacement (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n :=
  commonPunctureTransform (BoundaryLoopCleanup.cleanup f)

theorem sym_normalizedDisplacement [NeZero n] (f : BoolSeq n → BoolSeq n) :
    Sym (normalizedDisplacement f) = Sym f :=
  (Sym_commonPunctureTransform _).trans (BoundaryLoopCleanup.sym_cleanup f)

theorem normalizedDisplacement_zero_iff [NeZero n]
    (f : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    normalizedDisplacement f A = BoolSeq.zero ↔
      f A = A ∧ 2 ≤ A.lambda.card ∧ 2 ≤ A.complement.lambda.card := by
  classical
  have h : normalizedDisplacement f A = BoolSeq.zero ↔
      BoundaryLoopCleanup.cleanup f A = A := by
    simpa only [not_not] using
      (not_congr (commonPunctureTransform_ne_zero_iff (BoundaryLoopCleanup.cleanup f) A))
  exact h.trans (BoundaryLoopCleanup.cleanup_fixed_iff_interior f A)

theorem normalizedDisplacement_interior [NeZero n] (f : BoolSeq n → BoolSeq n) :
    InteriorZeros (normalizedDisplacement f) := by
  intro A hA
  exact ((normalizedDisplacement_zero_iff f A).mp hA).2

/-- Uniform in every positive degree, with no support assumption on the original map. -/
theorem exists_exact_fpf (hn : 0 < n) (f : BoolSeq n → BoolSeq n)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym f) k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym f) m) ≤ 3) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = Sym f ∧ FixedPointFree h := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsym := sym_normalizedDisplacement f
  have htnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym (normalizedDisplacement f)) k) ≤ 9 := by
    rw [hsym]
    exact hnine
  have htthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym (normalizedDisplacement f)) m) ≤ 3 := by
    rw [hsym]
    exact hthree
  obtain ⟨u, huSym, hunz⟩ := exists_nowhereZero_of_interior
    (normalizedDisplacement f) (normalizedDisplacement_interior f) htnine htthree
  exact ⟨commonPunctureTransform u,
    (Sym_commonPunctureTransform u).trans (huSym.trans hsym),
    (fixedPointFree_commonPunctureTransform_iff u).mpr hunz⟩

noncomputable def allLayerFPF (hn : 0 < n) (f : BoolSeq n → BoolSeq n)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym f) k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym f) m) ≤ 3) :
    BoolSeq n → BoolSeq n :=
  Classical.choose (exists_exact_fpf hn f hnine hthree)

theorem allLayerFPF_spec (hn : 0 < n) (f : BoolSeq n → BoolSeq n)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym f) k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym f) m) ≤ 3) :
    Sym (allLayerFPF hn f hnine hthree) = Sym f ∧
      FixedPointFree (allLayerFPF hn f hnine hthree) :=
  Classical.choose_spec (exists_exact_fpf hn f hnine hthree)

theorem fpfRepresentable_of_orbit_bounds (hn : 0 < n)
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : Representable G)
    (hnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit G k) ≤ 9)
    (hthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit G m) ≤ 3) :
    FPFRepresentable G := by
  obtain ⟨f, hf⟩ := hG
  have hfnine : ∀ k, 2 ≤ k → 2 ≤ n - k → k ≠ n - k →
      Fintype.card (LayerRepair.SourceOrbit (Sym f) k) ≤ 9 := by
    rw [hf]
    exact hnine
  have hfthree : ∀ m, n = 2 * m → 2 ≤ m →
      Fintype.card (MiddleThree.FoldedSourceOrbit (Sym f) m) ≤ 3 := by
    rw [hf]
    exact hthree
  obtain ⟨h, hsym, hfpf⟩ := exists_exact_fpf hn f hfnine hfthree
  exact ⟨h, hsym.trans hf, hfpf⟩

end AllLayer
