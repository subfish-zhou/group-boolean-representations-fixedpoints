import PermGroupBoolean.Next.MiddlePalette
import PermGroupBoolean.Next.MiddleFolded
import Mathlib.Data.Fintype.Option

namespace MiddleThree
open PermGroupBoolean LayerRepair W
variable {n m : ℕ}

theorem option_three_card : Fintype.card (Option (Fin 3)) = 4 := by simp

/-- Four occupied signed ambient orbits inject into the actual folded source quotient. -/
theorem occupied_palette_injection (t : BoolSeq n → BoolSeq n)
    (A0 : RankSource n m) (hbad : ¬ Safe (graph t A0))
    (e : Fin 3 → Triple n) (hsafe : ∀ i, Safe (e i))
    (hsep : ∀ i j, Related (e i) (e j) → i = j)
    (hocc : ∀ i, ∃ A : RankSource n m, Related (e i) (graph t A)) :
    ∃ f : Option (Fin 3) → FoldedSourceOrbit (Sym t) m, Function.Injective f := by
  classical
  choose roots hroots using hocc
  let f : Option (Fin 3) → FoldedSourceOrbit (Sym t) m :=
    fun o => match o with
      | none => foldedClass (Sym t) m A0
      | some i => foldedClass (Sym t) m (roots i)
  have hne (i : Fin 3) :
      foldedClass (Sym t) m A0 ≠ foldedClass (Sym t) m (roots i) := by
    intro h
    have hz := (safe_of_related (hroots i)).mp (hsafe i)
    exact hbad ((safe_of_related (graph_related_of_foldedClass_eq t h)).mpr hz)
  refine ⟨f, ?_⟩
  intro o p h
  cases o with
  | none =>
    cases p with
    | none => rfl
    | some i => exact False.elim (hne i h)
  | some i =>
    cases p with
    | none => exact False.elim (hne i h.symm)
    | some j =>
      have hij := related_trans (hroots i)
        (related_trans (graph_related_of_foldedClass_eq t h) (related_symm (hroots j)))
      exact congrArg some (hsep i j hij)

theorem four_folded_orbits_of_occupied (t : BoolSeq n → BoolSeq n)
    (A0 : RankSource n m) (hbad : ¬ Safe (graph t A0))
    (e : Fin 3 → Triple n) (hsafe : ∀ i, Safe (e i))
    (hsep : ∀ i j, Related (e i) (e j) → i = j)
    (hocc : ∀ i, ∃ A : RankSource n m, Related (e i) (graph t A)) :
    4 ≤ Fintype.card (FoldedSourceOrbit (Sym t) m) := by
  obtain ⟨f, hf⟩ := occupied_palette_injection t A0 hbad e hsafe hsep hocc
  have hcard := Fintype.card_le_of_injective f hf
  rwa [option_three_card] at hcard

theorem exists_safe_fresh (hn : n = 2 * m) (hm : 0 < m)
    (t : BoolSeq n → BoolSeq n)
    (hbound : Fintype.card (FoldedSourceOrbit (Sym t) m) ≤ 3)
    (A0 : RankSource n m) (hbad : ¬ Safe (graph t A0)) :
    ∃ y : Triple n, y.1 = A0.val ∧ Safe y ∧
      SameStabilizer (graph t A0) y ∧
      (∀ A : RankSource n m, ¬ Related y (graph t A)) := by
  classical
  obtain ⟨e, he, hsep⟩ :=
    exists_three_safe_balanced hn hm (graph t A0) A0.property hbad
  have hfresh : ∃ i, ∀ A : RankSource n m, ¬ Related (e i) (graph t A) := by
    by_contra h
    have hocc : ∀ i, ∃ A : RankSource n m, Related (e i) (graph t A) := by
      simpa only [not_exists, not_forall, not_not] using h
    have hcard := four_folded_orbits_of_occupied t A0 hbad e
      (fun i => (he i).2.1) hsep hocc
    omega
  obtain ⟨i, hi⟩ := hfresh
  exact ⟨e i, (he i).1, (he i).2.1, (he i).2.2, hi⟩

end MiddleThree
