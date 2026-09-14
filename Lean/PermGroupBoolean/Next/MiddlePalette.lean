import PermGroupBoolean.Next.MiddlePaletteConstants
import PermGroupBoolean.Next.MiddlePaletteSplit

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf NinePalette
variable {n m : ℕ}

theorem exists_palette_zero_left (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) :
    ∃ e : Fin 3 → Triple n, Palette (A, BoolSeq.zero, b) e := by
  classical
  by_cases hb : b = BoolSeq.zero
  · subst b
    exact ⟨zeroTarget A, zero_palette A h0 h1⟩
  · by_cases hs : Unsplit A b
    · exact ⟨constantTarget A, constant_palette A b h0 h1 hb hs⟩
    · exact ⟨splitTarget A b, split_palette A b h0 h1 hb hs⟩

/-- Three actual safe rooted triples, with literal full signed stabilizers
and pairwise distinct signed ambient orbits. -/
theorem exists_three_safe_triples (z : Triple n)
    (h0 : z.1 ≠ BoolSeq.zero) (h1 : z.1 ≠ BoolSeq.one) (hbad : ¬ W.Safe z) :
    ∃ e : Fin 3 → Triple n,
      (∀ i, (e i).1 = z.1 ∧ W.Safe (e i) ∧ W.SameStabilizer z (e i)) ∧
      (∀ i j, W.Related (e i) (e j) → i = j) := by
  classical
  rcases z with ⟨A, a, b⟩
  by_cases ha : a = BoolSeq.zero
  · subst a
    exact exists_palette_zero_left A b h0 h1
  · have hb : b = BoolSeq.zero := by
      by_contra hb
      exact hbad ⟨ha, hb⟩
    subst b
    obtain ⟨e, he, hsep⟩ := exists_palette_zero_left A a h0 h1
    refine ⟨e, fun i => ⟨(he i).1, (he i).2.1, ?_⟩, hsep⟩
    intro s
    exact (bad_swap_stabilizer A a BoolSeq.zero s).trans ((he i).2.2 s)

/-- The balanced-root inventory required by the middle-layer repair. -/
theorem exists_three_safe_balanced (hn : n = 2 * m) (hm : 0 < m)
    (z : Triple n) (hroot : z.1.lambda.card = m) (hbad : ¬ W.Safe z) :
    ∃ e : Fin 3 → Triple n,
      (∀ i, (e i).1 = z.1 ∧ W.Safe (e i) ∧
        (∀ s : SignedPerm n, W.act z s = z ↔ W.act (e i) s = e i)) ∧
      (∀ i j, W.Related (e i) (e j) → i = j) := by
  have h0 := PairPaths.source_ne_zero hm hroot
  have hc : z.1.complement.lambda.card = m := by
    rw [lambda_card_complement, hroot, hn]
    omega
  have h1 : z.1 ≠ BoolSeq.one := by
    intro h
    have hz := PairPaths.source_ne_zero hm hc
    apply hz
    rw [h]
    rfl
  exact exists_three_safe_triples z h0 h1 hbad

end MiddleThree
