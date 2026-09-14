import PermGroupBoolean.Next.MiddlePaletteBase

namespace MiddleThree
open PermGroupBoolean NinePalette

variable {n : ℕ}

def flipIndex (i : Fin 3) : Fin 3 :=
  if i = 0 then 0 else if i = 1 then 2 else 1

theorem code_flip (i : Fin 3) : (code i).swap = code (flipIndex i) := by
  rcases three_cases i with rfl | rfl | rfl <;> rfl

theorem region_index_eq_swap {α : Type*} {R S : α → Prop} {b : α → Bool}
    {i j : Fin 3} {x y : α}
    (hy : regionColor S b j y = code j)
    (h : (regionColor R b i x).swap = regionColor S b j y) : flipIndex i = j := by
  have hn : regionColor R b i x ≠ (true, true) := by
    intro ht
    rw [ht, hy] at h
    exact code_ne_top j h.symm
  rw [regionColor_eq_code_of_ne_top hn, code_flip, hy] at h
  exact code_injective h

theorem splitPair_flip_separates (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (s t : NinePalette.Slot) (σ : Equiv.Perm (Fin n))
    (hA : (A.rightAct σ).complement = A)
    (hp : (splitPair A b s).2.rightAct σ = (splitPair A b t).1)
    (hq : (splitPair A b s).1.rightAct σ = (splitPair A b t).2) :
    flipIndex s.2 = t.1 ∧ flipIndex s.1 = t.2 := by
  have hroot := (complement_flip_iff A σ).mp hA
  have hc (x : Fin n) :
      (splitColor A b s (σ x)).swap = splitColor A b t x :=
    Prod.ext (congrFun hp x) (congrFun hq x)
  constructor
  · obtain ⟨x, hx, hcode⟩ :=
      exists_region_code (b := b) (region_nonempty A h0 h1 true)
    have hσx : A (σ x) = false := by
      have hh := congrFun hroot x
      simpa [BoolSeq.complement, hx] using hh
    have hh := hc x
    rw [splitColor_at s hσx, splitColor_at t hx] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    exact region_index_eq_swap (hcode t.1) hh
  · obtain ⟨x, hx, hcode⟩ :=
      exists_region_code (b := b) (region_nonempty A h0 h1 false)
    have hσx : A (σ x) = true := by
      have hh := congrFun hroot x
      simpa [BoolSeq.complement, hx] using hh
    have hh := hc x
    rw [splitColor_at s hσx, splitColor_at t hx] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    exact region_index_eq_swap (hcode t.2) hh

/-- A transversal of three free orbits under
`(i,j) -> (flipIndex j, flipIndex i)` in the local slot alphabet. -/
def splitSlot (i : Fin 3) : NinePalette.Slot :=
  if i = 0 then (0, 1) else if i = 1 then (0, 2) else (1, 1)

theorem splitSlot_injective : Function.Injective splitSlot := by
  intro i j h
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> simp_all [splitSlot]

theorem splitSlot_no_flip (i j : Fin 3) :
    ¬ (flipIndex (splitSlot i).2 = (splitSlot j).1 ∧
      flipIndex (splitSlot i).1 = (splitSlot j).2) := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> simp [splitSlot, flipIndex]

noncomputable def splitTarget (A b : BoolSeq n) (i : Fin 3) : Triple n :=
  (A, splitPair A b (splitSlot i))

theorem splitTarget_no_flip (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (i j : Fin 3) (σ : Equiv.Perm (Fin n)) :
    W.act (splitTarget A b i) (σ, true) ≠ splitTarget A b j := by
  intro h
  exact splitSlot_no_flip i j (splitPair_flip_separates A b h0 h1 _ _ σ
    (congrArg Prod.fst h) (congrArg (fun z : Triple n => z.2.1) h)
    (congrArg (fun z : Triple n => z.2.2) h))

theorem splitTarget_stabilizer (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) (hb : b ≠ BoolSeq.zero)
    (i : Fin 3) : W.SameStabilizer (A, BoolSeq.zero, b) (splitTarget A b i) := by
  rintro ⟨σ, e⟩
  cases e
  · simp only [W.act_false, splitTarget, Prod.ext_iff]
    constructor
    · rintro ⟨hA, _, hb⟩
      exact ⟨hA, (splitPair_stabilizer A b _ σ hA).mpr hb⟩
    · rintro ⟨hA, hp⟩
      exact ⟨hA, rfl, (splitPair_stabilizer A b _ σ hA).mp hp⟩
  · exact iff_of_false (bad_nonzero_stabilizer A b hb σ)
      (splitTarget_no_flip A b h0 h1 i i σ)

theorem splitTarget_separates (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (i j : Fin 3) (h : W.Related (splitTarget A b i) (splitTarget A b j)) : i = j := by
  obtain ⟨⟨σ, e⟩, h⟩ := h
  cases e
  · exact splitSlot_injective (splitPair_separates A b h0 h1 _ _ σ
      (congrArg Prod.fst h) (congrArg (fun z : Triple n => z.2.1) h)
      (congrArg (fun z : Triple n => z.2.2) h))
  · exact False.elim (splitTarget_no_flip A b h0 h1 i j σ h)

theorem split_palette (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) (hb : b ≠ BoolSeq.zero)
    (hs : ¬ Unsplit A b) : Palette (A, BoolSeq.zero, b) (splitTarget A b) := by
  refine ⟨fun i => ⟨rfl, splitPair_nonzero A b hs _, ?_⟩,
    splitTarget_separates A b h0 h1⟩
  exact splitTarget_stabilizer A b h0 h1 hb i

end MiddleThree
