import PermGroupBoolean.Next.MiddlePaletteBase

namespace MiddleThree
open PermGroupBoolean NinePalette
variable {n : ℕ}

@[simp] theorem actOne (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := rfl

@[simp] theorem actZero (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := rfl

def zeroTarget (A : BoolSeq n) (i : Fin 3) : Triple n :=
  if i = 0 then (A, A, A.complement)
  else if i = 1 then (A, A.complement, A) else (A, BoolSeq.one, BoolSeq.one)

theorem zeroTarget_0 (A : BoolSeq n) : zeroTarget A 0 = (A, A, A.complement) := rfl
theorem zeroTarget_1 (A : BoolSeq n) : zeroTarget A 1 = (A, A.complement, A) := rfl
theorem zeroTarget_2 (A : BoolSeq n) : zeroTarget A 2 = (A, BoolSeq.one, BoolSeq.one) := rfl

theorem zeroTarget_stabilizer (A : BoolSeq n) (i : Fin 3) :
    W.SameStabilizer (A, BoolSeq.zero, BoolSeq.zero) (zeroTarget A i) := by
  rintro ⟨σ, e⟩
  rcases three_cases i with rfl | rfl | rfl <;> cases e <;>
    simp [zeroTarget, W.act_false, W.act_true, Prod.ext_iff,
      ← PairPaths.complement_act, complement_flip_iff] <;>
    intro h <;> simp [h]

theorem zeroTarget_separates (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (i j : Fin 3) (h : W.Related (zeroTarget A i) (zeroTarget A j)) : i = j := by
  obtain ⟨⟨σ, e⟩, h⟩ := h
  obtain ⟨hc0, hc1, hcA, _⟩ := proper_facts A h0 h1
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> try rfl
  all_goals cases e <;>
    simp only [zeroTarget_0, zeroTarget_1, zeroTarget_2, W.act_false, W.act_true, Prod.ext_iff,
      actOne, ← PairPaths.complement_act] at h
  all_goals
    rcases h with ⟨hr, hp, hq⟩
    try have hf := (complement_flip_iff A σ).mp hr
    grind only [BoolSeq.complement_complement]

theorem zero_palette (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) :
    Palette (A, BoolSeq.zero, BoolSeq.zero) (zeroTarget A) := by
  obtain ⟨hc0, _, _, h10⟩ := proper_facts A h0 h1
  refine ⟨fun i => ⟨?_, ?_, zeroTarget_stabilizer A i⟩,
    zeroTarget_separates A h0 h1⟩
  · rcases three_cases i with rfl | rfl | rfl <;> rfl
  · rcases three_cases i with rfl | rfl | rfl <;>
      simp [zeroTarget, W.Safe, LayerRepair.Triple.Safe, h0, hc0, h10]

def constantTarget (A : BoolSeq n) (i : Fin 3) : Triple n :=
  if i = 0 then (A, A, A)
  else if i = 1 then (A, A, BoolSeq.one) else (A, A.complement, BoolSeq.one)

theorem constantTarget_0 (A : BoolSeq n) : constantTarget A 0 = (A, A, A) := rfl
theorem constantTarget_1 (A : BoolSeq n) : constantTarget A 1 = (A, A, BoolSeq.one) := rfl
theorem constantTarget_2 (A : BoolSeq n) :
    constantTarget A 2 = (A, A.complement, BoolSeq.one) := rfl

theorem constantTarget_no_flip (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (i j : Fin 3) (σ : Equiv.Perm (Fin n)) :
    W.act (constantTarget A i) (σ, true) ≠ constantTarget A j := by
  intro h
  obtain ⟨_, hc1, hcA, _⟩ := proper_facts A h0 h1
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    simp only [constantTarget_0, constantTarget_1, constantTarget_2, W.act_true, Prod.ext_iff,
      actOne, ← PairPaths.complement_act] at h
  all_goals
    rcases h with ⟨hr, hp, hq⟩
    have hflip := (complement_flip_iff A σ).mp hr
    grind only [BoolSeq.complement_complement]

theorem constantTarget_stabilizer (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (hb : b ≠ BoolSeq.zero) (hs : Unsplit A b) (i : Fin 3) :
    W.SameStabilizer (A, BoolSeq.zero, b) (constantTarget A i) := by
  rintro ⟨σ, e⟩
  cases e
  · have hfixed := unsplit_fixed hs σ
    rcases three_cases i with rfl | rfl | rfl <;>
      simp [constantTarget, W.act_false, Prod.ext_iff, complement_fixed_iff]
    all_goals exact hfixed
  · exact iff_of_false (bad_nonzero_stabilizer A b hb σ)
      (constantTarget_no_flip A h0 h1 i i σ)

theorem constantTarget_separates (A : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (i j : Fin 3) (h : W.Related (constantTarget A i) (constantTarget A j)) : i = j := by
  obtain ⟨⟨σ, e⟩, h⟩ := h
  cases e
  · obtain ⟨_, hc1, hcA, _⟩ := proper_facts A h0 h1
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases j with rfl | rfl | rfl <;> try rfl
    all_goals
      simp only [constantTarget_0, constantTarget_1, constantTarget_2, W.act_false, Prod.ext_iff,
        actOne, ← PairPaths.complement_act] at h
      rcases h with ⟨hr, hp, hq⟩
      grind only [BoolSeq.complement_complement]
  · exact False.elim (constantTarget_no_flip A h0 h1 i j σ h)

theorem constant_palette (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one)
    (hb : b ≠ BoolSeq.zero) (hs : Unsplit A b) :
    Palette (A, BoolSeq.zero, b) (constantTarget A) := by
  obtain ⟨hc0, _, _, h10⟩ := proper_facts A h0 h1
  refine ⟨fun i => ⟨?_, ?_, constantTarget_stabilizer A b h0 h1 hb hs i⟩,
    constantTarget_separates A h0 h1⟩
  · rcases three_cases i with rfl | rfl | rfl <;> rfl
  · rcases three_cases i with rfl | rfl | rfl <;>
      simp [constantTarget, W.Safe, LayerRepair.Triple.Safe, h0, hc0, h10]

end MiddleThree
