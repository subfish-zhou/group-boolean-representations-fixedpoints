import PermGroupBoolean.Next.MiddleSignedAction

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open NinePalette

variable {n : ℕ}

theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := i.isLt
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem complement_ne_self (A : BoolSeq n) (hn : 0 < n) :
    A.complement ≠ A := by
  intro h
  have hh := congrFun h ⟨0, hn⟩
  change (!(A ⟨0, hn⟩)) = A ⟨0, hn⟩ at hh
  exact (Bool.not_eq_self _).mp hh

theorem proper_facts (A : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) :
    A.complement ≠ BoolSeq.zero ∧ A.complement ≠ BoolSeq.one ∧
      A.complement ≠ A ∧ (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero := by
  obtain ⟨x, hx⟩ := region_nonempty A h0 h1 true
  obtain ⟨y, hy⟩ := region_nonempty A h0 h1 false
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h y
    simp [BoolSeq.complement, BoolSeq.zero, hy] at this
  · intro h
    have := congrFun h x
    simp [BoolSeq.complement, BoolSeq.one, hx] at this
  · intro h
    have := congrFun h x
    simp [BoolSeq.complement, hx] at this
  · intro h
    have := congrFun h x
    simp [BoolSeq.one, BoolSeq.zero] at this

theorem complement_fixed_iff (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    A.complement.rightAct σ = A.complement ↔ A.rightAct σ = A := by
  constructor
  · intro h
    have hh := congrArg BoolSeq.complement h
    simpa only [← PairPaths.complement_act, BoolSeq.complement_complement] using hh
  · intro h
    rw [← PairPaths.complement_act, h]

theorem complement_flip_iff (A : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ).complement = A ↔ A.rightAct σ = A.complement := by
  constructor
  · intro h
    simpa only [BoolSeq.complement_complement] using congrArg BoolSeq.complement h
  · intro h
    rw [h, BoolSeq.complement_complement]

theorem bad_nonzero_stabilizer (A b : BoolSeq n) (hb : b ≠ BoolSeq.zero)
    (σ : Equiv.Perm (Fin n)) :
    W.act (A, BoolSeq.zero, b) (σ, true) ≠ (A, BoolSeq.zero, b) := by
  intro h
  have hh : (BoolSeq.zero : BoolSeq n) = b :=
    congrArg (fun z : Triple n => z.2.2) h
  exact hb hh.symm

theorem bad_swap_stabilizer (A a b : BoolSeq n) :
    W.SameStabilizer (A, a, b) (A, b, a) := by
  rintro ⟨σ, e⟩
  cases e <;> simp only [W.act_false, W.act_true, Prod.mk.injEq]
  all_goals tauto

def Palette (z : Triple n) (e : Fin 3 → Triple n) : Prop :=
  (∀ i, (e i).1 = z.1 ∧ W.Safe (e i) ∧ W.SameStabilizer z (e i)) ∧
    (∀ i j, W.Related (e i) (e j) → i = j)

end MiddleThree
