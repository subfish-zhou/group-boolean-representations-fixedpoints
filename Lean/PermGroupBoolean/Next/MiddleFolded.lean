import PermGroupBoolean.Next.MiddleSignedAction

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf LayerRepair
variable {n m : ℕ}

def zeroRoot (A : BoolSeq n) : Triple n := (A, BoolSeq.zero, BoolSeq.zero)

theorem foldedRel_iff_signed (G : Subgroup (Equiv.Perm (Fin n))) (A B : BoolSeq n) :
    (∃ σ ∈ G, A.rightAct σ = B ∨ (A.rightAct σ).complement = B) ↔
      ∃ s : SignedPerm n, s.1 ∈ G ∧ W.act (zeroRoot A) s = zeroRoot B := by
  constructor
  · rintro ⟨σ, hσ, h | h⟩
    · exact ⟨(σ, false), hσ, Prod.ext h (Prod.ext rfl rfl)⟩
    · exact ⟨(σ, true), hσ, Prod.ext h (Prod.ext rfl rfl)⟩
  · rintro ⟨⟨σ, e⟩, hσ, h⟩
    refine ⟨σ, hσ, ?_⟩
    cases e
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)

def foldedSetoid (G : Subgroup (Equiv.Perm (Fin n))) (m : ℕ) :
    Setoid (RankSource n m) where
  r A B := ∃ σ ∈ G, A.val.rightAct σ = B.val ∨ (A.val.rightAct σ).complement = B.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro A
      exact ⟨1, G.one_mem, Or.inl (BoolSeq.rightAct_one_perm A.val)⟩
    · intro A B h
      obtain ⟨s, hs, h⟩ := (foldedRel_iff_signed G _ _).mp h
      apply (foldedRel_iff_signed G _ _).mpr
      exact ⟨SignedPerm.inverse s, G.inv_mem hs, by rw [← h, W.act_cancel]⟩
    · intro A B C h h'
      obtain ⟨s, hs, h⟩ := (foldedRel_iff_signed G _ _).mp h
      obtain ⟨t, ht, h'⟩ := (foldedRel_iff_signed G _ _).mp h'
      apply (foldedRel_iff_signed G _ _).mpr
      exact ⟨SignedPerm.comp s t, G.mul_mem hs ht, by rw [W.act_comp, h, h']⟩

abbrev FoldedSourceOrbit (G : Subgroup (Equiv.Perm (Fin n))) (m : ℕ) :=
  Quotient (foldedSetoid G m)

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) (m : ℕ) :
    Fintype (FoldedSourceOrbit G m) := by
  classical
  exact Quotient.fintype _

def foldedClass (G : Subgroup (Equiv.Perm (Fin n))) (m : ℕ)
    (A : RankSource n m) : FoldedSourceOrbit G m := Quotient.mk _ A

theorem foldedClass_eq_iff (G : Subgroup (Equiv.Perm (Fin n))) (m : ℕ)
    (A B : RankSource n m) :
    foldedClass G m A = foldedClass G m B ↔
      ∃ σ ∈ G, A.val.rightAct σ = B.val ∨ (A.val.rightAct σ).complement = B.val :=
  Quotient.eq

def row (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) : Triple n :=
  (A, t A, t A.complement)

def graph (t : BoolSeq n → BoolSeq n) (A : RankSource n m) : Triple n := row t A.val

theorem row_perm (t : BoolSeq n → BoolSeq n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ Sym t) (A : BoolSeq n) :
    row t (A.rightAct σ) = W.act (row t A) (σ, false) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact hσ A
    · change t (A.rightAct σ).complement = (t A.complement).rightAct σ
      rw [PairPaths.complement_act]
      exact hσ A.complement

theorem row_complement (t : BoolSeq n → BoolSeq n) (A : BoolSeq n) :
    row t A.complement = W.kappa (row t A) := by
  simp [row, W.kappa]

theorem graph_related_of_foldedClass_eq (t : BoolSeq n → BoolSeq n)
    {A B : RankSource n m}
    (h : foldedClass (Sym t) m A = foldedClass (Sym t) m B) :
    W.Related (graph t A) (graph t B) := by
  obtain ⟨σ, hσ, hAB | hAB⟩ := (foldedClass_eq_iff _ _ _ _).mp h
  · exact ⟨(σ, false), by
      change W.act (row t A.val) (σ, false) = row t B.val
      rw [← row_perm t σ hσ, hAB]⟩
  · refine ⟨(σ, true), ?_⟩
    change W.kappa (W.act (row t A.val) (σ, false)) = row t B.val
    rw [← row_perm t σ hσ, ← row_complement, hAB]

theorem complement_rank (hn : n = 2 * m) {A : BoolSeq n}
    (hA : A.lambda.card = m) : A.complement.lambda.card = m := by
  rw [lambda_card_complement, hA, hn]
  omega

def complementSource (hn : n = 2 * m) (A : RankSource n m) : RankSource n m :=
  ⟨A.val.complement, complement_rank hn A.property⟩

theorem foldedClass_complement (G : Subgroup (Equiv.Perm (Fin n)))
    (hn : n = 2 * m) (A : RankSource n m) :
    foldedClass G m (complementSource hn A) = foldedClass G m A := by
  apply (foldedClass_eq_iff _ _ _ _).mpr
  exact ⟨1, G.one_mem, Or.inr (by
    simp [complementSource, BoolSeq.rightAct_one_perm])⟩

end MiddleThree
