import PermGroupBoolean.Core
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

namespace LayerRepair
open PermGroupBoolean

abbrev RankSource (n k : ℕ) := {A : BoolSeq n // A.lambda.card = k}

def sourceSetoid {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    Setoid (RankSource n k) where
  r A B := ∃ σ ∈ G, A.val.rightAct σ = B.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro A
      exact ⟨1, G.one_mem, BoolSeq.rightAct_one_perm A.val⟩
    · intro A B h
      obtain ⟨σ, hσ, h⟩ := h
      refine ⟨σ⁻¹, G.inv_mem hσ, ?_⟩
      rw [← h, ← BoolSeq.rightAct_mul, mul_inv_cancel, BoolSeq.rightAct_one_perm]
    · intro A B C h h'
      obtain ⟨σ, hσ, h⟩ := h
      obtain ⟨τ, hτ, h'⟩ := h'
      exact ⟨σ * τ, G.mul_mem hσ hτ, by rw [BoolSeq.rightAct_mul, h, h']⟩

abbrev SourceOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :=
  Quotient (sourceSetoid G k)

noncomputable instance {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    Fintype (SourceOrbit G k) := by
  classical
  exact Quotient.fintype _

def sourceClass {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ)
    (A : RankSource n k) : SourceOrbit G k := Quotient.mk _ A

theorem sourceClass_eq_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ)
    (A B : RankSource n k) :
    sourceClass G k A = sourceClass G k B ↔ ∃ σ ∈ G, A.val.rightAct σ = B.val :=
  Quotient.eq

end LayerRepair
