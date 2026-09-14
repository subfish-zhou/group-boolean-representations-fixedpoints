import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/S4.lean

Exact finite recoverability certificate for the natural `S4 = Sym(Fin 4)`.

As for `S3`, the certificate is the ordered orbital pair
`({0}, {1, 2, 3})`, i.e. a singleton source and its complement target.  Since
the target is determined by the source under the full symmetric action, the
selected graph is invariant under all permutations and has exact stabilizer
`S4`.
-/

/-- The natural full symmetric group `S4 ≤ Sym(Fin 4)`. -/
def S4 : Subgroup (Equiv.Perm (Fin 4)) := ⊤

def singleton_s4 (i : Fin 4) : BoolSeq 4 := fun j => decide (j = i)

@[simp] theorem singleton_s4_apply (i j : Fin 4) :
    singleton_s4 i j = decide (j = i) := rfl

theorem boolSeq_complement_rightAct_s4
    {n : ℕ} (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  funext i
  simp [BoolSeq.complement, BoolSeq.rightAct]

/-! ## Certificate fields -/

theorem S4_wellDefined :
    ∀ g h : S4,
      (singleton_s4 0).rightAct (g : Equiv.Perm (Fin 4))
        = (singleton_s4 0).rightAct (h : Equiv.Perm (Fin 4)) →
      (singleton_s4 0).complement.rightAct (g : Equiv.Perm (Fin 4))
        = (singleton_s4 0).complement.rightAct (h : Equiv.Perm (Fin 4)) := by
  intro g h hsrc
  rw [boolSeq_complement_rightAct_s4, boolSeq_complement_rightAct_s4, hsrc]

theorem S4_fpf :
    ∀ g : S4,
      (singleton_s4 0).rightAct (g : Equiv.Perm (Fin 4))
        ≠ (singleton_s4 0).complement.rightAct (g : Equiv.Perm (Fin 4)) := by
  intro g h
  have h0 := congrFun h ((g : Equiv.Perm (Fin 4))⁻¹ 0)
  simp [BoolSeq.rightAct, BoolSeq.complement, singleton_s4] at h0

theorem S4_active :
    ∀ g : S4,
      (singleton_s4 0).complement.rightAct (g : Equiv.Perm (Fin 4)) ∉ fullyFixed S4 := by
  intro g hFix
  let a : Fin 4 := ((g : Equiv.Perm (Fin 4))⁻¹) 0
  let b : Fin 4 := ((g : Equiv.Perm (Fin 4))⁻¹) 1
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (g : Equiv.Perm (Fin 4)) h
    simp [a, b] at h'
  have hmove := hFix (Equiv.swap a b) trivial
  have hval := congrFun hmove a
  simp [BoolSeq.rightAct, BoolSeq.complement, singleton_s4, a, b] at hval

/-! ## Exact graph stabilizer -/

abbrev S4_graph : Set (BoolSeq 4 × BoolSeq 4) :=
  orbitPairGraph S4 (singleton_s4 0) (singleton_s4 0).complement

theorem S4_le_graphStabIn :
    S4 ≤ graphStabIn (outsideStab S4) S4_graph := by
  intro σ hσ
  refine ⟨le_outsideStab S4 hσ, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hp_eq⟩ := hp
    refine ⟨g * ⟨σ, hσ⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl
  · intro p hp
    have hσinv : σ⁻¹ ∈ S4 := S4.inv_mem hσ
    obtain ⟨g, hp_eq⟩ := hp
    refine ⟨g * ⟨σ⁻¹, hσinv⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl

theorem S4_graphStab_exact :
    graphStabIn (outsideStab S4) S4_graph = S4 := by
  apply le_antisymm
  · intro σ _hσ
    trivial
  · exact S4_le_graphStabIn

/-- Concrete `HomPairCert` for the natural full symmetric group on four
points. -/
def S4_homPairCert : HomPairCert S4 where
  A := singleton_s4 0
  B := (singleton_s4 0).complement
  wellDefined := S4_wellDefined
  fpf := S4_fpf
  active := S4_active
  graphStab_exact := S4_graphStab_exact

theorem S4_recoverable : RecoverableActiveBaseSelection S4 :=
  homPair_to_recoverable_from_homPair S4_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts
