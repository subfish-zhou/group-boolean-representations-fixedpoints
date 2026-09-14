import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/S3.lean

Exact finite recoverability certificate for the natural `S3 = Sym(Fin 3)`.

The certificate is the ordered orbital pair
`({0}, {1, 2})`, i.e. a singleton source and its complement target.  Since the
target is determined by the source under the full symmetric action, the
selected graph is invariant under all permutations and has exact stabilizer
`S3`.
-/

/-- The natural full symmetric group `S3 ≤ Sym(Fin 3)`. -/
def S3 : Subgroup (Equiv.Perm (Fin 3)) := ⊤

def singleton3 (i : Fin 3) : BoolSeq 3 := fun j => decide (j = i)

@[simp] theorem singleton3_apply (i j : Fin 3) :
    singleton3 i j = decide (j = i) := rfl

theorem boolSeq_complement_rightAct
    {n : ℕ} (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  funext i
  simp [BoolSeq.complement, BoolSeq.rightAct]

/-! ## Certificate fields -/

theorem S3_wellDefined :
    ∀ g h : S3,
      (singleton3 0).rightAct (g : Equiv.Perm (Fin 3))
        = (singleton3 0).rightAct (h : Equiv.Perm (Fin 3)) →
      (singleton3 0).complement.rightAct (g : Equiv.Perm (Fin 3))
        = (singleton3 0).complement.rightAct (h : Equiv.Perm (Fin 3)) := by
  intro g h hsrc
  rw [boolSeq_complement_rightAct, boolSeq_complement_rightAct, hsrc]

theorem S3_fpf :
    ∀ g : S3,
      (singleton3 0).rightAct (g : Equiv.Perm (Fin 3))
        ≠ (singleton3 0).complement.rightAct (g : Equiv.Perm (Fin 3)) := by
  intro g h
  have h0 := congrFun h ((g : Equiv.Perm (Fin 3))⁻¹ 0)
  simp [BoolSeq.rightAct, BoolSeq.complement, singleton3] at h0

theorem S3_active :
    ∀ g : S3,
      (singleton3 0).complement.rightAct (g : Equiv.Perm (Fin 3)) ∉ fullyFixed S3 := by
  intro g hFix
  let a : Fin 3 := ((g : Equiv.Perm (Fin 3))⁻¹) 0
  let b : Fin 3 := ((g : Equiv.Perm (Fin 3))⁻¹) 1
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (g : Equiv.Perm (Fin 3)) h
    simp [a, b] at h'
  have hmove := hFix (Equiv.swap a b) trivial
  have hval := congrFun hmove a
  simp [BoolSeq.rightAct, BoolSeq.complement, singleton3, a, b] at hval

/-! ## Exact graph stabilizer -/

abbrev S3_graph : Set (BoolSeq 3 × BoolSeq 3) :=
  orbitPairGraph S3 (singleton3 0) (singleton3 0).complement

theorem S3_le_graphStabIn :
    S3 ≤ graphStabIn (outsideStab S3) S3_graph := by
  intro σ hσ
  refine ⟨le_outsideStab S3 hσ, ?_, ?_⟩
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
    have hσinv : σ⁻¹ ∈ S3 := S3.inv_mem hσ
    obtain ⟨g, hp_eq⟩ := hp
    refine ⟨g * ⟨σ⁻¹, hσinv⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl

theorem S3_graphStab_exact :
    graphStabIn (outsideStab S3) S3_graph = S3 := by
  apply le_antisymm
  · intro σ _hσ
    trivial
  · exact S3_le_graphStabIn

/-- Concrete `HomPairCert` for the natural full symmetric group on three
points. -/
def S3_homPairCert : HomPairCert S3 where
  A := singleton3 0
  B := (singleton3 0).complement
  wellDefined := S3_wellDefined
  fpf := S3_fpf
  active := S3_active
  graphStab_exact := S3_graphStab_exact

theorem S3_recoverable : RecoverableActiveBaseSelection S3 :=
  homPair_to_recoverable_from_homPair S3_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts
