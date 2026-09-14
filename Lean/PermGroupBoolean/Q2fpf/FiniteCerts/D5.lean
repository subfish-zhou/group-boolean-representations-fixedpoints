import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/D5.lean

Exact finite recoverability certificate for the pentagon dihedral group
`D5 ≤ Sym(Fin 5)` of order 10.

The certificate uses the singleton source `{0}` and the unordered neighbor
target `{1, 4}`.  Its orbital graph is the vertex-to-neighbor-pair relation of
the 5-cycle, whose full stabilizer is the pentagon dihedral group.
-/

/-! ## The pentagon dihedral group -/

/-- Rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0`. -/
def d5_r : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 0
  invFun
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Reflection fixing vertex `0`. -/
def d5_s : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | 4 => 1
  invFun
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | 4 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def d5_r2 : Equiv.Perm (Fin 5) := d5_r * d5_r
def d5_r3 : Equiv.Perm (Fin 5) := d5_r2 * d5_r
def d5_r4 : Equiv.Perm (Fin 5) := d5_r3 * d5_r
def d5_s_r : Equiv.Perm (Fin 5) := d5_s * d5_r
def d5_s_r2 : Equiv.Perm (Fin 5) := d5_s * d5_r2
def d5_s_r3 : Equiv.Perm (Fin 5) := d5_s * d5_r3
def d5_s_r4 : Equiv.Perm (Fin 5) := d5_s * d5_r4

/-- The ten pentagon symmetries as an explicit subgroup of `Sym(Fin 5)`. -/
def D5 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ |
    σ = 1 ∨ σ = d5_r ∨ σ = d5_r2 ∨ σ = d5_r3 ∨ σ = d5_r4 ∨
      σ = d5_s ∨ σ = d5_s_r ∨ σ = d5_s_r2 ∨ σ = d5_s_r3 ∨ σ = d5_s_r4}
  one_mem' := by
    left
    rfl
  mul_mem' := by
    rintro σ τ
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem mem_D5_iff (σ : Equiv.Perm (Fin 5)) :
    σ ∈ D5 ↔
      σ = 1 ∨ σ = d5_r ∨ σ = d5_r2 ∨ σ = d5_r3 ∨ σ = d5_r4 ∨
        σ = d5_s ∨ σ = d5_s_r ∨ σ = d5_s_r2 ∨ σ = d5_s_r3 ∨ σ = d5_s_r4 :=
  Iff.rfl

theorem d5_r_mem_D5 : d5_r ∈ D5 :=
  (mem_D5_iff d5_r).mpr (Or.inr (Or.inl rfl))

theorem d5_r2_mem_D5 : d5_r2 ∈ D5 :=
  (mem_D5_iff d5_r2).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem d5_r3_mem_D5 : d5_r3 ∈ D5 :=
  (mem_D5_iff d5_r3).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem d5_r4_mem_D5 : d5_r4 ∈ D5 :=
  (mem_D5_iff d5_r4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem d5_s_mem_D5 : d5_s ∈ D5 :=
  (mem_D5_iff d5_s).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem d5_s_r_mem_D5 : d5_s_r ∈ D5 :=
  (mem_D5_iff d5_s_r).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

theorem d5_s_r2_mem_D5 : d5_s_r2 ∈ D5 :=
  (mem_D5_iff d5_s_r2).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))

theorem d5_s_r3_mem_D5 : d5_s_r3 ∈ D5 :=
  (mem_D5_iff d5_s_r3).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))

theorem d5_s_r4_mem_D5 : d5_s_r4 ∈ D5 :=
  (mem_D5_iff d5_s_r4).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))

/-! ## Boolean source and target -/

def singleton_d5 (i : Fin 5) : BoolSeq 5 := fun j => decide (j = i)

def doubleton_d5 (a b : Fin 5) : BoolSeq 5 :=
  fun j => decide (j = a) || decide (j = b)

def X_d5 : BoolSeq 5 := singleton_d5 0
def Y_d5 : BoolSeq 5 := doubleton_d5 1 4

/-! ## Certificate fields -/

theorem D5_wellDefined :
    ∀ g h : D5,
      X_d5.rightAct (g : Equiv.Perm (Fin 5))
        = X_d5.rightAct (h : Equiv.Perm (Fin 5)) →
      Y_d5.rightAct (g : Equiv.Perm (Fin 5))
        = Y_d5.rightAct (h : Equiv.Perm (Fin 5)) := by
  intro g h heq
  have hg := (mem_D5_iff (g : Equiv.Perm (Fin 5))).mp g.property
  have hh := (mem_D5_iff (h : Equiv.Perm (Fin 5))).mp h.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;>
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
    rw [hg, hh] at heq ⊢ <;>
    first | decide | (exfalso; revert heq; decide)

theorem D5_fpf :
    ∀ g : D5,
      X_d5.rightAct (g : Equiv.Perm (Fin 5))
        ≠ Y_d5.rightAct (g : Equiv.Perm (Fin 5)) := by
  intro g
  have hg := (mem_D5_iff (g : Equiv.Perm (Fin 5))).mp g.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;>
    rw [hg] <;> decide

theorem D5_active :
    ∀ g : D5,
      Y_d5.rightAct (g : Equiv.Perm (Fin 5)) ∉ fullyFixed D5 := by
  intro g hFix
  have hmove := hFix d5_r d5_r_mem_D5
  have hg := (mem_D5_iff (g : Equiv.Perm (Fin 5))).mp g.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;>
    rw [hg] at hmove <;> revert hmove <;> decide

/-! ## Exact graph stabilizer -/

abbrev D5_graph : Set (BoolSeq 5 × BoolSeq 5) :=
  orbitPairGraph D5 X_d5 Y_d5

def D5_edgeList : List (BoolSeq 5 × BoolSeq 5) :=
  [ (X_d5.rightAct 1, Y_d5.rightAct 1),
    (X_d5.rightAct d5_r, Y_d5.rightAct d5_r),
    (X_d5.rightAct d5_r2, Y_d5.rightAct d5_r2),
    (X_d5.rightAct d5_r3, Y_d5.rightAct d5_r3),
    (X_d5.rightAct d5_r4, Y_d5.rightAct d5_r4),
    (X_d5.rightAct d5_s, Y_d5.rightAct d5_s),
    (X_d5.rightAct d5_s_r, Y_d5.rightAct d5_s_r),
    (X_d5.rightAct d5_s_r2, Y_d5.rightAct d5_s_r2),
    (X_d5.rightAct d5_s_r3, Y_d5.rightAct d5_s_r3),
    (X_d5.rightAct d5_s_r4, Y_d5.rightAct d5_s_r4) ]

theorem mem_D5_graph_iff (p : BoolSeq 5 × BoolSeq 5) :
    p ∈ D5_graph ↔ p ∈ D5_edgeList := by
  constructor
  · rintro ⟨g, hp_eq⟩
    have hg := (mem_D5_iff (g : Equiv.Perm (Fin 5))).mp g.property
    rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;>
      rw [hg] at hp_eq <;> rw [hp_eq] <;> simp [D5_edgeList]
  · intro hp
    simp only [D5_edgeList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;> rw [hp]
    · exact ⟨⟨1, D5.one_mem⟩, rfl⟩
    · exact ⟨⟨d5_r, d5_r_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_r2, d5_r2_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_r3, d5_r3_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_r4, d5_r4_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_s, d5_s_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_s_r, d5_s_r_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_s_r2, d5_s_r2_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_s_r3, d5_s_r3_mem_D5⟩, rfl⟩
    · exact ⟨⟨d5_s_r4, d5_s_r4_mem_D5⟩, rfl⟩

theorem edge0_mem_D5_graph : (X_d5.rightAct 1, Y_d5.rightAct 1) ∈ D5_graph := by
  exact ⟨⟨1, D5.one_mem⟩, rfl⟩

theorem edge1_mem_D5_graph : (X_d5.rightAct d5_r, Y_d5.rightAct d5_r) ∈ D5_graph := by
  exact ⟨⟨d5_r, d5_r_mem_D5⟩, rfl⟩

theorem edge2_mem_D5_graph : (X_d5.rightAct d5_r2, Y_d5.rightAct d5_r2) ∈ D5_graph := by
  exact ⟨⟨d5_r2, d5_r2_mem_D5⟩, rfl⟩

theorem edge3_mem_D5_graph : (X_d5.rightAct d5_r3, Y_d5.rightAct d5_r3) ∈ D5_graph := by
  exact ⟨⟨d5_r3, d5_r3_mem_D5⟩, rfl⟩

theorem edge4_mem_D5_graph : (X_d5.rightAct d5_r4, Y_d5.rightAct d5_r4) ∈ D5_graph := by
  exact ⟨⟨d5_r4, d5_r4_mem_D5⟩, rfl⟩

theorem D5_le_graphStabIn :
    D5 ≤ graphStabIn (outsideStab D5) D5_graph := by
  intro σ hσ
  refine ⟨le_outsideStab D5 hσ, ?_, ?_⟩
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
    have hσinv : σ⁻¹ ∈ D5 := D5.inv_mem hσ
    obtain ⟨g, hp_eq⟩ := hp
    refine ⟨g * ⟨σ⁻¹, hσinv⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl

set_option maxHeartbeats 0 in
theorem sigma_mem_D5_of_preserves
    (σ : Equiv.Perm (Fin 5))
    (hσ_stab : σ ∈ graphStabIn (outsideStab D5) D5_graph) :
    σ ∈ D5 := by
  have hPres : preservesPairwise D5_graph σ := hσ_stab.2.1
  fin_cases σ <;>
    first
    | (rw [mem_D5_iff]; decide)
    | (exfalso
       have h := hPres (X_d5.rightAct 1, Y_d5.rightAct 1) edge0_mem_D5_graph
       rw [mem_D5_graph_iff] at h
       revert h
       decide)
    | (exfalso
       have h := hPres (X_d5.rightAct d5_r, Y_d5.rightAct d5_r) edge1_mem_D5_graph
       rw [mem_D5_graph_iff] at h
       revert h
       decide)

theorem D5_graphStab_exact :
    graphStabIn (outsideStab D5) D5_graph = D5 := by
  apply le_antisymm
  · intro σ hσ
    exact sigma_mem_D5_of_preserves σ hσ
  · exact D5_le_graphStabIn

/-- Concrete `HomPairCert` for the pentagon dihedral group. -/
def D5_homPairCert : HomPairCert D5 where
  A := X_d5
  B := Y_d5
  wellDefined := D5_wellDefined
  fpf := D5_fpf
  active := D5_active
  graphStab_exact := D5_graphStab_exact

theorem D5_recoverable : RecoverableActiveBaseSelection D5 :=
  homPair_to_recoverable_from_homPair D5_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts
