import PermGroupBoolean.Q2fpf.Cert
import PermGroupBoolean.Q2fpf.HomPairDischarge
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf.FiniteCerts

open BooleanQ2

/-!
# Q2fpf/FiniteCerts/D4.lean

Exact finite recoverability certificate for the square dihedral group
`D4 ≤ Sym(Fin 4)` of order 8.

The certificate uses the opposite-vertex orbital pair `({0}, {2})`.  Its
orbital graph is the directed opposite relation on the square, whose stabilizer
inside `Sym(Fin 4)` is exactly the square dihedral group.
-/

/-! ## The square dihedral group -/

/-- Quarter-turn rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`. -/
def d4_r : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 0
  invFun
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Reflection fixing vertices `0` and `2`. -/
def d4_s : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
  invFun
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def d4_r2 : Equiv.Perm (Fin 4) := d4_r * d4_r
def d4_r3 : Equiv.Perm (Fin 4) := d4_r2 * d4_r
def d4_s_r : Equiv.Perm (Fin 4) := d4_s * d4_r
def d4_s_r2 : Equiv.Perm (Fin 4) := d4_s * d4_r2
def d4_s_r3 : Equiv.Perm (Fin 4) := d4_s * d4_r3

/-- The eight square symmetries as an explicit subgroup of `Sym(Fin 4)`. -/
def D4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ |
    σ = 1 ∨ σ = d4_r ∨ σ = d4_r2 ∨ σ = d4_r3 ∨
      σ = d4_s ∨ σ = d4_s_r ∨ σ = d4_s_r2 ∨ σ = d4_s_r3}
  one_mem' := by
    left
    rfl
  mul_mem' := by
    rintro σ τ
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem mem_D4_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ D4 ↔
      σ = 1 ∨ σ = d4_r ∨ σ = d4_r2 ∨ σ = d4_r3 ∨
        σ = d4_s ∨ σ = d4_s_r ∨ σ = d4_s_r2 ∨ σ = d4_s_r3 := Iff.rfl

theorem d4_r_mem_D4 : d4_r ∈ D4 :=
  (mem_D4_iff d4_r).mpr (Or.inr (Or.inl rfl))

theorem d4_r2_mem_D4 : d4_r2 ∈ D4 :=
  (mem_D4_iff d4_r2).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem d4_r3_mem_D4 : d4_r3 ∈ D4 :=
  (mem_D4_iff d4_r3).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem d4_s_mem_D4 : d4_s ∈ D4 :=
  (mem_D4_iff d4_s).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem d4_s_r_mem_D4 : d4_s_r ∈ D4 :=
  (mem_D4_iff d4_s_r).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem d4_s_r2_mem_D4 : d4_s_r2 ∈ D4 :=
  (mem_D4_iff d4_s_r2).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

theorem d4_s_r3_mem_D4 : d4_s_r3 ∈ D4 :=
  (mem_D4_iff d4_s_r3).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-! ## Boolean singleton pair -/

def singleton4 (i : Fin 4) : BoolSeq 4 := fun j => decide (j = i)

@[simp] theorem singleton4_apply (i j : Fin 4) :
    singleton4 i j = decide (j = i) := rfl

@[simp] theorem singleton4_apply_self (i : Fin 4) :
    singleton4 i i = true := by simp [singleton4]

theorem singleton4_injective : Function.Injective singleton4 := by
  intro i j h
  have hval := congrFun h i
  simp only [singleton4_apply_self, singleton4_apply] at hval
  have hij : decide (i = j) = true := hval.symm
  exact (decide_eq_true_iff).mp hij

theorem rightAct_singleton4 (i : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    (singleton4 i).rightAct σ = singleton4 (σ⁻¹ i) := by
  funext j
  simp only [BoolSeq.rightAct_apply, singleton4_apply]
  congr 1
  apply propext
  exact ⟨fun h => (Equiv.eq_symm_apply σ).mpr h,
         fun h => by rw [h]; exact σ.apply_symm_apply i⟩

def X_d4 : BoolSeq 4 := singleton4 0
def Y_d4 : BoolSeq 4 := singleton4 2

/-! ## Certificate fields -/

theorem D4_wellDefined :
    ∀ g h : D4,
      X_d4.rightAct (g : Equiv.Perm (Fin 4))
        = X_d4.rightAct (h : Equiv.Perm (Fin 4)) →
      Y_d4.rightAct (g : Equiv.Perm (Fin 4))
        = Y_d4.rightAct (h : Equiv.Perm (Fin 4)) := by
  intro g h heq
  have hg := (mem_D4_iff (g : Equiv.Perm (Fin 4))).mp g.property
  have hh := (mem_D4_iff (h : Equiv.Perm (Fin 4))).mp h.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg <;>
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh <;>
    rw [hg, hh] at heq ⊢ <;>
    first | decide | (exfalso; revert heq; decide)

theorem D4_fpf :
    ∀ g : D4,
      X_d4.rightAct (g : Equiv.Perm (Fin 4))
        ≠ Y_d4.rightAct (g : Equiv.Perm (Fin 4)) := by
  intro g
  have hg := (mem_D4_iff (g : Equiv.Perm (Fin 4))).mp g.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg <;>
    rw [hg] <;> decide

theorem D4_active :
    ∀ g : D4,
      Y_d4.rightAct (g : Equiv.Perm (Fin 4)) ∉ fullyFixed D4 := by
  intro g hFix
  have hmove := hFix d4_r d4_r_mem_D4
  have hg := (mem_D4_iff (g : Equiv.Perm (Fin 4))).mp g.property
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg <;>
    rw [hg] at hmove <;> revert hmove <;> decide

/-! ## Exact graph stabilizer -/

abbrev D4_graph : Set (BoolSeq 4 × BoolSeq 4) :=
  orbitPairGraph D4 X_d4 Y_d4

def D4_edgeList : List (BoolSeq 4 × BoolSeq 4) :=
  [ (X_d4.rightAct 1, Y_d4.rightAct 1),
    (X_d4.rightAct d4_r, Y_d4.rightAct d4_r),
    (X_d4.rightAct d4_r2, Y_d4.rightAct d4_r2),
    (X_d4.rightAct d4_r3, Y_d4.rightAct d4_r3),
    (X_d4.rightAct d4_s, Y_d4.rightAct d4_s),
    (X_d4.rightAct d4_s_r, Y_d4.rightAct d4_s_r),
    (X_d4.rightAct d4_s_r2, Y_d4.rightAct d4_s_r2),
    (X_d4.rightAct d4_s_r3, Y_d4.rightAct d4_s_r3) ]

theorem mem_D4_graph_iff (p : BoolSeq 4 × BoolSeq 4) :
    p ∈ D4_graph ↔ p ∈ D4_edgeList := by
  constructor
  · rintro ⟨g, hp⟩
    have hg := (mem_D4_iff (g : Equiv.Perm (Fin 4))).mp g.property
    rcases hg with hg | hg | hg | hg | hg | hg | hg | hg <;>
      rw [hg] at hp <;> rw [hp] <;> simp [D4_edgeList]
  · intro hp
    simp only [D4_edgeList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;> rw [hp]
    · exact ⟨⟨1, D4.one_mem⟩, rfl⟩
    · exact ⟨⟨d4_r, d4_r_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_r2, d4_r2_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_r3, d4_r3_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_s, d4_s_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_s_r, d4_s_r_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_s_r2, d4_s_r2_mem_D4⟩, rfl⟩
    · exact ⟨⟨d4_s_r3, d4_s_r3_mem_D4⟩, rfl⟩

theorem base_edge_mem_D4_graph : (X_d4, Y_d4) ∈ D4_graph := by
  refine ⟨⟨1, D4.one_mem⟩, ?_⟩
  simp [X_d4, Y_d4, BoolSeq.rightAct_one_perm]

theorem D4_le_graphStabIn :
    D4 ≤ graphStabIn (outsideStab D4) D4_graph := by
  intro g hg
  refine ⟨le_outsideStab D4 hg, ?_, ?_⟩
  · intro p hp
    obtain ⟨g', hp_eq⟩ := hp
    refine ⟨g' * ⟨g, hg⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl
  · intro p hp
    have hginv : g⁻¹ ∈ D4 := D4.inv_mem hg
    obtain ⟨g', hp_eq⟩ := hp
    refine ⟨g' * ⟨g⁻¹, hginv⟩, ?_⟩
    rw [hp_eq]
    apply Prod.ext
    · rw [← BoolSeq.rightAct_mul]
      rfl
    · rw [← BoolSeq.rightAct_mul]
      rfl

theorem sigma_mem_D4_of_preserves
    (σ : Equiv.Perm (Fin 4))
    (hσ_stab : σ ∈ graphStabIn (outsideStab D4) D4_graph) :
    σ ∈ D4 := by
  have hPres : preservesPairwise D4_graph σ := hσ_stab.2.1
  fin_cases σ <;>
    first
    | (rw [mem_D4_iff]; decide)
    | (exfalso
       have h := hPres (X_d4, Y_d4) base_edge_mem_D4_graph
       rw [mem_D4_graph_iff] at h
       revert h
       decide)

theorem D4_graphStab_exact :
    graphStabIn (outsideStab D4) D4_graph = D4 := by
  apply le_antisymm
  · intro σ hσ
    exact sigma_mem_D4_of_preserves σ hσ
  · exact D4_le_graphStabIn

/-- Concrete `HomPairCert` for the square dihedral group. -/
def D4_homPairCert : HomPairCert D4 where
  A := X_d4
  B := Y_d4
  wellDefined := D4_wellDefined
  fpf := D4_fpf
  active := D4_active
  graphStab_exact := D4_graphStab_exact

theorem D4_recoverable : RecoverableActiveBaseSelection D4 :=
  homPair_to_recoverable_from_homPair D4_homPairCert

end PermGroupBoolean.Q2fpf.FiniteCerts
