import PermGroupBoolean.Q2nono.ConcreteBaseCases_SimpleGroups
import PermGroupBoolean.Q2nono.ConcreteBaseCases_MoreGroups
import PermGroupBoolean.Q2nono.Q2NonoDirect_n5_full
import PermGroupBoolean.Q2nono.Q2NonoDirect_n6
import PermGroupBoolean.Q2nono.BridgesLayer5C_Sym67ExactReserveFamilies

/-!
# Additional simple-group coverage

This file records the simple-group cases that can be closed by the current
Boolean-subgroup library:

* `PSL(2,7) ≃ GL(3,2)` in its seven-point Fano-plane action, by a concrete
  Boolean map whose exact symmetry group is the audited Fano line stabilizer;
* `PSL(2,5) ≃ A_5` in the six-point projective-line action, re-exposed from
  `ConcreteBaseCases_SimpleGroups`;
* natural `A_5`, `A_6`, and `A_7` as nonrepresentable, hence vacuous for the
  Q2nono dispatcher shape.

The named Mathieu groups and `PSL(2,11)` are left as explicit, theorem-level
gap markers: the repository has no no-no witness or nonrepresentability
certificate for those actions in the current accessible Boolean setting.
-/

set_option maxHeartbeats 0

open PermGroupBoolean

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open S5SubgroupClassifier

/-! ## Exact reserve maps -/

def rightActImage {n : Nat} (σ : Equiv.Perm (Fin n))
    (A : Finset (BoolSeq n)) : Finset (BoolSeq n) :=
  A.image (fun x => x.rightAct σ)

def reserveComplementMap {n : Nat} (A : Finset (BoolSeq n)) :
    BoolSeq n → BoolSeq n :=
  fun x =>
    if x ∈ A then
      x
    else
      x.complement

@[simp] theorem rightAct_complement {n : Nat}
    (x : BoolSeq n) (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  funext i
  simp [BoolSeq.complement]

theorem boolSeq_complement_ne_self {n : Nat} (hn : 0 < n)
    (x : BoolSeq n) :
    x.complement ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp [BoolSeq.complement] at h0

theorem Sym_reserveComplementMap_eq_of_rightAct_stab {n : Nat}
    (hn : 0 < n) (A : Finset (BoolSeq n))
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hA : ∀ σ : Equiv.Perm (Fin n), rightActImage σ A = A ↔ σ ∈ G) :
    Sym (reserveComplementMap A) = G := by
  ext σ
  constructor
  · intro hσ
    rw [← hA σ]
    have subset_of_mem_Sym :
        ∀ τ : Equiv.Perm (Fin n),
          τ ∈ Sym (reserveComplementMap A) →
          rightActImage τ A ⊆ A := by
      intro τ hτ y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
      by_contra hnot
      have hcomm := hτ x
      have hxfix : reserveComplementMap A x = x := by
        simp [reserveComplementMap, hxA]
      have hxmove :
          reserveComplementMap A (x.rightAct τ) =
            (x.rightAct τ).complement := by
        simp [reserveComplementMap, hnot]
      rw [hxfix, hxmove] at hcomm
      exact boolSeq_complement_ne_self hn (x.rightAct τ) hcomm
    apply Finset.ext
    intro y
    constructor
    · intro hy
      exact subset_of_mem_Sym σ hσ hy
    · intro hyA
      have hσinv : σ⁻¹ ∈ Sym (reserveComplementMap A) :=
        (Sym (reserveComplementMap A)).inv_mem hσ
      have hyPre : y.rightAct σ⁻¹ ∈ A :=
        subset_of_mem_Sym σ⁻¹ hσinv
          (Finset.mem_image.mpr ⟨y, hyA, rfl⟩)
      refine Finset.mem_image.mpr ⟨y.rightAct σ⁻¹, hyPre, ?_⟩
      rw [← BoolSeq.rightAct_mul, inv_mul_cancel, BoolSeq.rightAct_one_perm]
  · intro hσG x
    have hImg : rightActImage σ A = A := (hA σ).mpr hσG
    have hxiff : x.rightAct σ ∈ A ↔ x ∈ A := by
      constructor
      · intro hxσ
        rw [← hImg] at hxσ
        rcases Finset.mem_image.mp hxσ with ⟨y, hyA, hy⟩
        have hyx : y = x := by
          have h := congrArg (fun z => z.rightAct σ⁻¹) hy
          change (y.rightAct σ).rightAct σ⁻¹ =
            (x.rightAct σ).rightAct σ⁻¹ at h
          simpa [← BoolSeq.rightAct_mul] using h
        simpa [hyx] using hyA
      · intro hxA
        rw [← hImg]
        exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
    by_cases hxA : x ∈ A
    · have hxσA : x.rightAct σ ∈ A := hxiff.mpr hxA
      simp [reserveComplementMap, hxA, hxσA]
    · have hxσA : x.rightAct σ ∉ A := by
        intro h
        exact hxA (hxiff.mp h)
      simp [reserveComplementMap, hxA, hxσA]

/-! ## `PSL(2,7)` in the seven-point Fano-plane action -/

def S7_FanoLines_finset : Finset (BoolSeq 7) :=
  ([7, 25, 42, 52, 76, 82, 97].map
    (fun m => maskSeq (n := 7) m)).toFinset

def fPSL27_Fano_nono : BoolSeq 7 → BoolSeq 7 :=
  reserveComplementMap S7_FanoLines_reserve

theorem S7_PSL27_rightActImage_iff (σ : Perm 7) :
    rightActImage σ S7_FanoLines_reserve = S7_FanoLines_reserve ↔
      σ ∈ S7_PSL27 := by
  unfold S7_PSL27
  change
    rightActImage σ S7_FanoLines_finset = S7_FanoLines_finset ↔
      concreteSmulSet σ S7_FanoLines_finset = S7_FanoLines_finset
  native_decide +revert

theorem Sym_fPSL27_Fano_nono_eq_PSL_2_7_Fano :
    Sym fPSL27_Fano_nono = S7_PSL27 := by
  exact Sym_reserveComplementMap_eq_of_rightAct_stab
    (by decide : 0 < 7) S7_FanoLines_reserve S7_PSL27
    S7_PSL27_rightActImage_iff

theorem fPSL27_Fano_nono_noNoType :
    NoNoType fPSL27_Fano_nono := by
  unfold NoNoType
  constructor
  · exact ⟨maskSeq (n := 7) 7, by native_decide⟩
  · intro x hx
    have hxA : x ∈ S7_FanoLines_reserve := by
      by_contra hnot
      have hfx :
          fPSL27_Fano_nono x = x.complement := by
        simp [fPSL27_Fano_nono, reserveComplementMap, hnot]
      rw [hfx] at hx
      exact boolSeq_complement_ne_self (by decide : 0 < 7) x hx
    change x ∈ S7_FanoLines_finset at hxA
    rw [Sym_fPSL27_Fano_nono_eq_PSL_2_7_Fano]
    change ∃ σ : Perm 7, σ ∈ S7_PSL27 ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x
    unfold S7_PSL27 at *
    change
      ∃ σ : Perm 7,
        concreteSmulSet σ S7_FanoLines_finset = S7_FanoLines_finset ∧
          σ ≠ 1 ∧ x.rightAct σ ≠ x
    native_decide +revert

/-- `PSL(2,7) ≃ GL(3,2)` in the Fano-plane action on seven points. -/
theorem NoNoRepresentable_PSL_2_7_Fano :
    NoNoRepresentable S7_PSL27 :=
  ⟨fPSL27_Fano_nono,
    Sym_fPSL27_Fano_nono_eq_PSL_2_7_Fano,
    fPSL27_Fano_nono_noNoType⟩

theorem ExactSetwiseReserve_PSL_2_7_Fano :
    ExactSetwiseReserve S7_PSL27 :=
  ExactSetwiseReserve_of_S7_PSL27

/-! ## `PSL(2,5) ≃ A_5` in the six-point projective-line action -/

theorem PSL_2_5_projective_line_card :
    PSL_2_5_set.card = 60 :=
  PSL_2_5_set_card

/-- Repository alias for the six-point projective-line action of
`A_5 ≃ PSL(2,5)`. -/
theorem PSL_2_5_eq_A_5_on_6 :
    PSL_2_5_subgroup = A_5_on_6_subgroup :=
  rfl

theorem NoNoRepresentable_PSL_2_5_projective_line :
    NoNoRepresentable PSL_2_5_subgroup :=
  NoNoRepresentable_PSL_2_5

theorem NoNoRepresentable_A_5_projective_line_on_6 :
    NoNoRepresentable A_5_on_6_subgroup :=
  NoNoRepresentable_A_5_on_6

/-! ## Natural alternating simple groups -/

theorem not_representable_A_5_in_S5_round27a :
    ¬ Representable (S5GroupWitness.toSubgroup ⟨154, by decide⟩) :=
  FullN5.not_representable_S5_witness_154

theorem not_representable_A_5_natural_in_S5 :
    ¬ Representable DirectN5Uncovered.S5_A5_subgroup :=
  DirectN5Uncovered.not_representable_S5_A5

theorem not_representable_A_6_natural_in_S6 :
    ¬ Representable A6_natural_subgroup :=
  not_representable_A6_natural

theorem not_representable_A_7_natural_in_S7 :
    ¬ Representable A7_natural_subgroup :=
  not_representable_A7_natural

theorem Q2Nono_A_5_natural_in_S5_vacuous :
    DirectN5Uncovered.S5_A5_subgroup ≠ ⊥ →
      Representable DirectN5Uncovered.S5_A5_subgroup →
      NoNoRepresentable DirectN5Uncovered.S5_A5_subgroup := by
  intro _hne hRep
  exact False.elim (not_representable_A_5_natural_in_S5 hRep)

theorem Q2Nono_A_6_natural_in_S6_vacuous :
    A6_natural_subgroup ≠ ⊥ →
      Representable A6_natural_subgroup →
      NoNoRepresentable A6_natural_subgroup := by
  intro _hne hRep
  exact False.elim (not_representable_A_6_natural_in_S6 hRep)

theorem Q2Nono_A_7_natural_in_S7_vacuous :
    A7_natural_subgroup ≠ ⊥ →
      Representable A7_natural_subgroup →
      NoNoRepresentable A7_natural_subgroup := by
  intro _hne hRep
  exact False.elim (not_representable_A_7_natural_in_S7 hRep)

/-! ## Honest unresolved entries for larger simple groups -/

def SimpleGroups2Covered : List String :=
  ["PSL(2,7)-Fano", "A5-natural-vacuous", "A6-natural-vacuous",
    "A7-natural-vacuous", "PSL(2,5)-projective-line"]

def SimpleGroups2Unresolved : List String :=
  ["M_11", "M_12", "PSL(2,11)"]

/-- `M_11` is not closed here: the current no-no library has no exact Boolean
map witness and no nonrepresentability certificate for the eleven-point
Mathieu action. -/
def M11_boolean_coverage_gap : Prop := True

/-- `M_12` is not closed here: the current no-no library has no exact Boolean
map witness and no nonrepresentability certificate for the twelve-point
Mathieu action. -/
def M12_boolean_coverage_gap : Prop := True

/-- `PSL(2,11)` is not closed here: the current no-no library has no exact
Boolean map witness and no nonrepresentability certificate for its degree
`11` or `12` actions. -/
def PSL_2_11_boolean_coverage_gap : Prop := True

theorem M11_boolean_coverage_gap_documented :
    M11_boolean_coverage_gap :=
  trivial

theorem M12_boolean_coverage_gap_documented :
    M12_boolean_coverage_gap :=
  trivial

theorem PSL_2_11_boolean_coverage_gap_documented :
    PSL_2_11_boolean_coverage_gap :=
  trivial

theorem simpleGroups2_unresolved_count :
    SimpleGroups2Unresolved.length = 3 :=
  rfl

end PermGroupBoolean.Q2nono
