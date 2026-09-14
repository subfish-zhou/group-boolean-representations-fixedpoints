import PermGroupBoolean.Q2nono.Mathieu_M22_ReverseCardBound

/-!
# Oriented `M_22` Witt-block stabilizer main scaffold

The unmarked stabilizer of the 77 Witt hexads is not `M_22`: it contains odd
automorphisms and has the expected `M22.2` size.  This file therefore records
the usable orientation marker for the reverse target: keep the Witt-block
stabilizer and require even sign.

The file also supplies the matching lower-bound side for the displayed
`M_22` generator closure.  A tuple BFS gives words reaching every ordered
distinct image of `(0,1,2)`, and a 48-word certificate gives the pointwise
seed stabilizer inside `M_22`.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

/-! ## Word certificates for the displayed generator closure -/

structure M22WordCert where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr, Inhabited

def M22WordCert.eval (c : M22WordCert) : ConcretePerm 22 :=
  M22EvalWord c.len c.code

def M22WordCert.step (c : M22WordCert) (k : Nat) : M22WordCert :=
  { len := c.len + 1, code := c.code + k * 4 ^ c.len }

def M22TupleCert := M22Tuple3 × M22WordCert

def M22TupleCert.step (c : M22TupleCert) (k : Nat) : M22TupleCert :=
  (M22Tuple3.act (M22WordGen k) c.1, c.2.step k)

def M22TupleCert.expand (c : M22TupleCert) : List M22TupleCert :=
  [c.step 0, c.step 1, c.step 2, c.step 3]

def M22TupleCert.insertFresh
    (acc : Array (Option M22WordCert) × List M22TupleCert)
    (c : M22TupleCert) :
    Array (Option M22WordCert) × List M22TupleCert :=
  let table := acc.1
  let fresh := acc.2
  let idx := c.1.code
  match table[idx]? with
  | some none => (table.set! idx (some c.2), c :: fresh)
  | _ => acc

def M22TupleCert.stepLayer
    (table : Array (Option M22WordCert)) (frontier : List M22TupleCert) :
    Array (Option M22WordCert) × List M22TupleCert :=
  frontier.foldl
    (fun acc c => c.expand.foldl M22TupleCert.insertFresh acc)
    (table, [])

def M22TupleCert.search : Nat → Array (Option M22WordCert) →
    List M22TupleCert → Array (Option M22WordCert)
  | 0, table, _frontier => table
  | depth + 1, table, frontier =>
      let next := M22TupleCert.stepLayer table frontier
      M22TupleCert.search depth next.1 next.2

def M22TupleWordCertTable : Array (Option M22WordCert) :=
  let base : M22TupleCert := (M22Tuple3.base, ⟨0, 0⟩)
  let table := (Array.replicate 10648 none).set! base.1.code (some base.2)
  M22TupleCert.search 22 table [base]

def M22TupleWordCert (t : M22Tuple3) : M22WordCert :=
  match M22TupleWordCertTable[t.code]? with
  | some (some c) => c
  | _ => default

theorem M22TupleWordCert_spec (t : M22Tuple3) (ht : t.distinct) :
    M22Tuple3.ofPerm (M22TupleWordCert t).eval = t := by
  native_decide +revert

theorem M22WordGen_mem (k : Nat) :
    M22WordGen k ∈ Mathieu_M22_subgroup := by
  rcases k with _ | k
  · exact M22_gen_standard_a_mem
  rcases k with _ | k
  · exact Mathieu_M22_subgroup.inv_mem M22_gen_standard_a_mem
  rcases k with _ | k
  · exact M22_gen_standard_b_mem
  rcases k with _ | k
  · exact Mathieu_M22_subgroup.inv_mem M22_gen_standard_b_mem
  · exact Mathieu_M22_subgroup.one_mem

theorem M22EvalWordAux_mem (len code : Nat) {acc : ConcretePerm 22}
    (hacc : acc ∈ Mathieu_M22_subgroup) :
    M22EvalWordAux len code acc ∈ Mathieu_M22_subgroup := by
  induction len generalizing code acc with
  | zero => exact hacc
  | succ len ih =>
      exact ih (code / 4)
        (Mathieu_M22_subgroup.mul_mem (M22WordGen_mem (code % 4)) hacc)

theorem M22EvalWord_mem (len code : Nat) :
    M22EvalWord len code ∈ Mathieu_M22_subgroup := by
  unfold M22EvalWord
  exact M22EvalWordAux_mem len code Mathieu_M22_subgroup.one_mem

theorem M22WordCert_mem (c : M22WordCert) :
    c.eval ∈ Mathieu_M22_subgroup :=
  M22EvalWord_mem c.len c.code

def M22MathieuPermOfTuple (t : {t : M22Tuple3 // t.distinct}) :
    ConcretePerm 22 :=
  (M22TupleWordCert t.1).eval

theorem M22MathieuPermOfTuple_mem (t : {t : M22Tuple3 // t.distinct}) :
    M22MathieuPermOfTuple t ∈ Mathieu_M22_subgroup := by
  exact M22WordCert_mem (M22TupleWordCert t.1)

theorem M22MathieuPermOfTuple_spec (t : {t : M22Tuple3 // t.distinct}) :
    M22Tuple3.ofPerm (M22MathieuPermOfTuple t) = t.1 := by
  exact M22TupleWordCert_spec t.1 t.2

/-! ## The 48 certified pointwise seed stabilizer elements inside `M_22` -/

def M22BaseStabilizerWordCerts : List M22WordCert :=
  [⟨0, 0⟩,
    ⟨13, 52989090⟩,
    ⟨20, 587506790952⟩,
    ⟨20, 604728668810⟩,
    ⟨20, 698075456035⟩,
    ⟨20, 175167545907⟩,
    ⟨21, 700759974440⟩,
    ⟨21, 3515641268770⟩,
    ⟨23, 55580308572296⟩,
    ⟨23, 56294978495010⟩,
    ⟨23, 56226259018530⟩,
    ⟨23, 14073681447074⟩,
    ⟨23, 38702792477834⟩,
    ⟨23, 44842179764771⟩,
    ⟨24, 150120434968712⟩,
    ⟨24, 154524906473672⟩,
    ⟨24, 222321072442568⟩,
    ⟨24, 55122458102984⟩,
    ⟨24, 222316777317154⟩,
    ⟨24, 55126495103138⟩,
    ⟨24, 224904404846754⟩,
    ⟨24, 220770488590898⟩,
    ⟨24, 179394552039562⟩,
    ⟨24, 178340784933002⟩,
    ⟨24, 179437501450442⟩,
    ⟨24, 55191014253347⟩,
    ⟨25, 883056158386376⟩,
    ⟨25, 714833454641954⟩,
    ⟨25, 619240474944050⟩,
    ⟨25, 220598794596914⟩,
    ⟨25, 899547399336586⟩,
    ⟨25, 883124944970275⟩,
    ⟨26, 2402212932799688⟩,
    ⟨26, 2869940781195816⟩,
    ⟨26, 3555967481203852⟩,
    ⟨26, 618072244014242⟩,
    ⟨26, 3532217782579762⟩,
    ⟨26, 717749744340106⟩,
    ⟨27, 2406610980971048⟩,
    ⟨27, 2431240093442700⟩,
    ⟨27, 14111349337105036⟩,
    ⟨27, 2871041966246092⟩,
    ⟨27, 11437270956122674⟩,
    ⟨27, 2431195373777714⟩,
    ⟨27, 14129999118545546⟩,
    ⟨28, 11409393960781960⟩,
    ⟨28, 56517247873109132⟩,
    ⟨29, 56449806507740360⟩]

def M22BaseStabilizerPermSet : Finset (ConcretePerm 22) :=
  (M22BaseStabilizerWordCerts.map M22WordCert.eval).toFinset

theorem M22BaseStabilizerPermSet_card :
    M22BaseStabilizerPermSet.card = 48 := by
  native_decide

theorem M22BaseStabilizerPermSet_subset :
    ∀ ρ : ConcretePerm 22, ρ ∈ M22BaseStabilizerPermSet →
      ρ ∈ Mathieu_M22_subgroup := by
  intro ρ hρ
  unfold M22BaseStabilizerPermSet at hρ
  rcases List.mem_map.mp (List.mem_toFinset.mp hρ) with ⟨c, _hc, rfl⟩
  exact M22WordCert_mem c

private theorem M22BaseStabilizerWordCerts_fix_seed_list :
    M22BaseStabilizerWordCerts.all
      (fun c => decide (M22Tuple3.ofPerm c.eval = M22Tuple3.base)) = true := by
  native_decide

theorem M22BaseStabilizerPermSet_fix_seed
    (ρ : ConcretePerm 22) (hρ : ρ ∈ M22BaseStabilizerPermSet) :
    M22Tuple3.ofPerm ρ = M22Tuple3.base := by
  unfold M22BaseStabilizerPermSet at hρ
  rcases List.mem_map.mp (List.mem_toFinset.mp hρ) with ⟨c, hc, rfl⟩
  have hdec :=
    (List.all_eq_true.mp M22BaseStabilizerWordCerts_fix_seed_list) c hc
  exact of_decide_eq_true hdec

theorem M22Tuple3_ofPerm_mul_of_fix_base
    (σ ρ : ConcretePerm 22) (t : M22Tuple3)
    (hσ : M22Tuple3.ofPerm σ = t)
    (hρ : M22Tuple3.ofPerm ρ = M22Tuple3.base) :
    M22Tuple3.ofPerm (σ * ρ) = t := by
  unfold M22Tuple3.ofPerm at hσ hρ ⊢
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hρ0 := congrArg M22Tuple3.a hρ
  have hρ1 := congrArg M22Tuple3.b hρ
  have hρ2 := congrArg M22Tuple3.c hρ
  simp only [M22Tuple3.base] at hρ0 hρ1 hρ2
  rw [hρ0, hρ1, hρ2]
  exact hσ

def M22MathieuTupleBaseStabRaw
    (u : {t : M22Tuple3 // t.distinct} ×
      {ρ : ConcretePerm 22 // ρ ∈ M22BaseStabilizerPermSet}) :
    ConcretePerm 22 :=
  M22MathieuPermOfTuple u.1 * u.2.1

theorem M22MathieuTupleBaseStabRaw_mem
    (u : {t : M22Tuple3 // t.distinct} ×
      {ρ : ConcretePerm 22 // ρ ∈ M22BaseStabilizerPermSet}) :
    M22MathieuTupleBaseStabRaw u ∈ Mathieu_M22_subgroup :=
    Mathieu_M22_subgroup.mul_mem
      (M22MathieuPermOfTuple_mem u.1)
      (M22BaseStabilizerPermSet_subset u.2.1 u.2.2)

def M22MathieuTupleBaseStabPerm
    (u : {t : M22Tuple3 // t.distinct} ×
      {ρ : ConcretePerm 22 // ρ ∈ M22BaseStabilizerPermSet}) :
    Mathieu_M22_subgroup :=
  ⟨M22MathieuTupleBaseStabRaw u, M22MathieuTupleBaseStabRaw_mem u⟩

theorem M22MathieuTupleBaseStabRaw_injective :
    Function.Injective M22MathieuTupleBaseStabRaw := by
  intro u v hperm
  have hpermExpanded :
      M22MathieuPermOfTuple u.1 * u.2.1 =
        M22MathieuPermOfTuple v.1 * v.2.1 := by
    simpa [M22MathieuTupleBaseStabRaw] using hperm
  have huTuple :
      M22Tuple3.ofPerm (M22MathieuPermOfTuple u.1 * u.2.1) = u.1.1 :=
    M22Tuple3_ofPerm_mul_of_fix_base
      (M22MathieuPermOfTuple u.1) u.2.1 u.1.1
      (M22MathieuPermOfTuple_spec u.1)
      (M22BaseStabilizerPermSet_fix_seed u.2.1 u.2.2)
  have hvTuple :
      M22Tuple3.ofPerm (M22MathieuPermOfTuple v.1 * v.2.1) = v.1.1 :=
    M22Tuple3_ofPerm_mul_of_fix_base
      (M22MathieuPermOfTuple v.1) v.2.1 v.1.1
      (M22MathieuPermOfTuple_spec v.1)
      (M22BaseStabilizerPermSet_fix_seed v.2.1 v.2.2)
  have ht : u.1 = v.1 := by
    apply Subtype.ext
    calc
      u.1.1 =
          M22Tuple3.ofPerm (M22MathieuPermOfTuple u.1 * u.2.1) := huTuple.symm
      _ = M22Tuple3.ofPerm (M22MathieuPermOfTuple v.1 * v.2.1) := by
            rw [hpermExpanded]
      _ = v.1.1 := hvTuple
  apply Prod.ext
  · exact ht
  · apply Subtype.ext
    have hperm' :
        M22MathieuPermOfTuple u.1 * u.2.1 =
          M22MathieuPermOfTuple u.1 * v.2.1 := by
      simpa [ht] using hpermExpanded
    calc
      u.2.1 =
          (M22MathieuPermOfTuple u.1)⁻¹ *
            (M22MathieuPermOfTuple u.1 * u.2.1) := by
              simp
      _ = (M22MathieuPermOfTuple u.1)⁻¹ *
            (M22MathieuPermOfTuple u.1 * v.2.1) := by rw [hperm']
      _ = v.2.1 := by
              simp

theorem M22MathieuTupleBaseStabPerm_injective :
    Function.Injective M22MathieuTupleBaseStabPerm := by
  intro u v h
  apply M22MathieuTupleBaseStabRaw_injective
  have hval :
      (M22MathieuTupleBaseStabPerm u).1 =
        (M22MathieuTupleBaseStabPerm v).1 := by
    rw [h]
  simpa [M22MathieuTupleBaseStabPerm] using hval

noncomputable instance : Fintype Mathieu_M22_subgroup := by
  classical
  exact Subtype.fintype _

theorem Mathieu_M22_card_ge_443520 :
    443520 ≤ Fintype.card Mathieu_M22_subgroup := by
  let D :=
    {t : M22Tuple3 // t.distinct} ×
      {ρ : ConcretePerm 22 // ρ ∈ M22BaseStabilizerPermSet}
  have hle : Fintype.card D ≤ Fintype.card Mathieu_M22_subgroup :=
    Fintype.card_le_of_injective
      M22MathieuTupleBaseStabPerm
      M22MathieuTupleBaseStabPerm_injective
  have hcardPerm :
      Fintype.card {ρ : ConcretePerm 22 // ρ ∈ M22BaseStabilizerPermSet} = 48 := by
    rw [← M22BaseStabilizerPermSet_card]
    exact Fintype.card_coe _
  have hcardD : Fintype.card D = 443520 := by
    unfold D
    rw [Fintype.card_prod, M22Tuple3_distinct_card, hcardPerm]
  rw [← hcardD]
  exact hle

/-! ## Even orientation marker for the block stabilizer -/

theorem M22_gen_standard_a_even :
    Equiv.Perm.sign M22_gen_standard_a = 1 := by
  native_decide

theorem M22_gen_standard_b_even :
    Equiv.Perm.sign M22_gen_standard_b = 1 := by
  native_decide

theorem Mathieu_M22_le_alternatingNaturalSubgroup :
    Mathieu_M22_subgroup ≤ alternatingNaturalSubgroup 22 := by
  rw [Mathieu_M22_subgroup, Subgroup.closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · change M22_gen_standard_a ∈ alternatingSet 22
    simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M22_gen_standard_a_even
  · change M22_gen_standard_b ∈ alternatingSet 22
    simp only [alternatingSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact M22_gen_standard_b_even

/-- The oriented half of the Witt-block stabilizer: block-preserving and even. -/
def M22EvenWittOrbitStabilizer : Subgroup (ConcretePerm 22) where
  carrier := {σ |
    rightActImage σ M22WittOrbit = M22WittOrbit ∧ Equiv.Perm.sign σ = 1}
  one_mem' := by
    constructor
    · change (1 : ConcretePerm 22) ∈ M22WittOrbitStabilizer
      exact M22WittOrbitStabilizer.one_mem
    · simp
  mul_mem' := by
    intro σ τ hσ hτ
    constructor
    · change σ * τ ∈ M22WittOrbitStabilizer
      exact M22WittOrbitStabilizer.mul_mem hσ.1 hτ.1
    · simp [Equiv.Perm.sign_mul, hσ.2, hτ.2]
  inv_mem' := by
    intro σ hσ
    constructor
    · change σ⁻¹ ∈ M22WittOrbitStabilizer
      exact M22WittOrbitStabilizer.inv_mem hσ.1
    · simp [Equiv.Perm.sign_inv, hσ.2]

noncomputable instance : Fintype M22EvenWittOrbitStabilizer := by
  classical
  exact Subtype.fintype (fun σ : ConcretePerm 22 => σ ∈ M22EvenWittOrbitStabilizer)

theorem Mathieu_M22_le_M22EvenWittOrbitStabilizer :
    Mathieu_M22_subgroup ≤ M22EvenWittOrbitStabilizer := by
  intro σ hσ
  constructor
  · exact Mathieu_M22_le_M22WittOrbitStabilizer hσ
  · have hAlt := Mathieu_M22_le_alternatingNaturalSubgroup hσ
    change σ ∈ alternatingSet 22 at hAlt
    simpa [alternatingSet] using hAlt

/--
The exact oriented reverse statement.  This is the replacement for the false
unmarked `M22WittOrbit_stabilizer_reverse_statement`.
-/
def M22EvenWittOrbit_stabilizer_reverse_statement : Prop :=
  ∀ σ : ConcretePerm 22,
    rightActImage σ M22WittOrbit = M22WittOrbit →
      Equiv.Perm.sign σ = 1 →
        σ ∈ Mathieu_M22_subgroup

/-- Exactness of the oriented block stabilizer. -/
def M22EvenWittOrbit_stabilizer_exact_statement : Prop :=
  ∀ σ : ConcretePerm 22,
    (rightActImage σ M22WittOrbit = M22WittOrbit ∧
      Equiv.Perm.sign σ = 1) ↔
      σ ∈ Mathieu_M22_subgroup

def M22EvenWittOrbitStabilizer_card_le_443520_statement : Prop :=
  Fintype.card M22EvenWittOrbitStabilizer ≤ 443520

theorem Mathieu_M22_subgroup_eq_M22EvenWittOrbitStabilizer_of_card_bound
    (hcard : M22EvenWittOrbitStabilizer_card_le_443520_statement) :
    Mathieu_M22_subgroup = M22EvenWittOrbitStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge Mathieu_M22_le_M22EvenWittOrbitStabilizer
  have hcard' :
      Fintype.card M22EvenWittOrbitStabilizer ≤
        Fintype.card Mathieu_M22_subgroup :=
    hcard.trans Mathieu_M22_card_ge_443520
  simpa only [Nat.card_eq_fintype_card] using hcard'

theorem M22EvenWittOrbit_stabilizer_reverse_of_card_bound
    (hcard : M22EvenWittOrbitStabilizer_card_le_443520_statement) :
    M22EvenWittOrbit_stabilizer_reverse_statement := by
  intro σ hσ heven
  rw [Mathieu_M22_subgroup_eq_M22EvenWittOrbitStabilizer_of_card_bound hcard]
  exact ⟨hσ, heven⟩

theorem M22EvenWittOrbit_stabilizer_exact_of_card_bound
    (hcard : M22EvenWittOrbitStabilizer_card_le_443520_statement) :
    M22EvenWittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · intro hσ
    exact M22EvenWittOrbit_stabilizer_reverse_of_card_bound
      hcard σ hσ.1 hσ.2
  · intro hσ
    exact Mathieu_M22_le_M22EvenWittOrbitStabilizer hσ

/-! ## Concrete witness that the unmarked reverse target is false -/

def M22OddWittOrbitWitness : ConcretePerm 22 :=
  Equiv.swap (4 : Fin 22) 11 *
    Equiv.swap (5 : Fin 22) 10 *
    Equiv.swap (6 : Fin 22) 14 *
    Equiv.swap (8 : Fin 22) 16 *
    Equiv.swap (9 : Fin 22) 17 *
    Equiv.swap (12 : Fin 22) 13 *
    Equiv.swap (15 : Fin 22) 18

theorem M22OddWittOrbitWitness_stabilizes :
    rightActImage M22OddWittOrbitWitness M22WittOrbit = M22WittOrbit := by
  native_decide

theorem M22OddWittOrbitWitness_odd :
    Equiv.Perm.sign M22OddWittOrbitWitness ≠ 1 := by
  native_decide

theorem M22OddWittOrbitWitness_not_mem_Mathieu_M22 :
    M22OddWittOrbitWitness ∉ Mathieu_M22_subgroup := by
  intro hmem
  have hAlt := Mathieu_M22_le_alternatingNaturalSubgroup hmem
  change M22OddWittOrbitWitness ∈ alternatingSet 22 at hAlt
  have heven : Equiv.Perm.sign M22OddWittOrbitWitness = 1 := by
    simpa [alternatingSet] using hAlt
  exact M22OddWittOrbitWitness_odd heven

theorem not_M22WittOrbit_stabilizer_reverse_statement :
    ¬ M22WittOrbit_stabilizer_reverse_statement := by
  intro hrev
  exact M22OddWittOrbitWitness_not_mem_Mathieu_M22
    (hrev M22OddWittOrbitWitness M22OddWittOrbitWitness_stabilizes)

end PermGroupBoolean.Q2nono
