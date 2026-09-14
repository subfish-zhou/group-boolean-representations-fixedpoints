import PermGroupBoolean.Q2nono.Mathieu_M12_ReverseSetup
import PermGroupBoolean.Q2nono.Mathieu_M12_ReverseCardBound

/-!
# Closing the `M_12` Witt-block stabilizer reverse inclusion

The card-bound layer proves that the Witt-block stabilizer has at most 95040
elements.  This file supplies the matching lower bound for the displayed
generator closure by an executable tuple certificate: a breadth-first search on
ordered distinct images of `(0,1,2,3,4)` records a word in the symmetric
generator alphabet for each of the 95040 possible tuples.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

structure M12WordCert where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr, Inhabited

def M12WordCert.eval (c : M12WordCert) : S12Perm :=
  M12EvalWord c.len c.code

def M12WordCert.step (c : M12WordCert) (k : Nat) : M12WordCert :=
  { len := c.len + 1, code := c.code + k * 6 ^ c.len }

def M12TupleCert := M12Tuple5 × M12WordCert

def M12TupleCert.step (c : M12TupleCert) (k : Nat) : M12TupleCert :=
  (M12Tuple5.act (M12WordGen k) c.1, c.2.step k)

def M12TupleCert.expand (c : M12TupleCert) : List M12TupleCert :=
  [c.step 0, c.step 1, c.step 2, c.step 3, c.step 4, c.step 5]

def M12TupleCert.insertFresh
    (acc : Array (Option M12WordCert) × List M12TupleCert)
    (c : M12TupleCert) :
    Array (Option M12WordCert) × List M12TupleCert :=
  let table := acc.1
  let fresh := acc.2
  let idx := c.1.code
  match table[idx]? with
  | some none => (table.set! idx (some c.2), c :: fresh)
  | _ => acc

def M12TupleCert.stepLayer
    (table : Array (Option M12WordCert)) (frontier : List M12TupleCert) :
    Array (Option M12WordCert) × List M12TupleCert :=
  frontier.foldl
    (fun acc c => c.expand.foldl M12TupleCert.insertFresh acc)
    (table, [])

def M12TupleCert.search : Nat → Array (Option M12WordCert) →
    List M12TupleCert → Array (Option M12WordCert)
  | 0, table, _frontier => table
  | depth + 1, table, frontier =>
      let next := M12TupleCert.stepLayer table frontier
      M12TupleCert.search depth next.1 next.2

def M12TupleWordCertTable : Array (Option M12WordCert) :=
  let base : M12TupleCert := (M12Tuple5.base, ⟨0, 0⟩)
  let table := (Array.replicate 248832 none).set! base.1.code (some base.2)
  M12TupleCert.search 11 table [base]

def M12TupleWordCert (t : M12Tuple5) : M12WordCert :=
  match M12TupleWordCertTable[t.code]? with
  | some (some c) => c
  | _ => default

theorem M12TupleWordCert_spec (t : M12Tuple5) (ht : t.distinct) :
    M12Tuple5.ofPerm (M12TupleWordCert t).eval = t := by
  native_decide +revert

theorem M12WordGen_mem (k : Nat) :
    M12WordGen k ∈ Mathieu_M12_subgroup := by
  rcases k with _ | k
  · exact M12_gen_cycle_mem
  rcases k with _ | k
  · exact Mathieu_M12_subgroup.inv_mem M12_gen_cycle_mem
  rcases k with _ | k
  · exact M12_gen_fourcycles_mem
  rcases k with _ | k
  · exact Mathieu_M12_subgroup.inv_mem M12_gen_fourcycles_mem
  rcases k with _ | k
  · exact M12_gen_involution_mem
  rcases k with _ | k
  · exact Mathieu_M12_subgroup.inv_mem M12_gen_involution_mem
  · exact Mathieu_M12_subgroup.one_mem

theorem M12EvalWordAux_mem (len code : Nat) {acc : S12Perm}
    (hacc : acc ∈ Mathieu_M12_subgroup) :
    M12EvalWordAux len code acc ∈ Mathieu_M12_subgroup := by
  induction len generalizing code acc with
  | zero => exact hacc
  | succ len ih =>
      exact ih (code / 6)
        (Mathieu_M12_subgroup.mul_mem (M12WordGen_mem (code % 6)) hacc)

theorem M12EvalWord_mem (len code : Nat) :
    M12EvalWord len code ∈ Mathieu_M12_subgroup := by
  unfold M12EvalWord
  exact M12EvalWordAux_mem len code Mathieu_M12_subgroup.one_mem

theorem M12WordCert_mem (c : M12WordCert) :
    c.eval ∈ Mathieu_M12_subgroup :=
  M12EvalWord_mem c.len c.code

def M12MathieuPermOfTuple (t : {t : M12Tuple5 // t.distinct}) : S12Perm :=
  (M12TupleWordCert t.1).eval

theorem M12MathieuPermOfTuple_mem (t : {t : M12Tuple5 // t.distinct}) :
    M12MathieuPermOfTuple t ∈ Mathieu_M12_subgroup := by
  exact M12WordCert_mem (M12TupleWordCert t.1)

theorem M12MathieuPermOfTuple_spec (t : {t : M12Tuple5 // t.distinct}) :
    M12Tuple5.ofPerm (M12MathieuPermOfTuple t) = t.1 := by
  exact M12TupleWordCert_spec t.1 t.2

theorem M12MathieuPermOfTuple_injective :
    Function.Injective M12MathieuPermOfTuple := by
  intro t u hperm
  apply Subtype.ext
  calc
    t.1 = M12Tuple5.ofPerm (M12MathieuPermOfTuple t) :=
      (M12MathieuPermOfTuple_spec t).symm
    _ = M12Tuple5.ofPerm (M12MathieuPermOfTuple u) := by rw [hperm]
    _ = u.1 := M12MathieuPermOfTuple_spec u

noncomputable def M12MathieuTuplePermSet : Finset S12Perm :=
  Finset.univ.image M12MathieuPermOfTuple

theorem M12MathieuTuplePermSet_card :
    M12MathieuTuplePermSet.card = 95040 := by
  unfold M12MathieuTuplePermSet
  rw [Finset.card_image_of_injective _ M12MathieuPermOfTuple_injective]
  exact M12Tuple5_distinct_card

theorem M12MathieuTuplePermSet_subset :
    ∀ σ : S12Perm, σ ∈ M12MathieuTuplePermSet →
      σ ∈ Mathieu_M12_subgroup := by
  intro σ hσ
  unfold M12MathieuTuplePermSet at hσ
  rcases Finset.mem_image.mp hσ with ⟨t, _ht, rfl⟩
  exact M12MathieuPermOfTuple_mem t

noncomputable instance : Fintype Mathieu_M12_subgroup := by
  classical
  exact Subtype.fintype _

theorem Mathieu_M12_card_ge_95040 :
    95040 ≤ Fintype.card Mathieu_M12_subgroup := by
  have hle :
      Fintype.card {σ : S12Perm // σ ∈ M12MathieuTuplePermSet} ≤
        Fintype.card Mathieu_M12_subgroup :=
    Fintype.card_le_of_injective
      (fun σ : {σ : S12Perm // σ ∈ M12MathieuTuplePermSet} =>
        (⟨σ.1, M12MathieuTuplePermSet_subset σ.1 σ.2⟩ :
          Mathieu_M12_subgroup))
      (by
        intro σ τ h
        apply Subtype.ext
        exact congrArg (fun x : Mathieu_M12_subgroup => (x : S12Perm)) h)
  have hcardSubtype :
      Fintype.card {σ : S12Perm // σ ∈ M12MathieuTuplePermSet} = 95040 := by
    rw [← M12MathieuTuplePermSet_card]
    exact Fintype.card_coe _
  rw [← hcardSubtype]
  exact hle

theorem Mathieu_M12_card_le_95040 :
    Fintype.card Mathieu_M12_subgroup ≤ 95040 := by
  have hle :
      Fintype.card Mathieu_M12_subgroup ≤
        Fintype.card M12WittOrbitStabilizer :=
    Fintype.card_le_of_injective
      (fun σ : Mathieu_M12_subgroup =>
        (⟨σ.1, Mathieu_M12_le_M12WittOrbitStabilizer σ.2⟩ :
          M12WittOrbitStabilizer))
      (by
        intro σ τ h
        apply Subtype.ext
        exact congrArg (fun x : M12WittOrbitStabilizer => (x : S12Perm)) h)
  exact hle.trans M12WittOrbitStabilizer_card_le_95040

theorem Mathieu_M12_card_eq_95040 :
    Fintype.card Mathieu_M12_subgroup = 95040 :=
  le_antisymm Mathieu_M12_card_le_95040 Mathieu_M12_card_ge_95040

theorem Mathieu_M12_subgroup_eq_M12WittOrbitStabilizer :
    Mathieu_M12_subgroup = M12WittOrbitStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge Mathieu_M12_le_M12WittOrbitStabilizer
  have hcard :
      Fintype.card M12WittOrbitStabilizer ≤
        Fintype.card Mathieu_M12_subgroup := by
    rw [Mathieu_M12_card_eq_95040]
    exact M12WittOrbitStabilizer_card_le_95040
  simpa only [Nat.card_eq_fintype_card] using hcard

theorem M12WittOrbit_stabilizer_reverse :
    M12WittOrbit_stabilizer_reverse_statement := by
  intro σ hσ
  change σ ∈ M12WittOrbitStabilizer at hσ
  rw [← Mathieu_M12_subgroup_eq_M12WittOrbitStabilizer] at hσ
  exact hσ

theorem M12WittOrbit_stabilizer_exact :
    M12WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact M12WittOrbit_stabilizer_reverse σ
  · exact M12WittOrbit_stabilized_by_Mathieu_M12 σ

theorem NoNoRepresentable_Mathieu_M12 :
    NoNoRepresentable Mathieu_M12_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M12_of_exact_moved_reserve
      M12WittOrbit
      M12WittOrbit_stabilizer_exact
      ⟨M12_Witt_candidate_base, M12_Witt_candidate_base_mem⟩
      M12WittOrbit_moved_by_Mathieu_M12

end PermGroupBoolean.Q2nono
