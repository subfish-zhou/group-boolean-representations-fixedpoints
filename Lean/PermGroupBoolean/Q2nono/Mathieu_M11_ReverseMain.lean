import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseSetup
import PermGroupBoolean.Q2nono.Mathieu_M11_ReverseCardBound

/-!
# Closing the `M_11` Witt-block stabilizer reverse inclusion

The card-bound layer proves that the Witt-block stabilizer has at most 7920
elements.  This file supplies the matching lower bound for the displayed
generator closure by an executable tuple certificate: a breadth-first search on
ordered distinct images of `(0,1,2,3)` records a word in the symmetric generator
alphabet for each of the 7920 possible tuples.
-/

set_option maxHeartbeats 0

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

structure M11WordCert where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr, Inhabited

def M11WordCert.eval (c : M11WordCert) : S11Perm :=
  M11EvalWord c.len c.code

def M11WordCert.step (c : M11WordCert) (k : Nat) : M11WordCert :=
  { len := c.len + 1, code := c.code + k * 4 ^ c.len }

def M11TupleCert := M11Tuple4 × M11WordCert

def M11TupleCert.step (c : M11TupleCert) (k : Nat) : M11TupleCert :=
  (M11Tuple4.act (M11WordGen k) c.1, c.2.step k)

def M11TupleCert.expand (c : M11TupleCert) : List M11TupleCert :=
  [c.step 0, c.step 1, c.step 2, c.step 3]

def M11TupleCert.insertFresh
    (acc : Array (Option M11WordCert) × List M11TupleCert)
    (c : M11TupleCert) :
    Array (Option M11WordCert) × List M11TupleCert :=
  let table := acc.1
  let fresh := acc.2
  let idx := c.1.code
  match table[idx]? with
  | some none => (table.set! idx (some c.2), c :: fresh)
  | _ => acc

def M11TupleCert.stepLayer
    (table : Array (Option M11WordCert)) (frontier : List M11TupleCert) :
    Array (Option M11WordCert) × List M11TupleCert :=
  frontier.foldl
    (fun acc c => c.expand.foldl M11TupleCert.insertFresh acc)
    (table, [])

def M11TupleCert.search : Nat → Array (Option M11WordCert) →
    List M11TupleCert → Array (Option M11WordCert)
  | 0, table, _frontier => table
  | depth + 1, table, frontier =>
      let next := M11TupleCert.stepLayer table frontier
      M11TupleCert.search depth next.1 next.2

def M11TupleWordCertTable : Array (Option M11WordCert) :=
  let base : M11TupleCert := (M11Tuple4.base, ⟨0, 0⟩)
  let table := (Array.replicate 14641 none).set! base.1.code (some base.2)
  M11TupleCert.search 11 table [base]

def M11TupleWordCert (t : M11Tuple4) : M11WordCert :=
  match M11TupleWordCertTable[t.code]? with
  | some (some c) => c
  | _ => default

theorem M11TupleWordCert_spec (t : M11Tuple4) (ht : t.distinct) :
    M11Tuple4.ofPerm (M11TupleWordCert t).eval = t := by
  native_decide +revert

theorem M11WordGen_mem (k : Nat) :
    M11WordGen k ∈ Mathieu_M11_subgroup := by
  rcases k with _ | k
  · exact M11_gen_cycle_mem
  rcases k with _ | k
  · exact Mathieu_M11_subgroup.inv_mem M11_gen_cycle_mem
  rcases k with _ | k
  · exact M11_gen_fourcycles_mem
  rcases k with _ | k
  · exact Mathieu_M11_subgroup.inv_mem M11_gen_fourcycles_mem
  · exact Mathieu_M11_subgroup.one_mem

theorem M11EvalWordAux_mem (len code : Nat) {acc : S11Perm}
    (hacc : acc ∈ Mathieu_M11_subgroup) :
    M11EvalWordAux len code acc ∈ Mathieu_M11_subgroup := by
  induction len generalizing code acc with
  | zero => exact hacc
  | succ len ih =>
      exact ih (code / 4)
        (Mathieu_M11_subgroup.mul_mem (M11WordGen_mem (code % 4)) hacc)

theorem M11EvalWord_mem (len code : Nat) :
    M11EvalWord len code ∈ Mathieu_M11_subgroup := by
  unfold M11EvalWord
  exact M11EvalWordAux_mem len code Mathieu_M11_subgroup.one_mem

theorem M11WordCert_mem (c : M11WordCert) :
    c.eval ∈ Mathieu_M11_subgroup :=
  M11EvalWord_mem c.len c.code

def M11MathieuPermOfTuple (t : {t : M11Tuple4 // t.distinct}) : S11Perm :=
  (M11TupleWordCert t.1).eval

theorem M11MathieuPermOfTuple_mem (t : {t : M11Tuple4 // t.distinct}) :
    M11MathieuPermOfTuple t ∈ Mathieu_M11_subgroup := by
  exact M11WordCert_mem (M11TupleWordCert t.1)

theorem M11MathieuPermOfTuple_spec (t : {t : M11Tuple4 // t.distinct}) :
    M11Tuple4.ofPerm (M11MathieuPermOfTuple t) = t.1 := by
  exact M11TupleWordCert_spec t.1 t.2

theorem M11MathieuPermOfTuple_injective :
    Function.Injective M11MathieuPermOfTuple := by
  intro t u hperm
  apply Subtype.ext
  calc
    t.1 = M11Tuple4.ofPerm (M11MathieuPermOfTuple t) :=
      (M11MathieuPermOfTuple_spec t).symm
    _ = M11Tuple4.ofPerm (M11MathieuPermOfTuple u) := by rw [hperm]
    _ = u.1 := M11MathieuPermOfTuple_spec u

noncomputable def M11MathieuTuplePermSet : Finset S11Perm :=
  Finset.univ.image M11MathieuPermOfTuple

theorem M11MathieuTuplePermSet_card :
    M11MathieuTuplePermSet.card = 7920 := by
  unfold M11MathieuTuplePermSet
  rw [Finset.card_image_of_injective _ M11MathieuPermOfTuple_injective]
  exact M11Tuple4_distinct_card

theorem M11MathieuTuplePermSet_subset :
    ∀ σ : S11Perm, σ ∈ M11MathieuTuplePermSet →
      σ ∈ Mathieu_M11_subgroup := by
  intro σ hσ
  unfold M11MathieuTuplePermSet at hσ
  rcases Finset.mem_image.mp hσ with ⟨t, _ht, rfl⟩
  exact M11MathieuPermOfTuple_mem t

noncomputable instance : Fintype Mathieu_M11_subgroup := by
  classical
  exact Subtype.fintype _

theorem Mathieu_M11_card_ge_7920 :
    7920 ≤ Fintype.card Mathieu_M11_subgroup := by
  have hle :
      Fintype.card {σ : S11Perm // σ ∈ M11MathieuTuplePermSet} ≤
        Fintype.card Mathieu_M11_subgroup :=
    Fintype.card_le_of_injective
      (fun σ : {σ : S11Perm // σ ∈ M11MathieuTuplePermSet} =>
        (⟨σ.1, M11MathieuTuplePermSet_subset σ.1 σ.2⟩ :
          Mathieu_M11_subgroup))
      (by
        intro σ τ h
        apply Subtype.ext
        exact congrArg (fun x : Mathieu_M11_subgroup => (x : S11Perm)) h)
  have hcardSubtype :
      Fintype.card {σ : S11Perm // σ ∈ M11MathieuTuplePermSet} = 7920 := by
    rw [← M11MathieuTuplePermSet_card]
    exact Fintype.card_coe _
  rw [← hcardSubtype]
  exact hle

theorem Mathieu_M11_card_le_7920 :
    Fintype.card Mathieu_M11_subgroup ≤ 7920 := by
  have hle :
      Fintype.card Mathieu_M11_subgroup ≤
        Fintype.card M11WittOrbitStabilizer :=
    Fintype.card_le_of_injective
      (fun σ : Mathieu_M11_subgroup =>
        (⟨σ.1, Mathieu_M11_le_M11WittOrbitStabilizer σ.2⟩ :
          M11WittOrbitStabilizer))
      (by
        intro σ τ h
        apply Subtype.ext
        exact congrArg (fun x : M11WittOrbitStabilizer => (x : S11Perm)) h)
  exact hle.trans M11WittOrbitStabilizer_card_le_7920

theorem Mathieu_M11_card_eq_7920 :
    Fintype.card Mathieu_M11_subgroup = 7920 :=
  le_antisymm Mathieu_M11_card_le_7920 Mathieu_M11_card_ge_7920

theorem Mathieu_M11_subgroup_eq_M11WittOrbitStabilizer :
    Mathieu_M11_subgroup = M11WittOrbitStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge Mathieu_M11_le_M11WittOrbitStabilizer
  have hcard :
      Fintype.card M11WittOrbitStabilizer ≤
        Fintype.card Mathieu_M11_subgroup := by
    rw [Mathieu_M11_card_eq_7920]
    exact M11WittOrbitStabilizer_card_le_7920
  simpa only [Nat.card_eq_fintype_card] using hcard

theorem M11WittOrbit_stabilizer_reverse :
    M11WittOrbit_stabilizer_reverse_statement := by
  intro σ hσ
  change σ ∈ M11WittOrbitStabilizer at hσ
  rw [← Mathieu_M11_subgroup_eq_M11WittOrbitStabilizer] at hσ
  exact hσ

theorem M11WittOrbit_stabilizer_exact :
    M11WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact M11WittOrbit_stabilizer_reverse σ
  · exact M11WittOrbit_stabilized_by_Mathieu_M11 σ

theorem NoNoRepresentable_Mathieu_M11 :
    NoNoRepresentable Mathieu_M11_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M11_of_exact_moved_reserve
      M11WittOrbit
      M11WittOrbit_stabilizer_exact
      ⟨M11_Witt_candidate_base, M11_Witt_candidate_base_mem⟩
      M11WittOrbit_moved_by_Mathieu_M11

end PermGroupBoolean.Q2nono
