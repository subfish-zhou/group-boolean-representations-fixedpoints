import PermGroupBoolean.Q2nono.Mathieu_M23_ReverseSetup
import PermGroupBoolean.Q2nono.Mathieu_M23_ReverseCardBound

/-!
# Conditional close for the `M_23` Witt-block stabilizer reverse inclusion

This file supplies the generator-closure lower bound
`10200960 ≤ |Mathieu_M23_subgroup|`.  The construction follows the
`M_11`/`M_12` tuple-certificate pattern, with an additional certified list of
48 words in the pointwise stabilizer of the ordered seed `(0,2,4,5)`.

The reverse stabilizer equality still depends on the finite fiber bound isolated
in `Mathieu_M23_ReverseCardBound`.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 20000

open PermGroupBoolean
open BooleanQ2

namespace PermGroupBoolean.Q2nono

structure M23WordCert where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr, Inhabited

def M23WordCert.eval (c : M23WordCert) : ConcretePerm 23 :=
  M23EvalWord c.len c.code

def M23WordCert.step (c : M23WordCert) (k : Nat) : M23WordCert :=
  { len := c.len + 1, code := c.code + k * 4 ^ c.len }

def M23TupleCert := M23Tuple4 × M23WordCert

def M23TupleCert.step (c : M23TupleCert) (k : Nat) : M23TupleCert :=
  (M23Tuple4.act (M23WordGen k) c.1, c.2.step k)

def M23TupleCert.expand (c : M23TupleCert) : List M23TupleCert :=
  [c.step 0, c.step 1, c.step 2, c.step 3]

def M23TupleCert.insertFresh
    (acc : Array (Option M23WordCert) × List M23TupleCert)
    (c : M23TupleCert) :
    Array (Option M23WordCert) × List M23TupleCert :=
  let table := acc.1
  let fresh := acc.2
  let idx := c.1.code
  match table[idx]? with
  | some none => (table.set! idx (some c.2), c :: fresh)
  | _ => acc

def M23TupleCert.stepLayer
    (table : Array (Option M23WordCert)) (frontier : List M23TupleCert) :
    Array (Option M23WordCert) × List M23TupleCert :=
  frontier.foldl
    (fun acc c => c.expand.foldl M23TupleCert.insertFresh acc)
    (table, [])

def M23TupleCert.search : Nat → Array (Option M23WordCert) →
    List M23TupleCert → Array (Option M23WordCert)
  | 0, table, _frontier => table
  | depth + 1, table, frontier =>
      let next := M23TupleCert.stepLayer table frontier
      M23TupleCert.search depth next.1 next.2

def M23TupleWordCertTable : Array (Option M23WordCert) :=
  let base : M23TupleCert := (M23Tuple4.base, ⟨0, 0⟩)
  let table := (Array.replicate 279841 none).set! base.1.code (some base.2)
  M23TupleCert.search 14 table [base]

def M23TupleWordCert (t : M23Tuple4) : M23WordCert :=
  match M23TupleWordCertTable[t.code]? with
  | some (some c) => c
  | _ => default

theorem M23TupleWordCert_spec (t : M23Tuple4) (ht : t.distinct) :
    M23Tuple4.ofPerm (M23TupleWordCert t).eval = t := by
  native_decide +revert

theorem M23WordGen_mem (k : Nat) :
    M23WordGen k ∈ Mathieu_M23_subgroup := by
  rcases k with _ | k
  · exact M23_gen_cycle_mem
  rcases k with _ | k
  · exact Mathieu_M23_subgroup.inv_mem M23_gen_cycle_mem
  rcases k with _ | k
  · exact M23_gen_fivecycles_mem
  rcases k with _ | k
  · exact Mathieu_M23_subgroup.inv_mem M23_gen_fivecycles_mem
  · exact Mathieu_M23_subgroup.one_mem

theorem M23EvalWordAux_mem (len code : Nat) {acc : ConcretePerm 23}
    (hacc : acc ∈ Mathieu_M23_subgroup) :
    M23EvalWordAux len code acc ∈ Mathieu_M23_subgroup := by
  induction len generalizing code acc with
  | zero => exact hacc
  | succ len ih =>
      exact ih (code / 4)
        (Mathieu_M23_subgroup.mul_mem (M23WordGen_mem (code % 4)) hacc)

theorem M23EvalWord_mem (len code : Nat) :
    M23EvalWord len code ∈ Mathieu_M23_subgroup := by
  unfold M23EvalWord
  exact M23EvalWordAux_mem len code Mathieu_M23_subgroup.one_mem

theorem M23WordCert_mem (c : M23WordCert) :
    c.eval ∈ Mathieu_M23_subgroup :=
  M23EvalWord_mem c.len c.code

def M23MathieuPermOfTuple (t : {t : M23Tuple4 // t.distinct}) :
    ConcretePerm 23 :=
  (M23TupleWordCert t.1).eval

theorem M23MathieuPermOfTuple_mem (t : {t : M23Tuple4 // t.distinct}) :
    M23MathieuPermOfTuple t ∈ Mathieu_M23_subgroup := by
  exact M23WordCert_mem (M23TupleWordCert t.1)

theorem M23MathieuPermOfTuple_spec (t : {t : M23Tuple4 // t.distinct}) :
    M23Tuple4.ofPerm (M23MathieuPermOfTuple t) = t.1 := by
  exact M23TupleWordCert_spec t.1 t.2

/-- The 48 certified pointwise seed-stabilizer words found by Schreier
generators from the ordered-4-tuple transversal. -/
def M23BaseStabilizerWordCerts : Array M23WordCert :=
  #[⟨0, 0⟩,
    ⟨13, 53882882⟩,
    ⟨14, 578906⟩,
    ⟨14, 874648⟩,
    ⟨14, 37536704⟩,
    ⟨14, 42834546⟩,
    ⟨14, 90793629⟩,
    ⟨14, 94538762⟩,
    ⟨14, 96691672⟩,
    ⟨14, 108392611⟩,
    ⟨14, 119589216⟩,
    ⟨14, 121045589⟩,
    ⟨14, 123065800⟩,
    ⟨14, 167092364⟩,
    ⟨14, 211232546⟩,
    ⟨14, 228984871⟩,
    ⟨14, 232314934⟩,
    ⟨14, 257326576⟩,
    ⟨14, 258474591⟩,
    ⟨15, 214729368⟩,
    ⟨15, 231570560⟩,
    ⟨15, 362388864⟩,
    ⟨15, 362581040⟩,
    ⟨15, 366610825⟩,
    ⟨15, 374986944⟩,
    ⟨15, 485874073⟩,
    ⟨15, 906807650⟩,
    ⟨15, 926688725⟩,
    ⟨15, 1007546368⟩,
    ⟨15, 1016488566⟩,
    ⟨15, 1020893130⟩,
    ⟨16, 3364201⟩,
    ⟨16, 914224743⟩,
    ⟨16, 936178487⟩,
    ⟨16, 1453263415⟩,
    ⟨16, 1477273448⟩,
    ⟨16, 1502242312⟩,
    ⟨16, 1556240985⟩,
    ⟨16, 1775066121⟩,
    ⟨16, 1879205212⟩,
    ⟨16, 1922521655⟩,
    ⟨16, 1930218892⟩,
    ⟨16, 1969267288⟩,
    ⟨16, 3701481687⟩,
    ⟨17, 1032427040⟩,
    ⟨17, 2644571912⟩,
    ⟨17, 13519910432⟩,
    ⟨18, 22925497992⟩]

def M23BaseStabilizerWordCert (i : Fin 48) : M23WordCert :=
  match M23BaseStabilizerWordCerts[i.val]? with
  | some c => c
  | none => default

def M23BaseStabilizerPermOfIndex (i : Fin 48) : ConcretePerm 23 :=
  (M23BaseStabilizerWordCert i).eval

theorem M23BaseStabilizerPermOfIndex_mem (i : Fin 48) :
    M23BaseStabilizerPermOfIndex i ∈ Mathieu_M23_subgroup := by
  exact M23WordCert_mem (M23BaseStabilizerWordCert i)

theorem M23BaseStabilizerPermOfIndex_spec (i : Fin 48) :
    M23Tuple4.ofPerm (M23BaseStabilizerPermOfIndex i) = M23Tuple4.base := by
  native_decide +revert

theorem M23BaseStabilizerPermOfIndex_injective :
    Function.Injective M23BaseStabilizerPermOfIndex := by
  intro i j h
  exact
    (by
      native_decide :
        ∀ i j : Fin 48,
          M23BaseStabilizerPermOfIndex i =
            M23BaseStabilizerPermOfIndex j → i = j) i j h

theorem M23Tuple4_ofPerm_mul (σ τ : ConcretePerm 23) :
    M23Tuple4.ofPerm (σ * τ) =
      M23Tuple4.act σ (M23Tuple4.ofPerm τ) := by
  rfl

theorem M23Tuple4_act_base (σ : ConcretePerm 23) :
    M23Tuple4.act σ M23Tuple4.base = M23Tuple4.ofPerm σ := by
  rfl

def M23MathieuPermOfTupleAndStab
    (p : {t : M23Tuple4 // t.distinct} × Fin 48) : ConcretePerm 23 :=
  M23MathieuPermOfTuple p.1 * M23BaseStabilizerPermOfIndex p.2

theorem M23MathieuPermOfTupleAndStab_mem
    (p : {t : M23Tuple4 // t.distinct} × Fin 48) :
    M23MathieuPermOfTupleAndStab p ∈ Mathieu_M23_subgroup := by
  exact Mathieu_M23_subgroup.mul_mem
    (M23MathieuPermOfTuple_mem p.1)
    (M23BaseStabilizerPermOfIndex_mem p.2)

theorem M23MathieuPermOfTupleAndStab_spec
    (p : {t : M23Tuple4 // t.distinct} × Fin 48) :
    M23Tuple4.ofPerm (M23MathieuPermOfTupleAndStab p) = p.1.1 := by
  rcases p with ⟨t, i⟩
  unfold M23MathieuPermOfTupleAndStab
  rw [M23Tuple4_ofPerm_mul, M23BaseStabilizerPermOfIndex_spec i]
  rw [M23Tuple4_act_base, M23MathieuPermOfTuple_spec t]

theorem M23MathieuPermOfTupleAndStab_injective :
    Function.Injective M23MathieuPermOfTupleAndStab := by
  intro p q hperm
  have htuple := congrArg M23Tuple4.ofPerm hperm
  rw [M23MathieuPermOfTupleAndStab_spec p,
    M23MathieuPermOfTupleAndStab_spec q] at htuple
  rcases p with ⟨t, i⟩
  rcases q with ⟨u, j⟩
  have htu : t = u := Subtype.ext htuple
  subst u
  have hk :
      M23BaseStabilizerPermOfIndex i =
        M23BaseStabilizerPermOfIndex j := by
    unfold M23MathieuPermOfTupleAndStab at hperm
    have hcancel :=
      congrArg (fun σ : ConcretePerm 23 =>
        (M23MathieuPermOfTuple t)⁻¹ * σ) hperm
    simpa [mul_assoc] using hcancel
  have hij : i = j := M23BaseStabilizerPermOfIndex_injective hk
  subst j
  rfl

noncomputable instance : Fintype Mathieu_M23_subgroup := by
  classical
  exact Subtype.fintype _

def M23MathieuSubgroupOfTupleAndStab
    (p : {t : M23Tuple4 // t.distinct} × Fin 48) :
    Mathieu_M23_subgroup :=
  ⟨M23MathieuPermOfTupleAndStab p, M23MathieuPermOfTupleAndStab_mem p⟩

theorem M23MathieuSubgroupOfTupleAndStab_injective :
    Function.Injective M23MathieuSubgroupOfTupleAndStab := by
  intro p q h
  apply M23MathieuPermOfTupleAndStab_injective
  have hval :
      (M23MathieuSubgroupOfTupleAndStab p : ConcretePerm 23) =
        (M23MathieuSubgroupOfTupleAndStab q : ConcretePerm 23) := by
    rw [h]
  exact hval

theorem M23TupleStabilizerProduct_card :
    Fintype.card ({t : M23Tuple4 // t.distinct} × Fin 48) = 10200960 := by
  rw [Fintype.card_prod, M23Tuple4_distinct_card]
  native_decide

theorem Mathieu_M23_card_ge_10200960 :
    10200960 ≤ Fintype.card Mathieu_M23_subgroup := by
  have hle :
      Fintype.card ({t : M23Tuple4 // t.distinct} × Fin 48) ≤
        Fintype.card Mathieu_M23_subgroup :=
    Fintype.card_le_of_injective
      M23MathieuSubgroupOfTupleAndStab
      M23MathieuSubgroupOfTupleAndStab_injective
  rw [M23TupleStabilizerProduct_card] at hle
  exact hle

theorem Mathieu_M23_card_le_10200960_of_fiber_bound
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    Fintype.card Mathieu_M23_subgroup ≤ 10200960 := by
  have hle :
      Fintype.card Mathieu_M23_subgroup ≤
        Fintype.card M23WittOrbitStabilizer :=
    Fintype.card_le_of_injective
      (fun σ : Mathieu_M23_subgroup =>
        (⟨σ.1, Mathieu_M23_le_M23WittOrbitStabilizer σ.2⟩ :
          M23WittOrbitStabilizer))
      (by
        intro σ τ h
        apply Subtype.ext
        exact congrArg (fun x : M23WittOrbitStabilizer =>
          (x : ConcretePerm 23)) h)
  exact hle.trans
    (M23WittOrbitStabilizer_card_le_10200960_of_fiber_bound hfiber)

theorem Mathieu_M23_card_eq_10200960
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    Fintype.card Mathieu_M23_subgroup = 10200960 :=
  le_antisymm
    (Mathieu_M23_card_le_10200960_of_fiber_bound hfiber)
    Mathieu_M23_card_ge_10200960

theorem Mathieu_M23_subgroup_eq_M23WittOrbitStabilizer
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    Mathieu_M23_subgroup = M23WittOrbitStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge Mathieu_M23_le_M23WittOrbitStabilizer
  have hcard :
      Fintype.card M23WittOrbitStabilizer ≤
        Fintype.card Mathieu_M23_subgroup := by
    rw [Mathieu_M23_card_eq_10200960 hfiber]
    exact M23WittOrbitStabilizer_card_le_10200960_of_fiber_bound hfiber
  simpa only [Nat.card_eq_fintype_card] using hcard

theorem M23WittOrbit_stabilizer_reverse
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    M23WittOrbit_stabilizer_reverse_statement := by
  intro σ hσ
  change σ ∈ M23WittOrbitStabilizer at hσ
  rw [← Mathieu_M23_subgroup_eq_M23WittOrbitStabilizer hfiber] at hσ
  exact hσ

theorem M23WittOrbit_stabilizer_exact
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    M23WittOrbit_stabilizer_exact_statement := by
  intro σ
  constructor
  · exact M23WittOrbit_stabilizer_reverse hfiber σ
  · exact M23WittOrbit_stabilized_by_Mathieu_M23 σ

theorem NoNoRepresentable_Mathieu_M23
    (hfiber : M23StabilizerFiber_card_le_48_statement) :
    NoNoRepresentable Mathieu_M23_subgroup := by
  exact
    NoNoRepresentable_Mathieu_M23_of_M23WittOrbit_stabilizer_reverse
      (M23WittOrbit_stabilizer_reverse hfiber)

end PermGroupBoolean.Q2nono
