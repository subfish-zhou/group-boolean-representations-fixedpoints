/-
# Obstruction to complement-pair-local loop erasure

The tempting local construction cannot work: on each two-element complement
pair there is only one fixed-point-free self-map, namely complement.  Hence a
loop eraser which never leaves the source complement pair destroys all colour
information and has the full coordinate symmetry group.

We also give a uniform family of exact representatives exhibiting the loss:
`spikePairFunction a` is the identity at `a` and complement everywhere else;
its exact symmetry group is the coordinate stabilizer of `a`.
-/
import PermGroupBoolean.FixedPointFree.Definitions

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry

namespace BoolSeq

/-- A nonempty Boolean cube has no self-complementary point. -/
theorem complement_ne_self {n : ℕ} [NeZero n] (x : BoolSeq n) :
    x.complement ≠ x := by
  intro h
  have hn : n ≠ 0 := NeZero.ne n
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hi := congrFun h i
  simp only [PermGroupBoolean.BoolSeq.complement] at hi
  cases hx : x i <;> simp [hx] at hi

/-- There is only one fixed-point-free map that keeps every output in its
source complement pair.  This is the local cardinality obstruction, proved
without enumeration. -/
theorem eq_complement_of_pairLocal_fixedPointFree {n : ℕ} [NeZero n]
    (h : BoolSeq n → BoolSeq n)
    (hpair : ∀ x, h x = x ∨ h x = x.complement)
    (hfree : FixedPointFree h) :
    h = PermGroupBoolean.BoolSeq.complement := by
  funext x
  rcases hpair x with hx | hx
  · exact (hfree x hx).elim
  · exact hx

/-- Complement commutes with every coordinate permutation. -/
@[simp] theorem pairLoop_complement_rightAct {n : ℕ} (x : BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    x.complement.rightAct σ = (x.rightAct σ).complement := by
  rfl

/-- Consequently complement has the full coordinate symmetry group. -/
theorem Sym_complement_eq_top {n : ℕ} :
    Sym (PermGroupBoolean.BoolSeq.complement : BoolSeq n → BoolSeq n) = ⊤ := by
  apply top_unique
  intro σ _hσ x
  exact (pairLoop_complement_rightAct x σ).symm

end BoolSeq

/-- A representative carrying one bit of colour: loop at `a`, complement at
all other sources. -/
def spikePairFunction {n : ℕ} (a : BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if x = a then x else x.complement

/-- `spikePairFunction a` has exactly the coordinate stabilizer of `a` as its
symmetry group.  Thus even this minimal loop/complement colouring cannot be
recovered by a complement-pair-local fixed-point-free recoding. -/
theorem Sym_spikePairFunction {n : ℕ} [NeZero n] (a : BoolSeq n) :
    Sym (spikePairFunction a) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) a := by
  ext σ
  rw [BoolSeq.mem_stabilizer_iff_rightAct]
  constructor
  · intro hσ
    by_contra hmove
    have heq := hσ a
    simp only [spikePairFunction] at heq
    rw [if_neg hmove] at heq
    exact BoolSeq.complement_ne_self (a.rightAct σ) heq
  · intro hfix x
    by_cases hx : x = a
    · subst x
      simp [spikePairFunction, hfix]
    · have hxσ : x.rightAct σ ≠ a := by
        intro heq
        have := congrArg (fun z => z.rightAct σ⁻¹) heq
        simp only [← BoolSeq.rightAct_mul] at this
        rw [mul_inv_cancel, BoolSeq.rightAct_one_perm] at this
        have hfixinv : a.rightAct σ⁻¹ = a := by
          calc
            a.rightAct σ⁻¹ = (a.rightAct σ).rightAct σ⁻¹ := by rw [hfix]
            _ = a := by
              rw [← BoolSeq.rightAct_mul, mul_inv_cancel,
                BoolSeq.rightAct_one_perm]
        rw [hfixinv] at this
        exact hx this
      simp [spikePairFunction, hx, hxσ, BoolSeq.pairLoop_complement_rightAct]

/-- The obstruction family consists of genuine exact Boolean
representations, not arbitrary coloured functional digraphs. -/
theorem stabilizer_representable_by_spike {n : ℕ} [NeZero n]
    (a : BoolSeq n) :
    Representable (MulAction.stabilizer (Equiv.Perm (Fin n)) a) := by
  exact ⟨spikePairFunction a, Sym_spikePairFunction a⟩

/-- **No-go theorem for the proposed pair transducer.**  If the stabilizer of
`a` is proper, no fixed-point-free map confined to each source complement pair
can retain the exact symmetry of `spikePairFunction a`.  The statement makes
no loop-separation assumption: original complement edges and the unique loop
are both present. -/
theorem no_pairLocal_loopErasure_of_stabilizer_ne_top {n : ℕ} [NeZero n]
    (a : BoolSeq n)
    (ha : MulAction.stabilizer (Equiv.Perm (Fin n)) a ≠ ⊤) :
    ¬ ∃ h : BoolSeq n → BoolSeq n,
      (∀ x, h x = x ∨ h x = x.complement) ∧
      FixedPointFree h ∧ Sym h = Sym (spikePairFunction a) := by
  rintro ⟨h, hpair, hfree, hsym⟩
  have hh : h = BoolSeq.complement :=
    PermGroupBoolean.FixedPointFree.BoolSeq.eq_complement_of_pairLocal_fixedPointFree
      h hpair hfree
  apply ha
  rw [← Sym_spikePairFunction a, ← hsym, hh,
    PermGroupBoolean.FixedPointFree.BoolSeq.Sym_complement_eq_top]

/-! ### A concrete nontrivial Boolean instance in degree three -/

private theorem fin3_indicator0_stabilizer_ne_top :
    MulAction.stabilizer (Equiv.Perm (Fin 3))
      (indicator (0 : Fin 3) : BoolSeq 3) ≠ ⊤ := by
  intro h
  have hm : Equiv.swap (0 : Fin 3) 1 ∈
      MulAction.stabilizer (Equiv.Perm (Fin 3))
        (indicator (0 : Fin 3) : BoolSeq 3) := by
    rw [h]
    exact Subgroup.mem_top _
  rw [BoolSeq.mem_stabilizer_iff_rightAct] at hm
  have hv := congrFun hm 0
  simp [indicator, BoolSeq.rightAct] at hv

private theorem fin3_indicator0_stabilizer_ne_bot :
    MulAction.stabilizer (Equiv.Perm (Fin 3))
      (indicator (0 : Fin 3) : BoolSeq 3) ≠ ⊥ := by
  intro h
  have hm : Equiv.swap (1 : Fin 3) 2 ∈
      MulAction.stabilizer (Equiv.Perm (Fin 3))
        (indicator (0 : Fin 3) : BoolSeq 3) := by
    rw [BoolSeq.mem_stabilizer_iff_rightAct, indicator_rightAct]
    congr 1
  have hs : Equiv.swap (1 : Fin 3) 2 = 1 := by
    simpa [h] using hm
  have hv := Equiv.congr_fun hs (1 : Fin 3)
  simp at hv

/-- A genuine nontrivial exact Boolean representation on `B³` for which the
proposed complement-pair transducer is impossible.  This does not refute the
global fixed-point-free representability conjecture; it proves that any
successful global loop erasure must route at least one edge outside its source
complement pair. -/
theorem fin3_spike_nontrivial_pairLocal_obstruction :
    let a := (indicator (0 : Fin 3) : BoolSeq 3)
    let G := MulAction.stabilizer (Equiv.Perm (Fin 3)) a
    G ≠ ⊥ ∧ Representable G ∧
      ¬ ∃ h : BoolSeq 3 → BoolSeq 3,
        (∀ x, h x = x ∨ h x = x.complement) ∧
        FixedPointFree h ∧ Sym h = G := by
  dsimp
  refine ⟨fin3_indicator0_stabilizer_ne_bot,
    stabilizer_representable_by_spike _, ?_⟩
  rintro ⟨h, hpair, hfree, hsym⟩
  exact no_pairLocal_loopErasure_of_stabilizer_ne_top _
    fin3_indicator0_stabilizer_ne_top
    ⟨h, hpair, hfree, hsym.trans (Sym_spikePairFunction _).symm⟩

end PermGroupBoolean.FixedPointFree
