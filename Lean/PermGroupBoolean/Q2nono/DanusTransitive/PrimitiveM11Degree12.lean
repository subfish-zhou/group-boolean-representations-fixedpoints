import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveMathieuM11M12
import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveTerminals
import PermGroupBoolean.Q2nono.DanusTransitive.HadamardFrame
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.Embedding

/-!
# The transitive degree-twelve action of `M₁₁`

This is the ATLAS degree-12 representation, not the natural degree-11 action
padded by a fixed point and not the intransitive point stabilizer in the
natural action of `M₁₂`.  The two displayed permutations are the ATLAS
standard generators (converted from one-based to zero-based coordinates).

The same-ground action is literal, but its order is kept at an honest,
explicitly named ATLAS boundary.  We do **not** claim to have constructed an
equivalence with the degree-11 model.  The relation terminal below needs no
separate point-transitivity input: its audited nontrivial orbit directly
supplies internal movers by orbit algebra.

An external Sage/GAP audit of these literal generators gives order `7920`, one
point orbit of size `12`, and three orbits on six-subsets, of sizes `22`, `110`,
and `792`.  The full setwise stabilizers of the first two have order `7920`,
whereas the last has order `95040` (the `M₁₂` extension).  Thus the 22-block
orbit used below is the narrowest single-orbit exact relation found by the
audit.  In the orbit-rigidity record, only the orbit size and the concrete
incidence-frame certificate cross that external boundary.  Invariance,
nonemptiness, movement, frame rigidity, the local automorphism bound, and its
reduction to the global reverse stabilizer inclusion are proved here.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
open PermGroupBoolean.Q2nono

noncomputable section

set_option maxRecDepth 10000

/-- ATLAS standard generator `a=(1,6)(2,9)(5,7)(8,10)` in zero-based
coordinates. -/
def M11Degree12_gen_a : Equiv.Perm (Fin 12) :=
  Equiv.swap (0 : Fin 12) 5 * Equiv.swap (1 : Fin 12) 8 *
    Equiv.swap (4 : Fin 12) 6 * Equiv.swap (7 : Fin 12) 9

/-- ATLAS standard generator
`b=(1,6,7,4)(2,8)(3,9)(5,11,12,10)` in zero-based coordinates. -/
def M11Degree12_gen_b : Equiv.Perm (Fin 12) :=
  concreteCycleOfList [(0 : Fin 12), 5, 6, 3] *
    Equiv.swap (1 : Fin 12) 7 * Equiv.swap (2 : Fin 12) 8 *
    concreteCycleOfList [(4 : Fin 12), 10, 11, 9]

/-- The literal same-ground ATLAS degree-twelve generator closure. -/
def M11Degree12Natural : Subgroup (Equiv.Perm (Fin 12)) :=
  Subgroup.closure ({M11Degree12_gen_a, M11Degree12_gen_b} :
    Set (Equiv.Perm (Fin 12)))

theorem M11Degree12_gen_a_mem : M11Degree12_gen_a ∈ M11Degree12Natural :=
  Subgroup.subset_closure (by simp)

theorem M11Degree12_gen_b_mem : M11Degree12_gen_b ∈ M11Degree12Natural :=
  Subgroup.subset_closure (by simp)

/-- Honest boundary for the ATLAS order assertion about the literal generator
closure.  This field can later be discharged from a formal ATLAS presentation;
it deliberately contains no alleged equivalence with another permutation
model. -/
structure M11Degree12ATLASOrderHypothesis where
  closure_order : Nat.card M11Degree12Natural = 7920

/-- Exact order, conditional precisely on the cited ATLAS order fact. -/
theorem M11Degree12Natural_card (h : M11Degree12ATLASOrderHypothesis) :
    Nat.card M11Degree12Natural = 7920 := h.closure_order

/-- The ambient index is `12!/7920 = 60480`. -/
theorem M11Degree12Natural_index (h : M11Degree12ATLASOrderHypothesis) :
    M11Degree12Natural.index = 60480 := by
  have hperm : Nat.card (Equiv.Perm (Fin 12)) = 479001600 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hc := M11Degree12Natural.card_mul_index
  rw [M11Degree12Natural_card h, hperm] at hc
  omega

/-- `Ω(60480)=11`; hence generic layer surgery ties the eleven nonconstant
layers exactly. -/
theorem factorMultiplicity_60480 : factorMultiplicity 60480 = 11 := by
  have hf : (60480 : Nat).factorization =
      Finsupp.single 2 6 + Finsupp.single 3 3 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (60480 : Nat) = ((2 ^ 6 * 3 ^ 3) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, hf]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

theorem M11Degree12_overgroup_rank_le_eleven
    (h : M11Degree12ATLASOrderHypothesis) :
    factorMultiplicity M11Degree12Natural.index ≤ 11 := by
  rw [M11Degree12Natural_index h, factorMultiplicity_60480]

/-- The lexicographically first block in the audited 22-element orbit, in
zero-based coordinates: `{0,1,2,4,7,9}`. -/
def M11Degree12SixSubsetSeed : BoolSeq 12 := fun i =>
  decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 4 ∨ i.1 = 7 ∨ i.1 = 9)

@[simp] theorem M11Degree12SixSubsetSeed_zero :
    M11Degree12SixSubsetSeed 0 = true := by rfl

@[simp] theorem M11Degree12SixSubsetSeed_three :
    M11Degree12SixSubsetSeed 3 = false := by rfl

/-- The orbit relation of the audited six-subset seed. -/
def M11Degree12SixSubsetOrbit : Set (BoolSeq 12) :=
  {x | ∃ g : Equiv.Perm (Fin 12), g ∈ M11Degree12Natural ∧
    x = M11Degree12SixSubsetSeed.rightAct g}

/-- The seed itself belongs to the orbit. -/
theorem M11Degree12SixSubsetOrbit_nonempty :
    M11Degree12SixSubsetOrbit.Nonempty := by
  refine ⟨M11Degree12SixSubsetSeed, 1, M11Degree12Natural.one_mem, ?_⟩
  simp

/-- Orbit algebra proves the easy stabilizer inclusion internally. -/
theorem M11Degree12Natural_le_sixSubsetOrbit_stabilizer :
    M11Degree12Natural ≤ relationStabilizer M11Degree12SixSubsetOrbit := by
  intro σ hσ x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * σ⁻¹, M11Degree12Natural.mul_mem hg
      (M11Degree12Natural.inv_mem hσ), ?_⟩
    have h := congrArg (fun y => y.rightAct σ⁻¹) hx
    simpa [← BoolSeq.rightAct_mul] using h
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * σ, M11Degree12Natural.mul_mem hg hσ, ?_⟩
    exact BoolSeq.rightAct_mul _ _ _

/-- The base ordered triple used to bound automorphisms of the 22-block
Hadamard design. -/
def M11Degree12BaseTriple : Fin 3 ↪ Fin 12 :=
  Fin.castLEEmb (by omega)

/-- Design automorphisms fixing the base ordered triple pointwise. -/
def M11Degree12SixSubsetOrbitTripleStabilizer :
    Subgroup (relationStabilizer M11Degree12SixSubsetOrbit) :=
  MulAction.stabilizer
    (relationStabilizer M11Degree12SixSubsetOrbit) M11Degree12BaseTriple

/-- The same pointwise stabilizer, flattened to a subgroup of the ambient
permutation group so that incidence reconstruction can act directly on points. -/
def M11Degree12SixSubsetOrbitFlatTripleStabilizer :
    Subgroup (Equiv.Perm (Fin 12)) :=
  relationStabilizer M11Degree12SixSubsetOrbit ⊓
    MulAction.stabilizer (Equiv.Perm (Fin 12)) M11Degree12BaseTriple

/-- Flattening does not change the pointwise triple stabilizer. -/
def M11Degree12TripleStabilizerEquiv :
    M11Degree12SixSubsetOrbitTripleStabilizer ≃
      M11Degree12SixSubsetOrbitFlatTripleStabilizer where
  toFun σ := ⟨σ.1.1, σ.1.2, σ.2⟩
  invFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The remaining concrete incidence certificate.  It records the two
incidence matchings and their singleton-intersection reconstruction, not a
group-cardinality or stabilizer conclusion. -/
structure M11Degree12HadamardIncidenceFrameHypothesis where
  frame : HadamardFrame M11Degree12SixSubsetOrbitFlatTripleStabilizer
  opposite_card : frame.opposite.card = 3

/-- Structural Hadamard-frame reconstruction proves the requested local
automorphism bound. -/
theorem M11Degree12HadamardDesignTripleStabilizerBound
    (hframe : M11Degree12HadamardIncidenceFrameHypothesis) :
    Nat.card M11Degree12SixSubsetOrbitTripleStabilizer ≤ 6 := by
  rw [Nat.card_congr M11Degree12TripleStabilizerEquiv]
  exact hframe.frame.card_le_six hframe.opposite_card

/-- The remaining local design boundary.  The orbit cardinal pins down the
audited 22-block relation.  The second field supplies its incidence frame;
the six-element automorphism bound is now a theorem. -/
structure M11Degree12SixSubsetOrbitRigidityHypothesis where
  orbit_card : M11Degree12SixSubsetOrbit.ncard = 22
  incidence_frame : M11Degree12HadamardIncidenceFrameHypothesis

/-- Every row of the audited 22-block orbit has an internal mover.  Given
`x = seed • g`, choose a distinct orbit row `y = seed • h`; then `g⁻¹h`
moves `x` to `y`. -/
theorem M11Degree12SixSubsetOrbit_moving :
    M11Degree12SixSubsetOrbitRigidityHypothesis →
    ∀ x ∈ M11Degree12SixSubsetOrbit, ∃ σ : Equiv.Perm (Fin 12),
      σ ∈ M11Degree12Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro hrel x hx
  obtain ⟨y, hy, hyx⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({x} : Set (BoolSeq 12)))
    (t := M11Degree12SixSubsetOrbit) (by
      rw [Set.ncard_singleton, hrel.orbit_card]
      norm_num)
  have hyne : y ≠ x := by simpa using hyx
  obtain ⟨g, hg, hxg⟩ := hx
  obtain ⟨h, hh, hyh⟩ := hy
  let σ := g⁻¹ * h
  have hσ : σ ∈ M11Degree12Natural :=
    M11Degree12Natural.mul_mem (M11Degree12Natural.inv_mem hg) hh
  have hmove : x.rightAct σ = y := by
    rw [hxg, hyh, BoolSeq.rightAct_mul]
    simp [← BoolSeq.rightAct_mul]
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro hσone
    apply hyne
    rw [← hmove, hσone]
    simp
  · intro hfixed
    apply hyne
    rw [← hmove, hfixed]

/-- There are `12*11*10` ordered triples of distinct design points. -/
theorem M11Degree12_orderedTriple_card :
    Nat.card (Fin 3 ↪ Fin 12) = 1320 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial]

/-- Orbit--stabilizer upgrades the local six-element reconstruction bound to
the sharp global bound `|Aut(D)| ≤ 12*11*10*6 = 7920`. -/
theorem M11Degree12SixSubsetOrbit_stabilizer_card_le
    (hrel : M11Degree12SixSubsetOrbitRigidityHypothesis) :
    Nat.card (relationStabilizer M11Degree12SixSubsetOrbit) ≤ 7920 := by
  let K := M11Degree12SixSubsetOrbitTripleStabilizer
  have hindex : K.index ≤ 1320 := by
    calc
      K.index =
          (MulAction.orbit
            (relationStabilizer M11Degree12SixSubsetOrbit)
            M11Degree12BaseTriple).ncard :=
        MulAction.index_stabilizer
          (relationStabilizer M11Degree12SixSubsetOrbit)
          M11Degree12BaseTriple
      _ ≤ Nat.card (Fin 3 ↪ Fin 12) := Set.ncard_le_card _
      _ = 1320 := M11Degree12_orderedTriple_card
  calc
    Nat.card (relationStabilizer M11Degree12SixSubsetOrbit) =
        K.index * Nat.card K := K.index_mul_card.symm
    _ ≤ 1320 * 6 :=
      Nat.mul_le_mul hindex
        (M11Degree12HadamardDesignTripleStabilizerBound hrel.incidence_frame)
    _ = 7920 := by norm_num

/-- The ATLAS group order and the local design reconstruction bound prove the
former reverse stabilizer inclusion, rather than assuming it wholesale. -/
theorem M11Degree12SixSubsetOrbit_stabilizer_le
    (horder : M11Degree12ATLASOrderHypothesis)
    (hrel : M11Degree12SixSubsetOrbitRigidityHypothesis) :
    relationStabilizer M11Degree12SixSubsetOrbit ≤ M11Degree12Natural := by
  have heq :
      M11Degree12Natural =
        relationStabilizer M11Degree12SixSubsetOrbit := by
    apply Subgroup.eq_of_le_of_card_ge
      M11Degree12Natural_le_sixSubsetOrbit_stabilizer
    rw [M11Degree12Natural_card horder]
    exact M11Degree12SixSubsetOrbit_stabilizer_card_le hrel
  rw [← heq]

/-- The proved reverse inclusion plus internal invariance gives exactness. -/
theorem M11Degree12SixSubsetOrbit_exact_stabilizer
    (horder : M11Degree12ATLASOrderHypothesis)
    (hrel : M11Degree12SixSubsetOrbitRigidityHypothesis) :
    relationStabilizer M11Degree12SixSubsetOrbit = M11Degree12Natural := by
  exact le_antisymm (M11Degree12SixSubsetOrbit_stabilizer_le horder hrel)
    M11Degree12Natural_le_sixSubsetOrbit_stabilizer

/-- Conditional no-no closure from the exact 22-block orbit relation. -/
theorem M11Degree12_noNoRepresentable_of_sixSubsetOrbitRigidity
    (horder : M11Degree12ATLASOrderHypothesis)
    (hrel : M11Degree12SixSubsetOrbitRigidityHypothesis) :
    NoNoRepresentable M11Degree12Natural := by
  exact noNoRepresentable_of_moving_relation M11Degree12Natural
    M11Degree12SixSubsetOrbit
    (M11Degree12SixSubsetOrbit_exact_stabilizer horder hrel)
    M11Degree12SixSubsetOrbit_nonempty (M11Degree12SixSubsetOrbit_moving hrel)

/-- Boundary terminal for the literal ATLAS action. -/
theorem M11Degree12_actual_listed_terminal
    (horder : M11Degree12ATLASOrderHypothesis)
    (hrel : M11Degree12SixSubsetOrbitRigidityHypothesis) :
    Representable M11Degree12Natural → NoNoRepresentable M11Degree12Natural := by
  intro _
  exact M11Degree12_noNoRepresentable_of_sixSubsetOrbitRigidity horder hrel

end
end BooleanQ2.DanusTransitive
