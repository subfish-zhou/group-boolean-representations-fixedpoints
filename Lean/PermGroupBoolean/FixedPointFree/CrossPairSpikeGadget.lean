/-
# Cross-complement-pair spike gadget

A global, fixed-point-free replacement for `spikePairFunction`.  Rather than
trying to store the loop/complement bit inside its source pair, the gadget uses
an invariant point outside the distinguished pair as an incoming anchor.  Its
functional graph has a distinguished 2-cycle `a ↔ aᶜ`, with every other vertex
(in particular the anchor) incident into `a`.
-/
import PermGroupBoolean.FixedPointFree.ComplementPairLoopErasureObstruction

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry

/-- The three possible endpoint colours relative to its complement pair. -/
inductive PairEndpointColor where
  | loop
  | complement
  | other
  deriving DecidableEq

/-- Colour of one endpoint of a complement pair. -/
def pairEndpointColor {n : ℕ} (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    PairEndpointColor :=
  if f x = x then .loop else if f x = x.complement then .complement else .other

/-- Quotient-level pattern, written at a lift `x`: changing lift to `xᶜ`
swaps the two entries. -/
def complementPairPattern {n : ℕ} (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    PairEndpointColor × PairEndpointColor :=
  (pairEndpointColor f x, pairEndpointColor f x.complement)

@[simp] theorem complementPairPattern_complement {n : ℕ}
    (f : BoolSeq n → BoolSeq n) (x : BoolSeq n) :
    complementPairPattern f x.complement =
      (complementPairPattern f x).swap := by
  simp [complementPairPattern]

/-- Endpoint colour is equivariant under every exact symmetry. -/
theorem pairEndpointColor_rightAct {n : ℕ} {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    pairEndpointColor f (x.rightAct σ) = pairEndpointColor f x := by
  have hf := hσ x
  have hc := BoolSeq.pairLoop_complement_rightAct x σ
  unfold pairEndpointColor
  by_cases hl : f x = x
  · have hlσ : f (x.rightAct σ) = x.rightAct σ := by rw [hf, hl]
    simp [hl, hlσ]
  · have hlσ : f (x.rightAct σ) ≠ x.rightAct σ := by
      intro h
      rw [hf] at h
      apply hl
      have hi := congrArg (fun y => y.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    by_cases hc0 : f x = x.complement
    · have hcσ : f (x.rightAct σ) = (x.rightAct σ).complement := by
        rw [hf, hc0]
        exact hc
      have hcn : x.complement ≠ x := fun h => hl (hc0.trans h)
      have hcnσ : (x.rightAct σ).complement ≠ x.rightAct σ :=
        fun h => hlσ (hcσ.trans h)
      simp [hc0, hcσ, hcn, hcnσ]
    · have hcσ : f (x.rightAct σ) ≠ (x.rightAct σ).complement := by
        intro h
        rw [hf, ← hc] at h
        apply hc0
        have hi := congrArg (fun y => y.rightAct σ⁻¹) h
        simpa [← BoolSeq.rightAct_mul] using hi
      simp [hl, hlσ, hc0, hcσ]

/-- Hence the ordered lift of the quotient colour is equivariant; together
with `complementPairPattern_complement`, this is an orientation-free colour on
complement pairs. -/
theorem complementPairPattern_rightAct {n : ℕ} {f : BoolSeq n → BoolSeq n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ Sym f) (x : BoolSeq n) :
    complementPairPattern f (x.rightAct σ) = complementPairPattern f x := by
  apply Prod.ext
  · exact pairEndpointColor_rightAct hσ x
  · rw [complementPairPattern]
    simp only
    rw [← BoolSeq.pairLoop_complement_rightAct]
    exact pairEndpointColor_rightAct hσ x.complement

/-- Global hub gadget: `a ↦ aᶜ`, and every other vertex points to `a`.
It uses no new vertices and has no loops. -/
def crossPairSpike (a : BoolSeq n) : BoolSeq n → BoolSeq n :=
  fun x => if x = a then a.complement else a

/-- The global hub gadget is fixed-point-free. -/
theorem crossPairSpike_fixedPointFree {n : ℕ} [NeZero n] (a : BoolSeq n) :
    FixedPointFree (crossPairSpike a) := by
  intro x
  by_cases hx : x = a
  · subst x
    simp [crossPairSpike, BoolSeq.complement_ne_self]
  · simp [crossPairSpike, hx, Ne.symm hx]

/-- Structural exactness lemma.  The anchor is required to be globally
coordinate-invariant and distinct from the hub.  Evaluating equivariance at
that one incoming edge recovers the hub, so no finite enumeration is needed. -/
theorem Sym_crossPairSpike_of_anchor {n : ℕ} [NeZero n]
    (a r : BoolSeq n) (hr : ∀ σ : Equiv.Perm (Fin n), r.rightAct σ = r)
    (hra : r ≠ a) :
    Sym (crossPairSpike a) = MulAction.stabilizer (Equiv.Perm (Fin n)) a := by
  ext σ
  rw [BoolSeq.mem_stabilizer_iff_rightAct]
  constructor
  · intro hσ
    have he := hσ r
    rw [hr σ] at he
    simp [crossPairSpike, hra] at he
    exact he.symm
  · intro ha x
    have hca : a.complement.rightAct σ = a.complement := by
      rw [BoolSeq.pairLoop_complement_rightAct, ha]
    by_cases hx : x = a
    · subst x
      simp [crossPairSpike, ha, hca]
    · have hxσ : x.rightAct σ ≠ a := by
        intro h
        apply hx
        have hi := congrArg (fun y => y.rightAct σ⁻¹) h
        have hainv : a.rightAct σ⁻¹ = a := by
          calc
            a.rightAct σ⁻¹ = (a.rightAct σ).rightAct σ⁻¹ := by rw [ha]
            _ = a := by simp [← BoolSeq.rightAct_mul]
        simpa [← BoolSeq.rightAct_mul, hainv] using hi
      simp [crossPairSpike, hx, hxσ, ha]

@[simp] theorem BoolSeq.zero_rightAct {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero := by
  rfl

@[simp] theorem BoolSeq.one_rightAct {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (BoolSeq.one : BoolSeq n).rightAct σ = BoolSeq.one := by
  rfl

/-- Every point stabilizer has an exact fixed-point-free representative.  If
`a ≠ 0`, zero is the cross-pair anchor; for `a = 0`, one is the anchor. -/
theorem Sym_crossPairSpike {n : ℕ} [NeZero n] (a : BoolSeq n) :
    Sym (crossPairSpike a) = MulAction.stabilizer (Equiv.Perm (Fin n)) a := by
  by_cases ha : a = BoolSeq.zero
  · apply Sym_crossPairSpike_of_anchor a BoolSeq.one
    · exact BoolSeq.one_rightAct
    · subst a
      intro h
      have hn : n ≠ 0 := NeZero.ne n
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hi := congrFun h i
      simp [BoolSeq.one, BoolSeq.zero] at hi
  · exact Sym_crossPairSpike_of_anchor a BoolSeq.zero BoolSeq.zero_rightAct
      (fun h => ha h.symm)

/-- Uniform exact fixed-point-free representation of every Boolean point
stabilizer. -/
theorem stabilizer_fixedPointFreeRepresentable_by_crossPairSpike
    {n : ℕ} [NeZero n] (a : BoolSeq n) :
    FixedPointFreeRepresentable
      (MulAction.stabilizer (Equiv.Perm (Fin n)) a) :=
  ⟨crossPairSpike a, Sym_crossPairSpike a, crossPairSpike_fixedPointFree a⟩

/-- In `B³` the invariant zero anchor really lies outside the distinguished
complement pair, so its edge `0 → a` is genuinely cross-pair. -/
theorem fin3_zero_anchor_outside_spike_pair :
    let a := (indicator (0 : Fin 3) : BoolSeq 3)
    (BoolSeq.zero : BoolSeq 3) ≠ a ∧
      (BoolSeq.zero : BoolSeq 3) ≠ PermGroupBoolean.BoolSeq.complement a := by
  dsimp
  constructor
  · intro h
    have hi := congrFun h (0 : Fin 3)
    simp [BoolSeq.zero, indicator] at hi
  · intro h
    have hi := congrFun h (1 : Fin 3)
    simp [BoolSeq.zero, BoolSeq.complement, indicator] at hi

/-- The requested `B³` spike instance.  Its graph is proved exact by the
invariant-zero incoming edge, not by enumeration. -/
theorem fin3_spike_stabilizer_crossPair_closed :
    let a := (indicator (0 : Fin 3) : BoolSeq 3)
    FixedPointFree (crossPairSpike a) ∧
      Sym (crossPairSpike a) =
        MulAction.stabilizer (Equiv.Perm (Fin 3)) a := by
  dsimp
  exact ⟨crossPairSpike_fixedPointFree _, Sym_crossPairSpike _⟩

/-- In particular, the exact group represented by the original loop spike is
represented by the global fixed-point-free cross-pair gadget. -/
theorem spikePairFunction_exact_to_fixedPointFree {n : ℕ} [NeZero n]
    (a : BoolSeq n) :
    ∃ h : BoolSeq n → BoolSeq n,
      FixedPointFree h ∧ Sym h = Sym (spikePairFunction a) := by
  refine ⟨crossPairSpike a, crossPairSpike_fixedPointFree a, ?_⟩
  rw [Sym_crossPairSpike, Sym_spikePairFunction]

end PermGroupBoolean.FixedPointFree
