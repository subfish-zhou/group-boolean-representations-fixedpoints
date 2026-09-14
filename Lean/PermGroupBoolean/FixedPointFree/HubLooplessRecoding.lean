/-
# Hub-assisted loopless recoding

The globally fixed vertices `0` and `1` give two unambiguous colours.  This
construction removes arbitrary loops, swaps the two hub colours, and leaves all
other edges unchanged.  Its decoder is equivariant for coordinate
permutations.  The only excluded local colour is an original complement edge:
that colour is used to record an erased loop.
-/
import PermGroupBoolean.FixedPointFree.CrossPairSpikeGadget

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry

private theorem zero_ne_one {n : ℕ} [NeZero n] :
    (BoolSeq.zero : BoolSeq n) ≠ BoolSeq.one := by
  intro h
  have hn : n ≠ 0 := NeZero.ne n
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hi := congrFun h i
  simp [BoolSeq.zero, BoolSeq.one] at hi

/-- Replace loops by complement edges and interchange the two global hub
colours.  The hub sources themselves are put in the fixed `0 ↔ 1` 2-cycle. -/
def hubLooplessRecoding {n : ℕ} (f : BoolSeq n → BoolSeq n) :
    BoolSeq n → BoolSeq n := fun x =>
  if x = BoolSeq.zero then BoolSeq.one
  else if x = BoolSeq.one then BoolSeq.zero
  else if f x = x then x.complement
  else if f x = BoolSeq.zero then BoolSeq.one
  else if f x = BoolSeq.one then BoolSeq.zero
  else f x

/-- The recoding has no fixed point.  Notice that this part needs no hypothesis
on `f`: the three changed colours and every unchanged non-loop edge are all
loopless. -/
theorem hubLooplessRecoding_fixedPointFree {n : ℕ} [NeZero n]
    (f : BoolSeq n → BoolSeq n) :
    FixedPointFree (hubLooplessRecoding f) := by
  intro x hx
  by_cases hx0 : x = BoolSeq.zero
  · subst x
    rw [hubLooplessRecoding, if_pos rfl] at hx
    exact zero_ne_one hx.symm
  by_cases hx1 : x = BoolSeq.one
  · subst x
    rw [hubLooplessRecoding, if_neg hx0, if_pos rfl] at hx
    exact zero_ne_one hx
  by_cases hloop : f x = x
  · rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_pos hloop] at hx
    exact BoolSeq.complement_ne_self x hx
  by_cases hf0 : f x = BoolSeq.zero
  · rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
      if_pos hf0] at hx
    exact hx1 hx.symm
  by_cases hf1 : f x = BoolSeq.one
  · rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
      if_neg hf0, if_pos hf1] at hx
    exact hx0 hx.symm
  rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
    if_neg hf0, if_neg hf1] at hx
  exact hloop hx

/-- Decoder for non-hub sources.  Complement means "the old edge was a loop";
the two hubs decode with opposite colours; every other target is literal. -/
def hubLooplessDecode {n : ℕ} (x y : BoolSeq n) : BoolSeq n :=
  if y = x.complement then x
  else if y = BoolSeq.one then BoolSeq.zero
  else if y = BoolSeq.zero then BoolSeq.one
  else y

/-- Coordinate permutations commute with the decoder. -/
theorem hubLooplessDecode_rightAct {n : ℕ} (x y : BoolSeq n)
    (σ : Equiv.Perm (Fin n)) :
    hubLooplessDecode (x.rightAct σ) (y.rightAct σ) =
      (hubLooplessDecode x y).rightAct σ := by
  have hinj : Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
    intro a b h
    have hi := congrArg (fun z => z.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using hi
  have ec : y.rightAct σ = (x.rightAct σ).complement ↔ y = x.complement := by
    constructor
    · intro h
      apply hinj
      simpa using h
    · rintro rfl
      exact BoolSeq.pairLoop_complement_rightAct x σ
  have e1 : y.rightAct σ = BoolSeq.one ↔ y = BoolSeq.one := by
    constructor
    · intro h; apply hinj; simpa using h
    · rintro rfl; simp
  have e0 : y.rightAct σ = BoolSeq.zero ↔ y = BoolSeq.zero := by
    constructor
    · intro h; apply hinj; simpa using h
    · rintro rfl; simp
  simp only [hubLooplessDecode, ec, e1, e0]
  split_ifs <;> simp

/-- Away from the two hub sources, decoding recovers `f`, provided complement
was not already used as an edge colour. -/
theorem hubLooplessDecode_recoding {n : ℕ} [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hcomp : ∀ x, f x ≠ x.complement)
    {x : BoolSeq n} (hx0 : x ≠ BoolSeq.zero) (hx1 : x ≠ BoolSeq.one) :
    hubLooplessDecode x (hubLooplessRecoding f x) = f x := by
  by_cases hloop : f x = x
  · rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_pos hloop]
    simp [hubLooplessDecode]
    exact hloop.symm
  by_cases hf0 : f x = BoolSeq.zero
  · have hcx : (BoolSeq.one : BoolSeq n) ≠ x.complement := by
      intro h
      have hc := congrArg BoolSeq.complement h
      apply hx0
      simpa using hc.symm
    rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
      if_pos hf0]
    simp [hubLooplessDecode, hcx]
    exact hf0.symm
  by_cases hf1 : f x = BoolSeq.one
  · have hcx : (BoolSeq.zero : BoolSeq n) ≠ x.complement := by
      intro h
      have hc := congrArg BoolSeq.complement h
      apply hx1
      simpa using hc.symm
    rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
      if_neg hf0, if_pos hf1]
    simp [hubLooplessDecode, hcx, zero_ne_one]
    exact hf1.symm
  rw [hubLooplessRecoding, if_neg hx0, if_neg hx1, if_neg hloop,
    if_neg hf0, if_neg hf1]
  simp [hubLooplessDecode, hcomp x, hf0, hf1]

/-- On the complement-edge-free class, with hub values themselves hub-valued,
the loopless recoding has exactly the same coordinate symmetries as `f`.
There are no injectivity or collision-freeness assumptions. -/
theorem Sym_hubLooplessRecoding {n : ℕ} [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hhubs : f BoolSeq.zero = BoolSeq.zero ∨ f BoolSeq.zero = BoolSeq.one)
    (hhubs' : f BoolSeq.one = BoolSeq.zero ∨ f BoolSeq.one = BoolSeq.one)
    (hcomp : ∀ x, f x ≠ x.complement) :
    Sym (hubLooplessRecoding f) = Sym f := by
  ext σ
  constructor
  · intro hσ x
    by_cases hx0 : x = BoolSeq.zero
    · subst x
      rcases hhubs with h | h <;> simp [h]
    by_cases hx1 : x = BoolSeq.one
    · subst x
      rcases hhubs' with h | h <;> simp [h]
    have hx0σ : x.rightAct σ ≠ BoolSeq.zero := by
      intro h
      apply hx0
      have hi := congrArg (fun z => z.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    have hx1σ : x.rightAct σ ≠ BoolSeq.one := by
      intro h
      apply hx1
      have hi := congrArg (fun z => z.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    calc
      f (x.rightAct σ) = hubLooplessDecode (x.rightAct σ)
          (hubLooplessRecoding f (x.rightAct σ)) :=
        (hubLooplessDecode_recoding f hcomp hx0σ hx1σ).symm
      _ = hubLooplessDecode (x.rightAct σ)
          ((hubLooplessRecoding f x).rightAct σ) := by rw [hσ x]
      _ = (hubLooplessDecode x (hubLooplessRecoding f x)).rightAct σ :=
        hubLooplessDecode_rightAct _ _ _
      _ = (f x).rightAct σ := by rw [hubLooplessDecode_recoding f hcomp hx0 hx1]
  · intro hσ x
    unfold hubLooplessRecoding
    by_cases hx0 : x = BoolSeq.zero
    · subst x
      simp
    by_cases hx1 : x = BoolSeq.one
    · subst x
      simp [Ne.symm zero_ne_one]
    have hx0σ : x.rightAct σ ≠ BoolSeq.zero := by
      intro h
      apply hx0
      have hi := congrArg (fun z => z.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    have hx1σ : x.rightAct σ ≠ BoolSeq.one := by
      intro h
      apply hx1
      have hi := congrArg (fun z => z.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    rw [if_neg hx0σ, if_neg hx1σ, if_neg hx0, if_neg hx1, hσ x]
    have hinj : Function.Injective (fun z : BoolSeq n => z.rightAct σ) := by
      intro a b h
      have hi := congrArg (fun z => z.rightAct σ⁻¹) h
      simpa [← BoolSeq.rightAct_mul] using hi
    have es : (f x).rightAct σ = x.rightAct σ ↔ f x = x := hinj.eq_iff
    have e0 : (f x).rightAct σ = BoolSeq.zero ↔ f x = BoolSeq.zero := by
      rw [← BoolSeq.zero_rightAct σ]
      exact hinj.eq_iff
    have e1 : (f x).rightAct σ = BoolSeq.one ↔ f x = BoolSeq.one := by
      rw [← BoolSeq.one_rightAct σ]
      exact hinj.eq_iff
    simp only [es, e0, e1]
    split_ifs <;> simp [BoolSeq.pairLoop_complement_rightAct]

/-- Exact fixed-point-free representative obtained uniformly from every exact
representative in the complement-edge-free hub-valued class. -/
theorem hubLooplessRecoding_exact {n : ℕ} [NeZero n]
    (f : BoolSeq n → BoolSeq n)
    (hhubs : f BoolSeq.zero = BoolSeq.zero ∨ f BoolSeq.zero = BoolSeq.one)
    (hhubs' : f BoolSeq.one = BoolSeq.zero ∨ f BoolSeq.one = BoolSeq.one)
    (hcomp : ∀ x, f x ≠ x.complement) :
    FixedPointFree (hubLooplessRecoding f) ∧
      Sym (hubLooplessRecoding f) = Sym f :=
  ⟨hubLooplessRecoding_fixedPointFree f,
    Sym_hubLooplessRecoding f hhubs hhubs' hcomp⟩

end PermGroupBoolean.FixedPointFree
