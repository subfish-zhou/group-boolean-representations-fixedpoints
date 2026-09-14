import PermGroupBoolean.Core
import Mathlib.Data.Fintype.Prod
import Lean.Elab.Tactic.Omega

/-!
Nine actual nonzero output pairs above an arbitrary proper Boolean root.
Only the local capacity statement is proved; no global orbit recoding is asserted.
-/

namespace PermGroupBoolean.NinePalette

abbrev Slot := Fin 3 × Fin 3

def code (i : Fin 3) : Bool × Bool :=
  if i = 0 then (false, false)
  else if i = 1 then (false, true)
  else (true, false)

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have := i.isLt
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem code_ne_top (i : Fin 3) : code i ≠ (true, true) := by
  rcases three_cases i with rfl | rfl | rfl <;> simp [code]

theorem code_injective : Function.Injective code := by
  intro i j h
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> simp_all [code]

section Region

variable {α : Type*}

/-- A region is split exactly when both Boolean values occur in it. -/
def Split (R : α → Prop) (b : α → Bool) : Prop :=
  (∃ x, R x ∧ b x = true) ∧ (∃ x, R x ∧ b x = false)

theorem eq_on_unsplit {R : α → Prop} {b : α → Bool}
    (h : ¬ Split R b) {x y : α} (hx : R x) (hy : R y) :
    b x = b y := by
  cases hbx : b x <;> cases hby : b y
  · rfl
  · exact False.elim (h ⟨⟨y, hy, hby⟩, ⟨x, hx, hbx⟩⟩)
  · exact False.elim (h ⟨⟨x, hx, hbx⟩, ⟨y, hy, hby⟩⟩)
  · rfl

noncomputable def regionColor (R : α → Prop) (b : α → Bool)
    (i : Fin 3) (x : α) : Bool × Bool := by
  classical
  exact if Split R b ∧ b x = true then (true, true) else code i

theorem regionColor_eq_top_iff (R : α → Prop) (b : α → Bool)
    (i : Fin 3) (x : α) :
    regionColor R b i x = (true, true) ↔ Split R b ∧ b x = true := by
  classical
  simp only [regionColor]
  split_ifs with h
  · simp [h]
  · simp [h, code_ne_top]

theorem regionColor_eq_code_of_ne_top {R : α → Prop} {b : α → Bool}
    {i : Fin 3} {x : α} (h : regionColor R b i x ≠ (true, true)) :
    regionColor R b i x = code i := by
  classical
  unfold regionColor at *
  split_ifs at * <;> simp_all

theorem regionColor_congr_bit {R : α → Prop} {b : α → Bool}
    (i : Fin 3) {x y : α} (h : b x = b y) :
    regionColor R b i x = regionColor R b i y := by
  classical
  simp only [regionColor, h]

theorem regionColor_recovers_bit {R : α → Prop} {b : α → Bool}
    (i : Fin 3) {x y : α} (hx : R x) (hy : R y)
    (h : regionColor R b i x = regionColor R b i y) :
    b x = b y := by
  by_cases hs : Split R b
  · have ht : b x = true ↔ b y = true := by
      simpa only [regionColor_eq_top_iff, hs, true_and] using
        (show regionColor R b i x = (true, true) ↔
          regionColor R b i y = (true, true) from by rw [h])
    cases hbx : b x <;> cases hby : b y <;> simp_all
  · exact eq_on_unsplit hs hx hy

/-- Every nonempty region has a point carrying its non-11 code, in every slot. -/
theorem exists_region_code {R : α → Prop} {b : α → Bool}
    (hne : ∃ x, R x) :
    ∃ x, R x ∧ ∀ i, regionColor R b i x = code i := by
  classical
  by_cases hs : Split R b
  · obtain ⟨x, hx, hb⟩ := hs.2
    exact ⟨x, hx, fun i => by simp [regionColor, hb]⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun i => by simp [regionColor, hs]⟩

theorem region_index_eq {R : α → Prop} {b : α → Bool}
    {i j : Fin 3} {x y : α}
    (hy : regionColor R b j y = code j)
    (h : regionColor R b i x = regionColor R b j y) : i = j := by
  have hn : regionColor R b i x ≠ (true, true) := by
    rw [h, hy]
    exact code_ne_top j
  exact code_injective ((regionColor_eq_code_of_ne_top hn).symm.trans (h.trans hy))

end Region

variable {n : ℕ}

theorem region_nonempty (A : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (r : Bool) : ∃ x, A x = r := by
  classical
  by_contra h
  have hall : ∀ x, A x ≠ r := by simpa only [not_exists] using h
  cases r
  · apply h1
    funext x
    have hx := hall x
    cases he : A x <;> simp_all [BoolSeq.one]
  · apply h0
    funext x
    have hx := hall x
    cases he : A x <;> simp_all [BoolSeq.zero]

def mode (A : BoolSeq n) (i : Fin 3) : BoolSeq n :=
  if i = 0 then A else if i = 1 then A.complement else BoolSeq.one

theorem mode_nonzero (A : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (i : Fin 3) : mode A i ≠ BoolSeq.zero := by
  obtain ⟨x, hx⟩ := region_nonempty A h0 h1 true
  obtain ⟨y, hy⟩ := region_nonempty A h0 h1 false
  rcases three_cases i with rfl | rfl | rfl
  · simpa [mode] using h0
  · intro h
    have := congrFun h y
    simp [mode, BoolSeq.complement, BoolSeq.zero, hy] at this
  · intro h
    have := congrFun h x
    simp [mode, BoolSeq.one, BoolSeq.zero] at this

theorem mode_fixed (A : BoolSeq n) (i : Fin 3) (σ : Equiv.Perm (Fin n))
    (hA : A.rightAct σ = A) : (mode A i).rightAct σ = mode A i := by
  rcases three_cases i with rfl | rfl | rfl
  · simpa [mode] using hA
  · funext x
    simpa [mode, BoolSeq.rightAct, BoolSeq.complement] using
      congrArg Bool.not (congrFun hA x)
  · rfl

theorem mode_injective (A : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) : Function.Injective (mode A) := by
  obtain ⟨x, hx⟩ := region_nonempty A h0 h1 true
  obtain ⟨y, hy⟩ := region_nonempty A h0 h1 false
  intro i j h
  have hxy := And.intro (congrFun h x) (congrFun h y)
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> try rfl
  all_goals simp [mode, BoolSeq.complement, BoolSeq.one, hx, hy] at hxy

def Unsplit (A b : BoolSeq n) : Prop :=
  ¬ Split (fun x => A x = true) b ∧ ¬ Split (fun x => A x = false) b

theorem unsplit_fixed {A b : BoolSeq n} (h : Unsplit A b)
    (σ : Equiv.Perm (Fin n)) (hA : A.rightAct σ = A) : b.rightAct σ = b := by
  funext x
  have hx : A (σ x) = A x := congrFun hA x
  cases he : A x
  · exact eq_on_unsplit h.2 (hx.trans he) he
  · exact eq_on_unsplit h.1 (hx.trans he) he

noncomputable def splitColor (A b : BoolSeq n) (s : Slot) (x : Fin n) :
    Bool × Bool :=
  regionColor (fun y => A y = A x) b (if A x = true then s.1 else s.2) x

noncomputable def splitPair (A b : BoolSeq n) (s : Slot) :
    BoolSeq n × BoolSeq n :=
  (fun x => (splitColor A b s x).1, fun x => (splitColor A b s x).2)

theorem splitColor_at {A b : BoolSeq n} (s : Slot) {x : Fin n} {r : Bool}
    (hx : A x = r) :
    splitColor A b s x =
      regionColor (fun y => A y = r) b (if r = true then s.1 else s.2) x := by
  simp only [splitColor, hx]

theorem splitPair_transport_iff (A b : BoolSeq n) (s t : Slot)
    (σ : Equiv.Perm (Fin n)) :
    ((splitPair A b s).1.rightAct σ = (splitPair A b t).1 ∧
      (splitPair A b s).2.rightAct σ = (splitPair A b t).2) ↔
      ∀ x, splitColor A b s (σ x) = splitColor A b t x := by
  constructor
  · intro h x
    exact Prod.ext (congrFun h.1 x) (congrFun h.2 x)
  · intro h
    exact ⟨funext (fun x => congrArg Prod.fst (h x)),
      funext (fun x => congrArg Prod.snd (h x))⟩

theorem splitPair_nonzero (A b : BoolSeq n) (hs : ¬ Unsplit A b) (s : Slot) :
    (splitPair A b s).1 ≠ BoolSeq.zero ∧
      (splitPair A b s).2 ≠ BoolSeq.zero := by
  classical
  have hex : ∃ r, Split (fun x => A x = r) b := by
    by_contra h
    apply hs
    exact ⟨fun ht => h ⟨true, ht⟩, fun hf => h ⟨false, hf⟩⟩
  obtain ⟨r, hr⟩ := hex
  obtain ⟨x, hx, hb⟩ := hr.1
  have hc : splitColor A b s x = (true, true) := by
    rw [splitColor_at s hx, regionColor_eq_top_iff]
    exact ⟨hr, hb⟩
  constructor
  · intro h
    have hh := congrArg Prod.fst hc
    have hz := congrFun h x
    change (splitColor A b s x).1 = false at hz
    simp [hz] at hh
  · intro h
    have hh := congrArg Prod.snd hc
    have hz := congrFun h x
    change (splitColor A b s x).2 = false at hz
    simp [hz] at hh

theorem splitPair_stabilizer (A b : BoolSeq n) (s : Slot)
    (σ : Equiv.Perm (Fin n)) (hA : A.rightAct σ = A) :
    ((splitPair A b s).1.rightAct σ = (splitPair A b s).1 ∧
      (splitPair A b s).2.rightAct σ = (splitPair A b s).2) ↔
      b.rightAct σ = b := by
  rw [splitPair_transport_iff]
  constructor
  · intro h
    funext x
    have hx : A (σ x) = A x := congrFun hA x
    have hc := h x
    rw [splitColor_at s hx, splitColor_at s (rfl : A x = A x)] at hc
    exact regionColor_recovers_bit (R := fun y => A y = A x) (b := b) _ hx rfl hc
  · intro hb x
    have hx : A (σ x) = A x := congrFun hA x
    rw [splitColor_at s hx, splitColor_at s (rfl : A x = A x)]
    exact regionColor_congr_bit _ (congrFun hb x)

theorem splitPair_separates (A b : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (s t : Slot) (σ : Equiv.Perm (Fin n))
    (hA : A.rightAct σ = A)
    (hp : (splitPair A b s).1.rightAct σ = (splitPair A b t).1)
    (hq : (splitPair A b s).2.rightAct σ = (splitPair A b t).2) : s = t := by
  have hc := (splitPair_transport_iff A b s t σ).mp ⟨hp, hq⟩
  have hi : ∀ r : Bool,
      (if r = true then s.1 else s.2) = (if r = true then t.1 else t.2) := by
    intro r
    obtain ⟨x, hx, hcode⟩ :=
      exists_region_code (b := b) (region_nonempty A h0 h1 r)
    have hσx : A (σ x) = r := (congrFun hA x).trans hx
    have hh := hc x
    rw [splitColor_at s hσx, splitColor_at t hx] at hh
    exact region_index_eq (hcode _) hh
  exact Prod.ext (by simpa using hi true) (by simpa using hi false)

/-- Explicit actual-row encoder, with a separate natural-mode unsplit branch. -/
noncomputable def enc (A b : BoolSeq n) (s : Slot) : BoolSeq n × BoolSeq n := by
  classical
  exact if Unsplit A b then (mode A s.1, mode A s.2) else splitPair A b s

theorem enc_nonzero (A b : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (s : Slot) :
    (enc A b s).1 ≠ BoolSeq.zero ∧ (enc A b s).2 ≠ BoolSeq.zero := by
  classical
  by_cases hs : Unsplit A b
  · simpa only [enc, if_pos hs] using
      And.intro (mode_nonzero A h0 h1 s.1) (mode_nonzero A h0 h1 s.2)
  · simpa only [enc, if_neg hs] using splitPair_nonzero A b hs s

theorem enc_stabilizer (A b : BoolSeq n) (s : Slot)
    (σ : Equiv.Perm (Fin n)) (hA : A.rightAct σ = A) :
    ((enc A b s).1.rightAct σ = (enc A b s).1 ∧
      (enc A b s).2.rightAct σ = (enc A b s).2) ↔ b.rightAct σ = b := by
  classical
  by_cases hs : Unsplit A b
  · simp only [enc, if_pos hs]
    exact ⟨fun _ => unsplit_fixed hs σ hA,
      fun _ => ⟨mode_fixed A s.1 σ hA, mode_fixed A s.2 σ hA⟩⟩
  · simpa only [enc, if_neg hs] using splitPair_stabilizer A b s σ hA

/-- Literal equality of the membership conditions for the two rooted stabilizers. -/
theorem enc_rooted_stabilizer (A b : BoolSeq n) (s : Slot)
    (σ : Equiv.Perm (Fin n)) :
    (A.rightAct σ = A ∧ (enc A b s).1.rightAct σ = (enc A b s).1 ∧
      (enc A b s).2.rightAct σ = (enc A b s).2) ↔
    (A.rightAct σ = A ∧ (BoolSeq.zero : BoolSeq n).rightAct σ = BoolSeq.zero ∧
      b.rightAct σ = b) := by
  constructor
  · rintro ⟨hA, hpq⟩
    exact ⟨hA, rfl, (enc_stabilizer A b s σ hA).mp hpq⟩
  · rintro ⟨hA, _, hb⟩
    exact ⟨hA, (enc_stabilizer A b s σ hA).mpr hb⟩

theorem enc_separates (A b : BoolSeq n) (h0 : A ≠ BoolSeq.zero)
    (h1 : A ≠ BoolSeq.one) (s t : Slot) (σ : Equiv.Perm (Fin n))
    (hA : A.rightAct σ = A)
    (hp : (enc A b s).1.rightAct σ = (enc A b t).1)
    (hq : (enc A b s).2.rightAct σ = (enc A b t).2) : s = t := by
  classical
  by_cases hs : Unsplit A b
  · simp only [enc, if_pos hs] at hp hq
    rw [mode_fixed A s.1 σ hA] at hp
    rw [mode_fixed A s.2 σ hA] at hq
    exact Prod.ext (mode_injective A h0 h1 hp) (mode_injective A h0 h1 hq)
  · simp only [enc, if_neg hs] at hp hq
    exact splitPair_separates A b h0 h1 s t σ hA hp hq

/-- Nine pairwise orbit-separated nonzero pairs with the exact original rooted stabilizer. -/
theorem exists_nine_nonzero_pairs (A b : BoolSeq n)
    (h0 : A ≠ BoolSeq.zero) (h1 : A ≠ BoolSeq.one) :
    ∃ e : (Fin 3 × Fin 3) → (BoolSeq n × BoolSeq n),
      (∀ s, (e s).1 ≠ BoolSeq.zero ∧ (e s).2 ≠ BoolSeq.zero) ∧
      (∀ s σ, A.rightAct σ = A →
        (((e s).1.rightAct σ = (e s).1 ∧ (e s).2.rightAct σ = (e s).2) ↔
          b.rightAct σ = b)) ∧
      (∀ s t σ, A.rightAct σ = A →
        (e s).1.rightAct σ = (e t).1 →
        (e s).2.rightAct σ = (e t).2 → s = t) := by
  exact ⟨enc A b, enc_nonzero A b h0 h1, enc_stabilizer A b,
    enc_separates A b h0 h1⟩

theorem slot_card : Fintype.card (Fin 3 × Fin 3) = 9 := by
  simp only [Fintype.card_prod, Fintype.card_fin]

#check @enc
#check @enc_nonzero
#check @enc_stabilizer
#check @enc_rooted_stabilizer
#check @enc_separates
#check @exists_nine_nonzero_pairs
#check slot_card

#print axioms code_ne_top
#print axioms code_injective
#print axioms eq_on_unsplit
#print axioms regionColor_eq_top_iff
#print axioms regionColor_eq_code_of_ne_top
#print axioms regionColor_congr_bit
#print axioms regionColor_recovers_bit
#print axioms exists_region_code
#print axioms region_index_eq
#print axioms region_nonempty
#print axioms mode_nonzero
#print axioms mode_fixed
#print axioms mode_injective
#print axioms unsplit_fixed
#print axioms splitColor_at
#print axioms splitPair_transport_iff
#print axioms splitPair_nonzero
#print axioms splitPair_stabilizer
#print axioms splitPair_separates
#print axioms enc
#print axioms enc_nonzero
#print axioms enc_stabilizer
#print axioms enc_rooted_stabilizer
#print axioms enc_separates
#print axioms exists_nine_nonzero_pairs
#print axioms slot_card

end PermGroupBoolean.NinePalette
