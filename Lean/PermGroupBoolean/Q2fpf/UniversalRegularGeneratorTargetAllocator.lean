import PermGroupBoolean.Q2fpf.RegularGeneratorEdgeLaneTemplates
import Mathlib.Data.Finset.Card

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {H : Type} [Group H] [Fintype H] [DecidableEq H]
variable {n r : ℕ}

/-- The literal source attached to a generator. -/
def regularGeneratorSource (g : H) : Finset H := {1, g}

/-- The irredundancy condition used by the universal allocator. -/
def GeneratorIrredundant (gen : Fin r → H) : Prop :=
  ∀ i, gen i ∉ Subgroup.closure (Set.range fun j : {j : Fin r // j ≠ i} => gen j)

/-- The cardinality assigned to lane `i`. Involution lanes use even powers of
two (with zero at lane zero), while all other lanes use the preceding odd
cardinality. -/
def universalTargetWeight (gen : Fin r → H) (i : Fin r) : ℕ :=
  if gen i = (gen i)⁻¹ then
    if i.1 = 0 then 0 else 2 ^ (i.1 + 1)
  else
    2 ^ (i.1 + 1) - 1

/-- Canonical representative of the fixed-point-free pair
`{h, g * h}`, using the supplied finite coordinate order. -/
def involutionPairRepresentative
    (coord : H ≃ Fin n) (g h : H) : H :=
  if coord h < coord (g * h) then h else g * h

/-- A transversal for the two-element orbits of left multiplication by `g`. -/
def InvolutionPairReps (coord : H ≃ Fin n) (g : H) :=
  {h : H // coord h < coord (g * h)}

private theorem involution_sq
    {g : H} (hinv : g = g⁻¹) :
    g * g = 1 := by
  calc
    g * g = g⁻¹ * g := congrArg (fun z => z * g) hinv
    _ = 1 := inv_mul_cancel g

private theorem involution_mul_ne
    {g h : H} (hg : g ≠ 1) :
    g * h ≠ h := by
  intro heq
  apply hg
  exact mul_right_cancel (show g * h = 1 * h by simpa using heq)

theorem involutionPairRepresentative_mem
    (coord : H ≃ Fin n) {g : H}
    (hg : g ≠ 1) (hinv : g = g⁻¹) (h : H) :
    coord (involutionPairRepresentative coord g h) <
      coord (g * involutionPairRepresentative coord g h) := by
  have hsq : g * g = 1 := involution_sq hinv
  have hgg (z : H) : g * (g * z) = z := by
    rw [← mul_assoc, hsq, one_mul]
  by_cases hlt : coord h < coord (g * h)
  · simpa [involutionPairRepresentative, hlt]
  · have hne : coord (g * h) ≠ coord h := by
      exact fun heq => involution_mul_ne (h := h) hg (coord.injective heq)
    have hrev : coord (g * h) < coord h :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne
    simp only [involutionPairRepresentative, hlt, ↓reduceIte]
    simpa [hgg] using hrev

@[simp] theorem involutionPairRepresentative_mul
    (coord : H ≃ Fin n) {g : H}
    (hg : g ≠ 1) (hinv : g = g⁻¹) (h : H) :
    involutionPairRepresentative coord g (g * h) =
      involutionPairRepresentative coord g h := by
  have hsq : g * g = 1 := involution_sq hinv
  have hgg (z : H) : g * (g * z) = z := by
    rw [← mul_assoc, hsq, one_mul]
  have hne : coord (g * h) ≠ coord h := by
    exact fun heq => involution_mul_ne (h := h) hg (coord.injective heq)
  by_cases hlt : coord h < coord (g * h)
  · have hnrev : ¬coord (g * h) < coord (g * (g * h)) := by
      rw [hgg]
      exact not_lt_of_ge hlt.le
    unfold involutionPairRepresentative
    rw [if_neg hnrev, if_pos hlt, hgg]
  · have hrev : coord (g * h) < coord h :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne
    have hrev' : coord (g * h) < coord (g * (g * h)) := by simpa [hgg] using hrev
    unfold involutionPairRepresentative
    rw [if_pos hrev', if_neg hlt]

@[simp] theorem involutionPairRepresentative_rep
    (coord : H ≃ Fin n) {g : H}
    (hg : g ≠ 1) (hinv : g = g⁻¹)
    (h : InvolutionPairReps coord g) :
    involutionPairRepresentative coord g h.1 = h.1 := by
  simp [involutionPairRepresentative, h.2]

/-- The explicit pairing equivalence between the transversal times `Bool` and
the whole group. This is the orbit-pairing engine used below; no family of
subsets is enumerated. -/
def involutionPairEquiv
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹) :
    InvolutionPairReps coord g × Bool ≃ H where
  toFun p := if p.2 then p.1.1 else g * p.1.1
  invFun h :=
    if hlt : coord h < coord (g * h) then
      (⟨h, hlt⟩, true)
    else
      (⟨g * h, by
        simpa [involutionPairRepresentative, hlt] using
          involutionPairRepresentative_mem coord hg hinv h⟩, false)
  left_inv p := by
    have hsq : g * g = 1 := involution_sq hinv
    have hgg (z : H) : g * (g * z) = z := by
      rw [← mul_assoc, hsq, one_mul]
    rcases p with ⟨⟨h, hh⟩, b⟩
    cases b
    · have hnlt : ¬coord (g * h) < coord (g * (g * h)) := by
        rw [hgg]
        exact not_lt_of_ge hh.le
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dif_neg hnlt]
      simp [hgg]
    · simp [hh]
  right_inv h := by
    have hsq : g * g = 1 := involution_sq hinv
    have hgg : g * (g * h) = h := by
      rw [← mul_assoc, hsq, one_mul]
    by_cases hlt : coord h < coord (g * h)
    · simp [hlt]
    · simp [hlt, hgg]

noncomputable instance instFintypeInvolutionPairReps
    (coord : H ≃ Fin n) (g : H) :
    Fintype (InvolutionPairReps coord g) := by
  change Fintype {h : H // coord h < coord (g * h)}
  infer_instance

noncomputable instance instDecidableEqInvolutionPairReps
    (coord : H ≃ Fin n) (g : H) :
    DecidableEq (InvolutionPairReps coord g) :=
  Classical.decEq _

theorem card_involutionPairReps_mul_two
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹) :
    Fintype.card (InvolutionPairReps coord g) * 2 = Fintype.card H := by
  calc
    Fintype.card (InvolutionPairReps coord g) * 2 =
        Fintype.card (InvolutionPairReps coord g × Bool) := by simp
    _ = Fintype.card H := Fintype.card_congr (involutionPairEquiv coord g hg hinv)

/-- Union of the orbit pairs indexed by `A`, expressed as a preimage through
the explicit pairing equivalence. -/
def involutionPairTarget
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹)
    (A : Finset (InvolutionPairReps coord g)) : Finset H :=
  by
    classical
    exact Finset.univ.filter fun h =>
      ((involutionPairEquiv coord g hg hinv).symm h).1 ∈ A

@[simp] theorem mem_involutionPairTarget
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹)
    (A : Finset (InvolutionPairReps coord g)) (h : H) :
    h ∈ involutionPairTarget coord g hg hinv A ↔
      ((involutionPairEquiv coord g hg hinv).symm h).1 ∈ A := by
  simp [involutionPairTarget]

theorem involutionPairTarget_card
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹)
    (A : Finset (InvolutionPairReps coord g)) :
    (involutionPairTarget coord g hg hinv A).card = 2 * A.card := by
  let e := involutionPairEquiv coord g hg hinv
  let S : Finset (InvolutionPairReps coord g × Bool) := A ×ˢ Finset.univ
  have hcard :=
    Finset.card_equiv e (s := S)
      (t := involutionPairTarget coord g hg hinv A) (fun p => by
        simp [S, involutionPairTarget, e])
  simpa [S, Nat.mul_comm] using hcard.symm

theorem involutionPairTarget_invariant
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹)
    (A : Finset (InvolutionPairReps coord g)) (h : H) :
    g * h ∈ involutionPairTarget coord g hg hinv A ↔
      h ∈ involutionPairTarget coord g hg hinv A := by
  simp only [mem_involutionPairTarget]
  let e := involutionPairEquiv coord g hg hinv
  have hrep (z : H) :
      (e.symm z).1.1 = involutionPairRepresentative coord g z := by
    by_cases hlt : coord z < coord (g * z)
    · simp [e, involutionPairEquiv, hlt, involutionPairRepresentative]
    · simp [e, involutionPairEquiv, hlt, involutionPairRepresentative]
  have heq :
      (e.symm (g * h)).1 = (e.symm h).1 := by
    apply Subtype.ext
    rw [hrep, hrep, involutionPairRepresentative_mul coord hg hinv h]
  rw [heq]

theorem involutionPairTarget_injective
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹) :
    Function.Injective (involutionPairTarget coord g hg hinv) := by
  intro A B hAB
  ext x
  let e := involutionPairEquiv coord g hg hinv
  have hex : e.symm x.1 = (x, true) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  have hx :
      x.1 ∈ involutionPairTarget coord g hg hinv A ↔
        x.1 ∈ involutionPairTarget coord g hg hinv B := by rw [hAB]
  simpa [mem_involutionPairTarget, e, hex] using hx

theorem involutionPairTarget_singleton_source
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹) :
    involutionPairTarget coord g hg hinv
        {((involutionPairEquiv coord g hg hinv).symm 1).1} =
      regularGeneratorSource g := by
  let e := involutionPairEquiv coord g hg hinv
  let s := (e.symm 1).1
  let T := involutionPairTarget coord g hg hinv {s}
  have h1 : 1 ∈ T := by simp [T, s, e]
  have hgmem : g ∈ T := by
    have := (involutionPairTarget_invariant coord g hg hinv {s} 1).2 h1
    change g * 1 ∈ T at this
    simpa only [mul_one] using this
  have hsub : regularGeneratorSource g ⊆ T := by
    intro h hh
    simp only [regularGeneratorSource, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact h1
    · exact hgmem
  have hcardT : T.card = 2 := by
    simp [T, involutionPairTarget_card]
  have hcardSource : (regularGeneratorSource g).card = 2 := by
    simp [regularGeneratorSource, hg.symm]
  have heq : regularGeneratorSource g = T :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact heq.symm

theorem involutionPairTarget_erase_source
    (coord : H ≃ Fin n) (g : H)
    (hg : g ≠ 1) (hinv : g = g⁻¹) :
    involutionPairTarget coord g hg hinv
        (Finset.univ.erase ((involutionPairEquiv coord g hg hinv).symm 1).1) =
      Finset.univ \ regularGeneratorSource g := by
  rw [← involutionPairTarget_singleton_source coord g hg hinv]
  ext h
  simp [involutionPairTarget]

private theorem exists_avoiding_distinguished_subset
    {α : Type*} [Fintype α] [DecidableEq α]
    (s : α) (k : ℕ)
    (hcard : 2 ≤ Fintype.card α)
    (hk : k ≤ Fintype.card α)
    (hsmall : Fintype.card α = 2 → k ≠ 1) :
    ∃ A : Finset α,
      A.card = k ∧ A ≠ {s} ∧ A ≠ Finset.univ.erase s := by
  classical
  let m := Fintype.card α
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp [hk0], by simp, ?_⟩
    have hne : Finset.univ.erase s ≠ (∅ : Finset α) := by
      intro heq
      have heqCard := congrArg Finset.card heq
      simp at heqCard
      omega
    exact hne.symm
  by_cases hkm : k = m
  · refine ⟨Finset.univ, by simpa [m] using hkm.symm, ?_, ?_⟩
    · intro heq
      have := congrArg Finset.card heq
      simp [m] at this
      omega
    · intro heq
      have hs : s ∉ (Finset.univ : Finset α) := by
        rw [heq]
        simp
      simp at hs
  by_cases hk1 : k = 1
  · have hmne : m ≠ 2 := by
      intro hm
      exact hsmall (by simpa [m] using hm) (by simpa [hk1])
    have hm3 : 3 ≤ m := by omega
    have hsCard : (Finset.univ.erase s).card = m - 1 := by simp [m]
    have hnonempty : (Finset.univ.erase s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro heq
      have := congrArg Finset.card heq
      simp [hsCard] at this
      omega
    rcases hnonempty with ⟨t, ht⟩
    refine ⟨{t}, by simp [hk1], ?_, ?_⟩
    · simpa using (Finset.mem_erase.mp ht).1
    · intro heq
      have := congrArg Finset.card heq
      simp [hsCard] at this
      omega
  by_cases hkpred : k = m - 1
  · have hmne : m ≠ 2 := by
      intro hm
      have : k = 1 := by omega
      exact hk1 this
    have hm3 : 3 ≤ m := by omega
    have hnonempty : (Finset.univ.erase s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro heq
      have := congrArg Finset.card heq
      simp [m] at this
      omega
    rcases hnonempty with ⟨t, ht⟩
    have hts : t ≠ s := (Finset.mem_erase.mp ht).1
    refine ⟨Finset.univ.erase t, by simp [m, hkpred], ?_, ?_⟩
    · intro heq
      have := congrArg Finset.card heq
      simp [m] at this
      omega
    · intro heq
      have hsMem : s ∈ Finset.univ.erase t := by simp [hts.symm]
      rw [heq] at hsMem
      simp at hsMem
  · obtain ⟨A, -, hAcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) hk
    refine ⟨A, hAcard, ?_, ?_⟩
    · intro heq
      have := congrArg Finset.card heq
      simp [hAcard] at this
      exact hk1 this
    · intro heq
      have := congrArg Finset.card heq
      simp [hAcard, m] at this
      exact hkpred this

theorem universalTargetWeight_injective (gen : Fin r → H) :
    Function.Injective (universalTargetWeight gen) := by
  intro i j hij
  by_cases hi : gen i = (gen i)⁻¹
  · by_cases hj : gen j = (gen j)⁻¹
    · simp only [universalTargetWeight, if_pos hi, if_pos hj] at hij
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 = 0 := by
          by_contra hj0
          rw [if_pos hi0, if_neg hj0] at hij
          exact (pow_ne_zero _ (by omega)) hij.symm
        exact Fin.ext (hi0.trans hj0.symm)
      · have hj0 : j.1 ≠ 0 := by
          intro hj0
          rw [if_neg hi0, if_pos hj0] at hij
          exact (pow_ne_zero _ (by omega)) hij
        rw [if_neg hi0, if_neg hj0] at hij
        have hexp : i.1 + 1 = j.1 + 1 :=
          Nat.pow_right_injective (by omega) hij
        exact Fin.ext (by omega)
    · simp only [universalTargetWeight, if_pos hi, if_neg hj] at hij
      have hpowj : 0 < 2 ^ j.1 := pow_pos (by omega) _
      by_cases hi0 : i.1 = 0
      · rw [if_pos hi0] at hij
        omega
      · have heven : Even (2 ^ (i.1 + 1)) := by
          refine ⟨2 ^ i.1, ?_⟩
          rw [pow_succ]
          omega
        have hodd : Odd (2 ^ (j.1 + 1) - 1) := by
          refine ⟨2 ^ j.1 - 1, ?_⟩
          rw [pow_succ]
          omega
        rw [if_neg hi0] at hij
        rcases heven with ⟨a, ha⟩
        rcases hodd with ⟨b, hb⟩
        omega
  · by_cases hj : gen j = (gen j)⁻¹
    · exact False.elim <| by
        have hsymm := hij.symm
        simp only [universalTargetWeight, if_neg hi, if_pos hj] at hsymm
        have hpowi : 0 < 2 ^ i.1 := pow_pos (by omega) _
        by_cases hj0 : j.1 = 0
        · rw [if_pos hj0] at hsymm
          omega
        · have heven : Even (2 ^ (j.1 + 1)) := by
            refine ⟨2 ^ j.1, ?_⟩
            rw [pow_succ]
            omega
          have hodd : Odd (2 ^ (i.1 + 1) - 1) := by
            refine ⟨2 ^ i.1 - 1, ?_⟩
            rw [pow_succ]
            omega
          rw [if_neg hj0] at hsymm
          rcases heven with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          omega
    · simp only [universalTargetWeight, if_neg hi, if_neg hj] at hij
      have hpi : 0 < 2 ^ (i.1 + 1) := pow_pos (by omega) _
      have hpj : 0 < 2 ^ (j.1 + 1) := pow_pos (by omega) _
      have hp : 2 ^ (i.1 + 1) = 2 ^ (j.1 + 1) := by omega
      have hexp : i.1 + 1 = j.1 + 1 :=
        Nat.pow_right_injective (by omega) hp
      exact Fin.ext (by omega)

private theorem exists_noninvolution_target
    (coord : H ≃ Fin n) (gen : Fin r → H)
    (hcapacity : 2 ^ r ≤ Fintype.card H)
    (i : Fin r) (hg : gen i ≠ 1)
    (hi : gen i ≠ (gen i)⁻¹) :
    ∃ T : Finset H,
      T.card = universalTargetWeight gen i ∧
      1 ∈ T ∧ gen i ∉ T := by
  classical
  let p := 2 ^ (i.1 + 1)
  let U := (Finset.univ.erase (gen i)).erase 1
  have hexp : i.1 + 1 ≤ r := i.2
  have hpCap : p ≤ Fintype.card H := by
    exact (Nat.pow_le_pow_right (by omega) hexp).trans hcapacity
  have hp2 : 2 ≤ p := by
    dsimp [p]
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
  have hUcard : U.card = Fintype.card H - 2 := by
    simp [U, hg.symm]
    omega
  have hchoose : p - 2 ≤ U.card := by
    rw [hUcard]
    omega
  obtain ⟨A, hAU, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := U) hchoose
  let T := insert 1 A
  have h1A : 1 ∉ A := by
    intro hmem
    exact (Finset.mem_erase.mp (hAU hmem)).1 rfl
  have hgA : gen i ∉ A := by
    intro hmem
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hAU hmem)).2).1 rfl
  refine ⟨T, ?_, by simp [T], ?_⟩
  · rw [Finset.card_insert_of_notMem h1A, hAcard]
    simp only [universalTargetWeight, if_neg hi]
    change p - 2 + 1 = p - 1
    omega
  · simp [T, hg, hgA]

private theorem exists_involution_target
    (coord : H ≃ Fin n) (gen : Fin r → H)
    (hneTwo : Fintype.card H ≠ 2)
    (hcapacity : 2 ^ r ≤ Fintype.card H)
    (i : Fin r) (hg : gen i ≠ 1)
    (hi : gen i = (gen i)⁻¹) :
    ∃ T : Finset H,
      T.card = universalTargetWeight gen i ∧
      T ≠ regularGeneratorSource (gen i) ∧
      T ≠ Finset.univ \ regularGeneratorSource (gen i) ∧
      (∀ h, gen i * h ∈ T ↔ h ∈ T) := by
  classical
  let R := InvolutionPairReps coord (gen i)
  let e := involutionPairEquiv coord (gen i) hg hi
  let s : R := (e.symm 1).1
  let k := if i.1 = 0 then 0 else 2 ^ i.1
  have hcardR : Fintype.card R * 2 = Fintype.card H := by
    exact card_involutionPairReps_mul_two coord (gen i) hg hi
  have hRtwo : 2 ≤ Fintype.card R := by
    have hHpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  have hkWeight : 2 * k = universalTargetWeight gen i := by
    simp only [k, universalTargetWeight, if_pos hi]
    by_cases hi0 : i.1 = 0
    · simp only [if_pos hi0, mul_zero]
    · simp only [if_neg hi0, pow_succ]
      exact Nat.mul_comm _ _
  have hk : k ≤ Fintype.card R := by
    have hexp : i.1 + 1 ≤ r := i.2
    have hpCap : 2 ^ (i.1 + 1) ≤ Fintype.card H :=
      (Nat.pow_le_pow_right (by omega) hexp).trans hcapacity
    rw [← hcardR] at hpCap
    by_cases hi0 : i.1 = 0
    · simp only [k, if_pos hi0, Nat.zero_le]
    · have hkpow : 2 * k = 2 ^ (i.1 + 1) := by
        dsimp [k]
        rw [if_neg hi0, pow_succ]
        omega
      omega
  have hsmall : Fintype.card R = 2 → k ≠ 1 := by
    intro _ hk1
    by_cases hi0 : i.1 = 0
    · simp only [k, if_pos hi0] at hk1
      exact Nat.zero_ne_one hk1
    · have hiPos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi0
      have : 2 ≤ k := by
        dsimp [k]
        rw [if_neg hi0]
        simpa using (Nat.pow_le_pow_right (by omega) hiPos)
      omega
  obtain ⟨A, hAcard, hAneSource, hAneComp⟩ :=
    exists_avoiding_distinguished_subset s k hRtwo hk hsmall
  let T := involutionPairTarget coord (gen i) hg hi A
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rw [involutionPairTarget_card, hAcard, hkWeight]
  · intro hEq
    apply hAneSource
    apply involutionPairTarget_injective coord (gen i) hg hi
    change involutionPairTarget coord (gen i) hg hi A =
      regularGeneratorSource (gen i) at hEq
    exact hEq.trans
      (involutionPairTarget_singleton_source coord (gen i) hg hi).symm
  · intro hEq
    apply hAneComp
    apply involutionPairTarget_injective coord (gen i) hg hi
    change involutionPairTarget coord (gen i) hg hi A =
      Finset.univ \ regularGeneratorSource (gen i) at hEq
    exact hEq.trans
      (involutionPairTarget_erase_source coord (gen i) hg hi).symm
  · exact involutionPairTarget_invariant coord (gen i) hg hi A

/-- The target-only allocation attached to fixed group coordinates and fixed
generators. This parameterized surface is the direct V2 consumer API. -/
structure UniversalRegularGeneratorTargetAllocation
    (coord : H ≃ Fin n) (gen : Fin r → H) where
  target : Fin r → Finset H
  target_card : ∀ i, (target i).card = universalTargetWeight gen i
  target_weight_injective : Function.Injective (universalTargetWeight gen)
  target_ne_source : ∀ i, target i ≠ regularGeneratorSource (gen i)
  target_ne_complement_source :
    ∀ i, target i ≠ Finset.univ \ regularGeneratorSource (gen i)
  noninvolution_odd :
    ∀ i, gen i ≠ (gen i)⁻¹ → Odd (target i).card
  noninvolution_hits_one :
    ∀ i, gen i ≠ (gen i)⁻¹ → 1 ∈ target i
  noninvolution_misses_generator :
    ∀ i, gen i ≠ (gen i)⁻¹ → gen i ∉ target i
  involution_even :
    ∀ i, gen i = (gen i)⁻¹ → Even (target i).card
  involution_invariant :
    ∀ i, gen i = (gen i)⁻¹ → ∀ h, gen i * h ∈ target i ↔ h ∈ target i

/-- Universal target allocation away from the unique obstruction `|H| = 2`.
The generation, irredundancy, and inversion-separation hypotheses are retained
explicitly at this boundary because they are the hypotheses consumed by the
regular edge-lane compiler, even though target selection itself only uses
nontriviality and the capacity bound. -/
theorem exists_universalRegularGeneratorTargetAllocation
    (coord : H ≃ Fin n) (gen : Fin r → H)
    (_hgenerate : Subgroup.closure (Set.range gen) = ⊤)
    (hgenNe : ∀ i, gen i ≠ 1)
    (_hirredundant : GeneratorIrredundant gen)
    (_hinversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j)
    (hcapacity : 2 ^ r ≤ Fintype.card H)
    (hneTwo : Fintype.card H ≠ 2) :
    Nonempty (UniversalRegularGeneratorTargetAllocation coord gen) := by
  classical
  have laneExists (i : Fin r) :
      ∃ T : Finset H,
        T.card = universalTargetWeight gen i ∧
        T ≠ regularGeneratorSource (gen i) ∧
        T ≠ Finset.univ \ regularGeneratorSource (gen i) ∧
        (gen i ≠ (gen i)⁻¹ →
          Odd T.card ∧ 1 ∈ T ∧ gen i ∉ T) ∧
        (gen i = (gen i)⁻¹ →
          Even T.card ∧ ∀ h, gen i * h ∈ T ↔ h ∈ T) := by
    by_cases hi : gen i = (gen i)⁻¹
    · obtain ⟨T, hcard, hsource, hcomp, hinvariant⟩ :=
        exists_involution_target coord gen hneTwo hcapacity i (hgenNe i) hi
      refine ⟨T, hcard, hsource, hcomp, ?_, ?_⟩
      · exact fun hni => False.elim (hni hi)
      · intro _
        refine ⟨?_, hinvariant⟩
        rw [hcard]
        simp only [universalTargetWeight, if_pos hi]
        by_cases hi0 : i.1 = 0
        · rw [if_pos hi0]
          exact ⟨0, rfl⟩
        · rw [if_neg hi0, pow_succ]
          exact ⟨2 ^ i.1, by omega⟩
    · obtain ⟨T, hcard, h1, hg⟩ :=
        exists_noninvolution_target coord gen hcapacity i (hgenNe i) hi
      have hsource : T ≠ regularGeneratorSource (gen i) := by
        intro heq
        apply hg
        rw [heq]
        simp [regularGeneratorSource]
      have hcomp : T ≠ Finset.univ \ regularGeneratorSource (gen i) := by
        intro heq
        have : 1 ∈ Finset.univ \ regularGeneratorSource (gen i) := by
          simpa [heq] using h1
        simp [regularGeneratorSource] at this
      refine ⟨T, hcard, hsource, hcomp, ?_, ?_⟩
      · intro _
        refine ⟨?_, h1, hg⟩
        rw [hcard]
        simp only [universalTargetWeight, if_neg hi]
        refine ⟨2 ^ i.1 - 1, ?_⟩
        rw [pow_succ]
        have hp : 0 < 2 ^ i.1 := pow_pos (by omega) _
        omega
      · exact fun hinv => False.elim (hi hinv)
  choose target htargetCard hsource hcomp hnoninv hinv using laneExists
  exact ⟨{
    target := target
    target_card := htargetCard
    target_weight_injective := universalTargetWeight_injective gen
    target_ne_source := hsource
    target_ne_complement_source := hcomp
    noninvolution_odd := fun i hi => (hnoninv i hi).1
    noninvolution_hits_one := fun i hi => (hnoninv i hi).2.1
    noninvolution_misses_generator := fun i hi => (hnoninv i hi).2.2
    involution_even := fun i hi => (hinv i hi).1
    involution_invariant := fun i hi => (hinv i hi).2
  }⟩

/-- Honest allocator data. Literal exclusions replace the old edge-lane
structure's cardinality exclusions, so endpoint and card-2 targets remain
available to involution lanes. -/
structure UniversalRegularGeneratorTargetAllocator where
  H : Type
  [instGroup : Group H]
  [instFintype : Fintype H]
  [instDecidableEq : DecidableEq H]
  n : ℕ
  coord : H ≃ Fin n
  r : ℕ
  gen : Fin r → H
  gens_generate : Subgroup.closure (Set.range gen) = ⊤
  generator_ne_one : ∀ i, gen i ≠ 1
  generator_irredundant : GeneratorIrredundant gen
  inversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j
  capacity : 2 ^ r ≤ Fintype.card H
  target : Fin r → Finset H
  target_card : ∀ i, (target i).card = universalTargetWeight gen i
  target_weight_injective : Function.Injective (universalTargetWeight gen)
  target_ne_source : ∀ i, target i ≠ regularGeneratorSource (gen i)
  target_ne_complement_source :
    ∀ i, target i ≠ Finset.univ \ regularGeneratorSource (gen i)
  noninvolution_odd :
    ∀ i, gen i ≠ (gen i)⁻¹ → Odd (target i).card
  noninvolution_hits_one :
    ∀ i, gen i ≠ (gen i)⁻¹ → 1 ∈ target i
  noninvolution_misses_generator :
    ∀ i, gen i ≠ (gen i)⁻¹ → gen i ∉ target i
  involution_even :
    ∀ i, gen i = (gen i)⁻¹ → Even (target i).card
  involution_invariant :
    ∀ i, gen i = (gen i)⁻¹ → ∀ h, gen i * h ∈ target i ↔ h ∈ target i

attribute [instance] UniversalRegularGeneratorTargetAllocator.instGroup
attribute [instance] UniversalRegularGeneratorTargetAllocator.instFintype
attribute [instance] UniversalRegularGeneratorTargetAllocator.instDecidableEq

theorem GeneratorIrredundant.injective
    {gen : Fin r → H} (hirr : GeneratorIrredundant gen) :
    Function.Injective gen := by
  intro i j hij
  by_contra hne
  apply hirr i
  apply Subgroup.subset_closure
  exact ⟨⟨j, fun hji => hne hji.symm⟩, hij.symm⟩

namespace UniversalRegularGeneratorTargetAllocation

variable {coord : H ≃ Fin n} {gen : Fin r → H}

/-- Package the target-only V2 result together with the group-theoretic caller
hypotheses. -/
def toAllocator
    (A : UniversalRegularGeneratorTargetAllocation coord gen)
    (hgenerate : Subgroup.closure (Set.range gen) = ⊤)
    (hgenNe : ∀ i, gen i ≠ 1)
    (hirredundant : GeneratorIrredundant gen)
    (hinversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j)
    (hcapacity : 2 ^ r ≤ Fintype.card H) :
    UniversalRegularGeneratorTargetAllocator where
  H := H
  n := n
  coord := coord
  r := r
  gen := gen
  gens_generate := hgenerate
  generator_ne_one := hgenNe
  generator_irredundant := hirredundant
  inversionSeparated := hinversionSeparated
  capacity := hcapacity
  target := A.target
  target_card := A.target_card
  target_weight_injective := A.target_weight_injective
  target_ne_source := A.target_ne_source
  target_ne_complement_source := A.target_ne_complement_source
  noninvolution_odd := A.noninvolution_odd
  noninvolution_hits_one := A.noninvolution_hits_one
  noninvolution_misses_generator := A.noninvolution_misses_generator
  involution_even := A.involution_even
  involution_invariant := A.involution_invariant

end UniversalRegularGeneratorTargetAllocation

namespace UniversalRegularGeneratorTargetAllocator

variable (D : UniversalRegularGeneratorTargetAllocator)

/-- Boolean target templates in the baseline coordinate convention. -/
def targetTemplate (i : Fin D.r) : BoolSeq D.n :=
  finsetSeq ((D.target i).map D.coord.toEmbedding)

/-- The baseline literal source template. -/
def sourceTemplate (i : Fin D.r) : BoolSeq D.n :=
  finsetSeq ((regularGeneratorSource (D.gen i)).map D.coord.toEmbedding)

@[simp] theorem targetTemplate_lambda (i : Fin D.r) :
    (D.targetTemplate i).lambda =
      (D.target i).map D.coord.toEmbedding := by
  simp [targetTemplate]

@[simp] theorem sourceTemplate_lambda (i : Fin D.r) :
    (D.sourceTemplate i).lambda =
      (regularGeneratorSource (D.gen i)).map D.coord.toEmbedding := by
  simp [sourceTemplate]

@[simp] theorem targetTemplate_apply_coord (i : Fin D.r) (h : D.H) :
    D.targetTemplate i (D.coord h) = decide (h ∈ D.target i) := by
  simp [targetTemplate, finsetSeq]

@[simp] theorem sourceTemplate_apply_coord (i : Fin D.r) (h : D.H) :
    D.sourceTemplate i (D.coord h) =
      decide (h ∈ regularGeneratorSource (D.gen i)) := by
  simp [sourceTemplate, finsetSeq]

@[simp] theorem regularGeneratorSource_map_coord (g : D.H) :
    (regularGeneratorSource g).map D.coord.toEmbedding =
      ({D.coord 1, D.coord g} : Finset (Fin D.n)) := by
  ext a
  rcases D.coord.surjective a with ⟨h, rfl⟩
  simp [regularGeneratorSource]

theorem targetTemplate_ne_sourceTemplate (i : Fin D.r) :
    D.targetTemplate i ≠ D.sourceTemplate i := by
  intro heq
  apply D.target_ne_source i
  apply Finset.map_injective D.coord.toEmbedding
  simpa using congrArg BoolSeq.lambda heq

theorem targetTemplate_ne_complement_sourceTemplate (i : Fin D.r) :
    D.targetTemplate i ≠ (D.sourceTemplate i).complement := by
  intro heq
  apply D.target_ne_complement_source i
  ext h
  have hcoord := congrArg (fun x : BoolSeq D.n => x (D.coord h)) heq
  have hbool := congrArg (fun b : Bool => b = true) hcoord
  simpa [D.targetTemplate_apply_coord, D.sourceTemplate_apply_coord,
    BoolSeq.complement] using hbool

theorem targetTemplate_card (i : Fin D.r) :
    (D.targetTemplate i).lambda.card = universalTargetWeight D.gen i := by
  simp [D.targetTemplate_lambda, D.target_card]

theorem targetTemplate_hits_identity_of_not_involution
    (i : Fin D.r) (hi : D.gen i ≠ (D.gen i)⁻¹) :
    D.targetTemplate i (D.coord 1) = true := by
  simp [D.targetTemplate_apply_coord, D.noninvolution_hits_one i hi]

theorem targetTemplate_misses_generator_of_not_involution
    (i : Fin D.r) (hi : D.gen i ≠ (D.gen i)⁻¹) :
    D.targetTemplate i (D.coord (D.gen i)) = false := by
  simp [D.targetTemplate_apply_coord, D.noninvolution_misses_generator i hi]

theorem targetTemplate_ownerSwap_of_involution
    (i : Fin D.r) (hi : D.gen i = (D.gen i)⁻¹) :
    (D.targetTemplate i).rightAct (leftRegularPerm D.coord (D.gen i)) =
      D.targetTemplate i := by
  funext a
  rcases D.coord.surjective a with ⟨h, rfl⟩
  simp only [BoolSeq.rightAct_apply, leftRegularPerm_apply,
    D.targetTemplate_apply_coord]
  by_cases hm : D.gen i * h ∈ D.target i
  · have hr : h ∈ D.target i := (D.involution_invariant i hi h).1 hm
    simp [hm, hr]
  · have hr : h ∉ D.target i := fun hh =>
      hm ((D.involution_invariant i hi h).2 hh)
    simp [hm, hr]

def toRegularGeneratorEdgeLaneTemplateData
    : RegularGeneratorEdgeLaneTemplateData where
  H := D.H
  n := D.n
  coord := D.coord
  d := D.r
  gen := D.gen
  gens_generate := D.gens_generate
  generator_ne_one := D.generator_ne_one
  generator_eq_or_inv_imp_same_lane := by
    intro i j hij
    rcases hij with heq | hinv
    · exact D.generator_irredundant.injective heq
    · exact D.inversionSeparated i j hinv
  targetTemplate := D.targetTemplate
  targetWeight := universalTargetWeight D.gen
  target_card := D.targetTemplate_card
  target_weight_injective := D.target_weight_injective
  target_ne_complement_source := by
    intro i
    simpa [RegularGeneratorEdgeLaneTemplateData.sourceTemplate,
      sourceTemplate] using D.targetTemplate_ne_complement_sourceTemplate i
  target_ne_source := by
    intro i
    simpa [RegularGeneratorEdgeLaneTemplateData.sourceTemplate,
      sourceTemplate] using D.targetTemplate_ne_sourceTemplate i
  target_hits_identity :=
    D.targetTemplate_hits_identity_of_not_involution
  target_misses_generator_of_not_involution :=
    D.targetTemplate_misses_generator_of_not_involution
  target_ownerSwap_of_involution :=
    D.targetTemplate_ownerSwap_of_involution

end UniversalRegularGeneratorTargetAllocator

/-- Main allocator theorem. Unlike the target-only `Allocation` theorem, this
returns the complete package, including every group-theoretic caller
hypothesis. -/
theorem exists_universalRegularGeneratorTargetAllocator
    (coord : H ≃ Fin n) (gen : Fin r → H)
    (hgenerate : Subgroup.closure (Set.range gen) = ⊤)
    (hgenNe : ∀ i, gen i ≠ 1)
    (hirredundant : GeneratorIrredundant gen)
    (hinversionSeparated : ∀ i j, gen i = (gen j)⁻¹ → i = j)
    (hcapacity : 2 ^ r ≤ Fintype.card H)
    (hsmall : r = 0 ∨ Fintype.card H ≠ 2) :
    Nonempty UniversalRegularGeneratorTargetAllocator := by
  rcases hsmall with rfl | hneTwo
  · let A : UniversalRegularGeneratorTargetAllocation coord gen := {
      target := Fin.elim0
      target_card := fun i => Fin.elim0 i
      target_weight_injective := fun i => Fin.elim0 i
      target_ne_source := fun i => Fin.elim0 i
      target_ne_complement_source := fun i => Fin.elim0 i
      noninvolution_odd := fun i => Fin.elim0 i
      noninvolution_hits_one := fun i => Fin.elim0 i
      noninvolution_misses_generator := fun i => Fin.elim0 i
      involution_even := fun i => Fin.elim0 i
      involution_invariant := fun i => Fin.elim0 i
    }
    exact ⟨A.toAllocator hgenerate hgenNe hirredundant
      hinversionSeparated hcapacity⟩
  · rcases exists_universalRegularGeneratorTargetAllocation coord gen hgenerate hgenNe
        hirredundant hinversionSeparated hcapacity hneTwo with ⟨A⟩
    exact ⟨A.toAllocator hgenerate hgenNe hirredundant
      hinversionSeparated hcapacity⟩

/-- In a two-element group, invariance forces a target to be the literal
source or its literal complement. This is the precise `C2` obstruction. -/
theorem card_two_involution_target_obstruction
    (g : H) (hg : g ≠ 1)
    (hcard : Fintype.card H = 2)
    (T : Finset H)
    (hT : ∀ h, g * h ∈ T ↔ h ∈ T) :
    T = regularGeneratorSource g ∨
      T = Finset.univ \ regularGeneratorSource g := by
  have hsource : regularGeneratorSource g = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [regularGeneratorSource, hg.symm, hcard]
  by_cases h1 : 1 ∈ T
  · left
    rw [hsource]
    apply Finset.eq_univ_iff_forall.mpr
    intro h
    have hcases : h = 1 ∨ h = g := by
      have hall : (Finset.univ : Finset H) = {1, g} := by
        simpa [regularGeneratorSource] using hsource.symm
      have : h ∈ ({1, g} : Finset H) := by rw [← hall]; simp
      simpa using this
    rcases hcases with heq | heq
    · simpa [heq] using h1
    · rw [heq]
      simpa using (hT 1).2 h1
  · right
    rw [hsource]
    simp only [Finset.sdiff_self]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro h hh
    have hcases : h = 1 ∨ h = g := by
      have hall : (Finset.univ : Finset H) = {1, g} := by
        simpa [regularGeneratorSource] using hsource.symm
      have : h ∈ ({1, g} : Finset H) := by rw [← hall]; simp
      simpa using this
    rcases hcases with heq | heq
    · exact h1 (by simpa [heq] using hh)
    · apply h1
      apply (hT 1).1
      simpa [heq] using hh

theorem card_two_no_literal_avoiding_involution_target
    (g : H) (hg : g ≠ 1)
    (hcard : Fintype.card H = 2) :
    ¬∃ T : Finset H,
      (∀ h, g * h ∈ T ↔ h ∈ T) ∧
      T ≠ regularGeneratorSource g ∧
      T ≠ Finset.univ \ regularGeneratorSource g := by
  rintro ⟨T, hT, hne, hneComp⟩
  rcases card_two_involution_target_obstruction g hg hcard T hT with h | h
  · exact hne h
  · exact hneComp h

end

end PermGroupBoolean.Q2fpf
