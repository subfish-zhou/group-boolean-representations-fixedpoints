import Mathlib.GroupTheory.Perm.Option
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic
import PermGroupBoolean.Q2fpf.L03PSL28EndCl
import PermGroupBoolean.Q2fpf.FiniteCerts.AGammaL18

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BoolSeq
open BooleanQ2
open Q2CloseoutPSL28Internal

noncomputable section

local instance : Fintype F8 := Fintype.ofFinite _
local instance : DecidableEq F8 := Classical.decEq _

/-- L04 target group: the literal natural semilinear action
`PΓL(2,8)` on the same `Fin 9` carrier as L03. -/
noncomputable abbrev l04_pgammal28_G : Subgroup (Equiv.Perm (Fin 9)) :=
  PGammaL28Natural

private def inf9 : Fin 9 := psl28LineEquivFin9 none

private def some9 (z : F8) : Fin 9 := psl28LineEquivFin9 (some z)

private theorem some9_ne_inf9 (z : F8) : some9 z ≠ inf9 := by
  intro h
  cases psl28LineEquivFin9.injective h

private theorem some9_injective : Function.Injective some9 := by
  intro x y h
  exact Option.some.inj (psl28LineEquivFin9.injective h)

private def finsetRow (s : Finset (Fin 9)) : BoolSeq 9 :=
  fun i => decide (i ∈ s)

@[simp] private theorem finsetRow_lambda (s : Finset (Fin 9)) :
    (finsetRow s).lambda = s := by
  ext i
  simp [finsetRow]

private theorem boolSeq_eq_of_lambda_eq {x y : BoolSeq 9}
    (h : x.lambda = y.lambda) : x = y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [BoolSeq.mem_lambda] using congrArg (fun t : Finset (Fin 9) => i ∈ t) h

private theorem rightAct_eq_of_map_lambda_eq
    (x : BoolSeq 9) (g : Equiv.Perm (Fin 9))
    (h : Finset.map g.toEmbedding x.lambda = x.lambda) :
    x.rightAct g = x := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct]
  have h' := congrArg (Finset.map g.symm.toEmbedding) h
  simpa [Finset.map_map] using h'.symm

private def singletonRow (i : Fin 9) : BoolSeq 9 :=
  finsetRow {i}

@[simp] private theorem singletonRow_lambda (i : Fin 9) :
    (singletonRow i).lambda = {i} := by
  simp [singletonRow]

@[simp] private theorem singletonRow_rightAct (i : Fin 9)
    (σ : Equiv.Perm (Fin 9)) :
    (singletonRow i).rightAct σ = singletonRow (σ⁻¹ i) := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct, singletonRow_lambda, singletonRow_lambda]
  ext j
  simp

private theorem card_F8_l04 : Fintype.card F8 = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

private theorem inf9_ne_some9 (z : F8) : inf9 ≠ some9 z :=
  (some9_ne_inf9 z).symm

private theorem pow8_eq_self_l04 (a : F8) : a ^ 8 = a := by
  rw [← card_F8_l04]
  exact FiniteField.pow_card a

private theorem normalized_nucleus_facts
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    a ^ 4 ≠ 0 ∧ a ^ 4 ≠ 1 ∧ a ^ 4 ≠ a := by
  refine ⟨pow_ne_zero 4 ha0, ?_, ?_⟩
  · intro h
    apply ha1
    calc
      a = a ^ 8 := (pow8_eq_self_l04 a).symm
      _ = (a ^ 4) ^ 2 := by ring
      _ = 1 := by rw [h]; simp
  · intro h
    have ha2 : a ^ 2 = a := by
      calc
        a ^ 2 = (a ^ 4) ^ 2 := by rw [h]
        _ = a ^ 8 := by ring
        _ = a := pow8_eq_self_l04 a
    have hfac : a * (a - 1) = 0 := by
      rw [pow_two] at ha2
      linear_combination ha2
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact ha0 h0
    · exact ha1 (sub_eq_zero.mp h1)

private def WeightFourNucleusPoint (A : BoolSeq 9) (i : Fin 9) : Prop :=
  ∀ τ : Equiv.Perm (Fin 9), τ ∈ l03_psl28_G →
    A.rightAct τ = A → τ i = i

private theorem pairSum_eq_of_triple_finset_eq
    {x y z X Y Z : F8} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hset : ({X, Y, Z} : Finset F8) = {x, y, z}) :
    X * Y + X * Z + Y * Z = x * y + x * z + y * z := by
  let p (t : F8) : Polynomial F8 := Polynomial.X + Polynomial.C t
  have hp : p X * p Y * p Z = p x * p y * p z := by
    have := congrArg (fun S : Finset F8 => ∏ t ∈ S, p t) hset
    simpa [p, hXY, hXZ, hYZ, hxy, hxz, hyz, mul_assoc] using this
  have hexpand (A B C : F8) :
      p A * p B * p C = Polynomial.X ^ 3 +
        Polynomial.C A * Polynomial.X ^ 2 +
        Polynomial.C B * Polynomial.X ^ 2 +
        Polynomial.C C * Polynomial.X ^ 2 +
        Polynomial.C A * Polynomial.C B * Polynomial.X +
        Polynomial.C A * Polynomial.C C * Polynomial.X +
        Polynomial.C B * Polynomial.C C * Polynomial.X +
        Polynomial.C A * Polynomial.C B * Polynomial.C C := by
    dsimp [p]
    ring
  rw [hexpand, hexpand] at hp
  have hc := congrArg (fun q : Polynomial F8 => q.coeff 1) hp
  simpa using hc

private theorem normalized_four_stabilizer_fixes_nucleus_explicit
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (g : Equiv.Perm (Fin 9)) (hg : g ∈ PSL28Natural)
    (hstab : ∀ z : Fin 9,
      z ∈ psl28NormalizedFourFin a ↔ g z ∈ psl28NormalizedFourFin a) :
    g (psl28LineEquivFin9 (some (a ^ 4))) =
      psl28LineEquivFin9 (some (a ^ 4)) := by
  let A : F8ˣ := Units.mk0 a ha0
  let inf := psl28LineEquivFin9 none
  let zero := psl28LineEquivFin9 (some 0)
  let one := psl28LineEquivFin9 (some 1)
  let aa := psl28LineEquivFin9 (some (A : F8))
  let nuc := psl28LineEquivFin9 (some ((A : F8) ^ 4))
  have hgin : g inf = inf ∨ g inf = zero ∨ g inf = one ∨ g inf = aa := by
    have h : g inf ∈ psl28NormalizedFourFin a := (hstab inf).mp (by simp [inf, psl28NormalizedFourFin])
    simpa [A, inf, zero, one, aa, psl28NormalizedFourFin] using h
  obtain ⟨v, hvG, hvinf, hvnuc, hvfour⟩ :
      ∃ v : Equiv.Perm (Fin 9), v ∈ PSL28Natural ∧ v (g inf) = inf ∧
        v nuc = nuc ∧
        ∀ z : Fin 9, z ∈ psl28NormalizedFourFin a →
          v z ∈ psl28NormalizedFourFin a := by
    rcases hgin with hi | h0 | h1 | ha
    · refine ⟨1, PSL28Natural.one_mem, by simpa [hi], by simp, ?_⟩
      intro z hz
      simpa using hz
    · let v := psl28WeightFourSwapZero A
      refine ⟨v, psl28WeightFourSwapZero_mem A, ?_, ?_, ?_⟩
      · rw [h0]
        simpa [v, A, zero, inf] using (psl28WeightFourSwapZero_on_fourSet A).2.1
      · simpa [nuc] using
          (psl28WeightFour_klein_generators_fix_nucleus A
            (by simpa [A] using ha1)).1
      · intro z hz
        simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (psl28WeightFourSwapZero_on_fourSet A).1)
        · exact Or.inl (psl28WeightFourSwapZero_on_fourSet A).2.1
        · exact Or.inr (Or.inr (Or.inr (by simpa [A] using (psl28WeightFourSwapZero_on_fourSet A).2.2.1)))
        · exact Or.inr (Or.inr (Or.inl (by simpa [A] using (psl28WeightFourSwapZero_on_fourSet A).2.2.2)))
    · let v := psl28WeightFourSwapOne A (by simpa [A] using ha1)
      refine ⟨v, psl28WeightFourSwapOne_mem A (by simpa [A] using ha1), ?_, ?_, ?_⟩
      · rw [h1]
        simpa [v, A, one, inf] using
          (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.1
      · simpa [nuc] using
          (psl28WeightFour_klein_generators_fix_nucleus A (by simpa [A] using ha1)).2
      · intro z hz
        simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).1))
        · exact Or.inr (Or.inr (Or.inr (by simpa [A] using (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.2.1)))
        · exact Or.inl (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.1
        · exact Or.inr (Or.inl (by simpa [A] using (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.2.2))
    · let vz := psl28WeightFourSwapZero A
      let vo := psl28WeightFourSwapOne A (by simpa [A] using ha1)
      let v := vz * vo
      refine ⟨v,
        PSL28Natural.mul_mem
          (psl28WeightFourSwapZero_mem A)
          (psl28WeightFourSwapOne_mem A (by simpa [A] using ha1)),
        ?_, ?_, ?_⟩
      · rw [ha]
        simp only [v, vz, vo, Equiv.Perm.mul_apply]
        rw [(psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.2.2,
          (psl28WeightFourSwapZero_on_fourSet A).2.1]
      · simp only [v, vz, vo, Equiv.Perm.mul_apply]
        rw [(psl28WeightFour_klein_generators_fix_nucleus A (by simpa [A] using ha1)).2,
          (psl28WeightFour_klein_generators_fix_nucleus A (by simpa [A] using ha1)).1]
      · intro z hz
        have hvo : vo z ∈ psl28NormalizedFourFin a := by
          simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl
          · rw [(psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).1]; simp
          · rw [(psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.2.1]; simp [A]
          · rw [(psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.1]; simp
          · exact by
              exact Or.inr (Or.inl (by
                simpa [vo, A] using
                  (psl28WeightFourSwapOne_on_fourSet A (by simpa [A] using ha1)).2.2.2))
        simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hvo ⊢
        rcases hvo with h | h | h | h
        · have he : vo z = psl28LineEquivFin9 none := h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet A).1]; simp
        · have he : vo z = psl28LineEquivFin9 (some 0) := h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet A).2.1]; simp
        · have he : vo z = psl28LineEquivFin9 (some 1) := h
          simp only [v, Equiv.Perm.mul_apply, he]
          rw [(psl28WeightFourSwapZero_on_fourSet A).2.2.1]; simp [A]
        · have he : vo z = psl28LineEquivFin9 (some a) := h
          simp only [v, Equiv.Perm.mul_apply, he]
          exact Or.inr (Or.inr (Or.inl (by
            simpa [A] using (psl28WeightFourSwapZero_on_fourSet A).2.2.2)))
  let q := v * g
  have hqG : q ∈ PSL28Natural := PSL28Natural.mul_mem hvG hg
  have hqinf : q inf = inf := by simpa [q] using hvinf
  obtain ⟨u, hu0, b, hqaff⟩ := PSL28Natural_fixing_infinity_affine q hqG hqinf
  let Q (z : F8) := u * z + b
  have hqz (z : F8) :
      q (psl28LineEquivFin9 (some z)) = psl28LineEquivFin9 (some (Q z)) := hqaff z
  have hqmem (z : Fin 9) (hz : z ∈ psl28NormalizedFourFin a) :
      q z ∈ psl28NormalizedFourFin a :=
    hvfour _ ((hstab z).1 hz)
  have hQmem (z : F8) (hz : z ∈ ({0, 1, a} : Finset F8)) :
      Q z ∈ ({0, 1, a} : Finset F8) := by
    have hz4 : psl28LineEquivFin9 (some z) ∈ psl28NormalizedFourFin a := by
      simp only [psl28NormalizedFourFin, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h | h <;> simp [h]
    have hq4 : q (psl28LineEquivFin9 (some z)) ∈ psl28NormalizedFourFin a := hqmem _ hz4
    simpa [hqz z, Q, psl28NormalizedFourFin] using hq4
  have hQinj : Function.Injective Q := by
    intro x y h
    apply mul_left_cancel₀ hu0
    dsimp [Q] at h
    linear_combination h
  have h01 : Q 0 ≠ Q 1 := hQinj.ne zero_ne_one
  have h0a : Q 0 ≠ Q a := hQinj.ne ha0.symm
  have h1a : Q 1 ≠ Q a := hQinj.ne ha1.symm
  have hQset : ({Q 0, Q 1, Q a} : Finset F8) = {0, 1, a} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hQmem 0 (by simp)
      · exact hQmem 1 (by simp)
      · exact hQmem a (by simp)
    · have hc : ({Q 0, Q 1, Q a} : Finset F8).card = 3 := by
        simp [h01, h0a, h1a]
      rw [hc]
      exact (Finset.card_le_three : ({0, 1, a} : Finset F8).card ≤ 3)
  have hpairs : Q 0 * Q 1 + Q 0 * Q a + Q 1 * Q a = a := by
    simpa using pairSum_eq_of_triple_finset_eq
      (x := 0) (y := 1) (z := a)
      (X := Q 0) (Y := Q 1) (Z := Q a)
      zero_ne_one ha0.symm ha1.symm h01 h0a h1a hQset
  have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hroot :
      Q (a ^ 4) = (Q 0 * Q 1 + Q 0 * Q a + Q 1 * Q a) ^ 4 := by
    dsimp [Q]
    have hu8 : u ^ 8 = u := by rw [← card_F8_l04]; exact FiniteField.pow_card u
    have hb8 : b ^ 8 = b := by rw [← card_F8_l04]; exact FiniteField.pow_card b
    have hpair :
        (u * 0 + b) * (u * 1 + b) + (u * 0 + b) * (u * a + b) +
            (u * 1 + b) * (u * a + b) = u ^ 2 * a + b ^ 2 := by
      ring_nf
      have hthree : (3 : F8) = 1 := by linear_combination hchar
      rw [hthree, hchar]
      simp
    rw [hpair]
    symm
    have hsquare (x y : F8) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      ring_nf
      linear_combination (x * y) * hchar
    calc
      (u ^ 2 * a + b ^ 2) ^ 4 = (((u ^ 2 * a + b ^ 2) ^ 2) ^ 2) := by ring
      _ = (((u ^ 2 * a) ^ 2 + (b ^ 2) ^ 2) ^ 2) := by rw [hsquare]
      _ = ((u ^ 2 * a) ^ 2) ^ 2 + ((b ^ 2) ^ 2) ^ 2 := by rw [hsquare]
      _ = u ^ 8 * a ^ 4 + b ^ 8 := by ring
      _ = u * a ^ 4 + b := by rw [hu8, hb8]
  have hqnuc : q nuc = nuc := by
    rw [show nuc = psl28LineEquivFin9 (some (a ^ 4)) by rfl, hqz, hroot, hpairs]
  have : v (g nuc) = v nuc := by simpa [q] using hqnuc.trans hvnuc.symm
  exact v.injective this

private theorem normalized_four_row_fixed_of_preserves
    (a : F8) {τ : Equiv.Perm (Fin 9)}
    (hτ : ∀ z, z ∈ psl28NormalizedFourFin a ↔ τ z ∈ psl28NormalizedFourFin a) :
    (finsetRow (psl28NormalizedFourFin a)).rightAct τ =
      finsetRow (psl28NormalizedFourFin a) := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct, finsetRow_lambda]
  apply Finset.ext
  intro z
  simp [hτ z]

private theorem normalized_four_block_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    {y : BoolSeq 9}
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ l03_psl28_G →
      (finsetRow (psl28NormalizedFourFin a)).rightAct τ =
        finsetRow (psl28NormalizedFourFin a) → y.rightAct τ = y)
    (u v : Fin 9) (hu : u ∈ psl28NormalizedFourFin a)
    (hv : v ∈ psl28NormalizedFourFin a) :
    y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_fourFin A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ :
      (finsetRow (psl28NormalizedFourFin a)).rightAct τ =
        finsetRow (psl28NormalizedFourFin a) :=
    normalized_four_row_fixed_of_preserves a hτS
  have hyτ := congrFun (hy τ hτ hxτ) u
  simpa [huv] using hyτ.symm

private theorem normalized_four_residual_block_constant
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    {y : BoolSeq 9}
    (hy : ∀ τ : Equiv.Perm (Fin 9), τ ∈ l03_psl28_G →
      (finsetRow (psl28NormalizedFourFin a)).rightAct τ =
        finsetRow (psl28NormalizedFourFin a) → y.rightAct τ = y)
    (u v : Fin 9)
    (hu : u ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a ^ 4))})
    (hv : v ∈ (Finset.univ \ psl28NormalizedFourFin a) \
      {psl28LineEquivFin9 (some (a ^ 4))}) :
    y u = y v := by
  let A : F8ˣ := Units.mk0 a ha0
  obtain ⟨τ, hτ, huv, hτS⟩ :=
    PSL28Natural_v4_transitive_on_normalized_residual A
      (by simpa [A] using ha1) u v (by simpa [A] using hu)
        (by simpa [A] using hv)
  have hxτ :
      (finsetRow (psl28NormalizedFourFin a)).rightAct τ =
        finsetRow (psl28NormalizedFourFin a) :=
    normalized_four_row_fixed_of_preserves a hτS
  have hyτ := congrFun (hy τ hτ hxτ) u
  simpa [huv] using hyτ.symm

private theorem normalized_four_nucleus_point
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    WeightFourNucleusPoint (finsetRow (psl28NormalizedFourFin a))
      (psl28LineEquivFin9 (some (a ^ 4))) := by
  intro τ hτ hτfix
  have hstab : ∀ z : Fin 9,
      z ∈ psl28NormalizedFourFin a ↔ τ z ∈ psl28NormalizedFourFin a := by
    intro z
    have h := congrFun hτfix z
    simpa [finsetRow, BoolSeq.rightAct_apply] using h.symm
  exact normalized_four_stabilizer_fixes_nucleus_explicit a ha0 ha1 τ hτ hstab

private theorem normalized_four_unique_nucleus
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃! i : Fin 9,
      WeightFourNucleusPoint (finsetRow (psl28NormalizedFourFin a)) i := by
  let x := finsetRow (psl28NormalizedFourFin a)
  let n := psl28LineEquivFin9 (some (a ^ 4))
  refine ⟨n, normalized_four_nucleus_point a ha0 ha1, ?_⟩
  intro i hi
  by_contra hne
  have hnf := normalized_nucleus_facts a ha0 ha1
  let S := psl28NormalizedFourFin a
  let R := (Finset.univ \ S) \ {n}
  have hScard : S.card = 4 := by
    have h0a : (0 : F8) ≠ a := ha0.symm
    have h1a : (1 : F8) ≠ a := ha1.symm
    simp [S, psl28NormalizedFourFin, h0a, h1a]
  have hnS : n ∉ S := by
    simp [S, n, psl28NormalizedFourFin, hnf.1, hnf.2.1, hnf.2.2]
  have hRcard : R.card = 4 := by
    rw [show R = (Finset.univ \ S) \ {n} by rfl]
    rw [Finset.card_sdiff_of_subset
      (s := {n}) (t := Finset.univ \ S)
      (by simpa [R, hnS] using (show n ∈ Finset.univ \ S by simp [hnS]))]
    rw [Finset.card_sdiff_of_subset (s := S) (t := Finset.univ)
      (by exact Finset.subset_univ _), Finset.card_univ, hScard]
    simp
  have hStab :
      ∀ τ : Equiv.Perm (Fin 9), τ ∈ l03_psl28_G →
        x.rightAct τ = x → (singletonRow i).rightAct τ = singletonRow i := by
    intro τ hτ hxτ
    have hfixi : τ⁻¹ i = i := by
      simpa using (congrArg (fun t => τ⁻¹ t) (hi τ hτ hxτ)).symm
    apply boolSeq_eq_of_lambda_eq
    rw [singletonRow_rightAct, singletonRow_lambda, singletonRow_lambda]
    ext j
    simp [hfixi]
  have hiS_or_hiR_or_hin : i ∈ S ∨ i ∈ R ∨ i = n := by
    by_cases hiS : i ∈ S
    · exact Or.inl hiS
    · by_cases hin : i = n
      · exact Or.inr (Or.inr hin)
      · right
        left
        simp [R, hiS, hin]
  rcases hiS_or_hiR_or_hin with hiS | hiR | rfl
  · have hErase : (S.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hiS, hScard]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i).card)
    have hjS : j ∈ S := by simpa using Finset.mem_of_mem_erase hj
    have hij : j ≠ i := by simpa using Finset.ne_of_mem_erase hj
    have hconst := normalized_four_block_constant a ha0 ha1 hStab i j hiS hjS
    have hiTrue : singletonRow i i = true := by simp [singletonRow, finsetRow]
    have hjFalse : singletonRow i j = false := by simp [singletonRow, finsetRow, hij]
    have : false = true := by rw [← hjFalse, hconst.symm, hiTrue]
    exact Bool.false_ne_true this
  · have hErase : (R.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hiR, hRcard]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase i).card)
    have hjR : j ∈ R := by simpa using Finset.mem_of_mem_erase hj
    have hij : j ≠ i := by simpa using Finset.ne_of_mem_erase hj
    have hconst :=
      normalized_four_residual_block_constant a ha0 ha1 hStab i j hiR hjR
    have hiTrue : singletonRow i i = true := by simp [singletonRow, finsetRow]
    have hjFalse : singletonRow i j = false := by simp [singletonRow, finsetRow, hij]
    have : false = true := by rw [← hjFalse, hconst.symm, hiTrue]
    exact Bool.false_ne_true this
  · exact hne rfl

private theorem weight_four_nucleus_existsUnique
    (A : BoolSeq 9) (hA4 : A.lambda.card = 4) :
    ∃! i : Fin 9, WeightFourNucleusPoint A i := by
  obtain ⟨N⟩ := PSL28FourSetNormalForm.exists A hA4
  let x := finsetRow (psl28NormalizedFourFin N.a)
  have hstandard : A.rightAct N.q = x := by
    apply boolSeq_eq_of_lambda_eq
    simpa [x] using N.support_eq
  obtain ⟨n, hn, huniq⟩ :=
    normalized_four_unique_nucleus N.a N.ha0 N.ha1
  refine ⟨N.q n, ?_, ?_⟩
  · intro τ hτ hτA
    have hconj : N.q⁻¹ * τ * N.q ∈ l03_psl28_G := by
      exact l03_psl28_G.mul_mem
        (l03_psl28_G.mul_mem (l03_psl28_G.inv_mem N.hq) hτ) N.hq
    have hconjFix : x.rightAct (N.q⁻¹ * τ * N.q) = x := by
      calc
        x.rightAct (N.q⁻¹ * τ * N.q)
            = ((A.rightAct N.q).rightAct (N.q⁻¹ * τ * N.q)) := by
                rw [hstandard]
        _ = A.rightAct (N.q * (N.q⁻¹ * τ * N.q)) := by
              rw [← BoolSeq.rightAct_mul]
        _ = (A.rightAct τ).rightAct N.q := by
              have hmul : N.q * (N.q⁻¹ * τ * N.q) = τ * N.q := by
                group
              rw [hmul, BoolSeq.rightAct_mul]
        _ = x := by simpa [hstandard, hτA]
    have hfix := hn (N.q⁻¹ * τ * N.q) hconj hconjFix
    have := congrArg N.q hfix
    simpa [Equiv.Perm.mul_apply] using this
  · intro i hi
    have hstd : WeightFourNucleusPoint x (N.q⁻¹ i) := by
      intro τ hτ hτx
      have hconj : N.q * τ * N.q⁻¹ ∈ l03_psl28_G := by
        exact l03_psl28_G.mul_mem
          (l03_psl28_G.mul_mem N.hq hτ) (l03_psl28_G.inv_mem N.hq)
      have hconjFix : A.rightAct (N.q * τ * N.q⁻¹) = A := by
        have := (PSL28_source_stabilizer_conjugate_iff A x N.q τ hstandard).2 hτx
        simpa [x] using this
      have hfix := hi (N.q * τ * N.q⁻¹) hconj hconjFix
      have := congrArg (fun t => N.q⁻¹ t) hfix
      simpa [Equiv.Perm.mul_apply] using this
    have := congrArg N.q (huniq _ hstd)
    simpa using this

private noncomputable def weightFourNucleusPoint
    (A : BoolSeq 9) (hA4 : A.lambda.card = 4) : Fin 9 :=
  Classical.choose (weight_four_nucleus_existsUnique A hA4)

private theorem weightFourNucleusPoint_spec
    (A : BoolSeq 9) (hA4 : A.lambda.card = 4) :
    WeightFourNucleusPoint A (weightFourNucleusPoint A hA4) :=
  (Classical.choose_spec (weight_four_nucleus_existsUnique A hA4)).1

private theorem weightFourNucleusPoint_unique
    (A : BoolSeq 9) (hA4 : A.lambda.card = 4) {i : Fin 9}
    (hi : WeightFourNucleusPoint A i) :
    weightFourNucleusPoint A hA4 = i :=
  ((Classical.choose_spec (weight_four_nucleus_existsUnique A hA4)).2 _ hi).symm

private theorem weightFourNucleusPoint_rightAct
    (A : BoolSeq 9) (hA4 : A.lambda.card = 4)
    {σ : Equiv.Perm (Fin 9)} (hσ : σ ∈ l04_pgammal28_G) :
    weightFourNucleusPoint (A.rightAct σ)
        (by simpa [BoolSeq.lambda_rightAct] using hA4) =
      σ⁻¹ (weightFourNucleusPoint A hA4) := by
  have hσN : σ ∈ l03_psl28_G.normalizer := PSL28_normal_in_PGammaL hσ
  apply weightFourNucleusPoint_unique
  intro τ hτ hτfix
  let q := σ * τ * σ⁻¹
  have hq : q ∈ l03_psl28_G :=
    (Subgroup.mem_normalizer_iff.mp hσN τ).1 hτ
  have hqfix : A.rightAct q = A := by
    have h := congrArg (fun z : BoolSeq 9 => z.rightAct σ⁻¹) hτfix
    simpa [q, ← BoolSeq.rightAct_mul, mul_assoc] using h
  have hfix := weightFourNucleusPoint_spec A hA4 q hq hqfix
  have := congrArg (fun t => σ⁻¹ t) hfix
  simpa [q, Equiv.Perm.mul_apply] using this

/-- Literal total map: weight-four rows go to their projective nucleus singleton,
everything else goes to complement. -/
noncomputable def l04_pgammal28_nucleusMap : BoolSeq 9 → BoolSeq 9 := by
  classical
  intro A
  by_cases hA4 : A.lambda.card = 4
  · exact singletonRow (weightFourNucleusPoint A hA4)
  · exact A.complement

/-- The literal L04 map has no Boolean fixed point. -/
theorem l04_pgammal28_nucleusMap_fpf :
    FixedPointFree l04_pgammal28_nucleusMap := by
  intro A
  classical
  by_cases hA4 : A.lambda.card = 4
  · intro hfix
    have hcard :=
      congrArg (fun x : BoolSeq 9 => x.lambda.card) hfix
    simp [l04_pgammal28_nucleusMap, hA4, singletonRow_lambda] at hcard
  · simpa [l04_pgammal28_nucleusMap, hA4] using
      complement_ne_self (n := 9) A

/-- The literal L04 map is equivariant for the concrete natural semilinear
action `PGammaL(2,8)`. -/
theorem l04_pgammal28_nucleusMap_equivariant :
    IsGMap l04_pgammal28_G l04_pgammal28_nucleusMap := by
  intro σ hσ A
  classical
  by_cases hA4 : A.lambda.card = 4
  · have hAσ4 : (A.rightAct σ).lambda.card = 4 := by
      simpa [BoolSeq.lambda_rightAct] using hA4
    rw [l04_pgammal28_nucleusMap, dif_pos hAσ4, l04_pgammal28_nucleusMap,
      dif_pos hA4, singletonRow_rightAct]
    simp [weightFourNucleusPoint_rightAct A hA4 hσ]
  · have hAσ4 : (A.rightAct σ).lambda.card ≠ 4 := by
      simpa [BoolSeq.lambda_rightAct] using hA4
    rw [l04_pgammal28_nucleusMap, dif_neg hAσ4, l04_pgammal28_nucleusMap,
      dif_neg hA4, complement_rightAct]

private def pointedTripleSupport (x y z : F8) : Finset (Fin 9) :=
  {inf9, some9 x, some9 y, some9 z}

private def pointedTripleRow (x y z : F8) : BoolSeq 9 :=
  finsetRow (pointedTripleSupport x y z)

private theorem pointedTripleRow_lambda (x y z : F8) :
    (pointedTripleRow x y z).lambda = pointedTripleSupport x y z := by
  simp [pointedTripleRow, pointedTripleSupport, finsetRow_lambda]

private theorem pointedTripleSupport_card
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (pointedTripleSupport x y z).card = 4 := by
  have hix : inf9 ≠ some9 x := inf9_ne_some9 x
  have hiy : inf9 ≠ some9 y := inf9_ne_some9 y
  have hiz : inf9 ≠ some9 z := inf9_ne_some9 z
  have hxy9 : some9 x ≠ some9 y := fun h => hxy (some9_injective h)
  have hxz9 : some9 x ≠ some9 z := fun h => hxz (some9_injective h)
  have hyz9 : some9 y ≠ some9 z := fun h => hyz (some9_injective h)
  simp [pointedTripleSupport, hix, hiy, hiz, hxy9, hxz9, hyz9]

private def projectiveAffinePerm (u : F8ˣ) (b : F8) : Equiv.Perm (Fin 9) :=
  psl28Relabel (psl28Translation b) * psl28Relabel (psl28Dilation u)

private theorem projectiveAffinePerm_mem (u : F8ˣ) (b : F8) :
    projectiveAffinePerm u b ∈ l03_psl28_G := by
  dsimp [projectiveAffinePerm, l03_psl28_G]
  exact PSL28Natural.mul_mem
    (PSL28Natural_translation_mem b)
    (PSL28Natural_dilation_mem u)

private theorem projectiveAffinePerm_inf (u : F8ˣ) (b : F8) :
    projectiveAffinePerm u b inf9 = inf9 := by
  simp [projectiveAffinePerm, inf9, psl28Relabel, psl28Translation, psl28Dilation]

private theorem projectiveAffinePerm_some (u : F8ˣ) (b z : F8) :
    projectiveAffinePerm u b (some9 z) = some9 ((u : F8) * z + b) := by
  simp [projectiveAffinePerm, some9, psl28Relabel, psl28Translation, psl28Dilation,
    Equiv.trans_apply, Equiv.optionCongr_apply]

private theorem map_projectiveAffinePerm_normalized_four
    (u : F8ˣ) (b a : F8) :
    Finset.map (projectiveAffinePerm u b).toEmbedding (psl28NormalizedFourFin a) =
      pointedTripleSupport b ((u : F8) + b) ((u : F8) * a + b) := by
  apply Finset.ext
  intro w
  simp only [Finset.mem_map, pointedTripleSupport, psl28NormalizedFourFin,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (projectiveAffinePerm_inf u b)
    · exact Or.inr (Or.inl (by simpa using projectiveAffinePerm_some u b 0))
    · exact Or.inr (Or.inr (Or.inl (by simpa using projectiveAffinePerm_some u b 1)))
    · exact Or.inr (Or.inr (Or.inr (projectiveAffinePerm_some u b a)))
  · intro hw
    rcases hw with h | h | h | h
    · exact ⟨inf9, Or.inl rfl, (projectiveAffinePerm_inf u b).trans h.symm⟩
    · exact ⟨some9 0, Or.inr (Or.inl rfl), by
        have h0 : some9 ((u : F8) * 0 + b) = some9 b := by simp
        exact (projectiveAffinePerm_some u b 0).trans (h0.trans h.symm)⟩
    · exact ⟨some9 1, Or.inr (Or.inr (Or.inl rfl)), by
        have h1 : some9 ((u : F8) * 1 + b) = some9 ((u : F8) + b) := by simp
        exact (projectiveAffinePerm_some u b 1).trans (h1.trans h.symm)⟩
    · exact ⟨some9 a, Or.inr (Or.inr (Or.inr rfl)), by
        simpa using (projectiveAffinePerm_some u b a).trans h.symm⟩

private theorem pointedTripleRow_eq_standard_rightAct_inv
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let u : F8ˣ := Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)
    let a : F8 := (↑u⁻¹ : F8) * (z - x)
    pointedTripleRow x y z =
      (finsetRow (psl28NormalizedFourFin a)).rightAct (projectiveAffinePerm u x)⁻¹ := by
  classical
  dsimp
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct, finsetRow_lambda]
  have hu : ((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) + x = y := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hz :
    ((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
        ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x)) + x) = z := by
    calc
      ((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
          ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x)) + x)
          = (((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
              (↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8)) *
              (z - x)) + x := by ring
      _ = (z - x) + x := by
            rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
      _ = z := by
            simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  simp [pointedTripleRow_lambda]
  change pointedTripleSupport x y z =
    Finset.map
      (projectiveAffinePerm (Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) x).toEmbedding
      (psl28NormalizedFourFin
        ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x)))
  have hsomez :
      some9
        ((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
          ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x)) + x) =
        some9 z := by
    simpa using congrArg some9 hz
  have hmap :=
    (map_projectiveAffinePerm_normalized_four
      (Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) x
      ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x))).symm
  rw [hu, hz] at hmap
  simpa [pointedTripleSupport, hu, sub_eq_add_neg] using hmap

private theorem normalized_four_card
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (psl28NormalizedFourFin a).card = 4 := by
  convert pointedTripleSupport_card (0 : F8) 1 a zero_ne_one ha0.symm ha1.symm using 1

private theorem normalized_four_output
    (a : F8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    l04_pgammal28_nucleusMap (finsetRow (psl28NormalizedFourFin a)) =
      singletonRow (some9 (a ^ 4)) := by
  have hA4 : (finsetRow (psl28NormalizedFourFin a)).lambda.card = 4 := by
    simpa [finsetRow_lambda] using normalized_four_card a ha0 ha1
  rw [l04_pgammal28_nucleusMap, dif_pos hA4]
  congr 1
  exact weightFourNucleusPoint_unique _ hA4 (normalized_four_nucleus_point a ha0 ha1)

private theorem pointedTripleRow_output
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    l04_pgammal28_nucleusMap (pointedTripleRow x y z) =
      singletonRow (some9 ((x * y + x * z + y * z) ^ 4)) := by
  classical
  let u : F8ˣ := Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)
  let a : F8 := (↑u⁻¹ : F8) * (z - x)
  have hu : (u : F8) + x = y := by
    simp [u, sub_eq_add_neg]
  have hz : (u : F8) * a + x = z := by
    dsimp [a, u]
    calc
      ((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
          ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x)) + x)
          = (z - x) + x := by
              rw [show ((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
                    ((↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8) * (z - x))) =
                    (((↑(Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm)) : F8) *
                      (↑((Units.mk0 (y - x) (sub_ne_zero.mpr hxy.symm))⁻¹) : F8)) *
                      (z - x)) by ring]
              rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
      _ = z := by
            simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have ha0 : a ≠ 0 := by
    intro ha
    apply hxz
    rw [← hz, ha]
    simp [some9]
  have ha1 : a ≠ 1 := by
    intro ha
    apply hyz
    rw [← hz, ← hu, ha]
    simp
  rw [pointedTripleRow_eq_standard_rightAct_inv x y z hxy hxz hyz]
  rw [l04_pgammal28_nucleusMap_equivariant (projectiveAffinePerm u x)⁻¹
    (l04_pgammal28_G.inv_mem (PSL28Natural_le_PGammaL28Natural (projectiveAffinePerm_mem u x)))
    (finsetRow (psl28NormalizedFourFin a))]
  rw [normalized_four_output a ha0 ha1, singletonRow_rightAct, inv_inv]
  have hpair : x * y + x * z + y * z = (u : F8) ^ 2 * a + x ^ 2 := by
    rw [hu.symm, hz.symm]
    have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    ring_nf
    have hthree : (3 : F8) = 1 := by linear_combination hchar
    rw [hthree, hchar]
    simp
  have hsquare (s t : F8) : (s + t) ^ 2 = s ^ 2 + t ^ 2 := by
    have hchar : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    ring_nf
    linear_combination (s * t) * hchar
  have hroot : ((x * y + x * z + y * z) ^ 4) = (u : F8) * a ^ 4 + x := by
    rw [hpair]
    calc
      (((u : F8) ^ 2 * a + x ^ 2) ^ 4) = ((((u : F8) ^ 2 * a + x ^ 2) ^ 2) ^ 2) := by ring
      _ = ((((u : F8) ^ 2 * a) ^ 2 + (x ^ 2) ^ 2) ^ 2) := by rw [hsquare]
      _ = (((u : F8) ^ 2 * a) ^ 2) ^ 2 + ((x ^ 2) ^ 2) ^ 2 := by rw [hsquare]
      _ = (u : F8) ^ 8 * a ^ 4 + x ^ 8 := by ring
      _ = (u : F8) * a ^ 4 + x := by rw [pow8_eq_self_l04, pow8_eq_self_l04]
  rw [projectiveAffinePerm_some, hroot]

private theorem singletonRow_injective {i j : Fin 9}
    (h : singletonRow i = singletonRow j) : i = j := by
  have hmem := congrArg (fun x : BoolSeq 9 => i ∈ x.lambda) h
  simpa [singletonRow_lambda] using hmem

private theorem inv_fix_inf9 {σ : Equiv.Perm (Fin 9)}
    (hσ : σ inf9 = inf9) :
    σ⁻¹ inf9 = inf9 := by
  simpa using (congrArg (fun t => σ⁻¹ t) hσ).symm

private theorem affinePullback9_exists
    (σ : Equiv.Perm (Fin 9)) (hσ : σ inf9 = inf9) (z : F8) :
    ∃! w : F8, σ⁻¹ (some9 z) = some9 w := by
  have hne : σ⁻¹ (some9 z) ≠ inf9 := by
    intro h
    exact some9_ne_inf9 z (by calc
      some9 z = σ (σ⁻¹ (some9 z)) := by simp
      _ = σ inf9 := by rw [h]
      _ = inf9 := hσ)
  rcases h : psl28LineEquivFin9.symm (σ⁻¹ (some9 z)) with _ | w
  · exact False.elim (hne (by simpa [inf9] using congrArg psl28LineEquivFin9 h))
  · refine ⟨w, ?_, ?_⟩
    · simpa [some9] using congrArg psl28LineEquivFin9 h
    · intro w' hw'
      have hw : σ⁻¹ (some9 z) = some9 w := by
        simpa [some9] using congrArg psl28LineEquivFin9 h
      exact some9_injective (hw'.symm.trans hw)

private noncomputable def affinePullback9
    (σ : Equiv.Perm (Fin 9)) (hσ : σ inf9 = inf9) (z : F8) : F8 :=
  Classical.choose (affinePullback9_exists σ hσ z)

private theorem affinePullback9_some
    (σ : Equiv.Perm (Fin 9)) (hσ : σ inf9 = inf9) (z : F8) :
    σ⁻¹ (some9 z) = some9 (affinePullback9 σ hσ z) := by
  exact (Classical.choose_spec (affinePullback9_exists σ hσ z)).1

private theorem affinePullback9_injective
    (σ : Equiv.Perm (Fin 9)) (hσ : σ inf9 = inf9) :
    Function.Injective (affinePullback9 σ hσ) := by
  intro x y hxy
  have hx := affinePullback9_some σ hσ x
  have hy := affinePullback9_some σ hσ y
  rw [hxy] at hx
  exact some9_injective (by simpa using congrArg σ (hx.trans hy.symm))

private theorem pointedTripleRow_rightAct
    (σ : Equiv.Perm (Fin 9)) (hσ : σ inf9 = inf9)
    (x y z : F8) :
    (pointedTripleRow x y z).rightAct σ =
      pointedTripleRow
        (affinePullback9 σ hσ x)
        (affinePullback9 σ hσ y)
        (affinePullback9 σ hσ z) := by
  apply boolSeq_eq_of_lambda_eq
  rw [BoolSeq.lambda_rightAct, pointedTripleRow_lambda, pointedTripleRow_lambda]
  apply Finset.ext
  intro w
  simp only [pointedTripleSupport, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, haw⟩
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl (haw.symm.trans (inv_fix_inf9 hσ))
    · exact Or.inr (Or.inl (haw.symm.trans (affinePullback9_some σ hσ x)))
    · exact Or.inr (Or.inr (Or.inl (haw.symm.trans (affinePullback9_some σ hσ y))))
    · exact Or.inr (Or.inr (Or.inr (haw.symm.trans (affinePullback9_some σ hσ z))))
  · intro hw
    rcases hw with h | h | h | h
    · exact ⟨inf9, Or.inl rfl, (inv_fix_inf9 hσ).trans h.symm⟩
    · exact ⟨some9 x, Or.inr (Or.inl rfl), (affinePullback9_some σ hσ x).trans h.symm⟩
    · exact ⟨some9 y, Or.inr (Or.inr (Or.inl rfl)), (affinePullback9_some σ hσ y).trans h.symm⟩
    · exact ⟨some9 z, Or.inr (Or.inr (Or.inr rfl)), (affinePullback9_some σ hσ z).trans h.symm⟩

private theorem symmetry_fixing_inf_root_covariant
    {σ : Equiv.Perm (Fin 9)} (hσsym : σ ∈ Sym l04_pgammal28_nucleusMap)
    (hσinf : σ inf9 = inf9)
    (x y z : F8) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    affinePullback9 σ hσinf ((x * y + x * z + y * z) ^ 4) =
      ((affinePullback9 σ hσinf x * affinePullback9 σ hσinf y +
        affinePullback9 σ hσinf x * affinePullback9 σ hσinf z +
        affinePullback9 σ hσinf y * affinePullback9 σ hσinf z) ^ 4) := by
  have hqxy : affinePullback9 σ hσinf x ≠ affinePullback9 σ hσinf y :=
    affinePullback9_injective σ hσinf |>.ne hxy
  have hqxz : affinePullback9 σ hσinf x ≠ affinePullback9 σ hσinf z :=
    affinePullback9_injective σ hσinf |>.ne hxz
  have hqyz : affinePullback9 σ hσinf y ≠ affinePullback9 σ hσinf z :=
    affinePullback9_injective σ hσinf |>.ne hyz
  have h := hσsym (pointedTripleRow x y z)
  have hroot := affinePullback9_some σ hσinf ((x * y + x * z + y * z) ^ 4)
  rw [pointedTripleRow_rightAct σ hσinf,
    pointedTripleRow_output _ _ _ hqxy hqxz hqyz,
    pointedTripleRow_output _ _ _ hxy hxz hyz,
    singletonRow_rightAct] at h
  rw [hroot] at h
  exact some9_injective (singletonRow_injective h.symm)

private theorem exists_marker_unit_l04 :
    ∃ c : F8ˣ,
      (c : F8) ^ 3 = (c : F8) + 1 ∧
      ∀ u : F8ˣ, u ∈ Subgroup.zpowers c := by
  obtain ⟨z, hzorder⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F8ˣ)
  have hcard : Nat.card F8ˣ = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_F8_l04]
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  rw [hcard] at hzorder
  have hzpow : z ^ 7 = 1 := by
    rw [← hzorder]
    exact pow_orderOf_eq_one z
  have hz_ne_one : z ≠ 1 := by
    intro hz
    subst z
    simp at hzorder
  have hz1 : (z : F8) + 1 ≠ 0 := by
    intro h
    have : (z : F8) = 1 := by
      linear_combination h - htwo
    exact hz_ne_one (Units.ext this)
  have hzpow' : (z : F8) ^ 7 = 1 := by
    simpa using congrArg (fun u : F8ˣ => (u : F8)) hzpow
  have hprod :
      ((z : F8) ^ 3 + (z : F8) + 1) *
          ((z : F8) ^ 3 + (z : F8) ^ 2 + 1) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hz1
    calc
      ((z : F8) + 1) *
            (((z : F8) ^ 3 + (z : F8) + 1) *
              ((z : F8) ^ 3 + (z : F8) ^ 2 + 1))
          = (z : F8) ^ 7 + 1 := by
              ring_nf
              linear_combination
                ((z : F8) + (z : F8) ^ 2 +
                  2 * (z : F8) ^ 3 + 2 * (z : F8) ^ 4 +
                  (z : F8) ^ 5 + (z : F8) ^ 6) * htwo
      _ = 0 := by rw [hzpow']; simpa [one_add_one_eq_two] using htwo
  rcases mul_eq_zero.mp hprod with hroot | hroot
  · refine ⟨z, ?_, ?_⟩
    · linear_combination hroot - ((z : F8) + 1) * htwo
    · intro u
      exact mem_zpowers_of_prime_card hcard hz_ne_one
  · refine ⟨z⁻¹, ?_, ?_⟩
    · simp only [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hroot -
        ((z : F8) ^ 2 + (z : F8) ^ 3) * htwo
    · intro u
      exact mem_zpowers_of_prime_card hcard ((inv_ne_one).mpr hz_ne_one)

private noncomputable def markerUnitL04 : F8ˣ :=
  Classical.choose exists_marker_unit_l04

private theorem markerUnitL04_cubic :
    (markerUnitL04 : F8) ^ 3 = (markerUnitL04 : F8) + 1 :=
  (Classical.choose_spec exists_marker_unit_l04).1

private theorem markerUnitL04_generates (u : F8ˣ) :
    u ∈ Subgroup.zpowers markerUnitL04 :=
  (Classical.choose_spec exists_marker_unit_l04).2 u

private theorem markerUnitL04_ne_one :
    (markerUnitL04 : F8) ≠ 1 := by
  intro h
  have hcubic := markerUnitL04_cubic
  rw [h] at hcubic
  have : (1 : F8) = 0 := by linear_combination -hcubic
  have hone : (1 : F8) ≠ 0 := by simp
  exact hone this

private theorem root_covariant_centered_root_mul
    (q : F8 → F8) (hqinj : Function.Injective q)
    (hcov : ∀ x y z : F8, x ≠ y → x ≠ z → y ≠ z →
      q ((x * y + x * z + y * z) ^ 4) =
        ((q x * q y + q x * q z + q y * q z) ^ 4))
    (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (q ((x * y) ^ 4) + q 0) ^ 2 =
      (q x + q 0) * (q y + q 0) := by
  have h := hcov 0 x y (Ne.symm hx) (Ne.symm hy) hxy
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hpow8 (t : F8) : t ^ 8 = t := pow8_eq_self_l04 t
  simp only [zero_mul, zero_add] at h
  let A := q 0 * q x + q 0 * q y + q x * q y
  rw [h]
  change (A ^ 4 + q 0) ^ 2 = _
  have hleft : (A ^ 4 + q 0) ^ 2 = A ^ 8 + q 0 ^ 2 := by
    change (A ^ 4 + q 0) ^ (2 ^ 1) = _
    rw [add_pow_char_pow]
    ring
  rw [hleft, hpow8]
  dsimp [A]
  ring

private theorem root_covariant_pullback_semilinear
    {σ : Equiv.Perm (Fin 9)} (hσsym : σ ∈ Sym l04_pgammal28_nucleusMap)
    (hσinf : σ inf9 = inf9) :
    ∃ k : Fin 3, ∃ (a : F8ˣ) (b : F8),
      affinePullback9 σ hσinf =
        match k.1 with
        | 0 => fun x => (a : F8) * x + b
        | 1 => fun x => (a : F8) * (x ^ 2) + b
        | _ => fun x => (a : F8) * (x ^ 4) + b := by
  let q := affinePullback9 σ hσinf
  have hqinj : Function.Injective q := affinePullback9_injective σ hσinf
  let b : F8 := q 0
  have ha0 : q 1 + b ≠ 0 := by
    intro h
    have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
    have : q 1 = q 0 := by
      dsimp [b] at h
      linear_combination h - q 0 * htwo
    exact zero_ne_one (hqinj this).symm
  let a : F8ˣ := Units.mk0 (q 1 + b) ha0
  let M : F8 → F8 := fun x => (a⁻¹ : F8ˣ) * (q x + b)
  have htwo : (2 : F8) = 0 := CharP.cast_eq_zero F8 2
  have hMzero : M 0 = 0 := by
    dsimp [M, b]
    linear_combination (a⁻¹ : F8ˣ) * q 0 * htwo
  have hMone : M 1 = 1 := by
    change ((a⁻¹ : F8ˣ) : F8) * (a : F8) = 1
    simp
  have hone : (1 : F8) ≠ 0 := by simp
  have hMinj : Function.Injective M := by
    intro x y h
    dsimp [M] at h
    have h' : q x + b = q y + b := mul_left_cancel₀ (Units.ne_zero a⁻¹) h
    exact hqinj (add_right_cancel h')
  have hroot (x y : F8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      M ((x * y) ^ 4) ^ 2 = M x * M y := by
    have h := root_covariant_centered_root_mul q hqinj
      (symmetry_fixing_inf_root_covariant hσsym hσinf) x y hx hy hxy
    dsimp [M]
    calc
      (((a⁻¹ : F8ˣ) : F8) * (q ((x * y) ^ 4) + b)) ^ 2 =
          ((a⁻¹ : F8ˣ) : F8) ^ 2 * (q ((x * y) ^ 4) + b) ^ 2 := by ring
      _ = ((a⁻¹ : F8ˣ) : F8) ^ 2 * ((q x + b) * (q y + b)) := by rw [h]
      _ = (((a⁻¹ : F8ˣ) : F8) * (q x + b)) *
            (((a⁻¹ : F8ˣ) : F8) * (q y + b)) := by ring
  have hMsq (x : F8) : M (x ^ 2) = M x ^ 2 := by
    by_cases hx0 : x = 0
    · subst x
      simp [hMzero]
    by_cases hx1 : x = 1
    · subst x
      simp [hMone]
    have h := hroot (x ^ 2) 1 (pow_ne_zero _ hx0) hone
      (fun heq => hx1 (by
        rcases sq_eq_one_iff.mp heq with h | h
        · exact h
        · have hm : (-1 : F8) = 1 := by linear_combination -htwo
          simpa [hm] using h))
    have hx8 : x ^ 8 = x := pow8_eq_self_l04 x
    rw [mul_one, hMone, mul_one] at h
    norm_num [← pow_mul] at h
    rw [hx8] at h
    exact h.symm
  have hMmul (x y : F8) : M (x * y) = M x * M y := by
    by_cases hx0 : x = 0
    · subst x
      simp [hMzero]
    by_cases hy0 : y = 0
    · subst y
      simp [hMzero]
    by_cases hxy : x = y
    · subst y
      simpa [pow_two] using hMsq x
    have h := hroot x y hx0 hy0 hxy
    have ht : M ((x * y) ^ 4) ^ 2 = M (x * y) := by
      rw [← hMsq]
      have hp : ((x * y) ^ 4) ^ 2 = x * y := by
        rw [← pow_mul]
        norm_num
        exact pow8_eq_self_l04 (x * y)
      rw [hp]
    exact ht ▸ h
  let MU : F8ˣ →* F8ˣ :=
    { toFun := fun u => Units.mk0 (M u) (fun h =>
          Units.ne_zero u (hMinj (by simpa [hMzero] using h)))
      map_one' := Units.ext hMone
      map_mul' := fun u v => Units.ext (hMmul u v) }
  let c : F8 := markerUnitL04
  let d : F8 := M c
  have hc0 : c ≠ 0 := Units.ne_zero markerUnitL04
  have hc1 : c ≠ 1 := markerUnitL04_ne_one
  have hd0 : d ≠ 0 := fun h => hc0 (hMinj (by simpa [d, hMzero] using h))
  have hd1 : d ≠ 1 := fun h => hc1 (hMinj (by simpa [d, hMone] using h))
  have hspecial :=
    symmetry_fixing_inf_root_covariant hσsym hσinf 1 c (c + 1)
  have hcplus0 : c + 1 ≠ 0 := by
    intro h
    apply hc1
    linear_combination h - htwo
  have hcplus1 : c + 1 ≠ 1 := by
    intro h
    apply hc0
    linear_combination h
  have hccplus : c ≠ c + 1 := by
    intro h
    have h' : c + 0 = c + 1 := by simpa using h
    exact zero_ne_one (add_left_cancel h')
  specialize hspecial hc1.symm hcplus1.symm hccplus
  have hcubic : c ^ 3 = c + 1 := markerUnitL04_cubic
  have hnormSecond :
      M (1 * c + 1 * (c + 1) + c * (c + 1)) =
        M 1 * M c + M 1 * M (c + 1) + M c * M (c + 1) := by
    let E := 1 * c + 1 * (c + 1) + c * (c + 1)
    let A := q 1 * q c + q 1 * q (c + 1) + q c * q (c + 1)
    have hp8 (t : F8) : t ^ 8 = t := pow8_eq_self_l04 t
    have hspec : q (E ^ 4) = A ^ 4 := by simpa [E, A, q] using hspecial
    have hME : M (E ^ 4) ^ 2 = M E := by
      rw [← hMsq]
      have he : (E ^ 4) ^ 2 = E := by
        rw [← pow_mul]
        norm_num
        exact hp8 E
      rw [he]
    rw [← hME]
    dsimp [M]
    rw [hspec]
    have hA : (A ^ 4 + b) ^ 2 = A + b ^ 2 := by
      change (A ^ 4 + b) ^ (2 ^ 1) = _
      rw [add_pow_char_pow]
      ring_nf
      rw [hp8]
    rw [mul_pow, hA]
    dsimp [A, a, b, q]
    field_simp
    linear_combination -htwo * ((a⁻¹ : F8ˣ) : F8) ^ 2 *
      ((affinePullback9 σ hσinf 0) ^ 2 +
        affinePullback9 σ hσinf 0 * affinePullback9 σ hσinf 1 +
        affinePullback9 σ hσinf 0 * affinePullback9 σ hσinf c +
        affinePullback9 σ hσinf 0 * affinePullback9 σ hσinf (c + 1))
  have hdpoly : d ^ 5 = d + d ^ 3 + d ^ 4 := by
    have hec : c + (c + 1) + c * (c + 1) = c ^ 5 := by
      linear_combination hcubic * c ^ 2 +
        htwo * (c + 1 - c ^ 4 - c ^ 5) +
        hcubic + htwo * (c + c ^ 2 + c ^ 4)
    have hn := hnormSecond
    simp only [one_mul] at hn
    rw [hec] at hn
    change M (c ^ 5) = M 1 * M c + M 1 * M (c + 1) + M c * M (c + 1) at hn
    rw [hMone, show M c = d from rfl, one_mul] at hn
    simp only [one_mul] at hn
    change M (c ^ 5) = d + M (c + 1) + d * M (c + 1) at hn
    rw [← hcubic, show M (c ^ 3) = d ^ 3 by
      rw [show c ^ 3 = c * c ^ 2 by ring, hMmul, hMsq]
      ring] at hn
    have hleft : M (c ^ 5) = d ^ 5 := by
      rw [show c ^ 5 = c * c ^ 4 by ring, hMmul,
        show c ^ 4 = (c ^ 2) ^ 2 by ring, hMsq, hMsq]
      ring
    rw [hleft] at hn
    calc
      d ^ 5 = d + d ^ 3 + d * d ^ 3 := hn
      _ = d + d ^ 3 + d ^ 4 := by ring
  have hdcubic : d ^ 3 = d + 1 := by
    have hfac0 : d * ((d + 1) * (d ^ 3 + d + 1)) = 0 := by
      linear_combination hdpoly + htwo * (d * (d + 1) * (d ^ 2 + 1))
    have hfac : (d + 1) * (d ^ 3 + d + 1) = 0 :=
      (mul_eq_zero.mp hfac0).resolve_left hd0
    have hz := (mul_eq_zero.mp hfac).resolve_left (by
      intro h
      apply hd1
      linear_combination h - htwo)
    linear_combination hz - htwo * (d + 1)
  have hroots : d = c ∨ d = c ^ 2 ∨ d = c ^ 4 := by
    have hprod : (d + c) * (d + c ^ 2) * (d + c ^ 4) = 0 := by
      have hc7 : c ^ 7 = 1 := by
        apply mul_left_cancel₀ hc0
        change c * c ^ 7 = c * 1
        rw [show c * c ^ 7 = c ^ 8 by ring, mul_one]
        exact pow8_eq_self_l04 c
      have root_aux (C D : F8) (hC : C ^ 3 = C + 1)
          (hD : D ^ 3 = D + 1) (_hC7 : C ^ 7 = 1) :
          (D + C) * (D + C ^ 2) * (D + C ^ 4) = 0 := by
        linear_combination hD +
          (C ^ 4 + C ^ 3 * D + C ^ 2 * D + C ^ 2 + C * D ^ 2 +
            C * D + C + D + 1) * hC +
          (C ^ 3 * D + C ^ 2 * D ^ 2 + C ^ 2 * D + C ^ 2 +
            C * D ^ 2 + C * D + C + D + 1) * htwo
      exact root_aux c d hcubic hdcubic hc7
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left
        linear_combination h - c * htwo
      · right
        left
        linear_combination h - c ^ 2 * htwo
    · right
      right
      linear_combination h - c ^ 4 * htwo
  have hMform : (∀ x, M x = x) ∨ (∀ x, M x = x ^ 2) ∨ (∀ x, M x = x ^ 4) := by
    have hMUc : MU markerUnitL04 = Units.mk0 d hd0 := Units.ext rfl
    rcases hroots with hd | hd | hd
    · left
      intro x
      by_cases hx : x = 0
      · subst x
        exact hMzero
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnitL04_generates u)
      have hmU := map_zpow MU markerUnitL04 n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnitL04) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      simpa [hd, hxn] using hm
    · right
      left
      intro x
      by_cases hx : x = 0
      · subst x
        simp [hMzero]
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnitL04_generates u)
      have hmU := map_zpow MU markerUnitL04 n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnitL04) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      calc
        M x = (c ^ (2 : Nat)) ^ n := by simpa [hd] using hm
        _ = (c ^ (2 : Int)) ^ n :=
          congrArg (fun t : F8 => t ^ n) (zpow_natCast c 2).symm
        _ = c ^ ((2 : Int) * n) := (zpow_mul c 2 n).symm
        _ = c ^ (n * (2 : Int)) := by rw [mul_comm]
        _ = (c ^ n) ^ (2 : Int) := zpow_mul c n 2
        _ = (c ^ n) ^ (2 : Nat) := zpow_natCast _ 2
        _ = x ^ 2 := by rw [hxn]
    · right
      right
      intro x
      by_cases hx : x = 0
      · subst x
        simp [hMzero]
      let u : F8ˣ := Units.mk0 x hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (markerUnitL04_generates u)
      have hmU := map_zpow MU markerUnitL04 n
      rw [hn] at hmU
      have hm := congrArg (fun v : F8ˣ => (v : F8)) hmU
      change M x = (((MU markerUnitL04) ^ n : F8ˣ) : F8) at hm
      rw [hMUc] at hm
      have hxn : x = c ^ n := by
        simpa [u, c] using congrArg (fun v : F8ˣ => (v : F8)) hn.symm
      calc
        M x = (c ^ (4 : Nat)) ^ n := by simpa [hd] using hm
        _ = (c ^ (4 : Int)) ^ n :=
          congrArg (fun t : F8 => t ^ n) (zpow_natCast c 4).symm
        _ = c ^ ((4 : Int) * n) := (zpow_mul c 4 n).symm
        _ = c ^ (n * (4 : Int)) := by rw [mul_comm]
        _ = (c ^ n) ^ (4 : Int) := zpow_mul c n 4
        _ = (c ^ n) ^ (4 : Nat) := zpow_natCast _ 4
        _ = x ^ 4 := by rw [hxn]
  rcases hMform with hM | hM | hM
  · refine ⟨⟨0, by norm_num⟩, a, b, ?_⟩
    funext x
    have hx := hM x
    dsimp [M] at hx
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x + b := by rw [h]
  · refine ⟨⟨1, by norm_num⟩, a, b, ?_⟩
    funext x
    have hx := hM x
    dsimp [M] at hx
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x ^ 2 + b := by rw [h]
  · refine ⟨⟨2, by norm_num⟩, a, b, ?_⟩
    funext x
    have hx := hM x
    dsimp [M] at hx
    have h := congrArg (fun t : F8 => (a : F8) * t) hx
    simp at h
    calc
      q x = (q x + b) + b := by
        rw [add_assoc, ← two_mul, htwo, zero_mul, add_zero]
      _ = (a : F8) * x ^ 4 + b := by rw [h]

private theorem pgammaL28Frobenius_inf9 :
    pgammaL28Frobenius inf9 = inf9 := by
  simp [pgammaL28Frobenius, inf9, pgammaL28FrobeniusLine, psl28Relabel, frobeniusF8]

private theorem pgammaL28Frobenius_some9 (z : F8) :
    pgammaL28Frobenius (some9 z) = some9 (z ^ 2) := by
  simp [pgammaL28Frobenius, some9, pgammaL28FrobeniusLine, psl28Relabel, frobeniusF8]

private theorem pgammaL28Frobenius_inv_inf9 :
    pgammaL28Frobenius⁻¹ inf9 = inf9 := by
  simpa using inv_fix_inf9 pgammaL28Frobenius_inf9

private theorem pgammaL28Frobenius_inv_some9 (z : F8) :
    pgammaL28Frobenius⁻¹ (some9 z) = some9 (z ^ 4) := by
  simp [pgammaL28Frobenius, some9, pgammaL28FrobeniusLine, psl28Relabel,
    frobeniusF8, Equiv.optionCongr, Option.map]

private theorem symmetry_fixing_inf_mem_group
    {σ : Equiv.Perm (Fin 9)}
    (hσsym : σ ∈ Sym l04_pgammal28_nucleusMap)
    (hσinf : σ inf9 = inf9) :
    σ ∈ l04_pgammal28_G := by
  rcases root_covariant_pullback_semilinear hσsym hσinf with ⟨k, a, b, hform⟩
  have hσinv :
      σ⁻¹ ∈ l04_pgammal28_G := by
    have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
    rcases hk with hk | hk | hk
    · have hsiginv : σ⁻¹ = projectiveAffinePerm a b := by
        ext i
        let w := psl28LineEquivFin9.symm i
        rw [← show psl28LineEquivFin9 w = i by simp [w]]
        rcases w with _ | z
        · have hs := congrArg Fin.val (projectiveAffinePerm_inf a b)
          exact (congrArg Fin.val (inv_fix_inf9 hσinf)).trans hs.symm
        · have hs := congrArg Fin.val (projectiveAffinePerm_some a b z)
          exact (congrArg Fin.val (affinePullback9_some σ hσinf z)).trans <|
            by simpa [hk, hform] using hs.symm
      rw [hsiginv]
      exact PSL28Natural_le_PGammaL28Natural (projectiveAffinePerm_mem a b)
    · have hsiginv : σ⁻¹ = projectiveAffinePerm a b * pgammaL28Frobenius := by
        ext i
        let w := psl28LineEquivFin9.symm i
        rw [← show psl28LineEquivFin9 w = i by simp [w]]
        rcases w with _ | z
        · have hs : (projectiveAffinePerm a b * pgammaL28Frobenius) inf9 = inf9 := by
            simp [Equiv.Perm.mul_apply, projectiveAffinePerm_inf, pgammaL28Frobenius_inf9]
          exact (congrArg Fin.val (inv_fix_inf9 hσinf)).trans (congrArg Fin.val hs).symm
        · have hq := affinePullback9_some σ hσinf z
          have hs :
              (projectiveAffinePerm a b * pgammaL28Frobenius) (some9 z) =
                some9 ((a : F8) * z ^ 2 + b) := by
            simp [Equiv.Perm.mul_apply, projectiveAffinePerm_some, pgammaL28Frobenius_some9]
          exact (congrArg Fin.val hq).trans <|
            by simpa [hk, hform] using (congrArg Fin.val hs).symm
      rw [hsiginv]
      exact l04_pgammal28_G.mul_mem
        (PSL28Natural_le_PGammaL28Natural (projectiveAffinePerm_mem a b))
        pgammaL28Frobenius_mem
    · have hsiginv : σ⁻¹ = projectiveAffinePerm a b * pgammaL28Frobenius⁻¹ := by
        ext i
        let w := psl28LineEquivFin9.symm i
        rw [← show psl28LineEquivFin9 w = i by simp [w]]
        rcases w with _ | z
        · have hs : (projectiveAffinePerm a b * pgammaL28Frobenius⁻¹) inf9 = inf9 := by
            simp [Equiv.Perm.mul_apply, projectiveAffinePerm_inf, pgammaL28Frobenius_inv_inf9]
          exact (congrArg Fin.val (inv_fix_inf9 hσinf)).trans (congrArg Fin.val hs).symm
        · have hq := affinePullback9_some σ hσinf z
          have hs :
              (projectiveAffinePerm a b * pgammaL28Frobenius⁻¹) (some9 z) =
                some9 ((a : F8) * z ^ 4 + b) := by
            simp [Equiv.Perm.mul_apply, projectiveAffinePerm_some, pgammaL28Frobenius_inv_some9]
          exact (congrArg Fin.val hq).trans <|
            by simpa [hk, hform] using (congrArg Fin.val hs).symm
      rw [hsiginv]
      exact l04_pgammal28_G.mul_mem
        (PSL28Natural_le_PGammaL28Natural (projectiveAffinePerm_mem a b))
        (l04_pgammal28_G.inv_mem pgammaL28Frobenius_mem)
  exact l04_pgammal28_G.inv_mem hσinv

private theorem sym_l04_pgammal28_nucleusMap_le :
    Sym l04_pgammal28_nucleusMap ≤ l04_pgammal28_G := by
  intro σ hσ
  obtain ⟨γ, hγ, hγeq⟩ := PGammaL28Natural_transitive (σ inf9) inf9
  have hγsym : γ ∈ Sym l04_pgammal28_nucleusMap :=
    IsGMap.le_Sym l04_pgammal28_nucleusMap_equivariant hγ
  have hγσsym : γ * σ ∈ Sym l04_pgammal28_nucleusMap :=
    (Sym l04_pgammal28_nucleusMap).mul_mem hγsym hσ
  have hfix : (γ * σ) inf9 = inf9 := by
    simpa [Equiv.Perm.mul_apply] using hγeq
  have hγσ : γ * σ ∈ l04_pgammal28_G :=
    symmetry_fixing_inf_mem_group hγσsym hfix
  have hdecomp : σ = γ⁻¹ * (γ * σ) := by
    group
  rw [hdecomp]
  exact l04_pgammal28_G.mul_mem (l04_pgammal28_G.inv_mem hγ) hγσ

/-- Exact symmetry of the literal nucleus/complement map for the same-ground
natural `PΓL(2,8)` action. -/
theorem l04_pgammal28_nucleusMap_symmetry_exact :
    Sym l04_pgammal28_nucleusMap = l04_pgammal28_G := by
  apply le_antisymm
  · exact sym_l04_pgammal28_nucleusMap_le
  · exact IsGMap.le_Sym l04_pgammal28_nucleusMap_equivariant

/-- The concrete same-ground natural `PΓL(2,8)` subgroup is fixed-point-free
representable by the literal direct nucleus/complement map. -/
theorem l04_pgammal28_fpfRepresentable :
    FPFRepresentable l04_pgammal28_G := by
  exact ⟨l04_pgammal28_nucleusMap,
    l04_pgammal28_nucleusMap_symmetry_exact,
    l04_pgammal28_nucleusMap_fpf⟩

end
