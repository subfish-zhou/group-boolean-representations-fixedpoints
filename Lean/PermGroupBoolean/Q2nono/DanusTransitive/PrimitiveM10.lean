import PermGroupBoolean.Q2nono.DanusTransitive.PrimitivePGammaL29
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The natural same-ground degree-ten action of M10

We define the named action as the literal same-ground intersection of the natural
`PΓL(2,9)` action with `A₁₀`.  Its triple transitivity is obtained structurally:
Frobenius is an odd involution fixing the standard ordered triple, and a conjugate
of it corrects the parity of any semilinear transporter.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq

noncomputable section

/-- The natural same-ground `M10`: no identification by cardinality is involved. -/
noncomputable def M10Natural : Subgroup (Equiv.Perm (Fin 10)) :=
  PGammaL29Natural ⊓ alternatingGroup (Fin 10)

private theorem frobenius_fixed_iff (z : PGL29ProjectiveLine) :
    pgammaL29FrobeniusLine z = z ↔
      z = none ∨ z = some 0 ∨ z = some 1 ∨ z = some (-1) := by
  rcases z with _ | x
  · simp [pgammaL29FrobeniusLine, frobeniusF9]
  · simp only [pgammaL29FrobeniusLine, frobeniusF9, Equiv.optionCongr_apply,
      Option.some.injEq, Option.some_ne_none, false_or]
    constructor
    · intro hx
      have hx' : x ^ 3 = x := by simpa using hx
      have hfac : x * (x - 1) * (x + 1) = 0 := by
        calc
          x * (x - 1) * (x + 1) = x ^ 3 - x := by ring
          _ = 0 := sub_eq_zero.mpr hx'
      rcases mul_eq_zero.mp hfac with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl | rfl) <;> norm_num

/-- Frobenius fixes exactly four projective points, hence moves six. -/
theorem pgammaL29Frobenius_support_card : pgammaL29Frobenius.support.card = 6 := by
  classical
  let e := pgl29LineEquivFin10
  have hcompl : pgammaL29Frobenius.supportᶜ =
      {e none, e (some 0), e (some 1), e (some (-1))} := by
    ext z
    let w := e.symm z
    have hzw : e w = z := by simp [w]
    rw [← hzw]
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not,
      Finset.mem_insert, Finset.mem_singleton]
    change pgammaL29Frobenius (e w) = e w ↔ _
    rw [pgammaL29Frobenius, pgl29Relabel]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, e]
    rw [e.injective.eq_iff, frobenius_fixed_iff]
    simpa [e]
  have hc : pgammaL29Frobenius.supportᶜ.card = 4 := by
    rw [hcompl]
    have hone : (1 : F9) ≠ -1 := by
      intro h
      have h2 : (2 : F9) = 0 := by
        calc
          (2 : F9) = 1 + 1 := by norm_num
          _ = -1 + 1 := congrArg (fun x : F9 => x + 1) h
          _ = 0 := neg_add_cancel 1
      have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F9 3 2).mp h2
      omega
    repeat' rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [e, hone]
  have htotal := Finset.card_add_card_compl pgammaL29Frobenius.support
  rw [Fintype.card_fin, hc] at htotal
  omega

/-- The field Frobenius is odd.  Structurally, its order is two and its six-point
support therefore consists of three transpositions. -/
theorem pgammaL29Frobenius_sign : Equiv.Perm.sign pgammaL29Frobenius = -1 := by
  classical
  have hall : ∀ n ∈ pgammaL29Frobenius.cycleType, n = 2 := by
    intro n hn
    have hn2 : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hn
    have hndvd : n ∣ 2 := by
      rw [← pgammaL29Frobenius_order, ← Equiv.Perm.lcm_cycleType]
      exact Multiset.dvd_lcm hn
    rcases (Nat.dvd_prime Nat.prime_two).mp hndvd with h | h
    · omega
    · exact h
  have htype : pgammaL29Frobenius.cycleType = Multiset.replicate 3 2 := by
    have heq := Multiset.eq_replicate_card.mpr hall
    have hsum : 6 = pgammaL29Frobenius.cycleType.card * 2 := by
      calc
        6 = pgammaL29Frobenius.support.card := pgammaL29Frobenius_support_card.symm
        _ = pgammaL29Frobenius.cycleType.sum :=
          (Equiv.Perm.sum_cycleType pgammaL29Frobenius).symm
        _ = (Multiset.replicate pgammaL29Frobenius.cycleType.card 2).sum :=
          congrArg Multiset.sum heq
        _ = pgammaL29Frobenius.cycleType.card * 2 := by simp
    have hcard : pgammaL29Frobenius.cycleType.card = 3 := by omega
    simpa [hcard] using heq
  rw [Equiv.Perm.sign_of_cycleType, htype]
  norm_num [pow_succ]

/-- Frobenius is not in the alternating group. -/
theorem pgammaL29Frobenius_not_mem_alternating :
    pgammaL29Frobenius ∉ alternatingGroup (Fin 10) := by
  rw [Equiv.Perm.mem_alternatingGroup, pgammaL29Frobenius_sign]
  norm_num

/-- Componentwise ordered-triple action of the same-ground intersection. -/
instance : MulAction M10Natural PGL29OrderedTriple where
  smul g t :=
    ⟨(g.1 t.1.1, g.1 t.1.2.1, g.1 t.1.2.2),
      g.1.injective.ne t.2.1, g.1.injective.ne t.2.2.1,
      g.1.injective.ne t.2.2.2⟩
  one_smul t := by
    apply Subtype.ext
    change (((1 : M10Natural).1 t.1.1), ((1 : M10Natural).1 t.1.2.1),
      ((1 : M10Natural).1 t.1.2.2)) = t.1
    simp
  mul_smul g h t := by
    apply Subtype.ext
    change ((g.1 * h.1) t.1.1, (g.1 * h.1) t.1.2.1, (g.1 * h.1) t.1.2.2) =
      (g.1 (h.1 t.1.1), g.1 (h.1 t.1.2.1), g.1 (h.1 t.1.2.2))
    simp

/-- Every ordered-triple transporter can be parity-corrected by a conjugate of
Frobenius in the source-triple stabilizer. -/
instance M10Natural_orderedTriple_isPretransitive :
    MulAction.IsPretransitive M10Natural PGL29OrderedTriple := by
  constructor
  intro t u
  let F : PGammaL29Natural := ⟨pgammaL29Frobenius, pgammaL29Frobenius_mem⟩
  obtain ⟨a, ha⟩ :=
    (inferInstance : MulAction.IsPretransitive PGammaL29Natural PGL29OrderedTriple).exists_smul_eq
      PGL29StandardOrderedTriple t
  obtain ⟨g, hg⟩ :=
    (inferInstance : MulAction.IsPretransitive PGammaL29Natural PGL29OrderedTriple).exists_smul_eq t u
  let s : PGammaL29Natural := a * F * a⁻¹
  have hFfix : F • PGL29StandardOrderedTriple = PGL29StandardOrderedTriple := by
    apply Subtype.ext
    change (pgammaL29Frobenius (pgl29LineEquivFin10 none),
      pgammaL29Frobenius (pgl29LineEquivFin10 (some 0)),
      pgammaL29Frobenius (pgl29LineEquivFin10 (some 1))) =
      (pgl29LineEquivFin10 none, pgl29LineEquivFin10 (some 0),
        pgl29LineEquivFin10 (some 1))
    simp [pgammaL29Frobenius, pgammaL29FrobeniusLine, pgl29Relabel, frobeniusF9]
  have hsfix : s • t = t := by
    rw [← ha]
    simp only [s, mul_smul, inv_smul_smul]
    rw [hFfix]
  have hsodd : Equiv.Perm.sign s.1 = -1 := by
    simp [s, F, pgammaL29Frobenius_sign]
  by_cases hgeven : Equiv.Perm.sign g.1 = 1
  · refine ⟨⟨g.1, ?_⟩, hg⟩
    exact Subgroup.mem_inf.mpr ⟨g.2, Equiv.Perm.mem_alternatingGroup.mpr hgeven⟩
  · have hgodd : Equiv.Perm.sign g.1 = -1 :=
      (Int.units_eq_one_or _).resolve_left hgeven
    refine ⟨⟨(g * s).1, ?_⟩, ?_⟩
    · exact Subgroup.mem_inf.mpr ⟨(g * s).2, by
        rw [Equiv.Perm.mem_alternatingGroup]
        simp [hgodd, hsodd]⟩
    · change (g * s) • t = u
      rw [mul_smul, hsfix, hg]

/-- The same-ground intersection is transitive (in fact, triple transitive). -/
theorem M10Natural_transitive (i j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 10), σ ∈ M10Natural ∧ σ i = j := by
  let p := PGL29StandardOrderedTriple.1.1
  obtain ⟨a, haG, hai⟩ := PGL29Natural_transitive p i
  obtain ⟨b, hbG, hbj⟩ := PGL29Natural_transitive p j
  let aΓ : PGammaL29Natural := ⟨a, PGL29Natural_le_PGammaL29Natural haG⟩
  let bΓ : PGammaL29Natural := ⟨b, PGL29Natural_le_PGammaL29Natural hbG⟩
  obtain ⟨g, hg⟩ :=
    (inferInstance : MulAction.IsPretransitive M10Natural PGL29OrderedTriple).exists_smul_eq
      (aΓ • PGL29StandardOrderedTriple) (bΓ • PGL29StandardOrderedTriple)
  refine ⟨g.1, g.2, ?_⟩
  have hfirst := congrArg (fun t : PGL29OrderedTriple => t.1.1) hg
  change g.1 (a p) = b p at hfirst
  simpa [hai, hbj] using hfirst

/-- Triple transitivity gives an orbit of cardinality `10·9·8 = 720`. -/
theorem M10Natural_card_dvd_720 : 720 ∣ Nat.card M10Natural := by
  let H := MulAction.stabilizer M10Natural PGL29StandardOrderedTriple
  have horbit : Nat.card PGL29OrderedTriple =
      Nat.card ↥(MulAction.orbit M10Natural PGL29StandardOrderedTriple) := by
    rw [MulAction.orbit_eq_univ]
    exact (Nat.card_congr (Equiv.Set.univ PGL29OrderedTriple)).symm
  have hindex : Nat.card ↥(MulAction.orbit M10Natural PGL29StandardOrderedTriple) = H.index := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer
      M10Natural PGL29StandardOrderedTriple)]
    exact H.index_eq_card.symm
  refine ⟨Nat.card H, ?_⟩
  calc
    Nat.card M10Natural = H.index * Nat.card H := H.index_mul_card.symm
    _ = 720 * Nat.card H := by rw [← hindex, ← horbit, card_PGL29OrderedTriple]

/-- Consequently the index in `S₁₀` divides `5040`. -/
theorem M10Natural_index_dvd_5040 : M10Natural.index ∣ 5040 := by
  obtain ⟨k, hk⟩ := M10Natural_card_dvd_720
  have hperm : Nat.card (Equiv.Perm (Fin 10)) = 3628800 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hgroup : Nat.card M10Natural * M10Natural.index = 3628800 := by
    rw [M10Natural.card_mul_index, hperm]
  have hmul : 720 * (k * M10Natural.index) = 720 * 5040 := by
    calc
      720 * (k * M10Natural.index) = (720 * k) * M10Natural.index := by ring
      _ = Nat.card M10Natural * M10Natural.index := by rw [← hk]
      _ = 3628800 := hgroup
      _ = 720 * 5040 := by norm_num
  have hki : k * M10Natural.index = 5040 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  exact ⟨k, by simpa [mul_comm] using hki.symm⟩

/-- The overgroup interval has prime-factor rank at most eight. -/
theorem M10Natural_overgroup_rank_le_eight : factorMultiplicity M10Natural.index ≤ 8 := by
  apply le_trans (factorMultiplicity_le_of_dvd
    (subgroupIndex_ne_zero M10Natural) (by norm_num) M10Natural_index_dvd_5040)
  have h5040 : (5040 : Nat).factorization =
      Finsupp.single 2 4 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (5040 : Nat) = ((2 ^ 4 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h5040]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- The standalone named terminal, closed by generic retained-layer surgery. -/
theorem M10_actual_listed_terminal : Representable M10Natural → NoNoRepresentable M10Natural := by
  exact actual_listed_terminal_generic M10Natural M10Natural_transitive
    M10Natural_overgroup_rank_le_eight (by norm_num)

end

end BooleanQ2.DanusTransitive
