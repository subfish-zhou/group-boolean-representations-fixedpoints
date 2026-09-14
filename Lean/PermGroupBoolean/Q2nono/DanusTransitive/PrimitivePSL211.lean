import PermGroupBoolean.Q2nono.DanusTransitive.ProjectivePGLCore
import Mathlib.Algebra.Field.ZMod

/-!
# The same-ground natural degree-twelve action of PSL(2,11)

This file fixes an action on the repository ground `Fin 12`, by relabelling
`P¹(ZMod 11)`.  Its generators have determinant one representatives:
translations, square dilations, and `z ↦ -1/z`.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
noncomputable section

local instance psl211FactPrime : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev F11 := ZMod 11
abbrev PSL211ProjectiveLine := Option F11

 theorem card_PSL211ProjectiveLine : Fintype.card PSL211ProjectiveLine = 12 := by
  rw [Fintype.card_option, ZMod.card]

noncomputable def psl211LineEquivFin12 : PSL211ProjectiveLine ≃ Fin 12 :=
  (Fintype.equivFin _).trans (finCongr card_PSL211ProjectiveLine)

noncomputable def psl211Translation (a : F11) : Equiv.Perm PSL211ProjectiveLine :=
  ProjectivePGL.translation a

noncomputable def psl211SquareDilation (u : F11ˣ) :
    Equiv.Perm PSL211ProjectiveLine :=
  ProjectivePGL.dilation (u ^ 2)

private noncomputable def psl211InvPoint : PSL211ProjectiveLine → PSL211ProjectiveLine := by
  classical
  exact fun z => match z with
    | none => some 0
    | some x => if x = 0 then none else some (-x⁻¹)

private theorem psl211InvPoint_involutive : Function.Involutive psl211InvPoint := by
  classical
  intro z
  rcases z with _ | x
  · simp [psl211InvPoint]
  · by_cases hx : x = 0
    · simp [psl211InvPoint, hx]
    · simp [psl211InvPoint, hx, inv_ne_zero hx]

/-- The determinant-one inversion represented by `[[0,-1],[1,0]]`. -/
noncomputable def psl211Inversion : Equiv.Perm PSL211ProjectiveLine :=
  { toFun := psl211InvPoint
    invFun := psl211InvPoint
    left_inv := psl211InvPoint_involutive
    right_inv := psl211InvPoint_involutive }

noncomputable def psl211Relabel (σ : Equiv.Perm PSL211ProjectiveLine) :
    Equiv.Perm (Fin 12) := ProjectivePGL.relabel psl211LineEquivFin12 σ

noncomputable def PSL211FractionalLinearGenerators : Set (Equiv.Perm (Fin 12)) :=
  ({σ | ∃ a : F11, σ = psl211Relabel (psl211Translation a)} ∪
   {σ | ∃ u : F11ˣ, σ = psl211Relabel (psl211SquareDilation u)} ∪
   {psl211Relabel psl211Inversion})

/-- The authoritative same-ground natural degree-twelve action. -/
noncomputable def PSL211Degree12Natural : Subgroup (Equiv.Perm (Fin 12)) :=
  Subgroup.closure PSL211FractionalLinearGenerators

 theorem PSL211Degree12Natural_eq_closure :
    PSL211Degree12Natural = Subgroup.closure PSL211FractionalLinearGenerators := rfl

 theorem PSL211Degree12Natural_translation_mem (a : F11) :
    psl211Relabel (psl211Translation a) ∈ PSL211Degree12Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inl ⟨a, rfl⟩)

 theorem PSL211Degree12Natural_squareDilation_mem (u : F11ˣ) :
    psl211Relabel (psl211SquareDilation u) ∈ PSL211Degree12Natural := by
  apply Subgroup.subset_closure
  exact Or.inl (Or.inr ⟨u, rfl⟩)

 theorem PSL211Degree12Natural_inversion_mem :
    psl211Relabel psl211Inversion ∈ PSL211Degree12Natural := by
  apply Subgroup.subset_closure
  exact Or.inr (Set.mem_singleton _)

/-- Explicit point transitivity; no finite group enumeration is used. -/
theorem PSL211Degree12Natural_transitive (i j : Fin 12) :
    ∃ σ : Equiv.Perm (Fin 12), σ ∈ PSL211Degree12Natural ∧ σ i = j := by
  classical
  let e := psl211LineEquivFin12
  let x := e.symm i
  let y := e.symm j
  have hi : e x = i := by simp [x]
  have hj : e y = j := by simp [y]
  rcases x with _ | x
  · rcases y with _ | y
    · exact ⟨1, PSL211Degree12Natural.one_mem, hi.symm.trans hj⟩
    · let τ := psl211Relabel (psl211Translation y)
      let ι := psl211Relabel psl211Inversion
      refine ⟨τ * ι, PSL211Degree12Natural.mul_mem
        (PSL211Degree12Natural_translation_mem y)
        PSL211Degree12Natural_inversion_mem, ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, e, psl211Relabel, psl211Translation, psl211Inversion,
        ProjectivePGL.relabel, ProjectivePGL.translation,
        psl211InvPoint]
  · rcases y with _ | y
    · let τ := psl211Relabel (psl211Translation (-x))
      let ι := psl211Relabel psl211Inversion
      refine ⟨ι * τ, PSL211Degree12Natural.mul_mem
        PSL211Degree12Natural_inversion_mem
        (PSL211Degree12Natural_translation_mem (-x)), ?_⟩
      rw [← hi, ← hj]
      simp [τ, ι, e, psl211Relabel, psl211Translation, psl211Inversion,
        ProjectivePGL.relabel, ProjectivePGL.translation,
        psl211InvPoint]
    · let τ := psl211Relabel (psl211Translation (y - x))
      refine ⟨τ, PSL211Degree12Natural_translation_mem (y - x), ?_⟩
      rw [← hi, ← hj]
      simp [τ, e, psl211Relabel, psl211Translation, ProjectivePGL.relabel,
        ProjectivePGL.translation, sub_eq_add_neg, add_assoc]

/-- Ordered distinct pairs on the degree-twelve ground. -/
def PSL211OrderedPair := {p : Fin 12 × Fin 12 // p.1 ≠ p.2}

instance : MulAction PSL211Degree12Natural PSL211OrderedPair where
  smul g p := ⟨(g.1 p.1.1, g.1 p.1.2), g.1.injective.ne p.2⟩
  one_smul p := by
    apply Subtype.ext
    change (((1 : PSL211Degree12Natural).1 p.1.1),
      ((1 : PSL211Degree12Natural).1 p.1.2)) = p.1
    simp
  mul_smul g h p := by
    apply Subtype.ext
    change ((g.1 * h.1) p.1.1, (g.1 * h.1) p.1.2) =
      (g.1 (h.1 p.1.1), g.1 (h.1 p.1.2))
    simp

noncomputable def psl211StandardPair : PSL211OrderedPair :=
  ⟨(psl211LineEquivFin12 none, psl211LineEquivFin12 (some 0)), by simp⟩

instance : Nonempty PSL211OrderedPair := ⟨psl211StandardPair⟩
instance : Finite PSL211OrderedPair :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Every ordered pair is normalized by a determinant-one word.  The last case
uses `T(-r) J T(-x)`, where `r = -(y-x)⁻¹`. -/
theorem PSL211Degree12Natural_normalizes_orderedPair (p : PSL211OrderedPair) :
    ∃ g : PSL211Degree12Natural, g • p = psl211StandardPair := by
  classical
  let e := psl211LineEquivFin12
  let x := e.symm p.1.1
  let y := e.symm p.1.2
  have hx : e x = p.1.1 := by simp [x]
  have hy : e y = p.1.2 := by simp [y]
  have hxy : x ≠ y := by
    intro h
    apply p.2
    simpa [x, y] using congrArg e h
  rcases x with _ | x
  · rcases y with _ | y
    · exact (hxy rfl).elim
    · let τ := psl211Relabel (psl211Translation (-y))
      refine ⟨⟨τ, PSL211Degree12Natural_translation_mem (-y)⟩, ?_⟩
      apply Subtype.ext
      change (τ p.1.1, τ p.1.2) =
        (e none, e (some 0))
      have hp1 : p.1.1 = e none := hx.symm
      have hp2 : p.1.2 = e (some y) := hy.symm
      rw [hp1, hp2]
      simp [τ, e, psl211Relabel, psl211Translation,
        ProjectivePGL.relabel, ProjectivePGL.translation]
  · rcases y with _ | y
    · let τ := psl211Relabel (psl211Translation (-x))
      let ι := psl211Relabel psl211Inversion
      refine ⟨⟨ι * τ, PSL211Degree12Natural.mul_mem
        PSL211Degree12Natural_inversion_mem
        (PSL211Degree12Natural_translation_mem (-x))⟩, ?_⟩
      apply Subtype.ext
      change ((ι * τ) p.1.1, (ι * τ) p.1.2) =
        (e none, e (some 0))
      have hp1 : p.1.1 = e (some x) := hx.symm
      have hp2 : p.1.2 = e none := hy.symm
      rw [hp1, hp2]
      simp [τ, ι, e, psl211Relabel, psl211Translation, psl211Inversion,
        ProjectivePGL.relabel, ProjectivePGL.translation, psl211InvPoint]
    · have hyx : y ≠ x := by
        intro h
        apply hxy
        simp [h]
      have hd : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have hd' : y + -x ≠ 0 := by simpa [sub_eq_add_neg] using hd
      let r : F11 := -(y - x)⁻¹
      let τx := psl211Relabel (psl211Translation (-x))
      let ι := psl211Relabel psl211Inversion
      let τr := psl211Relabel (psl211Translation (-r))
      refine ⟨⟨τr * ι * τx, PSL211Degree12Natural.mul_mem
        (PSL211Degree12Natural.mul_mem
          (PSL211Degree12Natural_translation_mem (-r))
          PSL211Degree12Natural_inversion_mem)
        (PSL211Degree12Natural_translation_mem (-x))⟩, ?_⟩
      apply Subtype.ext
      change ((τr * ι * τx) p.1.1, (τr * ι * τx) p.1.2) =
        (e none, e (some 0))
      have hp1 : p.1.1 = e (some x) := hx.symm
      have hp2 : p.1.2 = e (some y) := hy.symm
      rw [hp1, hp2]
      simp [τr, τx, ι, r, e, psl211Relabel, psl211Translation,
        psl211Inversion, ProjectivePGL.relabel, ProjectivePGL.translation,
        psl211InvPoint, hd', sub_eq_add_neg]

instance PSL211Degree12Natural_orderedPair_isPretransitive :
    MulAction.IsPretransitive PSL211Degree12Natural PSL211OrderedPair := by
  constructor
  intro p q
  obtain ⟨g, hg⟩ := PSL211Degree12Natural_normalizes_orderedPair p
  obtain ⟨h, hh⟩ := PSL211Degree12Natural_normalizes_orderedPair q
  exact ⟨h⁻¹ * g, by rw [mul_smul, hg, ← hh, inv_smul_smul]⟩

/-- The same-ground action is 2-transitive. -/
theorem PSL211Degree12Natural_two_transitive
    (i j i' j' : Fin 12) (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin 12), σ ∈ PSL211Degree12Natural ∧
      σ i = i' ∧ σ j = j' := by
  let p : PSL211OrderedPair := ⟨(i, j), hij⟩
  let q : PSL211OrderedPair := ⟨(i', j'), hij'⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL211Degree12Natural p q
  refine ⟨g.1, g.2, ?_⟩
  have hp := congrArg Subtype.val hg
  exact Prod.mk.inj hp

/-- There are exactly `12*11` ordered distinct pairs. -/
theorem card_PSL211OrderedPair : Nat.card PSL211OrderedPair = 132 := by
  classical
  let J (i : Fin 12) := {j : Fin 12 // j ≠ i}
  let e : PSL211OrderedPair ≃ Σ i : Fin 12, J i :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2.symm⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  letI : Fintype PSL211OrderedPair := Fintype.ofEquiv _ e.symm
  have hJ (i : Fin 12) : Fintype.card (J i) = 11 := by
    rw [Fintype.card_subtype_compl (fun j : Fin 12 => j = i)]
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp [hJ]

/-- Orbit--stabilizer checkpoint: `132` divides the actual named closure. -/
theorem PSL211Degree12Natural_card_dvd_132 :
    132 ∣ Nat.card PSL211Degree12Natural := by
  rw [← card_PSL211OrderedPair]
  exact card_dvd_of_finite_pretransitive_action
    PSL211Degree12Natural PSL211OrderedPair

/-- The unit `2`; its square `4` has order five in `F₁₁ˣ`. -/
noncomputable def psl211UnitTwo : F11ˣ := Units.mk0 2 (by decide)

/-- A concrete five-cycle dilation in the ordered-pair stabilizer. -/
noncomputable def psl211OrderFiveDilation : Equiv.Perm (Fin 12) :=
  psl211Relabel (psl211SquareDilation psl211UnitTwo)

 theorem psl211OrderFiveDilation_mem :
    psl211OrderFiveDilation ∈ PSL211Degree12Natural :=
  PSL211Degree12Natural_squareDilation_mem psl211UnitTwo

noncomputable def psl211OrderFiveDilationInGroup : PSL211Degree12Natural :=
  ⟨psl211OrderFiveDilation, psl211OrderFiveDilation_mem⟩

 theorem psl211OrderFiveDilation_pow_five :
    psl211OrderFiveDilationInGroup ^ 5 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let e := psl211LineEquivFin12
  let z := e.symm i
  have hi : e z = i := by simp [z]
  rw [← hi]
  rcases z with _ | z
  · norm_num [pow_succ, Equiv.Perm.mul_apply,
      psl211OrderFiveDilationInGroup, psl211OrderFiveDilation,
      psl211Relabel, psl211SquareDilation, psl211UnitTwo,
      ProjectivePGL.relabel, ProjectivePGL.dilation]
    rw [Equiv.symm_apply_apply]
    rfl
  · norm_num [pow_succ, Equiv.Perm.mul_apply,
      psl211OrderFiveDilationInGroup, psl211OrderFiveDilation,
      psl211Relabel, psl211SquareDilation, psl211UnitTwo,
      ProjectivePGL.relabel, ProjectivePGL.dilation]
    rw [Equiv.symm_apply_apply]
    have hc : (1024 : F11) = 1 := by decide
    rw [hc]
    simpa [e]

 theorem psl211OrderFiveDilation_ne_one :
    psl211OrderFiveDilationInGroup ≠ 1 := by
  intro h
  have hpoint := congrArg
    (fun g : PSL211Degree12Natural => g.1 (psl211LineEquivFin12 (some 1))) h
  norm_num [psl211OrderFiveDilationInGroup, psl211OrderFiveDilation,
    psl211Relabel, psl211SquareDilation, psl211UnitTwo,
    ProjectivePGL.relabel, ProjectivePGL.dilation] at hpoint
  exact (by decide : (4 : F11) ≠ 1) hpoint

 theorem psl211OrderFiveDilation_order :
    orderOf psl211OrderFiveDilationInGroup = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime psl211OrderFiveDilation_pow_five
    psl211OrderFiveDilation_ne_one

 theorem psl211OrderFive_zpowers_card :
    Nat.card ↥(Subgroup.zpowers psl211OrderFiveDilationInGroup) = 5 := by
  rw [Nat.card_zpowers, psl211OrderFiveDilation_order]

 theorem psl211OrderFive_zpowers_le_pairStabilizer :
    Subgroup.zpowers psl211OrderFiveDilationInGroup ≤
      MulAction.stabilizer PSL211Degree12Natural psl211StandardPair := by
  rw [Subgroup.zpowers_le]
  change psl211OrderFiveDilationInGroup • psl211StandardPair = psl211StandardPair
  apply Subtype.ext
  change (psl211OrderFiveDilation (psl211LineEquivFin12 none),
    psl211OrderFiveDilation (psl211LineEquivFin12 (some 0))) =
    (psl211LineEquivFin12 none, psl211LineEquivFin12 (some 0))
  simp [psl211OrderFiveDilationInGroup, psl211OrderFiveDilation,
    psl211StandardPair, psl211Relabel, psl211SquareDilation, psl211UnitTwo,
    ProjectivePGL.relabel, ProjectivePGL.dilation]

/-- The requested lower-order checkpoint: `660 = 12*11*5` divides the actual
same-ground closure. -/
theorem PSL211Degree12Natural_card_dvd_660 :
    660 ∣ Nat.card PSL211Degree12Natural := by
  let H := MulAction.stabilizer PSL211Degree12Natural psl211StandardPair
  have hindex : H.index = 132 := by
    have horbit : Nat.card PSL211OrderedPair =
        Nat.card ↥(MulAction.orbit PSL211Degree12Natural psl211StandardPair) := by
      rw [MulAction.orbit_eq_univ]
      exact (Nat.card_congr (Equiv.Set.univ PSL211OrderedPair)).symm
    have hi : Nat.card ↥(MulAction.orbit PSL211Degree12Natural
        psl211StandardPair) = H.index := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer
        PSL211Degree12Natural psl211StandardPair)]
      exact H.index_eq_card.symm
    rw [← hi, ← horbit, card_PSL211OrderedPair]
  have hfive : 5 ∣ Nat.card H := by
    rw [← psl211OrderFive_zpowers_card]
    exact Subgroup.card_dvd_of_le psl211OrderFive_zpowers_le_pairStabilizer
  obtain ⟨k, hk⟩ := hfive
  refine ⟨k, ?_⟩
  rw [← H.index_mul_card, hindex, hk]
  omega

/-- Exact arithmetic consequence of the proved `660` divisor: the ambient index
divides `12!/660 = 725760`. -/
theorem PSL211Degree12Natural_index_dvd_725760 :
    PSL211Degree12Natural.index ∣ 725760 := by
  obtain ⟨k, hk⟩ := PSL211Degree12Natural_card_dvd_660
  have hperm : Nat.card (Equiv.Perm (Fin 12)) = 479001600 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hg := PSL211Degree12Natural.card_mul_index
  rw [hperm, hk] at hg
  have hcancel : k * PSL211Degree12Natural.index = 725760 := by
    apply Nat.eq_of_mul_eq_mul_left (n := 660) (by norm_num)
    calc
      660 * (k * PSL211Degree12Natural.index) =
          (660 * k) * PSL211Degree12Natural.index := by ac_rfl
      _ = 479001600 := hg
      _ = 660 * 725760 := by norm_num
  exact ⟨k, by simpa [mul_comm] using hcancel.symm⟩

/-- The arithmetic majorant is exact: `Ω(725760)=14`. -/
theorem factorMultiplicity_725760 : factorMultiplicity 725760 = 14 := by
  have hfac : (725760 : Nat).factorization =
      Finsupp.single 2 8 + Finsupp.single 3 4 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (725760 : Nat) = ((2 ^ 8 * 3 ^ 4) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, hfac]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- Proven generic plateau.  This records the precise gap rather than pretending
that the prime-factor descent closes the degree-twelve leaf. -/
theorem PSL211Degree12Natural_overgroup_rank_le_fourteen :
    factorMultiplicity PSL211Degree12Natural.index ≤ 14 := by
  calc
    factorMultiplicity PSL211Degree12Natural.index ≤ factorMultiplicity 725760 :=
      factorMultiplicity_le_of_dvd
        (subgroupIndex_ne_zero PSL211Degree12Natural) (by norm_num)
        PSL211Degree12Natural_index_dvd_725760
    _ = 14 := factorMultiplicity_725760

/-- Exact generic terminal residual: degree twelve permits ten retained nontrivial
layers, so closure follows from precisely the sharpening `Ω(index) ≤ 10`.
The proved arithmetic plateau is `14`; no false generic closure is asserted. -/
theorem PSL211Degree12_actual_listed_terminal_of_overgroup_rank_le_ten
    (hsharp : factorMultiplicity PSL211Degree12Natural.index ≤ 10) :
    Representable PSL211Degree12Natural →
      NoNoRepresentable PSL211Degree12Natural :=
  actual_listed_terminal_generic PSL211Degree12Natural
    PSL211Degree12Natural_transitive hsharp (by norm_num)

/-! ## Audited weight-six orbit relation

The external Sage audit in `scripts/audit_psl211_relations.py` finds orbit sizes
`220`; `165,330`; `132,660`; and `110,110,110,132,132,330` on subsets of
weights three through six. Every orbit below weight six has full stabilizer
larger than PSL. In natural coordinates the six-set `{0,1,2,3,5,6}` has a
110-element orbit whose full stabilizer has order 660. Lean does not import the
audit. Seed nonconstancy and row movement are proved directly below; the sole
remaining external claim is the reverse stabilizer inclusion.
-/

def PSL211AuditedSixSubsetSeed : BoolSeq 12 := fun i =>
  decide (psl211LineEquivFin12.symm i = some 0 ∨
    psl211LineEquivFin12.symm i = some 1 ∨
    psl211LineEquivFin12.symm i = some 2 ∨
    psl211LineEquivFin12.symm i = some 3 ∨
    psl211LineEquivFin12.symm i = some 5 ∨
    psl211LineEquivFin12.symm i = some 6)

/-- The PSL orbit of the audited weight-six seed. -/
def PSL211SixSubsetOrbit : Set (BoolSeq 12) :=
  {x | ∃ g : Equiv.Perm (Fin 12), g ∈ PSL211Degree12Natural ∧
    x = PSL211AuditedSixSubsetSeed.rightAct g}

theorem PSL211SixSubsetOrbit_nonempty : PSL211SixSubsetOrbit.Nonempty := by
  refine ⟨PSL211AuditedSixSubsetSeed, 1, PSL211Degree12Natural.one_mem, ?_⟩
  simp

/-- Orbit formation itself gives the internally proved PSL invariance. -/
theorem PSL211Degree12Natural_le_sixSubsetOrbit_stabilizer :
    PSL211Degree12Natural ≤ relationStabilizer PSL211SixSubsetOrbit := by
  intro σ hσ x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * σ⁻¹, PSL211Degree12Natural.mul_mem hg
      (PSL211Degree12Natural.inv_mem hσ), ?_⟩
    have h := congrArg (fun y => y.rightAct σ⁻¹) hx
    simpa [← BoolSeq.rightAct_mul] using h
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * σ, PSL211Degree12Natural.mul_mem hg hσ, ?_⟩
    exact BoolSeq.rightAct_mul _ _ _

/-! ### Reconstruction from the standard-pair derived incidence -/

abbrev PSL211NonzeroPoint :=
  {i : Fin 12 // i ≠ psl211LineEquivFin12 none ∧
    i ≠ psl211LineEquivFin12 (some 0)}

noncomputable def psl211UnitPoint (u : F11ˣ) : Fin 12 :=
  psl211LineEquivFin12 (some (u : F11))

theorem psl211UnitPoint_injective : Function.Injective psl211UnitPoint := by
  intro u v h
  apply Units.ext
  exact Option.some.inj (psl211LineEquivFin12.injective h)

theorem psl211UnitPoint_ne_infinity (u : F11ˣ) :
    psl211UnitPoint u ≠ psl211LineEquivFin12 none := by
  simp [psl211UnitPoint]

theorem psl211UnitPoint_ne_zero (u : F11ˣ) :
    psl211UnitPoint u ≠ psl211LineEquivFin12 (some 0) := by
  simp [psl211UnitPoint, Units.ne_zero]

/-- The ten points outside the standard pair are literally the nonzero field
elements, with no abstract relabeling. -/
noncomputable def psl211UnitPointEquiv : F11ˣ ≃ PSL211NonzeroPoint :=
  Equiv.ofBijective
    (fun u => ⟨psl211UnitPoint u, psl211UnitPoint_ne_infinity u,
      psl211UnitPoint_ne_zero u⟩) ⟨by
      intro u v h
      exact psl211UnitPoint_injective (congrArg Subtype.val h), by
      intro i
      let z := psl211LineEquivFin12.symm i.1
      have hz : psl211LineEquivFin12 z = i.1 := by simp [z]
      rcases z with _ | x
      · exact (i.2.1 (hz ▸ rfl)).elim
      · have hx : x ≠ 0 := by
          intro hx
          apply i.2.2
          simpa [hx] using hz.symm
        refine ⟨Units.mk0 x hx, ?_⟩
        apply Subtype.ext
        simpa [psl211UnitPoint] using hz⟩

@[simp] theorem psl211UnitPointEquiv_apply_val (u : F11ˣ) :
    (psl211UnitPointEquiv u).1 = psl211UnitPoint u := rfl

/-- Restrict a literal `Fin 12` permutation fixing `∞` and `0` to the ten
nonzero affine coordinates. -/
noncomputable def psl211UnitPermOfStandardPairFixer
    (σ : Equiv.Perm (Fin 12))
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) :
    Equiv.Perm F11ˣ := by
  let σrest : Equiv.Perm PSL211NonzeroPoint :=
    Equiv.subtypeEquiv σ (by
      intro i
      constructor
      · rintro ⟨hi, hz⟩
        constructor
        · intro h
          apply hi
          apply σ.injective
          simpa [hinf] using h
        · intro h
          apply hz
          apply σ.injective
          simpa [hzero] using h
      · rintro ⟨hi, hz⟩
        constructor
        · intro h
          subst i
          exact hi hinf
        · intro h
          subst i
          exact hz hzero)
  exact psl211UnitPointEquiv.trans
    (σrest.trans psl211UnitPointEquiv.symm)

theorem psl211UnitPoint_unitPermOfStandardPairFixer
    (σ : Equiv.Perm (Fin 12))
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) (u : F11ˣ) :
    psl211UnitPoint (psl211UnitPermOfStandardPairFixer σ hinf hzero u) =
      σ (psl211UnitPoint u) := by
  change (psl211UnitPointEquiv
    (psl211UnitPermOfStandardPairFixer σ hinf hzero u)).1 =
      σ (psl211UnitPoint u)
  simp [psl211UnitPermOfStandardPairFixer]

/-- Right action by a permutation gives a cardinality-preserving equivalence
whenever it identifies two Boolean relations. -/
theorem boolSeq_rightAct_ncard_congr {n : Nat}
    (σ : Equiv.Perm (Fin n)) (S T : Set (BoolSeq n))
    (hmem : ∀ B, B ∈ S ↔ B.rightAct σ ∈ T) :
    S.ncard = T.ncard := by
  apply Set.ncard_congr (fun B _ => B.rightAct σ)
  · intro B hB
    exact (hmem B).mp hB
  · intro A B _ _ h
    have := congrArg (fun C => C.rightAct σ⁻¹) h
    simpa [← BoolSeq.rightAct_mul] using this
  · intro B hB
    refine ⟨B.rightAct σ⁻¹, ?_, ?_⟩
    · exact (hmem _).mpr (by
        simpa [← BoolSeq.rightAct_mul] using hB)
    · simp [← BoolSeq.rightAct_mul]

/-- Blocks through `∞` and an affine triple but not through `0`. -/
def PSL211TripleBlocksAtInfinity (x y z : F11ˣ) : Set (BoolSeq 12) :=
  {B | B ∈ PSL211SixSubsetOrbit ∧
    B (psl211LineEquivFin12 none) = true ∧
    B (psl211LineEquivFin12 (some 0)) = false ∧
    B (psl211UnitPoint x) = true ∧
    B (psl211UnitPoint y) = true ∧
    B (psl211UnitPoint z) = true}

/-- Blocks through `0` and an affine triple but not through `∞`. -/
def PSL211TripleBlocksAtZero (x y z : F11ˣ) : Set (BoolSeq 12) :=
  {B | B ∈ PSL211SixSubsetOrbit ∧
    B (psl211LineEquivFin12 none) = false ∧
    B (psl211LineEquivFin12 (some 0)) = true ∧
    B (psl211UnitPoint x) = true ∧
    B (psl211UnitPoint y) = true ∧
    B (psl211UnitPoint z) = true}

/-- The oriented triple signature is balanced when the two one-point-derived
block counts agree. -/
def PSL211OrientedTripleBalanced (x y z : F11ˣ) : Prop :=
  (PSL211TripleBlocksAtInfinity x y z).ncard =
    (PSL211TripleBlocksAtZero x y z).ncard

/-- For a nonzero pair, retain the other coordinates at which its oriented
triple signature is balanced. -/
def PSL211BalancedPartners (x y : F11ˣ) : Set F11ˣ :=
  {z | z ≠ x ∧ z ≠ y ∧ PSL211OrientedTripleBalanced x y z}

theorem PSL211TripleBlocksAtInfinity_ncard_unitPerm
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) (x y z : F11ˣ) :
    (PSL211TripleBlocksAtInfinity x y z).ncard =
      (PSL211TripleBlocksAtInfinity
        (psl211UnitPermOfStandardPairFixer σ hinf hzero x)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero y)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero z)).ncard := by
  apply boolSeq_rightAct_ncard_congr σ⁻¹
  intro B
  have hInv := (relationStabilizer PSL211SixSubsetOrbit).inv_mem hσ
  have hinvInf : σ⁻¹ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none :=
    σ.symm_apply_eq.mpr hinf.symm
  have hinvZero : σ⁻¹ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0) :=
    σ.symm_apply_eq.mpr hzero.symm
  have hinvUnit (u : F11ˣ) :
      σ⁻¹ (psl211UnitPoint
        (psl211UnitPermOfStandardPairFixer σ hinf hzero u)) =
        psl211UnitPoint u := by
    rw [psl211UnitPoint_unitPermOfStandardPairFixer]
    simp
  simp only [PSL211TripleBlocksAtInfinity, Set.mem_setOf_eq,
    BoolSeq.rightAct]
  rw [hInv B, hinvInf, hinvZero, hinvUnit x, hinvUnit y, hinvUnit z]

theorem PSL211TripleBlocksAtZero_ncard_unitPerm
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) (x y z : F11ˣ) :
    (PSL211TripleBlocksAtZero x y z).ncard =
      (PSL211TripleBlocksAtZero
        (psl211UnitPermOfStandardPairFixer σ hinf hzero x)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero y)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero z)).ncard := by
  apply boolSeq_rightAct_ncard_congr σ⁻¹
  intro B
  have hInv := (relationStabilizer PSL211SixSubsetOrbit).inv_mem hσ
  have hinvInf : σ⁻¹ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none :=
    σ.symm_apply_eq.mpr hinf.symm
  have hinvZero : σ⁻¹ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0) :=
    σ.symm_apply_eq.mpr hzero.symm
  have hinvUnit (u : F11ˣ) :
      σ⁻¹ (psl211UnitPoint
        (psl211UnitPermOfStandardPairFixer σ hinf hzero u)) =
        psl211UnitPoint u := by
    rw [psl211UnitPoint_unitPermOfStandardPairFixer]
    simp
  simp only [PSL211TripleBlocksAtZero, Set.mem_setOf_eq,
    BoolSeq.rightAct]
  rw [hInv B, hinvInf, hinvZero, hinvUnit x, hinvUnit y, hinvUnit z]

theorem PSL211OrientedTripleBalanced_unitPerm
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) (x y z : F11ˣ) :
    PSL211OrientedTripleBalanced x y z ↔
      PSL211OrientedTripleBalanced
        (psl211UnitPermOfStandardPairFixer σ hinf hzero x)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero y)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero z) := by
  simp only [PSL211OrientedTripleBalanced]
  rw [← PSL211TripleBlocksAtInfinity_ncard_unitPerm σ hσ hinf hzero,
    ← PSL211TripleBlocksAtZero_ncard_unitPerm σ hσ hinf hzero]

theorem PSL211BalancedPartners_ncard_unitPerm
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) (x y : F11ˣ) :
    (PSL211BalancedPartners x y).ncard =
      (PSL211BalancedPartners
        (psl211UnitPermOfStandardPairFixer σ hinf hzero x)
        (psl211UnitPermOfStandardPairFixer σ hinf hzero y)).ncard := by
  let f := psl211UnitPermOfStandardPairFixer σ hinf hzero
  apply Set.ncard_congr (fun z _ => f z)
  · intro z hz
    rcases hz with ⟨hzx, hzy, hbal⟩
    exact ⟨fun h => hzx (f.injective h), fun h => hzy (f.injective h),
      (PSL211OrientedTripleBalanced_unitPerm σ hσ hinf hzero x y z).mp hbal⟩
  · intro a b _ _ h
    exact f.injective h
  · intro z hz
    refine ⟨f⁻¹ z, ?_, ?_⟩
    · rcases hz with ⟨hzx, hzy, hbal⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h
        apply hzx
        simpa [f] using congrArg f h
      · intro h
        apply hzy
        simpa [f] using congrArg f h
      · apply (PSL211OrientedTripleBalanced_unitPerm σ hσ hinf hzero
          x y (f⁻¹ z)).mpr
        simpa [f] using hbal
    · simp [f]

/-- The primitive step `8 = 2³` on `F₁₁ˣ`. -/
noncomputable def psl211CycleStep : F11ˣ := psl211UnitTwo ^ 3

theorem psl211CycleStep_sq_ne_one : psl211CycleStep ^ 2 ≠ 1 := by
  intro h
  have hv := congrArg (fun u : F11ˣ => (u : F11)) h
  norm_num [psl211CycleStep, psl211UnitTwo] at hv
  change ((64 : Nat) : F11) = ((1 : Nat) : F11) at hv
  rw [ZMod.natCast_eq_natCast_iff] at hv
  norm_num [Nat.ModEq] at hv

theorem psl211CycleStep_pow_two_order :
    orderOf (psl211CycleStep ^ 2) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply orderOf_eq_prime
  · apply Units.ext
    norm_num [psl211CycleStep, psl211UnitTwo, pow_succ]
    change ((1073741824 : Nat) : F11) = ((1 : Nat) : F11)
    rw [ZMod.natCast_eq_natCast_iff]
    norm_num [Nat.ModEq]
  · exact psl211CycleStep_sq_ne_one

theorem psl211CycleStep_pow_five_order :
    orderOf (psl211CycleStep ^ 5) = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · apply Units.ext
    norm_num [psl211CycleStep, psl211UnitTwo, pow_succ]
    change ((1073741824 : Nat) : F11) = ((1 : Nat) : F11)
    rw [ZMod.natCast_eq_natCast_iff]
    norm_num [Nat.ModEq]
  · intro h
    have hv := congrArg (fun u : F11ˣ => (u : F11)) h
    norm_num [psl211CycleStep, psl211UnitTwo, pow_succ] at hv
    change ((32768 : Nat) : F11) = ((1 : Nat) : F11) at hv
    rw [ZMod.natCast_eq_natCast_iff] at hv
    norm_num [Nat.ModEq] at hv

theorem psl211CycleStep_order : orderOf psl211CycleStep = 10 := by
  apply Nat.dvd_antisymm
  · simpa [ZMod.card_units] using
      (orderOf_dvd_card (x := psl211CycleStep))
  · have hfive : 5 ∣ orderOf psl211CycleStep := by
      rw [← psl211CycleStep_pow_two_order]
      exact orderOf_pow_dvd 2
    have htwo : 2 ∣ orderOf psl211CycleStep := by
      rw [← psl211CycleStep_pow_five_order]
      exact orderOf_pow_dvd 5
    exact (by norm_num : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd htwo hfive

theorem psl211CycleStep_generates (x : F11ˣ) :
    ∃ n : Nat, psl211CycleStep ^ n = x := by
  let P := Submonoid.powers psl211CycleStep
  have hcardP : Fintype.card P = 10 := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (finEquivPowers (isOfFinOrder_of_finite
        psl211CycleStep)).symm]
    simp [psl211CycleStep_order]
  have hcardU : Fintype.card F11ˣ = 10 := by
    rw [ZMod.card_units]
  have hsurj : Function.Surjective (fun y : P => (y : F11ˣ)) := by
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Subtype.val_injective, hcardP.trans hcardU.symm⟩).2
  obtain ⟨y, hy⟩ := hsurj x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff y.1 psl211CycleStep).mp y.2
  exact ⟨n, hn.trans hy⟩

/-- The square subgroup has the two expected cosets in `F₁₁ˣ`, represented by
`1` and the primitive step `8`. -/
theorem psl211Unit_square_or_square_mul_cycleStep (a : F11ˣ) :
    (∃ u : F11ˣ, u ^ 2 = a) ∨
      (∃ u : F11ˣ, u ^ 2 * psl211CycleStep = a) := by
  obtain ⟨n, hn⟩ := psl211CycleStep_generates a
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨psl211CycleStep ^ k, ?_⟩
    rw [← hn, hk]
    simp [pow_add, pow_two]
  · right
    refine ⟨psl211CycleStep ^ k, ?_⟩
    calc
      (psl211CycleStep ^ k) ^ 2 * psl211CycleStep =
          psl211CycleStep ^ (k + k) * psl211CycleStep := by
            rw [pow_two, pow_add]
      _ = psl211CycleStep ^ (2 * k) * psl211CycleStep := by rw [two_mul]
      _ = psl211CycleStep ^ (2 * k + 1) := by rw [pow_succ]
      _ = psl211CycleStep ^ n := by rw [hk]
      _ = a := hn

def PSL211CycleAdjacent (x y : F11ˣ) : Prop :=
  y = psl211CycleStep * x ∨ y = psl211CycleStep⁻¹ * x

/-- A structural automorphism theorem for a Cayley cycle. An automorphism is
determined by the image of `1` and one of the two orientations; no vertices
are enumerated. -/
theorem cycleEquiv_eq_mul_or_mul_inv {G : Type} [CommGroup G]
    (r : G) (hr2 : r ^ 2 ≠ 1) (hgen : ∀ x : G, ∃ n : Nat, r ^ n = x)
    (f : Equiv.Perm G)
    (hadj : ∀ x y,
      (y = r * x ∨ y = r⁻¹ * x) ↔
        (f y = r * f x ∨ f y = r⁻¹ * f x)) :
    ∃ a : G,
      (∀ x, f x = a * x) ∨ (∀ x, f x = a * x⁻¹) := by
  let a := f 1
  have hbase : r = r * 1 ∨ r = r⁻¹ * 1 := Or.inl (by simp)
  rcases (hadj 1 r).mp hbase with hforward | hbackward
  · have hfr : f r = a * r := by simpa [a, mul_comm] using hforward
    have hpow : ∀ n : Nat, f (r ^ n) = a * r ^ n := by
      apply Nat.twoStepInduction
      · simp [a]
      · simpa using hfr
      · intro n hn hn1
        have hedge : r ^ (n + 2) = r * r ^ (n + 1) ∨
            r ^ (n + 2) = r⁻¹ * r ^ (n + 1) := by
          left
          simp [pow_succ, mul_comm]
        rcases (hadj _ _).mp hedge with hnext | hprev
        · calc
            f (r ^ (n + 2)) = r * f (r ^ (n + 1)) := hnext
            _ = r * (a * r ^ (n + 1)) := by rw [hn1]
            _ = a * r ^ (n + 2) := by
              simp [pow_succ, mul_assoc, mul_comm]
        · exfalso
          have heq : f (r ^ (n + 2)) = f (r ^ n) := by
            calc
              f (r ^ (n + 2)) = r⁻¹ * f (r ^ (n + 1)) := hprev
              _ = r⁻¹ * (a * r ^ (n + 1)) := by rw [hn1]
              _ = a * r ^ n := by
                simp [pow_succ, mul_assoc, mul_comm]
              _ = f (r ^ n) := hn.symm
          have hpows : r ^ (n + 2) = r ^ n := f.injective heq
          apply hr2
          apply mul_left_cancel (a := r ^ n)
          simpa [pow_succ, mul_assoc] using hpows
    refine ⟨a, Or.inl ?_⟩
    intro x
    obtain ⟨n, rfl⟩ := hgen x
    exact hpow n
  · have hfr : f r = a * r⁻¹ := by simpa [a, mul_comm] using hbackward
    have hpow : ∀ n : Nat, f (r ^ n) = a * (r ^ n)⁻¹ := by
      apply Nat.twoStepInduction
      · simp [a]
      · simpa using hfr
      · intro n hn hn1
        have hedge : r ^ (n + 2) = r * r ^ (n + 1) ∨
            r ^ (n + 2) = r⁻¹ * r ^ (n + 1) := by
          left
          simp [pow_succ, mul_comm]
        rcases (hadj _ _).mp hedge with hnext | hprev
        · exfalso
          have heq : f (r ^ (n + 2)) = f (r ^ n) := by
            calc
              f (r ^ (n + 2)) = r * f (r ^ (n + 1)) := hnext
              _ = r * (a * (r ^ (n + 1))⁻¹) := by rw [hn1]
              _ = a * (r ^ n)⁻¹ := by
                simp [pow_succ, mul_assoc, mul_comm]
              _ = f (r ^ n) := hn.symm
          have hpows : r ^ (n + 2) = r ^ n := f.injective heq
          apply hr2
          apply mul_left_cancel (a := r ^ n)
          simpa [pow_succ, mul_assoc] using hpows
        · calc
            f (r ^ (n + 2)) = r⁻¹ * f (r ^ (n + 1)) := hprev
            _ = r⁻¹ * (a * (r ^ (n + 1))⁻¹) := by rw [hn1]
            _ = a * (r ^ (n + 2))⁻¹ := by
              simp [pow_succ, mul_assoc, mul_comm]
    refine ⟨a, Or.inr ?_⟩
    intro x
    obtain ⟨n, rfl⟩ := hgen x
    exact hpow n

/-- The local incidence calculation still needed for full rigidity: pairs with
two balanced partners must be exactly the edges of the multiplicative
ten-cycle generated by `8`. -/
def PSL211BalancedPartnerCycleLaw : Prop :=
  ∀ x y : F11ˣ,
    (PSL211BalancedPartners x y).ncard = 2 ↔
      PSL211CycleAdjacent x y

/-- Once the balanced-partner calculation is available, every standard-pair
relation automorphism is already forced into the dihedral normal form
`x ↦ a*x` or `x ↦ a/x`. -/
theorem PSL211StandardPairFixer_unitPerm_cycle_form
    (hcycle : PSL211BalancedPartnerCycleLaw)
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) :
    ∃ a : F11ˣ,
      (∀ x, psl211UnitPermOfStandardPairFixer σ hinf hzero x = a * x) ∨
      (∀ x, psl211UnitPermOfStandardPairFixer σ hinf hzero x = a * x⁻¹) := by
  let f := psl211UnitPermOfStandardPairFixer σ hinf hzero
  apply cycleEquiv_eq_mul_or_mul_inv psl211CycleStep
    psl211CycleStep_sq_ne_one psl211CycleStep_generates f
  intro x y
  calc
    (y = psl211CycleStep * x ∨ y = psl211CycleStep⁻¹ * x) ↔
        PSL211CycleAdjacent x y := Iff.rfl
    _ ↔ (PSL211BalancedPartners x y).ncard = 2 := (hcycle x y).symm
    _ ↔ (PSL211BalancedPartners (f x) (f y)).ncard = 2 := by
      rw [PSL211BalancedPartners_ncard_unitPerm σ hσ hinf hzero]
    _ ↔ PSL211CycleAdjacent (f x) (f y) := hcycle (f x) (f y)
    _ ↔ (f y = psl211CycleStep * f x ∨
        f y = psl211CycleStep⁻¹ * f x) := Iff.rfl

/-- A standard-pair fixer whose affine action is multiplication by a square is
literally the corresponding named square dilation. -/
theorem standardPairFixer_mem_of_unitPerm_square_mul
    (σ : Equiv.Perm (Fin 12))
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0))
    (u : F11ˣ)
    (hmul : ∀ x,
      psl211UnitPermOfStandardPairFixer σ hinf hzero x = u ^ 2 * x) :
    σ ∈ PSL211Degree12Natural := by
  let δ := psl211Relabel (psl211SquareDilation u)
  have hσδ : σ = δ := by
    apply Equiv.ext
    intro i
    let z := psl211LineEquivFin12.symm i
    have hi : psl211LineEquivFin12 z = i := by simp [z]
    rw [← hi]
    rcases z with _ | x
    · simpa [δ, psl211Relabel, psl211SquareDilation,
        ProjectivePGL.relabel, ProjectivePGL.dilation] using hinf
    · by_cases hx : x = 0
      · subst x
        simpa [δ, psl211Relabel, psl211SquareDilation,
          ProjectivePGL.relabel, ProjectivePGL.dilation] using hzero
      · let ux : F11ˣ := Units.mk0 x hx
        have hp := psl211UnitPoint_unitPermOfStandardPairFixer
          σ hinf hzero ux
        rw [hmul ux] at hp
        calc
          σ (psl211LineEquivFin12 (some x)) =
              psl211UnitPoint (u ^ 2 * ux) := hp.symm
          _ = δ (psl211LineEquivFin12 (some x)) := by
            simp only [δ, ux, psl211UnitPoint, psl211Relabel,
              psl211SquareDilation, ProjectivePGL.relabel,
              ProjectivePGL.dilation, Equiv.trans_apply,
              Equiv.symm_apply_apply, Equiv.optionCongr_apply,
              Units.val_mul, Units.val_pow_eq_pow_val]
            rfl
  rw [hσδ]
  exact PSL211Degree12Natural_squareDilation_mem u

/-- After the cycle reconstruction, only three explicit non-PSL affine forms
remain: nonsquare multiplication and the two inversion cosets. -/
theorem PSL211StandardPairFixer_mem_or_three_bad_forms
    (hcycle : PSL211BalancedPartnerCycleLaw)
    (σ : Equiv.Perm (Fin 12))
    (hσ : σ ∈ relationStabilizer PSL211SixSubsetOrbit)
    (hinf : σ (psl211LineEquivFin12 none) =
      psl211LineEquivFin12 none)
    (hzero : σ (psl211LineEquivFin12 (some 0)) =
      psl211LineEquivFin12 (some 0)) :
    σ ∈ PSL211Degree12Natural ∨
      (∃ u : F11ˣ, ∀ x,
        psl211UnitPermOfStandardPairFixer σ hinf hzero x =
          u ^ 2 * psl211CycleStep * x) ∨
      (∃ u : F11ˣ, ∀ x,
        psl211UnitPermOfStandardPairFixer σ hinf hzero x =
          u ^ 2 * x⁻¹) ∨
      (∃ u : F11ˣ, ∀ x,
        psl211UnitPermOfStandardPairFixer σ hinf hzero x =
          u ^ 2 * psl211CycleStep * x⁻¹) := by
  obtain ⟨a, hmul | hinv⟩ :=
    PSL211StandardPairFixer_unitPerm_cycle_form hcycle σ hσ hinf hzero
  · rcases psl211Unit_square_or_square_mul_cycleStep a with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      apply standardPairFixer_mem_of_unitPerm_square_mul σ hinf hzero u
      intro x
      rw [hmul x, hu]
    · right
      left
      refine ⟨u, ?_⟩
      intro x
      rw [hmul x, ← hu]
  · rcases psl211Unit_square_or_square_mul_cycleStep a with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · right
      right
      left
      refine ⟨u, ?_⟩
      intro x
      rw [hinv x, hu]
    · right
      right
      right
      refine ⟨u, ?_⟩
      intro x
      rw [hinv x, ← hu]

/-- By two-transitivity, the reverse stabilizer inclusion reduces to relation
automorphisms fixing the standard ordered pair `(∞, 0)`. -/
theorem PSL211SixSubsetOrbit_stabilizer_le_of_standardPair_fixers
    (hfix : ∀ σ : Equiv.Perm (Fin 12),
      σ ∈ relationStabilizer PSL211SixSubsetOrbit →
      σ (psl211LineEquivFin12 none) = psl211LineEquivFin12 none →
      σ (psl211LineEquivFin12 (some 0)) =
        psl211LineEquivFin12 (some 0) →
      σ ∈ PSL211Degree12Natural) :
    relationStabilizer PSL211SixSubsetOrbit ≤ PSL211Degree12Natural := by
  intro σ hσ
  have hdistinct :
      σ (psl211LineEquivFin12 none) ≠
        σ (psl211LineEquivFin12 (some 0)) :=
    σ.injective.ne (by simp)
  obtain ⟨g, hg, hginf, hgzero⟩ := PSL211Degree12Natural_two_transitive
    (σ (psl211LineEquivFin12 none))
    (σ (psl211LineEquivFin12 (some 0)))
    (psl211LineEquivFin12 none)
    (psl211LineEquivFin12 (some 0)) hdistinct (by simp)
  let τ := g * σ
  have hgstab : g ∈ relationStabilizer PSL211SixSubsetOrbit :=
    PSL211Degree12Natural_le_sixSubsetOrbit_stabilizer hg
  have hτstab : τ ∈ relationStabilizer PSL211SixSubsetOrbit :=
    (relationStabilizer PSL211SixSubsetOrbit).mul_mem hgstab hσ
  have hτinf :
      τ (psl211LineEquivFin12 none) = psl211LineEquivFin12 none := by
    simpa [τ] using hginf
  have hτzero :
      τ (psl211LineEquivFin12 (some 0)) =
        psl211LineEquivFin12 (some 0) := by
    simpa [τ] using hgzero
  have hτ : τ ∈ PSL211Degree12Natural := hfix τ hτstab hτinf hτzero
  have hσeq : σ = g⁻¹ * τ := by
    simp [τ]
  rw [hσeq]
  exact PSL211Degree12Natural.mul_mem
    (PSL211Degree12Natural.inv_mem hg) hτ

/-- Exact local form of the unresolved reverse inclusion. -/
theorem PSL211SixSubsetOrbit_stabilizer_le_iff_standardPair_fixers :
    relationStabilizer PSL211SixSubsetOrbit ≤ PSL211Degree12Natural ↔
      ∀ σ : Equiv.Perm (Fin 12),
        σ ∈ relationStabilizer PSL211SixSubsetOrbit →
        σ (psl211LineEquivFin12 none) = psl211LineEquivFin12 none →
        σ (psl211LineEquivFin12 (some 0)) =
          psl211LineEquivFin12 (some 0) →
        σ ∈ PSL211Degree12Natural := by
  constructor
  · intro hle σ hσ _ _
    exact hle hσ
  · exact PSL211SixSubsetOrbit_stabilizer_le_of_standardPair_fixers

/-- The unique external boundary for the relation terminal. It is exactly the
reverse stabilizer inclusion, not a cardinality or group-recognition claim. -/
structure PSL211SixSubsetOrbitRigidityHypothesis : Prop where
  stabilizer_le :
    relationStabilizer PSL211SixSubsetOrbit ≤ PSL211Degree12Natural

/-- Inversion moves the literal audited seed because it exchanges `∞` and
`0`, exactly one of which belongs to the seed. -/
theorem PSL211AuditedSixSubsetSeed_inversion_ne :
    PSL211AuditedSixSubsetSeed.rightAct
      (psl211Relabel psl211Inversion) ≠
        PSL211AuditedSixSubsetSeed := by
  intro h
  have hpoint := congrFun h (psl211LineEquivFin12 none)
  simp [PSL211AuditedSixSubsetSeed, BoolSeq.rightAct, psl211Relabel,
    psl211Inversion, psl211InvPoint, ProjectivePGL.relabel] at hpoint

/-- Conjugating one explicit seed mover moves every row in the orbit. -/
theorem PSL211SixSubsetOrbit_moving :
    ∀ x ∈ PSL211SixSubsetOrbit, ∃ σ : Equiv.Perm (Fin 12),
      σ ∈ PSL211Degree12Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := hx
  let τ := psl211Relabel psl211Inversion
  let σ := g⁻¹ * τ * g
  have hτ : τ ∈ PSL211Degree12Natural :=
    PSL211Degree12Natural_inversion_mem
  have hσ : σ ∈ PSL211Degree12Natural :=
    PSL211Degree12Natural.mul_mem
      (PSL211Degree12Natural.mul_mem
        (PSL211Degree12Natural.inv_mem hg) hτ) hg
  have hmove :
      (PSL211AuditedSixSubsetSeed.rightAct g).rightAct σ ≠
        PSL211AuditedSixSubsetSeed.rightAct g := by
    intro hfixed
    apply PSL211AuditedSixSubsetSeed_inversion_ne
    have h := congrArg (fun y => y.rightAct g⁻¹) hfixed
    simpa [σ, τ, ← BoolSeq.rightAct_mul, mul_assoc] using h
  refine ⟨σ, hσ, ?_, hmove⟩
  intro hσone
  apply hmove
  rw [hσone]
  simp

theorem PSL211SixSubsetOrbit_exact_stabilizer
    (haudit : PSL211SixSubsetOrbitRigidityHypothesis) :
    relationStabilizer PSL211SixSubsetOrbit = PSL211Degree12Natural :=
  le_antisymm haudit.stabilizer_le
    PSL211Degree12Natural_le_sixSubsetOrbit_stabilizer

/-- The residual boundary is propositionally equivalent to the desired exact
same-ground stabilizer theorem. -/
theorem PSL211SixSubsetOrbitRigidityHypothesis_iff_exact_stabilizer :
    PSL211SixSubsetOrbitRigidityHypothesis ↔
      relationStabilizer PSL211SixSubsetOrbit = PSL211Degree12Natural := by
  constructor
  · exact PSL211SixSubsetOrbit_exact_stabilizer
  · intro h
    exact ⟨le_of_eq h⟩

/-- Equivalently, the residual boundary is precisely the standard-pair fixer
statement isolated above. -/
theorem PSL211SixSubsetOrbitRigidityHypothesis_iff_standardPair_fixers :
    PSL211SixSubsetOrbitRigidityHypothesis ↔
      ∀ σ : Equiv.Perm (Fin 12),
        σ ∈ relationStabilizer PSL211SixSubsetOrbit →
        σ (psl211LineEquivFin12 none) = psl211LineEquivFin12 none →
        σ (psl211LineEquivFin12 (some 0)) =
          psl211LineEquivFin12 (some 0) →
        σ ∈ PSL211Degree12Natural := by
  constructor
  · intro h
    exact PSL211SixSubsetOrbit_stabilizer_le_iff_standardPair_fixers.mp
      h.stabilizer_le
  · intro h
    exact ⟨PSL211SixSubsetOrbit_stabilizer_le_iff_standardPair_fixers.mpr h⟩

/-- Conditional degree-twelve closure, with no unrecorded classification claim. -/
theorem PSL211Degree12_noNoRepresentable_of_sixSubsetOrbitRigidity
    (haudit : PSL211SixSubsetOrbitRigidityHypothesis) :
    NoNoRepresentable PSL211Degree12Natural :=
  noNoRepresentable_of_moving_relation PSL211Degree12Natural
    PSL211SixSubsetOrbit (PSL211SixSubsetOrbit_exact_stabilizer haudit)
    PSL211SixSubsetOrbit_nonempty PSL211SixSubsetOrbit_moving

/-! ## ATLAS degree-eleven action checkpoint

ATLASRep returns `(2,10)(3,4)(5,9)(6,7)` and
`(1,2,11)(3,5,10)(6,8,9)` (one-based notation).  The terminal below uses the
audited nontrivial block orbit directly, so no separate point-transitivity input
or finite truth-table evaluation is needed.
-/

def psl211AtlasDegree11A : Equiv.Perm (Fin 11) :=
  Equiv.swap 1 9 * Equiv.swap 2 3 * Equiv.swap 4 8 * Equiv.swap 5 6

private def psl211ThreeCycle (a b c : Fin 11) : Equiv.Perm (Fin 11) :=
  Equiv.swap a b * Equiv.swap b c

def psl211AtlasDegree11B : Equiv.Perm (Fin 11) :=
  psl211ThreeCycle 0 1 10 * psl211ThreeCycle 2 4 9 *
    psl211ThreeCycle 5 7 8

/-- Same-ground explicit closure for the ATLAS exceptional degree-eleven
permutation representation of PSL(2,11). -/
def PSL211Degree11Atlas : Subgroup (Equiv.Perm (Fin 11)) :=
  Subgroup.closure ({psl211AtlasDegree11A, psl211AtlasDegree11B} :
    Set (Equiv.Perm (Fin 11)))

theorem psl211AtlasDegree11A_mem :
    psl211AtlasDegree11A ∈ PSL211Degree11Atlas :=
  Subgroup.subset_closure (by simp)

theorem psl211AtlasDegree11B_mem :
    psl211AtlasDegree11B ∈ PSL211Degree11Atlas :=
  Subgroup.subset_closure (by simp)

/-! ## Audited relation terminal for the exceptional degree-eleven action

The reproducible Sage audit `scripts/audit_psl211_atlas_degree11.py` uses the
two literal permutations above.  On subset weights one through five it finds
orbit-size lists
`11`; `55`; `55,110`; `55,110,165`; and `11,55,66,330`.
The smallest rigid single orbit is the eleven-element orbit of the weight-five
seed `{0,1,2,4,7}`.  This is also minimal among multi-weight orbit unions:
complementation covers weights six through ten, every nonconstant orbit has at
least eleven rows, and the two constant rows do not reduce a stabilizer.  Its
full same-ground stabilizer has order `660` and is the literal generator
closure.  Lean does not execute or trust that enumeration: the literal seed is
defined internally, while the two externally used results--orbit cardinal and
the reverse stabilizer inclusion--form one explicit boundary record.
-/

/-- Characteristic row of the audited biplane block `{0,1,2,4,7}`. -/
def PSL211Degree11ATLASFiveSubsetSeed : BoolSeq 11 := fun i =>
  decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7)

/-- The orbit relation of the audited seed under the literal ATLAS closure. -/
def PSL211Degree11ATLASFiveSubsetOrbit : Set (BoolSeq 11) :=
  {x | ∃ g : Equiv.Perm (Fin 11), g ∈ PSL211Degree11Atlas ∧
    x = PSL211Degree11ATLASFiveSubsetSeed.rightAct g}

theorem PSL211Degree11ATLASFiveSubsetOrbit_nonempty :
    PSL211Degree11ATLASFiveSubsetOrbit.Nonempty := by
  refine ⟨PSL211Degree11ATLASFiveSubsetSeed, 1,
    PSL211Degree11Atlas.one_mem, ?_⟩
  simp

/-- Orbit formation internally proves that the literal generator closure
preserves the relation; no external group-order identification is used. -/
theorem PSL211Degree11Atlas_le_fiveSubsetOrbit_stabilizer :
    PSL211Degree11Atlas ≤
      relationStabilizer PSL211Degree11ATLASFiveSubsetOrbit := by
  intro σ hσ x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * σ⁻¹, PSL211Degree11Atlas.mul_mem hg
      (PSL211Degree11Atlas.inv_mem hσ), ?_⟩
    have h := congrArg (fun y => y.rightAct σ⁻¹) hx
    simpa [← BoolSeq.rightAct_mul] using h
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * σ, PSL211Degree11Atlas.mul_mem hg hσ, ?_⟩
    exact BoolSeq.rightAct_mul _ _ _

/-- Exact external rigidity boundary.  The orbit cardinal pins the assertion to
the audited eleven-block orbit; `stabilizer_le` is the substantive
full-automorphism computation and is not inferred merely from equal orders. -/
structure PSL211Degree11ATLASFiveSubsetOrbitRigidityHypothesis : Prop where
  orbit_card : PSL211Degree11ATLASFiveSubsetOrbit.ncard = 11
  stabilizer_le :
    relationStabilizer PSL211Degree11ATLASFiveSubsetOrbit ≤
      PSL211Degree11Atlas

/-- Every row of the audited eleven-block orbit has an internal mover.  Given
`x = seed • g`, choose a distinct orbit row `y = seed • h`; then `g⁻¹h`
moves `x` to `y`.  This uses orbit algebra rather than point enumeration. -/
theorem PSL211Degree11ATLASFiveSubsetOrbit_moving
    (haudit : PSL211Degree11ATLASFiveSubsetOrbitRigidityHypothesis) :
    ∀ x ∈ PSL211Degree11ATLASFiveSubsetOrbit,
      ∃ σ : Equiv.Perm (Fin 11),
        σ ∈ PSL211Degree11Atlas ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({x} : Set (BoolSeq 11)))
    (t := PSL211Degree11ATLASFiveSubsetOrbit) (by
      rw [Set.ncard_singleton, haudit.orbit_card]
      norm_num)
  have hyne : y ≠ x := by simpa using hyx
  obtain ⟨g, hg, hxg⟩ := hx
  obtain ⟨h, hh, hyh⟩ := hy
  let σ := g⁻¹ * h
  have hσ : σ ∈ PSL211Degree11Atlas :=
    PSL211Degree11Atlas.mul_mem (PSL211Degree11Atlas.inv_mem hg) hh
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

theorem PSL211Degree11ATLASFiveSubsetOrbit_exact_stabilizer
    (haudit : PSL211Degree11ATLASFiveSubsetOrbitRigidityHypothesis) :
    relationStabilizer PSL211Degree11ATLASFiveSubsetOrbit =
      PSL211Degree11Atlas :=
  le_antisymm haudit.stabilizer_le
    PSL211Degree11Atlas_le_fiveSubsetOrbit_stabilizer

/-- Conditional no-no closure from the exact audited eleven-block relation. -/
theorem PSL211Degree11Atlas_noNoRepresentable_of_fiveSubsetOrbitRigidity
    (haudit : PSL211Degree11ATLASFiveSubsetOrbitRigidityHypothesis) :
    NoNoRepresentable PSL211Degree11Atlas :=
  noNoRepresentable_of_moving_relation PSL211Degree11Atlas
    PSL211Degree11ATLASFiveSubsetOrbit
    (PSL211Degree11ATLASFiveSubsetOrbit_exact_stabilizer haudit)
    PSL211Degree11ATLASFiveSubsetOrbit_nonempty
    (PSL211Degree11ATLASFiveSubsetOrbit_moving haudit)

/-- A standalone degree-eleven relation-action terminal, conditional only on
the isolated external relation-rigidity audit.  This action is not a DVS
exception. -/
theorem PSL211Degree11Atlas_actual_listed_terminal
    (haudit : PSL211Degree11ATLASFiveSubsetOrbitRigidityHypothesis) :
    Representable PSL211Degree11Atlas →
      NoNoRepresentable PSL211Degree11Atlas := by
  intro _
  exact PSL211Degree11Atlas_noNoRepresentable_of_fiveSubsetOrbitRigidity
    haudit

end
end BooleanQ2.DanusTransitive
