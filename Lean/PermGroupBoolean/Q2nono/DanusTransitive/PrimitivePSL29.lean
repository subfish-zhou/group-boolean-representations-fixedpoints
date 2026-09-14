import PermGroupBoolean.Q2nono.DanusTransitive.PrimitiveM10
import PermGroupBoolean.Q2nono.DanusTransitive.RelationTerminal

/-!
# The same-ground natural degree-ten action of PSL(2,9)

The group is defined intrinsically as the even part of the already constructed
fractional-linear action.  In particular this is not an identification by order.
A primitive multiplicative element of `F₉` gives an explicit odd projective
dilation; this proves that the parity kernel has relative index two.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusTransitive

open BoolSeq
noncomputable section

local instance : Fintype F9 := Fintype.ofFinite _
local instance : DecidableEq F9 := Classical.decEq _

/-- The authoritative same-ground natural action: the even fractional-linear
permutations of the exact `Fin 10` ground used by `PGL29Natural`. -/
noncomputable def PSL29Natural : Subgroup (Equiv.Perm (Fin 10)) :=
  PGL29Natural ⊓ alternatingGroup (Fin 10)

@[simp] theorem mem_PSL29Natural (g : Equiv.Perm (Fin 10)) :
    g ∈ PSL29Natural ↔ g ∈ PGL29Natural ∧ Equiv.Perm.sign g = 1 := by
  simp [PSL29Natural, Equiv.Perm.mem_alternatingGroup]

 theorem PSL29Natural_le_PGL29Natural : PSL29Natural ≤ PGL29Natural := inf_le_left
 theorem PSL29Natural_le_alternating :
    PSL29Natural ≤ alternatingGroup (Fin 10) := inf_le_right

/-- A chosen generator of the cyclic multiplicative group of `F₉`. -/
noncomputable def primitiveF9Unit : F9ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := F9ˣ))

 theorem primitiveF9Unit_zpowers : Subgroup.zpowers primitiveF9Unit = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  exact Classical.choose_spec (IsCyclic.exists_generator (α := F9ˣ)) u

 theorem primitiveF9Unit_order : orderOf primitiveF9Unit = 8 := by
  calc
    orderOf primitiveF9Unit = Nat.card ↥(Subgroup.zpowers primitiveF9Unit) :=
      (Nat.card_zpowers primitiveF9Unit).symm
    _ = Nat.card F9ˣ := by rw [primitiveF9Unit_zpowers]; simp
    _ = Nat.card F9 - 1 := Nat.card_units F9
    _ = 8 := by
      rw [GaloisField.card 3 2 (by decide)]
      norm_num [pow_succ]

private noncomputable def primitiveF9MulPerm : Equiv.Perm F9 :=
  { toFun := fun x => (primitiveF9Unit : F9) * x
    invFun := fun x => (↑primitiveF9Unit⁻¹ : F9) * x
    left_inv := by intro x; simp
    right_inv := by intro x; simp }

private theorem primitiveF9MulPerm_isCycle : primitiveF9MulPerm.IsCycle := by
  classical
  refine ⟨1, ?_, ?_⟩
  · intro h
    have hu : primitiveF9Unit = 1 := by
      apply Units.ext
      simpa [primitiveF9MulPerm] using h
    have ho := primitiveF9Unit_order
    rw [hu, orderOf_one] at ho
    norm_num [pow_succ] at ho
  · intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      subst y
      simp [primitiveF9MulPerm] at hy
    let u : F9ˣ := Units.mk0 y hy0
    have hu : u ∈ Subgroup.zpowers primitiveF9Unit := by
      rw [primitiveF9Unit_zpowers]
      trivial
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine ⟨i, ?_⟩
    have hpow : ∀ (j : ℤ) (x : F9),
        (primitiveF9MulPerm ^ j) x = ((primitiveF9Unit ^ j : F9ˣ) : F9) * x := by
      intro j
      induction j using Int.induction_on with
      | zero => intro x; simp
      | succ j ih =>
          intro x
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
          change (↑primitiveF9Unit ^ j : F9) * (↑primitiveF9Unit * x) = _
          rw [zpow_add_one]
          push_cast
          rw [zpow_natCast]
          ac_rfl
      | pred j ih =>
          intro x
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
          simp [primitiveF9MulPerm, zpow_sub_one, mul_assoc]
    rw [hpow, hi]
    simp [u]

private theorem primitiveF9MulPerm_support_card :
    primitiveF9MulPerm.support.card = 8 := by
  classical
  have hcompl : primitiveF9MulPerm.supportᶜ = {0} := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not,
      Finset.mem_singleton]
    change (primitiveF9Unit : F9) * x = x ↔ x = 0
    constructor
    · intro h
      by_contra hx
      have hu : (primitiveF9Unit : F9) = 1 := by
        apply mul_right_cancel₀ hx
        simpa using h
      have hu' : primitiveF9Unit = 1 := Units.ext hu
      have ho := primitiveF9Unit_order
      rw [hu', orderOf_one] at ho
      norm_num [pow_succ] at ho
    · rintro rfl
      simp
  have hc : primitiveF9MulPerm.supportᶜ.card = 1 := by simp [hcompl]
  have ht := Finset.card_add_card_compl primitiveF9MulPerm.support
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide), hc] at ht
  omega

 theorem primitiveF9MulPerm_sign : Equiv.Perm.sign primitiveF9MulPerm = -1 := by
  classical
  rw [primitiveF9MulPerm_isCycle.sign, primitiveF9MulPerm_support_card]
  norm_num [pow_succ]

/-- The primitive projective dilation, relabelled on the common `Fin 10` ground. -/
noncomputable def pgl29OddDilation : Equiv.Perm (Fin 10) :=
  pgl29Relabel (pgl29Dilation primitiveF9Unit)

 theorem pgl29OddDilation_mem : pgl29OddDilation ∈ PGL29Natural :=
  PGL29Natural_dilation_mem primitiveF9Unit

private theorem pgl29OddDilation_isCycle : pgl29OddDilation.IsCycle := by
  classical
  let e := pgl29LineEquivFin10
  refine ⟨e (some 1), ?_, ?_⟩
  · intro h
    have hu : primitiveF9Unit = 1 := by
      apply Units.ext
      have := congrArg e.symm h
      simpa [pgl29OddDilation, pgl29Relabel, pgl29Dilation, e] using this
    have ho := primitiveF9Unit_order
    rw [hu, orderOf_one] at ho
    norm_num [pow_succ] at ho
  · intro y hy
    let z := e.symm y
    have hyz : e z = y := by simp [z]
    rcases z with _ | x
    · exfalso
      apply hy
      rw [← hyz]
      simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation, e]
    · have hx0 : x ≠ 0 := by
        intro hx
        subst x
        apply hy
        rw [← hyz]
        simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation, e]
      let u : F9ˣ := Units.mk0 x hx0
      have hu : u ∈ Subgroup.zpowers primitiveF9Unit := by
        rw [primitiveF9Unit_zpowers]
        trivial
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hu
      refine ⟨i, ?_⟩
      have hpow : ∀ (j : ℤ) (w : PGL29ProjectiveLine),
          (pgl29OddDilation ^ j) (e w) =
            e (Equiv.optionCongr (primitiveF9MulPerm ^ j) w) := by
        intro j
        induction j using Int.induction_on with
        | zero => intro w; simp
        | succ j ih =>
            intro w
            rw [zpow_add_one, Equiv.Perm.mul_apply]
            rw [show pgl29OddDilation (e w) =
                e (Equiv.optionCongr primitiveF9MulPerm w) by
              rcases w with _ | w <;>
                simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation,
                  primitiveF9MulPerm, e]]
            rw [ih]
            rcases w with _ | w <;>
              simp [primitiveF9MulPerm, zpow_add_one, mul_assoc]
        | pred j ih =>
            intro w
            rw [zpow_sub_one, Equiv.Perm.mul_apply]
            rw [show pgl29OddDilation⁻¹ (e w) =
                e (Equiv.optionCongr primitiveF9MulPerm.symm w) by
              apply pgl29OddDilation.injective
              simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation,
                primitiveF9MulPerm, Equiv.optionCongr_symm, e]]
            rw [ih]
            rcases w with _ | w
            · simp [primitiveF9MulPerm, zpow_sub_one]
            · simp [primitiveF9MulPerm, zpow_sub_one]
              rw [← Equiv.optionCongr_symm]
              rfl
      rw [hpow]
      have hi' : ((primitiveF9Unit ^ i : F9ˣ) : F9) = x := by
        rw [hi]
        rfl
      change e (some ((primitiveF9MulPerm ^ i) 1)) = y
      have hp : (primitiveF9MulPerm ^ i) 1 = x := by
        have hall : ∀ (j : ℤ) (v : F9),
            (primitiveF9MulPerm ^ j) v =
              ((primitiveF9Unit ^ j : F9ˣ) : F9) * v := by
          intro j
          induction j using Int.induction_on with
          | zero => intro v; simp
          | succ j ih =>
              intro v
              rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
              change (↑primitiveF9Unit ^ j : F9) * (↑primitiveF9Unit * v) = _
              rw [zpow_add_one]
              push_cast
              rw [zpow_natCast]
              ac_rfl
          | pred j ih =>
              intro v
              rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
              simp [primitiveF9MulPerm, zpow_sub_one, mul_assoc]
        rw [hall, hi']
        simp
      rw [hp, hyz]

private theorem pgl29OddDilation_support_card : pgl29OddDilation.support.card = 8 := by
  classical
  let e := pgl29LineEquivFin10
  have hcompl : pgl29OddDilation.supportᶜ = {e none, e (some 0)} := by
    ext y
    let z := e.symm y
    have hyz : e z = y := by simp [z]
    rw [← hyz]
    rcases z with _ | x
    · simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation, e]
    · simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not,
        Finset.mem_insert, Finset.mem_singleton]
      rw [show pgl29OddDilation (e (some x)) =
          e (some ((primitiveF9Unit : F9) * x)) by
        simp [pgl29OddDilation, pgl29Relabel, pgl29Dilation, e]]
      change e (some ((primitiveF9Unit : F9) * x)) = e (some x) ↔ _
      simp only [e.injective.eq_iff, Option.some.injEq, Option.some_ne_none,
        false_or]
      constructor
      · intro h
        by_contra hx
        have hu : primitiveF9Unit = 1 := by
          apply Units.ext
          apply mul_right_cancel₀ hx
          simpa using h
        have ho := primitiveF9Unit_order
        rw [hu, orderOf_one] at ho
        norm_num [pow_succ] at ho
      · rintro rfl
        simp
  have hc : pgl29OddDilation.supportᶜ.card = 2 := by
    rw [hcompl]
    simp [e]
  have ht := Finset.card_add_card_compl pgl29OddDilation.support
  rw [Fintype.card_fin, hc] at ht
  omega

 theorem pgl29OddDilation_sign : Equiv.Perm.sign pgl29OddDilation = -1 := by
  rw [pgl29OddDilation_isCycle.sign, pgl29OddDilation_support_card]
  norm_num [pow_succ]

 theorem pgl29OddDilation_not_mem_alternating :
    pgl29OddDilation ∉ alternatingGroup (Fin 10) := by
  rw [Equiv.Perm.mem_alternatingGroup, pgl29OddDilation_sign]
  norm_num [pow_succ]

 theorem pgl29OddDilation_not_mem_PSL29Natural : pgl29OddDilation ∉ PSL29Natural := by
  rw [mem_PSL29Natural, pgl29OddDilation_sign]
  simp

/-- Sign restricted to the named fractional-linear subgroup. -/
noncomputable def PGL29Sign : PGL29Natural →* ℤˣ :=
  Equiv.Perm.sign.comp PGL29Natural.subtype

 theorem PGL29Sign_surjective : Function.Surjective PGL29Sign := by
  intro z
  rcases Int.units_eq_one_or z with rfl | rfl
  · exact ⟨1, by simp [PGL29Sign]⟩
  · exact ⟨⟨pgl29OddDilation, pgl29OddDilation_mem⟩, by
      simp [PGL29Sign, pgl29OddDilation_sign]⟩

 theorem PGL29Sign_ker_index : PGL29Sign.ker.index = 2 := by
  rw [Subgroup.index_ker]
  have hrange : PGL29Sign.range = ⊤ := MonoidHom.range_eq_top.mpr PGL29Sign_surjective
  rw [hrange]
  norm_num [pow_succ]

/-- The kernel of restricted sign is definitionally the same collection of
permutations as `PSL29Natural`. -/
noncomputable def PSL29NaturalEquivSignKer : PSL29Natural ≃ PGL29Sign.ker where
  toFun g := ⟨⟨g.1, g.2.1⟩, by simpa [PGL29Sign] using g.2.2⟩
  invFun g := ⟨g.1.1, g.1.2, by
    change Equiv.Perm.sign g.1.1 = 1
    exact g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The named even subgroup has relative index two in the named PGL action. -/
theorem PGL29Natural_card_eq_two_mul_PSL29Natural :
    Nat.card PGL29Natural = 2 * Nat.card PSL29Natural := by
  have h := PGL29Sign.ker.index_mul_card
  rw [PGL29Sign_ker_index] at h
  have hc := Nat.card_congr PSL29NaturalEquivSignKer
  omega

/-- The order information needed by the terminal: `360` divides the actual named
group, obtained from sharp ordered-triple divisibility and the parity kernel. -/
theorem PSL29Natural_card_dvd_360 : 360 ∣ Nat.card PSL29Natural := by
  obtain ⟨k, hk⟩ := PGL29Natural_card_dvd_720
  refine ⟨k, ?_⟩
  rw [PGL29Natural_card_eq_two_mul_PSL29Natural] at hk
  omega

/-- Consequently the ambient index divides `10!/360 = 10080`. -/
theorem PSL29Natural_index_dvd_10080 : PSL29Natural.index ∣ 10080 := by
  obtain ⟨k, hk⟩ := PSL29Natural_card_dvd_360
  have hperm : Nat.card (Equiv.Perm (Fin 10)) = 3628800 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    norm_num [Nat.factorial]
  have hg := PSL29Natural.card_mul_index
  rw [hperm, hk] at hg
  have hcancel : k * PSL29Natural.index = 10080 := by
    apply Nat.eq_of_mul_eq_mul_left (n := 360) (by norm_num)
    calc
      360 * (k * PSL29Natural.index) =
          (360 * k) * PSL29Natural.index := by ac_rfl
      _ = 3628800 := hg
      _ = 360 * 10080 := by norm_num
  exact ⟨k, by simpa [mul_comm] using hcancel.symm⟩

/-- Parity correction by a conjugate of the odd dilation proves transitivity of
the same-ground even subgroup. -/
theorem PSL29Natural_transitive (i j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 10), σ ∈ PSL29Natural ∧ σ i = j := by
  obtain ⟨g, hg, hgij⟩ := PGL29Natural_transitive i j
  by_cases heven : Equiv.Perm.sign g = 1
  · exact ⟨g, (mem_PSL29Natural g).mpr ⟨hg, heven⟩, hgij⟩
  · have hodd : Equiv.Perm.sign g = -1 :=
      (Int.units_eq_one_or _).resolve_left heven
    let p := pgl29LineEquivFin10 none
    obtain ⟨a, ha, hapi⟩ := PGL29Natural_transitive p i
    let d := pgl29OddDilation
    let s := a * d * a⁻¹
    have hsG : s ∈ PGL29Natural :=
      PGL29Natural.mul_mem (PGL29Natural.mul_mem ha pgl29OddDilation_mem)
        (PGL29Natural.inv_mem ha)
    have hsfix : s i = i := by
      change a (d (a.symm i)) = i
      have haip : a.symm i = p := by
        apply a.injective
        simpa using hapi.symm
      rw [haip]
      simp [d, pgl29OddDilation, pgl29Relabel, pgl29Dilation, p, hapi]
    refine ⟨g * s, ?_, by simp [hsfix, hgij]⟩
    rw [mem_PSL29Natural]
    refine ⟨PGL29Natural.mul_mem hg hsG, ?_⟩
    simp [s, d, hodd, pgl29OddDilation_sign]

/-- The arithmetic majorant has exactly nine prime factors with multiplicity:
`10080 = 2^5 * 3^2 * 5 * 7`. -/
theorem factorMultiplicity_10080 : factorMultiplicity 10080 = 9 := by
  have h10080 : (10080 : Nat).factorization =
      Finsupp.single 2 5 + Finsupp.single 3 2 +
        Finsupp.single 5 1 + Finsupp.single 7 1 := by
    rw [show (10080 : Nat) = ((2 ^ 5 * 3 ^ 2) * 5 ^ 1) * 7 ^ 1 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  rw [factorMultiplicity, h10080]
  rw [Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_add_index (by simp) (by simp)]
  simp

/-- Arithmetic plateau: generic prime-factor descent gives exactly the
`Ω(10080) = 9` majorant. -/
theorem PSL29Natural_overgroup_rank_le_nine :
    factorMultiplicity PSL29Natural.index ≤ 9 := by
  calc
    factorMultiplicity PSL29Natural.index ≤ factorMultiplicity 10080 :=
      factorMultiplicity_le_of_dvd (subgroupIndex_ne_zero PSL29Natural)
        (by norm_num) PSL29Natural_index_dvd_10080
    _ = 9 := factorMultiplicity_10080

/-- The exact remaining sharpening needed to close the actual terminal.  Any
structural overgroup/triple-orientation argument improving the plateau by one
feeds directly into the already verified generic surgery theorem. -/
theorem PSL29_actual_listed_terminal_of_overgroup_rank_le_eight
    (hsharp : factorMultiplicity PSL29Natural.index ≤ 8) :
    Representable PSL29Natural → NoNoRepresentable PSL29Natural :=
  actual_listed_terminal_generic PSL29Natural PSL29Natural_transitive hsharp (by norm_num)

/-! ## The weight-three/weight-five orbit relation

`PSL(2,9)` has two 60-element orbits on three-subsets.  **A single such orbit is
not rigid**: its full automorphism group is `PΣL(2,9) ≅ S₆`, of order 720, and
Frobenius gives an explicit automorphism outside the named PSL.  Nor does using
the two triple colours repair this, since Frobenius preserves both colours.
Consequently no single-triple-orbit rigidity assertion is made below.

The audited replacement adjoins a 36-element orbit on five-subsets.  Weight
separates the two layers, and the only external boundary records the concrete
five-subset seed, its audited orbit size, and rigidity of the *combined*
relation.  A Sage audit found the conventional-coordinate seed `{0,1,2,3,4}`;
the record keeps the seed explicit because `pgl29LineEquivFin10` is a
noncomputable same-ground relabelling.  No finite enumeration is imported into
Lean.
-/

/-- The characteristic row of the standard unordered triple `{0,1,2}`. -/
def PSL29StandardThreeSubset : BoolSeq 10 := fun i => decide (i.1 < 3)

/-- One of the two PSL(2,9)-orbits on unordered three-subsets. -/
def PSL29ThreeSubsetOrbit : Set (BoolSeq 10) :=
  {x | ∃ g : Equiv.Perm (Fin 10), g ∈ PSL29Natural ∧
    x = PSL29StandardThreeSubset.rightAct g}

/-- The conventional-coordinate weight-five seed found by the external audit. -/
def PSL29AuditedFiveSubsetSeed : BoolSeq 10 := fun i => decide (i.1 < 5)

@[simp] theorem PSL29AuditedFiveSubsetSeed_weight :
    PSL29AuditedFiveSubsetSeed.lambda.card = 5 := by
  decide

/-- The PSL orbit of an arbitrary, explicitly supplied five-subset seed. -/
def PSL29FiveSubsetOrbit (seed5 : BoolSeq 10) : Set (BoolSeq 10) :=
  {x | ∃ g : Equiv.Perm (Fin 10), g ∈ PSL29Natural ∧ x = seed5.rightAct g}

/-- The two-layer relation used by the corrected terminal. -/
def PSL29ThreeFiveOrbitRelation (seed5 : BoolSeq 10) : Set (BoolSeq 10) :=
  PSL29ThreeSubsetOrbit ∪ PSL29FiveSubsetOrbit seed5

theorem PSL29ThreeSubsetOrbit_nonempty : PSL29ThreeSubsetOrbit.Nonempty := by
  refine ⟨PSL29StandardThreeSubset, 1, ?_, ?_⟩
  · exact PSL29Natural.one_mem
  · simp

/-- The triple orbit construction is internally PSL-invariant. -/
theorem PSL29Natural_le_threeSubsetOrbit_stabilizer :
    PSL29Natural ≤ relationStabilizer PSL29ThreeSubsetOrbit := by
  intro σ hσ x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * σ⁻¹, PSL29Natural.mul_mem hg (PSL29Natural.inv_mem hσ), ?_⟩
    have h := congrArg (fun y => y.rightAct σ⁻¹) hx
    simpa [← BoolSeq.rightAct_mul] using h
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * σ, PSL29Natural.mul_mem hg hσ, ?_⟩
    exact BoolSeq.rightAct_mul _ _ _

/-- The arbitrary-seed five-subset orbit is internally PSL-invariant. -/
theorem PSL29Natural_le_fiveSubsetOrbit_stabilizer (seed5 : BoolSeq 10) :
    PSL29Natural ≤ relationStabilizer (PSL29FiveSubsetOrbit seed5) := by
  intro σ hσ x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * σ⁻¹, PSL29Natural.mul_mem hg (PSL29Natural.inv_mem hσ), ?_⟩
    have h := congrArg (fun y => y.rightAct σ⁻¹) hx
    simpa [← BoolSeq.rightAct_mul] using h
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * σ, PSL29Natural.mul_mem hg hσ, ?_⟩
    exact BoolSeq.rightAct_mul _ _ _

/-- Hamming weight is three throughout the triple layer. -/
theorem PSL29ThreeSubsetOrbit_weight_three {x : BoolSeq 10}
    (hx : x ∈ PSL29ThreeSubsetOrbit) : x.lambda.card = 3 := by
  obtain ⟨g, hg, rfl⟩ := hx
  rw [BoolSeq.lambda_rightAct, Finset.card_map]
  decide

/-- Hamming weight is inherited from the supplied seed throughout the five layer. -/
theorem PSL29FiveSubsetOrbit_weight {seed5 x : BoolSeq 10}
    (hx : x ∈ PSL29FiveSubsetOrbit seed5) : x.lambda.card = seed5.lambda.card := by
  obtain ⟨g, hg, rfl⟩ := hx
  rw [BoolSeq.lambda_rightAct, Finset.card_map]

/-- PSL preserves the union because it preserves both weight layers. -/
theorem PSL29Natural_le_threeFiveOrbitRelation_stabilizer (seed5 : BoolSeq 10) :
    PSL29Natural ≤ relationStabilizer (PSL29ThreeFiveOrbitRelation seed5) := by
  intro σ hσ x
  change ((x.rightAct σ ∈ PSL29ThreeSubsetOrbit ∨
      x.rightAct σ ∈ PSL29FiveSubsetOrbit seed5) ↔
    (x ∈ PSL29ThreeSubsetOrbit ∨ x ∈ PSL29FiveSubsetOrbit seed5))
  rw [PSL29Natural_le_threeSubsetOrbit_stabilizer hσ x,
    PSL29Natural_le_fiveSubsetOrbit_stabilizer seed5 hσ x]

/-- The combined relation is nonempty, independently of the five-subset audit. -/
theorem PSL29ThreeFiveOrbitRelation_nonempty (seed5 : BoolSeq 10) :
    (PSL29ThreeFiveOrbitRelation seed5).Nonempty :=
  PSL29ThreeSubsetOrbit_nonempty.mono Set.subset_union_left

/-- The corrected and deliberately narrow external boundary.  `orbit_card` may
be discharged by a future proof rather than by importing an enumerator. -/
structure PSL29ThreeFiveOrbitRigidityHypothesis where
  seed5 : BoolSeq 10
  seed5_weight : seed5.lambda.card = 5
  orbit_card : (PSL29FiveSubsetOrbit seed5).ncard = 36
  stabilizer_le :
    relationStabilizer (PSL29ThreeFiveOrbitRelation seed5) ≤ PSL29Natural

/-- Weight 3 and weight 5 make the two relation layers disjoint. -/
theorem PSL29ThreeFiveOrbitRelation_layers_disjoint
    (hdesign : PSL29ThreeFiveOrbitRigidityHypothesis) :
    Disjoint PSL29ThreeSubsetOrbit (PSL29FiveSubsetOrbit hdesign.seed5) := by
  rw [Set.disjoint_left]
  intro x hx3 hx5
  have h3 := PSL29ThreeSubsetOrbit_weight_three hx3
  have h5 := PSL29FiveSubsetOrbit_weight hx5
  rw [hdesign.seed5_weight] at h5
  omega

/-- Every block row in the triple orbit is moved by a nonidentity PSL element. -/
theorem PSL29ThreeSubsetOrbit_moving :
    ∀ x ∈ PSL29ThreeSubsetOrbit, ∃ σ : Equiv.Perm (Fin 10),
      σ ∈ PSL29Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := hx
  let i : Fin 10 := g.symm 3
  let j : Fin 10 := g.symm 0
  have hij : i ≠ j := by
    intro h
    have h' := congrArg g h
    have : (3 : Fin 10) = 0 := by simpa [i, j] using h'
    omega
  obtain ⟨σ, hσ, hσij⟩ := PSL29Natural_transitive i j
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro hσone
    subst σ
    simp at hσij
    exact hij hσij
  · intro hfixed
    have hval := congrFun hfixed i
    change PSL29StandardThreeSubset (g (σ i)) =
      PSL29StandardThreeSubset (g i) at hval
    rw [hσij] at hval
    norm_num [PSL29StandardThreeSubset, i, j] at hval

/-- A weight-five seed has both a true and a false coordinate; transitivity
therefore moves every row in its orbit. -/
theorem PSL29FiveSubsetOrbit_moving (seed5 : BoolSeq 10)
    (hweight : seed5.lambda.card = 5) :
    ∀ x ∈ PSL29FiveSubsetOrbit seed5, ∃ σ : Equiv.Perm (Fin 10),
      σ ∈ PSL29Natural ∧ σ ≠ 1 ∧ x.rightAct σ ≠ x := by
  have hcomp : seed5.lambdaᶜ.card = 5 := by
    have hcard := Finset.card_add_card_compl seed5.lambda
    rw [hweight, Fintype.card_fin] at hcard
    omega
  obtain ⟨a, ha⟩ : seed5.lambda.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : seed5.lambdaᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hat : seed5 a = true := (BoolSeq.mem_lambda seed5 a).mp ha
  have hbnot : b ∉ seed5.lambda := by simpa using hb
  have hbf : seed5 b = false := by
    cases h : seed5 b <;> simp_all [BoolSeq.mem_lambda]
  intro x hx
  obtain ⟨g, hg, rfl⟩ := hx
  let i : Fin 10 := g.symm b
  let j : Fin 10 := g.symm a
  have hij : i ≠ j := by
    intro hij
    have hab : b = a := by simpa [i, j] using congrArg g hij
    subst b
    simp [hat] at hbf
  obtain ⟨σ, hσ, hσij⟩ := PSL29Natural_transitive i j
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro hσone
    subst σ
    simp at hσij
    exact hij hσij
  · intro hfixed
    have hval := congrFun hfixed i
    change seed5 (g (σ i)) = seed5 (g i) at hval
    rw [hσij] at hval
    simp [i, j, hat, hbf] at hval

/-- Every row of the audited combined relation has an internal mover. -/
theorem PSL29ThreeFiveOrbitRelation_moving
    (hdesign : PSL29ThreeFiveOrbitRigidityHypothesis) :
    ∀ x ∈ PSL29ThreeFiveOrbitRelation hdesign.seed5,
      ∃ σ : Equiv.Perm (Fin 10), σ ∈ PSL29Natural ∧ σ ≠ 1 ∧
        x.rightAct σ ≠ x := by
  intro x hx
  rcases hx with hx | hx
  · exact PSL29ThreeSubsetOrbit_moving x hx
  · exact PSL29FiveSubsetOrbit_moving hdesign.seed5 hdesign.seed5_weight x hx

/-- The combined relation has exactly the named PSL stabilizer. -/
theorem PSL29ThreeFiveOrbit_exact_stabilizer
    (hdesign : PSL29ThreeFiveOrbitRigidityHypothesis) :
    relationStabilizer (PSL29ThreeFiveOrbitRelation hdesign.seed5) =
      PSL29Natural := by
  exact le_antisymm hdesign.stabilizer_le
    (PSL29Natural_le_threeFiveOrbitRelation_stabilizer hdesign.seed5)

/-- Conditional no-no closure from the audited 60+36 block relation. -/
theorem PSL29_noNoRepresentable_of_threeFiveOrbitRigidity
    (hdesign : PSL29ThreeFiveOrbitRigidityHypothesis) :
    NoNoRepresentable PSL29Natural := by
  exact noNoRepresentable_of_moving_relation PSL29Natural
    (PSL29ThreeFiveOrbitRelation hdesign.seed5)
    (PSL29ThreeFiveOrbit_exact_stabilizer hdesign)
    (PSL29ThreeFiveOrbitRelation_nonempty hdesign.seed5)
    (PSL29ThreeFiveOrbitRelation_moving hdesign)

/-- A standalone named terminal, conditional only on the audited combined
weight-three/weight-five relation certificate. -/
theorem PSL29_actual_listed_terminal
    (hdesign : PSL29ThreeFiveOrbitRigidityHypothesis) :
    Representable PSL29Natural → NoNoRepresentable PSL29Natural := by
  intro _
  exact PSL29_noNoRepresentable_of_threeFiveOrbitRigidity hdesign

end
end BooleanQ2.DanusTransitive
