import PermGroupBoolean.Next.RefinedSourceQuotient

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm SameOrbit)
open RefinedCoabelianFPF
open RefinedTernary (Source SourceOrbit sourceSetoid sourceClass sourceClass_eq_iff)

namespace NormalizerTernary

variable {n : ℕ}

def normalizerEnvelope (g : BoolSeq n → BoolSeq n) : Subgroup (Perm n) :=
  envelope g ⊓ (Sym g).normalizer

theorem normalizerEnvelope_le_envelope (g : BoolSeq n → BoolSeq n) :
    normalizerEnvelope g ≤ envelope g := inf_le_left

theorem sym_le_normalizerEnvelope (g : BoolSeq n → BoolSeq n) :
    Sym g ≤ normalizerEnvelope g :=
  le_inf (sym_le_envelope g) Subgroup.le_normalizer

abbrev NormalizerSubgroup (g : BoolSeq n → BoolSeq n) :=
  (Sym g).subgroupOf (normalizerEnvelope g)

instance normalizerSubgroup_normal (g : BoolSeq n → BoolSeq n) :
    (NormalizerSubgroup g).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer
    (sym_le_normalizerEnvelope g)).mpr inf_le_right

abbrev NormalizerQuotient (g : BoolSeq n → BoolSeq n) :=
  (normalizerEnvelope g) ⧸ NormalizerSubgroup g

theorem normalizerEnvelope_subgroupOf (g : BoolSeq n → BoolSeq n) :
    (normalizerEnvelope g).subgroupOf (envelope g) =
      (RefinedTernary.ActualSubgroup g).normalizer := by
  rw [← Subgroup.subgroupOf_normalizer_eq (sym_le_envelope g)]
  ext σ
  exact ⟨fun h => h.2, fun h => ⟨σ.property, h⟩⟩

def sourceAct (g : BoolSeq n → BoolSeq n) (σ : normalizerEnvelope g)
    (A : Source g) : Source g :=
  RefinedTernary.sourceAct g
    (Subgroup.inclusion (normalizerEnvelope_le_envelope g) σ) A

@[simp] theorem sourceAct_one (g : BoolSeq n → BoolSeq n) (A : Source g) :
    sourceAct g 1 A = A := by
  exact RefinedTernary.sourceAct_one g A

theorem sourceAct_mul (g : BoolSeq n → BoolSeq n) (σ τ : normalizerEnvelope g)
    (A : Source g) : sourceAct g (σ * τ) A = sourceAct g σ (sourceAct g τ A) := by
  exact RefinedTernary.sourceAct_mul g
    (Subgroup.inclusion (normalizerEnvelope_le_envelope g) σ)
    (Subgroup.inclusion (normalizerEnvelope_le_envelope g) τ) A

theorem sourceAct_respects (g : BoolSeq n → BoolSeq n) (σ : normalizerEnvelope g)
    {A B : Source g} (h : SameOrbit (Sym g) A.val B.val) :
    SameOrbit (Sym g) (sourceAct g σ A).val (sourceAct g σ B).val := by
  obtain ⟨τ, hτ, hEq⟩ := h
  let t : normalizerEnvelope g := ⟨τ, sym_le_normalizerEnvelope g hτ⟩
  have ht : σ * t * σ⁻¹ ∈ NormalizerSubgroup g :=
    (normalizerSubgroup_normal g).conj_mem t hτ σ
  refine ⟨σ.val * τ * σ.val⁻¹, ht, ?_⟩
  change (A.val.rightAct σ.val⁻¹).rightAct (σ.val * τ * σ.val⁻¹) =
    B.val.rightAct σ.val⁻¹
  rw [← BoolSeq.rightAct_mul]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]
  rw [BoolSeq.rightAct_mul, hEq]

def orbitAct (g : BoolSeq n → BoolSeq n) (σ : normalizerEnvelope g) :
    SourceOrbit g → SourceOrbit g :=
  Quotient.map (sa := sourceSetoid g) (sb := sourceSetoid g)
    (sourceAct g σ) (fun {_ _} h => sourceAct_respects g σ h)

@[simp] theorem orbitAct_class (g : BoolSeq n → BoolSeq n)
    (σ : normalizerEnvelope g) (A : Source g) :
    orbitAct g σ (sourceClass g A) = sourceClass g (sourceAct g σ A) := rfl

@[simp] theorem orbitAct_one (g : BoolSeq n → BoolSeq n) (q : SourceOrbit g) :
    orbitAct g 1 q = q := by
  induction q using Quotient.inductionOn with
  | h A =>
    change sourceClass g (sourceAct g 1 A) = sourceClass g A
    rw [sourceAct_one]

theorem orbitAct_mul (g : BoolSeq n → BoolSeq n) (σ τ : normalizerEnvelope g)
    (q : SourceOrbit g) : orbitAct g (σ * τ) q = orbitAct g σ (orbitAct g τ q) := by
  induction q using Quotient.inductionOn with
  | h A => exact congrArg (sourceClass g) (sourceAct_mul g σ τ A)

def sourceAction (g : BoolSeq n → BoolSeq n) :
    normalizerEnvelope g →* Equiv.Perm (SourceOrbit g) where
  toFun σ :=
    { toFun := orbitAct g σ
      invFun := orbitAct g σ⁻¹
      left_inv := fun q => by rw [← orbitAct_mul, inv_mul_cancel, orbitAct_one]
      right_inv := fun q => by rw [← orbitAct_mul, mul_inv_cancel, orbitAct_one] }
  map_one' := Equiv.Perm.ext (orbitAct_one g)
  map_mul' σ τ := Equiv.Perm.ext (orbitAct_mul g σ τ)

@[simp] theorem sourceAction_class (g : BoolSeq n → BoolSeq n)
    (σ : normalizerEnvelope g) (A : Source g) :
    sourceAction g σ (sourceClass g A) = sourceClass g (sourceAct g σ A) := rfl

theorem sourceAction_eq_one_iff (g : BoolSeq n → BoolSeq n) (σ : normalizerEnvelope g) :
    sourceAction g σ = 1 ↔ σ.val ∈ Sym g := by
  constructor
  · intro h
    have hinv : σ.val⁻¹ ∈ Sym g := by
      apply orbit_kernel ((envelope g).inv_mem σ.property.1)
      intro A hA
      have heq := Equiv.congr_fun h (sourceClass g ⟨A, hA⟩)
      have horb : SameOrbit (Sym g) (A.rightAct σ.val⁻¹) A :=
        (sourceClass_eq_iff g _ _).mp heq
      obtain ⟨τ, hτ, hEq⟩ := horb.symm
      exact ⟨τ, hτ, hEq.symm⟩
    simpa only [inv_inv] using (Sym g).inv_mem hinv
  · intro h
    apply Equiv.Perm.ext
    intro q
    induction q using Quotient.inductionOn with
    | h A =>
      apply Quotient.sound
      exact SameOrbit.symm ⟨σ.val⁻¹, (Sym g).inv_mem h, rfl⟩

theorem sourceAction_ker (g : BoolSeq n → BoolSeq n) :
    (sourceAction g).ker = NormalizerSubgroup g := by
  ext σ
  exact sourceAction_eq_one_iff g σ

def quotientAction (g : BoolSeq n → BoolSeq n) :
    NormalizerQuotient g →* Equiv.Perm (SourceOrbit g) :=
  QuotientGroup.lift (NormalizerSubgroup g) (sourceAction g)
    (le_of_eq (sourceAction_ker g).symm)

@[simp] theorem quotientAction_mk (g : BoolSeq n → BoolSeq n) (σ : normalizerEnvelope g) :
    quotientAction g (QuotientGroup.mk' (NormalizerSubgroup g) σ) =
      sourceAction g σ := rfl

theorem quotientAction_injective (g : BoolSeq n → BoolSeq n) :
    Function.Injective (quotientAction g) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm
  · intro q hq
    change q = 1
    induction q using QuotientGroup.induction_on with
    | H σ =>
      apply (QuotientGroup.eq_one_iff σ).mpr
      exact (sourceAction_eq_one_iff g σ).mp hq
  · exact bot_le

theorem quotientAction_faithful (g : BoolSeq n → BoolSeq n) (q : NormalizerQuotient g)
    (h : ∀ x, quotientAction g q x = x) : q = 1 := by
  apply quotientAction_injective g
  rw [map_one]
  exact Equiv.Perm.ext h

def actionImage (g : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (SourceOrbit g)) :=
  (quotientAction g).range

end NormalizerTernary
