import PermGroupBoolean.Next.RefinedCoabelianFPF
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open CoabelianFPF (Perm SameOrbit act_cancel act_inv_cancel)
open RefinedCoabelianFPF

namespace RefinedTernary

variable {n : ℕ}

abbrev Source (g : BoolSeq n → BoolSeq n) := ↥(writable g)

instance sourceFinite (g : BoolSeq n → BoolSeq n) : Finite (Source g) :=
  inferInstanceAs (Finite {A : BoolSeq n // A ∈ writable g})

def sourceSetoid (g : BoolSeq n → BoolSeq n) : Setoid (Source g) where
  r A B := SameOrbit (Sym g) A.val B.val
  iseqv := ⟨fun A => SameOrbit.refl _ A.val,
    fun h => SameOrbit.symm h, fun h k => SameOrbit.trans h k⟩

abbrev SourceOrbit (g : BoolSeq n → BoolSeq n) := Quotient (sourceSetoid g)

noncomputable instance sourceOrbitFintype (g : BoolSeq n → BoolSeq n) :
    Fintype (SourceOrbit g) := by
  classical
  letI : Fintype (Source g) := Fintype.ofFinite _
  exact Quotient.fintype (sourceSetoid g)

def sourceClass (g : BoolSeq n → BoolSeq n) (A : Source g) : SourceOrbit g :=
  Quotient.mk _ A

theorem sourceClass_eq_iff (g : BoolSeq n → BoolSeq n) (A B : Source g) :
    sourceClass g A = sourceClass g B ↔ SameOrbit (Sym g) A.val B.val :=
  ⟨Quotient.exact, Quotient.sound (s := sourceSetoid g)⟩

/-- Inverting the coordinate permutation turns rightAct into a left action. -/
def sourceAct (g : BoolSeq n → BoolSeq n) (σ : envelope g)
    (A : Source g) : Source g :=
  ⟨A.val.rightAct (σ.val)⁻¹,
    (writable_invariant ((envelope g).inv_mem σ.property) A.val).mpr A.property⟩

@[simp] theorem sourceAct_one (g : BoolSeq n → BoolSeq n) (A : Source g) :
    sourceAct g 1 A = A := by
  apply Subtype.ext
  simp [sourceAct]

theorem sourceAct_mul (g : BoolSeq n → BoolSeq n) (σ τ : envelope g)
    (A : Source g) : sourceAct g (σ * τ) A = sourceAct g σ (sourceAct g τ A) := by
  apply Subtype.ext
  simp [sourceAct, mul_inv_rev, BoolSeq.rightAct_mul]

abbrev ActualSubgroup (g : BoolSeq n → BoolSeq n) :=
  (Sym g).subgroupOf (envelope g)

abbrev ActualQuotient (g : BoolSeq n → BoolSeq n) :=
  (envelope g) ⧸ ActualSubgroup g

section Normal

variable (g : BoolSeq n → BoolSeq n) [normal : (ActualSubgroup g).Normal]

theorem sourceAct_respects (σ : envelope g) {A B : Source g}
    (h : SameOrbit (Sym g) A.val B.val) :
    SameOrbit (Sym g) (sourceAct g σ A).val (sourceAct g σ B).val := by
  obtain ⟨τ, hτ, hEq⟩ := h
  let t : envelope g := ⟨τ, sym_le_envelope g hτ⟩
  have ht : σ * t * σ⁻¹ ∈ ActualSubgroup g := normal.conj_mem t hτ σ
  refine ⟨σ.val * τ * σ.val⁻¹, ht, ?_⟩
  change (A.val.rightAct σ.val⁻¹).rightAct (σ.val * τ * σ.val⁻¹) =
    B.val.rightAct σ.val⁻¹
  rw [← BoolSeq.rightAct_mul]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]
  rw [BoolSeq.rightAct_mul, hEq]

def orbitAct (σ : envelope g) : SourceOrbit g → SourceOrbit g :=
  Quotient.map (sa := sourceSetoid g) (sb := sourceSetoid g)
    (sourceAct g σ) (fun {_ _} h => sourceAct_respects g σ h)

@[simp] theorem orbitAct_class (σ : envelope g) (A : Source g) :
    orbitAct g σ (sourceClass g A) = sourceClass g (sourceAct g σ A) := rfl

@[simp] theorem orbitAct_one (q : SourceOrbit g) : orbitAct g 1 q = q := by
  induction q using Quotient.inductionOn with
  | h A =>
    change sourceClass g (sourceAct g 1 A) = sourceClass g A
    rw [sourceAct_one]

theorem orbitAct_mul (σ τ : envelope g) (q : SourceOrbit g) :
    orbitAct g (σ * τ) q = orbitAct g σ (orbitAct g τ q) := by
  induction q using Quotient.inductionOn with
  | h A => exact congrArg (sourceClass g) (sourceAct_mul g σ τ A)

def sourceAction : envelope g →* Equiv.Perm (SourceOrbit g) where
  toFun σ :=
    { toFun := orbitAct g σ
      invFun := orbitAct g σ⁻¹
      left_inv := fun q => by rw [← orbitAct_mul, inv_mul_cancel, orbitAct_one]
      right_inv := fun q => by rw [← orbitAct_mul, mul_inv_cancel, orbitAct_one] }
  map_one' := Equiv.Perm.ext (orbitAct_one g)
  map_mul' σ τ := Equiv.Perm.ext (orbitAct_mul g σ τ)

@[simp] theorem sourceAction_class (σ : envelope g) (A : Source g) :
    sourceAction g σ (sourceClass g A) = sourceClass g (sourceAct g σ A) := rfl

theorem sourceAction_eq_one_iff (σ : envelope g) :
    sourceAction g σ = 1 ↔ σ.val ∈ Sym g := by
  constructor
  · intro h
    have hinv : σ.val⁻¹ ∈ Sym g := by
      apply orbit_kernel ((envelope g).inv_mem σ.property)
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

theorem sourceAction_ker : (sourceAction g).ker = ActualSubgroup g := by
  ext σ
  exact sourceAction_eq_one_iff g σ

def quotientAction : ActualQuotient g →* Equiv.Perm (SourceOrbit g) :=
  QuotientGroup.lift (ActualSubgroup g) (sourceAction g)
    (le_of_eq (sourceAction_ker g).symm)

@[simp] theorem quotientAction_mk (σ : envelope g) :
    quotientAction g (QuotientGroup.mk' (ActualSubgroup g) σ) = sourceAction g σ := rfl

theorem quotientAction_injective : Function.Injective (quotientAction g) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm
  · intro q hq
    change q = 1
    induction q using QuotientGroup.induction_on with
    | H σ =>
      apply (QuotientGroup.eq_one_iff σ).mpr
      exact (sourceAction_eq_one_iff g σ).mp hq
  · exact bot_le

theorem quotientAction_faithful (q : ActualQuotient g)
    (h : ∀ x, quotientAction g q x = x) : q = 1 := by
  apply quotientAction_injective g
  rw [map_one]
  exact Equiv.Perm.ext h

def actionImage : Subgroup (Equiv.Perm (SourceOrbit g)) := (quotientAction g).range

end Normal
end RefinedTernary
