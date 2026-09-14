import PermGroupBoolean.Q2fpf.GroupSubdirectPhaseSeam
import PermGroupBoolean.Q2fpf.ProductDirectFPF
import Mathlib.GroupTheory.GroupAction.Transitive

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

structure RegularGoursatFibreProductData
    {m n : ℕ}
    (A : Subgroup (Perm m))
    (B : Subgroup (Perm n))
    (Q : Type*) [Fintype Q] [DecidableEq Q] [Group Q] where
  rootA : Fin m
  rootB : Fin n
  root_regular_A :
    ∀ p : Fin m, ∃! a : A, (a : Perm m) rootA = p
  root_regular_B :
    ∀ p : Fin n, ∃! b : B, (b : Perm n) rootB = p
  fA : BoolSeq m → BoolSeq m
  fB : BoolSeq n → BoolSeq n
  fA_fixedPointFree : FixedPointFree fA
  fB_fixedPointFree : FixedPointFree fB
  fA_symm : Sym fA = A
  fB_symm : Sym fB = B
  φ : A →* Q
  ψ : B →* Q
  φ_surjective : Function.Surjective φ
  ψ_surjective : Function.Surjective ψ

namespace RegularGoursatFibreProductData

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]

variable (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q)

theorem m_ne_zero
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    m ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) d.rootA.2)

theorem n_ne_zero
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) d.rootB.2)

noncomputable def rootMoverA (p : Fin m) : A :=
  Classical.choose (ExistsUnique.exists (d.root_regular_A p))

theorem rootMoverA_apply_root (p : Fin m) :
    ((d.rootMoverA p : A) : Perm m) d.rootA = p :=
  Classical.choose_spec (ExistsUnique.exists (d.root_regular_A p))

theorem rootMoverA_unique (p : Fin m) (a : A)
    (ha : (a : Perm m) d.rootA = p) :
    a = d.rootMoverA p := by
  rcases d.root_regular_A p with ⟨u, hu, huniq⟩
  have hr : (((d.rootMoverA p : A) : Perm m) d.rootA = p) := d.rootMoverA_apply_root p
  exact (huniq a ha).trans (huniq (d.rootMoverA p) hr).symm

theorem rootMoverA_mul_apply
    (α : Perm m) (hα : α ∈ A) (i : Fin m) :
    d.rootMoverA (α i) = (⟨α, hα⟩ : A) * d.rootMoverA i := by
  symm
  apply d.rootMoverA_unique (α i)
  simp [rootMoverA_apply_root, Equiv.Perm.mul_apply]

noncomputable def rootMoverB (p : Fin n) : B :=
  Classical.choose (ExistsUnique.exists (d.root_regular_B p))

theorem rootMoverB_apply_root (p : Fin n) :
    ((d.rootMoverB p : B) : Perm n) d.rootB = p :=
  Classical.choose_spec (ExistsUnique.exists (d.root_regular_B p))

theorem rootMoverB_unique (p : Fin n) (b : B)
    (hb : (b : Perm n) d.rootB = p) :
    b = d.rootMoverB p := by
  rcases d.root_regular_B p with ⟨u, hu, huniq⟩
  have hr : (((d.rootMoverB p : B) : Perm n) d.rootB = p) := d.rootMoverB_apply_root p
  exact (huniq b hb).trans (huniq (d.rootMoverB p) hr).symm

theorem rootMoverB_mul_apply
    (τ : Perm n) (hτ : τ ∈ B) (j : Fin n) :
    d.rootMoverB (τ j) = (⟨τ, hτ⟩ : B) * d.rootMoverB j := by
  symm
  apply d.rootMoverB_unique (τ j)
  simp [rootMoverB_apply_root, Equiv.Perm.mul_apply]

theorem left_pretransitive
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    MulAction.IsPretransitive A (Fin m) := by
  refine ⟨?_⟩
  intro i j
  rcases d.root_regular_A i with ⟨ai, hai, _⟩
  rcases d.root_regular_A j with ⟨aj, haj, _⟩
  refine ⟨aj * ai⁻¹, ?_⟩
  change (((aj * ai⁻¹ : A) : Perm m) i = j)
  have hai' : ((ai : Perm m)⁻¹) i = d.rootA := by
    have h := congrArg (fun t : Fin m => ((ai : Perm m)⁻¹) t) hai
    simpa using h.symm
  calc
    (((aj * ai⁻¹ : A) : Perm m) i)
        = ((aj : Perm m) (((ai : Perm m)⁻¹) i)) := by rfl
    _ = ((aj : Perm m) d.rootA) := by rw [hai']
    _ = j := haj

theorem right_pretransitive
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    MulAction.IsPretransitive B (Fin n) := by
  refine ⟨?_⟩
  intro i j
  rcases d.root_regular_B i with ⟨bi, hbi, _⟩
  rcases d.root_regular_B j with ⟨bj, hbj, _⟩
  refine ⟨bj * bi⁻¹, ?_⟩
  change (((bj * bi⁻¹ : B) : Perm n) i = j)
  have hbi' : ((bi : Perm n)⁻¹) i = d.rootB := by
    have h := congrArg (fun t : Fin n => ((bi : Perm n)⁻¹) t) hbi
    simpa using h.symm
  calc
    (((bj * bi⁻¹ : B) : Perm n) i)
        = ((bj : Perm n) (((bi : Perm n)⁻¹) i)) := by rfl
    _ = ((bj : Perm n) d.rootB) := by rw [hbi']
    _ = j := hbj

theorem left_isGMap
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    IsGMap A d.fA := by
  intro σ hσ x
  have hσsym : σ ∈ Sym d.fA := by simpa [d.fA_symm] using hσ
  exact hσsym x

theorem right_isGMap
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    IsGMap B d.fB := by
  intro τ hτ x
  have hτsym : τ ∈ Sym d.fB := by simpa [d.fB_symm] using hτ
  exact hτsym x

theorem image_one_eq_zero_or_one
    (f : BoolSeq m → BoolSeq m)
    [NeZero m]
    [MulAction.IsPretransitive (Sym f) (Fin m)] :
    f BoolSeq.one = BoolSeq.zero ∨ f BoolSeq.one = BoolSeq.one := by
  let z : BoolSeq m := f BoolSeq.one
  have hz_fixed : ∀ g : Sym f, z = z.rightAct (g : Perm m) := by
    intro g
    have hg := g.property BoolSeq.one
    simpa [z, BoolSeq.rightAct, BoolSeq.one] using hg
  have hconst : ∀ i j : Fin m, z i = z j := by
    intro i j
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := Sym f) i j
    have hi : z i = z ((g : Perm m) i) := congrFun (hz_fixed g) i
    have hgj : ((g : Perm m) i) = j := by simpa using hg
    calc
      z i = z ((g : Perm m) i) := hi
      _ = z j := by rw [hgj]
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  cases hz0 : z i0 with
  | false =>
      left
      funext i
      have hi : z i = z i0 := hconst i i0
      rw [hz0] at hi
      simpa [z, BoolSeq.zero] using hi
  | true =>
      right
      funext i
      have hi : z i = z i0 := hconst i i0
      rw [hz0] at hi
      simpa [z, BoolSeq.one] using hi

theorem fA_endpointSwap : EndpointSwap d.fA := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  have hTransA' : MulAction.IsPretransitive A (Fin m) := left_pretransitive d
  have hTransA : MulAction.IsPretransitive (Sym d.fA) (Fin m) := by
    rw [d.fA_symm]
    exact hTransA'
  letI : MulAction.IsPretransitive (Sym d.fA) (Fin m) := hTransA
  have h0_or_1 : d.fA BoolSeq.zero = BoolSeq.zero ∨ d.fA BoolSeq.zero = BoolSeq.one :=
    image_zero_eq_zero_or_one (f := d.fA)
  have h0 : d.fA BoolSeq.zero = BoolSeq.one := by
    rcases h0_or_1 with h0 | h1
    · exact False.elim (d.fA_fixedPointFree BoolSeq.zero h0)
    · exact h1
  have h1_or_0 : d.fA BoolSeq.one = BoolSeq.zero ∨ d.fA BoolSeq.one = BoolSeq.one :=
    image_one_eq_zero_or_one (f := d.fA)
  have h1 : d.fA BoolSeq.one = BoolSeq.zero := by
    rcases h1_or_0 with h10 | h11
    · exact h10
    · exact False.elim (d.fA_fixedPointFree BoolSeq.one h11)
  exact ⟨h0, h1⟩

theorem fB_endpointSwap : EndpointSwap d.fB := by
  haveI : NeZero n := ⟨n_ne_zero d⟩
  have hTransB' : MulAction.IsPretransitive B (Fin n) := right_pretransitive d
  have hTransB : MulAction.IsPretransitive (Sym d.fB) (Fin n) := by
    rw [d.fB_symm]
    exact hTransB'
  letI : MulAction.IsPretransitive (Sym d.fB) (Fin n) := hTransB
  have h0_or_1 : d.fB BoolSeq.zero = BoolSeq.zero ∨ d.fB BoolSeq.zero = BoolSeq.one :=
    image_zero_eq_zero_or_one (f := d.fB)
  have h0 : d.fB BoolSeq.zero = BoolSeq.one := by
    rcases h0_or_1 with h0 | h1
    · exact False.elim (d.fB_fixedPointFree BoolSeq.zero h0)
    · exact h1
  have h1_or_0 : d.fB BoolSeq.one = BoolSeq.zero ∨ d.fB BoolSeq.one = BoolSeq.one :=
    image_one_eq_zero_or_one (f := d.fB)
  have h1 : d.fB BoolSeq.one = BoolSeq.zero := by
    rcases h1_or_0 with h10 | h11
    · exact h10
    · exact False.elim (d.fB_fixedPointFree BoolSeq.one h11)
  exact ⟨h0, h1⟩

theorem blockDiagPerm_mul
    (α₁ α₂ : Perm m) (τ₁ τ₂ : Perm n) :
    blockDiagPerm (m := m) (n := n) α₁ τ₁ *
      blockDiagPerm (m := m) (n := n) α₂ τ₂ =
      blockDiagPerm (m := m) (n := n) (α₁ * α₂) (τ₁ * τ₂) := by
  apply blockDiagPerm_ext
  · intro i
    simp [Equiv.Perm.mul_apply]
  · intro j
    simp [Equiv.Perm.mul_apply]

noncomputable def target : Subgroup (Perm (m + n)) where
  carrier := {σ |
    ∃ α : Perm m, ∃ hα : α ∈ A,
      ∃ τ : Perm n, ∃ hτ : τ ∈ B,
        σ = blockDiagPerm (m := m) (n := n) α τ ∧
          d.φ ⟨α, hα⟩ = d.ψ ⟨τ, hτ⟩}
  one_mem' := by
    refine ⟨1, A.one_mem, 1, B.one_mem, ?_, ?_⟩
    · simpa using (blockDiagPerm_one_one (m := m) (n := n)).symm
    · change d.φ (1 : A) = d.ψ (1 : B)
      rw [d.φ.map_one, d.ψ.map_one]
  mul_mem' := by
    intro σ ρ hσ hρ
    rcases hσ with ⟨α₁, hα₁, τ₁, hτ₁, rfl, hphase₁⟩
    rcases hρ with ⟨α₂, hα₂, τ₂, hτ₂, rfl, hphase₂⟩
    refine ⟨α₁ * α₂, A.mul_mem hα₁ hα₂, τ₁ * τ₂, B.mul_mem hτ₁ hτ₂, ?_, ?_⟩
    · exact blockDiagPerm_mul α₁ α₂ τ₁ τ₂
    · calc
        d.φ ⟨α₁ * α₂, A.mul_mem hα₁ hα₂⟩
            = d.φ ⟨α₁, hα₁⟩ * d.φ ⟨α₂, hα₂⟩ := by
              exact d.φ.map_mul ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩
        _ = d.ψ ⟨τ₁, hτ₁⟩ * d.ψ ⟨τ₂, hτ₂⟩ := by simpa [hphase₁, hphase₂]
        _ = d.ψ ⟨τ₁ * τ₂, B.mul_mem hτ₁ hτ₂⟩ := by
              exact (d.ψ.map_mul ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩).symm
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨α, hα, τ, hτ, rfl, hphase⟩
    refine ⟨α⁻¹, A.inv_mem hα, τ⁻¹, B.inv_mem hτ, ?_, ?_⟩
    · exact blockDiagPerm_inv α τ
    · calc
        d.φ ⟨α⁻¹, A.inv_mem hα⟩ = (d.φ ⟨α, hα⟩)⁻¹ := by
          change d.φ ((⟨α, hα⟩ : A)⁻¹) = (d.φ ⟨α, hα⟩)⁻¹
          exact d.φ.map_inv ⟨α, hα⟩
        _ = (d.ψ ⟨τ, hτ⟩)⁻¹ := by simpa [hphase]
        _ = d.ψ ⟨τ⁻¹, B.inv_mem hτ⟩ := by
          change (d.ψ ⟨τ, hτ⟩)⁻¹ = d.ψ ((⟨τ, hτ⟩ : B)⁻¹)
          exact (d.ψ.map_inv ⟨τ, hτ⟩).symm

theorem mem_target_iff_phase_eq
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) :
    blockDiagPerm (m := m) (n := n) α τ ∈ d.target ↔
      d.φ ⟨α, hα⟩ = d.ψ ⟨τ, hτ⟩ := by
  constructor
  · intro hmem
    rcases hmem with ⟨α', hα', τ', hτ', hEq, hPhase⟩
    have hαeq : α' = α := by
      ext i
      have hAt := congrArg (fun p : Perm (m + n) => p (Fin.castAdd n i)) hEq
      simpa [blockDiagPerm_apply_castAdd] using (congrArg Fin.val hAt).symm
    have hτeq : τ' = τ := by
      ext j
      have hAt := congrArg (fun p : Perm (m + n) => p (Fin.natAdd m j)) hEq
      simpa [blockDiagPerm_apply_natAdd] using (congrArg Fin.val hAt).symm
    subst hαeq
    subst hτeq
    simpa using hPhase
  · intro hPhase
    exact ⟨α, hα, τ, hτ, rfl, hPhase⟩

theorem target_le_ambient :
    d.target ≤ A.blockDiag B := by
  intro σ hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl, _⟩
  rw [mem_blockDiag_iff]
  exact ⟨α, hα, τ, hτ, rfl⟩

noncomputable def sourceLeftRow (q : Q) : BoolSeq m :=
  fun i => decide ((d.φ (d.rootMoverA i))⁻¹ = q)

noncomputable def outputRightRow (q : Q) : BoolSeq n :=
  fun j => decide ((d.ψ (d.rootMoverB j))⁻¹ = q)

noncomputable def sourceRow (q : Q) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) (d.sourceLeftRow q) BoolSeq.one

noncomputable def outputRow (q : Q) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) BoolSeq.one (d.outputRightRow q)

theorem sourceLeftRow_true_at
    (q : Q) :
    ∃ i : Fin m, d.sourceLeftRow q i = true := by
  rcases d.φ_surjective q⁻¹ with ⟨a, ha⟩
  refine ⟨(a : Perm m) d.rootA, ?_⟩
  have hmover : d.rootMoverA ((a : Perm m) d.rootA) = a := by
    symm
    apply d.rootMoverA_unique
    simp
  simp [sourceLeftRow, hmover, ha]

theorem outputRightRow_true_at
    (q : Q) :
    ∃ j : Fin n, d.outputRightRow q j = true := by
  rcases d.ψ_surjective q⁻¹ with ⟨b, hb⟩
  refine ⟨(b : Perm n) d.rootB, ?_⟩
  have hmover : d.rootMoverB ((b : Perm n) d.rootB) = b := by
    symm
    apply d.rootMoverB_unique
    simp
  simp [outputRightRow, hmover, hb]

theorem sourceRow_injective : Function.Injective d.sourceRow := by
  intro q₁ q₂ hEq
  rcases d.sourceLeftRow_true_at q₁ with ⟨i, hi⟩
  have hleft := congrArg leftPart hEq
  have hval : d.sourceLeftRow q₁ i = d.sourceLeftRow q₂ i := by
    simpa [sourceRow] using congrFun hleft i
  have hq₂true : d.sourceLeftRow q₂ i = true := by simpa [hval] using hi
  have hq₁ : (d.φ (d.rootMoverA i))⁻¹ = q₁ := by
    exact decide_eq_true_iff.mp (by simpa [sourceLeftRow] using hi)
  have hq₂ : (d.φ (d.rootMoverA i))⁻¹ = q₂ := by
    exact decide_eq_true_iff.mp (by simpa [sourceLeftRow] using hq₂true)
  exact hq₁.symm.trans hq₂

theorem outputRow_injective : Function.Injective d.outputRow := by
  intro q₁ q₂ hEq
  rcases d.outputRightRow_true_at q₁ with ⟨j, hj⟩
  have hright := congrArg rightPart hEq
  have hval : d.outputRightRow q₁ j = d.outputRightRow q₂ j := by
    simpa [outputRow] using congrFun hright j
  have hq₂true : d.outputRightRow q₂ j = true := by simpa [hval] using hj
  have hq₁ : (d.ψ (d.rootMoverB j))⁻¹ = q₁ := by
    exact decide_eq_true_iff.mp (by simpa [outputRightRow] using hj)
  have hq₂ : (d.ψ (d.rootMoverB j))⁻¹ = q₂ := by
    exact decide_eq_true_iff.mp (by simpa [outputRightRow] using hq₂true)
  exact hq₁.symm.trans hq₂

theorem sourceRow_mixed
    (q : Q) :
    leftPart (d.sourceRow q) ≠ BoolSeq.zero ∧
      rightPart (d.sourceRow q) ≠ BoolSeq.zero := by
  haveI : NeZero n := ⟨n_ne_zero d⟩
  refine ⟨?_, ?_⟩
  · rcases d.sourceLeftRow_true_at q with ⟨i, hi⟩
    intro hzero
    have hi0 := congrFun hzero i
    simp [sourceRow] at hi0
    simpa [BoolSeq.zero] using hi0.symm.trans hi
  · simpa [sourceRow] using (one_ne_zero (m := n) : (BoolSeq.one : BoolSeq n) ≠ BoolSeq.zero)

theorem outputRightRow_ne_zero
    (q : Q) :
    d.outputRightRow q ≠ BoolSeq.zero := by
  rcases d.outputRightRow_true_at q with ⟨j, hj⟩
  intro hzero
  have hj0 := congrFun hzero j
  simpa [BoolSeq.zero] using hj0.symm.trans hj

theorem sourceLeftRow_rightAct
    (α : Perm m) (hα : α ∈ A) (q : Q) :
    (d.sourceLeftRow q).rightAct α =
      d.sourceLeftRow (q * d.φ ⟨α, hα⟩) := by
  funext i
  have hprop :
      ((d.φ (d.rootMoverA (α i)))⁻¹ = q) ↔
        ((d.φ (d.rootMoverA i))⁻¹ = q * d.φ ⟨α, hα⟩) := by
    have hmover := d.rootMoverA_mul_apply α hα i
    constructor
    · intro h
      have hmul :
          (d.φ (d.rootMoverA i))⁻¹ * (d.φ ⟨α, hα⟩)⁻¹ = q := by
        simpa [hmover, map_mul, mul_assoc] using h
      calc
        (d.φ (d.rootMoverA i))⁻¹
            = ((d.φ (d.rootMoverA i))⁻¹ * (d.φ ⟨α, hα⟩)⁻¹) * d.φ ⟨α, hα⟩ := by
                simp [mul_assoc]
        _ = q * d.φ ⟨α, hα⟩ := by rw [hmul]
    · intro h
      calc
        (d.φ (d.rootMoverA (α i)))⁻¹
            = (d.φ (d.rootMoverA i))⁻¹ * (d.φ ⟨α, hα⟩)⁻¹ := by
                simpa [hmover, map_mul, mul_assoc]
        _ = q := by
              calc
                (d.φ (d.rootMoverA i))⁻¹ * (d.φ ⟨α, hα⟩)⁻¹
                    = (q * d.φ ⟨α, hα⟩) * (d.φ ⟨α, hα⟩)⁻¹ := by rw [h]
                _ = q := by simp [mul_assoc]
  by_cases hq : ((d.φ (d.rootMoverA i))⁻¹ = q * d.φ ⟨α, hα⟩)
  · have hq' : ((d.φ (d.rootMoverA (α i)))⁻¹ = q) := hprop.mpr hq
    simp [BoolSeq.rightAct, sourceLeftRow, hq, hq']
  · have hq' : ¬ ((d.φ (d.rootMoverA (α i)))⁻¹ = q) := by
      intro hbad
      exact hq (hprop.mp hbad)
    simp [BoolSeq.rightAct, sourceLeftRow, hq, hq']

theorem outputRightRow_rightAct
    (τ : Perm n) (hτ : τ ∈ B) (q : Q) :
    (d.outputRightRow q).rightAct τ =
      d.outputRightRow (q * d.ψ ⟨τ, hτ⟩) := by
  funext j
  have hprop :
      ((d.ψ (d.rootMoverB (τ j)))⁻¹ = q) ↔
        ((d.ψ (d.rootMoverB j))⁻¹ = q * d.ψ ⟨τ, hτ⟩) := by
    have hmover := d.rootMoverB_mul_apply τ hτ j
    constructor
    · intro h
      have hmul :
          (d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹ = q := by
        simpa [hmover, map_mul, mul_assoc] using h
      calc
        (d.ψ (d.rootMoverB j))⁻¹
            = ((d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹) * d.ψ ⟨τ, hτ⟩ := by
                simp [mul_assoc]
        _ = q * d.ψ ⟨τ, hτ⟩ := by rw [hmul]
    · intro h
      calc
        (d.ψ (d.rootMoverB (τ j)))⁻¹
            = (d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹ := by
                simpa [hmover, map_mul, mul_assoc]
        _ = q := by
              calc
                (d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹
                    = (q * d.ψ ⟨τ, hτ⟩) * (d.ψ ⟨τ, hτ⟩)⁻¹ := by rw [h]
                _ = q := by simp [mul_assoc]
  by_cases hq : ((d.ψ (d.rootMoverB j))⁻¹ = q * d.ψ ⟨τ, hτ⟩)
  · have hq' : ((d.ψ (d.rootMoverB (τ j)))⁻¹ = q) := hprop.mpr hq
    simp [BoolSeq.rightAct, outputRightRow, hq, hq']
  · have hq' : ¬ ((d.ψ (d.rootMoverB (τ j)))⁻¹ = q) := by
      intro hbad
      exact hq (hprop.mp hbad)
    simp [BoolSeq.rightAct, outputRightRow, hq, hq']

theorem sourceRow_rightAct
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (_hτ : τ ∈ B) (q : Q) :
    (d.sourceRow q).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
      d.sourceRow (q * d.φ ⟨α, hα⟩) := by
  ext k
  refine Fin.addCases
    (motive := fun k =>
      (d.sourceRow q).rightAct (blockDiagPerm (m := m) (n := n) α τ) k =
        d.sourceRow (q * d.φ ⟨α, hα⟩) k)
    (fun i => by
      simpa [sourceRow, BoolSeq.rightAct] using congrFun (d.sourceLeftRow_rightAct α hα q) i)
    (fun j => by simp [sourceRow, BoolSeq.rightAct, BoolSeq.one])
    k

theorem outputRow_rightAct
    (α : Perm m) (_hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (q : Q) :
    (d.outputRow q).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
      d.outputRow (q * d.ψ ⟨τ, hτ⟩) := by
  ext k
  refine Fin.addCases
    (motive := fun k =>
      (d.outputRow q).rightAct (blockDiagPerm (m := m) (n := n) α τ) k =
        d.outputRow (q * d.ψ ⟨τ, hτ⟩) k)
    (fun i => by simp [outputRow, BoolSeq.rightAct, BoolSeq.one])
    (fun j => by
      simpa [outputRow, BoolSeq.rightAct] using congrFun (d.outputRightRow_rightAct τ hτ q) j)
    k

section Nontrivial

variable [Nontrivial Q]

theorem sourceLeftRow_ne_one (q : Q) :
    d.sourceLeftRow q ≠ BoolSeq.one := by
  obtain ⟨q', hq'⟩ := exists_ne q
  rcases d.φ_surjective q'⁻¹ with ⟨a, ha⟩
  let i : Fin m := (a : Perm m) d.rootA
  have hmover : d.rootMoverA i = a := by
    symm
    apply d.rootMoverA_unique
    simp [i]
  intro hone
  have htrue : d.sourceLeftRow q i = true := by simpa [BoolSeq.one] using congrFun hone i
  have hqeq : ((d.φ (d.rootMoverA i))⁻¹) = q := by
    exact decide_eq_true_iff.mp (by simpa [sourceLeftRow] using htrue)
  have : q' = q := by
    calc
      q' = (d.φ (d.rootMoverA i))⁻¹ := by simpa [i, hmover, ha]
      _ = q := hqeq
  exact hq' this

theorem outputRightRow_ne_one (q : Q) :
    d.outputRightRow q ≠ BoolSeq.one := by
  obtain ⟨q', hq'⟩ := exists_ne q
  rcases d.ψ_surjective q'⁻¹ with ⟨b, hb⟩
  let j : Fin n := (b : Perm n) d.rootB
  have hmover : d.rootMoverB j = b := by
    symm
    apply d.rootMoverB_unique
    simp [j]
  intro hone
  have htrue : d.outputRightRow q j = true := by simpa [BoolSeq.one] using congrFun hone j
  have hqeq : ((d.ψ (d.rootMoverB j))⁻¹) = q := by
    exact decide_eq_true_iff.mp (by simpa [outputRightRow] using htrue)
  have : q' = q := by
    calc
      q' = (d.ψ (d.rootMoverB j))⁻¹ := by simpa [j, hmover, hb]
      _ = q := hqeq
  exact hq' this

theorem outputRow_ne_source (q : Q) :
    d.outputRow q ≠ d.sourceRow q := by
  intro h
  have hleft := congrArg leftPart h
  have hneq : d.sourceLeftRow q ≠ BoolSeq.one := d.sourceLeftRow_ne_one q
  exact hneq (by simpa [outputRow, sourceRow] using hleft.symm)

theorem outputRow_ne_sourceComplement (q : Q) :
    d.outputRow q ≠ (d.sourceRow q).complement := by
  intro h
  have hright := congrArg rightPart h
  have hneq : d.outputRightRow q ≠ BoolSeq.zero := d.outputRightRow_ne_zero q
  have hz : d.outputRightRow q = BoolSeq.zero := by
    calc
      d.outputRightRow q = rightPart (d.outputRow q) := by simp [outputRow]
      _ = rightPart ((d.sourceRow q).complement) := by simpa using hright
      _ = (rightPart (d.sourceRow q)).complement := by
            ext j; rfl
      _ = BoolSeq.zero := by simp [sourceRow]
  exact hneq hz

theorem sourceRow_ne_leftBlockIndicator (q : Q) :
    d.sourceRow q ≠ leftBlockIndicator m n := by
  haveI : NeZero n := ⟨n_ne_zero d⟩
  intro hEq
  have hR := congrArg rightPart hEq
  exact (one_ne_zero (m := n)) (by simpa [sourceRow, leftBlockIndicator] using hR)

theorem outputRow_ne_zero (q : Q) :
    d.outputRow q ≠ BoolSeq.zero := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  intro hEq
  have hL := congrArg leftPart hEq
  exact (one_ne_zero (m := m)) (by simpa [outputRow] using hL)

theorem preimage_zero_marker_or_one
    {x : BoolSeq (m + n)}
    (hx :
      subdirectSeamCompiledCore m n d.fA d.fB
        (phaseSeamSource d.sourceRow)
        (phaseSeamOutput d.sourceRow d.outputRow) x = BoolSeq.zero) :
    x = leftBlockIndicator m n ∨ x = BoolSeq.one := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  haveI : NeZero n := ⟨n_ne_zero d⟩
  by_cases hxSeal : x = leftBlockIndicator m n
  · exact Or.inl hxSeal
  · have hxNotPureLeft : x ∉ pureLeftRows m n := by
      intro hxPure
      have hOut :
          subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow) x =
            joinSeq (d.fA (leftPart x)) BoolSeq.one := by
        simp [subdirectSeamCompiledCore, hxSeal, hxPure]
      have hR := congrArg rightPart (hOut.symm.trans hx)
      exact (one_ne_zero (m := n)) (by simpa using hR)
    by_cases hxPureRight : x ∈ pureRightRows m n
    · have hOut :
        subdirectSeamCompiledCore m n d.fA d.fB
          (phaseSeamSource d.sourceRow)
          (phaseSeamOutput d.sourceRow d.outputRow) x =
          joinSeq BoolSeq.one (d.fB (rightPart x)) := by
        simp [subdirectSeamCompiledCore, hxSeal, hxNotPureLeft, hxPureRight]
      have hL := congrArg leftPart (hOut.symm.trans hx)
      exact False.elim ((one_ne_zero (m := m)) (by simpa using hL))
    · by_cases hxSeam : x ∈ phaseSeamSource d.sourceRow
      · rcases hxSeam with ⟨q, rfl⟩
        have hOut :
            subdirectSeamCompiledCore m n d.fA d.fB
              (phaseSeamSource d.sourceRow)
              (phaseSeamOutput d.sourceRow d.outputRow)
              (d.sourceRow q) = d.outputRow q := by
          have hmix := d.sourceRow_mixed q
          have hnotLeft : d.sourceRow q ∉ pureLeftRows m n := by
            intro hPure
            exact hmix.2 hPure.1
          have hnotRight : d.sourceRow q ∉ pureRightRows m n := by
            intro hPure
            exact hmix.1 hPure.1
          have hseam :
              d.sourceRow q ∈ phaseSeamSource d.sourceRow := ⟨q, rfl⟩
          simp [subdirectSeamCompiledCore, d.sourceRow_ne_leftBlockIndicator q,
            hnotLeft, hnotRight, hseam, phaseSeamOutput_sourceRow, d.sourceRow_injective]
        have hzero : d.outputRow q = BoolSeq.zero := by simpa [hOut] using hx
        exact False.elim (d.outputRow_ne_zero q hzero)
      · have hOut :
          subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow) x = x.complement := by
          simp [subdirectSeamCompiledCore, hxSeal, hxNotPureLeft, hxPureRight, hxSeam]
        have hxComp : x.complement = BoolSeq.zero := by simpa [hOut] using hx
        exact Or.inr ((complement_eq_zero_iff x).1 hxComp)

theorem leftBlockIndicator_ne_one
    (d : PermGroupBoolean.Q2fpf.RegularGoursatFibreProductData A B Q) :
    (leftBlockIndicator m n : BoolSeq (m + n)) ≠ BoolSeq.one := by
  haveI : NeZero n := ⟨n_ne_zero d⟩
  intro h
  have hR := congrArg rightPart h
  exact (one_ne_zero (m := n)) (by simpa [leftBlockIndicator] using hR.symm)

theorem symm_le_ambient_nontrivial :
    Sym (subdirectSeamCompiledCore m n d.fA d.fB
      (phaseSeamSource d.sourceRow)
      (phaseSeamOutput d.sourceRow d.outputRow)) ≤
        A.blockDiag B := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  haveI : NeZero n := ⟨n_ne_zero d⟩
  intro σ hσ
  have hZeroAtMarker :
      subdirectSeamCompiledCore m n d.fA d.fB
        (phaseSeamSource d.sourceRow)
        (phaseSeamOutput d.sourceRow d.outputRow)
        (leftBlockIndicator m n) = BoolSeq.zero := by
    simp [subdirectSeamCompiledCore]
  have hPre :
      subdirectSeamCompiledCore m n d.fA d.fB
        (phaseSeamSource d.sourceRow)
        (phaseSeamOutput d.sourceRow d.outputRow)
        ((leftBlockIndicator m n).rightAct σ) = BoolSeq.zero := by
    have hAt := hσ (leftBlockIndicator m n)
    simpa [hZeroAtMarker, rightAct_zero_perm] using hAt
  have hMarkerCases :
      (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n ∨
        (leftBlockIndicator m n).rightAct σ = BoolSeq.one :=
    d.preimage_zero_marker_or_one hPre
  have hMarkerFixed : (leftBlockIndicator m n).rightAct σ = leftBlockIndicator m n := by
    rcases hMarkerCases with hmk | hone
    · exact hmk
    · exfalso
      have hback := congrArg (fun x => x.rightAct σ⁻¹) hone
      have hEq : ((leftBlockIndicator m n).rightAct σ).rightAct σ⁻¹ =
          leftBlockIndicator m n := by
        ext i
        simp [BoolSeq.rightAct]
      have hcontra : leftBlockIndicator m n = BoolSeq.one := by
        simpa [hEq, rightAct_one_seq] using hback
      exact leftBlockIndicator_ne_one d hcontra
  rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed
      (m := m) (n := n) hMarkerFixed with ⟨α, τ, hDecomp⟩
  have hαsym : α ∈ Sym d.fA := by
    intro xL
    by_cases hx0 : xL = BoolSeq.zero
    · subst hx0
      simp [d.fA_endpointSwap.1]
    · by_cases hx1 : xL = BoolSeq.one
      · subst hx1
        simpa [d.fA_endpointSwap.2] using (rightAct_zero_perm (σ := α))
      · let y : BoolSeq (m + n) := joinSeq xL BoolSeq.zero
        have hySeal : y ≠ leftBlockIndicator m n := by
          intro hy
          have hleft := congrArg leftPart hy
          exact hx1 (by simpa [y, leftBlockIndicator] using hleft)
        have hyPure : y ∈ pureLeftRows m n := by
          refine ⟨by simp [y], ?_, hySeal⟩
          exact joinSeq_ne_zero_of_left_ne_zero (n := n) hx0
        have hyActPure :
            y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ pureLeftRows m n := by
          refine ⟨by simpa [y, rightPart_rightAct_blockDiag], ?_, ?_⟩
          · intro h0
            exact hx0 ((rightAct_eq_zero_iff xL α).1 (by simpa [y] using congrArg leftPart h0))
          · intro hSeal
            have hleft : xL.rightAct α = BoolSeq.one := by
              simpa [y, leftBlockIndicator, leftPart_rightAct_blockDiag] using congrArg leftPart hSeal
            exact hx1 ((rightAct_eq_one_iff xL α).1 hleft)
        have hEval :
            subdirectSeamCompiledCore m n d.fA d.fB
              (phaseSeamSource d.sourceRow)
              (phaseSeamOutput d.sourceRow d.outputRow)
              (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
            (subdirectSeamCompiledCore m n d.fA d.fB
              (phaseSeamSource d.sourceRow)
              (phaseSeamOutput d.sourceRow d.outputRow) y).rightAct
                (blockDiagPerm (m := m) (n := n) α τ) := by
          simpa [hDecomp] using hσ y
        have hLHS :
            subdirectSeamCompiledCore m n d.fA d.fB
              (phaseSeamSource d.sourceRow)
              (phaseSeamOutput d.sourceRow d.outputRow)
              (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
              joinSeq (d.fA (leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ))))
                BoolSeq.one := by
          simp [subdirectSeamCompiledCore, hyActPure.2.2, hyActPure]
        have hRHS :
            subdirectSeamCompiledCore m n d.fA d.fB
              (phaseSeamSource d.sourceRow)
              (phaseSeamOutput d.sourceRow d.outputRow)
              y =
              joinSeq (d.fA (leftPart y)) BoolSeq.one := by
          simp [subdirectSeamCompiledCore, hySeal, hyPure]
        have hComm :
            joinSeq (d.fA (leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ))))
              BoolSeq.one =
            (joinSeq (d.fA (leftPart y)) BoolSeq.one).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
          simpa [hLHS, hRHS] using hEval
        have hleft := congrArg leftPart hComm
        simpa [y, leftPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag] using hleft
  have hτsym : τ ∈ Sym d.fB := by
    intro xR
    by_cases hx0 : xR = BoolSeq.zero
    · subst hx0
      simp [d.fB_endpointSwap.1]
    · let y : BoolSeq (m + n) := joinSeq BoolSeq.zero xR
      have hySeal : y ≠ leftBlockIndicator m n := by
        intro hy
        have hleft := congrArg leftPart hy
        exact (one_ne_zero (m := m)) (by simpa [y, leftBlockIndicator] using hleft.symm)
      have hyPureRight : y ∈ pureRightRows m n := by
        refine ⟨by simp [y], ?_⟩
        exact joinSeq_ne_zero_of_right_ne_zero (m := m) hx0
      have hyNotPureLeft : y ∉ pureLeftRows m n := by
        intro hy
        exact hx0 (by simpa [y] using hy.1)
      have hyActPureRight :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ pureRightRows m n := by
        refine ⟨by simpa [y, leftPart_rightAct_blockDiag], ?_⟩
        intro h0
        exact hx0 ((rightAct_eq_zero_iff xR τ).1 (by simpa [y] using congrArg rightPart h0))
      have hyActNotPureLeft :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∉ pureLeftRows m n := by
        intro hy
        have hR0 : rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) = BoolSeq.zero :=
          hy.1
        have hxR0 : xR = BoolSeq.zero := by
          exact (rightAct_eq_zero_iff xR τ).1 (by simpa [y, rightPart_rightAct_blockDiag] using hR0)
        exact hx0 hxR0
      have hyActSealFalse :
          y.rightAct (blockDiagPerm (m := m) (n := n) α τ) ≠ leftBlockIndicator m n := by
        intro hSealAct
        have hL0 : leftPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) = BoolSeq.zero :=
          hyActPureRight.1
        exact (one_ne_zero (m := m)) (by simpa [leftBlockIndicator, hSealAct] using hL0)
      have hEval :
          subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow)
            (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
          (subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow) y).rightAct
              (blockDiagPerm (m := m) (n := n) α τ) := by
        simpa [hDecomp] using hσ y
      have hLHS :
          subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow)
            (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)) =
            joinSeq BoolSeq.one
              (d.fB (rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)))) := by
        simp [subdirectSeamCompiledCore, hyActPureRight, hyActNotPureLeft, hyActSealFalse]
      have hRHS :
          subdirectSeamCompiledCore m n d.fA d.fB
            (phaseSeamSource d.sourceRow)
            (phaseSeamOutput d.sourceRow d.outputRow)
            y =
            joinSeq BoolSeq.one (d.fB (rightPart y)) := by
        simp [subdirectSeamCompiledCore, hyPureRight, hyNotPureLeft, hySeal]
      have hComm :
          joinSeq BoolSeq.one
            (d.fB (rightPart (y.rightAct (blockDiagPerm (m := m) (n := n) α τ)))) =
          (joinSeq BoolSeq.one (d.fB (rightPart y))).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := by
        simpa [hLHS, hRHS] using hEval
      have hright := congrArg rightPart hComm
      simpa [y, rightPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag] using hright
  have hα : α ∈ A := by simpa [d.fA_symm] using hαsym
  have hτ : τ ∈ B := by simpa [d.fB_symm] using hτsym
  rw [mem_blockDiag_iff]
  exact ⟨α, hα, τ, hτ, hDecomp⟩

noncomputable def nontrivialPhaseSeamData :
    GroupSubdirectPhaseSeamData Q m n d.target where
  left_nonempty := m_ne_zero d
  right_nonempty := n_ne_zero d
  leftFactor := A
  rightFactor := B
  leftEndpoint := d.fA
  rightEndpoint := d.fB
  leftEndpoint_fixedPointFree := d.fA_fixedPointFree
  rightEndpoint_fixedPointFree := d.fB_fixedPointFree
  leftEndpoint_isGMap := left_isGMap d
  rightEndpoint_isGMap := right_isGMap d
  leftEndpoint_symm := d.fA_symm
  rightEndpoint_symm := d.fB_symm
  leftEndpoint_transitive := left_pretransitive d
  rightEndpoint_transitive := right_pretransitive d
  leftPhase := d.φ
  rightPhase := d.ψ
  sourceRow := d.sourceRow
  outputRow := d.outputRow
  sourceRow_injective := d.sourceRow_injective
  outputRow_injective := d.outputRow_injective
  sourceRow_mixed := d.sourceRow_mixed
  outputRow_ne_source := d.outputRow_ne_source
  outputRow_ne_sourceComplement := d.outputRow_ne_sourceComplement
  sourceRow_rightAct := d.sourceRow_rightAct
  outputRow_rightAct := d.outputRow_rightAct
  target_le_ambient := d.target_le_ambient
  symm_le_ambient := d.symm_le_ambient_nontrivial
  mem_target_iff_phase_eq := d.mem_target_iff_phase_eq

noncomputable def nontrivialCompiledMap :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  d.nontrivialPhaseSeamData.compiledMap

theorem nontrivialCompiledMap_symm_eq :
    Sym d.nontrivialCompiledMap = d.target := by
  simpa [nontrivialCompiledMap] using d.nontrivialPhaseSeamData.compiledMap_symm_eq

theorem nontrivialCompiledMap_fixedPointFree :
    FixedPointFree d.nontrivialCompiledMap := by
  simpa [nontrivialCompiledMap] using d.nontrivialPhaseSeamData.compiledMap_fixedPointFree

theorem nontrivial_target_fpfRepresentable :
    FPFRepresentable d.target := by
  simpa [nontrivialCompiledMap] using d.nontrivialPhaseSeamData.compiledMap_fpfRepresentable

end Nontrivial

theorem target_eq_blockDiag_of_subsingleton
    (hQ : Subsingleton Q) :
    d.target = A.blockDiag B := by
  ext σ
  constructor
  · intro hσ
    exact target_le_ambient d hσ
  · intro hσ
    rw [mem_blockDiag_iff] at hσ
    rcases hσ with ⟨α, hα, τ, hτ, rfl⟩
    refine ⟨α, hα, τ, hτ, rfl, ?_⟩
    exact hQ.elim (d.φ ⟨α, hα⟩) (d.ψ ⟨τ, hτ⟩)

abbrev directProductMap :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  productDirectFPFEndpointSwap d.fA d.fB

theorem directProductMap_symm_eq :
    Sym d.directProductMap = A.blockDiag B := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  haveI : NeZero n := ⟨n_ne_zero d⟩
  simpa [directProductMap, d.fA_symm, d.fB_symm] using
    Sym_productDirectFPFEndpointSwap_eq_blockDiag
      (fG := d.fA) (fH := d.fB) d.fA_endpointSwap d.fB_endpointSwap

theorem directProductMap_fixedPointFree :
    FixedPointFree d.directProductMap := by
  haveI : NeZero m := ⟨m_ne_zero d⟩
  haveI : NeZero n := ⟨n_ne_zero d⟩
  simpa [directProductMap] using
    fixedPointFree_productDirectFPFEndpointSwap
      (fG := d.fA) (fH := d.fB) d.fA_fixedPointFree d.fB_fixedPointFree

noncomputable def compiledMap :
    BoolSeq (m + n) → BoolSeq (m + n) := by
  classical
  by_cases hQ : Subsingleton Q
  · exact d.directProductMap
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    exact d.nontrivialCompiledMap

theorem compiledMap_symm_eq :
    Sym d.compiledMap = d.target := by
  classical
  unfold compiledMap
  by_cases hQ : Subsingleton Q
  · simp [hQ, d.target_eq_blockDiag_of_subsingleton hQ, d.directProductMap_symm_eq]
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    simp [hQ, d.nontrivialCompiledMap_symm_eq]

theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  classical
  unfold compiledMap
  by_cases hQ : Subsingleton Q
  · simp [hQ, d.directProductMap_fixedPointFree]
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    simp [hQ, d.nontrivialCompiledMap_fixedPointFree]

theorem target_fpfRepresentable :
    FPFRepresentable d.target := by
  exact ⟨d.compiledMap, d.compiledMap_symm_eq, d.compiledMap_fixedPointFree⟩

theorem q2fpf :
    d.target ≠ ⊥ ∧ Representable d.target → FPFRepresentable d.target := by
  intro _
  exact d.target_fpfRepresentable

end RegularGoursatFibreProductData

end PermGroupBoolean.Q2fpf
