import PermGroupBoolean.Q2fpf.FixedCoordinatePadding
import PermGroupBoolean.Q2fpf.GroundOrbitPreservation
import PermGroupBoolean.Q2fpf.SubdirectSeamCodec

/-!
# Regular-marker Goursat fibre-product seam

This module compiles explicitly supplied quotient maps into a directed
marker-to-coset seam. It does not assert a generic Goursat classification.
The left ground action may be intransitive: only the Boolean marker orbit is
required to be free. All marker covariance follows the project convention
`x.rightAct (a * b) = (x.rightAct a).rightAct b`.

For a subsingleton quotient the equalizer is the full block product. The final
map then uses the endpoint-swap direct-product compiler, because the stated
marker assumptions permit a degenerate source/output collision. For every
nontrivial quotient, `nontrivialCompiledMap_sourceRow` shows that the seam
compiler sends each marker source to its phase-dependent coset output.
-/

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct
open BooleanQ2.ProductDirectFPF

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Public closure datum for iterating endpoint-swap seam compilers: an exact
endpoint-swap/fixed-point-free representative together with a Boolean marker
whose right orbit under `G` is free. -/
structure MarkerEndpointFPFDatum {a : ℕ}
    (G : Subgroup (Equiv.Perm (Fin a))) extends EndpointSwapFPFDatum G where
  marker : BoolSeq a
  markerOrbit_injective :
    Function.Injective (fun g : G => marker.rightAct (g : Perm a))

/-- Explicit fibre-product data where the left permutation action need not be
regular on its ground set.  Instead, `marker` has a free right orbit under `A`.
The endpoint maps are exact and swap the two constant Boolean rows. -/
structure RegularBooleanMarkerGoursatFPFData
    {m n : ℕ}
    (A : Subgroup (Perm m))
    (B : Subgroup (Perm n))
    (Q : Type*) [Fintype Q] [DecidableEq Q] [Group Q] where
  leftEndpoint : EndpointSwapFPFDatum A
  marker : BoolSeq m
  markerOrbit_injective :
    Function.Injective (fun a : A => marker.rightAct (a : Perm m))
  rootB : Fin n
  root_regular_B :
    ∀ p : Fin n, ∃! b : B, (b : Perm n) rootB = p
  rightEndpoint : EndpointSwapFPFDatum B
  φ : A →* Q
  ψ : B →* Q
  φ_surjective : Function.Surjective φ
  ψ_surjective : Function.Surjective ψ

namespace RegularBooleanMarkerGoursatFPFData

variable {m n : ℕ}
variable {A : Subgroup (Perm m)}
variable {B : Subgroup (Perm n)}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]

variable (d : RegularBooleanMarkerGoursatFPFData A B Q)

theorem m_ne_zero
    (d : RegularBooleanMarkerGoursatFPFData A B Q) : m ≠ 0 := by
  intro hm
  subst m
  apply (d.leftEndpoint).fixedPointFree BoolSeq.zero
  exact Subsingleton.elim _ _

theorem n_ne_zero
    (d : RegularBooleanMarkerGoursatFPFData A B Q) : n ≠ 0 :=
  Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (d.rootB).2)

theorem leftEndpoint_isGMap : IsGMap A d.leftEndpoint.map := by
  intro σ hσ x
  have hσsym : σ ∈ Sym d.leftEndpoint.map := by
    simpa [d.leftEndpoint.sym_eq] using hσ
  exact hσsym x

theorem rightEndpoint_isGMap : IsGMap B d.rightEndpoint.map := by
  intro τ hτ x
  have hτsym : τ ∈ Sym d.rightEndpoint.map := by
    simpa [d.rightEndpoint.sym_eq] using hτ
  exact hτsym x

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

theorem blockDiagPerm_inv_local
    (α : Perm m) (τ : Perm n) :
    (blockDiagPerm (m := m) (n := n) α τ)⁻¹ =
      blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ := by
  apply Equiv.ext
  intro k
  refine Fin.addCases
    (motive := fun k =>
      (blockDiagPerm (m := m) (n := n) α τ)⁻¹ k =
        blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ k)
    (fun i => by
      apply (blockDiagPerm (m := m) (n := n) α τ).injective
      calc
        blockDiagPerm (m := m) (n := n) α τ
            ((blockDiagPerm (m := m) (n := n) α τ)⁻¹ (Fin.castAdd n i))
            = Fin.castAdd n i := by simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹
                (Fin.castAdd n i)) := by
                  rw [blockDiagPerm_apply_castAdd, blockDiagPerm_apply_castAdd]
                  simp)
    (fun j => by
      apply (blockDiagPerm (m := m) (n := n) α τ).injective
      calc
        blockDiagPerm (m := m) (n := n) α τ
            ((blockDiagPerm (m := m) (n := n) α τ)⁻¹ (Fin.natAdd m j))
            = Fin.natAdd m j := by simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹
                (Fin.natAdd m j)) := by
                  rw [blockDiagPerm_apply_natAdd, blockDiagPerm_apply_natAdd]
                  simp)
    k

/-- The explicitly supplied Goursat fibre product. -/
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
        _ = d.ψ ⟨τ₁, hτ₁⟩ * d.ψ ⟨τ₂, hτ₂⟩ := by
              rw [hphase₁, hphase₂]
        _ = d.ψ ⟨τ₁ * τ₂, B.mul_mem hτ₁ hτ₂⟩ := by
              exact (d.ψ.map_mul ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩).symm
  inv_mem' := by
    intro σ hσ
    rcases hσ with ⟨α, hα, τ, hτ, rfl, hphase⟩
    refine ⟨α⁻¹, A.inv_mem hα, τ⁻¹, B.inv_mem hτ, ?_, ?_⟩
    · exact blockDiagPerm_inv_local α τ
    · calc
        d.φ ⟨α⁻¹, A.inv_mem hα⟩ = (d.φ ⟨α, hα⟩)⁻¹ := by
          change d.φ ((⟨α, hα⟩ : A)⁻¹) = (d.φ ⟨α, hα⟩)⁻¹
          exact d.φ.map_inv ⟨α, hα⟩
        _ = (d.ψ ⟨τ, hτ⟩)⁻¹ := by rw [hphase]
        _ = d.ψ ⟨τ⁻¹, B.inv_mem hτ⟩ := by
          change (d.ψ ⟨τ, hτ⟩)⁻¹ = d.ψ ((⟨τ, hτ⟩ : B)⁻¹)
          exact (d.ψ.map_inv ⟨τ, hτ⟩).symm

/-- Membership in the target is exactly the supplied phase equalizer. -/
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

/-- Ambient block seal for the explicitly defined target. -/
theorem target_le_ambient :
    d.target ≤ A.blockDiag B := by
  intro σ hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl, _⟩
  rw [mem_blockDiag_iff]
  exact ⟨α, hα, τ, hτ, rfl⟩

noncomputable def rootMoverB (p : Fin n) : B :=
  Classical.choose (ExistsUnique.exists (d.root_regular_B p))

theorem rootMoverB_apply_root (p : Fin n) :
    ((d.rootMoverB p : B) : Perm n) d.rootB = p :=
  Classical.choose_spec (ExistsUnique.exists (d.root_regular_B p))

theorem rootMoverB_unique (p : Fin n) (b : B)
    (hb : (b : Perm n) d.rootB = p) :
    b = d.rootMoverB p := by
  rcases d.root_regular_B p with ⟨u, hu, huniq⟩
  have hr : (((d.rootMoverB p : B) : Perm n) d.rootB = p) :=
    d.rootMoverB_apply_root p
  exact (huniq b hb).trans (huniq (d.rootMoverB p) hr).symm

theorem rootMoverB_mul_apply
    (τ : Perm n) (hτ : τ ∈ B) (j : Fin n) :
    d.rootMoverB (τ j) = (⟨τ, hτ⟩ : B) * d.rootMoverB j := by
  symm
  apply d.rootMoverB_unique (τ j)
  simp [rootMoverB_apply_root, Equiv.Perm.mul_apply]

/-- Indicator of the right `ψ`-coset labelled by `q`, written in the
right-action convention. -/
noncomputable def rightCosetRow (q : Q) : BoolSeq n :=
  fun j => decide ((d.ψ (d.rootMoverB j))⁻¹ = q)

theorem rightCosetRow_true_at (q : Q) :
    ∃ j : Fin n, d.rightCosetRow q j = true := by
  rcases d.ψ_surjective q⁻¹ with ⟨b, hb⟩
  refine ⟨(b : Perm n) d.rootB, ?_⟩
  have hmover : d.rootMoverB ((b : Perm n) d.rootB) = b := by
    symm
    apply d.rootMoverB_unique
    simp
  simp [rightCosetRow, hmover, hb]

theorem rightCosetRow_injective : Function.Injective d.rightCosetRow := by
  intro q₁ q₂ hEq
  rcases d.rightCosetRow_true_at q₁ with ⟨j, hj⟩
  have hq₂true : d.rightCosetRow q₂ j = true := by
    simpa [congrFun hEq j] using hj
  have hq₁ : (d.ψ (d.rootMoverB j))⁻¹ = q₁ :=
    decide_eq_true_iff.mp (by simpa [rightCosetRow] using hj)
  have hq₂ : (d.ψ (d.rootMoverB j))⁻¹ = q₂ :=
    decide_eq_true_iff.mp (by simpa [rightCosetRow] using hq₂true)
  exact hq₁.symm.trans hq₂

theorem rightCosetRow_ne_zero (q : Q) :
    d.rightCosetRow q ≠ BoolSeq.zero := by
  rcases d.rightCosetRow_true_at q with ⟨j, hj⟩
  intro hzero
  have hj0 := congrFun hzero j
  simpa [BoolSeq.zero] using hj0.symm.trans hj

theorem rightCosetRow_rightAct
    (τ : Perm n) (hτ : τ ∈ B) (q : Q) :
    (d.rightCosetRow q).rightAct τ =
      d.rightCosetRow (q * d.ψ ⟨τ, hτ⟩) := by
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
            = ((d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹) *
                d.ψ ⟨τ, hτ⟩ := by simp [mul_assoc]
        _ = q * d.ψ ⟨τ, hτ⟩ := by rw [hmul]
    · intro h
      calc
        (d.ψ (d.rootMoverB (τ j)))⁻¹
            = (d.ψ (d.rootMoverB j))⁻¹ * (d.ψ ⟨τ, hτ⟩)⁻¹ := by
                simpa [hmover, map_mul, mul_assoc]
        _ = q := by rw [h]; simp [mul_assoc]
  by_cases hq : ((d.ψ (d.rootMoverB j))⁻¹ = q * d.ψ ⟨τ, hτ⟩)
  · have hq' : ((d.ψ (d.rootMoverB (τ j)))⁻¹ = q) := hprop.mpr hq
    simp [BoolSeq.rightAct, rightCosetRow, hq, hq']
  · have hq' : ¬ ((d.ψ (d.rootMoverB (τ j)))⁻¹ = q) := by
      intro hbad
      exact hq (hprop.mp hbad)
    simp [BoolSeq.rightAct, rightCosetRow, hq, hq']

/-- A marker-orbit row with the whole right block set to one. -/
noncomputable def sourceRow (a : A) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n)
    (d.marker.rightAct (a : Perm m)) BoolSeq.one

/-- The right-coset output row for a quotient phase. -/
noncomputable def outputPhaseRow (q : Q) : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) BoolSeq.one (d.rightCosetRow q)

/-- The output attached to the unique marker source indexed by `a`. -/
noncomputable def outputRow (a : A) : BoolSeq (m + n) :=
  d.outputPhaseRow (d.φ a)

theorem sourceRow_injective : Function.Injective d.sourceRow := by
  intro a₁ a₂ hEq
  apply d.markerOrbit_injective
  have hleft := congrArg leftPart hEq
  simpa [sourceRow] using hleft

theorem outputPhaseRow_injective : Function.Injective d.outputPhaseRow := by
  intro q₁ q₂ hEq
  apply d.rightCosetRow_injective
  have hright := congrArg rightPart hEq
  simpa [outputPhaseRow] using hright

theorem sourceRow_rightAct
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (_hτ : τ ∈ B) (a : A) :
    (d.sourceRow a).rightAct
        (blockDiagPerm (m := m) (n := n) α τ) =
      d.sourceRow (a * ⟨α, hα⟩) := by
  simp [sourceRow, joinSeq_rightAct_blockDiag, BoolSeq.rightAct_mul]

theorem outputPhaseRow_rightAct
    (α : Perm m) (_hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (q : Q) :
    (d.outputPhaseRow q).rightAct
        (blockDiagPerm (m := m) (n := n) α τ) =
      d.outputPhaseRow (q * d.ψ ⟨τ, hτ⟩) := by
  simp [outputPhaseRow, joinSeq_rightAct_blockDiag,
    d.rightCosetRow_rightAct τ hτ q]

/-- The seam source is exactly the free marker orbit joined with `one` on the
right. -/
def seamSource : Set (BoolSeq (m + n)) :=
  Set.range d.sourceRow

noncomputable def seamIndex
    (d : RegularBooleanMarkerGoursatFPFData A B Q)
    (x : BoolSeq (m + n)) : A := by
  classical
  exact if hx : x ∈ d.seamSource then Classical.choose hx else 1

noncomputable def seamOutput (x : BoolSeq (m + n)) : BoolSeq (m + n) :=
  d.outputRow (d.seamIndex x)

/-- Directed marker-to-coset seam. -/
def directedSeam : Set (BoolSeq (m + n) × BoolSeq (m + n)) :=
  Set.range (fun a : A => (d.sourceRow a, d.outputRow a))

@[simp] theorem seamOutput_sourceRow (a : A) :
    d.seamOutput (d.sourceRow a) = d.outputRow a := by
  classical
  have hmem : d.sourceRow a ∈ d.seamSource := ⟨a, rfl⟩
  unfold seamOutput seamIndex
  rw [dif_pos hmem]
  congr 1
  apply d.sourceRow_injective
  exact Classical.choose_spec hmem

section Nontrivial

variable [Nontrivial Q]

theorem marker_ne_zero : d.marker ≠ BoolSeq.zero := by
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  rcases d.φ_surjective q with ⟨a, ha⟩
  have ha_ne_one : a ≠ 1 := by
    intro ha1
    apply hq
    simpa [ha1] using ha.symm
  intro hmarker
  apply ha_ne_one
  apply d.markerOrbit_injective
  simp [hmarker]

theorem marker_ne_one : d.marker ≠ BoolSeq.one := by
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  rcases d.φ_surjective q with ⟨a, ha⟩
  have ha_ne_one : a ≠ 1 := by
    intro ha1
    apply hq
    simpa [ha1] using ha.symm
  intro hmarker
  apply ha_ne_one
  apply d.markerOrbit_injective
  simp [hmarker]

theorem markerOrbit_ne_zero (a : A) :
    d.marker.rightAct (a : Perm m) ≠ BoolSeq.zero := by
  intro hzero
  apply d.marker_ne_zero
  exact (rightAct_eq_zero_iff d.marker (a : Perm m)).1 hzero

theorem markerOrbit_ne_one (a : A) :
    d.marker.rightAct (a : Perm m) ≠ BoolSeq.one := by
  intro hone
  apply d.marker_ne_one
  exact (rightAct_eq_one_iff d.marker (a : Perm m)).1 hone

theorem rightCosetRow_ne_one (q : Q) :
    d.rightCosetRow q ≠ BoolSeq.one := by
  obtain ⟨q', hq'⟩ := exists_ne q
  rcases d.ψ_surjective q'⁻¹ with ⟨b, hb⟩
  let j : Fin n := (b : Perm n) d.rootB
  have hmover : d.rootMoverB j = b := by
    symm
    apply d.rootMoverB_unique
    simp [j]
  intro hone
  have htrue : d.rightCosetRow q j = true := by
    simpa [BoolSeq.one] using congrFun hone j
  have hqeq : ((d.ψ (d.rootMoverB j))⁻¹) = q :=
    decide_eq_true_iff.mp (by simpa [rightCosetRow] using htrue)
  have : q' = q := by
    calc
      q' = (d.ψ (d.rootMoverB j))⁻¹ := by simpa [j, hmover, hb]
      _ = q := hqeq
  exact hq' this

theorem sourceRow_mixed (a : A) :
    leftPart (d.sourceRow a) ≠ BoolSeq.zero ∧
      rightPart (d.sourceRow a) ≠ BoolSeq.zero := by
  refine ⟨?_, ?_⟩
  · simpa [sourceRow] using d.markerOrbit_ne_zero a
  · simpa [sourceRow] using boolSeq_one_ne_zero d.n_ne_zero

theorem sourceRow_ne_leftBlockIndicator (a : A) :
    d.sourceRow a ≠ leftBlockIndicator m n := by
  intro hEq
  have hright := congrArg rightPart hEq
  exact boolSeq_one_ne_zero d.n_ne_zero (by
    simpa [sourceRow, leftBlockIndicator] using hright)

theorem outputRow_ne_source (a : A) :
    d.outputRow a ≠ d.sourceRow a := by
  intro hEq
  have hleft := congrArg leftPart hEq
  exact d.markerOrbit_ne_one a (by
    simpa [outputRow, outputPhaseRow, sourceRow] using hleft.symm)

theorem outputRow_ne_sourceComplement (a : A) :
    d.outputRow a ≠ (d.sourceRow a).complement := by
  intro hEq
  have hright := congrArg rightPart hEq
  apply d.rightCosetRow_ne_zero (d.φ a)
  calc
    d.rightCosetRow (d.φ a) = rightPart (d.outputRow a) := by
      simp [outputRow, outputPhaseRow]
    _ = rightPart ((d.sourceRow a).complement) := hright
    _ = (rightPart (d.sourceRow a)).complement := by ext j; rfl
    _ = BoolSeq.zero := by simp [sourceRow]

theorem outputRow_ne_zero (a : A) :
    d.outputRow a ≠ BoolSeq.zero := by
  intro hEq
  have hleft := congrArg leftPart hEq
  exact boolSeq_one_ne_zero d.m_ne_zero (by
    simpa [outputRow, outputPhaseRow] using hleft)

omit [Nontrivial Q] in
theorem zero_not_mem_seamSource :
    (BoolSeq.zero : BoolSeq (m + n)) ∉ d.seamSource := by
  rintro ⟨a, ha⟩
  have hright : (BoolSeq.one : BoolSeq n) = BoolSeq.zero := by
    simpa [sourceRow] using congrArg rightPart ha
  exact boolSeq_one_ne_zero d.n_ne_zero hright

theorem one_not_mem_seamSource :
    (BoolSeq.one : BoolSeq (m + n)) ∉ d.seamSource := by
  rintro ⟨a, ha⟩
  have hleft : d.marker.rightAct (a : Perm m) = BoolSeq.one := by
    simpa [sourceRow] using congrArg leftPart ha
  exact d.markerOrbit_ne_one a hleft

theorem seamSource_mixed
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero := by
  rcases hx with ⟨a, rfl⟩
  exact d.sourceRow_mixed a

theorem seamOutput_ne_self
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    d.seamOutput x ≠ x := by
  rcases hx with ⟨a, rfl⟩
  simpa using d.outputRow_ne_source a

theorem seamOutput_ne_complement
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    d.seamOutput x ≠ x.complement := by
  rcases hx with ⟨a, rfl⟩
  simpa using d.outputRow_ne_sourceComplement a

theorem seamOutput_ne_zero
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    d.seamOutput x ≠ BoolSeq.zero := by
  rcases hx with ⟨a, rfl⟩
  simpa using d.outputRow_ne_zero a

omit [Nontrivial Q] in
/-- Forward seam preservation from the quotient phase equation. -/
theorem preserves_directedSeam_of_phase_eq
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B)
    (hPhase : d.φ ⟨α, hα⟩ = d.ψ ⟨τ, hτ⟩) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) := by
  intro p hp
  rcases hp with ⟨a, rfl⟩
  refine ⟨a * ⟨α, hα⟩, ?_⟩
  apply Prod.ext
  · simpa using (d.sourceRow_rightAct α hα τ hτ a).symm
  · calc
      d.outputRow (a * ⟨α, hα⟩)
          = d.outputPhaseRow (d.φ a * d.φ ⟨α, hα⟩) := by
              simp [outputRow, map_mul]
      _ = d.outputPhaseRow (d.φ a * d.ψ ⟨τ, hτ⟩) := by rw [hPhase]
      _ = (d.outputRow a).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) := by
              simpa [outputRow] using
                (d.outputPhaseRow_rightAct α hα τ hτ (d.φ a)).symm

omit [Nontrivial Q] in
/-- Preservation of the directed marker/coset seam forces phase equality. -/
theorem phase_eq_of_preserves_directedSeam
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B)
    (hPres : preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ)) :
    d.φ ⟨α, hα⟩ = d.ψ ⟨τ, hτ⟩ := by
  have hBase :
      (d.sourceRow (1 : A), d.outputRow (1 : A)) ∈ d.directedSeam :=
    ⟨1, rfl⟩
  rcases hPres _ hBase with ⟨b, hPair⟩
  have hSource :
      (d.sourceRow (1 : A)).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) =
        d.sourceRow b := (congrArg Prod.fst hPair).symm
  have hIndex : b = (⟨α, hα⟩ : A) := by
    apply d.sourceRow_injective
    calc
      d.sourceRow b =
          (d.sourceRow (1 : A)).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := hSource.symm
      _ = d.sourceRow ((1 : A) * ⟨α, hα⟩) :=
        d.sourceRow_rightAct α hα τ hτ 1
      _ = d.sourceRow ⟨α, hα⟩ := by simp
  subst b
  have hOutput :
      (d.outputRow (1 : A)).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) =
        d.outputRow (⟨α, hα⟩ : A) :=
    (congrArg Prod.snd hPair).symm
  apply d.outputPhaseRow_injective
  calc
    d.outputPhaseRow (d.φ ⟨α, hα⟩)
        = d.outputRow (⟨α, hα⟩ : A) := rfl
    _ = (d.outputRow (1 : A)).rightAct
          (blockDiagPerm (m := m) (n := n) α τ) := hOutput.symm
    _ = d.outputPhaseRow (d.φ (1 : A) * d.ψ ⟨τ, hτ⟩) := by
          simpa [outputRow] using
            d.outputPhaseRow_rightAct α hα τ hτ (d.φ (1 : A))
    _ = d.outputPhaseRow (d.ψ ⟨τ, hτ⟩) := by simp

omit [Nontrivial Q] in
/-- Seam preservation is exactly the Goursat phase equalizer. -/
theorem preserves_directedSeam_iff_phase_eq
    {α : Perm m} (hα : α ∈ A)
    {τ : Perm n} (hτ : τ ∈ B) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) ↔
        d.φ ⟨α, hα⟩ = d.ψ ⟨τ, hτ⟩ := by
  constructor
  · exact d.phase_eq_of_preserves_directedSeam hα hτ
  · exact d.preserves_directedSeam_of_phase_eq hα hτ

noncomputable def nontrivialCompiledMap :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  subdirectSeamCompiledCore m n
    d.leftEndpoint.map d.rightEndpoint.map d.seamSource d.seamOutput

theorem nontrivialCompiledMap_sourceRow (a : A) :
    d.nontrivialCompiledMap (d.sourceRow a) = d.outputRow a := by
  classical
  have hmixed := d.sourceRow_mixed a
  have hseam : d.sourceRow a ∈ d.seamSource := ⟨a, rfl⟩
  simp [nontrivialCompiledMap, subdirectSeamCompiledCore, pureLeftRows,
    pureRightRows, d.sourceRow_ne_leftBlockIndicator a, hmixed.1, hmixed.2,
    hseam]

/-- The compiler's distinguished block marker forces every symmetry into the
block-diagonal ambient product. -/
theorem nontrivial_symm_le_ambient :
    Sym d.nontrivialCompiledMap ≤ A.blockDiag B := by
  apply subdirectSeamCompiledCore_symm_le_ambient
    d.m_ne_zero d.n_ne_zero
    d.leftEndpoint.endpointSwap d.rightEndpoint.endpointSwap
    d.leftEndpoint.sym_eq d.rightEndpoint.sym_eq
  intro x hx
  exact d.seamOutput_ne_zero hx

theorem blockSeal_rightAct_iff
    (d : RegularBooleanMarkerGoursatFPFData A B Q)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x = leftBlockIndicator m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        leftBlockIndicator m n := by
  constructor
  · rintro rfl
    exact leftBlockIndicator_rightAct_blockDiag α τ
  · intro hx
    apply SubdirectSeamCodecData.rightAct_injective
      (blockDiagPerm (m := m) (n := n) α τ)
    simpa using hx

theorem pureLeft_rightAct_iff
    (d : RegularBooleanMarkerGoursatFPFData A B Q)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x ∈ pureLeftRows m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈
        pureLeftRows m n := by
  constructor
  · rintro ⟨hR0, hx0, hSeal⟩
    refine ⟨by simpa [rightPart_rightAct_blockDiag, hR0], ?_, ?_⟩
    · intro hzero
      exact hx0 ((rightAct_eq_zero_iff x
        (blockDiagPerm (m := m) (n := n) α τ)).1 hzero)
    · intro hSealAct
      exact hSeal ((d.blockSeal_rightAct_iff α τ x).2 hSealAct)
  · rintro ⟨hR0, hx0, hSeal⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (rightAct_eq_zero_iff (rightPart x) τ).1
        (by simpa [rightPart_rightAct_blockDiag] using hR0)
    · intro hzero
      apply hx0
      subst x
      simp
    · intro hSealEq
      apply hSeal
      exact (d.blockSeal_rightAct_iff α τ x).1 hSealEq

theorem pureRight_rightAct_iff
    (d : RegularBooleanMarkerGoursatFPFData A B Q)
    (α : Perm m) (τ : Perm n) (x : BoolSeq (m + n)) :
    x ∈ pureRightRows m n ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈
        pureRightRows m n := by
  constructor
  · rintro ⟨hL0, hx0⟩
    refine ⟨by simpa [leftPart_rightAct_blockDiag, hL0], ?_⟩
    intro hzero
    exact hx0 ((rightAct_eq_zero_iff x
      (blockDiagPerm (m := m) (n := n) α τ)).1 hzero)
  · rintro ⟨hL0, hx0⟩
    refine ⟨?_, ?_⟩
    · exact (rightAct_eq_zero_iff (leftPart x) α).1
        (by simpa [leftPart_rightAct_blockDiag] using hL0)
    · intro hzero
      apply hx0
      subst x
      simp

theorem seamSource_rightAct_iff
    (α : Perm m) (hα : α ∈ A)
    (τ : Perm n) (hτ : τ ∈ B) (x : BoolSeq (m + n)) :
    x ∈ d.seamSource ↔
      x.rightAct (blockDiagPerm (m := m) (n := n) α τ) ∈ d.seamSource := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * ⟨α, hα⟩, (d.sourceRow_rightAct α hα τ hτ a).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨b * (⟨α, hα⟩ : A)⁻¹, ?_⟩
    have hback := congrArg
      (fun z : BoolSeq (m + n) =>
        z.rightAct
          (blockDiagPerm (m := m) (n := n) α τ)⁻¹) hb
    calc
      d.sourceRow (b * (⟨α, hα⟩ : A)⁻¹)
          = (d.sourceRow b).rightAct
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹) := by
                symm
                simpa using d.sourceRow_rightAct α⁻¹ (A.inv_mem hα)
                  τ⁻¹ (B.inv_mem hτ) b
      _ = (d.sourceRow b).rightAct
              (blockDiagPerm (m := m) (n := n) α τ)⁻¹ := by
                rw [blockDiagPerm_inv_local]
      _ = (x.rightAct
              (blockDiagPerm (m := m) (n := n) α τ)).rightAct
              (blockDiagPerm (m := m) (n := n) α τ)⁻¹ := by rw [hb]
      _ = x := by ext i; simp [BoolSeq.rightAct]

theorem nontrivialCompiledMap_of_pureLeft
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hx : x ∈ pureLeftRows m n) :
    d.nontrivialCompiledMap x =
      joinSeq (d.leftEndpoint.map (leftPart x)) BoolSeq.one := by
  classical
  rcases hx with ⟨hR0, hx0, _⟩
  simp [nontrivialCompiledMap, subdirectSeamCompiledCore, pureLeftRows,
    pureRightRows, hSeal, hR0, hx0]

theorem nontrivialCompiledMap_of_pureRight
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ pureLeftRows m n)
    (hx : x ∈ pureRightRows m n) :
    d.nontrivialCompiledMap x =
      joinSeq BoolSeq.one (d.rightEndpoint.map (rightPart x)) := by
  classical
  rcases hx with ⟨hL0, hx0⟩
  have hRnon : rightPart x ≠ BoolSeq.zero := by
    intro hR0
    exact hNotPureLeft ⟨hR0, hx0, hSeal⟩
  simp [nontrivialCompiledMap, subdirectSeamCompiledCore, pureLeftRows,
    pureRightRows, hSeal, hRnon, hL0, hx0]

theorem nontrivialCompiledMap_of_seam
    {x : BoolSeq (m + n)} (hx : x ∈ d.seamSource) :
    d.nontrivialCompiledMap x = d.seamOutput x := by
  classical
  have hmixed := d.seamSource_mixed hx
  have hSeal : x ≠ leftBlockIndicator m n := by
    intro h
    apply hmixed.2
    simpa [h, leftBlockIndicator]
  simp [nontrivialCompiledMap, subdirectSeamCompiledCore, pureLeftRows,
    pureRightRows, hSeal, hmixed.1, hmixed.2, hx]

theorem nontrivialCompiledMap_of_background
    {x : BoolSeq (m + n)}
    (hSeal : x ≠ leftBlockIndicator m n)
    (hNotPureLeft : x ∉ pureLeftRows m n)
    (hNotPureRight : x ∉ pureRightRows m n)
    (hNotSeam : x ∉ d.seamSource) :
    d.nontrivialCompiledMap x = x.complement := by
  classical
  simp [nontrivialCompiledMap, subdirectSeamCompiledCore, hSeal,
    hNotPureLeft, hNotPureRight, hNotSeam]

theorem target_le_nontrivial_symm :
    d.target ≤ Sym d.nontrivialCompiledMap := by
  intro σ hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl, hPhase⟩
  intro x
  let block := blockDiagPerm (m := m) (n := n) α τ
  by_cases hSeal : x = leftBlockIndicator m n
  · subst x
    have hSealAct :
        (leftBlockIndicator m n).rightAct block =
          leftBlockIndicator m n :=
      leftBlockIndicator_rightAct_blockDiag α τ
    simp [nontrivialCompiledMap, subdirectSeamCompiledCore, block, hSealAct]
  · by_cases hPureLeft : x ∈ pureLeftRows m n
    · have hPureLeftAct : x.rightAct block ∈ pureLeftRows m n :=
        (d.pureLeft_rightAct_iff α τ x).1 hPureLeft
      have hSealAct : x.rightAct block ≠ leftBlockIndicator m n := by
        exact mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
      rw [d.nontrivialCompiledMap_of_pureLeft hSealAct hPureLeftAct,
        d.nontrivialCompiledMap_of_pureLeft hSeal hPureLeft]
      simp only [block, leftPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag,
        boolSeq_one_rightAct]
      rw [d.leftEndpoint_isGMap α hα (leftPart x)]
    · by_cases hPureRight : x ∈ pureRightRows m n
      · have hPureRightAct : x.rightAct block ∈ pureRightRows m n :=
          (d.pureRight_rightAct_iff α τ x).1 hPureRight
        have hPureLeftAct : x.rightAct block ∉ pureLeftRows m n :=
          mt (d.pureLeft_rightAct_iff α τ x).2 hPureLeft
        have hSealAct : x.rightAct block ≠ leftBlockIndicator m n :=
          mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
        rw [d.nontrivialCompiledMap_of_pureRight hSealAct hPureLeftAct hPureRightAct,
          d.nontrivialCompiledMap_of_pureRight hSeal hPureLeft hPureRight]
        simp only [block, rightPart_rightAct_blockDiag, joinSeq_rightAct_blockDiag,
          boolSeq_one_rightAct]
        rw [d.rightEndpoint_isGMap τ hτ (rightPart x)]
      · by_cases hSeam : x ∈ d.seamSource
        · rcases hSeam with ⟨a, rfl⟩
          rw [d.sourceRow_rightAct α hα τ hτ a,
            d.nontrivialCompiledMap_sourceRow,
            d.nontrivialCompiledMap_sourceRow]
          calc
            d.outputRow (a * ⟨α, hα⟩)
                = d.outputPhaseRow (d.φ a * d.φ ⟨α, hα⟩) := by
                    simp [outputRow, map_mul]
            _ = d.outputPhaseRow (d.φ a * d.ψ ⟨τ, hτ⟩) := by rw [hPhase]
            _ = (d.outputRow a).rightAct block := by
                  simpa [outputRow, block] using
                    (d.outputPhaseRow_rightAct α hα τ hτ (d.φ a)).symm
        · have hSealAct : x.rightAct block ≠ leftBlockIndicator m n :=
            mt (d.blockSeal_rightAct_iff α τ x).2 hSeal
          have hPureLeftAct : x.rightAct block ∉ pureLeftRows m n :=
            mt (d.pureLeft_rightAct_iff α τ x).2 hPureLeft
          have hPureRightAct : x.rightAct block ∉ pureRightRows m n :=
            mt (d.pureRight_rightAct_iff α τ x).2 hPureRight
          have hSeamAct : x.rightAct block ∉ d.seamSource :=
            mt (d.seamSource_rightAct_iff α hα τ hτ x).2 hSeam
          rw [d.nontrivialCompiledMap_of_background hSealAct hPureLeftAct
              hPureRightAct hSeamAct,
            d.nontrivialCompiledMap_of_background hSeal hPureLeft hPureRight hSeam]
          exact (boolSeq_complement_rightAct x block).symm

/-- In the nontrivial quotient branch the concrete compiler has exactly the
requested fibre-product symmetry group. -/
theorem nontrivialCompiledMap_symm_eq :
    Sym d.nontrivialCompiledMap = d.target := by
  apply le_antisymm
  · intro σ hσ
    have hAmbient : σ ∈ A.blockDiag B := d.nontrivial_symm_le_ambient hσ
    rw [mem_blockDiag_iff] at hAmbient
    rcases hAmbient with ⟨α, hα, τ, hτ, rfl⟩
    apply (d.mem_target_iff_phase_eq α hα τ hτ).2
    have hAt := hσ (d.sourceRow (1 : A))
    rw [d.sourceRow_rightAct α hα τ hτ 1,
      d.nontrivialCompiledMap_sourceRow,
      d.nontrivialCompiledMap_sourceRow] at hAt
    apply d.outputPhaseRow_injective
    calc
      d.outputPhaseRow (d.φ ⟨α, hα⟩)
          = d.outputRow ((1 : A) * ⟨α, hα⟩) := by
              simp [outputRow]
      _ = (d.outputRow (1 : A)).rightAct
            (blockDiagPerm (m := m) (n := n) α τ) := hAt
      _ = d.outputPhaseRow (d.φ (1 : A) * d.ψ ⟨τ, hτ⟩) := by
            simpa [outputRow] using
              d.outputPhaseRow_rightAct α hα τ hτ (d.φ (1 : A))
      _ = d.outputPhaseRow (d.ψ ⟨τ, hτ⟩) := by simp
  · exact d.target_le_nontrivial_symm

theorem nontrivialCompiledMap_fixedPointFree :
    FixedPointFree d.nontrivialCompiledMap := by
  intro x hx
  by_cases hSeal : x = leftBlockIndicator m n
  · subst x
    have hMarkerNeZero :
        leftBlockIndicator m n ≠ (BoolSeq.zero : BoolSeq (m + n)) :=
      leftBlockIndicator_ne_zero_of_nonzero_left d.marker_ne_zero
    have hZeroEq :
        (BoolSeq.zero : BoolSeq (m + n)) = leftBlockIndicator m n := by
      simpa [nontrivialCompiledMap, subdirectSeamCompiledCore] using hx
    exact hMarkerNeZero hZeroEq.symm
  · by_cases hPureLeft : x ∈ pureLeftRows m n
    · have hOut := d.nontrivialCompiledMap_of_pureLeft hSeal hPureLeft
      have hright := congrArg rightPart hx
      have hOneEq : (BoolSeq.one : BoolSeq n) = rightPart x := by
        simpa [hOut] using hright
      exact boolSeq_one_ne_zero d.n_ne_zero (hOneEq.trans hPureLeft.1)
    · by_cases hPureRight : x ∈ pureRightRows m n
      · have hOut := d.nontrivialCompiledMap_of_pureRight hSeal hPureLeft hPureRight
        have hleft := congrArg leftPart hx
        have hOneEq : (BoolSeq.one : BoolSeq m) = leftPart x := by
          simpa [hOut] using hleft
        exact boolSeq_one_ne_zero d.m_ne_zero (hOneEq.trans hPureRight.1)
      · by_cases hSeam : x ∈ d.seamSource
        · have hOut := d.nontrivialCompiledMap_of_seam hSeam
          apply d.seamOutput_ne_self hSeam
          simpa [hOut] using hx
        · have hOut :=
            d.nontrivialCompiledMap_of_background hSeal hPureLeft hPureRight hSeam
          apply boolSeq_complement_ne_self (by
            intro hmn
            exact d.m_ne_zero (Nat.eq_zero_of_add_eq_zero_right hmn)) x
          simpa [hOut] using hx

theorem nontrivialCompiledMap_endpointSwap :
    EndpointSwap d.nontrivialCompiledMap := by
  constructor
  · have hSeal : (BoolSeq.zero : BoolSeq (m + n)) ≠ leftBlockIndicator m n := by
      intro h
      have hleft := congrArg leftPart h
      exact boolSeq_one_ne_zero d.m_ne_zero (by
        simpa [leftBlockIndicator] using hleft.symm)
    have hNotPureLeft : (BoolSeq.zero : BoolSeq (m + n)) ∉ pureLeftRows m n := by
      intro h
      exact h.2.1 rfl
    have hNotPureRight : (BoolSeq.zero : BoolSeq (m + n)) ∉ pureRightRows m n := by
      intro h
      exact h.2 rfl
    simp [nontrivialCompiledMap, subdirectSeamCompiledCore, hSeal,
      hNotPureLeft, hNotPureRight, d.zero_not_mem_seamSource]
  · have hSeal : (BoolSeq.one : BoolSeq (m + n)) ≠ leftBlockIndicator m n := by
      intro h
      have hright := congrArg rightPart h
      exact boolSeq_one_ne_zero d.n_ne_zero (by
        simpa [leftBlockIndicator] using hright)
    have hNotPureLeft : (BoolSeq.one : BoolSeq (m + n)) ∉ pureLeftRows m n := by
      intro h
      exact boolSeq_one_ne_zero d.n_ne_zero h.1
    have hNotPureRight : (BoolSeq.one : BoolSeq (m + n)) ∉ pureRightRows m n := by
      intro h
      exact boolSeq_one_ne_zero d.m_ne_zero h.1
    simp [nontrivialCompiledMap, subdirectSeamCompiledCore, hSeal,
      hNotPureLeft, hNotPureRight, d.one_not_mem_seamSource]

end Nontrivial

theorem target_eq_blockDiag_of_subsingleton
    (hQ : Subsingleton Q) :
    d.target = A.blockDiag B := by
  ext σ
  constructor
  · intro hσ
    exact d.target_le_ambient hσ
  · intro hσ
    rw [mem_blockDiag_iff] at hσ
    rcases hσ with ⟨α, hα, τ, hτ, rfl⟩
    exact ⟨α, hα, τ, hτ, rfl,
      hQ.elim (d.φ ⟨α, hα⟩) (d.ψ ⟨τ, hτ⟩)⟩

abbrev directProductMap :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  productDirectFPFEndpointSwap d.leftEndpoint.map d.rightEndpoint.map

theorem directProductMap_endpointSwap :
    EndpointSwap d.directProductMap := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap] using
    endpointSwap_productDirectFPFEndpointSwap
      (fG := d.leftEndpoint.map) (fH := d.rightEndpoint.map)

theorem directProductMap_symm_eq :
    Sym d.directProductMap = A.blockDiag B := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap, d.leftEndpoint.sym_eq, d.rightEndpoint.sym_eq] using
    Sym_productDirectFPFEndpointSwap_eq_blockDiag
      d.leftEndpoint.endpointSwap d.rightEndpoint.endpointSwap

theorem directProductMap_fixedPointFree :
    FixedPointFree d.directProductMap := by
  haveI : NeZero m := ⟨d.m_ne_zero⟩
  haveI : NeZero n := ⟨d.n_ne_zero⟩
  simpa [directProductMap] using
    fixedPointFree_productDirectFPFEndpointSwap
      d.leftEndpoint.fixedPointFree d.rightEndpoint.fixedPointFree

/-- Final explicit Boolean map, using the ordinary product compiler only when
the quotient has one phase and the directed seam carries no coupling data. -/
noncomputable def compiledMap :
    BoolSeq (m + n) → BoolSeq (m + n) := by
  classical
  by_cases hQ : Subsingleton Q
  · exact d.directProductMap
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    exact d.nontrivialCompiledMap

/-- On every nontrivial quotient, the final map realizes each directed
marker-to-coset seam edge. -/
theorem compiledMap_sourceRow [Nontrivial Q] (a : A) :
    d.compiledMap (d.sourceRow a) = d.outputRow a := by
  classical
  have hQ : ¬ Subsingleton Q := not_subsingleton_iff_nontrivial.mpr inferInstance
  unfold compiledMap
  simp [hQ, d.nontrivialCompiledMap_sourceRow]

/-- The final map still swaps the two constant rows, so its exact output datum
can be fed directly into the next prefix step. -/
theorem compiledMap_endpointSwap :
    EndpointSwap d.compiledMap := by
  classical
  unfold compiledMap
  by_cases hQ : Subsingleton Q
  · simp [hQ, d.directProductMap_endpointSwap]
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    simp [hQ, d.nontrivialCompiledMap_endpointSwap]

/-- Actual symmetry equality for the constructed map. -/
theorem compiledMap_symm_eq :
    Sym d.compiledMap = d.target := by
  classical
  unfold compiledMap
  by_cases hQ : Subsingleton Q
  · simp [hQ, d.target_eq_blockDiag_of_subsingleton hQ,
      d.directProductMap_symm_eq]
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    simp [hQ, d.nontrivialCompiledMap_symm_eq]

/-- The constructed marker/coset seam map is fixed-point-free. -/
theorem compiledMap_fixedPointFree :
    FixedPointFree d.compiledMap := by
  classical
  unfold compiledMap
  by_cases hQ : Subsingleton Q
  · simp [hQ, d.directProductMap_fixedPointFree]
  · letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    simp [hQ, d.nontrivialCompiledMap_fixedPointFree]

/-- Every actual symmetry of the final map respects the two ambient blocks. -/
theorem compiledMap_symm_le_ambient :
    Sym d.compiledMap ≤ A.blockDiag B := by
  rw [d.compiledMap_symm_eq]
  exact d.target_le_ambient

/-- Exact endpoint-swap/fixed-point-free datum for the compiled fibre-product
target. -/
noncomputable def targetEndpointSwapFPFDatum :
    EndpointSwapFPFDatum d.target where
  map := d.compiledMap
  endpointSwap := d.compiledMap_endpointSwap
  fixedPointFree := d.compiledMap_fixedPointFree
  sym_eq := d.compiledMap_symm_eq

/-- The right root singleton remembers the `B`-coordinate of target elements
when the seam datum is iterated. -/
def rootSingleton : BoolSeq n :=
  groundSingletonRow d.rootB

/-- Closure marker exported for the next prefix step. -/
def combinedMarker : BoolSeq (m + n) :=
  joinSeq (m := m) (n := n) d.marker d.rootSingleton

@[simp] theorem combinedMarker_rightAct_blockDiag
    (α : Perm m) (τ : Perm n) :
    d.combinedMarker.rightAct
        (blockDiagPerm (m := m) (n := n) α τ) =
      joinSeq (m := m) (n := n)
        (d.marker.rightAct α) (d.rootSingleton.rightAct τ) := by
  simp [combinedMarker, rootSingleton, joinSeq_rightAct_blockDiag]

theorem rootSingleton_rightAct_injective
    {τ₁ τ₂ : Perm n} (hτ₁ : τ₁ ∈ B) (hτ₂ : τ₂ ∈ B)
    (hEq : d.rootSingleton.rightAct τ₁ = d.rootSingleton.rightAct τ₂) :
    τ₁ = τ₂ := by
  have hPointEq : τ₁⁻¹ d.rootB = τ₂⁻¹ d.rootB := by
    apply groundSingletonRow_injective
    simpa [rootSingleton, groundSingletonRow_rightAct] using hEq
  let p : Fin n := τ₁⁻¹ d.rootB
  have hb₁ : ((((⟨τ₁, hτ₁⟩ : B)⁻¹ : B) : Perm n) d.rootB) = p := by
    simp [p]
  have hb₂ : ((((⟨τ₂, hτ₂⟩ : B)⁻¹ : B) : Perm n) d.rootB) = p := by
    simp [p, hPointEq]
  have hInvEq :
      (⟨τ₁, hτ₁⟩ : B)⁻¹ = (⟨τ₂, hτ₂⟩ : B)⁻¹ := by
    calc
      (⟨τ₁, hτ₁⟩ : B)⁻¹ = d.rootMoverB p := by
        exact d.rootMoverB_unique p (((⟨τ₁, hτ₁⟩ : B)⁻¹ : B)) hb₁
      _ = ((⟨τ₂, hτ₂⟩ : B)⁻¹ : B) := by
        symm
        exact d.rootMoverB_unique p (((⟨τ₂, hτ₂⟩ : B)⁻¹ : B)) hb₂
  exact congrArg Subtype.val (inv_injective hInvEq)

/-- The combined marker remembers both the left marker-orbit coordinate and the
right root position, so its orbit under the fibre product is free. -/
theorem combinedMarkerOrbit_injective :
    Function.Injective
      (fun g : d.target =>
        d.combinedMarker.rightAct (g : Perm (m + n))) := by
  intro g₁ g₂ hEq
  rcases g₁ with ⟨σ₁, hσ₁⟩
  rcases g₂ with ⟨σ₂, hσ₂⟩
  change d.combinedMarker.rightAct σ₁ = d.combinedMarker.rightAct σ₂ at hEq
  rcases hσ₁ with ⟨α₁, hα₁, τ₁, hτ₁, hσeq₁, _⟩
  rcases hσ₂ with ⟨α₂, hα₂, τ₂, hτ₂, hσeq₂, _⟩
  have hLeft := congrArg leftPart hEq
  have hA :
      (⟨α₁, hα₁⟩ : A) = ⟨α₂, hα₂⟩ := by
    apply d.markerOrbit_injective
    simpa [hσeq₁, hσeq₂, combinedMarker, rootSingleton,
      joinSeq_rightAct_blockDiag] using hLeft
  have hRight :
      d.rootSingleton.rightAct τ₁ = d.rootSingleton.rightAct τ₂ := by
    have hright := congrArg rightPart hEq
    simpa [hσeq₁, hσeq₂, combinedMarker, rootSingleton,
      joinSeq_rightAct_blockDiag] using hright
  have hτ : τ₁ = τ₂ :=
    d.rootSingleton_rightAct_injective hτ₁ hτ₂ hRight
  have hα : α₁ = α₂ := congrArg Subtype.val hA
  apply Subtype.ext
  calc
    σ₁ = blockDiagPerm (m := m) (n := n) α₁ τ₁ := hσeq₁
    _ = blockDiagPerm (m := m) (n := n) α₂ τ₂ := by simp [hα, hτ]
    _ = σ₂ := hσeq₂.symm

/-- Iterable closure datum for the compiled fibre-product target. -/
noncomputable def markerEndpointFPFDatum :
    MarkerEndpointFPFDatum d.target where
  toEndpointSwapFPFDatum := d.targetEndpointSwapFPFDatum
  marker := d.combinedMarker
  markerOrbit_injective := d.combinedMarkerOrbit_injective

/-- Endpoint representability of the explicit fibre-product target. -/
theorem target_fpfRepresentable :
    FPFRepresentable d.target :=
  ⟨d.compiledMap, d.compiledMap_symm_eq, d.compiledMap_fixedPointFree⟩

theorem q2fpf :
    d.target ≠ ⊥ ∧ Representable d.target → FPFRepresentable d.target := by
  intro _
  exact d.target_fpfRepresentable

end RegularBooleanMarkerGoursatFPFData

end PermGroupBoolean.Q2fpf
