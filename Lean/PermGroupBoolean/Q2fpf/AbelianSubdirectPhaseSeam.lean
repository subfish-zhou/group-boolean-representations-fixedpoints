import PermGroupBoolean.Q2fpf.SubdirectSeamCodec
import Mathlib.Data.ZMod.Basic

open PermGroupBoolean
open BoolSeq

namespace PermGroupBoolean.Q2fpf

open BooleanQ2
open BooleanQ2.StructuralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Cyclic order-2 phase alias, convenient for sign/parity seams. -/
abbrev C2Phase := Multiplicative (ZMod 2)

/-- Cyclic order-3 phase alias, convenient for 3-cycle seams. -/
abbrev C3Phase := Multiplicative (ZMod 3)

def phaseSeamSource {A : Type*} {m n : ℕ}
    (sourceRow : A → BoolSeq (m + n)) : Set (BoolSeq (m + n)) :=
  Set.range sourceRow

noncomputable def phaseSeamIndex {A : Type*} {m n : ℕ}
    (sourceRow : A → BoolSeq (m + n))
    {x : BoolSeq (m + n)}
    (hx : x ∈ phaseSeamSource sourceRow) : A :=
  Classical.choose hx

theorem phaseSeamIndex_spec {A : Type*} {m n : ℕ}
    (sourceRow : A → BoolSeq (m + n))
    {x : BoolSeq (m + n)}
    (hx : x ∈ phaseSeamSource sourceRow) :
    sourceRow (phaseSeamIndex sourceRow hx) = x :=
  Classical.choose_spec hx

noncomputable def phaseSeamOutput {A : Type*} {m n : ℕ}
    (sourceRow outputRow : A → BoolSeq (m + n))
    (x : BoolSeq (m + n)) : BoolSeq (m + n) := by
  classical
  exact
    if hx : x ∈ phaseSeamSource sourceRow then
      outputRow (phaseSeamIndex sourceRow hx)
    else
      x.complement

theorem phaseSeamOutput_of_mem {A : Type*} {m n : ℕ}
    (sourceRow outputRow : A → BoolSeq (m + n))
    {x : BoolSeq (m + n)}
    (hx : x ∈ phaseSeamSource sourceRow) :
    phaseSeamOutput sourceRow outputRow x =
      outputRow (phaseSeamIndex sourceRow hx) := by
  classical
  unfold phaseSeamOutput
  simp [hx]

def phaseDirectedSeam {A : Type*} {m n : ℕ}
    (sourceRow outputRow : A → BoolSeq (m + n)) :
    Set (BoolSeq (m + n) × BoolSeq (m + n)) :=
  { p | ∃ a : A, p = (sourceRow a, outputRow a) }

@[simp] theorem blockDiagPerm_inv {m n : ℕ}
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
            = Fin.castAdd n i := by
                simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ (Fin.castAdd n i)) := by
                rw [blockDiagPerm_apply_castAdd, blockDiagPerm_apply_castAdd]
                simp
      )
    (fun j => by
      apply (blockDiagPerm (m := m) (n := n) α τ).injective
      calc
        blockDiagPerm (m := m) (n := n) α τ
            ((blockDiagPerm (m := m) (n := n) α τ)⁻¹ (Fin.natAdd m j))
            = Fin.natAdd m j := by
                simp
        _ = blockDiagPerm (m := m) (n := n) α τ
              (blockDiagPerm (m := m) (n := n) α⁻¹ τ⁻¹ (Fin.natAdd m j)) := by
                rw [blockDiagPerm_apply_natAdd, blockDiagPerm_apply_natAdd]
                simp
      )
    k

theorem phaseSeamOutput_sourceRow {A : Type*} {m n : ℕ}
    (sourceRow outputRow : A → BoolSeq (m + n))
    (hsource : Function.Injective sourceRow)
    (a : A) :
    phaseSeamOutput sourceRow outputRow (sourceRow a) = outputRow a := by
  classical
  have hx : sourceRow a ∈ phaseSeamSource sourceRow := ⟨a, rfl⟩
  have hIndex : phaseSeamIndex sourceRow hx = a := by
    apply hsource
    simpa using phaseSeamIndex_spec sourceRow hx
  calc
    phaseSeamOutput sourceRow outputRow (sourceRow a)
        = outputRow (phaseSeamIndex sourceRow hx) :=
          phaseSeamOutput_of_mem sourceRow outputRow hx
    _ = outputRow a := by rw [hIndex]

theorem phaseDirectedSeam_spec {A : Type*} {m n : ℕ}
    (sourceRow outputRow : A → BoolSeq (m + n))
    (hsource : Function.Injective sourceRow) :
    phaseDirectedSeam sourceRow outputRow =
      { p |
          p.1 ∈ phaseSeamSource sourceRow ∧
            p.2 = phaseSeamOutput sourceRow outputRow p.1 } := by
  ext p
  constructor
  · rintro ⟨a, hp⟩
    rcases hp
    refine ⟨⟨a, rfl⟩, ?_⟩
    simpa using (phaseSeamOutput_sourceRow sourceRow outputRow hsource a).symm
  · rintro ⟨hx, hy⟩
    rcases hx with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hy' : p.2 = outputRow a := by
      calc
        p.2 = phaseSeamOutput sourceRow outputRow p.1 := hy
        _ = phaseSeamOutput sourceRow outputRow (sourceRow a) := by rw [ha]
        _ = outputRow a := phaseSeamOutput_sourceRow sourceRow outputRow hsource a
    exact Prod.ext ha.symm hy'

structure AbelianSubdirectPhaseSeamData
    (A : Type*) [Fintype A] [DecidableEq A] [CommGroup A]
    (m n : ℕ) (G : Subgroup (Perm (m + n))) where
  left_nonempty : m ≠ 0
  right_nonempty : n ≠ 0

  leftFactor : Subgroup (Perm m)
  rightFactor : Subgroup (Perm n)

  leftEndpoint : BoolSeq m → BoolSeq m
  rightEndpoint : BoolSeq n → BoolSeq n
  leftEndpoint_fixedPointFree : FixedPointFree leftEndpoint
  rightEndpoint_fixedPointFree : FixedPointFree rightEndpoint
  leftEndpoint_isGMap : IsGMap leftFactor leftEndpoint
  rightEndpoint_isGMap : IsGMap rightFactor rightEndpoint
  leftEndpoint_symm : Sym leftEndpoint = leftFactor
  rightEndpoint_symm : Sym rightEndpoint = rightFactor
  leftEndpoint_transitive : MulAction.IsPretransitive leftFactor (Fin m)
  rightEndpoint_transitive : MulAction.IsPretransitive rightFactor (Fin n)

  leftPhase : leftFactor →* A
  rightPhase : rightFactor →* A

  sourceRow : A → BoolSeq (m + n)
  outputRow : A → BoolSeq (m + n)
  sourceRow_injective : Function.Injective sourceRow
  outputRow_injective : Function.Injective outputRow
  sourceRow_mixed :
    ∀ a : A,
      leftPart (sourceRow a) ≠ BoolSeq.zero ∧
        rightPart (sourceRow a) ≠ BoolSeq.zero
  outputRow_ne_source :
    ∀ a : A, outputRow a ≠ sourceRow a
  outputRow_ne_sourceComplement :
    ∀ a : A, outputRow a ≠ (sourceRow a).complement

  sourceRow_rightAct :
    ∀ (α : Perm m) (hα : α ∈ leftFactor)
      (τ : Perm n) (_hτ : τ ∈ rightFactor) (a : A),
      (sourceRow a).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        sourceRow (a * leftPhase ⟨α, hα⟩)
  outputRow_rightAct :
    ∀ (α : Perm m) (_hα : α ∈ leftFactor)
      (τ : Perm n) (hτ : τ ∈ rightFactor) (a : A),
      (outputRow a).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        outputRow (a * rightPhase ⟨τ, hτ⟩)

  target_le_ambient : G ≤ leftFactor.blockDiag rightFactor
  symm_le_ambient :
    Sym (subdirectSeamCompiledCore m n leftEndpoint rightEndpoint
      (phaseSeamSource sourceRow)
      (phaseSeamOutput sourceRow outputRow)) ≤
        leftFactor.blockDiag rightFactor
  mem_target_iff_phase_eq :
    ∀ (α : Perm m) (hα : α ∈ leftFactor)
      (τ : Perm n) (hτ : τ ∈ rightFactor),
      blockDiagPerm (m := m) (n := n) α τ ∈ G ↔
        leftPhase ⟨α, hα⟩ = rightPhase ⟨τ, hτ⟩

namespace AbelianSubdirectPhaseSeamData

variable {A : Type*} [Fintype A] [DecidableEq A] [CommGroup A]
variable {m n : ℕ}
variable {G : Subgroup (Perm (m + n))}

def seamSource (d : AbelianSubdirectPhaseSeamData A m n G) :
    Set (BoolSeq (m + n)) :=
  phaseSeamSource d.sourceRow

noncomputable def seamOutput (d : AbelianSubdirectPhaseSeamData A m n G) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  phaseSeamOutput d.sourceRow d.outputRow

def directedSeam (d : AbelianSubdirectPhaseSeamData A m n G) :
    Set (BoolSeq (m + n) × BoolSeq (m + n)) :=
  phaseDirectedSeam d.sourceRow d.outputRow

@[simp] theorem seamOutput_sourceRow
    (d : AbelianSubdirectPhaseSeamData A m n G) (a : A) :
    d.seamOutput (d.sourceRow a) = d.outputRow a := by
  exact phaseSeamOutput_sourceRow d.sourceRow d.outputRow d.sourceRow_injective a

theorem directedSeam_spec
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    d.directedSeam =
      { p |
          p.1 ∈ d.seamSource ∧
            p.2 = d.seamOutput p.1 } := by
  exact phaseDirectedSeam_spec d.sourceRow d.outputRow d.sourceRow_injective

theorem seamSource_mixed
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    leftPart x ≠ BoolSeq.zero ∧ rightPart x ≠ BoolSeq.zero := by
  rcases hx with ⟨a, rfl⟩
  exact d.sourceRow_mixed a

theorem seamOutput_ne_self
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    d.seamOutput x ≠ x := by
  rcases hx with ⟨a, rfl⟩
  simpa [d.seamOutput_sourceRow a] using d.outputRow_ne_source a

theorem seamOutput_ne_complement
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {x : BoolSeq (m + n)}
    (hx : x ∈ d.seamSource) :
    d.seamOutput x ≠ x.complement := by
  rcases hx with ⟨a, rfl⟩
  simpa [d.seamOutput_sourceRow a] using d.outputRow_ne_sourceComplement a

theorem preserves_directedSeam_of_phase_eq
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {α : Perm m} (hα : α ∈ d.leftFactor)
    {τ : Perm n} (hτ : τ ∈ d.rightFactor)
    (hPhase : d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) := by
  intro p hp
  rcases hp with ⟨a, rfl⟩
  refine ⟨a * d.leftPhase ⟨α, hα⟩, ?_⟩
  apply Prod.ext
  · simpa using d.sourceRow_rightAct α hα τ hτ a
  · simpa [hPhase] using d.outputRow_rightAct α hα τ hτ a

theorem phase_eq_of_preserves_directedSeam
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {α : Perm m} (hα : α ∈ d.leftFactor)
    {τ : Perm n} (hτ : τ ∈ d.rightFactor)
    (hPres : preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ)) :
    d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩ := by
  have hBase :
      (d.sourceRow (1 : A), d.outputRow (1 : A)) ∈ d.directedSeam := by
    exact ⟨1, rfl⟩
  have hMoved := hPres (d.sourceRow (1 : A), d.outputRow (1 : A)) hBase
  rcases hMoved with ⟨b, hb⟩
  have hSource :
      (d.sourceRow (1 : A)).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        d.sourceRow b := by
    simpa using congrArg Prod.fst hb
  have hOutput :
      (d.outputRow (1 : A)).rightAct (blockDiagPerm (m := m) (n := n) α τ) =
        d.outputRow b := by
    simpa using congrArg Prod.snd hb
  have hLeftEq : d.leftPhase ⟨α, hα⟩ = b := by
    apply d.sourceRow_injective
    calc
      d.sourceRow (d.leftPhase ⟨α, hα⟩)
          = d.sourceRow ((1 : A) * d.leftPhase ⟨α, hα⟩) := by simp
      _ = (d.sourceRow (1 : A)).rightAct (blockDiagPerm (m := m) (n := n) α τ) := by
            simpa using (d.sourceRow_rightAct α hα τ hτ (1 : A)).symm
      _ = d.sourceRow b := hSource
  have hRightEq : d.rightPhase ⟨τ, hτ⟩ = b := by
    apply d.outputRow_injective
    calc
      d.outputRow (d.rightPhase ⟨τ, hτ⟩)
          = d.outputRow ((1 : A) * d.rightPhase ⟨τ, hτ⟩) := by simp
      _ = (d.outputRow (1 : A)).rightAct (blockDiagPerm (m := m) (n := n) α τ) := by
            simpa using (d.outputRow_rightAct α hα τ hτ (1 : A)).symm
      _ = d.outputRow b := hOutput
  exact hLeftEq.trans hRightEq.symm

theorem preserves_directedSeam_iff_phase_eq
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {α : Perm m} (hα : α ∈ d.leftFactor)
    {τ : Perm n} (hτ : τ ∈ d.rightFactor) :
    preservesPairwise d.directedSeam
      (blockDiagPerm (m := m) (n := n) α τ) ↔
        d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩ := by
  constructor
  · exact d.phase_eq_of_preserves_directedSeam hα hτ
  · exact d.preserves_directedSeam_of_phase_eq hα hτ

theorem preserves_inverse_directedSeam_of_phase_eq
    (d : AbelianSubdirectPhaseSeamData A m n G)
    {α : Perm m} (hα : α ∈ d.leftFactor)
    {τ : Perm n} (hτ : τ ∈ d.rightFactor)
    (hPhase : d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩) :
    preservesPairwise d.directedSeam
      ((blockDiagPerm (m := m) (n := n) α τ)⁻¹) := by
  have hαinv : α⁻¹ ∈ d.leftFactor := d.leftFactor.inv_mem hα
  have hτinv : τ⁻¹ ∈ d.rightFactor := d.rightFactor.inv_mem hτ
  have hPhaseInv :
      d.leftPhase ⟨α⁻¹, hαinv⟩ = d.rightPhase ⟨τ⁻¹, hτinv⟩ := by
    calc
      d.leftPhase ⟨α⁻¹, hαinv⟩ = (d.leftPhase ⟨α, hα⟩)⁻¹ := by
        change d.leftPhase ((⟨α, hα⟩ : d.leftFactor)⁻¹) = (d.leftPhase ⟨α, hα⟩)⁻¹
        exact d.leftPhase.map_inv ⟨α, hα⟩
      _ = (d.rightPhase ⟨τ, hτ⟩)⁻¹ := by
        exact congrArg Inv.inv hPhase
      _ = d.rightPhase ⟨τ⁻¹, hτinv⟩ := by
        change (d.rightPhase ⟨τ, hτ⟩)⁻¹ = d.rightPhase ((⟨τ, hτ⟩ : d.rightFactor)⁻¹)
        exact (d.rightPhase.map_inv ⟨τ, hτ⟩).symm
  simpa [blockDiagPerm_inv] using
    d.preserves_directedSeam_of_phase_eq hαinv hτinv hPhaseInv

theorem coupling_decoder
    (d : AbelianSubdirectPhaseSeamData A m n G)
    (σ : Perm (m + n))
    (hσ : σ ∈ d.leftFactor.blockDiag d.rightFactor) :
    σ ∈ G ↔
      preservesPairwise d.directedSeam σ ∧
        preservesPairwise d.directedSeam σ⁻¹ := by
  rw [mem_blockDiag_iff] at hσ
  rcases hσ with ⟨α, hα, τ, hτ, rfl⟩
  constructor
  · intro hMem
    have hPhase :
        d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩ :=
      (d.mem_target_iff_phase_eq α hα τ hτ).1 hMem
    exact ⟨d.preserves_directedSeam_of_phase_eq hα hτ hPhase,
      d.preserves_inverse_directedSeam_of_phase_eq hα hτ hPhase⟩
  · rintro ⟨hForward, _hBackward⟩
    have hPhase :
        d.leftPhase ⟨α, hα⟩ = d.rightPhase ⟨τ, hτ⟩ :=
      d.phase_eq_of_preserves_directedSeam hα hτ hForward
    exact (d.mem_target_iff_phase_eq α hα τ hτ).2 hPhase

noncomputable def toSubdirectSeamCodecData
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    SubdirectSeamCodecData m n G where
  left_nonempty := d.left_nonempty
  right_nonempty := d.right_nonempty
  leftFactor := d.leftFactor
  rightFactor := d.rightFactor
  leftEndpoint := d.leftEndpoint
  rightEndpoint := d.rightEndpoint
  leftEndpoint_fixedPointFree := d.leftEndpoint_fixedPointFree
  rightEndpoint_fixedPointFree := d.rightEndpoint_fixedPointFree
  leftEndpoint_isGMap := d.leftEndpoint_isGMap
  rightEndpoint_isGMap := d.rightEndpoint_isGMap
  leftEndpoint_symm := d.leftEndpoint_symm
  rightEndpoint_symm := d.rightEndpoint_symm
  leftEndpoint_transitive := d.leftEndpoint_transitive
  rightEndpoint_transitive := d.rightEndpoint_transitive
  seamSource := d.seamSource
  seamOutput := d.seamOutput
  seamSource_mixed := fun _ hx => d.seamSource_mixed hx
  seamOutput_ne_self := fun _ hx => d.seamOutput_ne_self hx
  seamOutput_ne_complement := fun _ hx => d.seamOutput_ne_complement hx
  directedSeam := d.directedSeam
  directedSeam_spec := d.directedSeam_spec
  target_le_ambient := d.target_le_ambient
  symm_le_ambient := d.symm_le_ambient
  coupling_decoder := d.coupling_decoder

noncomputable def compiledMap
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    BoolSeq (m + n) → BoolSeq (m + n) :=
  d.toSubdirectSeamCodecData.subdirectSeamCompiled

theorem compiledMap_fixedPointFree
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    FixedPointFree d.compiledMap := by
  exact d.toSubdirectSeamCodecData.subdirectSeamCompiled_fixedPointFree

theorem compiledMap_isGMap
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    IsGMap G d.compiledMap := by
  exact d.toSubdirectSeamCodecData.subdirectSeamCompiled_isGMap

theorem compiledMap_symm_eq
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    Sym d.compiledMap = G := by
  exact d.toSubdirectSeamCodecData.sym_subdirectSeamCompiled_eq

theorem compiledMap_fpfRepresentable
    (d : AbelianSubdirectPhaseSeamData A m n G) :
    FPFRepresentable G := by
  exact d.toSubdirectSeamCodecData.subdirectSeamCompiled_fpfRepresentable

end AbelianSubdirectPhaseSeamData

end PermGroupBoolean.Q2fpf
