import PermGroupBoolean.Next.RelativeColouringAction
import PermGroupBoolean.Next.RefinedTernaryWrite

open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf
open RefinedCoabelianFPF RefinedTernary

namespace RelativeColouring.Actual

variable {n : ℕ}

noncomputable instance sourceFintype (g : BoolSeq n → BoolSeq n) : Fintype (Source g) :=
  Fintype.ofFinite _

/-- The actual action is on writable sources, not on their G-orbit quotient. -/
def writableAction (g : BoolSeq n → BoolSeq n) : envelope g →* Equiv.Perm (Source g) where
  toFun σ :=
    { toFun := sourceAct g σ
      invFun := sourceAct g σ⁻¹
      left_inv := fun A => by rw [← sourceAct_mul, inv_mul_cancel, sourceAct_one]
      right_inv := fun A => by rw [← sourceAct_mul, mul_inv_cancel, sourceAct_one] }
  map_one' := Equiv.Perm.ext (sourceAct_one g)
  map_mul' σ τ := Equiv.Perm.ext (sourceAct_mul g σ τ)

@[simp] theorem writableAction_apply (g : BoolSeq n → BoolSeq n)
    (σ : envelope g) (A : Source g) : writableAction g σ A = sourceAct g σ A := rfl

def imageH (g : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Source g)) :=
  (writableAction g).range

def imageG (g : BoolSeq n → BoolSeq n) : Subgroup (Equiv.Perm (Source g)) :=
  (ActualSubgroup g).map (writableAction g)

theorem imageG_le_imageH (g : BoolSeq n → BoolSeq n) : imageG g ≤ imageH g :=
  Subgroup.map_le_range _ _

theorem writable_action_orbitClosed (g : BoolSeq n → BoolSeq n) :
    ActionOrbitClosed (writableAction g) (ActualSubgroup g) := by
  intro σ h
  have hi : σ.val⁻¹ ∈ Sym g := by
    apply orbit_kernel ((envelope g).inv_mem σ.property)
    intro A hA
    obtain ⟨τ, hτ, heq⟩ := h ⟨A, hA⟩
    exact ⟨τ.val⁻¹, (Sym g).inv_mem hτ, (congrArg Subtype.val heq).symm⟩
  simpa only [inv_inv] using (Sym g).inv_mem hi

theorem writable_kernel_le (g : BoolSeq n → BoolSeq n) :
    (writableAction g).ker ≤ ActualSubgroup g :=
  action_kernel_le (writable_action_orbitClosed g)

theorem image_orbitClosed (g : BoolSeq n → BoolSeq n) :
    OrbitClosed (imageH g) (imageG g) :=
  action_image_orbitClosed (writable_action_orbitClosed g)

theorem exact_iff_writable (g : BoolSeq n → BoolSeq n) (k : ℕ) :
    ExactColouring k (imageH g) (imageG g) ↔
      ActionExactColouring k (writableAction g) (ActualSubgroup g) :=
  (action_exact_iff_image k (writable_kernel_le g)).symm

def descendSourceColour (g : BoolSeq n → BoolSeq n) {k : ℕ}
    (c : Source g → Fin k)
    (hc : ∀ σ ∈ ActualSubgroup g, ∀ A, c (writableAction g σ A) = c A) :
    SourceOrbit g → Fin k :=
  Quotient.lift c (by
    rintro A B ⟨τ, hτ, heq⟩
    let t : envelope g := ⟨τ⁻¹, sym_le_envelope g ((Sym g).inv_mem hτ)⟩
    have ht : writableAction g t A = B := by
      apply Subtype.ext
      simpa [sourceAct, t] using heq
    have he := hc t ((Sym g).inv_mem hτ) A
    rw [ht] at he
    exact he.symm)

@[simp] theorem descendSourceColour_class (g : BoolSeq n → BoolSeq n) {k : ℕ}
    (c : Source g → Fin k)
    (hc : ∀ σ ∈ ActualSubgroup g, ∀ A, c (writableAction g σ A) = c A)
    (A : Source g) : descendSourceColour g c hc (sourceClass g A) = c A := rfl

/-- Decoding is pointwise on P and does not use an H-action on SourceOrbit. -/
theorem ternaryWrite_preserves_writable_colour (g : BoolSeq n → BoolSeq n)
    (c : SourceOrbit g → Fin 3)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (σ : envelope g) (hσ : σ.val ∈ Sym (ternaryWrite g c)) (A : Source g) :
    c (sourceClass g (writableAction g σ A)) = c (sourceClass g A) := by
  letI := neZero_of_no_fixed_zero g h0
  have hs := (Sym (ternaryWrite g c)).inv_mem hσ A.val
  change ternaryWrite g c (writableAction g σ A).val =
    (ternaryWrite g c A.val).rightAct σ.val⁻¹ at hs
  rw [ternaryWrite_on_source g c (writableAction g σ A),
    ternaryWrite_on_source g c A, ← colourValue_act] at hs
  have hp := writable_proper g h0 h1 (writableAction g σ A).property
  exact colourValue_injective _ hp.1 hp.2 hs

theorem exact_sym_of_writable_colouring (g : BoolSeq n → BoolSeq n)
    (c : Source g → Fin 3)
    (hc : ∀ σ, (∀ A, c (writableAction g σ A) = c A) ↔ σ ∈ ActualSubgroup g)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one) :
    Sym (ternaryWrite g (descendSourceColour g c (fun σ hσ => (hc σ).mpr hσ))) =
      Sym g := by
  let d := descendSourceColour g c (fun σ hσ => (hc σ).mpr hσ)
  apply le_antisymm
  · intro σ hσ
    let s : envelope g := ⟨σ, ternaryWrite_sym_le_envelope g d h0 h1 hσ⟩
    apply (hc s).mp
    intro A
    exact ternaryWrite_preserves_writable_colour g d h0 h1 s hσ A
  · exact sym_le_ternaryWrite g d

/-- A relative-colouring consumer, not an affine-colouring producer. -/
theorem writeback_of_exactColouring (g : BoolSeq n → BoolSeq n)
    (h0 : g BoolSeq.zero ≠ BoolSeq.zero) (h1 : g BoolSeq.one ≠ BoolSeq.one)
    (hcolour : ExactColouring 3 (imageH g) (imageG g)) :
    ∃ c : SourceOrbit g → Fin 3,
      Sym (ternaryWrite g c) = Sym g ∧
      FixedPointFree (ternaryWrite g c) ∧
      (∀ A, A ∉ writable g → ternaryWrite g c A = g A) ∧
      (∀ A, A ∉ saturatedSources g → ternaryWrite g c A = g A) ∧
      (ternaryWrite g c BoolSeq.zero = g BoolSeq.zero ∧
        ternaryWrite g c BoolSeq.one = g BoolSeq.one) ∧
      (∀ A, A ∈ writable g →
        ternaryWrite g c A = BoolSeq.zero ∨ ternaryWrite g c A = BoolSeq.one ∨
          ternaryWrite g c A = A.complement) ∧
      decodedSkeleton g (ternaryWrite g c) = skeleton g := by
  obtain ⟨c, hc⟩ := (exact_iff_writable g 3).mp hcolour
  let d := descendSourceColour g c (fun σ hσ => (hc σ).mpr hσ)
  exact ⟨d, exact_sym_of_writable_colouring g c hc h0 h1,
    ternaryWrite_fpf g d h0 h1,
    fun _ hA => ternaryWrite_outside g d hA,
    fun _ hA => ternaryWrite_outside_saturated g d hA,
    ternaryWrite_endpoints g d h0 h1,
    fun _ hA => ternaryWrite_palette g d hA,
    decodedSkeleton_ternaryWrite g d⟩

end RelativeColouring.Actual
