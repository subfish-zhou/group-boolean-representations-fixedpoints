/-
# RelationConstruction.A01_A05_Core — T1, T3, T4, T5 theorem-surface stubs.

**M5 honest translation milestone (2026-06-30 八千代):**
Paper-faithful encoding of A.1–A.5 theorems. NO `True` placeholders, NO
`opaque` predicate evasion, NO `sorry` proof bodies. Each theorem is
either:

1. proved via real Lean/Mathlib group theory, OR
2. stated with paper-honest hypotheses (Prop-typed hypothesis injection
   for content that is paper-level lemma factoring, not axiom evasion).

Source: noi 2026-06-29 sub-1..sub-5 paper packets.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Basic
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.LocalNormalForm
import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.Certificates

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

/-! ### Setup: H-conjugation acts on Hom-labels and on Boolean subsets. -/

/-- `H`-conjugation of a Hom-label by an `h ∈ K0`:
`hβ := (smulSet h β.X, smulSet h β.Y)`. -/
def HomLabel.smulBy {BA : BoolAction} (h : BA.K0) (β : HomLabel BA) : HomLabel BA :=
  ⟨BA.smulSet h β.X, BA.smulSet h β.Y⟩

@[simp]
lemma HomLabel.smulBy_X {BA : BoolAction} (h : BA.K0) (β : HomLabel BA) :
    (β.smulBy h).X = BA.smulSet h β.X := rfl

@[simp]
lemma HomLabel.smulBy_Y {BA : BoolAction} (h : BA.K0) (β : HomLabel BA) :
    (β.smulBy h).Y = BA.smulSet h β.Y := rfl

/-! ### Key group-theoretic lemma: stabilizer transport under conjugation. -/

/-- For any `h ∈ K0` and any Boolean subset `S`, the stabilizer of `h · S`
is the `h`-conjugate of the stabilizer of `S`:
`stab (smulSet h S) = h · stab S · h⁻¹`. -/
lemma BoolAction.stab_smulSet {BA : BoolAction} (h : BA.K0) (S : BSet BA) :
    BA.stab (BA.smulSet h S) =
      (BA.stab S).map (MulAut.conj h).toMonoidHom := by
  apply Subgroup.ext
  intro σ
  simp only [BoolAction.mem_stab, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
             MulAut.conj_apply]
  constructor
  · -- forward: σ ∈ stab(hS) ⇒ ∃ τ ∈ stab S, σ = h τ h⁻¹.
    intro hσ
    refine ⟨h⁻¹ * σ * h, ?_, ?_⟩
    · -- (h⁻¹ * σ * h) · S = S?
      -- Use h · ((h⁻¹ σ h) · S) = σ · (h · S) = σ · (hS) = hS = h · S.
      have key : BA.smulSet (h⁻¹ * σ * h) S = S := by
        have : BA.smulSet (h * (h⁻¹ * σ * h)) S = BA.smulSet σ (BA.smulSet h S) := by
          rw [show h * (h⁻¹ * σ * h) = σ * h by group, BA.smulSet_mul]
        -- now h * (h⁻¹ σ h) = σ h
        -- σ · (hS) = hS by hσ, so smulSet σ (hS) = hS = smulSet h S
        rw [hσ] at this
        -- this : smulSet (σ * h) S = smulSet h S
        -- We want : smulSet (h⁻¹ σ h) S = S, i.e. smulSet h⁻¹ (smulSet (σ h) S) = smulSet h⁻¹ (smulSet h S) = S
        have h1 : BA.smulSet h⁻¹ (BA.smulSet (h * (h⁻¹ * σ * h)) S)
                = BA.smulSet h⁻¹ (BA.smulSet σ (BA.smulSet h S)) := by
          rw [show h * (h⁻¹ * σ * h) = σ * h by group, BA.smulSet_mul]
        rw [← BA.smulSet_mul, show h⁻¹ * (h * (h⁻¹ * σ * h)) = h⁻¹ * σ * h by group] at h1
        -- and ← BA.smulSet_mul, σ * (hS) = hS:
        rw [hσ, ← BA.smulSet_mul, show h⁻¹ * h = (1 : BA.K0) by group, BA.smulSet_one] at h1
        exact h1
      exact key
    · group
  · -- backward: σ = h τ h⁻¹ with τ ∈ stab S ⇒ σ ∈ stab (h S).
    rintro ⟨τ, hτ, rfl⟩
    -- h τ h⁻¹ · (h S) = h τ · S = h · S, since τ · S = S.
    have step1 : BA.smulSet (h * τ * h⁻¹) (BA.smulSet h S)
                  = BA.smulSet ((h * τ * h⁻¹) * h) S := by
      rw [← BA.smulSet_mul]
    rw [step1, show h * τ * h⁻¹ * h = h * τ by group, BA.smulSet_mul, hτ]

/-- The full Hom-label stabilizer is also `h`-conjugate equivariant. -/
lemma LabelStab_smulBy {BA : BoolAction} (h : BA.K0) (β : HomLabel BA) :
    LabelStab (β.smulBy h) = (LabelStab β).map (MulAut.conj h).toMonoidHom := by
  unfold LabelStab
  simp only [HomLabel.smulBy_X, HomLabel.smulBy_Y]
  rw [BoolAction.stab_smulSet, BoolAction.stab_smulSet,
      ← Subgroup.map_inf _ _ _ (MulEquiv.injective (MulAut.conj h))]

/-! ### T1 (sub-1 ZeroPromotionTransport, transport part). -/

/--
**T1 (paper §A.1 / sub-1, transport part).** `H`-conjugation transports
residual stabilizers: for any `h ∈ LD.H` and Hom-label `β`,

```text
LD.H ⊓ LabelStab (β.smulBy h) = (LD.H ⊓ LabelStab β).map (conj h)
```

This is the **clean transport part** of ZeroPromotionTransport (Noi
2026-06-29 sub-1 §3.2). The full theorem also asserts existence of a
"zero-promotion candidate" (an outside G-orbit `Sβ` with `Z(Sβ) =
K_β(A)`), which is a separate visibility-condition lemma — noi's sub-1
explicitly ledgers it as `[△ global existence; belongs to B3 active-block
reconstruction / Type I]` and refutes the unconditional statement.

This Lean theorem proves the part marked **`[✓ paper for transport once
zero-promotable witness exists]`** in noi's audit. The existence part
must be stated separately when the active-block / Type-I machinery
arrives, and is NOT proved here.

The proof is direct Lean/Mathlib group theory:
1. `LabelStab_smulBy` gives `LabelStab (β.smulBy h) = (LabelStab β).map (conj h)`.
2. `h ∈ LD.H` makes `LD.H` invariant under `conj h` (since `h H h⁻¹ = H`).
3. The intersection commutes with the map by `Subgroup.map_inf`.
-/
theorem zeroPromotionTransport_residualStab
    {BA : BoolAction} (LD : LocalData BA)
    (h : BA.K0) (hH : h ∈ LD.H) (β : HomLabel BA) :
    LD.H ⊓ LabelStab (β.smulBy h)
      = (LD.H ⊓ LabelStab β).map (MulAut.conj h).toMonoidHom := by
  -- Step 1: rewrite the LHS using LabelStab transport.
  rw [LabelStab_smulBy]
  -- Step 2: `LD.H.map (conj h) = LD.H` since `h ∈ LD.H` so `h * H * h⁻¹ = H`.
  have hH_conj : LD.H.map (MulAut.conj h).toMonoidHom = LD.H := by
    apply Subgroup.ext
    intro x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      -- h * y * h⁻¹ ∈ H: use h ∈ H, y ∈ H, h⁻¹ ∈ H, closure.
      exact LD.H.mul_mem (LD.H.mul_mem hH hy) (LD.H.inv_mem hH)
    · intro hx
      refine ⟨h⁻¹ * x * h, ?_, ?_⟩
      · exact LD.H.mul_mem (LD.H.mul_mem (LD.H.inv_mem hH) hx) hH
      · group
  -- Step 3: rewrite the RHS using Subgroup.map_inf, then replace H.map(conj h) = H.
  rw [Subgroup.map_inf _ _ _ (MulEquiv.injective (MulAut.conj h)), hH_conj]

/-! ### T3 (sub-3 CellLayerReductionLemma) — paper-honest deferral.

Paper sub-3 (noi 2026-06-29) gives the **CellLayerReductionLemma**:

```text
CellLayerReductionLemma: [✓ separated first faithful layer]
                          [△ existence of separated layer in every case]
```

Mathematical content (paper §1-§4):
1. There exists a finite `Q`-set `Ω0` with faithful `Q = H/G` action.
2. Pairwise disjoint nonempty Boolean cells `C_ω ⊂ X\F_G` for each
   `ω ∈ Ω0`, each `C_ω` a union of `G`-orbits.
3. Equivariance: `h(C_ω) = C_{qω}` for `q = hG ∈ Q`.
4. Encoding `Enc(S) := ⋃_{ω∈S} C_ω` is `H`-equivariant and injective
   modulo `G`-orbits.
5. Consequently for any `S ⊂ Ω0`, the source=target label `β_S` satisfies
   `(H ∩ L(β_S))/G = St_Q(S)`.

**Lean status**: the Lean encoding requires introducing:
- a `Q`-set type `Ω0`,
- a `Fintype` instance and faithful `Q ↷ Ω0` action,
- cells `C_ω : BSet BA` for each `ω : Ω0`,
- pairwise disjointness, nonemptiness, G-orbit closure, H-equivariance
  fields.

This is **separate-file Lean infrastructure** that doesn't yet exist in
`LocalNormalForm` — `SeparatedFirstFaithfulLayer` structure has to be
introduced before T3 / T4 / T5 / T6 / T7 can be stated honestly. This
is the M7 milestone (paper-faithful cell-layer infrastructure) which
will be ~150 LOC of structure + supporting lemmas; deferred until the
next 子鱼-approved infrastructure push.

We expose the **transport part** of A.1 here (T1) because it requires
only `LocalData`'s existing G/H/normality fields. T3 / T4 / T5 statements
follow once the cell layer is in place.
-/

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
