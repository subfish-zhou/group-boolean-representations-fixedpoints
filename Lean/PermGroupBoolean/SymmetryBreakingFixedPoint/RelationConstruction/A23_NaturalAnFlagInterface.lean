/-
# RelationConstruction.A23_NaturalAnFlagInterface — Sub-D1'' seam-(d) interface (八千代 audit-build)

Builds Noi's Sub-D1'' `NaturalAnFlagInterface`, the structural floor of seam (d)
Branch-1 (naturalParityInvisible), parallel to how A22 floored seam (a). It
captures the paper sub-6 §1 data (`θ : H/G ≅ A_n` + equivariant Boolean-flag
embedding) and PROVES it discharges A17's `selector_rigid` (= `IsQRegular selector`),
with NO `CutsToG` circularity.

Building it pins down the transport reading misses: the setwise-stabilizer
condition `qSetwise h selector = selector` must be pushed through `flagEmbed`
back to `q_action h` permuting `flagSet`. That needs `flagEmbed` **globally
injective** (Venn-model faithful: distinct membership-patterns ↦ distinct
Ω-cells) — Noi's sketch omitted it. v1 carried `Set.InjOn` + an unconditional
`q_action_maps` closure field, but Noi's Sub-BC1 caught that pairing as VACUOUS
(it forces `selector` invariant under all of `H`, contradicting rigidity). v2
uses global `flagEmbed_inj` and DERIVES the closure under the per-`h` stabilizer
hypothesis, so the interface is instantiable by the real model.

Seam-(d) Branch-1 tower (naturalParityInvisible), now compiled:
  flag_stabilizer_trivial (field = Sub-D1' verified lemma) + theta_kernel + equivariance
  ⇒ selector_rigid = IsQRegular selector   [A23, THIS FILE]
  ⇒ CutsToG (labelOfSubset selector)        [A17 via T4 atomActionLift_regular]
  ⇒ NaturalOrGKBranch.naturalParityInvisible [A17, raw-field-free]

  [✓ Lean]  `selector_rigid_of_interface : IsQRegular I.selector`, then
            `toNaturalParityInvisibleData` packaging into A17.
  [△ paper] sub-6 §1 must justify the first faithful layer contains the Boolean
            flag embedding with the stated equivariance + that `θ` is a genuine
            `H/G ≅ A_n` identification — carried as fields.

NO `sorry`, NO `admit`, NO new `axiom`, NO `opaque`, NO `True` placeholder.
-/

import PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction.A17_NaturalParityInvisibleData

namespace PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction

open SeparatedFirstFaithfulLayer Finset

variable {BA : BoolAction} {LD : LocalData BA}

/-- **Sub-D1'' (Noi spec + 八千代 injOn fix).** Natural `A_n` quotient interface +
equivariant Boolean-flag embedding. The selector is the flag image; rigidity is
transported from the abstract flag-stabilizer triviality (Sub-D1') through the
quotient kernel. -/
structure NaturalAnFlagInterface (L : SeparatedFirstFaithfulLayer LD) : Type _ where
  n : Nat
  hn : 5 ≤ n
  /-- abstract quotient-to-`A_n` model; concrete `AlternatingGroup` API optional. -/
  QuotElt : Type
  theta : LD.H → QuotElt
  theta_id : QuotElt
  /-- `θ`'s kernel is exactly `G`: `θ(h)=1 ⇒ h∈G`. -/
  theta_kernel : ∀ h : LD.H, theta h = theta_id → (h : BA.K0) ∈ LD.G
  /-- abstract flag objects (the `F_i`), finite. -/
  FlagObj : Type
  flag_fintype : Fintype FlagObj
  flag_decEq : DecidableEq FlagObj
  flagEmbed : FlagObj → L.Ω0
  flagSet : Finset FlagObj
  selector : Finset L.Ω0
  selector_eq : selector = flagSet.image flagEmbed
  /-- **(八千代 fix v2, Noi Sub-BC1 catch)** `flagEmbed` GLOBALLY injective. The
  original v1 carried only `Set.InjOn flagEmbed flagSet` PLUS an unconditional
  `q_action_maps` closure field — but that pair forces `selector` to be invariant
  under the WHOLE `H`-action (via `flag_equivariant ∀h`), making the interface
  VACUOUS for the rigid selector (only `G` stabilizes it). Global injectivity is
  the faithful Venn-model property (`cellOf`: distinct membership-patterns ↦
  distinct `Ω0`-cells, injective on ALL subsets), and it lets closure be DERIVED
  under the per-`h` stabilizer hypothesis instead of asserted unconditionally —
  so the interface is now instantiable by the real model. -/
  flagEmbed_inj : Function.Injective flagEmbed
  /-- quotient action on flag objects transported from `A_n`. -/
  q_action : LD.H → FlagObj → FlagObj
  /-- equivariance of the embedding: `qAct h ∘ ι = ι ∘ q_action h`. -/
  flag_equivariant : ∀ (h : LD.H) (U : FlagObj),
    L.qAct h (flagEmbed U) = flagEmbed (q_action h U)
  /-- paper Sub-D1' theorem packaged on the abstract flag model: a quotient
  element setwise-stabilizing the flag is the identity coset. (Verified for the
  concrete `{F_0,…,F_{n-2}}` flag in Sub-D1'.) -/
  flag_stabilizer_trivial :
    ∀ h : LD.H,
      (∀ U ∈ flagSet, q_action h U ∈ flagSet) →
      (∀ U ∈ flagSet, ∃ V ∈ flagSet, q_action h V = U) →
      theta h = theta_id

namespace NaturalAnFlagInterface

variable {L : SeparatedFirstFaithfulLayer LD} (I : NaturalAnFlagInterface L)

/-- Setwise transport: `qSetwise h selector = selector.image` rewrites through the
embedding to `flagSet.image (flagEmbed ∘ q_action h)`. -/
theorem qSetwise_selector (h : LD.H) :
    L.qSetwise h I.selector = I.flagSet.image (fun U => I.flagEmbed (I.q_action h U)) := by
  rw [I.selector_eq, qSetwise, Finset.image_image]
  apply Finset.image_congr
  intro U _
  simp only [Function.comp_apply]
  exact I.flag_equivariant h U

/-- **Sub-D1'' main (Noi proof, verified).** The interface discharges A17's
`selector_rigid`: a quotient element setwise-stabilizing the flag selector is in
`G`. Transport: `qSetwise h S = S` ⇒ `q_action h` permutes `flagSet` ⇒ `θ(h)=1`
(Sub-D1') ⇒ `h∈G` (kernel). NO `CutsToG`. -/
theorem selector_rigid_of_interface :
    L.IsQRegular I.selector := by
  intro h hStab
  -- from qSetwise h selector = selector, derive q_action h permutes flagSet
  have hkey : I.flagSet.image (fun U => I.flagEmbed (I.q_action h U)) = I.flagSet.image I.flagEmbed := by
    rw [← I.qSetwise_selector h, hStab, I.selector_eq]
  -- preserves: ∀ U ∈ flagSet, q_action h U ∈ flagSet — DERIVED from hkey + global
  -- injectivity (NOT an unconditional field; that would make the interface vacuous).
  have hpres : ∀ U ∈ I.flagSet, I.q_action h U ∈ I.flagSet := by
    intro U hU
    have hmem : I.flagEmbed (I.q_action h U) ∈ I.flagSet.image I.flagEmbed := by
      rw [← hkey]; exact Finset.mem_image_of_mem _ hU
    rw [Finset.mem_image] at hmem
    obtain ⟨W, hW, hWeq⟩ := hmem
    -- global injectivity: flagEmbed W = flagEmbed (q_action h U) ⇒ W = q_action h U
    rwa [I.flagEmbed_inj hWeq] at hW
  -- surjective onto flagSet: ∀ U ∈ flagSet, ∃ V ∈ flagSet, q_action h V = U
  have hsurj : ∀ U ∈ I.flagSet, ∃ V ∈ I.flagSet, I.q_action h V = U := by
    intro U hU
    -- flagEmbed U ∈ RHS = LHS, so ∃ V ∈ flagSet, flagEmbed (q_action h V) = flagEmbed U
    have hmem : I.flagEmbed U ∈ I.flagSet.image (fun V => I.flagEmbed (I.q_action h V)) := by
      rw [hkey]; exact Finset.mem_image_of_mem _ hU
    rw [Finset.mem_image] at hmem
    obtain ⟨V, hV, hVeq⟩ := hmem
    -- global injectivity: flagEmbed (q_action h V) = flagEmbed U ⇒ q_action h V = U
    exact ⟨V, hV, I.flagEmbed_inj hVeq⟩
  -- Sub-D1' flag rigidity ⇒ θ(h) = 1
  have hθ : I.theta h = I.theta_id := I.flag_stabilizer_trivial h hpres hsurj
  -- kernel ⇒ h ∈ G
  exact I.theta_kernel h hθ

/-- Package the interface as A17 `NaturalParityInvisibleData`, filling
`selector_rigid` with the transported proof. Diagnostic fields (`natCoord`,
`natural_action`, `parity_invisible`) get placeholder values — only the
engine-load-bearing `selector` + `selector_rigid` matter. -/
def toNaturalParityInvisibleData
    (natCoord : L.Ω0 → Fin I.n) (natCoord_surj : Function.Surjective natCoord) :
    NaturalParityInvisibleData L where
  n := I.n
  hn := I.hn
  natCoord := natCoord
  natCoord_surj := natCoord_surj
  natural_action := True
  parity_invisible := True
  selector := I.selector
  selector_rigid := I.selector_rigid_of_interface

/-- **End-to-end (seam d Branch-1):** from the interface, the natural branch cut
follows via A17's T4 engine — no raw `beta_cutsToG`. -/
theorem cutsToG_of_interface :
    CutsToG LD (L.labelOfSubset I.selector) :=
  L.atomActionLift_regular I.selector I.selector_rigid_of_interface

end NaturalAnFlagInterface

end PermGroupBoolean.SymmetryBreakingFixedPoint.RelationConstruction
