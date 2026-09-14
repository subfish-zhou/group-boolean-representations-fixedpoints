/-
SCRATCH (not for canonical) — formal confirmation of Noi's Sub-BC1 vacuity catch.

Claim: the v1 A23 field pairing — `flag_equivariant` (∀ h) together with an
UNCONDITIONAL `q_action_maps` (∀ h, U ∈ flagSet → q_action h U ∈ flagSet) —
forces every h ∈ H to setwise-stabilize `selector`. Composed with `IsQRegular`
(which A23 itself proves), that forces (h:K0) ∈ G for ALL h : H, i.e. the
interface is instantiable only in the degenerate case H = G. So v1 was vacuous
for the rigid selector. This justifies deleting `q_action_maps` and DERIVING
closure under the per-h stabilizer hypothesis (A23 v2).
-/
import PermGroupBoolean.Q2nono.Q2B2.CellLayer

namespace PermGroupBoolean.Q2nono.Q2B2

open SeparatedFirstFaithfulLayer Finset

variable {BA : BoolAction} {LD : LocalData BA}
variable {L : SeparatedFirstFaithfulLayer LD}

/-- Each `qAct h` is injective (it has two-sided inverse `qAct h⁻¹`). -/
theorem qAct_injective (h : LD.H) : Function.Injective (L.qAct h) := by
  intro x y hxy
  have h1 : L.qAct h⁻¹ (L.qAct h x) = L.qAct h⁻¹ (L.qAct h y) := by rw [hxy]
  rwa [← L.qAct_mul, ← L.qAct_mul, inv_mul_cancel, L.qAct_one, L.qAct_one] at h1

/-- **v1 vacuity (Noi Sub-BC1, formalized).** Given the v1 field shape — a flag
model with `selector = flagSet.image flagEmbed`, equivariance for ALL h, and an
UNCONDITIONAL closure `q_action_maps` for ALL h — every h setwise-stabilizes the
selector. (Cardinality: closure makes `qSetwise h selector ⊆ selector`, and
`qAct h` injective makes the cardinalities equal, forcing equality.) -/
theorem v1_forces_full_invariance
    (FlagObj : Type) [Fintype FlagObj] [DecidableEq FlagObj]
    (flagEmbed : FlagObj → L.Ω0) (flagSet : Finset FlagObj)
    (selector : Finset L.Ω0) (selector_eq : selector = flagSet.image flagEmbed)
    (q_action : LD.H → FlagObj → FlagObj)
    (flag_equivariant : ∀ (h : LD.H) (U : FlagObj),
      L.qAct h (flagEmbed U) = flagEmbed (q_action h U))
    (q_action_maps : ∀ (h : LD.H) (U : FlagObj), U ∈ flagSet → q_action h U ∈ flagSet) :
    ∀ h : LD.H, L.qSetwise h selector = selector := by
  intro h
  -- qSetwise h selector = flagSet.image (flagEmbed ∘ q_action h)
  have htransport : L.qSetwise h selector
      = flagSet.image (fun U => flagEmbed (q_action h U)) := by
    rw [selector_eq, qSetwise, Finset.image_image]
    apply Finset.image_congr
    intro U _
    simp only [Function.comp_apply]
    exact flag_equivariant h U
  -- ⊆ : every flagEmbed (q_action h U) is a flagEmbed of a flagSet member (closure).
  have hsub : L.qSetwise h selector ⊆ selector := by
    rw [htransport, selector_eq]
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨U, hU, rfl⟩ := hx
    exact ⟨q_action h U, q_action_maps h U hU, rfl⟩
  -- equal cardinality (qAct h injective ⇒ image preserves card), so ⊆ ⇒ = .
  have hcard : (L.qSetwise h selector).card = selector.card := by
    rw [qSetwise, Finset.card_image_of_injective _ (qAct_injective h)]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- **Degeneracy corollary.** If additionally `selector` is `IsQRegular` (as A23
proves), then v1's unconditional closure forces `(h:K0) ∈ G` for EVERY h : H —
i.e. the v1 interface can only exist when `H = G` (no rigid selector). -/
theorem v1_forces_H_eq_G
    (FlagObj : Type) [Fintype FlagObj] [DecidableEq FlagObj]
    (flagEmbed : FlagObj → L.Ω0) (flagSet : Finset FlagObj)
    (selector : Finset L.Ω0) (selector_eq : selector = flagSet.image flagEmbed)
    (q_action : LD.H → FlagObj → FlagObj)
    (flag_equivariant : ∀ (h : LD.H) (U : FlagObj),
      L.qAct h (flagEmbed U) = flagEmbed (q_action h U))
    (q_action_maps : ∀ (h : LD.H) (U : FlagObj), U ∈ flagSet → q_action h U ∈ flagSet)
    (hReg : L.IsQRegular selector) :
    ∀ h : LD.H, (h : BA.K0) ∈ LD.G := by
  intro h
  exact hReg h (v1_forces_full_invariance FlagObj flagEmbed flagSet selector
    selector_eq q_action flag_equivariant q_action_maps h)

end PermGroupBoolean.Q2nono.Q2B2
