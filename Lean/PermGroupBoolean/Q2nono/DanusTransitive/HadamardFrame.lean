import PermGroupBoolean.Q2nono.DanusTransitive.RelationTerminal
import Mathlib.Data.Finite.Card

/-!
# Structural rigidity of a Hadamard-design frame

A frame consists of a fixed anchor, an opposite set, a remainder, and two
incidence-derived edge families.  The two edge families reconstruct every
remainder point as a singleton intersection.  Their covariance implies that
two frame automorphisms agreeing on the opposite set agree everywhere.
-/

namespace BooleanQ2.DanusTransitive

open Function

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Incidence data sufficient to reconstruct a design automorphism from its
action on an opposite set.  In a Hadamard `3-(12,6,2)` design, the anchor and
opposite are triples, while the two edge families are the matchings obtained
from two anchor pairs. -/
structure HadamardFrame (G : Subgroup (Equiv.Perm α)) where
  anchor : Finset α
  opposite : Finset α
  remainder : Finset α
  firstEdges : Finset (Finset α)
  secondEdges : Finset (Finset α)
  cover : Finset.univ ⊆ anchor ∪ opposite ∪ remainder
  anchor_fixed :
    ∀ σ : Equiv.Perm α, σ ∈ G → ∀ x ∈ anchor, σ x = x
  opposite_image :
    ∀ σ : Equiv.Perm α, σ ∈ G → opposite.image σ = opposite
  edge_covariant :
    ∀ σ τ : Equiv.Perm α, σ ∈ G → τ ∈ G →
      (∀ x ∈ opposite, σ x = τ x) →
      ∀ E, E ∈ firstEdges ∨ E ∈ secondEdges →
        E.image σ = E.image τ
  reconstruct :
    ∀ x ∈ remainder, ∃ E ∈ firstEdges, ∃ F ∈ secondEdges,
      E ∩ F = {x}

namespace HadamardFrame

variable {G : Subgroup (Equiv.Perm α)} (F : HadamardFrame G)

/-- A frame automorphism preserves membership in the opposite set. -/
theorem mem_opposite_iff (σ : G) (x : α) :
    σ.1 x ∈ F.opposite ↔ x ∈ F.opposite := by
  constructor
  · intro hx
    have hx' : σ.1 x ∈ F.opposite.image σ.1 := by
      simpa [F.opposite_image σ.1 σ.2] using hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    exact σ.1.injective hyx ▸ hy
  · intro hx
    have : σ.1 x ∈ F.opposite.image σ.1 :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simpa [F.opposite_image σ.1 σ.2] using this

/-- Restriction of a frame automorphism to its invariant opposite set. -/
def restrictOpposite (σ : G) : Equiv.Perm F.opposite :=
  σ.1.subtypePerm (F.mem_opposite_iff σ)

theorem restrictOpposite_apply (σ : G) (x : F.opposite) :
    (F.restrictOpposite σ x).1 = σ.1 x.1 := rfl

/-- Singleton-intersection reconstruction forces two automorphisms agreeing on
the opposite set to agree on the remainder. -/
theorem eq_on_remainder_of_eq_on_opposite
    (σ τ : G) (hopposite : ∀ x ∈ F.opposite, σ.1 x = τ.1 x)
    {x : α} (hx : x ∈ F.remainder) :
    σ.1 x = τ.1 x := by
  obtain ⟨E, hE, H, hH, hinter⟩ := F.reconstruct x hx
  have hEimage := F.edge_covariant σ.1 τ.1 σ.2 τ.2 hopposite E (Or.inl hE)
  have hHimage := F.edge_covariant σ.1 τ.1 σ.2 τ.2 hopposite H (Or.inr hH)
  have hxE : x ∈ E := by
    have : x ∈ E ∩ H := by simp [hinter]
    exact (Finset.mem_inter.mp this).1
  have hxH : x ∈ H := by
    have : x ∈ E ∩ H := by simp [hinter]
    exact (Finset.mem_inter.mp this).2
  have hσE : σ.1 x ∈ E.image τ.1 := by
    rw [← hEimage]
    exact Finset.mem_image.mpr ⟨x, hxE, rfl⟩
  have hσH : σ.1 x ∈ H.image τ.1 := by
    rw [← hHimage]
    exact Finset.mem_image.mpr ⟨x, hxH, rfl⟩
  obtain ⟨y, hyE, hyσ⟩ := Finset.mem_image.mp hσE
  obtain ⟨z, hzH, hzσ⟩ := Finset.mem_image.mp hσH
  have hyz : y = z := τ.1.injective (hyσ.trans hzσ.symm)
  subst z
  have hy : y = x := by
    have : y ∈ E ∩ H := Finset.mem_inter.mpr ⟨hyE, hzH⟩
    simpa [hinter] using this
  subst y
  exact hyσ.symm

/-- Every frame automorphism is determined by its action on the opposite set. -/
theorem ext_of_eq_on_opposite
    (σ τ : G) (hopposite : ∀ x ∈ F.opposite, σ.1 x = τ.1 x) :
    σ = τ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hx := F.cover (Finset.mem_univ x)
  simp only [Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · exact (F.anchor_fixed σ.1 σ.2 x hx).trans
      (F.anchor_fixed τ.1 τ.2 x hx).symm
  · exact hopposite x hx
  · exact F.eq_on_remainder_of_eq_on_opposite σ τ hopposite hx

theorem restrictOpposite_injective :
    Function.Injective F.restrictOpposite := by
  intro σ τ h
  apply F.ext_of_eq_on_opposite σ τ
  intro x hx
  let x' : F.opposite := ⟨x, hx⟩
  have hx' := congrArg
    (fun e : Equiv.Perm F.opposite => (e x').1) h
  exact hx'

/-- A frame with a three-point opposite set has automorphism group of order at
most `3! = 6`. -/
theorem card_le_six (hopposite : F.opposite.card = 3) :
    Nat.card G ≤ 6 := by
  letI : Fintype G := Fintype.ofFinite G
  have hle :
      Fintype.card G ≤ Fintype.card (Equiv.Perm F.opposite) :=
    Fintype.card_le_of_injective F.restrictOpposite
      F.restrictOpposite_injective
  rw [Fintype.card_perm, Fintype.card_coe, hopposite] at hle
  norm_num [Nat.factorial] at hle ⊢
  simpa only [Nat.card_eq_fintype_card] using hle

end HadamardFrame

end BooleanQ2.DanusTransitive
