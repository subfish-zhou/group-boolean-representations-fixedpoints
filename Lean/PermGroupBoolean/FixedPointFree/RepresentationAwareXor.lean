/-
# Representation-aware XOR encoding

A nonconditional Case-A encoding for exact-representation normalization.
Fixed colors are stored as `source XOR target`, so migration between XOR-coded
components preserves the represented color inside `outsideStab G`.
-/
import PermGroupBoolean.FixedPointFree.XorCommon

open PermGroupBoolean

namespace PermGroupBoolean.FixedPointFree
open BooleanFixedPointSymmetry

/- Shared XOR declarations now come from XorCommon. -/

/-- XOR with a fully fixed color takes an outside point to an outside point. -/
theorem xor_fixedColor_outside {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {x p : BoolSeq n}
    (hx : x ∉ fullyFixed G) (hp : p ∈ fullyFixed G) :
    BoolSeq.xor x p ∉ fullyFixed G := by
  intro hxp
  apply hx
  intro τ hτ
  have hpτ := hp τ hτ
  have hxpτ := hxp τ hτ
  rw [BoolSeq.xor_rightAct, hpτ] at hxpτ
  exact (BoolSeq.xor_left_cancel_iff p (x.rightAct τ) x).mp (by
    simpa only [BoolSeq.xor_comm] using hxpτ)

/-- XOR coding is fixed-point-free exactly when its fixed color is nonzero.
This isolates the genuinely exceptional `p = 0` endpoint. -/
theorem xor_fixedColor_ne_source_iff {n : ℕ} (x p : BoolSeq n) :
    BoolSeq.xor x p ≠ x ↔ p ≠ BoolSeq.zero := by
  constructor
  · intro h hp
    apply h
    rw [hp, BoolSeq.xor_zero_right]
  · intro hp h
    apply hp
    apply (BoolSeq.xor_left_cancel_iff x p BoolSeq.zero).mp
    rw [h, BoolSeq.xor_zero_right]

/-- **Representation-aware migration lemma for Case A.**  An uncoloured XOR
edge carries its fixed color intrinsically as `source XOR target`.  Therefore,
even if a graph automorphism migrates the edge to another XOR-coded component,
an element of `outsideStab G` cannot change the represented color.  No source
orbit name, tag supply, or exactness assumption is used. -/
theorem xor_fixedColor_edge_migration_recovers {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    {x p q : BoolSeq n}
    (hσ : σ ∈ outsideStab G) (hp : p ∈ fullyFixed G)
    (hedge : (BoolSeq.xor x p).rightAct σ =
      BoolSeq.xor (x.rightAct σ) q) :
    q = p := by
  have hpσ : p.rightAct σ = p := hσ p hp
  rw [BoolSeq.xor_rightAct, hpσ] at hedge
  exact (BoolSeq.xor_left_cancel_iff (x.rightAct σ) p q).mp hedge |>.symm

/-- Function-level form of `xor_fixedColor_edge_migration_recovers`: on any
two Case-A points, preservation of the XOR-coded graph recovers the original
`f`-edge, even when the points lie in different source components. -/
theorem xor_caseA_migration_recovers_original_edge {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    {f h : BoolSeq n → BoolSeq n} {x : BoolSeq n}
    (hσ : σ ∈ outsideStab G) (hfixed : f x ∈ fullyFixed G)
    (hx : h x = BoolSeq.xor x (f x))
    (hxσ : h (x.rightAct σ) =
      BoolSeq.xor (x.rightAct σ) (f (x.rightAct σ)))
    (hpres : h (x.rightAct σ) = (h x).rightAct σ) :
    f (x.rightAct σ) = (f x).rightAct σ := by
  have hc : f (x.rightAct σ) = f x :=
    xor_fixedColor_edge_migration_recovers hσ hfixed (by
      rw [← hxσ, hpres, hx])
  rw [hc, hσ (f x) hfixed]

/-- Every nonzero fixed color supplies an active fixed-point-free XOR label on
an arbitrary nonempty transitive outside orbit.  In particular `p = 1` is
handled by this construction (it specializes to complement), while the
preceding iff proves that `p = 0` cannot be handled by XOR itself. -/
def xorFixedColorLabel {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (O : Set (BoolSeq n)) (p : BoolSeq n)
    (hout : O ⊆ (fullyFixed G)ᶜ)
    (hinv : ∀ x ∈ O, ∀ σ ∈ G, x.rightAct σ ∈ O)
    (htrans : ∀ x ∈ O, ∀ y ∈ O,
      ∃ σ : G, y = x.rightAct (σ : Equiv.Perm (Fin n)))
    (hne : p ≠ BoolSeq.zero) (hp : p ∈ fullyFixed G)
    (hnonempty : O.Nonempty) : ActiveFixedPointFreeLabel G where
  source := O
  label := fun x => BoolSeq.xor x p
  source_outside := hout
  source_invariant := hinv
  source_transitive := htrans
  equivariant := by
    intro σ hσ x hx
    rw [BoolSeq.xor_rightAct, hp σ hσ]
  fixedPointFree := by
    intro x hx
    exact (xor_fixedColor_ne_source_iff x p).2 hne
  active := by
    obtain ⟨x, hx⟩ := hnonempty
    exact ⟨x, hx, xor_fixedColor_outside (hout hx) hp⟩

end PermGroupBoolean.FixedPointFree
