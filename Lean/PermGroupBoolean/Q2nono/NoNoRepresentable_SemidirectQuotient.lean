import PermGroupBoolean.Q2nono.NoNoRepresentable_PolymorphicWreath
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import PermGroupBoolean.Q2nono.NoNoRepresentable_Uniform

/-!
# Split extensions, semidirect-product-shaped block actions, and quotient caveats

This file records the sound polymorphic closure statements available from the
current structural API.

The honest point is important: a bare quotient hypothesis
`Representable (G / N)` does not, by itself, give a no-no witness for the
quotient block.  The mixed construction below therefore asks for the quotient
block to be represented by a transition function with a fixed point.  This is
automatic from a no-no quotient witness, and it is exactly what the existing
product/padding machinery consumes.

The "semidirect" theorem is stated for an explicit split block realization
`G = N.blockDiag Q`.  Nontrivial semidirect actions can be transported into this
API only after supplying an exact symmetry proof for the chosen action; no
unproved quotient-lift theorem is asserted here.
-/

open PermGroupBoolean

namespace BooleanQ2

open BoolSeq
open StructuralProduct
open StructuralPadding

namespace SemidirectQuotient

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-! ## Quotient-side fixed representatives -/

/-- A representable subgroup with a chosen fixed point for the representing
transition function.  This is stronger than `Representable` and weaker than
`NoNoRepresentable`. -/
def FixedPointRepresentable {n : ℕ} (G : Subgroup (Perm n)) : Prop :=
  ∃ f : BoolSeq n → BoolSeq n, Sym f = G ∧ ∃ x : BoolSeq n, f x = x

theorem fixedPointRepresentable_of_noNoRepresentable {n : ℕ}
    {G : Subgroup (Perm n)} (hG : NoNoRepresentable G) :
    FixedPointRepresentable G := by
  rcases hG with ⟨f, hSym, hNoNo⟩
  exact ⟨f, hSym, hNoNo.1⟩

theorem representable_of_fixedPointRepresentable {n : ℕ}
    {G : Subgroup (Perm n)} (hG : FixedPointRepresentable G) :
    Representable G := by
  rcases hG with ⟨f, hSym, _hFix⟩
  exact ⟨f, hSym⟩

/-! ## Exact block products for representability -/

/-- Exact symmetry of the product transition function under only nonempty
Boolean-coordinate witnesses on both blocks.  This is the representable analogue
of the no-no product exactness lemma; it does not require either factor to be
no-no. -/
theorem productFunction_Sym_eq_blockDiag_of_nonzero {m n : ℕ}
    {fG : BoolSeq m → BoolSeq m} {fH : BoolSeq n → BoolSeq n}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hSymG : Sym fG = G) (hSymH : Sym fH = H)
    (hLeft : ∃ l : BoolSeq m, l ≠ BoolSeq.zero)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    Sym (productFunction fG fH) = G.blockDiag H := by
  ext ρ
  constructor
  · intro hρ
    have hmarker : (leftBlockIndicator m n).rightAct ρ = leftBlockIndicator m n := by
      have hcomm := hρ BoolSeq.zero
      simpa [productFunction] using hcomm.symm
    rcases exists_blockDiagPerm_of_leftBlockIndicator_fixed hmarker with ⟨σ, τ, hρbd⟩
    have hρbdSym : blockDiagPerm σ τ ∈ Sym (productFunction fG fH) := by
      simpa [hρbd] using hρ
    rcases hLeft with ⟨l, hl0⟩
    rcases hRight with ⟨r, hr0⟩
    have hσSym : σ ∈ Sym fG :=
      left_mem_Sym_of_blockDiag_mem_Sym_productFunction hρbdSym hr0
    have hτSym : τ ∈ Sym fH :=
      right_mem_Sym_of_blockDiag_mem_Sym_productFunction hρbdSym hl0
    rw [mem_blockDiag_iff]
    exact ⟨σ, by simpa [← hSymG] using hσSym,
      τ, by simpa [← hSymH] using hτSym, hρbd⟩
  · intro hρ
    rw [mem_blockDiag_iff] at hρ
    rcases hρ with ⟨σ, hσG, τ, hτH, rfl⟩
    exact blockDiagPerm_mem_Sym_productFunction
      (by simpa [hSymG] using hσG)
      (by simpa [hSymH] using hτH)

theorem Representable_blockDiag_of_nonzero {m n : ℕ}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hG : Representable G) (hH : Representable H)
    (hLeft : ∃ l : BoolSeq m, l ≠ BoolSeq.zero)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    Representable (G.blockDiag H) := by
  rcases hG with ⟨fG, hSymG⟩
  rcases hH with ⟨fH, hSymH⟩
  exact ⟨productFunction fG fH,
    productFunction_Sym_eq_blockDiag_of_nonzero G H hSymG hSymH hLeft hRight⟩

theorem Representable_blockDiag_of_pos {m n : ℕ}
    (G : Subgroup (Perm m)) (H : Subgroup (Perm n))
    (hG : Representable G) (hH : Representable H)
    (hm : 0 < m) (hn : 0 < n) :
    Representable (G.blockDiag H) :=
  Representable_blockDiag_of_nonzero G H hG hH
    (exists_nonzero_boolSeq_of_pos hm)
    (exists_nonzero_boolSeq_of_pos hn)

/-! ## Split extension/no-no closures -/

/-- Mixed block closure: a no-no normal block and a quotient block represented
with a fixed point give a no-no representative of the exact split block action. -/
theorem NoNoRepresentable_block_extension_of_left_nono_right_fixed {m n : ℕ}
    (N : Subgroup (Perm m)) (Q : Subgroup (Perm n))
    (hN : NoNoRepresentable N) (hQ : FixedPointRepresentable Q)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    NoNoRepresentable (N.blockDiag Q) := by
  rcases hN with ⟨fN, hSymN, hNoNoN⟩
  rcases hQ with ⟨fQ, hSymQ, hFixQ⟩
  refine ⟨productFunction fN fQ, ?_, ?_⟩
  · exact productFunction_Sym_eq_blockDiag_of_right_nonzero
      N Q hSymN hSymQ hNoNoN hRight
  · exact productFunction_noNoType_of_right_fixed hNoNoN hFixQ

/-- Priority A split semidirect-product form.

The hypothesis `hRealize` is the explicit action bridge: the proposed extension
subgroup is exactly the block action with normal/no-no part `N` and quotient
part `Q`.  A bare `Representable Q` is not used here; the construction needs a
fixed point in the quotient-side representative. -/
theorem NoNoRepresentable_semidirect_product_of_normal {m n : ℕ}
    (G : Subgroup (Perm (m + n)))
    (N : Subgroup (Perm m)) (Q : Subgroup (Perm n))
    (hRealize : G = N.blockDiag Q)
    (hN : NoNoRepresentable N) (hQ : FixedPointRepresentable Q)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    NoNoRepresentable G := by
  rw [hRealize]
  exact NoNoRepresentable_block_extension_of_left_nono_right_fixed N Q hN hQ hRight

/-- Priority A normal-extension form when the quotient block is itself no-no.
This is the direct structural product closure, phrased with an explicit
extension realization. -/
theorem NoNoRepresentable_of_normal_extension {m n : ℕ}
    (G : Subgroup (Perm (m + n)))
    (H : Subgroup (Perm m)) (Q : Subgroup (Perm n))
    (hRealize : G = H.blockDiag Q)
    (hH : NoNoRepresentable H) (hQ : NoNoRepresentable Q) :
    NoNoRepresentable G := by
  rw [hRealize]
  exact NoNoRepresentable_product H Q hH hQ

/-- A convenience wrapper: the previous semidirect-product theorem applies
immediately when the quotient block is no-no and has at least one nonzero
Boolean string. -/
theorem NoNoRepresentable_semidirect_product_of_normal_of_quotient_nono {m n : ℕ}
    (G : Subgroup (Perm (m + n)))
    (N : Subgroup (Perm m)) (Q : Subgroup (Perm n))
    (hRealize : G = N.blockDiag Q)
    (hN : NoNoRepresentable N) (hQ : NoNoRepresentable Q)
    (hRight : ∃ r : BoolSeq n, r ≠ BoolSeq.zero) :
    NoNoRepresentable G :=
  NoNoRepresentable_semidirect_product_of_normal G N Q hRealize hN
    (fixedPointRepresentable_of_noNoRepresentable hQ) hRight

/-! ## Quotient stability: formal counterexample -/

/-- No-no representability is not stable under arbitrary surjective images.

The map from the no-no group `C₂` to the trivial permutation group is
surjective, but the trivial exact symmetry group is never no-no representable. -/
theorem NoNoRepresentable_stable_under_quotient_counterexample :
    ∃ (G : Subgroup (Perm 2)) (Q : Subgroup (Perm 1)) (φ : G →* Q),
      Function.Surjective φ ∧ NoNoRepresentable G ∧ ¬ NoNoRepresentable Q := by
  refine ⟨C_2_subgroup, (⊥ : Subgroup (Perm 1)),
    (1 : C_2_subgroup →* (⊥ : Subgroup (Perm 1))), ?_, NoNoRepresentable_C_2, ?_⟩
  · intro q
    refine ⟨1, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    omega
  · exact not_NoNoRepresentable_bot

/-! ## Representable split extensions and `C₂` extensions -/

/-- Priority B split-extension representability.

This is the sound block version of "normal part plus quotient part representable
implies the realized extension is representable".  The arbitrary non-split
normal-extension statement is not asserted. -/
theorem Representable_of_quotient_and_normal {m n : ℕ}
    (G : Subgroup (Perm (m + n)))
    (H : Subgroup (Perm m)) (Q : Subgroup (Perm n))
    (hRealize : G = H.blockDiag Q)
    (hH : Representable H) (hQ : Representable Q)
    (hm : 0 < m) (hn : 0 < n) :
    Representable G := by
  rw [hRealize]
  exact Representable_blockDiag_of_pos H Q hH hQ hm hn

/-- Priority C: extending a no-no group by a direct `C₂` factor preserves
no-no representability. -/
theorem NoNoRepresentable_extended_by_C_2 {n : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) :
    NoNoRepresentable (G.blockDiag C_2_subgroup) :=
  NoNoRepresentable_product G C_2_subgroup hG NoNoRepresentable_C_2

/-- The left-handed `C₂ × G` variant, useful when the extension is presented
with the new involution block first. -/
theorem NoNoRepresentable_C_2_extended_by {n : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) :
    NoNoRepresentable (C_2_subgroup.blockDiag G) :=
  NoNoRepresentable_product C_2_subgroup G NoNoRepresentable_C_2 hG

end SemidirectQuotient

end BooleanQ2
