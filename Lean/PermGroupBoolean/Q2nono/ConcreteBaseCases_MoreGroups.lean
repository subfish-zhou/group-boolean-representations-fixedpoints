import PermGroupBoolean.Q2nono.ConcreteBaseCases_MoreCyclic
import PermGroupBoolean.Q2nono.ConcreteBaseCases_NonCyclic
import PermGroupBoolean.Q2nono.NoNoRepresentable_Closure
import PermGroupBoolean.Q2nono.NotRepresentable_AlternatingAndCo

/-!
# Additional concrete no-no group witnesses

This file is an additive surface for concrete groups that are assembled from
the existing finite base cases by structural closure:

* the already-certified regular `C₆` witness;
* `C₂ × C₃` on two disjoint coordinate blocks;
* `S₃ × S₂` on `Fin 5`;
* `S₃ × S₃` on `Fin 6`;
* explicit transport wrappers for conjugation and relabeling.

The natural `A₅ ≤ S₅` case is deliberately recorded as a negative sanity
theorem: the repository already proves it is not representable, hence it cannot
be `NoNoRepresentable`, whose witness includes an exact `Sym f = G`.
-/

open PermGroupBoolean

namespace BooleanQ2

open scoped PermGroupBoolean

/-! ## Concrete product subgroups -/

/-- Product view of the abstract cyclic group of order six. -/
def C_2xC_3_subgroup : Subgroup (ConcretePerm 5) :=
  C_2_subgroup.blockDiag C_3_subgroup

/-- `S₃` on `{0,1,2}` and `S₂` on `{3,4}`. -/
def S3xS2_subgroup : Subgroup (ConcretePerm 5) :=
  (⊤ : Subgroup (ConcretePerm 3)).blockDiag C_2_subgroup

/-- Two independent `S₃` blocks on `Fin 6`. -/
def S3xS3_subgroup : Subgroup (ConcretePerm 6) :=
  (⊤ : Subgroup (ConcretePerm 3)).blockDiag
    (⊤ : Subgroup (ConcretePerm 3))

/-! ## No-no witnesses -/

/-- The regular cyclic order-six witness, re-exposed from
`ConcreteBaseCases_MoreCyclic`. -/
theorem NoNoRepresentable_C_6_regular_action :
    NoNoRepresentable C_6_subgroup :=
  NoNoRepresentable_C_6

/-- `C₂ × C₃`, assembled as a block-diagonal product. -/
theorem NoNoRepresentable_C_2xC_3 :
    NoNoRepresentable C_2xC_3_subgroup :=
  NoNoRepresentable_of_product C_2_subgroup C_3_subgroup
    NoNoRepresentable_C_2 NoNoRepresentable_C_3

/-- `S₃ × S₂` in `S₅`, with the two natural blocks. -/
theorem NoNoRepresentable_S3xS2 :
    NoNoRepresentable S3xS2_subgroup :=
  NoNoRepresentable_of_product
    (⊤ : Subgroup (ConcretePerm 3)) C_2_subgroup
    NoNoRepresentable_S_3 NoNoRepresentable_C_2

/-- `S₃ × S₃` in `S₆`, with two independent natural blocks. -/
theorem NoNoRepresentable_S3xS3 :
    NoNoRepresentable S3xS3_subgroup :=
  NoNoRepresentable_of_product
    (⊤ : Subgroup (ConcretePerm 3))
    (⊤ : Subgroup (ConcretePerm 3))
    NoNoRepresentable_S_3 NoNoRepresentable_S_3

/-! ## Transport helpers -/

private theorem conjugate_map_conj_cancel_forward {n : ℕ}
    (G : Subgroup (ConcretePerm n)) (τ : ConcretePerm n) :
    (G.map ((MulAut.conj τ : MulAut (ConcretePerm n)) :
      ConcretePerm n →* ConcretePerm n)).map
      ((MulAut.conj τ⁻¹ : MulAut (ConcretePerm n)) :
        ConcretePerm n →* ConcretePerm n) = G := by
  simpa using BooleanQ2.conjugate_map_conj_cancel G τ⁻¹

/-- Explicit conjugator transport, in the stated orientation:
if `H = τGτ⁻¹` and `H` is no-no representable, then so is `G`. -/
theorem NoNoRepresentable_transport_by_conjugator {n : ℕ}
    (G H : Subgroup (ConcretePerm n)) (τ : ConcretePerm n)
    (hH : H = G.map ((MulAut.conj τ : MulAut (ConcretePerm n)) :
      ConcretePerm n →* ConcretePerm n))
    (hNoNoH : NoNoRepresentable H) :
    NoNoRepresentable G := by
  have hback :
      NoNoRepresentable
        (H.map ((MulAut.conj τ⁻¹ : MulAut (ConcretePerm n)) :
          ConcretePerm n →* ConcretePerm n)) :=
    NoNoRepresentable_conjMap H τ⁻¹ hNoNoH
  rw [hH, conjugate_map_conj_cancel_forward] at hback
  exact hback

/-- Coordinate-relabeling transport along an explicit bijection of finite
coordinate sets. -/
theorem NoNoRepresentable_transport_by_relabeling {n m : ℕ}
    (G : Subgroup (ConcretePerm n)) (G' : Subgroup (ConcretePerm m))
    (φ : Fin n ≃ Fin m)
    (hG' : G' = G.map (Equiv.permCongrHom φ :
      ConcretePerm n →* ConcretePerm m))
    (hG : NoNoRepresentable G) :
    NoNoRepresentable G' := by
  rw [hG']
  exact NoNoRepresentable_of_equiv_relabeling G φ hG

/-! ## Natural `A₅` obstruction -/

theorem Representable_of_NoNoRepresentable {n : ℕ}
    {G : Subgroup (ConcretePerm n)} :
    NoNoRepresentable G → Representable G := by
  rintro ⟨f, hSym, _hf⟩
  exact ⟨f, hSym⟩

/-- Natural `A₅ ≤ S₅` cannot have a no-no exact-symmetry witness in this
repository's concrete Boolean-action model. -/
theorem not_NoNoRepresentable_A_5_natural :
    ¬ NoNoRepresentable PermGroupBoolean.Q2nono.A5_natural_subgroup := by
  intro h
  exact PermGroupBoolean.Q2nono.not_representable_A5_natural
    (Representable_of_NoNoRepresentable h)

end BooleanQ2
