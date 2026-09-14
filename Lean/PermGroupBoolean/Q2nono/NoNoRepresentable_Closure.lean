import PermGroupBoolean.Q2nono.StructuralComposition_Product
import PermGroupBoolean.Q2nono.StructuralTransport_Conjugate
import PermGroupBoolean.Q2nono.ConcreteBaseCases_C2

/-!
# Structural closure lemmas for `NoNoRepresentable`

Round 27c facade over the already-proved structural product and coordinate
transport files.  The product subgroup is the project-local block-diagonal
product `Subgroup.blockDiag`; a scoped `⊗` notation is provided for callers
that want tensor-style notation.
-/

open PermGroupBoolean

scoped[PermGroupBoolean] infixl:70 " ⊗ " => Subgroup.blockDiag

namespace BooleanQ2

open scoped PermGroupBoolean

/-- A no-no representative cannot have trivial exact symmetry group. -/
theorem not_NoNoRepresentable_bot {n : ℕ} :
    ¬ NoNoRepresentable (⊥ : Subgroup (Equiv.Perm (Fin n))) := by
  intro h
  rcases h with ⟨f, hSym, hNoNo⟩
  rcases hNoNo.1 with ⟨x, hx⟩
  rcases hNoNo.2 x hx with ⟨σ, hσSym, hσne, _hmove⟩
  rw [hSym] at hσSym
  exact hσne (by simpa using hσSym)

/-- Product closure: the block-diagonal direct product of two no-no
representable groups is no-no representable. -/
theorem NoNoRepresentable_of_product {m k : ℕ}
    (G₁ : Subgroup (Equiv.Perm (Fin m)))
    (G₂ : Subgroup (Equiv.Perm (Fin k)))
    (hG₁ : NoNoRepresentable G₁) (hG₂ : NoNoRepresentable G₂) :
    NoNoRepresentable
      (G₁ ⊗ G₂ : Subgroup (Equiv.Perm (Fin (m + k)))) :=
  NoNoRepresentable_product G₁ G₂ hG₁ hG₂

/-- Conjugate closure in the right-action orientation:
`g ↦ π⁻¹ * g * π`. -/
theorem NoNoRepresentable_of_conjugate {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n))
    (hG : NoNoRepresentable G) :
    NoNoRepresentable
      (G.map ((MulAut.conj π⁻¹ : MulAut (Equiv.Perm (Fin n))) :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  NoNoRepresentable_conjugate G π hG

/-- Coordinate-relabeling closure for an arbitrary equivalence of coordinate
sets. -/
theorem NoNoRepresentable_of_equiv_relabeling {n m : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (e : Fin n ≃ Fin m)
    (hG : NoNoRepresentable G) :
    NoNoRepresentable
      (G.map (Equiv.permCongrHom e :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))) :=
  NoNoRepresentable_permCongr e G hG

/-- Same-degree relabeling closure.  This is the weak form of conjugate
closure when the relabeling is a permutation of `Fin n`. -/
theorem NoNoRepresentable_of_relabeling {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n))
    (hG : NoNoRepresentable G) :
    NoNoRepresentable
      (G.map (Equiv.permCongrHom π :
        Equiv.Perm (Fin n) →* Equiv.Perm (Fin n))) :=
  NoNoRepresentable_of_equiv_relabeling G π hG

/-- Formal obstruction to the naive monotone/normal-subgroup closure:
`⊥ ≤ C₂`, `⊥` is normal, and `C₂` is no-no representable, but `⊥` is not. -/
theorem NoNoRepresentable_normal_le_counterexample :
    ∃ (G H : Subgroup (Equiv.Perm (Fin 2))),
      G ≤ H ∧ G.Normal ∧ NoNoRepresentable H ∧ ¬ NoNoRepresentable G := by
  refine ⟨⊥, C_2_subgroup, bot_le, Subgroup.normal_bot, NoNoRepresentable_C_2, ?_⟩
  exact not_NoNoRepresentable_bot

end BooleanQ2
