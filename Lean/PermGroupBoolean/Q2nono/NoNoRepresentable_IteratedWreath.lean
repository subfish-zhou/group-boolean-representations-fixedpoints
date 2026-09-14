import PermGroupBoolean.Q2nono.NoNoRepresentable_PolymorphicWreath
import PermGroupBoolean.Q2nono.NoNoRepresentable_SemidirectQuotient
import PermGroupBoolean.Q2nono.NotRepresentable_HigherDegree3
import Mathlib.Tactic

/-!
# More polymorphic no-no constructions: iterated and twisted wreaths

This file extends the round-35b polymorphic wreath API in the same structural
style: the public subgroups are exact symmetry groups of explicit block
transition functions, with separate membership lemmas for the advertised cyclic
middle/top motions.

No finite search is used in the polymorphic proofs in this file.
-/

open PermGroupBoolean
open Equiv
open Equiv.Perm

namespace BooleanQ2

open BoolSeq

namespace IteratedWreath

open PolymorphicWreath

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-! ## Iterated imprimitive block witnesses -/

/-- Two-level cyclic-in-block witness on `Fin (m * k)`. -/
def C_k_wr_C_m_function (k m : ℕ) : BoolSeq (m * k) → BoolSeq (m * k) :=
  blockwiseFunction m k (cyclicNoNoC_n k)

/-- Three-level cyclic-in-block witness on `Fin (p * (m * k))`. -/
def C_k_wr_C_m_wr_C_p_function (k m p : ℕ) :
    BoolSeq (p * (m * k)) → BoolSeq (p * (m * k)) :=
  blockwiseFunction p (m * k) (C_k_wr_C_m_function k m)

/-- Exact symmetry group of the three-level cyclic wreath witness. -/
def C_k_wr_C_m_wr_C_p_subgroup (k m p : ℕ) :
    Subgroup (Perm (p * (m * k))) :=
  Sym (C_k_wr_C_m_wr_C_p_function k m p)

/-- Two-level full-symmetric-in-block witness on `Fin (m * k)`. -/
noncomputable def S_k_wr_S_m_function (k m : ℕ) :
    BoolSeq (m * k) → BoolSeq (m * k) :=
  blockwiseFunction m k
    (PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap : BoolSeq k → BoolSeq k)

/-- Three-level full-symmetric-in-block witness on `Fin (p * (m * k))`. -/
noncomputable def S_k_wr_S_m_wr_C_p_function (k m p : ℕ) :
    BoolSeq (p * (m * k)) → BoolSeq (p * (m * k)) :=
  blockwiseFunction p (m * k) (S_k_wr_S_m_function k m)

/-- Exact symmetry group of the three-level full-symmetric wreath witness. -/
noncomputable def S_k_wr_S_m_wr_C_p_subgroup (k m p : ℕ) :
    Subgroup (Perm (p * (m * k))) :=
  Sym (S_k_wr_S_m_wr_C_p_function k m p)

theorem C_k_wr_C_m_function_noNoType
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    NoNoType (C_k_wr_C_m_function k m) := by
  exact blockwiseFunction_noNoType (m := m) (k := k)
    (f := cyclicNoNoC_n k) hm
    (cyclicNoNoC_n_noNoType_of_two_le k hk)

theorem S_k_wr_S_m_function_noNoType
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    NoNoType (S_k_wr_S_m_function k m) := by
  exact blockwiseFunction_noNoType (m := m) (k := k)
    (f := PermGroupBoolean.Q2nono.FPFBridge.topNoNoMap) hm
    (topNoNoMap_noNoType_of_two_le k hk)

/-- Priority A: three-level cyclic wreath-shaped family. -/
theorem NoNoRepresentable_C_k_wr_C_m_wr_C_p
    (k m p : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hp : 2 ≤ p) :
    NoNoRepresentable (C_k_wr_C_m_wr_C_p_subgroup k m p) := by
  refine ⟨C_k_wr_C_m_wr_C_p_function k m p, rfl, ?_⟩
  exact blockwiseFunction_noNoType (m := p) (k := m * k)
    (f := C_k_wr_C_m_function k m) (by omega)
    (C_k_wr_C_m_function_noNoType k m hk (by omega))

/-- Advertised cyclic-base/middle/top elements are symmetries of the
three-level cyclic witness.  The exact group is the symmetry group above; this
lemma exposes the intended iterated wreath generators. -/
theorem iterated_wreath_cyclic_mem_C_k_wr_C_m_wr_C_p
    {k m p : ℕ} (hk : 2 ≤ k)
    (τp : Perm p)
    (_hτp : τp ∈ Subgroup.closure ({finRotate p} : Set (Perm p)))
    (τm : Fin p → Perm m)
    (_hτm : ∀ a : Fin p,
      τm a ∈ Subgroup.closure ({finRotate m} : Set (Perm m)))
    (π : ∀ _a : Fin p, Fin m → Perm k)
    (hπ : ∀ (a : Fin p) (b : Fin m),
      π a b ∈ Subgroup.closure ({finRotate k} : Set (Perm k))) :
    wreathPerm (m := p) (k := m * k) τp
        (fun a => wreathPerm (m := m) (k := k) (τm a) (π a)) ∈
      C_k_wr_C_m_wr_C_p_subgroup k m p := by
  apply wreathPerm_mem_Sym_blockwiseFunction
  intro a
  exact wreath_cyclic_base_mem_C_k_wr_S_m (k := k) (m := m) hk
    (τm a) (π a) (hπ a)

/-- Priority A: iterated full-symmetric/base and block-symmetric family, with
cyclic top motions included by the membership lemma below. -/
theorem NoNoRepresentable_S_k_wr_S_m_wr_C_p
    (k m p : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hp : 2 ≤ p) :
    NoNoRepresentable (S_k_wr_S_m_wr_C_p_subgroup k m p) := by
  refine ⟨S_k_wr_S_m_wr_C_p_function k m p, rfl, ?_⟩
  exact blockwiseFunction_noNoType (m := p) (k := m * k)
    (f := S_k_wr_S_m_function k m) (by omega)
    (S_k_wr_S_m_function_noNoType k m hk (by omega))

/-- Advertised full-base/middle-symmetric and cyclic-top elements are symmetries
of the three-level full-symmetric witness. -/
theorem iterated_wreath_full_mem_S_k_wr_S_m_wr_C_p
    {k m p : ℕ}
    (τp : Perm p)
    (_hτp : τp ∈ Subgroup.closure ({finRotate p} : Set (Perm p)))
    (τm : Fin p → Perm m)
    (π : ∀ _a : Fin p, Fin m → Perm k) :
    wreathPerm (m := p) (k := m * k) τp
        (fun a => wreathPerm (m := m) (k := k) (τm a) (π a)) ∈
      S_k_wr_S_m_wr_C_p_subgroup k m p := by
  apply wreathPerm_mem_Sym_blockwiseFunction
  intro a
  apply wreathPerm_mem_Sym_blockwiseFunction
  intro b
  rw [PermGroupBoolean.Q2nono.FPFBridge.Sym_topNoNoMap_eq_top]
  trivial

/-! ## Primitive/twisted cyclic wreath relabeling -/

/-- A diagonal shear on product coordinates.  It is used to expose a twisted
same-degree action as a conjugate of the cyclic two-level action. -/
def productShearEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin a × Fin b where
  toFun q := (q.1, (finRotate b ^ q.1.val) q.2)
  invFun q := (q.1, ((finRotate b ^ q.1.val).symm) q.2)
  left_inv q := by
    simp
  right_inv q := by
    simp

/-- The flattened diagonal shear on `Fin (n * m)`. -/
def primitiveWreathTwistEquiv (n m : ℕ) : Fin (n * m) ≃ Fin (n * m) :=
  (finProdFinEquiv (m := n) (n := m)).symm.trans
    ((productShearEquiv n m).trans (finProdFinEquiv (m := n) (n := m)))

/-- Twisted/diagonal cyclic wreath action, as a same-degree conjugate of the
round-35b cyclic two-level action. -/
noncomputable def C_n_wr_C_m_primitive_subgroup (n m : ℕ) :
    Subgroup (Perm (n * m)) :=
  (PolymorphicWreath.C_k_wr_C_m_subgroup n m).map
    (Equiv.permCongrHom (primitiveWreathTwistEquiv n m))

/-- Priority B: the twisted/diagonal cyclic wreath action inherits the
polymorphic cyclic wreath no-no witness by coordinate transport. -/
theorem NoNoRepresentable_C_n_wr_C_m_primitive
    (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    NoNoRepresentable (C_n_wr_C_m_primitive_subgroup n m) := by
  exact NoNoRepresentable_of_equiv_relabeling
    (PolymorphicWreath.C_k_wr_C_m_subgroup n m)
    (primitiveWreathTwistEquiv n m)
    (PolymorphicWreath.NoNoRepresentable_C_k_wr_C_m n m hn (by omega))

/-! ## Central `C₂` extensions -/

/-- Priority D: adjoining a central faithful `C₂` block preserves no-no
representability for the block action on `Fin (n + 2)`. -/
theorem NoNoRepresentable_central_by_C_2 {n : ℕ}
    (G : Subgroup (Perm n)) (hG : NoNoRepresentable G) :
    NoNoRepresentable (G.blockDiag C_2_subgroup) :=
  SemidirectQuotient.NoNoRepresentable_extended_by_C_2 G hG

end IteratedWreath

end BooleanQ2

namespace PermGroupBoolean.Q2nono

open BooleanQ2
open BooleanQ2.IteratedWreath

/-! ## Alternating product obstruction facades -/

/-- Natural alternating groups in degree at least five are not representable.
This is the requested `S_k × A_m` obstruction input; product-level exact
projection is deliberately not asserted here. -/
theorem not_representable_A_m_natural_for_product_with_S_k
    (k m : ℕ) (_hk : 2 ≤ k) (hm : 5 ≤ m) :
    ¬ Representable (A_n_natural_subgroup : Subgroup (Equiv.Perm (Fin m))) :=
  not_representable_A_n_natural_of_ge_four m (by omega)

/-- Natural alternating factors in both degrees at least five are each
non-representable, so an `A_m × A_n` construction cannot be obtained by direct
product closure from natural alternating factors. -/
theorem not_representable_A_m_and_A_n_natural_for_product
    (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    ¬ Representable (A_n_natural_subgroup : Subgroup (Equiv.Perm (Fin m))) ∧
      ¬ Representable (A_n_natural_subgroup : Subgroup (Equiv.Perm (Fin n))) :=
  ⟨not_representable_A_n_natural_of_ge_four m (by omega),
    not_representable_A_n_natural_of_ge_four n (by omega)⟩

end PermGroupBoolean.Q2nono
