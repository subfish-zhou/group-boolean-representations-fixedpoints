import PermGroupBoolean.Q2fpf.UniversalRegularTheorem
import PermGroupBoolean.Q2fpf.RegularOrderTwoFPF
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

variable {n : ℕ}

local instance subgroupFintype
    (G : Subgroup (Equiv.Perm (Fin n))) : Fintype G :=
  Fintype.ofFinite G

local instance subgroupDecidableEq
    (G : Subgroup (Equiv.Perm (Fin n))) : DecidableEq G :=
  Classical.decEq G

/-- Group-level regularity predicate for an arbitrary concrete permutation
subgroup on `Fin n`.

This is the honest actual-regular interface used to connect any regular
subgroup, not just the cyclic/dihedral/elementary-Abelian families handled
elsewhere, to the universal actual-regular FPF theorems. -/
def IsRegularPermutationSubgroup
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∃ root : Fin n, ∀ i : Fin n, ∃! g : G,
    (g : Equiv.Perm (Fin n)) root = i

namespace IsRegularPermutationSubgroup

variable {G : Subgroup (Equiv.Perm (Fin n))}

/-- The distinguished root extracted from a regular-action proof. -/
noncomputable def root
    (hreg : IsRegularPermutationSubgroup G) : Fin n :=
  Classical.choose hreg

/-- Regularity at the extracted root. -/
theorem root_regular
    (hreg : IsRegularPermutationSubgroup G) :
    ∀ i : Fin n, ∃! g : G,
      (g : Equiv.Perm (Fin n)) hreg.root = i :=
  Classical.choose_spec hreg

/-- Orbit point reached from the distinguished root by a subgroup element. -/
def orbitPoint
    (hreg : IsRegularPermutationSubgroup G)
    (g : G) : Fin n :=
  (g : Equiv.Perm (Fin n)) hreg.root

@[simp] theorem orbitPoint_apply
    (hreg : IsRegularPermutationSubgroup G)
    (g : G) :
    hreg.orbitPoint g = (g : Equiv.Perm (Fin n)) hreg.root := rfl

theorem orbitPoint_injective
    (hreg : IsRegularPermutationSubgroup G) :
    Function.Injective hreg.orbitPoint := by
  intro g₁ g₂ h
  rcases hreg.root_regular (hreg.orbitPoint g₁) with ⟨g, hg, huniq⟩
  have hg₁ : g₁ = g := huniq g₁ (by simp [orbitPoint])
  have hg₂ : g₂ = g := huniq g₂ (by simpa [orbitPoint] using h.symm)
  exact hg₁.trans hg₂.symm

theorem orbitPoint_surjective
    (hreg : IsRegularPermutationSubgroup G) :
    Function.Surjective hreg.orbitPoint := by
  intro i
  rcases hreg.root_regular i with ⟨g, hg, _⟩
  exact ⟨g, hg⟩

theorem orbitPoint_bijective
    (hreg : IsRegularPermutationSubgroup G) :
    Function.Bijective hreg.orbitPoint :=
  ⟨hreg.orbitPoint_injective, hreg.orbitPoint_surjective⟩

/-- Orbit coordinates identifying the arbitrary regular subgroup with its
actual carrier `Fin n`. -/
noncomputable def coord
    (hreg : IsRegularPermutationSubgroup G) : G ≃ Fin n :=
  Equiv.ofBijective hreg.orbitPoint hreg.orbitPoint_bijective

@[simp] theorem coord_apply
    (hreg : IsRegularPermutationSubgroup G)
    (g : G) :
    hreg.coord g = hreg.orbitPoint g := rfl

theorem coord_bijective
    (hreg : IsRegularPermutationSubgroup G) :
    Function.Bijective hreg.coord :=
  hreg.coord.bijective

@[simp] theorem coord_symm_orbitPoint
    (hreg : IsRegularPermutationSubgroup G)
    (g : G) :
    hreg.coord.symm (hreg.orbitPoint g) = g :=
  hreg.coord.symm_apply_apply g

/-- Cardinality of an arbitrary regular subgroup matches the underlying
carrier size. -/
theorem card_eq
    (hreg : IsRegularPermutationSubgroup G) :
    Fintype.card G = n := by
  simpa using (Fintype.card_congr hreg.coord)

/-- In orbit coordinates, the abstract left regular action of the subgroup on
itself is literally the concrete ambient permutation action. -/
theorem leftRegularPerm_eq
    (hreg : IsRegularPermutationSubgroup G)
    (g : G) :
    leftRegularPerm (H := G) hreg.coord g =
      (g : Equiv.Perm (Fin n)) := by
  ext i
  let h : G := hreg.coord.symm i
  have hi : hreg.coord h = i := by
    simp [h]
  rw [← hi]
  rw [leftRegularPerm_apply]
  rfl

/-- The actual regular subgroup obtained from orbit coordinates is exactly the
original arbitrary regular subgroup. This equality is proved internally from
the regularity predicate and is not part of the input data. -/
theorem actualRegularSubgroup_eq
    (hreg : IsRegularPermutationSubgroup G) :
    actualRegularSubgroup (H := G) hreg.coord = G := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩
    exact by
      simpa [hreg.leftRegularPerm_eq g] using g.property
  · intro hσ
    exact ⟨⟨σ, hσ⟩, hreg.leftRegularPerm_eq ⟨σ, hσ⟩⟩

end IsRegularPermutationSubgroup

private theorem subgroup_nontrivial_of_ne_bot
    {G : Subgroup (Equiv.Perm (Fin n))} (hG : G ≠ ⊥) :
    Nontrivial G := by
  by_contra hnt
  apply hG
  ext σ
  constructor
  · intro hσ
    have hsub : Subsingleton G :=
      not_nontrivial_iff_subsingleton.mp hnt
    have hs : (⟨σ, hσ⟩ : G) = 1 := hsub.elim _ _
    simpa using congrArg Subtype.val hs
  · intro hσ
    have hσ' : σ = 1 := by
      simpa [Subgroup.mem_bot] using hσ
    exact by
      simpa [hσ'] using (G.one_mem)

private theorem sym_boolSeq_complement_eq_top :
    Sym (BoolSeq.complement : BoolSeq n → BoolSeq n) =
      (⊤ : Subgroup (Equiv.Perm (Fin n))) := by
  ext σ
  change
    (∀ x : BoolSeq n,
      BoolSeq.complement (x.rightAct σ) =
        (BoolSeq.complement x).rightAct σ) ↔ True
  constructor
  · intro _h
    trivial
  · intro _h x
    rfl

private theorem boolSeq_complement_fixedPointFree [NeZero n] :
    FixedPointFree (BoolSeq.complement : BoolSeq n → BoolSeq n) := by
  intro x hx
  have h0 := congrFun hx (0 : Fin n)
  simp [BoolSeq.complement] at h0

/-- Public literal witness for an arbitrary nontrivial regular permutation
subgroup on `Fin n`.

Away from the unique order-two obstruction this is the universal actual-regular
literal; in the order-two case it is the Boolean complement map. -/
noncomputable def arbitraryRegularMap
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    BoolSeq n → BoolSeq n :=
  if hcard : Fintype.card G = 2 then
    BoolSeq.complement
  else
    letI : Nontrivial G := subgroup_nontrivial_of_ne_bot (G := G) hG
    universalRegularMap (H := G)
      (IsRegularPermutationSubgroup.coord (G := G) hreg) hcard

/-- Exact symmetry statement for the public literal witness attached to an
arbitrary regular subgroup. -/
theorem arbitraryRegularMap_symmetry_exact
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    Sym (arbitraryRegularMap G hG hreg) = G := by
  classical
  let coord := IsRegularPermutationSubgroup.coord (G := G) hreg
  have hactual : actualRegularSubgroup (H := G) coord = G :=
    IsRegularPermutationSubgroup.actualRegularSubgroup_eq (G := G) hreg
  by_cases hcard : Fintype.card G = 2
  · have htop : actualRegularSubgroup (H := G) coord = ⊤ :=
      actualRegularSubgroup_eq_top_of_card_two (coord := coord) hcard
    calc
      Sym (arbitraryRegularMap G hG hreg) = ⊤ := by
        simpa [arbitraryRegularMap, hcard] using
          (sym_boolSeq_complement_eq_top (n := n))
      _ = actualRegularSubgroup (H := G) coord := by
        rw [htop]
      _ = G := hactual
  · haveI : Nontrivial G := subgroup_nontrivial_of_ne_bot (G := G) hG
    calc
      Sym (arbitraryRegularMap G hG hreg) =
          actualRegularSubgroup (H := G) coord := by
            simpa [arbitraryRegularMap, hcard] using
              (universalRegularMap_symmetry_exact (H := G) coord hcard)
      _ = G := hactual

/-- The public literal witness for an arbitrary regular subgroup is
fixed-point-free. -/
theorem arbitraryRegularMap_fixedPointFree
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    FixedPointFree (arbitraryRegularMap G hG hreg) := by
  classical
  by_cases hcard : Fintype.card G = 2
  · have hn : n = 2 := by
      have hcoord : 2 = n := by
        simpa [hcard] using
          (Fintype.card_congr
            (IsRegularPermutationSubgroup.coord (G := G) hreg))
      exact hcoord.symm
    haveI : NeZero n := ⟨by
      rw [hn]
      exact two_ne_zero⟩
    simpa [arbitraryRegularMap, hcard] using
      (boolSeq_complement_fixedPointFree (n := n))
  · haveI : Nontrivial G := subgroup_nontrivial_of_ne_bot (G := G) hG
    simpa [arbitraryRegularMap, hcard] using
      (universalRegularMap_fixedPointFree (H := G)
        (IsRegularPermutationSubgroup.coord (G := G) hreg) hcard)

/-- Arbitrary nontrivial regular permutation subgroups are FPF representable.

This case-splits on `|G| = 2`, routing to the order-two complement witness in
that unique obstruction case and to the universal actual-regular theorem
otherwise. -/
theorem arbitraryRegularSubgroup_fpfRepresentable
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : G ≠ ⊥) (hreg : IsRegularPermutationSubgroup G) :
    FPFRepresentable G := by
  let coord := IsRegularPermutationSubgroup.coord (G := G) hreg
  have hactual : actualRegularSubgroup (H := G) coord = G :=
    IsRegularPermutationSubgroup.actualRegularSubgroup_eq (G := G) hreg
  by_cases hcard : Fintype.card G = 2
  · rw [← hactual]
    exact actualRegularSubgroup_card_two_fpfRepresentable
      (coord := coord) hcard
  · haveI : Nontrivial G := subgroup_nontrivial_of_ne_bot (G := G) hG
    rw [← hactual]
    exact actualRegularSubgroup_fpfRepresentable_of_card_ne_two
      (H := G) coord hcard

/-- Q2-style wrapper for arbitrary nontrivial regular permutation subgroups. -/
theorem arbitraryRegularSubgroup_q2fpf
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hreg : IsRegularPermutationSubgroup G) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro hPremise
  exact arbitraryRegularSubgroup_fpfRepresentable G hPremise.1 hreg

end

end PermGroupBoolean.Q2fpf
