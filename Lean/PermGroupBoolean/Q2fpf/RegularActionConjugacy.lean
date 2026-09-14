import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

noncomputable section

/-- Conjugacy data for two root-regular actions on the same finite carrier.

The conjugating permutation and subgroup equality are derived from the group
isomorphism and the two root orbit coordinates; they are not input data. -/
structure RegularActionConjugacyData
    {n : ℕ}
    (G H : Subgroup (Equiv.Perm (Fin n))) where
  iso : G ≃* H
  rootG : Fin n
  rootH : Fin n
  root_regular_G :
    ∀ p : Fin n, ∃! g : G, (g : Equiv.Perm (Fin n)) rootG = p
  root_regular_H :
    ∀ p : Fin n, ∃! h : H, (h : Equiv.Perm (Fin n)) rootH = p

namespace RegularActionConjugacyData

variable {n : ℕ}
variable {G H : Subgroup (Equiv.Perm (Fin n))}

/-- Orbit coordinate on the `G` side. -/
def orbitPointG (d : RegularActionConjugacyData G H) (g : G) : Fin n :=
  (g : Equiv.Perm (Fin n)) d.rootG

/-- Orbit coordinate on the `H` side. -/
def orbitPointH (d : RegularActionConjugacyData G H) (h : H) : Fin n :=
  (h : Equiv.Perm (Fin n)) d.rootH

theorem orbitPointG_injective
    (d : RegularActionConjugacyData G H) :
    Function.Injective d.orbitPointG := by
  intro g₁ g₂ h
  rcases d.root_regular_G (d.orbitPointG g₁) with ⟨g, hg, huniq⟩
  have h₁ : g₁ = g := huniq g₁ (by simp [orbitPointG])
  have h₂ : g₂ = g := huniq g₂ (by simpa [orbitPointG] using h.symm)
  exact h₁.trans h₂.symm

theorem orbitPointG_surjective
    (d : RegularActionConjugacyData G H) :
    Function.Surjective d.orbitPointG := by
  intro p
  rcases d.root_regular_G p with ⟨g, hg, _⟩
  exact ⟨g, hg⟩

theorem orbitPointG_bijective
    (d : RegularActionConjugacyData G H) :
    Function.Bijective d.orbitPointG :=
  ⟨d.orbitPointG_injective, d.orbitPointG_surjective⟩

theorem orbitPointH_injective
    (d : RegularActionConjugacyData G H) :
    Function.Injective d.orbitPointH := by
  intro h₁ h₂ h
  rcases d.root_regular_H (d.orbitPointH h₁) with ⟨g, hg, huniq⟩
  have h₁' : h₁ = g := huniq h₁ (by simp [orbitPointH])
  have h₂' : h₂ = g := huniq h₂ (by simpa [orbitPointH] using h.symm)
  exact h₁'.trans h₂'.symm

theorem orbitPointH_surjective
    (d : RegularActionConjugacyData G H) :
    Function.Surjective d.orbitPointH := by
  intro p
  rcases d.root_regular_H p with ⟨h, hh, _⟩
  exact ⟨h, hh⟩

theorem orbitPointH_bijective
    (d : RegularActionConjugacyData G H) :
    Function.Bijective d.orbitPointH :=
  ⟨d.orbitPointH_injective, d.orbitPointH_surjective⟩

/-- The `G` action's root orbit as an equivalence with the carrier. -/
noncomputable def orbitEquivG
    (d : RegularActionConjugacyData G H) : G ≃ Fin n :=
  Equiv.ofBijective d.orbitPointG d.orbitPointG_bijective

/-- The `H` action's root orbit as an equivalence with the carrier. -/
noncomputable def orbitEquivH
    (d : RegularActionConjugacyData G H) : H ≃ Fin n :=
  Equiv.ofBijective d.orbitPointH d.orbitPointH_bijective

@[simp] theorem orbitEquivG_apply
    (d : RegularActionConjugacyData G H) (g : G) :
    d.orbitEquivG g = d.orbitPointG g := rfl

@[simp] theorem orbitEquivH_apply
    (d : RegularActionConjugacyData G H) (h : H) :
    d.orbitEquivH h = d.orbitPointH h := rfl

@[simp] theorem orbitPointG_mul
    (d : RegularActionConjugacyData G H) (g₁ g₂ : G) :
    (g₁ : Equiv.Perm (Fin n)) (d.orbitPointG g₂) =
      d.orbitPointG (g₁ * g₂) := by
  simp [orbitPointG, Equiv.Perm.mul_apply]

@[simp] theorem orbitPointH_mul
    (d : RegularActionConjugacyData G H) (h₁ h₂ : H) :
    (h₁ : Equiv.Perm (Fin n)) (d.orbitPointH h₂) =
      d.orbitPointH (h₁ * h₂) := by
  simp [orbitPointH, Equiv.Perm.mul_apply]

/-- Coordinate permutation obtained by moving from the `G` root orbit through
the supplied group isomorphism to the `H` root orbit. -/
noncomputable def relabel
    (d : RegularActionConjugacyData G H) : Equiv.Perm (Fin n) :=
  d.orbitEquivG.symm.trans (d.iso.toEquiv.trans d.orbitEquivH)

@[simp] theorem relabel_orbitPointG
    (d : RegularActionConjugacyData G H) (g : G) :
    d.relabel (d.orbitPointG g) = d.orbitPointH (d.iso g) := by
  change d.orbitEquivH
      (d.iso (d.orbitEquivG.symm (d.orbitEquivG g))) =
    d.orbitEquivH (d.iso g)
  rw [d.orbitEquivG.symm_apply_apply]

@[simp] theorem relabel_symm_orbitPointH
    (d : RegularActionConjugacyData G H) (h : H) :
    d.relabel.symm (d.orbitPointH h) =
      d.orbitPointG (d.iso.symm h) := by
  change d.orbitEquivG
      (d.iso.symm (d.orbitEquivH.symm (d.orbitEquivH h))) =
    d.orbitEquivG (d.iso.symm h)
  rw [d.orbitEquivH.symm_apply_apply]

/-- Elementwise intertwining: the derived coordinate permutation sends each
element of `G` to its image under `iso`. -/
theorem relabel_permCongr_iso
    (d : RegularActionConjugacyData G H) (g : G) :
    d.relabel.permCongr (g : Equiv.Perm (Fin n)) =
      (d.iso g : H) := by
  ext p
  let h : H := d.orbitEquivH.symm p
  have hp : p = d.orbitPointH h := by
    change p = d.orbitEquivH (d.orbitEquivH.symm p)
    exact (d.orbitEquivH.apply_symm_apply p).symm
  rw [hp]
  simp [d.iso.map_mul]

/-- The derived coordinate relabeling conjugates the whole subgroup `G`
exactly onto `H`. -/
theorem relabelSubgroup_eq
    (d : RegularActionConjugacyData G H) :
    relabelSubgroup d.relabel G = H := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    change d.relabel.permCongr τ ∈ H
    rw [d.relabel_permCongr_iso ⟨τ, hτ⟩]
    exact (d.iso ⟨τ, hτ⟩).property
  · intro hσ
    let h : H := ⟨σ, hσ⟩
    let g : G := d.iso.symm h
    refine ⟨(g : Equiv.Perm (Fin n)), g.property, ?_⟩
    simpa [g, h] using d.relabel_permCongr_iso g

/-- Same-carrier conjugacy in the orientation expected by
`LiteralConjugacyTransport`. -/
noncomputable def sameCarrierConjugacy
    (d : RegularActionConjugacyData G H) :
    SameCarrierConjugacy G H where
  relabel := d.relabel
  canonical_eq := d.relabelSubgroup_eq.symm

/-- Transport an FPF representation from the `H` action to the `G` action. -/
theorem toFPFRepresentable
    (d : RegularActionConjugacyData G H)
    (hH : FPFRepresentable H) :
    FPFRepresentable G :=
  d.sameCarrierConjugacy.fpf_actual hH

/-- Q2-style endpoint. Once the regular-action conjugacy and an FPF
representation on the `H` side are available, the usual nontriviality and
representability assumptions on `G` need no further use. -/
theorem q2fpf
    (d : RegularActionConjugacyData G H)
    (hH : FPFRepresentable H) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G :=
  fun _ => d.toFPFRepresentable hH

end RegularActionConjugacyData

end

end PermGroupBoolean.Q2fpf
