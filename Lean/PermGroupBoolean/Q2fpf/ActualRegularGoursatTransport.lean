import PermGroupBoolean.Q2fpf.LiteralConjugacyTransport
import PermGroupBoolean.Q2fpf.RegularGoursatFibreProductFPF

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

open BooleanQ2

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Elementwise transport data identifying an actual permutation subgroup with
the target of a regular Goursat fibre-product construction.

The coordinate relabeling is explicit.  The subgroup equality is deliberately
not stored: it is derived below from the two elementwise laws. -/
structure ActualRegularGoursatTransportData
    {m n : ℕ}
    {A : Subgroup (Equiv.Perm (Fin m))}
    {B : Subgroup (Equiv.Perm (Fin n))}
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]
    (G : Subgroup (Equiv.Perm (Fin (m + n))))
    (d : RegularGoursatFibreProductData A B Q) where
  relabel : Equiv.Perm (Fin (m + n))
  actual_to_target :
    ∀ {g : Equiv.Perm (Fin (m + n))}, g ∈ G →
      relabel.permCongr g ∈ d.target
  target_to_actual :
    ∀ {ρ : Equiv.Perm (Fin (m + n))}, ρ ∈ d.target →
      ∃ g : Equiv.Perm (Fin (m + n)), g ∈ G ∧
        relabel.permCongr g = ρ

namespace ActualRegularGoursatTransportData

variable {m n : ℕ}
variable {A : Subgroup (Equiv.Perm (Fin m))}
variable {B : Subgroup (Equiv.Perm (Fin n))}
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Group Q]
variable {G : Subgroup (Equiv.Perm (Fin (m + n)))}
variable {d : RegularGoursatFibreProductData A B Q}

/-- The two elementwise transport laws identify the relabeled actual subgroup
with the regular Goursat target. -/
theorem relabelSubgroup_eq_target
    (t : ActualRegularGoursatTransportData G d) :
    relabelSubgroup t.relabel G = d.target := by
  ext ρ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact t.actual_to_target hg
  · intro hρ
    rcases t.target_to_actual hρ with ⟨g, hg, hρg⟩
    exact ⟨g, hg, hρg⟩

/-- Same-carrier coordinate conjugacy from the actual subgroup to the regular
Goursat target. -/
def sameCarrierConjugacy
    (t : ActualRegularGoursatTransportData G d) :
    SameCarrierConjugacy G d.target where
  relabel := t.relabel
  canonical_eq := t.relabelSubgroup_eq_target.symm

/-- Transport the regular Goursat target's FPF representation back to the
actual subgroup. -/
theorem toFPFRepresentable
    (t : ActualRegularGoursatTransportData G d) :
    FPFRepresentable G :=
  t.sameCarrierConjugacy.fpf_actual d.target_fpfRepresentable

/-- Q2-facing wrapper for an actual regular Goursat fibre-product subgroup. -/
theorem q2fpf
    (t : ActualRegularGoursatTransportData G d) :
    G ≠ ⊥ ∧ Representable G → FPFRepresentable G := by
  intro _
  exact t.toFPFRepresentable

end ActualRegularGoursatTransportData

end PermGroupBoolean.Q2fpf
