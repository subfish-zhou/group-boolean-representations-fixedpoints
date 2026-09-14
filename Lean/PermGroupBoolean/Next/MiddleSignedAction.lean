import PermGroupBoolean.Next.OrbitSwap
import PermGroupBoolean.Next.NinePalette
import Mathlib.Tactic

namespace MiddleThree
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

abbrev Triple := LayerRepair.Triple
abbrev SignedPerm (n : ℕ) := Equiv.Perm (Fin n) × Bool

namespace SignedPerm
variable {n : ℕ}

def unit : SignedPerm n := (1, false)
def comp (s t : SignedPerm n) : SignedPerm n := (s.1 * t.1, s.2 ^^ t.2)
def inverse (s : SignedPerm n) : SignedPerm n := (s.1⁻¹, s.2)

theorem unit_comp (s : SignedPerm n) : comp unit s = s := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [comp, unit]

theorem comp_unit (s : SignedPerm n) : comp s unit = s := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [comp, unit]

theorem comp_assoc (s t u : SignedPerm n) :
    comp (comp s t) u = comp s (comp t u) := by
  rcases s with ⟨σ, e⟩
  rcases t with ⟨τ, d⟩
  rcases u with ⟨ρ, c⟩
  cases e <;> cases d <;> cases c <;> simp [comp, mul_assoc]

theorem comp_inverse_cancel (s : SignedPerm n) :
    comp s (inverse s) = unit := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [comp, inverse, unit]

theorem inverse_comp_cancel (s : SignedPerm n) :
    comp (inverse s) s = unit := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [comp, inverse, unit]

theorem flip_commutes (s : SignedPerm n) :
    comp (1, true) s = comp s (1, true) := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [comp]

end SignedPerm

namespace W
variable {n : ℕ}

def kappa (z : Triple n) : Triple n := (z.1.complement, z.2.2, z.2.1)

theorem kappa_involutive : Function.Involutive (@kappa n) := by
  intro z
  simp [kappa]

@[simp] theorem kappa_kappa (z : Triple n) : kappa (kappa z) = z :=
  kappa_involutive z

theorem kappa_perm (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    kappa (LayerRepair.Triple.act z σ) = LayerRepair.Triple.act (kappa z) σ := rfl

def act (z : Triple n) (s : SignedPerm n) : Triple n :=
  if s.2 then kappa (LayerRepair.Triple.act z s.1) else LayerRepair.Triple.act z s.1

@[simp] theorem act_false (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    act z (σ, false) = (z.1.rightAct σ, z.2.1.rightAct σ, z.2.2.rightAct σ) := rfl

@[simp] theorem act_true (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    act z (σ, true) =
      ((z.1.rightAct σ).complement, z.2.2.rightAct σ, z.2.1.rightAct σ) := rfl

theorem act_unit (z : Triple n) : act z SignedPerm.unit = z :=
  LayerRepair.Triple.act_one z

theorem act_comp (z : Triple n) (s t : SignedPerm n) :
    act z (SignedPerm.comp s t) = act (act z s) t := by
  rcases s with ⟨σ, e⟩
  rcases t with ⟨τ, d⟩
  cases e <;> cases d <;>
    simp [act, SignedPerm.comp, kappa_perm, LayerRepair.Triple.act_mul,
      kappa_kappa]

theorem act_cancel (z : Triple n) (s : SignedPerm n) :
    act (act z s) (SignedPerm.inverse s) = z := by
  rw [← act_comp, SignedPerm.comp_inverse_cancel, act_unit]

theorem act_inverse_cancel (z : Triple n) (s : SignedPerm n) :
    act (act z (SignedPerm.inverse s)) s = z := by
  rw [← act_comp, SignedPerm.inverse_comp_cancel, act_unit]

def Related (x y : Triple n) : Prop := ∃ s, act x s = y

theorem related_refl (x : Triple n) : Related x x := ⟨SignedPerm.unit, act_unit x⟩

theorem related_symm {x y : Triple n} (h : Related x y) : Related y x := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨SignedPerm.inverse s, act_cancel x s⟩

theorem related_trans {x y z : Triple n} (h : Related x y) (h' : Related y z) :
    Related x z := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := h'
  exact ⟨SignedPerm.comp s t, act_comp x s t⟩

theorem related_act (x z : Triple n) (s : SignedPerm n) :
    Related x (act z s) ↔ Related x z := by
  constructor
  · intro h
    exact related_trans h (related_symm ⟨s, rfl⟩)
  · intro h
    exact related_trans h ⟨s, rfl⟩

def SameStabilizer (x y : Triple n) : Prop :=
  ∀ s : SignedPerm n, act x s = x ↔ act y s = y

abbrev Safe (z : Triple n) : Prop := LayerRepair.Triple.Safe z

theorem safe_act (z : Triple n) (s : SignedPerm n) :
    Safe (act z s) ↔ Safe z := by
  rcases s with ⟨σ, e⟩
  cases e
  · exact LayerRepair.Triple.safe_act z σ
  · change (z.2.2.rightAct σ ≠ BoolSeq.zero ∧ z.2.1.rightAct σ ≠ BoolSeq.zero) ↔ _
    exact (and_congr (not_congr (rightAct_eq_zero_iff z.2.2 σ))
      (not_congr (rightAct_eq_zero_iff z.2.1 σ))).trans and_comm

theorem safe_of_related {x y : Triple n} (h : Related x y) :
    Safe x ↔ Safe y := by
  obtain ⟨s, rfl⟩ := h
  exact (safe_act x s).symm

theorem root_act_congr {x y : Triple n} (h : x.1 = y.1) (s : SignedPerm n) :
    (act x s).1 = (act y s).1 := by
  rcases s with ⟨σ, e⟩
  cases e <;> simp [h]

end W
end MiddleThree
