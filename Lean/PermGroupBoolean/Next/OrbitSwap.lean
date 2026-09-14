import PermGroupBoolean.Next.RankSourceOrbits
import PermGroupBoolean.Next.PairPaths

namespace LayerRepair
open PermGroupBoolean BooleanQ2 PermGroupBoolean.Q2fpf

abbrev Triple (n : ℕ) := BoolSeq n × (BoolSeq n × BoolSeq n)

namespace Triple
variable {n : ℕ}

def act (z : Triple n) (σ : Equiv.Perm (Fin n)) : Triple n :=
  (z.1.rightAct σ, z.2.1.rightAct σ, z.2.2.rightAct σ)

theorem act_one (z : Triple n) : act z 1 = z := by
  simp [act, BoolSeq.rightAct_one_perm]

theorem act_mul (z : Triple n) (σ τ : Equiv.Perm (Fin n)) :
    act z (σ * τ) = act (act z σ) τ := by
  simp [act, BoolSeq.rightAct_mul]

theorem act_cancel (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    act (act z σ) σ⁻¹ = z := by
  rw [← act_mul, mul_inv_cancel, act_one]

def Related (x y : Triple n) : Prop := ∃ σ, act x σ = y

theorem related_refl (x : Triple n) : Related x x := ⟨1, act_one x⟩

theorem related_symm {x y : Triple n} (h : Related x y) : Related y x := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ⁻¹, act_cancel x σ⟩

theorem related_trans {x y z : Triple n} (h : Related x y) (h' : Related y z) :
    Related x z := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨τ, rfl⟩ := h'
  exact ⟨σ * τ, act_mul x σ τ⟩

theorem related_act (x z : Triple n) (σ : Equiv.Perm (Fin n)) :
    Related x (act z σ) ↔ Related x z := by
  constructor
  · intro h
    exact related_trans h (related_symm ⟨σ, rfl⟩)
  · intro h
    exact related_trans h ⟨σ, rfl⟩

def SameStabilizer (x y : Triple n) : Prop :=
  ∀ σ, act x σ = x ↔ act y σ = y

theorem transport_unique {x y : Triple n}
    (hstab : SameStabilizer x y) {σ τ : Equiv.Perm (Fin n)}
    (h : act x σ = act x τ) : act y σ = act y τ := by
  have hx : act x (σ * τ⁻¹) = x := by
    rw [act_mul, h, act_cancel]
  have hy := (hstab (σ * τ⁻¹)).mp hx
  have hh := congrArg (fun z => act z τ) hy
  simpa only [← act_mul, mul_assoc, inv_mul_cancel, mul_one] using hh

noncomputable def transport (x y z : Triple n) : Triple n := by
  classical
  exact if h : Related x z then act y h.choose else z

theorem transport_act {x y : Triple n} (hstab : SameStabilizer x y)
    (σ : Equiv.Perm (Fin n)) :
    transport x y (act x σ) = act y σ := by
  classical
  have h : Related x (act x σ) := ⟨σ, rfl⟩
  rw [transport, dif_pos h]
  exact transport_unique hstab h.choose_spec

/-- Choice is used only to select a transporter in an inhabited orbit. -/
noncomputable def orbitSwap (x y z : Triple n) : Triple n := by
  classical
  exact if Related x z then transport x y z
    else if Related y z then transport y x z else z

theorem orbitSwap_left {x y : Triple n}
    (hstab : SameStabilizer x y) (σ : Equiv.Perm (Fin n)) :
    orbitSwap x y (act x σ) = act y σ := by
  classical
  rw [orbitSwap, if_pos (show Related x (act x σ) from ⟨σ, rfl⟩)]
  exact transport_act hstab σ

theorem orbitSwap_right {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y)
    (σ : Equiv.Perm (Fin n)) :
    orbitSwap x y (act y σ) = act x σ := by
  classical
  rw [orbitSwap, if_neg (fun h => hdis ((related_act x y σ).mp h)),
    if_pos (show Related y (act y σ) from ⟨σ, rfl⟩)]
  exact transport_act (fun τ => (hstab τ).symm) σ

theorem orbitSwap_outside {x y z : Triple n}
    (hx : ¬ Related x z) (hy : ¬ Related y z) : orbitSwap x y z = z := by
  classical
  simp only [orbitSwap, if_neg hx, if_neg hy]

theorem orbitSwap_natural {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y)
    (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    orbitSwap x y (act z σ) = act (orbitSwap x y z) σ := by
  classical
  by_cases hx : Related x z
  · obtain ⟨τ, rfl⟩ := hx
    rw [← act_mul, orbitSwap_left hstab, orbitSwap_left hstab, act_mul]
  · by_cases hy : Related y z
    · obtain ⟨τ, rfl⟩ := hy
      rw [← act_mul, orbitSwap_right hdis hstab, orbitSwap_right hdis hstab, act_mul]
    · rw [orbitSwap_outside hx hy,
        orbitSwap_outside (fun h => hx ((related_act x z σ).mp h))
          (fun h => hy ((related_act y z σ).mp h))]

theorem orbitSwap_root {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1)
    (z : Triple n) : (orbitSwap x y z).1 = z.1 := by
  classical
  by_cases hx : Related x z
  · obtain ⟨σ, rfl⟩ := hx
    rw [orbitSwap_left hstab]
    exact congrArg (fun A => A.rightAct σ) hroot.symm
  · by_cases hy : Related y z
    · obtain ⟨σ, rfl⟩ := hy
      rw [orbitSwap_right hdis hstab]
      exact congrArg (fun A => A.rightAct σ) hroot
    · rw [orbitSwap_outside hx hy]

theorem orbitSwap_involutive {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) :
    Function.Involutive (orbitSwap x y) := by
  classical
  intro z
  by_cases hx : Related x z
  · obtain ⟨σ, rfl⟩ := hx
    rw [orbitSwap_left hstab, orbitSwap_right hdis hstab]
  · by_cases hy : Related y z
    · obtain ⟨σ, rfl⟩ := hy
      rw [orbitSwap_right hdis hstab, orbitSwap_left hstab]
    · rw [orbitSwap_outside hx hy, orbitSwap_outside hx hy]

def Safe (z : Triple n) : Prop :=
  z.2.1 ≠ BoolSeq.zero ∧ z.2.2 ≠ BoolSeq.zero

theorem safe_act (z : Triple n) (σ : Equiv.Perm (Fin n)) :
    Safe (act z σ) ↔ Safe z := by
  change (z.2.1.rightAct σ ≠ BoolSeq.zero ∧ z.2.2.rightAct σ ≠ BoolSeq.zero) ↔ _
  exact and_congr (not_congr (rightAct_eq_zero_iff z.2.1 σ))
    (not_congr (rightAct_eq_zero_iff z.2.2 σ))

theorem safe_of_related {x y : Triple n} (h : Related x y) :
    Safe x ↔ Safe y := by
  obtain ⟨σ, rfl⟩ := h
  exact (safe_act x σ).symm

end Triple
end LayerRepair
