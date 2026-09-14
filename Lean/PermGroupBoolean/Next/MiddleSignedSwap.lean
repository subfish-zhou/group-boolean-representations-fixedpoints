import PermGroupBoolean.Next.MiddleSignedAction

namespace MiddleThree.W
open PermGroupBoolean
variable {n : ℕ}

theorem transport_unique {x y : Triple n}
    (hstab : SameStabilizer x y) {s t : SignedPerm n}
    (h : act x s = act x t) : act y s = act y t := by
  have hx : act x (SignedPerm.comp s (SignedPerm.inverse t)) = x := by
    rw [act_comp, h, act_cancel]
  have hy := (hstab (SignedPerm.comp s (SignedPerm.inverse t))).mp hx
  have hh := congrArg (fun z => act z t) hy
  simpa only [act_comp, act_inverse_cancel] using hh

noncomputable def transport (x y z : Triple n) : Triple n := by
  classical
  exact if h : Related x z then act y h.choose else z

theorem transport_act {x y : Triple n} (hstab : SameStabilizer x y)
    (s : SignedPerm n) : transport x y (act x s) = act y s := by
  classical
  have h : Related x (act x s) := ⟨s, rfl⟩
  rw [transport, dif_pos h]
  exact transport_unique hstab h.choose_spec

noncomputable def orbitSwap (x y z : Triple n) : Triple n := by
  classical
  exact if Related x z then transport x y z
    else if Related y z then transport y x z else z

theorem orbitSwap_left {x y : Triple n}
    (hstab : SameStabilizer x y) (s : SignedPerm n) :
    orbitSwap x y (act x s) = act y s := by
  classical
  rw [orbitSwap, if_pos (show Related x (act x s) from ⟨s, rfl⟩)]
  exact transport_act hstab s

theorem orbitSwap_right {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y)
    (s : SignedPerm n) : orbitSwap x y (act y s) = act x s := by
  classical
  rw [orbitSwap, if_neg (fun h => hdis ((related_act x y s).mp h)),
    if_pos (show Related y (act y s) from ⟨s, rfl⟩)]
  exact transport_act (fun t => (hstab t).symm) s

theorem orbitSwap_outside {x y z : Triple n}
    (hx : ¬ Related x z) (hy : ¬ Related y z) : orbitSwap x y z = z := by
  classical
  simp only [orbitSwap, if_neg hx, if_neg hy]

theorem orbitSwap_natural {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y)
    (z : Triple n) (s : SignedPerm n) :
    orbitSwap x y (act z s) = act (orbitSwap x y z) s := by
  classical
  by_cases hx : Related x z
  · obtain ⟨t, rfl⟩ := hx
    rw [← act_comp, orbitSwap_left hstab, orbitSwap_left hstab, act_comp]
  · by_cases hy : Related y z
    · obtain ⟨t, rfl⟩ := hy
      rw [← act_comp, orbitSwap_right hdis hstab, orbitSwap_right hdis hstab, act_comp]
    · rw [orbitSwap_outside hx hy,
        orbitSwap_outside (fun h => hx ((related_act x z s).mp h))
          (fun h => hy ((related_act y z s).mp h))]

theorem orbitSwap_root {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (hroot : x.1 = y.1)
    (z : Triple n) : (orbitSwap x y z).1 = z.1 := by
  classical
  by_cases hx : Related x z
  · obtain ⟨s, rfl⟩ := hx
    rw [orbitSwap_left hstab]
    exact root_act_congr hroot.symm s
  · by_cases hy : Related y z
    · obtain ⟨s, rfl⟩ := hy
      rw [orbitSwap_right hdis hstab]
      exact root_act_congr hroot s
    · rw [orbitSwap_outside hx hy]

theorem orbitSwap_involutive {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) :
    Function.Involutive (orbitSwap x y) := by
  classical
  intro z
  by_cases hx : Related x z
  · obtain ⟨s, rfl⟩ := hx
    rw [orbitSwap_left hstab, orbitSwap_right hdis hstab]
  · by_cases hy : Related y z
    · obtain ⟨s, rfl⟩ := hy
      rw [orbitSwap_right hdis hstab, orbitSwap_left hstab]
    · rw [orbitSwap_outside hx hy, orbitSwap_outside hx hy]

theorem orbitSwap_kappa {x y : Triple n}
    (hdis : ¬ Related x y) (hstab : SameStabilizer x y) (z : Triple n) :
    orbitSwap x y (kappa z) = kappa (orbitSwap x y z) := by
  simpa [act, LayerRepair.Triple.act_one] using
    orbitSwap_natural hdis hstab z (1, true)

end MiddleThree.W
