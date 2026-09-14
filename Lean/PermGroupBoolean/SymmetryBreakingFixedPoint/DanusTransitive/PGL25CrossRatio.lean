import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PrimitivePGLSmall
open PermGroupBoolean
namespace BooleanFixedPointSymmetry.DanusTransitive
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def cr : Option F5 → Option F5 → Option F5 → Option F5 → F5
  | none, some y, some z, some w => (w-y)/(z-y)
  | some x, none, some z, some w => (z-x)/(w-x)
  | some x, some y, none, some w => (w-y)/(w-x)
  | some x, some y, some z, none => (z-x)/(z-y)
  | some x, some y, some z, some w => ((z-x)*(w-y))/((z-y)*(w-x))
  | _, _, _, _ => 0

private theorem cr_translation (a : F5) (x y z w : Option F5) :
    cr (pgl25Translation a x) (pgl25Translation a y)
      (pgl25Translation a z) (pgl25Translation a w) = cr x y z w := by
  rcases x with _ | x <;> rcases y with _ | y <;>
    rcases z with _ | z <;> rcases w with _ | w
  all_goals simp [pgl25Translation, ProjectivePGL.translation, cr]
  all_goals try ring

private theorem cr_scale (c : F5) (hc : c ≠ 0) (x y z w : Option F5) :
    cr (Option.map (c * ·) x) (Option.map (c * ·) y)
      (Option.map (c * ·) z) (Option.map (c * ·) w) = cr x y z w := by
  rcases x with _ | x <;> rcases y with _ | y <;>
    rcases z with _ | z <;> rcases w with _ | w
  all_goals simp only [Option.map, cr]
  all_goals field_simp [hc]
  all_goals ring

private theorem cr_dilation (u : F5ˣ) (x y z w : Option F5) :
    cr (pgl25Dilation u x) (pgl25Dilation u y)
      (pgl25Dilation u z) (pgl25Dilation u w) = cr x y z w := by
  simp only [pgl25Dilation, ProjectivePGL.dilation, Equiv.optionCongr_apply]
  exact cr_scale (u : F5) (Units.ne_zero u) x y z w

@[simp] private theorem inv_sub_neg_add (a b : F5) :
    (a - b)⁻¹ = -(-a + b)⁻¹ := by
  rw [show -a + b = -(a - b) by ring, inv_neg]
  simp

private theorem cr_inversion (x y z w : Option F5)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    cr (pgl25Inversion x) (pgl25Inversion y)
      (pgl25Inversion z) (pgl25Inversion w) = cr x y z w := by
  rcases x with _ | x <;> rcases y with _ | y <;>
    rcases z with _ | z <;> rcases w with _ | w
  all_goals try { exact (hxy rfl).elim }
  all_goals try { exact (hxz rfl).elim }
  all_goals try { exact (hxw rfl).elim }
  all_goals try { exact (hyz rfl).elim }
  all_goals try { exact (hyw rfl).elim }
  all_goals try { exact (hzw rfl).elim }
  all_goals try simp only [Option.some.injEq] at hxy
  all_goals try simp only [Option.some.injEq] at hxz
  all_goals try simp only [Option.some.injEq] at hxw
  all_goals try simp only [Option.some.injEq] at hyz
  all_goals try simp only [Option.some.injEq] at hyw
  all_goals try simp only [Option.some.injEq] at hzw
  case none.some.some.some =>
    have hyz' : y ≠ z := by intro h; exact hyz (congrArg some h)
    have hyw' : y ≠ w := by intro h; exact hyw (congrArg some h)
    have hzw' : z ≠ w := by intro h; exact hzw (congrArg some h)
    by_cases hy0 : y = 0 <;> by_cases hz0 : z = 0 <;> by_cases hw0 : w = 0 <;>
      simp [pgl25Inversion, ProjectivePGL.inversion_some, hy0, hz0, hw0, cr] <;>
      (try rw [inv_sub_neg_add]) <;> subst_vars <;> simp_all [sub_eq_add_neg] <;>
      field_simp <;> ring
    all_goals rw [inv_sub_neg_add] <;> field_simp <;> ring
  case some.none.some.some =>
    by_cases hx0 : x = 0 <;> by_cases hz0 : z = 0 <;> by_cases hw0 : w = 0 <;>
      simp [pgl25Inversion, ProjectivePGL.inversion_some, hx0, hz0, hw0, cr] <;>
      (try rw [inv_sub_neg_add]) <;> subst_vars <;> simp_all [sub_eq_add_neg] <;>
      field_simp <;> ring
    all_goals rw [inv_sub_neg_add] <;> field_simp <;> ring
  case some.some.none.some =>
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> by_cases hw0 : w = 0 <;>
      simp [pgl25Inversion, ProjectivePGL.inversion_some, hx0, hy0, hw0, cr] <;>
      (try rw [inv_sub_neg_add]) <;> subst_vars <;> simp_all [sub_eq_add_neg] <;>
      field_simp <;> ring
    all_goals rw [inv_sub_neg_add] <;> field_simp <;> ring
  case some.some.some.none =>
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> by_cases hz0 : z = 0 <;>
      simp [pgl25Inversion, ProjectivePGL.inversion_some, hx0, hy0, hz0, cr] <;>
      (try rw [inv_sub_neg_add]) <;> subst_vars <;> simp_all [sub_eq_add_neg] <;>
      field_simp <;> ring
    all_goals rw [inv_sub_neg_add] <;> field_simp <;> ring
  case some.some.some.some =>
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;>
      by_cases hz0 : z = 0 <;> by_cases hw0 : w = 0 <;>
      simp [pgl25Inversion, ProjectivePGL.inversion_some, hx0, hy0, hz0, hw0, cr] <;>
      subst_vars <;> simp_all [sub_eq_add_neg] <;> field_simp <;> ring
    all_goals rw [inv_sub_neg_add] <;> field_simp <;> ring

private def unrelabel (g : Equiv.Perm (Fin 6)) : Equiv.Perm (Option F5) :=
  pgl25LineEquivFin6.trans (g.trans pgl25LineEquivFin6.symm)

private def crossRatioPreservers : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {g | ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    cr (unrelabel g x) (unrelabel g y) (unrelabel g z) (unrelabel g w) = cr x y z w}
  one_mem' := by simp [unrelabel]
  mul_mem' := by
    intro a b ha hb x y z w hxy hxz hxw hyz hyw hzw
    rw [show unrelabel (a * b) = unrelabel a * unrelabel b by
      ext q; simp [unrelabel]]
    simp only [Equiv.Perm.mul_apply]
    rw [ha _ _ _ _ ((unrelabel b).injective.ne hxy) ((unrelabel b).injective.ne hxz)
      ((unrelabel b).injective.ne hxw) ((unrelabel b).injective.ne hyz)
      ((unrelabel b).injective.ne hyw) ((unrelabel b).injective.ne hzw)]
    exact hb _ _ _ _ hxy hxz hxw hyz hyw hzw
  inv_mem' := by
    intro a ha x y z w hxy hxz hxw hyz hyw hzw
    have h := ha (unrelabel a⁻¹ x) (unrelabel a⁻¹ y) (unrelabel a⁻¹ z) (unrelabel a⁻¹ w)
      ((unrelabel a⁻¹).injective.ne hxy) ((unrelabel a⁻¹).injective.ne hxz)
      ((unrelabel a⁻¹).injective.ne hxw) ((unrelabel a⁻¹).injective.ne hyz)
      ((unrelabel a⁻¹).injective.ne hyw) ((unrelabel a⁻¹).injective.ne hzw)
    simpa [unrelabel] using h.symm

private theorem PGL25Natural_le_crossRatioPreservers : PGL25Natural ≤ crossRatioPreservers := by
  rw [PGL25Natural_eq_fractionalLinearClosure]
  apply (Subgroup.closure_le _).2
  intro g hg
  change g ∈ ProjectivePGL.generators pgl25LineEquivFin6 at hg
  rcases hg with (⟨a, rfl⟩ | ⟨u, rfl⟩) | rfl
  · intro x y z w _ _ _ _ _ _
    simpa [pgl25Relabel, ProjectivePGL.relabel, unrelabel] using cr_translation a x y z w
  · intro x y z w _ _ _ _ _ _
    simpa [pgl25Relabel, ProjectivePGL.relabel, unrelabel] using cr_dilation u x y z w
  · intro x y z w hxy hxz hxw hyz hyw hzw
    simpa [pgl25Relabel, ProjectivePGL.relabel, unrelabel] using
      cr_inversion x y z w hxy hxz hxw hyz hyw hzw

private noncomputable def swapOneTwo : Equiv.Perm (Fin 6) :=
  pgl25Relabel (Equiv.swap (some (1 : F5)) (some (2 : F5)))

/-- The natural degree-six PGL(2,5) action is a proper subgroup. -/
theorem PGL25Natural_ne_top : PGL25Natural ≠ (⊤ : Subgroup (Equiv.Perm (Fin 6))) := by
  intro htop
  have hm : swapOneTwo ∈ PGL25Natural := by rw [htop]; trivial
  have h02 : (0 : F5) ≠ 2 := by
    intro h
    have hv := congrArg ZMod.val h
    norm_num [ZMod.val_zero, ZMod.val_ofNat] at hv
  have h12 : (1 : F5) ≠ 2 := by
    intro h
    have hv := congrArg ZMod.val h
    norm_num [ZMod.val_one, ZMod.val_ofNat] at hv
  have hp := PGL25Natural_le_crossRatioPreservers hm none (some 0) (some 1) (some 2)
    (by simp) (by simp) (by simp) (by simp)
    (fun h => h02 (Option.some.inj h))
    (fun h => h12 (Option.some.inj h))
  simp [swapOneTwo, unrelabel, pgl25Relabel, ProjectivePGL.relabel,
    Equiv.swap_apply_def, cr, h02] at hp
  have hmul := congrArg (fun q : F5 => (2 : F5) * q) hp
  change (2 : F5) * 2⁻¹ = 2 * 2 at hmul
  rw [mul_inv_cancel₀ (Ne.symm h02)] at hmul
  have hv := congrArg ZMod.val hmul
  norm_num [ZMod.val_one, ZMod.val_ofNat] at hv

end
end BooleanFixedPointSymmetry.DanusTransitive
