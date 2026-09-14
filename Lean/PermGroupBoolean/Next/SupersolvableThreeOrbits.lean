import PermGroupBoolean.Next.SupersolvableThreeBasics

namespace SupersolvableThreeColors

universe u

def NormalOrbitRel {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K) :
    Setoid X := MulAction.orbitRel N X

abbrev NormalOrbits {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K) :=
  Quotient (NormalOrbitRel K N)

def orbitMk {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K)
    (x : X) : NormalOrbits K N := Quotient.mk _ x

theorem orbit_eq_iff {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K)
    (x y : X) : orbitMk K N x = orbitMk K N y ↔ ∃ n : N, n.val.val y = x := by
  rw [orbitMk, orbitMk, Quotient.eq]
  rfl

@[simp]
theorem orbitMk_out {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K)
    (q : NormalOrbits K N) : orbitMk K N q.out = q := Quotient.out_eq q

@[simp]
theorem orbitMk_action {X : Type u} (K : Subgroup (Equiv.Perm X)) (N : Subgroup K)
    (n : N) (x : X) : orbitMk K N (n.val.val x) = orbitMk K N x :=
  (orbit_eq_iff K N _ _).2 ⟨n, rfl⟩

theorem normalOrbitRel_map {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (s : K) (x y : X)
    (h : NormalOrbitRel K N x y) : NormalOrbitRel K N (s.val x) (s.val y) := by
  obtain ⟨n, hn⟩ := (orbit_eq_iff K N x y).1 (Quotient.sound h)
  apply Quotient.exact
  apply (orbit_eq_iff K N _ _).2
  refine ⟨MulAut.conjNormal s n, ?_⟩
  have hv := congrArg (fun a : K => a.val (s.val y)) (MulAut.conjNormal_apply s n)
  simp [hn] at hv ⊢

def normalOrbitHom {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] : K →* Equiv.Perm (NormalOrbits K N) where
  toFun s :=
    { toFun := Quotient.map' s.val (normalOrbitRel_map K N s)
      invFun := Quotient.map' s⁻¹.val (normalOrbitRel_map K N s⁻¹)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h x => exact congrArg (orbitMk K N) (s.val.symm_apply_apply x)
      right_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h x => exact congrArg (orbitMk K N) (s.val.apply_symm_apply x) }
  map_one' := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  map_mul' := by
    intro s t
    ext q
    induction q using Quotient.inductionOn with
    | h x => rfl

@[simp]
theorem normalOrbitHom_mk {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (s : K) (x : X) :
    normalOrbitHom K N s (orbitMk K N x) = orbitMk K N (s.val x) := rfl

theorem normalOrbits_card_lt {X : Type u} [Fintype X] [Nonempty X]
    (K : Subgroup (Equiv.Perm X)) (N : Subgroup K) (z : N)
    (hz : ∀ x, z.val.val x ≠ x) [Fintype (NormalOrbits K N)] :
    Fintype.card (NormalOrbits K N) < Fintype.card X := by
  apply Fintype.card_lt_of_surjective_not_injective (orbitMk K N)
  · exact Quotient.mk_surjective
  · intro hi
    let x : X := Classical.choice inferInstance
    exact hz x (hi (orbitMk_action K N z x))

def deletedHom {Y : Type u} (Q : Subgroup (Equiv.Perm Y)) (q₀ : Y) :
    MulAction.stabilizer Q q₀ →* Equiv.Perm {q : Y // q ≠ q₀} where
  toFun s :=
    { toFun := fun q => ⟨s.val.val q, by
        intro h
        apply q.property
        apply s.val.val.injective
        exact h.trans s.property.symm⟩
      invFun := fun q => ⟨s⁻¹.val.val q, by
        intro h
        apply q.property
        apply s⁻¹.val.val.injective
        exact h.trans s⁻¹.property.symm⟩
      left_inv := by intro q; apply Subtype.ext; exact s.val.val.symm_apply_apply q
      right_inv := by intro q; apply Subtype.ext; exact s.val.val.apply_symm_apply q }
  map_one' := by ext q; rfl
  map_mul' := by intros; rfl

theorem commute_of_two_marks {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N]
    (z : N) (s : K) (r : X) (hr : s.val r = r)
    (hzr : s.val (z.val.val r) = z.val.val r) : Commute s.val z.val.val := by
  have he : MulAut.conjNormal s z = z := by
    apply normal_cyclic_eval_injective K ht N r
    have hinv : s.val.symm r = r := by
      calc
        s.val.symm r = s.val.symm (s.val r) := congrArg s.val.symm hr.symm
        _ = r := s.val.symm_apply_apply r
    have hv := congrArg (fun a : K => a.val r) (MulAut.conjNormal_apply s z)
    simp [hinv, hzr] at hv ⊢
  have hv := congrArg (fun a : N => a.val.val) he
  have hc := congrArg (fun a : K => a.val) (MulAut.conjNormal_apply s z)
  rw [hc] at hv
  exact (mul_inv_eq_iff_eq_mul.mp hv : s.val * z.val.val = z.val.val * s.val)

theorem commute_of_only_two {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (z : N) (hz : z ≠ 1)
    (htwo : ∀ n : N, n = 1 ∨ n = z) (s : K) : Commute s.val z.val.val := by
  have he : MulAut.conjNormal s z = z := by
    rcases htwo (MulAut.conjNormal s z) with h | h
    · exact False.elim (hz ((MulAut.conjNormal s).injective (h.trans (map_one _).symm)))
    · exact h
  have hv := congrArg (fun a : N => a.val.val) he
  have hc := congrArg (fun a : K => a.val) (MulAut.conjNormal_apply s z)
  rw [hc] at hv
  exact (mul_inv_eq_iff_eq_mul.mp hv : s.val * z.val.val = z.val.val * s.val)

theorem commute_zpow_apply {X : Type u} {s z : Equiv.Perm X}
    (h : Commute s z) (n : ℤ) (x : X) :
    s ((z ^ n) x) = (z ^ n) (s x) :=
  congrArg (fun t : Equiv.Perm X => t x) (h.zpow_right n).eq

theorem eq_one_of_fixed_roots {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (hz : Function.Surjective (fun j : ℤ => z ^ j))
    (s : K) (hc : Commute s.val z.val.val)
    (hr : ∀ q : NormalOrbits K N, s.val q.out = q.out) : s = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let q := orbitMk K N x
  obtain ⟨n, hn⟩ := (orbit_eq_iff K N x q.out).1 (orbitMk_out K N q).symm
  obtain ⟨j, rfl⟩ := hz n
  have hn' : (z.val.val ^ j) q.out = x := by simpa using hn
  change s.val x = x
  rw [← hn', commute_zpow_apply hc, hr]

end SupersolvableThreeColors
