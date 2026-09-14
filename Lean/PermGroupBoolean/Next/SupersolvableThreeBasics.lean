import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

namespace SupersolvableThreeColors

universe u

def Rigid {X : Type u} (K : Subgroup (Equiv.Perm X)) : Prop :=
  ∃ c : X → Fin 3, ∀ s : K, (∀ x, c (s.val x) = c x) → s = 1

theorem rigid_subsingleton {X : Type u} (K : Subgroup (Equiv.Perm X))
    [Subsingleton K] : Rigid K :=
  ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩

def restrictHom {X : Type u} (K : Subgroup (Equiv.Perm X))
    (p : X → Prop) (hp : ∀ (s : K) x, p (s.val x) ↔ p x) :
    K →* Equiv.Perm {x // p x} where
  toFun s :=
    { toFun := fun x => ⟨s.val x, (hp s x).2 x.property⟩
      invFun := fun x => ⟨s⁻¹.val x, (hp s⁻¹ x).2 x.property⟩
      left_inv := by intro x; apply Subtype.ext; exact s.val.symm_apply_apply x
      right_inv := by intro x; apply Subtype.ext; exact s.val.apply_symm_apply x }
  map_one' := by ext x; rfl
  map_mul' := by intros; rfl

theorem rigid_of_split {X : Type u} (K : Subgroup (Equiv.Perm X))
    (p : X → Prop) (hp : ∀ (s : K) x, p (s.val x) ↔ p x)
    (hc : Rigid (restrictHom K p hp).range)
    (hd : Rigid (restrictHom K (fun x => ¬p x)
      (fun s x => not_congr (hp s x))).range) : Rigid K := by
  classical
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  let f := restrictHom K p hp
  let g := restrictHom K (fun x => ¬p x) (fun s x => not_congr (hp s x))
  let e : X → Fin 3 := fun x =>
    if hx : p x then c ⟨x, hx⟩ else d ⟨x, hx⟩
  refine ⟨e, ?_⟩
  intro s h
  have hcp : ∀ x, c ((f s) x) = c x := by
    intro x
    simpa only [e, dif_pos x.property, dif_pos ((hp s x.val).2 x.property)]
      using h x.val
  have hdp : ∀ x, d ((g s) x) = d x := by
    intro x
    simpa only [e, dif_neg x.property,
      dif_neg ((not_congr (hp s x.val)).2 x.property)] using h x.val
  have hcs := hc (f.rangeRestrict s) hcp
  have hds := hd (g.rangeRestrict s) hdp
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : p x
  · exact congrArg (fun t : f.range => (t.val ⟨x, hx⟩).val) hcs
  · exact congrArg (fun t : g.range => (t.val ⟨x, hx⟩).val) hds

theorem cyclic_subgroup_characteristic {A : Type u} [Group A] [IsCyclic A]
    (H : Subgroup A) : H.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  obtain ⟨z, hz⟩ := exists_zpow_surjective A
  obtain ⟨j, rfl⟩ := hz x
  obtain ⟨k, hk⟩ := hz (e z)
  change e (z ^ j) ∈ H
  rw [map_zpow, ← hk, ← zpow_mul, mul_comm k j, zpow_mul]
  exact H.zpow_mem hx k

theorem normal_cyclic_semiregular {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N]
    (n : N) (x : X) (hn : n.val.val x = x) : n = 1 := by
  have hc := cyclic_subgroup_characteristic (MulAction.stabilizer N x)
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨s, rfl⟩ := ht x y
  have hmem : n ∈ MulAction.stabilizer N x := hn
  have he := (Subgroup.characteristic_iff_le_comap.mp hc
    (MulAut.conjNormal s⁻¹)) hmem
  change (MulAut.conjNormal s⁻¹ n).val.val x = x at he
  have hv := MulAut.conjNormal_apply s⁻¹ n
  have hv' := congrArg (fun a : K => a.val x) hv
  simp only [inv_inv] at hv'
  rw [hv'] at he
  have he' := congrArg s.val he
  simpa using he'

theorem normal_cyclic_eval_injective {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N] (x : X) :
    Function.Injective (fun n : N => n.val.val x) := by
  intro n m h
  change n.val.val x = m.val.val x at h
  have he : (m⁻¹ * n).val.val x = x := by
    change m.val.val.symm (n.val.val x) = x
    rw [h, m.val.val.symm_apply_apply]
  exact inv_mul_eq_one.mp (normal_cyclic_semiregular K ht N (m⁻¹ * n) x he) |>.symm

end SupersolvableThreeColors
