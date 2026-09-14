import PermGroupBoolean.Next.NilpotentThreeBasics

namespace NilpotentThreeColors

def CycleRel {X : Type} (z : Equiv.Perm X) : Setoid X :=
  MulAction.orbitRel (Subgroup.zpowers z) X

abbrev CycleQuotient {X : Type} (z : Equiv.Perm X) := Quotient (CycleRel z)

def cycleMk {X : Type} (z : Equiv.Perm X) (x : X) : CycleQuotient z :=
  Quotient.mk (CycleRel z) x

theorem cycle_eq_iff {X : Type} (z : Equiv.Perm X) (x y : X) :
    cycleMk z x = cycleMk z y ↔ ∃ n : ℤ, (z ^ n) y = x := by
  rw [cycleMk, cycleMk, Quotient.eq]
  change x ∈ MulAction.orbit (Subgroup.zpowers z) y ↔ _
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨z ^ n, Subgroup.zpow_mem_zpowers z n⟩, h⟩

theorem cycleMk_zpow {X : Type} (z : Equiv.Perm X) (n : ℤ) (x : X) :
    cycleMk z ((z ^ n) x) = cycleMk z x :=
  (cycle_eq_iff z _ _).2 ⟨n, rfl⟩

theorem commute_zpow_apply {X : Type} {s z : Equiv.Perm X}
    (h : Commute s z) (n : ℤ) (x : X) :
    s ((z ^ n) x) = (z ^ n) (s x) :=
  congrArg (fun t : Equiv.Perm X => t x) (h.zpow_right n).eq

theorem cycleRel_map {X : Type} (z s : Equiv.Perm X) (hs : Commute s z)
    (x y : X) (h : CycleRel z x y) : CycleRel z (s x) (s y) := by
  have he : cycleMk z x = cycleMk z y := Quotient.sound h
  obtain ⟨n, rfl⟩ := (cycle_eq_iff z x y).1 he
  apply Quotient.exact
  exact (cycle_eq_iff z _ _).2 ⟨n, (commute_zpow_apply hs n y).symm⟩

def cycleHom {X : Type} (K : Subgroup (Equiv.Perm X)) (z : Equiv.Perm X)
    (hz : ∀ s : K, Commute s.val z) : K →* Equiv.Perm (CycleQuotient z) where
  toFun s :=
    { toFun := Quotient.map' s.val (cycleRel_map z s.val (hz s))
      invFun := Quotient.map' s⁻¹.val (cycleRel_map z s⁻¹.val (hz s⁻¹))
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h x => exact congrArg (cycleMk z) (s.val.symm_apply_apply x)
      right_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h x => exact congrArg (cycleMk z) (s.val.apply_symm_apply x) }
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
theorem cycleHom_mk {X : Type} (K : Subgroup (Equiv.Perm X)) (z : Equiv.Perm X)
    (hz : ∀ s : K, Commute s.val z) (s : K) (x : X) :
    cycleHom K z hz s (cycleMk z x) = cycleMk z (s.val x) := rfl

theorem cycle_card_lt {X : Type} [Fintype X] [Nonempty X]
    (z : Equiv.Perm X) (hz : ∀ x, z x ≠ x) [Fintype (CycleQuotient z)] :
    Fintype.card (CycleQuotient z) < Fintype.card X := by
  apply Fintype.card_lt_of_surjective_not_injective (cycleMk z)
  · exact Quotient.mk_surjective
  · intro hi
    let x : X := Classical.choice inferInstance
    apply hz x
    apply hi
    simpa using cycleMk_zpow z 1 x

theorem central_commutes {X : Type} (K : Subgroup (Equiv.Perm X))
    (z : K) (hz : z ∈ Subgroup.center K) (s : K) : Commute s.val z.val :=
  congrArg Subtype.val ((Subgroup.mem_center_iff.mp hz) s)

theorem central_moves {X : Type} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (z : K) (hz : z ∈ Subgroup.center K) (hne : z ≠ 1) :
    ∀ x, z.val x ≠ x := by
  intro x hx
  apply hne
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨s, rfl⟩ := ht x y
  change z.val (s.val x) = s.val x
  rw [← show s.val (z.val x) = z.val (s.val x) from
    congrArg (fun t : Equiv.Perm X => t x) (central_commutes K z hz s).eq]
  rw [hx]

end NilpotentThreeColors
