import PermGroupBoolean.Q2nono.DanusIntransitive.ChainLength

/-!
# Genuine moved-profile abundance

An explicit family of Boolean rows gives two nonboundary profiles for every
unit of point-orbit excess.  No ambient, potentially unrealizable profile is
counted.
-/

open PermGroupBoolean

namespace BooleanQ2.DanusIntransitive

open BoolSeq

variable {n : Nat}

/-- A fixed representative of an actual point orbit. -/
noncomputable def pointOrbitRepresentative
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) : Fin n :=
  Classical.choose (Quotient.exists_rep c)

@[simp] theorem pointOrbitRepresentative_class
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) :
    Quotient.mk (pointOrbitSetoid G) (pointOrbitRepresentative G c) = c :=
  Classical.choose_spec (Quotient.exists_rep c)

/-- The orbit finset at a representative has the abstract actual-orbit size. -/
theorem pointOrbitFinset_representative_card
    (G : Subgroup (Equiv.Perm (Fin n))) (c : PointOrbitClass G) :
    (pointOrbitFinset G (pointOrbitRepresentative G c)).card =
      actualPointOrbitSize G c := by
  classical
  let e : actualPointOrbit G c ≃
      {i : Fin n // i ∈ pointOrbitFinset G (pointOrbitRepresentative G c)} :=
    { toFun := fun i => ⟨i.1, by
        simp only [pointOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Quotient.exact
          ((pointOrbitRepresentative_class G c).trans i.property.symm)⟩
      invFun := fun i => ⟨i, by
        have hi : SamePointOrbit G (pointOrbitRepresentative G c) i.1 :=
          (Finset.mem_filter.mp i.property).2
        exact (@Quotient.sound _ (pointOrbitSetoid G) i.1
          (pointOrbitRepresentative G c) (SamePointOrbit.symm G hi)).trans
          (pointOrbitRepresentative_class G c)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [actualPointOrbitSize]
  calc
    (pointOrbitFinset G (pointOrbitRepresentative G c)).card =
        Fintype.card {i : Fin n // i ∈ pointOrbitFinset G
          (pointOrbitRepresentative G c)} := (Fintype.card_coe _).symm
    _ = Fintype.card (actualPointOrbit G c) := Fintype.card_congr e.symm

/-- Indices for the explicit moved seeds: an orbit, an interior count, and a
zero/full choice on all the other orbits. -/
def MovedSeedIndex (G : Subgroup (Equiv.Perm (Fin n))) :=
  Σ c : PointOrbitClass G, Fin (actualPointOrbitSize G c - 1) × Bool

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (MovedSeedIndex G) := by
  classical
  unfold MovedSeedIndex
  infer_instance

private theorem movedSeed_count_lt_size
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G) :
    z.2.1.val + 1 < actualPointOrbitSize G z.1 := by
  have hz := z.2.1.isLt
  have hpos := Fintype.card_pos_iff.mpr (actualPointOrbit_nonempty G z.1)
  omega

/-- The selected initial segment inside one actual orbit. -/
noncomputable def movedSeedFinset
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G) : Finset (Fin n) :=
  let e := Fintype.equivFin (actualPointOrbit G z.1)
  let f : Fin (z.2.1.val + 1) ↪ Fin n :=
    ⟨fun k => (e.symm ⟨k.val, lt_trans k.isLt (movedSeed_count_lt_size G z)⟩).1,
      fun a b h => by
        have hh : (⟨a.val, lt_trans a.isLt (movedSeed_count_lt_size G z)⟩ :
            Fin (actualPointOrbitSize G z.1)) =
            ⟨b.val, lt_trans b.isLt (movedSeed_count_lt_size G z)⟩ :=
          e.symm.injective (Subtype.ext h)
        have hv : a.val = b.val := congrArg
          (fun q : Fin (actualPointOrbitSize G z.1) => q.val) hh
        exact Fin.ext hv⟩
  Finset.univ.map f

/-- A genuine Boolean row: it has an interior number of true entries on one
orbit and is uniformly zero or uniformly one on every other orbit. -/
noncomputable def movedSeedRow
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G) : BoolSeq n :=
  by
    classical
    exact fun i => if SamePointOrbit G (pointOrbitRepresentative G z.1) i then
      decide (i ∈ movedSeedFinset G z) else z.2.2

/-- At its distinguished orbit, a moved seed has exactly the prescribed
strictly interior count. -/
theorem movedSeedRow_profile_at_self
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G) :
    (pointOrbitIntersectionProfile G (movedSeedRow G z)
      (pointOrbitRepresentative G z.1)).val = z.2.1.val + 1 := by
  classical
  change (Finset.univ.filter (fun j =>
    SamePointOrbit G (pointOrbitRepresentative G z.1) j ∧
      movedSeedRow G z j = true)).card = z.2.1.val + 1
  have htake : (movedSeedFinset G z).card = z.2.1.val + 1 := by
    simp [movedSeedFinset]
  rw [← htake]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hjO, hj⟩
    simp only [movedSeedRow, if_pos hjO, decide_eq_true_eq] at hj
    exact hj
  · intro hj
    have hjO : SamePointOrbit G (pointOrbitRepresentative G z.1) j := by
      simp only [movedSeedFinset, Finset.mem_map] at hj
      obtain ⟨k, _hk, rfl⟩ := hj
      exact Quotient.exact
        ((pointOrbitRepresentative_class G z.1).trans
          ((Fintype.equivFin (actualPointOrbit G z.1)).symm
            ⟨k.val, lt_trans k.isLt (movedSeed_count_lt_size G z)⟩).property.symm)
    exact ⟨hjO, by simp [movedSeedRow, hjO, hj]⟩

/-- On every other actual orbit a moved seed is uniformly zero or one. -/
theorem movedSeedRow_profile_at_other
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G)
    (d : PointOrbitClass G) (hd : d ≠ z.1) :
    (pointOrbitIntersectionProfile G (movedSeedRow G z)
      (pointOrbitRepresentative G d)).val =
        if z.2.2 then actualPointOrbitSize G d else 0 := by
  classical
  have hnot : ¬ SamePointOrbit G (pointOrbitRepresentative G z.1)
      (pointOrbitRepresentative G d) := by
    intro h
    apply hd
    rw [← pointOrbitRepresentative_class G d,
      ← pointOrbitRepresentative_class G z.1]
    exact Quotient.sound h.symm
  change (Finset.univ.filter (fun j =>
    SamePointOrbit G (pointOrbitRepresentative G d) j ∧
      movedSeedRow G z j = true)).card = _
  cases hb : z.2.2 with
  | true =>
    simp only [hb, Bool.true_eq, if_true]
    have heq : Finset.univ.filter (fun j =>
        SamePointOrbit G (pointOrbitRepresentative G d) j ∧
          movedSeedRow G z j = true) =
        pointOrbitFinset G (pointOrbitRepresentative G d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pointOrbitFinset]
      constructor
      · exact And.left
      · intro hdj
        have hnotj : ¬ SamePointOrbit G (pointOrbitRepresentative G z.1) j := by
          intro hzj
          apply hnot
          exact SamePointOrbit.trans G hzj
            (SamePointOrbit.symm G hdj)
        exact ⟨hdj, by simp [movedSeedRow, hnotj, hb]⟩
    rw [heq, pointOrbitFinset_representative_card]
  | false =>
    simp [hb]
    intro j hdj
    have hnotj : ¬ SamePointOrbit G (pointOrbitRepresentative G z.1) j := by
      intro hzj
      apply hnot
      exact SamePointOrbit.trans G hzj
        (SamePointOrbit.symm G hdj)
    simp [movedSeedRow, hnotj, hb]

/-- Intransitivity gives another actual orbit besides any specified one. -/
theorem exists_other_pointOrbitClass
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ActionIntransitive G)
    (c : PointOrbitClass G) : ∃ d : PointOrbitClass G, d ≠ c := by
  by_contra h
  push_neg at h
  apply hG
  constructor
  intro i j
  have hij : Quotient.mk (pointOrbitSetoid G) i =
      Quotient.mk (pointOrbitSetoid G) j := (h _).trans (h _).symm
  exact Quotient.eq.mp hij

/-- Every explicit seed profile is genuinely moved. -/
noncomputable def movedProfileOfSeed
    (G : Subgroup (Equiv.Perm (Fin n))) (z : MovedSeedIndex G) : MovedProfile G :=
  movedProfileOfNonboundary G (movedSeedRow G z)
    (pointOrbitRepresentative G z.1)
    (by rw [movedSeedRow_profile_at_self]; omega)
    (by rw [movedSeedRow_profile_at_self,
      pointOrbitFinset_representative_card]
        exact movedSeed_count_lt_size G z)

/-- Distinct seed indices have distinct actual moved profiles. -/
theorem movedProfileOfSeed_injective
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ActionIntransitive G) :
    Function.Injective (movedProfileOfSeed G) := by
  intro z w hzw
  have hp : pointOrbitIntersectionProfile G (movedSeedRow G z) =
      pointOrbitIntersectionProfile G (movedSeedRow G w) := by
    exact congrArg (fun p : MovedProfile G => p.1.1) hzw
  have hc : z.1 = w.1 := by
    by_contra hc
    have hz := congrArg Fin.val (congrFun hp (pointOrbitRepresentative G z.1))
    rw [movedSeedRow_profile_at_self,
      movedSeedRow_profile_at_other G w z.1 hc] at hz
    have hzlt := movedSeed_count_lt_size G z
    cases hw : w.2.2 <;> simp [hw] at hz <;> omega
  rcases z with ⟨c, z⟩
  rcases w with ⟨d, w⟩
  simp only at hc
  subst d
  have hk : z.1 = w.1 := by
    apply Fin.ext
    have hz := congrArg Fin.val (congrFun hp (pointOrbitRepresentative G c))
    have hz1 : (pointOrbitIntersectionProfile G (movedSeedRow G ⟨c, z⟩)
        (pointOrbitRepresentative G c)).val = z.1.val + 1 :=
      movedSeedRow_profile_at_self G (⟨c, z⟩ : MovedSeedIndex G)
    have hw1 : (pointOrbitIntersectionProfile G (movedSeedRow G ⟨c, w⟩)
        (pointOrbitRepresentative G c)).val = w.1.val + 1 :=
      movedSeedRow_profile_at_self G (⟨c, w⟩ : MovedSeedIndex G)
    rw [hz1, hw1] at hz
    omega
  have hb : z.2 = w.2 := by
    obtain ⟨d, hd⟩ := exists_other_pointOrbitClass G hG c
    have hz := congrArg Fin.val (congrFun hp (pointOrbitRepresentative G d))
    rw [movedSeedRow_profile_at_other G ⟨c, z⟩ d hd,
      movedSeedRow_profile_at_other G ⟨c, w⟩ d hd] at hz
    have hdpos : 0 < actualPointOrbitSize G d :=
      Fintype.card_pos_iff.mpr (actualPointOrbit_nonempty G d)
    cases hzbool : z.2 <;> cases hwbool : w.2 <;>
      simp [hzbool, hwbool] at hz ⊢ <;> omega
  exact congrArg (Sigma.mk c) (Prod.ext hk hb)

/-- Exact cardinality of the explicit genuine moved-seed family. -/
theorem card_movedSeedIndex
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype.card (MovedSeedIndex G) = 2 * orbitExcess G := by
  classical
  unfold orbitExcess
  change (Finset.univ.sigma (fun c : PointOrbitClass G =>
    (Finset.univ : Finset (Fin (actualPointOrbitSize G c - 1) × Bool)))).card = _
  change ((Finset.univ : Finset (PointOrbitClass G)).1.sigma (fun c =>
    (Finset.univ : Finset (Fin (actualPointOrbitSize G c - 1) × Bool)).1)).card = _
  rw [Multiset.card_sigma]
  have hcard : ∀ c : PointOrbitClass G,
      (Finset.univ : Finset (Fin (actualPointOrbitSize G c - 1) × Bool)).1.card =
        (actualPointOrbitSize G c - 1) * 2 := by
    intro c
    change Fintype.card (Fin (actualPointOrbitSize G c - 1) × Bool) = _
    simp
  simp_rw [hcard]
  let a : PointOrbitClass G → Nat := fun c => actualPointOrbitSize G c - 1
  change Finset.univ.sum (fun c => a c * 2) = 2 * Finset.univ.sum a
  generalize hs : (Finset.univ : Finset (PointOrbitClass G)) = s
  clear hs
  induction s using Finset.induction with
  | empty => simp
  | @insert c s hc ih => simp [hc, ih, Nat.mul_add, Nat.add_mul]; omega

/-- There are at least `2 * orbitExcess` genuine realizable moved profiles. -/
theorem two_mul_orbitExcess_le_card_movedProfile
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ActionIntransitive G) :
    2 * orbitExcess G ≤ Fintype.card (MovedProfile G) := by
  rw [← card_movedSeedIndex G]
  exact Fintype.card_le_of_injective (movedProfileOfSeed G)
    (movedProfileOfSeed_injective G hG)

/-- Any selected family bounded by the concrete orbit-chain budget omits a
genuine moved profile. -/
theorem exists_movedProfile_not_selected_of_card_le_orbitChainBudget
    {G : Subgroup (Equiv.Perm (Fin n))}
    (hNontrivial : G ≠ ⊥) (hIntransitive : ActionIntransitive G)
    {Label : Type} [DecidableEq Label]
    (selected : Finset Label) (profileOf : Label → MovedProfile G)
    (hcard : selected.card ≤ orbitChainBudget G) :
    ∃ p : MovedProfile G, p ∉ selected.image profileOf := by
  apply exists_movedProfile_not_selected_of_card_lt selected profileOf
  exact hcard.trans_lt ((orbitChainBudget_lt_two_mul_orbitExcess G hNontrivial).trans_le
    (two_mul_orbitExcess_le_card_movedProfile G hIntransitive))

end BooleanQ2.DanusIntransitive
