import PermGroupBoolean.Q2nono.DanusIntransitive.RealizableProfiles

/-!
# Actual cumulative point-orbit anchors

The rows below are constructed from the finite quotient of the coordinate set by
`SamePointOrbit`; they are not supplied as a record field.  The combined map
writes the cumulative chain into the map before inserting one moved row orbit.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusIntransitive
open BoolSeq

variable {n : Nat}

/-- The actual quotient of coordinates by the `G`-point-orbit relation. -/
def pointOrbitSetoid (G : Subgroup (Equiv.Perm (Fin n))) : Setoid (Fin n) where
  r := SamePointOrbit G
  iseqv := ⟨SamePointOrbit.refl G, SamePointOrbit.symm G, SamePointOrbit.trans G⟩

abbrev PointOrbitClass (G : Subgroup (Equiv.Perm (Fin n))) :=
  Quotient (pointOrbitSetoid G)

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    Fintype (PointOrbitClass G) := Fintype.ofFinite _

noncomputable instance (G : Subgroup (Equiv.Perm (Fin n))) :
    DecidableEq (PointOrbitClass G) := Classical.decEq _

/-- A fixed enumeration of the actual point orbits. -/
noncomputable def pointOrbitEnumeration (G : Subgroup (Equiv.Perm (Fin n))) :
    PointOrbitClass G ≃ Fin (Fintype.card (PointOrbitClass G)) :=
  Fintype.equivFin _

/-- `C k` is the union of the first `k` actual point orbits. -/
noncomputable def cumulativeAnchor (G : Subgroup (Equiv.Perm (Fin n)))
    (k : Fin (Fintype.card (PointOrbitClass G) + 1)) : BoolSeq n :=
  fun i => decide ((pointOrbitEnumeration G
    (Quotient.mk (pointOrbitSetoid G) i)).val < k.val)

@[simp] theorem cumulativeAnchor_zero
    (G : Subgroup (Equiv.Perm (Fin n))) :
    cumulativeAnchor G 0 = fun _ => false := by
  funext i
  simp [cumulativeAnchor]

/-- Every cumulative anchor is fixed by the whole point-orbit Young subgroup. -/
theorem cumulativeAnchor_rightAct
    (G : Subgroup (Equiv.Perm (Fin n)))
    (k : Fin (Fintype.card (PointOrbitClass G) + 1))
    (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ pointOrbitYoung G) :
    (cumulativeAnchor G k).rightAct τ = cumulativeAnchor G k := by
  funext i
  have hclass : Quotient.mk (pointOrbitSetoid G) i =
      Quotient.mk (pointOrbitSetoid G) (τ i) := Quotient.sound (hτ i)
  simp only [BoolSeq.rightAct_apply, cumulativeAnchor]
  rw [← hclass]

/-- The enumeration really gives a strict chain: no two cumulative anchors
have the same row. -/
theorem cumulativeAnchor_injective
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Function.Injective (cumulativeAnchor G) := by
  intro k l hkl
  apply Fin.ext
  by_contra hne
  wlog hlt : k.val < l.val generalizing k l
  · have hlk : l.val < k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne)
    exact this hkl.symm (Ne.symm hne) hlk
  let c : PointOrbitClass G :=
    (pointOrbitEnumeration G).symm
      ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ l.isLt)⟩
  obtain ⟨i, hi⟩ := Quotient.exists_rep c
  have he : pointOrbitEnumeration G (Quotient.mk (pointOrbitSetoid G) i) =
      ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ l.isLt)⟩ := by
    rw [hi]
    simp [c]
  have hv := congrFun hkl i
  simp only [cumulativeAnchor, he] at hv
  have hknot : ¬ k.val < k.val := Nat.lt_irrefl _
  have hltrue : k.val < l.val := hlt
  simp [hknot, hltrue] at hv

/-- The one combined map: cumulative anchors have first priority, the selected
moved orbit has second priority, and the old exact FPF map is used elsewhere. -/
noncomputable def anchoredOrbitMap
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x =>
    if h : ∃ k : Fin (Fintype.card (PointOrbitClass G)),
        x = cumulativeAnchor G ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
      cumulativeAnchor G ⟨(Classical.choose h).val + 1,
        Nat.succ_lt_succ (Classical.choose h).isLt⟩
    else if x ∈ RightOrbit G seed then x else f x

@[simp] theorem anchoredOrbitMap_cumulativeAnchor
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n)
    (k : Fin (Fintype.card (PointOrbitClass G))) :
    anchoredOrbitMap G seed f (cumulativeAnchor G k.castSucc) =
      cumulativeAnchor G k.succ := by
  classical
  rw [anchoredOrbitMap]
  split
  next h =>
    have hs := Classical.choose_spec h
    have heq : Classical.choose h = k := by
      apply Fin.ext
      have ha := cumulativeAnchor_injective G hs.symm
      exact Fin.mk.inj ha
    apply congrArg (cumulativeAnchor G)
    apply Fin.ext
    simp [heq]
  next h => exact (h ⟨k, rfl⟩).elim

/-- Symmetry of the actual combined map fixes every cumulative anchor, by
induction from the empty row. -/
theorem symmetry_fixes_cumulativeAnchor
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) (τ : Equiv.Perm (Fin n))
    (hτ : τ ∈ Sym (anchoredOrbitMap G seed f)) :
    ∀ k : Fin (Fintype.card (PointOrbitClass G) + 1),
      (cumulativeAnchor G k).rightAct τ = cumulativeAnchor G k := by
  apply Fin.induction
  · rw [cumulativeAnchor_zero]
    funext i
    simp [BoolSeq.rightAct_apply]
  · intro k hk
    have he := hτ (cumulativeAnchor G k.castSucc)
    rw [hk, anchoredOrbitMap_cumulativeAnchor] at he
    simpa using he.symm

/-- The cumulative rows recover the point-orbit Young subgroup; this is the
anchor argument which bare orbit insertion was missing. -/
theorem young_of_fixes_cumulativeAnchors
    (G : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hfix : ∀ k : Fin (Fintype.card (PointOrbitClass G) + 1),
      (cumulativeAnchor G k).rightAct τ = cumulativeAnchor G k) :
    τ ∈ pointOrbitYoung G := by
  intro i
  let a := (pointOrbitEnumeration G
    (Quotient.mk (pointOrbitSetoid G) i)).val
  let b := (pointOrbitEnumeration G
    (Quotient.mk (pointOrbitSetoid G) (τ i))).val
  have ha : a < Fintype.card (PointOrbitClass G) :=
    (pointOrbitEnumeration G (Quotient.mk (pointOrbitSetoid G) i)).isLt
  have hb : b < Fintype.card (PointOrbitClass G) :=
    (pointOrbitEnumeration G (Quotient.mk (pointOrbitSetoid G) (τ i))).isLt
  have hba : b < a + 1 := by
    have h := congrFun (hfix ⟨a + 1, Nat.succ_lt_succ ha⟩) i
    simp only [BoolSeq.rightAct_apply, cumulativeAnchor] at h
    change decide (b < a + 1) = decide (a < a + 1) at h
    have hd : decide (b < a + 1) = true := h.trans (by simp)
    exact of_decide_eq_true hd
  have hab : a < b + 1 := by
    have h := congrFun (hfix ⟨b + 1, Nat.succ_lt_succ hb⟩) i
    simp only [BoolSeq.rightAct_apply, cumulativeAnchor] at h
    change decide (b < b + 1) = decide (a < b + 1) at h
    have hd : decide (a < b + 1) = true := (by simpa using h.symm)
    exact of_decide_eq_true hd
  have habeq : a = b :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp hab) (Nat.lt_succ_iff.mp hba)
  have hclass : Quotient.mk (pointOrbitSetoid G) i =
      Quotient.mk (pointOrbitSetoid G) (τ i) := by
    apply (pointOrbitEnumeration G).injective
    apply Fin.ext
    exact habeq
  exact Quotient.exact hclass

/-- Consequently every symmetry of the combined map lies in the actual
point-orbit Young subgroup. -/
theorem anchoredOrbitMap_symmetry_mem_young
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) (τ : Equiv.Perm (Fin n))
    (hτ : τ ∈ Sym (anchoredOrbitMap G seed f)) :
    τ ∈ pointOrbitYoung G :=
  young_of_fixes_cumulativeAnchors G τ
    (symmetry_fixes_cumulativeAnchor G seed f τ hτ)

/-- The anchored map remains `G`-equivariant: anchor rows and their
successors are fixed by the point-orbit Young subgroup, and the inserted right
orbit is `G`-stable. -/
theorem anchoredOrbitMap_isGMap
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) (hf : IsGMap G f) :
    IsGMap G (anchoredOrbitMap G seed f) := by
  classical
  intro τ hτ x
  let τG : G := ⟨τ, hτ⟩
  have hyoung : τ ∈ pointOrbitYoung G := subgroup_le_pointOrbitYoung G hτ
  let AnchorPred := fun y : BoolSeq n =>
    ∃ k : Fin (Fintype.card (PointOrbitClass G)),
      y = cumulativeAnchor G ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hanchor : AnchorPred (x.rightAct τ) ↔ AnchorPred x := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hc := cumulativeAnchor_rightAct G k.castSucc τ⁻¹
        ((pointOrbitYoung G).inv_mem hyoung)
      have hh := congrArg (fun y => y.rightAct τ⁻¹) hk
      calc
        x = (x.rightAct τ).rightAct τ⁻¹ := by
          rw [← rightAct_mul, mul_inv_cancel, rightAct_one_perm]
        _ = (cumulativeAnchor G k.castSucc).rightAct τ⁻¹ := hh
        _ = cumulativeAnchor G k.castSucc := hc
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      exact cumulativeAnchor_rightAct G k.castSucc τ hyoung
  by_cases ha : AnchorPred x
  · obtain ⟨k, hk⟩ := ha
    have hxfix := cumulativeAnchor_rightAct G k.castSucc τ hyoung
    subst x
    change anchoredOrbitMap G seed f
        ((cumulativeAnchor G k.castSucc).rightAct τ) =
      (anchoredOrbitMap G seed f (cumulativeAnchor G k.castSucc)).rightAct τ
    rw [hxfix, anchoredOrbitMap_cumulativeAnchor]
    exact (cumulativeAnchor_rightAct G k.succ τ hyoung).symm
  · have haτ : ¬ AnchorPred (x.rightAct τ) := fun h => ha (hanchor.mp h)
    change ¬ ∃ k : Fin (Fintype.card (PointOrbitClass G)),
      x = cumulativeAnchor G ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ at ha
    change ¬ ∃ k : Fin (Fintype.card (PointOrbitClass G)),
      x.rightAct τ = cumulativeAnchor G
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ at haτ
    have horbit := rightOrbit_rightAct_iff G seed x τG
    by_cases hx : x ∈ RightOrbit G seed
    · have hxτ := horbit.mpr hx
      have hleft : anchoredOrbitMap G seed f (x.rightAct τ) = x.rightAct τ := by
        rw [anchoredOrbitMap]
        split
        next h => exact (haτ h).elim
        next _ => rfl
      have hright : anchoredOrbitMap G seed f x = x := by
        rw [anchoredOrbitMap]
        split
        next h => exact (ha h).elim
        next _ => rfl
      rw [hleft, hright]
    · have hxτ : x.rightAct τ ∉ RightOrbit G seed := fun h => hx (horbit.mp h)
      simp only [anchoredOrbitMap, dif_neg haτ, dif_neg ha, if_neg hxτ, if_neg hx]
      exact hf τ hτ x

/-- A genuinely moved seed orbit is disjoint from every boundary anchor. -/
theorem cumulativeAnchor_not_mem_movedOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (seed : BoolSeq n)
    (κ : Equiv.Perm (Fin n)) (hκG : κ ∈ G)
    (hmove : seed.rightAct κ ≠ seed)
    (k : Fin (Fintype.card (PointOrbitClass G) + 1)) :
    cumulativeAnchor G k ∉ RightOrbit G seed := by
  intro horbit
  obtain ⟨τ, hτG, _hτne, hτmove⟩ :=
    rightOrbit_point_is_moved horbit hκG hmove
  have hyoung : τ ∈ pointOrbitYoung G := subgroup_le_pointOrbitYoung G hτG
  exact hτmove (cumulativeAnchor_rightAct G k τ hyoung)

/-- Anchor rows have no fixed points, while the inserted moved orbit consists
exactly of fixed points. -/
theorem anchoredOrbitMap_fixed_iff
    (G : Subgroup (Equiv.Perm (Fin n))) (seed x : BoolSeq n)
    (f : BoolSeq n → BoolSeq n) (hfpf : FixedPointFree f)
    (κ : Equiv.Perm (Fin n)) (hκG : κ ∈ G)
    (hmove : seed.rightAct κ ≠ seed) :
    anchoredOrbitMap G seed f x = x ↔ x ∈ RightOrbit G seed := by
  classical
  constructor
  · intro hfix
    rw [anchoredOrbitMap] at hfix
    split at hfix
    next hanchor =>
      have hs := Classical.choose_spec hanchor
      have hi := cumulativeAnchor_injective G (hfix.trans hs)
      have hv := Fin.mk.inj hi
      omega
    next hanchor =>
      split at hfix
      next horbit => exact horbit
      next hnot => exact (hfpf x hfix).elim
  · intro horbit
    have hnoanchor : ¬ ∃ k : Fin (Fintype.card (PointOrbitClass G)),
        x = cumulativeAnchor G k.castSucc := by
      rintro ⟨k, rfl⟩
      exact cumulativeAnchor_not_mem_movedOrbit G seed κ hκG hmove k.castSucc horbit
    rw [anchoredOrbitMap]
    split
    next hanchor => exact (hnoanchor hanchor).elim
    next _ => rfl

end BooleanQ2.DanusIntransitive
