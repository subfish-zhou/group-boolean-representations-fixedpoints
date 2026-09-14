import PermGroupBoolean.Q2fpf.ActiveLabelMeet

open PermGroupBoolean

namespace PermGroupBoolean.Q2fpf

variable {n : ℕ}

noncomputable section

noncomputable instance outsideStabFintype
    (G : Subgroup (Equiv.Perm (Fin n))) : Fintype (outsideStab G) :=
  Fintype.ofFinite _

def cutPrefix (G : Subgroup (Equiv.Perm (Fin n)))
    (xs : List (ActiveFPFLabel G)) : Nat → Subgroup (Equiv.Perm (Fin n))
  | 0 => outsideStab G
  | k + 1 => cutPrefix G xs k ⊓
      ((xs[k]?.map activeLabelStab).getD (outsideStab G))

theorem mem_cutPrefix_of_mem_take
    (G : Subgroup (Equiv.Perm (Fin n)))
    (xs : List (ActiveFPFLabel G)) {k : ℕ}
    {σ : Equiv.Perm (Fin n)} (hU : σ ∈ outsideStab G)
    (hall : ∀ α ∈ xs.take k, σ ∈ activeLabelStab α) :
    σ ∈ cutPrefix G xs k := by
  induction k with
  | zero => simpa [cutPrefix] using hU
  | succ k ih =>
      rw [cutPrefix]
      change σ ∈ cutPrefix G xs k ∧
        σ ∈ ((xs[k]?.map activeLabelStab).getD (outsideStab G))
      apply And.intro
      · apply ih
        intro α hα
        apply hall α
        rw [List.take_add_one]
        exact List.mem_append_left _ hα
      · cases h : xs[k]? with
        | none =>
            simp [h]
            exact hU
        | some α =>
            simp [h]
            exact hall α (by
              rw [List.take_add_one]
              simp [h])

structure KActExactCutChain
    (G : Subgroup (Equiv.Perm (Fin n))) where
  m : ℕ
  H : Fin (m + 1) → Subgroup (Equiv.Perm (Fin n))
  start : H 0 = outsideStab G
  finish : H (Fin.last m) = G
  label : Fin m → ActiveFPFLabel G
  step : ∀ i : Fin m, H i.succ = H ⟨i, Nat.lt_succ_of_lt i.isLt⟩ ⊓ activeLabelStab (label i)
  strict : ∀ i : Fin m, H i.succ < H ⟨i, Nat.lt_succ_of_lt i.isLt⟩
  bound : m ≤ Fintype.card (outsideStab G)

theorem mem_cutPrefix_iff
    (G : Subgroup (Equiv.Perm (Fin n)))
    (xs : List (ActiveFPFLabel G)) {k : ℕ}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ cutPrefix G xs k ↔
      σ ∈ outsideStab G ∧ ∀ α ∈ xs.take k, σ ∈ activeLabelStab α := by
  induction k with
  | zero => simp [cutPrefix]
  | succ k ih =>
      rw [cutPrefix]
      change (σ ∈ cutPrefix G xs k ∧
        σ ∈ (Option.map activeLabelStab xs[k]?).getD (outsideStab G)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨⟨hU, hall⟩, hlast⟩
        refine ⟨hU, ?_⟩
        intro α hα
        rw [List.take_add_one] at hα
        rcases List.mem_append.mp hα with hα | hα
        · exact hall α hα
        · cases h : xs[k]? with
          | none => simp [h] at hα
          | some β =>
              simp [h] at hα
              simpa [h, hα] using hlast
      · rintro ⟨hU, hall⟩
        refine ⟨?_, ?_⟩
        · exact ⟨hU, fun α hα => hall α (by
            rw [List.take_add_one]
            exact List.mem_append_left _ hα)⟩
        · cases h : xs[k]? with
          | none => simpa [h] using hU
          | some α =>
              simp [h]
              exact hall α (by
                rw [List.take_add_one]
                simp [h])

theorem take_member_ne_get
    {α : Type} {xs : List α} (hnodup : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) {β : α}
    (hβ : β ∈ xs.take k) : β ≠ xs[k] := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hβ
  have hjk : j.1 < k := by
    exact lt_of_lt_of_le j.2 (by simp [List.length_take])
  have hj' : j.1 < xs.length := by
    exact lt_of_lt_of_le j.2 (by simp [List.length_take])
  have hget : xs[j.1] = β := by
    simpa using hj
  intro h
  have heq := (hnodup.getElem_inj_iff (hi := hj') (hj := hk)).mp (hget.trans h)
  exact (Nat.ne_of_lt hjk) heq

noncomputable def kActExactCutChain
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) :
    KActExactCutChain G := by
  classical
  by_cases hEq : G = outsideStab G
  · let H : Fin (0 + 1) → Subgroup (Equiv.Perm (Fin n)) := fun _ => G
    refine ⟨0, H, ?_, ?_, (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), Nat.zero_le _⟩
    · simpa [H] using hEq
    · simp [H]
  · have hProper : G < outsideStab G :=
      lt_of_le_of_ne (le_outsideStab G) hEq
    let S :=
      Classical.choose
        (exists_nonempty_activeLabel_meet_recovers_with_private_outsiders_of_lt hK hProper)
    have hS := Classical.choose_spec
      (exists_nonempty_activeLabel_meet_recovers_with_private_outsiders_of_lt hK hProper)
    have hSne := hS.1
    have hRec := hS.2.1
    have hPrivate := hS.2.2
    let xs := S.toList
    let m := S.card
    have hxs : xs.length = m := by simp [xs, m]
    let lab : Fin m → ActiveFPFLabel G := fun i =>
      xs.get ⟨i.1, by simpa [hxs] using i.2⟩
    let H : Fin (m + 1) → Subgroup (Equiv.Perm (Fin n)) :=
      fun i => cutPrefix G xs i.1
    refine ⟨m, H, ?_, ?_, lab, ?_, ?_, ?_⟩
    · simp [H, cutPrefix]
    · apply le_antisymm
      · intro σ hσ
        apply hRec σ ((mem_cutPrefix_iff G xs).mp hσ).1
        intro α hα
        have hα' : α ∈ xs.take m := by
          rw [(List.take_eq_self_iff xs).mpr (by simpa [hxs])]
          exact (Finset.mem_toList).2 hα
        exact ((mem_cutPrefix_iff G xs).mp hσ).2 α hα'
      · intro σ hσ
        apply (mem_cutPrefix_of_mem_take G xs (le_outsideStab G hσ))
        intro α hα
        exact (le_activeLabelStab α) hσ
    · intro i
      simp only [H, lab]
      rw [cutPrefix.eq_def]
      change cutPrefix G xs i.1 ⊓
          (Option.map activeLabelStab xs[i.1]?).getD (outsideStab G) =
        cutPrefix G xs i.1 ⊓ activeLabelStab
          (xs.get ⟨i.1, by simpa [hxs] using i.2⟩)
      rw [List.getElem?_eq_getElem (by simpa [hxs] using i.2)]
      rfl
    · intro i
      apply lt_of_le_of_ne (inf_le_left) ?_
      intro hle
      have hi : i.1 < xs.length := by simpa [hxs, m] using i.isLt
      obtain ⟨σ, hσU, hσnotG, hσnotA, hσothers⟩ :=
        hPrivate (lab i) ((Finset.mem_toList).mp
          (by exact List.get_mem xs ⟨i.1, by simpa [hxs] using i.2⟩))
      have hσ : σ ∈ cutPrefix G xs i.1 := by
        apply mem_cutPrefix_of_mem_take G xs hσU
        intro β hβ
        apply hσothers β ((Finset.mem_toList).mp (List.mem_of_mem_take hβ))
        exact take_member_ne_get (Finset.nodup_toList S)
          (by simpa [m] using i.isLt) hβ
      exact hσnotA (show σ ∈ activeLabelStab (lab i) from
        (by
          have hmem : σ ∈ cutPrefix G xs i.1 ⊓
              (Option.map activeLabelStab xs[i.1]?).getD (outsideStab G) :=
            hle.symm ▸ hσ
          simpa [lab, List.getElem?_eq_getElem hi] using hmem.2))
    · suffices hcard : S.card ≤ Fintype.card (outsideStab G) by simpa [m] using hcard
      rw [← Fintype.card_coe S]
      apply Fintype.card_le_of_injective
        (fun α : S => (⟨Classical.choose (hPrivate α.1 α.2),
          (Classical.choose_spec (hPrivate α.1 α.2)).1⟩ :
          {σ : Equiv.Perm (Fin n) // σ ∈ outsideStab G}))
      intro α β hab
      by_contra hne
      have ha := Classical.choose_spec (hPrivate α.1 α.2)
      have hb := Classical.choose_spec (hPrivate β.1 β.2)
      have hw : (Classical.choose (hPrivate α.1 α.2) : Equiv.Perm (Fin n)) =
          Classical.choose (hPrivate β.1 β.2) := congrArg Subtype.val hab
      have : (Classical.choose (hPrivate α.1 α.2) : Equiv.Perm (Fin n)) ∈
          activeLabelStab β.1 := by
        exact ha.2.2.2 β.1 (by simpa using β.2) (by
          intro heq
          exact hne (Subtype.ext heq.symm))
      have hthis : (Classical.choose (hPrivate β.1 β.2) : Equiv.Perm (Fin n)) ∈
          activeLabelStab β.1 := by simpa [hw] using this
      exact hb.2.2.1 hthis

theorem kActExactCutChain_card_bound
    (G : Subgroup (Equiv.Perm (Fin n))) (hK : KActExact G) :
    (kActExactCutChain G hK).m ≤ Fintype.card (outsideStab G) :=
  (kActExactCutChain G hK).bound

end

end PermGroupBoolean.Q2fpf
