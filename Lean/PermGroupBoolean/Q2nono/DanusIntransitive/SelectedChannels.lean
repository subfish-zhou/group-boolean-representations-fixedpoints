import PermGroupBoolean.Q2nono.DanusIntransitive.CumulativeAnchors

/-!
# Actual point-profile channels

The channels in this file are indexed by the actual range of the point-orbit
profile map.  They agree with the fixed-point-free representative on exactly
one fibre and use the constant-one row off that fibre.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusIntransitive
open BoolSeq

variable {n : Nat}

/-- The fibre of an actual point-orbit profile. -/
def profileFiber (G : Subgroup (Equiv.Perm (Fin n)))
    (c : RealizablePointOrbitProfile G) : Set (BoolSeq n) :=
  {x | pointOrbitIntersectionProfile G x = c.1}

/-- The actual channel attached to a realizable profile. -/
noncomputable def actualProfileChannel
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (c : RealizablePointOrbitProfile G) : BoolSeq n → BoolSeq n := by
  classical
  exact fun x => if x ∈ profileFiber G c then f x else fun _ => true

@[simp] theorem actualProfileChannel_of_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (c : RealizablePointOrbitProfile G) {x : BoolSeq n}
    (hx : x ∈ profileFiber G c) :
    actualProfileChannel G f c x = f x := by
  simp [actualProfileChannel, hx]

@[simp] theorem actualProfileChannel_of_not_mem
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (c : RealizablePointOrbitProfile G) {x : BoolSeq n}
    (hx : x ∉ profileFiber G c) :
    actualProfileChannel G f c x = fun _ => true := by
  simp [actualProfileChannel, hx]

/-- A permutation in the point-orbit Young subgroup preserves every actual
intersection profile. -/
theorem pointOrbitIntersectionProfile_rightAct_of_mem_young
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ pointOrbitYoung G) :
    pointOrbitIntersectionProfile G (x.rightAct τ) =
      pointOrbitIntersectionProfile G x := by
  classical
  funext i
  apply Fin.ext
  change (Finset.univ.filter (fun j =>
      SamePointOrbit G i j ∧ x (τ j) = true)).card =
    (Finset.univ.filter (fun j =>
      SamePointOrbit G i j ∧ x j = true)).card
  let A := Finset.univ.filter (fun j =>
      SamePointOrbit G i j ∧ x (τ j) = true)
  let B := Finset.univ.filter (fun j =>
      SamePointOrbit G i j ∧ x j = true)
  apply Finset.card_bij (fun j _ => τ j)
  · intro j hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨SamePointOrbit.trans G hj.1 (hτ j), hj.2⟩
  · intro a ha b hb hab
    exact τ.injective hab
  · intro b hb
    refine ⟨τ⁻¹ b, ?_, ?_⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨?_, by simpa using hb.2⟩
      have hback : SamePointOrbit G (τ⁻¹ b) b := by
        simpa using hτ (τ⁻¹ b)
      exact SamePointOrbit.trans G hb.1 (SamePointOrbit.symm G hback)
    · simp

/-- The actual profile fibres partition the Boolean rows. -/
theorem mem_profileFiber_self
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n) :
    x ∈ profileFiber G
      ⟨pointOrbitIntersectionProfile G x, ⟨x, rfl⟩⟩ := rfl

/-- Inside `W₀`, preservation of every actual channel recovers the exact
symmetry group of `f`. -/
theorem mem_Sym_of_mem_young_of_preserves_all_actual_channels
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (τ : Equiv.Perm (Fin n)) (hτyoung : τ ∈ pointOrbitYoung G)
    (hchannels : ∀ c : RealizablePointOrbitProfile G,
      τ ∈ Sym (actualProfileChannel G f c)) :
    τ ∈ Sym f := by
  intro x
  let c : RealizablePointOrbitProfile G :=
    ⟨pointOrbitIntersectionProfile G x, ⟨x, rfl⟩⟩
  have hx : x ∈ profileFiber G c := rfl
  have hxτ : x.rightAct τ ∈ profileFiber G c := by
    change pointOrbitIntersectionProfile G (x.rightAct τ) =
      pointOrbitIntersectionProfile G x
    exact pointOrbitIntersectionProfile_rightAct_of_mem_young G x τ hτyoung
  have h := hchannels c x
  simpa [actualProfileChannel, hx, hxτ] using h

/-- Consequently `W₀ ∩ ⋂ Sym(r_c) = G` for an exact representative. -/
theorem mem_group_iff_mem_young_and_preserves_all_actual_channels
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (hSym : Sym f = G) (τ : Equiv.Perm (Fin n)) :
    τ ∈ G ↔ τ ∈ pointOrbitYoung G ∧
      ∀ c : RealizablePointOrbitProfile G,
        τ ∈ Sym (actualProfileChannel G f c) := by
  constructor
  · intro hτG
    have hτf : τ ∈ Sym f := by simpa [hSym] using hτG
    refine ⟨subgroup_le_pointOrbitYoung G hτG, ?_⟩
    intro c x
    have hp := pointOrbitIntersectionProfile_rightAct_of_mem_young G x τ
      (subgroup_le_pointOrbitYoung G hτG)
    by_cases hx : x ∈ profileFiber G c
    · have hxτ : x.rightAct τ ∈ profileFiber G c := by
        change pointOrbitIntersectionProfile G (x.rightAct τ) = c.1
        exact hp.trans hx
      simpa [actualProfileChannel, hx, hxτ] using hτf x
    · have hxτ : x.rightAct τ ∉ profileFiber G c := by
        intro hh
        apply hx
        change pointOrbitIntersectionProfile G x = c.1
        exact hp.symm.trans hh
      rw [actualProfileChannel_of_not_mem G f c hxτ,
        actualProfileChannel_of_not_mem G f c hx]
      funext i
      simp [BoolSeq.rightAct_apply]
  · rintro ⟨hτyoung, hall⟩
    rw [← hSym]
    exact mem_Sym_of_mem_young_of_preserves_all_actual_channels G f τ hτyoung hall

/-- A row fixed by `G` is already fixed by its point-orbit Young subgroup. -/
theorem rightAct_eq_self_of_fixedBy_group_of_mem_young
    (G : Subgroup (Equiv.Perm (Fin n))) (x : BoolSeq n)
    (hxG : ∀ σ : Equiv.Perm (Fin n), σ ∈ G → x.rightAct σ = x)
    (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ pointOrbitYoung G) :
    x.rightAct τ = x := by
  funext i
  obtain ⟨σ, hσ⟩ := hτ i
  have h := congrFun (hxG σ σ.property) i
  simpa [BoolSeq.rightAct_apply, hσ] using h

/-- A singleton actual profile channel is automatically preserved by `W₀`. -/
theorem singleton_actualProfileChannel_mem_Sym_of_mem_young
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (hSym : Sym f = G) (c : RealizablePointOrbitProfile G)
    (hsingle : ∃ z : BoolSeq n, profileFiber G c = {z})
    (τ : Equiv.Perm (Fin n)) (hτyoung : τ ∈ pointOrbitYoung G) :
    τ ∈ Sym (actualProfileChannel G f c) := by
  obtain ⟨z, hz⟩ := hsingle
  intro x
  have hp := pointOrbitIntersectionProfile_rightAct_of_mem_young G x τ hτyoung
  by_cases hx : x ∈ profileFiber G c
  · have hxz : x = z := by simpa [hz] using hx
    have hxτ : x.rightAct τ ∈ profileFiber G c := by
      change pointOrbitIntersectionProfile G (x.rightAct τ) = c.1
      exact hp.trans hx
    have hxτx : x.rightAct τ = x := by
      have h1 : x.rightAct τ = z := by simpa [hz] using hxτ
      exact h1.trans hxz.symm
    have hxG : ∀ σ : Equiv.Perm (Fin n), σ ∈ G → x.rightAct σ = x := by
      intro σ hσ
      have hprof := pointOrbitIntersectionProfile_rightAct_of_mem_young G x σ
        (subgroup_le_pointOrbitYoung G hσ)
      have hm : x.rightAct σ ∈ profileFiber G c := by
        change pointOrbitIntersectionProfile G (x.rightAct σ) = c.1
        exact hprof.trans hx
      have hmz : x.rightAct σ = z := by simpa [hz] using hm
      exact hmz.trans hxz.symm
    have hfxG : ∀ σ : Equiv.Perm (Fin n), σ ∈ G →
        (f x).rightAct σ = f x := by
      intro σ hσ
      have hσf : σ ∈ Sym f := by simpa [hSym] using hσ
      have he := hσf x
      rw [hxG σ hσ] at he
      exact he.symm
    have hfxτ := rightAct_eq_self_of_fixedBy_group_of_mem_young
      G (f x) hfxG τ hτyoung
    rw [actualProfileChannel_of_mem G f c hxτ,
      actualProfileChannel_of_mem G f c hx, hxτx, hfxτ]
  · have hxτ : x.rightAct τ ∉ profileFiber G c := by
      intro hh
      apply hx
      change pointOrbitIntersectionProfile G x = c.1
      exact hp.symm.trans hh
    rw [actualProfileChannel_of_not_mem G f c hxτ,
      actualProfileChannel_of_not_mem G f c hx]
    funext i
    simp [BoolSeq.rightAct_apply]

/-- Rows in a right `G`-orbit have the same actual profile as the seed. -/
theorem pointOrbitIntersectionProfile_eq_seed_of_mem_rightOrbit
    (G : Subgroup (Equiv.Perm (Fin n))) (seed x : BoolSeq n)
    (hx : x ∈ RightOrbit G seed) :
    pointOrbitIntersectionProfile G x = pointOrbitIntersectionProfile G seed := by
  obtain ⟨σ, rfl⟩ := hx
  exact pointOrbitIntersectionProfile_rightAct_of_mem_young G seed σ
    (subgroup_le_pointOrbitYoung G σ.property)

/-- Selected non-singleton/nonboundary channel preservation. -/
theorem selected_actualProfileChannel_preserved
    (G : Subgroup (Equiv.Perm (Fin n))) (f : BoolSeq n → BoolSeq n)
    (seed : BoolSeq n) (omitted c : RealizablePointOrbitProfile G)
    (hseed : pointOrbitIntersectionProfile G seed = omitted.1)
    (hcne : c ≠ omitted)
    (hnoanchor : ∀ k : Fin (Fintype.card (PointOrbitClass G)),
      cumulativeAnchor G k.castSucc ∉ profileFiber G c)
    (τ : Equiv.Perm (Fin n))
    (hτyoung : τ ∈ pointOrbitYoung G)
    (hτq : τ ∈ Sym (anchoredOrbitMap G seed f)) :
    τ ∈ Sym (actualProfileChannel G f c) := by
  intro x
  have hp := pointOrbitIntersectionProfile_rightAct_of_mem_young G x τ hτyoung
  by_cases hx : x ∈ profileFiber G c
  · have hxτ : x.rightAct τ ∈ profileFiber G c := by
      change pointOrbitIntersectionProfile G (x.rightAct τ) = c.1
      exact hp.trans hx
    have hxorbit : x ∉ RightOrbit G seed := by
      intro horbit
      apply hcne
      apply Subtype.ext
      change c.1 = omitted.1
      exact hx.symm.trans
        ((pointOrbitIntersectionProfile_eq_seed_of_mem_rightOrbit G seed x horbit).trans hseed)
    have hxτorbit : x.rightAct τ ∉ RightOrbit G seed := by
      intro horbit
      apply hcne
      apply Subtype.ext
      change c.1 = omitted.1
      exact hxτ.symm.trans
        ((pointOrbitIntersectionProfile_eq_seed_of_mem_rightOrbit G seed
          (x.rightAct τ) horbit).trans hseed)
    have hxanchorRaw : ¬ ∃ k : Fin (Fintype.card (PointOrbitClass G)),
        x = cumulativeAnchor G
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
      rintro ⟨k, hk⟩
      apply hnoanchor k
      have he : k.castSucc =
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext rfl
      rw [he, ← hk]
      exact hx
    have hxτanchorRaw : ¬ ∃ k : Fin (Fintype.card (PointOrbitClass G)),
        x.rightAct τ = cumulativeAnchor G
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
      rintro ⟨k, hk⟩
      apply hnoanchor k
      have he : k.castSucc =
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext rfl
      rw [he, ← hk]
      exact hxτ
    have hqx : anchoredOrbitMap G seed f x = f x := by
      rw [anchoredOrbitMap, dif_neg hxanchorRaw, if_neg hxorbit]
    have hqxτ : anchoredOrbitMap G seed f (x.rightAct τ) = f (x.rightAct τ) := by
      rw [anchoredOrbitMap, dif_neg hxτanchorRaw, if_neg hxτorbit]
    have hq := hτq x
    rw [hqxτ, hqx] at hq
    simpa [actualProfileChannel, hx, hxτ] using hq
  · have hxτ : x.rightAct τ ∉ profileFiber G c := by
      intro hh
      apply hx
      change pointOrbitIntersectionProfile G x = c.1
      exact hp.symm.trans hh
    rw [actualProfileChannel_of_not_mem G f c hxτ,
      actualProfileChannel_of_not_mem G f c hx]
    funext i
    simp [BoolSeq.rightAct_apply]

end BooleanQ2.DanusIntransitive
