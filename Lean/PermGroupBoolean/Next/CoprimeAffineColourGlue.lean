import PermGroupBoolean.Next.CoprimeAffineOrbit

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V)

noncomputable def markedColour (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2) (x : V) : Fin 3 := by
  classical
  exact if hx : QuotientGroup.mk' U x = 1 then 0 else
    (d ⟨QuotientGroup.mk' U x, hx⟩).succ

theorem markedColour_zero_iff (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2) (x : V) :
    markedColour U d x = 0 ↔ x ∈ U := by
  classical
  by_cases hx : QuotientGroup.mk' U x = 1
  · rw [markedColour, dif_pos hx]
    exact iff_of_true rfl ((QuotientGroup.eq_one_iff x).mp hx)
  · rw [markedColour, dif_neg hx]
    exact iff_of_false (Fin.succ_ne_zero _) (fun hu => hx ((QuotientGroup.eq_one_iff x).mpr hu))

theorem markedColour_outside (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2) (x : V)
    (hx : QuotientGroup.mk' U x ≠ 1) :
    markedColour U d x = (d ⟨QuotientGroup.mk' U x, hx⟩).succ := by
  classical
  exact dif_neg hx

theorem markedColour_act (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2)
    (g : setStabilizer φ U) (x : V) (hx : QuotientGroup.mk' U x ≠ 1) :
    markedColour U d (act φ g.val x) =
      (d (awayRepresentation φ U g ⟨QuotientGroup.mk' U x, hx⟩)).succ := by
  have he : (awayRepresentation φ U g ⟨QuotientGroup.mk' U x, hx⟩).val =
      QuotientGroup.mk' U (act φ g.val x) := quotientRepresentation_act φ U g x
  have hn : QuotientGroup.mk' U (act φ g.val x) ≠ 1 := by
    rw [← he]
    exact (awayRepresentation φ U g ⟨QuotientGroup.mk' U x, hx⟩).property
  rw [markedColour_outside U d _ hn]
  congr 2
  exact Subtype.ext he.symm

theorem markedColour_invariant_iff (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2) (g : setStabilizer φ U) :
    (∀ x, markedColour U d (act φ g.val x) = markedColour U d x) ↔
      ∀ z, d (awayRepresentation φ U g z) = d z := by
  classical
  constructor
  · intro h ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U z
    have he := h x
    rw [markedColour_act φ U d g x hz, markedColour_outside U d x hz] at he
    exact Fin.succ_injective 2 he
  · intro h x
    by_cases hx : QuotientGroup.mk' U x = 1
    · have hu : x ∈ U := (QuotientGroup.eq_one_iff x).mp hx
      have hgu : act φ g.val x ∈ U := (g.property x).mpr hu
      rw [(markedColour_zero_iff U d _).mpr hu, (markedColour_zero_iff U d _).mpr hgu]
    · rw [markedColour_act φ U d g x hx, markedColour_outside U d x hx, h]

/-- The entire U, not a chosen point, is the unique dedicated colour class. -/
theorem markedColour_captures (U : Subgroup V)
    (d : {x : V ⧸ U // x ≠ 1} → Fin 2) (g : Aff φ)
    (h : ∀ x, markedColour U d (act φ g x) = markedColour U d x) :
    g ∈ setStabilizer φ U := by
  intro x
  rw [← markedColour_zero_iff U d, ← markedColour_zero_iff U d, h]

theorem split_colour_of_away [Fintype V] (K : Subgroup (Aff φ))
    (hs : ∀ g ∈ K, g.left ∈ translations φ K)
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K)
    (hd : RelativeColouring.ExactColouring 2
      (awayRepresentation φ (translations φ K)).range (awayTarget φ K)) :
    ∃ c : V → Fin 3, ∀ g : Aff φ, (∀ x, c (act φ g x) = c x) ↔ g ∈ K := by
  classical
  obtain ⟨d, hd⟩ := hd
  refine ⟨markedColour (translations φ K) d, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have hm := markedColour_captures φ (translations φ K) d g hg
    let m : setStabilizer φ (translations φ K) := ⟨g, hm⟩
    apply (away_preimage_target φ K hc m).mp
    apply (hd _ ⟨m, rfl⟩).mp
    exact (markedColour_invariant_iff φ _ d m).mp hg
  · let m : setStabilizer φ (translations φ K) :=
      ⟨g, split_le_setStabilizer φ K hs hg⟩
    apply (markedColour_invariant_iff φ _ d m).mpr
    apply (hd _ ⟨m, rfl⟩).mpr
    exact (away_preimage_target φ K hc m).mpr hg

theorem colour_of_all_translations (K : Subgroup (Aff φ))
    (hU : translations φ K = ⊤)
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    ∃ c : V → Fin 3, ∀ g : Aff φ, (∀ x, c (act φ g x) = c x) ↔ g ∈ K := by
  refine ⟨fun _ => 0, fun g => ⟨fun _ => ?_, fun _ _ => rfl⟩⟩
  apply hc g
  intro x
  have hu : act φ g x / x ∈ translations φ K := by rw [hU]; trivial
  refine ⟨SemidirectProduct.inl (act φ g x / x), hu, ?_⟩
  rw [act_inl, div_mul_cancel]

/-- Pull a colouring of the conjugate back along the inverse translation. -/
theorem colour_inverse_translate (K : Subgroup (Aff φ)) (v : V)
    (h : ∃ c : V → Fin 3, ∀ g : Aff φ,
      (∀ x, c (act φ g x) = c x) ↔ g ∈ translatedSubgroup φ K v) :
    ∃ c : V → Fin 3, ∀ g : Aff φ, (∀ x, c (act φ g x) = c x) ↔ g ∈ K := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => c (v⁻¹ * x), fun g => ?_⟩
  let g' : Aff φ := (SemidirectProduct.inl v)⁻¹ * g * SemidirectProduct.inl v
  have hm : g' ∈ translatedSubgroup φ K v ↔ g ∈ K := by
    change SemidirectProduct.inl v * g' * (SemidirectProduct.inl v)⁻¹ ∈ K ↔ g ∈ K
    simp [g', mul_assoc]
  have he (x : V) : act φ g' x = v⁻¹ * act φ g (v * x) := by
    simp [g', act, mul_assoc]
  rw [← hm, ← hc]
  constructor
  · intro h x
    simpa only [he, inv_mul_cancel_left] using h (v * x)
  · intro h x
    have hh := h (v⁻¹ * x)
    simpa only [he, mul_inv_cancel_left] using hh

end CoprimeAffine
