import PermGroupBoolean.Next.NilpotentThreeCycles

namespace NilpotentThreeColors

@[simp]
theorem cycleMk_out {X : Type} (z : Equiv.Perm X) (q : CycleQuotient z) :
    cycleMk z q.out = q := Quotient.out_eq q

@[simp]
theorem cycleMk_z {X : Type} (z : Equiv.Perm X) (x : X) :
    cycleMk z (z x) = cycleMk z x := by
  simpa using cycleMk_zpow z 1 x

noncomputable def cycleColor {X : Type} (z : Equiv.Perm X)
    (d : CycleQuotient z → Fin 3) (x : X) : Fin 3 := by
  classical
  exact if x = (cycleMk z x).out then nextColor (d (cycleMk z x)) else d (cycleMk z x)

theorem cycleColor_out {X : Type} (z : Equiv.Perm X)
    (d : CycleQuotient z → Fin 3) (q : CycleQuotient z) :
    cycleColor z d q.out = nextColor (d q) := by
  classical
  simp [cycleColor]

theorem cycleColor_z_out {X : Type} (z : Equiv.Perm X) (hz : ∀ x, z x ≠ x)
    (d : CycleQuotient z → Fin 3) (q : CycleQuotient z) :
    cycleColor z d (z q.out) = d q := by
  classical
  simp [cycleColor, hz]

theorem cycleColor_spectrum {X : Type} (z : Equiv.Perm X) (hz : ∀ x, z x ≠ x)
    (d : CycleQuotient z → Fin 3) (q : CycleQuotient z) (a : Fin 3) :
    (∃ x, cycleMk z x = q ∧ cycleColor z d x = a) ↔
      a = d q ∨ a = nextColor (d q) := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [cycleColor, hx]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨z q.out, by simp, cycleColor_z_out z hz d q⟩
    · exact ⟨q.out, by simp, cycleColor_out z d q⟩

theorem cycleColor_decode {X : Type} (K : Subgroup (Equiv.Perm X))
    (z : Equiv.Perm X) (hz : ∀ s : K, Commute s.val z) (hm : ∀ x, z x ≠ x)
    (d e : CycleQuotient z → Fin 3) (s : K)
    (h : ∀ x, cycleColor z d (s.val x) = cycleColor z e x) :
    ∀ q, d (cycleHom K z hz s q) = e q := by
  intro q
  apply color_pair_decode
  intro a
  rw [← cycleColor_spectrum z hm d, ← cycleColor_spectrum z hm e]
  constructor
  · rintro ⟨y, hy, hya⟩
    refine ⟨s.val.symm y, ?_, ?_⟩
    · apply (cycleHom K z hz s).injective
      rw [cycleHom_mk, s.val.apply_symm_apply, hy]
    · rw [← h, s.val.apply_symm_apply]
      exact hya
  · rintro ⟨x, hx, hxa⟩
    refine ⟨s.val x, ?_, ?_⟩
    · rw [← cycleHom_mk, hx]
    · rw [h, hxa]

theorem cycleColor_marker {X : Type} (z : Equiv.Perm X)
    (d : CycleQuotient z → Fin 3) (q : CycleQuotient z) (x : X)
    (hx : cycleMk z x = q)
    (hc : cycleColor z d x = nextColor (d q)) : x = q.out := by
  classical
  by_contra hn
  have he : d q = nextColor (d q) := by
    simpa only [cycleColor, hx, if_neg hn] using hc
  exact nextColor_ne (d q) he.symm

theorem threeRigid_of_cycles {X : Type} (K : Subgroup (Equiv.Perm X))
    (z : Equiv.Perm X) (hz : ∀ s : K, Commute s.val z) (hm : ∀ x, z x ≠ x)
    (hd : ThreeRigid (cycleHom K z hz).range) : ThreeRigid K := by
  classical
  obtain ⟨d, hd⟩ := hd
  refine ⟨fun i => cycleColor z (d i), ?_⟩
  intro i j s h
  let f := cycleHom K z hz
  have hdec := cycleColor_decode K z hz hm (d i) (d j) s h
  obtain ⟨hij, hs⟩ := hd i j (f.rangeRestrict s) hdec
  subst j
  have hq : ∀ q, cycleMk z (s.val q.out) = q := by
    intro q
    have hf : f s q = q := congrArg (fun t : f.range => t.val q) hs
    calc
      cycleMk z (s.val q.out) = f s (cycleMk z q.out) := rfl
      _ = f s q := by rw [cycleMk_out]
      _ = q := hf
  have hr : ∀ q : CycleQuotient z, s.val q.out = q.out := by
    intro q
    apply cycleColor_marker z (d i) q (s.val q.out) (hq q)
    exact (h q.out).trans (cycleColor_out z (d i) q)
  refine ⟨rfl, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let q := cycleMk z x
  have hx : cycleMk z x = cycleMk z q.out := (cycleMk_out z q).symm
  obtain ⟨n, hn⟩ := (cycle_eq_iff z x q.out).1 hx
  change s.val x = x
  rw [← hn, commute_zpow_apply (hz s) n q.out, hr q]

end NilpotentThreeColors
