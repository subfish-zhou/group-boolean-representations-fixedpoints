import PermGroupBoolean.Next.SupersolvableThreeTemplates

namespace SupersolvableThreeColors

universe u

theorem markedColor_fixes_special {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (z w : N) (q₀ : NormalOrbits K N)
    (hz : z.val.val q₀.out ≠ q₀.out)
    (hw : w.val.val q₀.out ≠ q₀.out)
    (hwz : w.val.val q₀.out ≠ z.val.val q₀.out)
    (d : NormalOrbits K N → Fin 3) (s : K)
    (h : ∀ x, markedColor K N z q₀ d (s.val x) = markedColor K N z q₀ d x) :
    normalOrbitHom K N s q₀ = q₀ := by
  by_contra hn
  obtain ⟨x, hx, hc⟩ := markedColor_special_spectrum K N z w q₀ hz hw hwz d
    (d (normalOrbitHom K N s q₀))
  have hqx : orbitMk K N (s.val x) = normalOrbitHom K N s q₀ := by
    rw [← normalOrbitHom_mk, hx]
  have hne := missingColor_ne K N d (s.val x)
  rw [← markedColor_ordinary K N z q₀ d (s.val x) (hqx ▸ hn), h, hc, hqx] at hne
  exact hne rfl

theorem markedColor_decode {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (z : N) (hm : ∀ x, z.val.val x ≠ x)
    (q₀ : NormalOrbits K N) (d : NormalOrbits K N → Fin 3) (s : K)
    (hs : normalOrbitHom K N s q₀ = q₀)
    (h : ∀ x, markedColor K N z q₀ d (s.val x) = markedColor K N z q₀ d x)
    (q : NormalOrbits K N) (hq : q ≠ q₀) :
    d (normalOrbitHom K N s q) = d q := by
  have hsq : normalOrbitHom K N s q ≠ q₀ := by
    intro he
    exact hq ((normalOrbitHom K N s).injective (he.trans hs.symm))
  by_contra hn
  obtain ⟨x, hx, hc⟩ :=
    (missingColor_spectrum K N z hm d q (d (normalOrbitHom K N s q))).2 hn
  have hqx : orbitMk K N (s.val x) = normalOrbitHom K N s q := by
    rw [← normalOrbitHom_mk, hx]
  have hne := missingColor_ne K N d (s.val x)
  rw [← markedColor_ordinary K N z q₀ d (s.val x) (hqx ▸ hsq), h,
    markedColor_ordinary K N z q₀ d x (hx ▸ hq), hc, hqx] at hne
  exact hne rfl

theorem rigid_of_marked_blocks {X : Type u} (K : Subgroup (Equiv.Perm X))
    (ht : ∀ x y : X, ∃ s : K, s.val x = y)
    (N : Subgroup K) [N.Normal] [IsCyclic N] (z : N)
    (hz : Function.Surjective (fun j : ℤ => z ^ j))
    (hm : ∀ x, z.val.val x ≠ x) (w : N) (hw : w ≠ 1) (hwz : w ≠ z)
    (q₀ : NormalOrbits K N)
    (hd : Rigid (deletedHom (normalOrbitHom K N).range q₀).range) : Rigid K := by
  classical
  obtain ⟨d, hd⟩ := hd
  let e : NormalOrbits K N → Fin 3 := fun q => if hq : q ≠ q₀ then d ⟨q, hq⟩ else 0
  refine ⟨markedColor K N z q₀ e, ?_⟩
  intro s h
  let f := normalOrbitHom K N
  have hwr : w.val.val q₀.out ≠ q₀.out := by
    intro he
    exact hw (normal_cyclic_semiregular K ht N w q₀.out he)
  have hwzr : w.val.val q₀.out ≠ z.val.val q₀.out := by
    intro he
    exact hwz (normal_cyclic_eval_injective K ht N q₀.out he)
  have hs₀ : f s q₀ = q₀ :=
    markedColor_fixes_special K N z w q₀ (hm _) hwr hwzr e s h
  have hr : s.val q₀.out = q₀.out := by
    apply (markedColor_zero_iff K N z q₀ e (s.val q₀.out) ?_).1
    · rw [h]
      simp [markedColor]
    · rw [← normalOrbitHom_mk, orbitMk_out]
      exact hs₀
  have hzr : s.val (z.val.val q₀.out) = z.val.val q₀.out := by
    apply (markedColor_one_iff K N z q₀ (hm _) e (s.val (z.val.val q₀.out)) ?_).1
    · rw [h]
      simp [markedColor, hm]
    · rw [← normalOrbitHom_mk, orbitMk_action, orbitMk_out]
      exact hs₀
  have hcomm := commute_of_two_marks K ht N z s q₀.out hr hzr
  let t : MulAction.stabilizer f.range q₀ := ⟨f.rangeRestrict s, hs₀⟩
  let g := deletedHom f.range q₀
  have hdec : ∀ q, d (g t q) = d q := by
    intro q
    have he := markedColor_decode K N z hm q₀ e s hs₀ h q.val q.property
    have hsq : f s q.val ≠ q₀ := (g t q).property
    change e (f s q.val) = e q.val at he
    simpa only [e, dif_pos q.property, dif_pos hsq] using he
  have hgs := hd (g.rangeRestrict t) hdec
  have hblocks : ∀ q, f s q = q := by
    intro q
    by_cases he : q = q₀
    · simpa [he] using hs₀
    · exact congrArg (fun a : g.range => (a.val ⟨q, he⟩).val) hgs
  apply eq_one_of_fixed_roots K N z hz s hcomm
  intro q
  by_cases he : q = q₀
  · simpa [he] using hr
  · have hq : orbitMk K N (s.val q.out) = q := by
      rw [← normalOrbitHom_mk, orbitMk_out]
      exact hblocks q
    apply missingColor_marker K N e q (s.val q.out) hq
    rw [← markedColor_ordinary K N z q₀ e (s.val q.out) (by rw [hq]; exact he), h,
      markedColor_ordinary K N z q₀ e q.out (by simpa using he)]
    exact missingColor_out K N e q

end SupersolvableThreeColors
