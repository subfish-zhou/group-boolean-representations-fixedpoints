import PermGroupBoolean.Next.SupersolvableThreeOrbits

namespace SupersolvableThreeColors

universe u

theorem color_add_one_ne (a : Fin 3) : a + 1 ≠ a := by
  fin_cases a <;> decide

theorem color_add_two_ne (a : Fin 3) : a + 2 ≠ a := by
  fin_cases a <;> decide

theorem color_add_two_ne_one (a : Fin 3) : a + 2 ≠ a + 1 := by
  fin_cases a <;> decide

theorem color_ne_iff (a b : Fin 3) : b ≠ a ↔ b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> decide

noncomputable def missingColor {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (d : NormalOrbits K N → Fin 3) (x : X) : Fin 3 := by
  classical
  exact if x = (orbitMk K N x).out then d (orbitMk K N x) + 1
    else d (orbitMk K N x) + 2

@[simp]
theorem missingColor_out {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (d : NormalOrbits K N → Fin 3) (q : NormalOrbits K N) :
    missingColor K N d q.out = d q + 1 := by
  classical
  simp [missingColor]

theorem missingColor_ne {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (d : NormalOrbits K N → Fin 3) (x : X) :
    missingColor K N d x ≠ d (orbitMk K N x) := by
  classical
  simp only [missingColor]
  split
  · exact color_add_one_ne _
  · exact color_add_two_ne _

theorem missingColor_spectrum {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (hm : ∀ x, z.val.val x ≠ x)
    (d : NormalOrbits K N → Fin 3) (q : NormalOrbits K N) (a : Fin 3) :
    (∃ x, orbitMk K N x = q ∧ missingColor K N d x = a) ↔ a ≠ d q := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [← hx] using missingColor_ne K N d x
  · intro ha
    rcases (color_ne_iff (d q) a).1 ha with rfl | rfl
    · exact ⟨q.out, orbitMk_out K N q, missingColor_out K N d q⟩
    · refine ⟨z.val.val q.out, by simp, ?_⟩
      simp [missingColor, hm]

theorem missingColor_marker {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (d : NormalOrbits K N → Fin 3) (q : NormalOrbits K N)
    (x : X) (hx : orbitMk K N x = q)
    (hc : missingColor K N d x = d q + 1) : x = q.out := by
  classical
  by_contra hn
  have he : d q + 2 = d q + 1 := by
    simpa only [missingColor, hx, if_neg hn] using hc
  exact color_add_two_ne_one (d q) he

theorem missingColor_decode {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (z : N) (hm : ∀ x, z.val.val x ≠ x)
    (d : NormalOrbits K N → Fin 3) (s : K)
    (h : ∀ x, missingColor K N d (s.val x) = missingColor K N d x) :
    ∀ q, d (normalOrbitHom K N s q) = d q := by
  intro q
  by_contra hn
  obtain ⟨x, hx, hcol⟩ :=
    (missingColor_spectrum K N z hm d q (d (normalOrbitHom K N s q))).2 hn
  have hqx : orbitMk K N (s.val x) = normalOrbitHom K N s q := by
    rw [← normalOrbitHom_mk, hx]
  have hne := missingColor_ne K N d (s.val x)
  rw [hqx, h, hcol] at hne
  exact hne rfl

theorem rigid_of_central_blocks {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) [N.Normal] (z : N)
    (hz : Function.Surjective (fun j : ℤ => z ^ j))
    (hm : ∀ x, z.val.val x ≠ x) (hc : ∀ s : K, Commute s.val z.val.val)
    (hd : Rigid (normalOrbitHom K N).range) : Rigid K := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨missingColor K N d, ?_⟩
  intro s h
  let f := normalOrbitHom K N
  have hs := hd (f.rangeRestrict s) (missingColor_decode K N z hm d s h)
  have hq : ∀ q, orbitMk K N (s.val q.out) = q := by
    intro q
    have hf : f s q = q := congrArg (fun t : f.range => t.val q) hs
    simpa [f, ← normalOrbitHom_mk] using hf
  apply eq_one_of_fixed_roots K N z hz s (hc s)
  intro q
  exact missingColor_marker K N d q (s.val q.out) (hq q)
    ((h q.out).trans (missingColor_out K N d q))

noncomputable def markedColor {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (q₀ : NormalOrbits K N)
    (d : NormalOrbits K N → Fin 3) (x : X) : Fin 3 := by
  classical
  exact if orbitMk K N x = q₀ then
    if x = q₀.out then 0 else if x = z.val.val q₀.out then 1 else 2
    else missingColor K N d x

theorem markedColor_ordinary {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (q₀ : NormalOrbits K N)
    (d : NormalOrbits K N → Fin 3) (x : X) (hx : orbitMk K N x ≠ q₀) :
    markedColor K N z q₀ d x = missingColor K N d x := by
  classical
  simp [markedColor, hx]

theorem markedColor_special_spectrum {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z w : N) (q₀ : NormalOrbits K N)
    (hz : z.val.val q₀.out ≠ q₀.out)
    (hw : w.val.val q₀.out ≠ q₀.out)
    (hwz : w.val.val q₀.out ≠ z.val.val q₀.out)
    (d : NormalOrbits K N → Fin 3) (a : Fin 3) :
    ∃ x, orbitMk K N x = q₀ ∧ markedColor K N z q₀ d x = a := by
  classical
  fin_cases a
  · exact ⟨q₀.out, by simp, by simp [markedColor]⟩
  · exact ⟨z.val.val q₀.out, by simp, by simp [markedColor, hz]⟩
  · exact ⟨w.val.val q₀.out, by simp, by simp [markedColor, hw, hwz]⟩

theorem markedColor_zero_iff {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (q₀ : NormalOrbits K N)
    (d : NormalOrbits K N → Fin 3) (x : X) (hx : orbitMk K N x = q₀) :
    markedColor K N z q₀ d x = 0 ↔ x = q₀.out := by
  classical
  simp only [markedColor, hx, if_true]
  split <;> simp_all
  split <;> simp_all

theorem markedColor_one_iff {X : Type u} (K : Subgroup (Equiv.Perm X))
    (N : Subgroup K) (z : N) (q₀ : NormalOrbits K N)
    (hz : z.val.val q₀.out ≠ q₀.out)
    (d : NormalOrbits K N → Fin 3) (x : X) (hx : orbitMk K N x = q₀) :
    markedColor K N z q₀ d x = 1 ↔ x = z.val.val q₀.out := by
  classical
  by_cases h₀ : x = q₀.out
  · simp [markedColor, h₀, Ne.symm hz]
  · simp [markedColor, hx, h₀]

end SupersolvableThreeColors
