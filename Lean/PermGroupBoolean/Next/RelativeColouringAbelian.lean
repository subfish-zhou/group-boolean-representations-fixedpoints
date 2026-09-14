import PermGroupBoolean.Next.RelativeColouringCompression

namespace RelativeColouring

universe u v

variable {A : Type u} [Group A] {X : Type v}

theorem ambient_class_act (ρ : A →* Equiv.Perm X) (a : A) (x : X) :
    orbitClass ρ ⊤ (ρ a x) = orbitClass ρ ⊤ x := by
  apply (orbitClass_eq_iff ρ ⊤ _ _).mpr
  exact ⟨a⁻¹, Subgroup.mem_top _, by simp⟩

/-- One marked representative per ambient orbit; no nonempty carrier is needed. -/
theorem exists_two_detects_fixed (ρ : A →* Equiv.Perm X)
    (hcomm : ∀ a b : A, a * b = b * a) :
    ∃ c : X → Fin 2, ∀ a, (∀ x, c (ρ a x) = c x) ↔ ∀ x, ρ a x = x := by
  classical
  let c : X → Fin 2 := fun x => if x = (orbitClass ρ ⊤ x).out then 0 else 1
  refine ⟨c, fun a => ⟨?_, ?_⟩⟩
  · intro ha x
    let q := orbitClass ρ ⊤ x
    let r := q.out
    have hr : orbitClass ρ ⊤ r = q := q.out_eq
    have hc : c r = 0 := by simp [c, hr, r]
    have hcr : c (ρ a r) = 0 := (ha r).trans hc
    have hfix : ρ a r = r := by
      by_contra hne
      have hne' : ρ a r ≠ (orbitClass ρ ⊤ (ρ a r)).out := by
        simpa only [ambient_class_act, hr] using hne
      simp [c, hne'] at hcr
    obtain ⟨b, _, hbx⟩ := (orbitClass_eq_iff ρ ⊤ r x).mp hr
    calc
      ρ a x = ρ a (ρ b r) := congrArg (ρ a) hbx.symm
      _ = ρ (a * b) r := by simp
      _ = ρ (b * a) r := by rw [hcomm]
      _ = ρ b (ρ a r) := by simp
      _ = x := by rw [hfix, hbx]
  · intro ha x
    rw [ha x]

theorem quotient_subgroup_le_kernel (ρ : A →* Equiv.Perm X)
    (B : Subgroup A) [B.Normal] : B ≤ (quotientAction ρ B).ker := by
  intro b hb
  apply Equiv.Perm.ext
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    change orbitClass ρ B (ρ b x) = orbitClass ρ B x
    apply (orbitClass_eq_iff ρ B _ _).mpr
    exact ⟨b⁻¹, B.inv_mem hb, by simp⟩

theorem exists_two_of_action_abelian (ρ : A →* Equiv.Perm X)
    (B : Subgroup A) (hclosed : ActionOrbitClosed ρ B)
    (hcomm : ∀ a b : A, a * b = b * a) : ActionExactColouring 2 ρ B := by
  letI : B.Normal :=
    ⟨fun n hn a => by
      rw [hcomm a n, mul_assoc, mul_inv_cancel, mul_one]
      exact hn⟩
  have hker := quotient_kernel_le ρ B (le_refl B) hclosed
  obtain ⟨c, hc⟩ := exists_two_detects_fixed (quotientAction ρ B) hcomm
  apply (quotient_action_exact_iff ρ B 2 (le_refl B)).mpr
  refine ⟨c, fun a => (hc a).trans ?_⟩
  constructor
  · intro h
    exact hker (Equiv.Perm.ext h)
  · intro ha
    have h : quotientAction ρ B a = 1 := quotient_subgroup_le_kernel ρ B ha
    intro x
    exact Equiv.congr_fun h x

theorem exists_two_of_abelian [Fintype X] (H G : Subgroup (Equiv.Perm X))
    (hGH : G ≤ H) (hclosed : OrbitClosed H G)
    (hcomm : ∀ s t : H, s * t = t * s) : ExactColouring 2 H G :=
  (perm_action_exact_iff 2 H G).mp
    (exists_two_of_action_abelian H.subtype (G.subgroupOf H)
      ((perm_action_closed_iff H G hGH).mpr hclosed) hcomm)

end RelativeColouring
