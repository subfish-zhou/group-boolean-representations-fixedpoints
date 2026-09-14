import PermGroupBoolean.Next.CoprimeAffineCapture
import PermGroupBoolean.Next.RelativeColouringBasic

namespace CoprimeAffine

universe u v

variable {V : Type u} {A : Type v} [CommGroup V] [Group A]
variable (φ : A →* MulAut V)

theorem pullback_orbit_closed [Fintype V] (G : Subgroup (Equiv.Perm V))
    (hc : RelativeColouring.OrbitClosed (Gamma φ) G) :
    ∀ g : Aff φ,
      (∀ x, ∃ k ∈ G.comap (toPerm φ), act φ k x = act φ g x) →
      g ∈ G.comap (toPerm φ) := by
  intro g hg
  apply hc (toPerm φ g) ⟨g, rfl⟩
  intro x
  obtain ⟨k, hk, he⟩ := hg x
  exact ⟨toPerm φ k, hk, he⟩

theorem translated_orbit_closed (K : Subgroup (Aff φ)) (v : V)
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    ∀ g : Aff φ,
      (∀ x, ∃ k ∈ translatedSubgroup φ K v, act φ k x = act φ g x) →
      g ∈ translatedSubgroup φ K v := by
  intro g hg
  change SemidirectProduct.inl v * g * (SemidirectProduct.inl v)⁻¹ ∈ K
  apply hc
  intro y
  obtain ⟨k, hk, he⟩ := hg (v⁻¹ * y)
  refine ⟨SemidirectProduct.inl v * k * (SemidirectProduct.inl v)⁻¹, hk, ?_⟩
  have hy : y = v * (v⁻¹ * y) := by simp
  conv_lhs => rw [hy, translated_act]
  conv_rhs => rw [hy, translated_act]
  rw [he]

variable (K : Subgroup (Aff φ))

def stabilizerTarget : Subgroup (setStabilizer φ (translations φ K)) :=
  K.comap (setStabilizer φ (translations φ K)).subtype

def awayTarget : Subgroup (Equiv.Perm {x : V ⧸ translations φ K // x ≠ 1}) :=
  (stabilizerTarget φ K).map (awayRepresentation φ (translations φ K))

theorem awayTarget_le :
    awayTarget φ K ≤ (awayRepresentation φ (translations φ K)).range := by
  rintro q ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

/-- Equal cosets differ by an actual translation in K. -/
theorem lift_coset_orbit {g k : Aff φ} (hk : k ∈ K) (x : V)
    (he : QuotientGroup.mk' (translations φ K) (act φ k x) =
      QuotientGroup.mk' (translations φ K) (act φ g x)) :
    ∃ t ∈ K, act φ t x = act φ g x := by
  let u := act φ g x / act φ k x
  have hu : u ∈ translations φ K := QuotientGroup.eq_iff_div_mem.mp he.symm
  refine ⟨SemidirectProduct.inl u * k, K.mul_mem hu hk, ?_⟩
  rw [act_mul, act_inl]
  exact div_mul_cancel _ _

theorem stabilizer_origin_orbit (g : setStabilizer φ (translations φ K))
    {x : V} (hx : QuotientGroup.mk' (translations φ K) x = 1) :
    ∃ k ∈ K, act φ k x = act φ g.val x := by
  apply lift_coset_orbit φ K K.one_mem x
  rw [act_one, ← quotientRepresentation_act, hx, map_one]

theorem away_orbit_lift (g : setStabilizer φ (translations φ K))
    (ho : ∀ x : {x : V ⧸ translations φ K // x ≠ 1},
      ∃ r ∈ awayTarget φ K,
        r x = awayRepresentation φ (translations φ K) g x) :
    ∀ x : V, ∃ k ∈ K, act φ k x = act φ g.val x := by
  intro x
  by_cases hx : QuotientGroup.mk' (translations φ K) x = 1
  · exact stabilizer_origin_orbit φ K g hx
  · obtain ⟨r, hr, he⟩ := ho ⟨QuotientGroup.mk' _ x, hx⟩
    rcases hr with ⟨k, hk, rfl⟩
    apply lift_coset_orbit φ K hk x
    have h := congrArg Subtype.val he
    change quotientRepresentation φ _ k (QuotientGroup.mk' _ x) =
      quotientRepresentation φ _ g (QuotientGroup.mk' _ x) at h
    simpa only [quotientRepresentation_act] using h

theorem away_orbit_closed [Fintype V]
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    RelativeColouring.OrbitClosed
      (awayRepresentation φ (translations φ K)).range (awayTarget φ K) := by
  classical
  intro q hq ho
  obtain ⟨g, rfl⟩ := hq
  exact ⟨g, hc g.val (away_orbit_lift φ K g ho), rfl⟩

theorem away_preimage_target
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K)
    (g : setStabilizer φ (translations φ K)) :
    awayRepresentation φ (translations φ K) g ∈ awayTarget φ K ↔ g.val ∈ K := by
  constructor
  · intro h
    apply hc g.val
    apply away_orbit_lift φ K g
    intro x
    exact ⟨awayRepresentation φ (translations φ K) g, h, rfl⟩
  · intro h
    exact ⟨g, h, rfl⟩

theorem quotient_kernel_le
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    (quotientPerm φ (translations φ K)).ker ≤ stabilizerTarget φ K := by
  intro g hg
  apply hc g.val
  intro x
  apply lift_coset_orbit φ K K.one_mem x
  rw [act_one, ← quotientRepresentation_act]
  change QuotientGroup.mk' _ x = quotientPerm φ _ g (QuotientGroup.mk' _ x)
  rw [show quotientPerm φ _ g = 1 from hg]
  rfl

/-- Orbit closure also descends to the full genuine quotient image. -/
theorem quotient_orbit_closed [Fintype V]
    (hc : ∀ g : Aff φ, (∀ x, ∃ k ∈ K, act φ k x = act φ g x) → g ∈ K) :
    RelativeColouring.OrbitClosed
      (quotientImage φ (translations φ K))
      ((stabilizerTarget φ K).map (quotientPerm φ (translations φ K))) := by
  intro q hq ho
  obtain ⟨g, rfl⟩ := hq
  refine ⟨g, hc g.val (fun x => ?_), rfl⟩
  obtain ⟨r, hr, he⟩ := ho (QuotientGroup.mk' _ x)
  rcases hr with ⟨k, hk, rfl⟩
  apply lift_coset_orbit φ K hk x
  simpa only [quotientPerm_apply, quotientRepresentation_act] using he

end CoprimeAffine
