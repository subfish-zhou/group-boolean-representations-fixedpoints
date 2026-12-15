import NONO.Main

/-!
# The least number of fixed points of a NONO representative

From an exact FPF representative we attain the minimum with one common
symmetry moving all fixed points. The lower bound needs no FPF input.
-/

open scoped Pointwise
open MulAction PermGroupBoolean

namespace BooleanFixedPointSymmetry
namespace SetModel

variable {V : Type*} [Fintype V] {G : Subgroup (Equiv.Perm V)}

/-- Minimality is among orbits on states moved by at least one symmetry. -/
def Shortest (G : Subgroup (Equiv.Perm V)) (a : Set V) : Prop :=
  a ∉ Full G ∧ ∀ x : Set V, x ∉ Full G → Nat.card (orbit G a) ≤ Nat.card (orbit G x)

theorem exists_shortest (hG : G ≠ ⊥) : ∃ a, Shortest G a := by
  classical
  obtain ⟨x, hx⟩ := moved_state hG
  let s := (Finset.univ : Finset (Set V)).filter (fun y => y ∉ Full G)
  have hm (y : Set V) : y ∈ s ↔ y ∉ Full G := by simp [s]
  have hs : s.Nonempty := ⟨x, (hm x).mpr (full_iff_stabilizer.not.mpr hx)⟩
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun y => Nat.card (orbit G y)) hs
  exact ⟨a, (hm a).mp ha, fun y hy => hmin _ ((hm y).mpr hy)⟩

theorem Shortest.maximal {a : Set V} (h : Shortest G a) (x : Set V)
    (hle : stabilizer G a ≤ stabilizer G x) (hx : stabilizer G x ≠ ⊤) :
    stabilizer G x = stabilizer G a := by
  have size (y : Set V) :
      Nat.card (orbit G y) * Nat.card (stabilizer G y) = Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup G y)
  have : Nonempty (orbit G a) := ⟨a, mem_orbit_self a⟩
  have hpos : 0 < Nat.card (orbit G a) := Nat.card_pos
  have hsmall := h.2 x (full_iff_stabilizer.not.mpr hx)
  refine (Subgroup.eq_of_le_of_card_ge hle (Nat.le_of_mul_le_mul_left ?_ hpos)).symm
  calc
    _ ≤ Nat.card (orbit G x) * Nat.card (stabilizer G x) := Nat.mul_le_mul_right _ hsmall
    _ = _ := (size x).trans (size a).symm

/-- A set-table version of the sharp lower bound. -/
theorem Shortest.lower {a : Set V} (h : Shortest G a)
    {f : Set V → Set V} (hf : Aut f = G) (hex : ∃ x, f x = x)
    (hout : ∀ x, f x = x → x ∉ Full G) :
    Nat.card (orbit G a) ≤ Nat.card {x : Set V // f x = x} := by
  obtain ⟨x, hx⟩ := hex
  have sub : orbit G x ⊆ {z : Set V | f z = z} := by
    rintro _ ⟨g, rfl⟩
    exact (fixed_smul_iff (show (g : Equiv.Perm V) ∈ Aut f by rw [hf]; exact g.property) x).mpr hx
  exact (h.2 x (hout x hx)).trans
    (Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub))

end SetModel

open SetModel
/-- The Burnside count identifies the cardinality of all pairs (g,x)
with g • x = x in a transitive action with the order of the group.
If each g fixed a point, projection to g would be bijective, contradicting
the fiber over the identity. -/
theorem derangement (H X : Type*) [Group H] [Finite H] [MulAction H X]
    [IsPretransitive H X] [Nontrivial X] :
    ∃ g : H, ∀ x : X, g • x ≠ x := by
  classical
  let P := Σ g : H, fixedBy X g
  let p : P → H := Sigma.fst
  obtain ⟨uq⟩ := (pretransitive_iff_unique_quotient_of_nonempty H X).mp inferInstance
  let e : P ≃ H := (sigmaFixedByEquivOrbitsProdGroup H X).trans (Equiv.uniqueProd _ _)
  let _ : Finite P := Finite.of_equiv H e.symm
  by_contra! hn
  have hs : Function.Surjective p := by
    intro g
    obtain ⟨x,hx⟩ := hn g
    exact ⟨⟨g, x, mem_fixedBy.mpr hx⟩, rfl⟩
  have inj := (hs.bijective_of_nat_card_le (Nat.card_congr e).le).1
  let i : X → P := fun x => ⟨1, x, mem_fixedBy.mpr (one_smul H x)⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  exact hxy (congrArg (fun z : P => z.2.val) (inj (a₁ := i x) (a₂ := i y) rfl))

theorem derange_orbit {V : Type*} [Finite V] {G : Subgroup (Equiv.Perm V)}
    {a : Set V} (ha : a ∉ Full G) :
    ∃ σ ∈ G, ∀ y ∈ orbit G a, σ • y ≠ y := by
  classical
  have hn : ¬ ∀ σ ∈ G, σ • a = a := ha
  push Not at hn
  obtain ⟨s, hs, hne⟩ := hn
  let t : G := ⟨s,hs⟩
  let _ : Nontrivial (orbit G a) :=
    ⟨⟨⟨t • a, mem_orbit a t⟩, ⟨a, mem_orbit_self a⟩, fun e => hne (congrArg Subtype.val e)⟩⟩
  obtain ⟨g,hg⟩ := derangement G (orbit G a)
  exact ⟨g, g.property, fun y hy h => hg ⟨y, hy⟩ (Subtype.ext h)⟩

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}

/-- A uniform symmetry for a whole family, transferred to Boolean strings.
The inverse appears because strings use the right action. -/
theorem uniform_iff {f : BoolSeq n → BoolSeq n} (hs : Sym f = G)
    {F : Set (Set (Fin n))} (he : ∀ x, f x = x ↔ stateSetEquiv x ∈ F) :
    SymmetryBreakingFixedPointType f ↔
      F.Nonempty ∧ ∃ σ ∈ G, ∀ y ∈ F, σ • y ≠ y := by
  constructor
  · rintro ⟨⟨x,hx⟩, σ, hσ, -, hm⟩
    refine ⟨⟨_, (he _).mp hx⟩, σ⁻¹, G.inv_mem (hs ▸ hσ), ?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := stateSetEquiv.surjective y
    rw [← stateSet_rightAct]
    exact stateSetEquiv.injective.ne (hm z ((he z).mpr hy))
  · rintro ⟨⟨a,ha⟩, σ, hσ, hm⟩
    have hne : σ ≠ 1 := by
      rintro rfl
      exact hm a ha (one_smul _ _)
    refine ⟨⟨stateSetEquiv.symm a, (he _).mpr ?_⟩, σ⁻¹, ?_, inv_ne_one.mpr hne, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rw [hs]
      exact G.inv_mem hσ
    · intro x hx hfix
      apply hm _ ((he x).mp hx)
      simpa only [stateSet_rightAct, inv_inv] using congrArg stateSetEquiv hfix

theorem uniform_of_orbit {f : BoolSeq n → BoolSeq n} (hs : Sym f = G)
    {a : Set (Fin n)} (ha : a ∉ Full G)
    (he : ∀ x, f x = x ↔ stateSetEquiv x ∈ orbit G a) :
    SymmetryBreakingFixedPointType f :=
  (uniform_iff hs he).mpr ⟨⟨a,mem_orbit_self a⟩, derange_orbit ha⟩

theorem strong_implies_pointwise (h : SymmetryBreakingFixedPointRepresentable G) :
    PointwiseSymmetryBreakingFixedPointRepresentable G := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf,hm.to_pointwise⟩

/-- Existence with a prescribed orbit, in the original right-action Boolean model. -/
theorem fpf_to_prescribed_pointwise_nono [NeZero n] (hfpf : FixedPointFreeRepresentable G)
    (a : Set (Fin n)) (ha : a ∉ Full G)
    (hmax : ∀ x : Set (Fin n), stabilizer G a ≤ stabilizer G x →
      stabilizer G x ≠ ⊤ → stabilizer G x = stabilizer G a) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = G ∧ PointwiseSymmetryBreakingFixedPointType h ∧
      ∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G a := by
  classical
  obtain ⟨f, hf, hfree⟩ := hfpf
  have hp := full_iff_stabilizer.not.mp ha
  let data : Stabilizers.MaximalData G (Fin n) := ⟨_, a, rfl, hp, hmax⟩
  have hf' : ∀ x, toSetFunction f x ≠ x := by
    intro x
    obtain ⟨b, rfl⟩ := stateSetEquiv.surjective x
    rw [toSetFunction_apply]
    exact stateSetEquiv.injective.ne (hfree b)
  obtain ⟨u, hu, hfix⟩ := prescribed_orbit data
    ⟨toSetFunction f, by rw [aut_toSetFunction, hf], hf'⟩
  let h := toBoolFunction u
  have hs : Sym h = G := (sym_toBoolFunction u).trans hu
  have he (x : BoolSeq n) : h x = x ↔ stateSetEquiv x ∈ orbit G a := by
    rw [← stateSetEquiv.injective.eq_iff (a := h x) (b := x)]
    simpa only [h, toBoolFunction, Equiv.apply_symm_apply] using hfix (stateSetEquiv x)
  refine ⟨h, hs, (PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed hs).mpr ?_, he⟩
  constructor
  · refine ⟨stateSetEquiv.symm a, (he _).mpr ?_⟩
    rw [Equiv.apply_symm_apply]
    exact mem_orbit_self _
  · intro x hx hfull
    exact region_not_full hp (OrbitCycle.orbit_subset_region a ((he _).mp hx))
      (full_stateSet.mp hfull)

/-- The prescribed-orbit construction satisfies the strong NONO quantifier
once a derangement of the chosen transitive orbit is supplied. -/
theorem fpf_to_strong_prescribed_nono [NeZero n]
    (hfpf : FixedPointFreeRepresentable G) (a : Set (Fin n)) (ha : a ∉ Full G)
    (hmax : ∀ x : Set (Fin n), stabilizer G a ≤ stabilizer G x →
      stabilizer G x ≠ ⊤ → stabilizer G x = stabilizer G a)
    (hder : ∃ σ : Equiv.Perm (Fin n), σ ∈ G ∧ σ ≠ 1 ∧
      ∀ x : Set (Fin n), x ∈ orbit G a → σ⁻¹ • x ≠ x) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = G ∧ SymmetryBreakingFixedPointType h ∧
      ∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G a := by
  obtain ⟨h, hs, hn, he⟩ := fpf_to_prescribed_pointwise_nono hfpf a ha hmax
  obtain ⟨hfix, _hmove⟩ := hn
  obtain ⟨σ, hσG, hσne, hσmove⟩ := hder
  refine ⟨h, hs, ⟨hfix, σ, ?_, hσne, ?_⟩, he⟩
  · rw [hs]
    exact hσG
  · intro x hx
    have hset : stateSetEquiv x ∈ orbit G a := (he x).mp hx
    have := hσmove (stateSetEquiv x) hset
    intro heq
    have hstate : stateSetEquiv (x.rightAct σ) = stateSetEquiv x :=
      congrArg stateSetEquiv heq
    rw [stateSet_rightAct] at hstate
    exact this hstate

theorem shortest_pointwise_nono [NeZero n] (hfpf : FixedPointFreeRepresentable G)
    {a : Set (Fin n)} (ha : Shortest G a) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = G ∧ PointwiseSymmetryBreakingFixedPointType h ∧
      (∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G a) ∧
      Nat.card {x // h x = x} = Nat.card (orbit G a) := by
  obtain ⟨h, hs, hn, he⟩ := fpf_to_prescribed_pointwise_nono hfpf a ha.1 ha.maximal
  refine ⟨h, hs, hn, he, Nat.card_congr ?_⟩
  exact stateSetEquiv.subtypeEquiv he

/-- The finite orbit supplies the required common derangement. -/
theorem fpf_to_prescribed_nono [NeZero n] (hfpf : FixedPointFreeRepresentable G)
    (a : Set (Fin n)) (ha : a ∉ Full G)
    (hmax : ∀ x : Set (Fin n), stabilizer G a ≤ stabilizer G x →
      stabilizer G x ≠ ⊤ → stabilizer G x = stabilizer G a) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = G ∧ SymmetryBreakingFixedPointType h ∧
      ∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G a := by
  obtain ⟨h, hs, -, he⟩ := fpf_to_prescribed_pointwise_nono hfpf a ha hmax
  exact ⟨h, hs, uniform_of_orbit hs ha he, he⟩

theorem shortest_nono [NeZero n] (hfpf : FixedPointFreeRepresentable G)
    {a : Set (Fin n)} (ha : Shortest G a) :
    ∃ h : BoolSeq n → BoolSeq n, Sym h = G ∧ SymmetryBreakingFixedPointType h ∧
      (∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G a) ∧
      Nat.card {x // h x = x} = Nat.card (orbit G a) := by
  obtain ⟨h, hs, hn, he⟩ := fpf_to_prescribed_nono hfpf a ha.1 ha.maximal
  refine ⟨h, hs, hn, he, Nat.card_congr ?_⟩
  exact stateSetEquiv.subtypeEquiv he

/-- Every NONO table has at least as many fixed points as a shortest moved orbit.
The orbit itself may be prescribed in shortest_nono. -/
theorem pointwise_nono_lower_bound {a : Set (Fin n)} (ha : Shortest G a)
    {h : BoolSeq n → BoolSeq n} (hs : Sym h = G) (hn : PointwiseSymmetryBreakingFixedPointType h) :
    Nat.card (orbit G a) ≤ Nat.card {x // h x = x} := by
  obtain ⟨⟨x, hx⟩, hmove⟩ :=
    (PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed hs).mp hn
  have he (y : BoolSeq n) : h y = y ↔ toSetFunction h (stateSetEquiv y) = stateSetEquiv y := by
    rw [toSetFunction_apply, stateSetEquiv.injective.eq_iff]
  have hc : Nat.card {x // h x = x} =
      Nat.card {x : Set (Fin n) // toSetFunction h x = x} :=
    Nat.card_congr (stateSetEquiv.subtypeEquiv he)
  rw [hc]
  apply ha.lower ((aut_toSetFunction h).trans hs) ⟨_, (he _).mp hx⟩
  intro z hz
  obtain ⟨y, rfl⟩ := stateSetEquiv.surjective z
  exact full_stateSet.not.mp (hmove _ ((he y).mpr hz))

/-- Equality in the lower bound characterizes the fixed-point set, even
without first producing an FPF representative. -/
theorem pointwise_equality_iff_shortest_orbit {a : Set (Fin n)} (ha : Shortest G a)
    {h : BoolSeq n → BoolSeq n} (hs : Sym h = G) (hn : PointwiseSymmetryBreakingFixedPointType h) :
    Nat.card {x // h x = x} = Nat.card (orbit G a) ↔
      ∃ b : Set (Fin n), Shortest G b ∧ ∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G b := by
  constructor
  · intro he
    obtain ⟨⟨x, hx⟩, hmove⟩ :=
      (PointwiseSymmetryBreakingFixedPointType_iff_fix_disjoint_fullyFixed hs).mp hn
    let b := stateSetEquiv x
    have hb : b ∉ Full G := full_stateSet.not.mp (hmove _ hx)
    have hsub (y : BoolSeq n) (hy : stateSetEquiv y ∈ orbit G b) : h y = y := by
      obtain ⟨g, hg⟩ := hy
      change (g : Equiv.Perm (Fin n)) • stateSetEquiv x = stateSetEquiv y at hg
      have hge : ↑g ∈ Sym h := by rw [hs]; exact g.property
      have hy' : x.rightAct (g : Equiv.Perm (Fin n))⁻¹ = y := by
        apply stateSetEquiv.injective
        rwa [stateSet_rightAct, inv_inv]
      rw [← hy', (Sym h).inv_mem hge x, hx]
    let i : orbit G b → {z // h z = z} := fun y =>
      ⟨stateSetEquiv.symm y, hsub _ (by rw [Equiv.apply_symm_apply]; exact y.property)⟩
    have hi : Function.Injective i := by
      intro v w e
      exact Subtype.ext (stateSetEquiv.symm.injective (congrArg Subtype.val e))
    have hc := Nat.card_le_card_of_injective i hi
    have hon := hi.bijective_of_nat_card_le (he.le.trans (ha.2 b hb))
    refine ⟨b, ⟨hb, fun y hy => hc.trans (he.le.trans (ha.2 y hy))⟩, fun y => ⟨?_, hsub y⟩⟩
    intro hy
    obtain ⟨v, hv⟩ := hon.2 ⟨y, hy⟩
    have hv' : stateSetEquiv.symm v = y := congrArg Subtype.val hv
    rw [← hv', Equiv.apply_symm_apply]
    exact v.property
  · rintro ⟨b, hb, hfix⟩
    exact (Nat.card_congr (stateSetEquiv.subtypeEquiv hfix)).trans
      (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))

theorem nono_lower_bound {a : Set (Fin n)} (ha : Shortest G a)
    {h : BoolSeq n → BoolSeq n} (hs : Sym h = G) (hn : SymmetryBreakingFixedPointType h) :
    Nat.card (orbit G a) ≤ Nat.card {x // h x = x} :=
  pointwise_nono_lower_bound ha hs hn.to_pointwise

theorem equality_iff_shortest_orbit {a : Set (Fin n)} (ha : Shortest G a)
    {h : BoolSeq n → BoolSeq n} (hs : Sym h = G) (hn : SymmetryBreakingFixedPointType h) :
    Nat.card {x // h x = x} = Nat.card (orbit G a) ↔
      ∃ b : Set (Fin n), Shortest G b ∧ ∀ x, h x = x ↔ stateSetEquiv x ∈ orbit G b :=
  pointwise_equality_iff_shortest_orbit ha hs hn.to_pointwise

/-- A single symmetry moves every fixed point of the constructed table. -/
theorem fpf_to_nono [NeZero n] (hG : G ≠ ⊥) (hfpf : FixedPointFreeRepresentable G) :
    SymmetryBreakingFixedPointRepresentable G := by
  obtain ⟨a, ha⟩ := exists_shortest hG
  obtain ⟨h, hs, hn, -⟩ := shortest_nono hfpf ha
  exact ⟨h, hs, hn⟩

alias strong_nono_lower_bound := nono_lower_bound
alias strong_equality_iff_shortest_orbit := equality_iff_shortest_orbit

end BooleanFixedPointSymmetry
