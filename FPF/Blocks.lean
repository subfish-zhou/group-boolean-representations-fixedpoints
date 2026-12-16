import FPF.Gluing

/-!
# A binary test for the external parameters

Split the exterior into its partially filled blocks and its collection
of full blocks. Holding the partial part fixed, color the pointed subsets
of the remaining blocks by induction on the degree. The partial part is
matched by re-rooting in one of its blocks, decreasing its size strictly.
No bound on a subgroup chain or classification of simple groups is used.
-/

open scoped Pointwise
open Equiv

namespace FPF.Partition
open Transport
universe u
variable {V : Type u} {G : Subgroup (Perm V)} (P : Partition G)

/-- The permutation of subsets, used also on families of blocks. -/
private def onSets : Perm V →* Perm (Set V) := MulAction.toPermHom _ _

private theorem acting (σ : Perm V) (A : Set V) : onSets σ A = σ • A := rfl

private def mixed (B : Set V) : Set V := {y | y ∈ B ∧ ¬ P.cell y ⊆ B}

private def full (B : Set V) : Set (Set V) := {T | T ∈ Set.range P.cell ∧ T ⊆ B}

private def rest (E : Set V) : Set (Set V) := {T | T ∈ Set.range P.cell ∧ Miss E T}

variable {P} {σ : Perm V} {E B T : Set V}

private theorem rng_map (h : P.Maps σ) (T : Set V) :
    σ • T ∈ Set.range P.cell ↔ T ∈ Set.range P.cell := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨x,MulAction.injective σ ((h x).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨σ y,(h y).symm⟩

private theorem mixed_map (h : P.Maps σ) (B : Set V) :
    σ • P.mixed B = P.mixed (σ • B) := by
  ext y
  obtain ⟨x,rfl⟩ := σ.surjective y
  have hx : σ x ∈ σ • P.mixed B ↔ x ∈ P.mixed B := Set.smul_mem_smul_set_iff
  have hy : σ x ∈ σ • B ↔ x ∈ B := Set.smul_mem_smul_set_iff
  rw [hx]
  simp only [mixed,Set.mem_ofPred_eq,hy,← h x,Set.smul_set_subset_smul_set_iff]

private theorem full_map (h : P.Maps σ) (B : Set V) :
    onSets σ • P.full B = P.full (σ • B) := by
  ext U
  obtain ⟨T,rfl⟩ := (onSets σ).surjective U
  have hx : onSets σ T ∈ onSets σ • P.full B ↔ T ∈ P.full B := Set.smul_mem_smul_set_iff
  rw [hx]
  simp only [acting,full,Set.mem_ofPred_eq,rng_map h,Set.smul_set_subset_smul_set_iff]

private theorem rest_map (h : P.Maps σ) (E : Set V) :
    onSets σ • P.rest E = P.rest (σ • E) := by
  ext U
  obtain ⟨T,rfl⟩ := (onSets σ).surjective U
  have hx : onSets σ T ∈ onSets σ • P.rest E ↔ T ∈ P.rest E := Set.smul_mem_smul_set_iff
  rw [hx]
  simp only [acting,rest,Set.mem_ofPred_eq,rng_map h,miss_to]

variable (P)

private theorem split (B : Set V) :
    P.mixed B ∪ ⋃₀ P.full B = B := by
  ext y
  constructor
  · rintro (h | ⟨T,hT,hy⟩)
    · exact h.1
    exact hT.2 hy
  · intro hy
    by_cases h : P.cell y ⊆ B
    · exact Or.inr ⟨P.cell y,⟨Set.mem_range_self y,h⟩,P.own y⟩
    exact Or.inl ⟨hy,h⟩

private theorem full_sub (B : Set V) : P.full B ⊆ P.rest (P.mixed B) := by
  rintro T ⟨⟨x,rfl⟩,h⟩
  refine ⟨Set.mem_range_self x,fun y hy hm => hy.2 ?_⟩
  rwa [(P.same x y).mp hm]

private theorem full_empty {B : Set V} (h : B ⊆ P.mixed B) : P.full B = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨x,rfl⟩,he⟩
  exact (h (he (P.own x))).2 he

private theorem assemble (σ : Perm V) (B : Set V) :
    σ • P.mixed B ∪ ⋃₀ (onSets σ • P.full B) = σ • B := by
  have h : σ • (⋃₀ P.full B) = ⋃₀ (onSets σ • P.full B) := Set.image_sUnion
  rw [← h,← Set.smul_set_union, P.split]

/-- An arrow on the remaining blocks must lift to a single group
element sending one specified partial subset to the other. -/
private def links : Arrows P.rest where
  hom E F s := ∃ g ∈ G, g • E = F ∧ onSets g = s
  dom := by
    rintro E F s ⟨g,hg,rfl,rfl⟩
    exact rest_map (P.stable g hg) E
  refl E := ⟨1,G.one_mem,one_smul _ _,map_one _⟩
  comp := by
    rintro E F H s t ⟨g,hg,rfl,rfl⟩ ⟨k,hk,rfl,rfl⟩
    exact ⟨g*k,G.mul_mem hg hk,mul_smul _ _ _,map_mul _ _ _⟩
  inv := by
    rintro E F s ⟨g,hg,rfl,rfl⟩
    exact ⟨g⁻¹,G.inv_mem hg,inv_smul_smul _ _,map_inv _ _⟩

variable {P} {c : Paint (Set V) (Set V)}

private theorem of_miss (x : V) (hm : Miss B (P.cell x)) :
    P.cell x ∈ P.rest (P.mixed B) ∧ P.cell x ∉ P.full B :=
  ⟨⟨Set.mem_range_self x,fun y hy => hm y hy.1⟩,fun he => hm x (he.2 (P.own x)) (P.own x)⟩

private def topBit (P : Partition G) (c : Paint (Set V) (Set V)) (T B : Set V) : Prop :=
  c (P.mixed B) (P.full B) T

private def topSignal (hc : Coherent P.links c)
    (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x) : P.Signal where
  bit := topBit P c
  zero x := by
    rw [topBit,P.full_empty (B := ∅) (Set.empty_subset _)]
    exact hc.base _ _
  send g hg x B hm := by
    have h : P.links.hom (P.mixed B) (P.mixed (g • B)) (onSets g) :=
      ⟨g,hg,mixed_map (P.stable g hg) B,rfl⟩
    have h₀ := of_miss x hm
    have k := hc.send h _ (P.full_sub B) _ h₀.1 h₀.2
    rwa [full_map (P.stable g hg),acting,P.stable g hg] at k
  mark x y := y ∈ P.cell x
  invariant g hg x y _ := mem_to (P.stable g hg x) y
  singleton x y h := by
    obtain ⟨w,hw,hw'⟩ := big y
    have ha : {y} ⊆ P.mixed {y} := by
      apply Set.singleton_subset_iff.mpr
      exact ⟨Set.mem_singleton _,fun hh => hw' (Set.mem_singleton_iff.mp (hh hw))⟩
    rw [topBit,P.full_empty ha]
    exact iff_of_false (hc.base _ _) h
  recover σ hm x := by
    ext z
    obtain ⟨y,rfl⟩ := σ.surjective z
    rw [show σ y ∈ σ • P.cell x ↔ y ∈ P.cell x from Set.smul_mem_smul_set_iff]
    by_cases he : y = x
    · rw [he]
      exact iff_of_true (P.own _) (P.own _)
    exact (hm _ _ he).symm

private theorem unmix (P : Partition G) (E : Set V)
    (he : ∀ y ∈ E, ¬P.cell y ⊆ E)
    (U : Set (Set V)) (hu : U ⊆ P.rest E) :
    P.mixed (E ∪ ⋃₀ U) = E ∧ P.full (E ∪ ⋃₀ U) = U ∧
      ∀ x, P.cell x ∈ P.rest E → P.cell x ∉ U → Miss (E ∪ ⋃₀ U) (P.cell x) := by
  have mem (y : V) : y ∈ ⋃₀ U ↔ P.cell y ∈ U := by
    constructor
    · rintro ⟨T,hT,h⟩
      obtain ⟨x,rfl⟩ := (hu hT).1
      rwa [(P.same x y).mp h]
    · exact fun h => ⟨P.cell y,h,P.own y⟩
  have all (y : V) : P.cell y ⊆ E ∪ ⋃₀ U ↔ P.cell y ∈ U := by
    constructor
    · intro h
      by_contra hn
      apply he y ((h (P.own y)).resolve_right ((mem y).not.mpr hn))
      intro z hz
      exact (h hz).resolve_right (fun k => hn (((P.same y z).mp hz) ▸ (mem z).mp k))
    · exact fun h z hz => Or.inr ⟨P.cell y,h,hz⟩
  refine ⟨?_,?_,?_⟩
  · ext y
    constructor
    · exact fun h => h.1.resolve_right (fun k => h.2 ((all y).mpr ((mem y).mp k)))
    · exact fun h => ⟨Or.inl h,fun k => (hu ((all y).mp k)).2 y h (P.own y)⟩
  · ext T
    constructor
    · rintro ⟨⟨y,rfl⟩,h⟩
      exact (all y).mp h
    · intro h
      obtain ⟨y,rfl⟩ := (hu h).1
      exact ⟨Set.mem_range_self _,(all y).mpr h⟩
  · rintro x hx hx' y (hy | hy) hy'
    · exact hx.2 y hy hy'
    exact hx' (((P.same x y).mp hy') ▸ (mem y).mp hy)

/-- Tests of the union of the mixed blocks with arbitrary full blocks
recover a test on *every* pointed subset of the untouched blocks. -/
private theorem rest_iso (hc : Coherent P.links c)
    (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x) (hm : P.Maps σ)
    (hs : (topSignal hc big).Keeps σ)
    (E : Set V) (he : ∀ y ∈ E, ¬P.cell y ⊆ E) :
    Iso P.rest c E (σ • E) (onSets σ) := by
  intro U hu T ht hT
  obtain ⟨x,rfl⟩ := ht.1
  obtain ⟨h₁,h₂,h₃⟩ := unmix P E he U hu
  have k := hs x _ (h₃ x ht hT)
  change topBit P c (P.cell (σ x)) (σ • (E ∪ ⋃₀ U)) ↔ topBit P c (P.cell x) (E ∪ ⋃₀ U) at k
  simp only [topBit,← mixed_map hm,← full_map hm,h₁,h₂,← hm x] at k
  exact k

private theorem link_of_mixed (hc : Coherent P.links c)
    (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x) (hm : P.Maps σ)
    (hs : (topSignal hc big).Keeps σ)
    (x : V) (B : Set V) (hb : Miss B (P.cell x))
    (link : ∃ g ∈ G, g • P.mixed B = σ • P.mixed B) : P.Linked σ x B := by
  obtain ⟨g,hg,e⟩ := link
  have k : P.links.hom (P.mixed B) (σ • P.mixed B) (onSets g) := ⟨g,hg,e,rfl⟩
  have he : ∀ y ∈ P.mixed B, ¬P.cell y ⊆ P.mixed B :=
    fun _ hy h => hy.2 (fun _ h' => (h h').1)
  have hf := of_miss x hb
  obtain ⟨t,⟨a,ha,hA,rfl⟩,hU,ht⟩ := hc.read (rest_map hm (P.mixed B)) ⟨_,k⟩
    (rest_iso hc big hm hs _ he) _ (P.full_sub B) _ hf.1 hf.2
  refine ⟨a,ha,ht.trans (hm x),?_⟩
  exact (P.assemble a B).symm.trans (by rw [hA,hU,P.assemble])

/-- Re-root at an unchosen point of a partial block, apply the slice test
there, and forget the new mark. The smaller exterior omits a nonempty set. -/
private theorem top_complete [Finite V] (hc : Coherent P.links c)
    (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x) :
    (topSignal hc big).Complete := by
  intro σ hm hs read
  suffices claim : ∀ n, ∀ B : Set V, B.ncard = n → ∀ x, Miss B (P.cell x) → P.Linked σ x B by
    exact fun x B => claim _ B rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hB x hb
    apply link_of_mixed hc big hm hs x B hb
    by_cases he : P.mixed B = ∅
    · exact ⟨1,G.one_mem,by simp [he]⟩
    obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hy.2
    have eq := (P.same y z).mp hz
    let E := P.mixed B \ P.cell z
    have hlt : E.ncard < n := by
      rw [← hB]
      refine Set.ncard_lt_ncard ?_
      refine (Set.ssubset_iff_of_subset (fun i hi => hi.1.1)).mpr ⟨y,hy.1,fun h => h.2 ?_⟩
      rw [eq]
      exact P.own y
    have hd : Miss E (P.cell z) := fun _ h => h.2
    have q := read z E hd (ih _ hlt E rfl z hd) (P.mixed B ∩ P.cell z)
      Set.inter_subset_right (fun h => hz' h.1.1)
    unfold E at q
    rw [Set.inter_union_sdiff] at q
    obtain ⟨a,ha,hA,-⟩ := q
    exact ⟨a,ha,hA⟩

/-- The group induced on the blocks is arbitrary. Both the blocks and
the collection of untouched blocks have smaller degree. -/
theorem marked [Finite V] [Nonempty V] (P : Partition G)
    (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x) (ih : Smaller.{u} (Nat.card V)) :
    Marked G (fun x y => y ∈ P.cell x) := by
  have hr : (Set.range P.cell).ncard < Nat.card V := by
    rw [← Nat.card_coe_set_eq]
    by_contra! hle
    have inj := (Set.rangeFactorization_surjective (f := P.cell)).bijective_of_nat_card_le hle
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨y,hy,hy'⟩ := big x
    exact hy' (inj.1 (Subtype.ext ((P.same x y).mp hy)))
  obtain ⟨c,hc⟩ := coherent P.links ih (fun _ =>
    lt_of_le_of_lt (Set.ncard_mono (fun _ h => h.1)) hr)
  exact (topSignal hc big).marked ih (top_complete hc big)

end FPF.Partition
