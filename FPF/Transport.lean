import FPF.Binary

/-!
# Transport of binary colorings

A normalized coloring has value zero whenever the unmarked set is empty.
It detects the pointed orbits of a group, even if the group is not closed.
We transport normalized colorings between slices of varying domains.
-/

open scoped Pointwise
open Equiv

namespace FPF

universe u v
variable {V : Type u} {G : Subgroup (Perm V)}

def Detects (G : Subgroup (Perm V)) (c : Set V → V → Prop) : Prop :=
  (∀ x, ¬c ∅ x) ∧
    (∀ g ∈ G, KeepsBinary c g) ∧
    ∀ σ, KeepsBinary c σ → ∀ A : Set V, ∀ x ∉ A, ∃ g ∈ G, g • A = σ • A ∧ g x = σ x

/-- A test on the pointed subsets of the given set of coordinates. -/
def Tests (G : Subgroup (Perm V)) : Prop := ∃ c, Detects G c

/-- The value on singleton inputs is retained for the count. -/
def Marked (G : Subgroup (Perm V)) (mark : V → V → Prop) : Prop :=
  ∃ c, Detects G c ∧ ∀ x y, c {y} x ↔ mark x y

theorem Marked.tests {mark : V → V → Prop} (ht : Marked G mark) : Tests G := by
  obtain ⟨c,hc,-⟩ := ht
  exact ⟨c,hc⟩

theorem Detects.exact {c : Set V → V → Prop} (ht : Detects G c) (hG : Closed G) :
    ∀ σ, KeepsBinary c σ ↔ σ ∈ G := by
  obtain ⟨-,hc,h⟩ := ht
  refine fun σ => ⟨fun hs => hG σ ?_, hc σ⟩
  intro A x
  by_cases hx : x ∈ A
  · obtain ⟨g,hg,he,he'⟩ := h σ hs (A \ {x}) x (by simp)
    refine ⟨g,hg,?_,he'.symm⟩
    have hh : A = (A \ {x}) ∪ {x} := by ext; simp; grind
    calc
      _ = σ • ((A \ {x}) ∪ {x}) := by rw [← hh]
      _ = g • ((A \ {x}) ∪ {x}) := by
        simp only [Set.smul_set_union, Set.smul_set_singleton, Perm.smul_def, he, he']
      _ = g • A := by rw [← hh]
  · obtain ⟨g,hg,he,he'⟩ := h σ hs A x hx
    exact ⟨g,hg,he.symm,he'.symm⟩

theorem Tests.binary (ht : Tests G) (hG : Closed G) : Binary G := by
  obtain ⟨c,hc⟩ := ht
  exact ⟨c,hc.exact hG⟩

/-- The induction hypothesis, for sets of strictly smaller size. -/
def Smaller (n : ℕ) : Prop := ∀ {X : Type u} [Finite X], Nat.card X < n →
  ∀ H : Subgroup (Perm X), Tests H

namespace Transport

variable {Z : Type v} {n : ℕ} {D : Z → Set V}

/-- Arrows between slices. A permutation on the ambient set need only
match the indicated domains. Several arrows may induce the same map there. -/
structure Arrows (D : Z → Set V) where
  hom : Z → Z → Perm V → Prop
  dom : ∀ {z w σ}, hom z w σ → σ • D z = D w
  refl : ∀ z, hom z z 1
  comp : ∀ {z w u σ τ}, hom w u τ → hom z w σ → hom z u (τ * σ)
  inv : ∀ {z w σ}, hom z w σ → hom w z σ⁻¹

abbrev Paint (Z : Type v) (V : Type u) := Z → Set V → V → Prop

def Iso (D : Z → Set V) (c : Paint Z V) (z w : Z) (σ : Perm V) : Prop :=
  ∀ A ⊆ D z, ∀ x ∈ D z, x ∉ A → (c w (σ • A) (σ x) ↔ c z A x)

structure Coherent (R : Arrows D) (c : Paint Z V) : Prop where
  base : ∀ z x, ¬c z ∅ x
  send : ∀ {z w σ}, R.hom z w σ → Iso D c z w σ
  read : ∀ {z w σ}, σ • D z = D w → (∃ g, R.hom z w g) → Iso D c z w σ →
    ∀ A ⊆ D z, ∀ x ∈ D z, x ∉ A →
    ∃ g, R.hom z w g ∧ g • A = σ • A ∧ g x = σ x

variable {S T : Set V} {σ τ : Perm V}

theorem mem_to (hs : σ • S = T) (x : V) : σ x ∈ T ↔ x ∈ S := by
  rw [← hs]
  exact Set.smul_mem_smul_set_iff

theorem sub_to (hs : σ • S = T) {A : Set V} (ha : A ⊆ S) : σ • A ⊆ T := by
  rw [← hs]
  exact Set.smul_set_subset_smul_set_iff.mpr ha

/-- Restrict arrows fixing a slice to its actual coordinate set. -/
private def localGroup (R : Arrows D) (z : Z) : Subgroup (Perm (D z)) where
  carrier := {s | ∃ g, R.hom z z g ∧ ∀ x : D z, (s x : V) = g x}
  one_mem' := ⟨1,R.refl z,fun _ => rfl⟩
  mul_mem' := by
    rintro s t ⟨g,hg,hs⟩ ⟨k,hk,ht⟩
    refine ⟨g*k,R.comp hg hk,fun x => ?_⟩
    rw [Perm.mul_apply, hs, ht, Perm.mul_apply]
  inv_mem' := by
    rintro s ⟨g,hg,hs⟩
    refine ⟨g⁻¹,R.inv hg,fun x => ?_⟩
    apply g.injective
    rw [← hs, Perm.inv_def, Perm.inv_def, apply_symm_apply, apply_symm_apply]

private def restrict (hs : σ • S = S) : Perm S :=
  σ.subtypePerm (p := fun x => x ∈ S) (mem_to hs)

private theorem restrict_sub {s : Perm S}
    (he : ∀ x : S, (s x : V) = σ x) (A : Set V) :
    s • ((Subtype.val : S → V) ⁻¹' A) = (Subtype.val : S → V) ⁻¹' (σ • A) := by
  ext y
  obtain ⟨x,rfl⟩ := s.surjective y
  have ht : s x ∈ s • ((Subtype.val : S → V) ⁻¹' A) ↔ (x : V) ∈ A :=
    Set.smul_mem_smul_set_iff
  rw [ht, Set.mem_preimage, he]
  exact Set.smul_mem_smul_set_iff.symm

private theorem local_code (R : Arrows D) (z : Z) (h : Tests (localGroup R z)) :
    ∃ c : Set V → V → Prop, (∀ x, ¬c ∅ x) ∧
    (∀ g, R.hom z z g → ∀ A ⊆ D z, ∀ x ∈ D z, x ∉ A → (c (g • A) (g x) ↔ c A x)) ∧
    (∀ σ : Perm V, σ • D z = D z →
      (∀ A ⊆ D z, ∀ x ∈ D z, x ∉ A → (c (σ • A) (σ x) ↔ c A x)) →
      ∀ A ⊆ D z, ∀ x ∈ D z, x ∉ A →
      ∃ g, R.hom z z g ∧ g • A = σ • A ∧ g x = σ x) := by
  obtain ⟨c,h₀,hc,hr⟩ := h
  let f (A : Set V) (x : V) := ∃ hx : x ∈ D z, c (Subtype.val ⁻¹' A) ⟨x,hx⟩
  have app (A : Set V) (x : D z) : f A x ↔ c (Subtype.val ⁻¹' A) x :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨x.property,h⟩⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro x ⟨hx,hx'⟩
    exact h₀ ⟨x,hx⟩ hx'
  · intro g hg A _ x hx hn
    let s := restrict (R.dom hg)
    have hsg : ∀ x : D z, (s x : V) = g x := fun _ => rfl
    have h := hc s ⟨g,hg,hsg⟩ (Subtype.val ⁻¹' A) ⟨x,hx⟩ hn
    rw [restrict_sub hsg] at h
    exact (app _ (s ⟨x,hx⟩)).trans (h.trans (app _ ⟨x,hx⟩).symm)
  · intro σ hs keep A ha x hx hn
    let s := restrict hs
    have hsg : ∀ x : D z, (s x : V) = σ x := fun _ => rfl
    have km : KeepsBinary c s := by
      intro B y hy
      let C : Set V := Subtype.val '' B
      have hsub : C ⊆ D z := by rintro _ ⟨a,_,rfl⟩; exact a.property
      have hp : (Subtype.val : D z → V) ⁻¹' C = B :=
        Set.preimage_image_eq _ Subtype.val_injective
      have hy' : (y : V) ∉ C := fun h => hy (hp ▸ (show y ∈ Subtype.val ⁻¹' C from h))
      have q := (app (σ • C) (s y)).symm.trans ((keep C hsub y y.property hy').trans (app C y))
      rwa [← restrict_sub hsg, hp] at q
    obtain ⟨t,⟨g,hg,ht⟩,he,he'⟩ := hr s km (Subtype.val ⁻¹' A) ⟨x,hx⟩ hn
    refine ⟨g,hg,?_,(ht ⟨x,hx⟩).symm.trans (congrArg Subtype.val he')⟩
    rw [restrict_sub ht, restrict_sub hsg] at he
    have lift (t : Perm V) (ht : t • D z = D z) :
        (Subtype.val : D z → V) '' (Subtype.val ⁻¹' (t • A)) = t • A :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact sub_to ht ha)
    exact (lift g (R.dom hg)).symm.trans ((congrArg _ he).trans (lift σ hs))

private theorem representatives (R : Arrows D) :
    ∃ r : Z → Z, (∀ z, ∃ g, R.hom z (r z) g) ∧
      ∀ z w, (∃ g, R.hom z w g) → r z = r w := by
  classical
  let C (z : Z) : Set Z := {w | ∃ g, R.hom z w g}
  have ne (z : Z) : (C z).Nonempty := ⟨z,1,R.refl z⟩
  refine ⟨fun z => (ne z).choose, fun z => (ne z).choose_spec, ?_⟩
  rintro z w ⟨g,hg⟩
  have he : C z = C w := by
    ext t
    exact ⟨fun ⟨_,h⟩ => ⟨_,R.comp h (R.inv hg)⟩,fun ⟨_,h⟩ => ⟨_,R.comp h hg⟩⟩
  exact (show ∀ (S T : Set Z) (h : S.Nonempty) (k : T.Nonempty),
    S = T → h.choose = k.choose by rintro _ _ _ _ rfl; rfl) _ _ (ne z) (ne w) he

/-- Isomorphic slices receive matching tests, by transport from one
representative. A new symmetry need only be known to connect two slices
already linked by some arrow. It then matches a genuine arrow on each flag. -/
theorem coherent [Finite V] (R : Arrows D) (ih : Smaller.{u} n)
    (size : ∀ z, (D z).ncard < n) : ∃ c, Coherent R c := by
  classical
  choose c base keep read using fun z =>
    local_code R z (ih (by rw [Nat.card_coe_set_eq]; exact size z) _)
  obtain ⟨r,hr,hrep⟩ := representatives R
  choose p hp using hr
  let f z A x := c (r z) (p z • A) (p z x)
  have at_rep {z t : Z} {g : Perm V} (e : r z = t) (hg : R.hom z t g)
      (A : Set V) (ha : A ⊆ D z) (x : V) (hx : x ∈ D z) (hn : x ∉ A) :
      c t (g • A) (g x) ↔ f z A x := by
    subst t
    have k := R.comp hg (R.inv (hp z))
    have hh := keep _ _ k _ (sub_to (R.dom (hp z)) ha) _
      ((mem_to (R.dom (hp z)) x).mpr hx) (Set.smul_mem_smul_set_iff.not.mpr hn)
    rw [mul_smul, inv_smul_smul] at hh
    simpa only [Perm.mul_apply, Perm.inv_def, symm_apply_apply] using hh
  refine ⟨f, ⟨fun z x => ?_,?_,?_⟩⟩
  · simp only [f, Set.smul_set_empty]
    exact base _ _
  · intro z w g hg A ha x hx hn
    have k := R.comp (hp w) hg
    have hh := at_rep (hrep _ _ ⟨g,hg⟩) k A ha x hx hn
    simpa only [mul_smul, Perm.mul_apply] using hh
  intro z w σ hσ conn iso A ha x hx hn
  let t := p w * σ * (p z)⁻¹
  have pw : R.hom w (r z) (p w) := by rw [hrep z w conn]; exact hp w
  have domz := R.dom (hp z)
  have domw := R.dom pw
  have domi := R.dom (R.inv (hp z))
  have dt : t • D (r z) = D (r z) := by
    simp only [t, mul_smul, domi, hσ, domw]
  have ki (B : Set V) (hb : B ⊆ D (r z)) (y : V) (hy : y ∈ D (r z)) (hm : y ∉ B) :
      c (r z) (t • B) (t y) ↔ c (r z) B y := by
    have hz := sub_to domi hb
    have hyz := (mem_to domi y).mpr hy
    have hyb : (p z)⁻¹ y ∉ (p z)⁻¹ • B := Set.smul_mem_smul_set_iff.not.mpr hm
    have u := (at_rep (hrep _ _ conn).symm pw _ (sub_to hσ hz) _
      ((mem_to hσ _).mpr hyz) (Set.smul_mem_smul_set_iff.not.mpr hyb)).trans
      ((iso _ hz _ hyz hyb).trans (at_rep rfl (hp z) _ hz _ hyz hyb).symm)
    rw [smul_inv_smul] at u
    simpa only [t, mul_smul, Perm.mul_apply, Perm.inv_def, apply_symm_apply] using u
  obtain ⟨g,hg,he,he'⟩ := read _ _ dt ki _ (sub_to domz ha) _
    ((mem_to domz _).mpr hx) (Set.smul_mem_smul_set_iff.not.mpr hn)
  refine ⟨_, R.comp (R.inv pw) (R.comp hg (hp z)),?_,?_⟩
  · simp only [mul_smul, he, t, inv_smul_smul]
  · simp only [Perm.mul_apply, he', t, Perm.inv_def, symm_apply_apply]

end Transport
end FPF
