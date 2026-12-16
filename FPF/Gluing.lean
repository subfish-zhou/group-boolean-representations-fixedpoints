import FPF.Transport

/-!
# Gluing a partition

The zero value at the empty internal set stores one external bit. Singleton
inputs mark the partition. To recover a missing internal singleton test use
the slice with the entire exterior present. This works because the empty and
full exteriors impose exactly the same transport condition on a block.
-/

open scoped Pointwise
open Equiv

namespace FPF
universe u
variable {V : Type u} {G : Subgroup (Perm V)}

structure Partition (G : Subgroup (Perm V)) where
  cell : V → Set V
  same : ∀ x y, y ∈ cell x ↔ cell y = cell x
  proper : ∀ x, cell x ≠ Set.univ
  stable : ∀ g ∈ G, ∀ x, g • cell x = cell (g x)

namespace Partition
open Transport

variable (P : Partition G)

theorem own (x : V) : x ∈ P.cell x := (P.same x x).mpr rfl

def Maps (σ : Perm V) : Prop := ∀ x, σ • P.cell x = P.cell (σ x)

def Miss (B X : Set V) : Prop := ∀ x ∈ B, x ∉ X

theorem miss_to {σ : Perm V} {B X : Set V} :
    Miss (σ • B) (σ • X) ↔ Miss B X := by
  unfold Miss
  constructor
  · intro h x hx he
    exact h _ (Set.smul_mem_smul_set_iff.mpr hx) (Set.smul_mem_smul_set_iff.mpr he)
  · intro h y
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact fun ha hb => h x (Set.smul_mem_smul_set_iff.mp ha) (Set.smul_mem_smul_set_iff.mp hb)

/-- Keep track of a marked block together with the exterior subset. -/
def Linked (σ : Perm V) (x : V) (B : Set V) : Prop :=
  ∃ g ∈ G, g • P.cell x = P.cell (σ x) ∧ g • B = σ • B

def Agrees (σ : Perm V) (A : Set V) (x : V) : Prop :=
  ∃ g ∈ G, g • A = σ • A ∧ g x = σ x

/-- The test of an exterior, stored at the empty internal input. -/
structure Signal where
  bit : Set V → Set V → Prop
  zero : ∀ x, ¬bit (P.cell x) ∅
  send : ∀ g ∈ G, ∀ x B, Miss B (P.cell x) →
    (bit (P.cell (g x)) (g • B) ↔ bit (P.cell x) B)
  mark : V → V → Prop
  invariant : ∀ g ∈ G, ∀ x y, y ≠ x → (mark (g x) (g y) ↔ mark x y)
  singleton : ∀ x y, y ∉ P.cell x → (bit (P.cell x) {y} ↔ mark x y)
  recover : ∀ σ : Perm V, (∀ x y, y ≠ x → (mark (σ x) (σ y) ↔ mark x y)) → P.Maps σ

variable {P}

def Signal.Keeps (s : Signal P) (σ : Perm V) : Prop :=
  ∀ x B, Miss B (P.cell x) → (s.bit (P.cell (σ x)) (σ • B) ↔ s.bit (P.cell x) B)

/-- An exterior is matched as soon as all smaller unmarked subsets are
matched. For mixed exteriors we remove a partially occupied block. -/
def Signal.Complete (s : Signal P) : Prop :=
  ∀ σ : Perm V, P.Maps σ → s.Keeps σ →
    (∀ x B, Miss B (P.cell x) → P.Linked σ x B →
      ∀ A ⊆ P.cell x, x ∉ A → Agrees (G := G) σ (A ∪ B) x) →
    ∀ x B, Miss B (P.cell x) → P.Linked σ x B

variable (P)

private def slices : Arrows (fun z : V × Set V => P.cell z.1) where
  hom z w g := g ∈ G ∧ g • P.cell z.1 = P.cell w.1 ∧ g • z.2 = w.2
  dom h := h.2.1
  refl z := ⟨G.one_mem,one_smul _ _,one_smul _ _⟩
  comp := by
    rintro z w u g k ⟨hk,h₁,h₂⟩ ⟨hg,h₃,h₄⟩
    exact ⟨G.mul_mem hk hg, by rw [mul_smul,h₃,h₁], by rw [mul_smul,h₄,h₂]⟩
  inv := by
    rintro z w g ⟨hg,h₁,h₂⟩
    exact ⟨G.inv_mem hg, by rw [← h₁,inv_smul_smul], by rw [← h₂,inv_smul_smul]⟩

private noncomputable def exterior (X B : Set V) : Set V := by
  classical
  exact if B = ∅ then Xᶜ else B

private theorem exterior_map (X B : Set V) (σ : Perm V) :
    σ • exterior X B = exterior (σ • X) (σ • B) := by
  classical
  by_cases hb : B = ∅ <;> simp [exterior,hb,Set.smul_set_compl]

variable {P}
variable (s : Signal P) (c : Paint (V × Set V) V)

private noncomputable def glue (A : Set V) (x : V) : Prop := by
  classical
  exact if ∃ y, A = {y} then (∃ y, A = {y} ∧ s.mark x y)
    else if A ∩ P.cell x = ∅ then s.bit (P.cell x) A
    else c (x, exterior (P.cell x) (A \ P.cell x)) (A ∩ P.cell x) x

private theorem glue_mark (x y : V) : glue s c {y} x ↔ s.mark x y := by
  classical
  simp [glue]

private theorem glue_bit (x : V) (B : Set V) (h : Miss B (P.cell x)) :
    glue s c B x ↔ s.bit (P.cell x) B := by
  classical
  by_cases b : ∃ y, B = {y}
  · obtain ⟨y,rfl⟩ := b
    exact (glue_mark s c x y).trans (s.singleton x y (h y (by simp))).symm
  have he : B ∩ P.cell x = ∅ := Set.eq_empty_of_forall_notMem (fun y hy => h y hy.1 hy.2)
  simp [glue,b,he]

private theorem glue_send (hc : Coherent P.slices c) (g : Perm V) (hg : g ∈ G) :
    KeepsBinary (glue s c) g := by
  classical
  intro A x hx
  by_cases b : ∃ y, A = {y}
  · obtain ⟨y,rfl⟩ := b
    rw [Set.smul_set_singleton, Perm.smul_def,glue_mark,glue_mark]
    exact s.invariant g hg x y (Ne.symm (by simpa using hx))
  have b' : ¬∃ y, g • A = {y} := by
    rintro ⟨y,hy⟩
    refine b ⟨g⁻¹ y, ?_⟩
    have eq := congrArg (fun B : Set V => g⁻¹ • B) hy
    simpa only [inv_smul_smul,Set.smul_set_singleton,Perm.smul_def] using eq
  have e := P.stable g hg x
  by_cases he : A ∩ P.cell x = ∅
  · have hm : Miss A (P.cell x) := by
      intro a ha h
      have : a ∈ A ∩ P.cell x := ⟨ha,h⟩
      rwa [he] at this
    have hm' : Miss (g • A) (P.cell (g x)) := by rw [← e,miss_to]; exact hm
    rw [glue_bit s c _ _ hm', glue_bit s c _ _ hm]
    exact s.send g hg x A hm
  have hr : P.slices.hom (x,exterior (P.cell x) (A \ P.cell x))
      (g x, exterior (P.cell (g x)) (g • A \ P.cell (g x))) g :=
    ⟨hg,e,by simp only [exterior_map,Set.smul_set_sdiff,e]⟩
  have ha := hc.send hr (A ∩ P.cell x) Set.inter_subset_right x (P.own x)
    (fun h => hx h.1)
  have he' : g • A ∩ P.cell (g x) ≠ ∅ := by
    rw [← e, ← Set.smul_set_inter]
    exact Set.smul_set_eq_empty.not.mpr he
  simpa only [glue,not_false_eq_true, b, b', he,he', ite_false, Set.smul_set_inter,e] using ha

private theorem glue_read_row (hc : Coherent P.slices c) (x : V) (B : Set V)
    (hb : Miss B (P.cell x)) (hb' : B ≠ ∅)
    (A : Set V) (ha : A ⊆ P.cell x) (ha' : A ≠ ∅)
    (y : V) (hy : y ∈ P.cell x) (hn : y ∉ A) :
    glue s c (A ∪ B) y ↔ c (x,B) A y := by
  classical
  have e := (P.same x y).mp hy
  have he : ¬∃ z, A ∪ B = {z} := by
    rintro ⟨z,hz⟩
    obtain ⟨a,h⟩ := Set.nonempty_iff_ne_empty.mpr ha'
    obtain ⟨b,k⟩ := Set.nonempty_iff_ne_empty.mpr hb'
    have e₁ := show a ∈ A ∪ B from Or.inl h
    have e₂ := show b ∈ A ∪ B from Or.inr k
    rw [hz,Set.mem_singleton_iff] at e₁ e₂
    exact hb b k ((e₁.trans e₂.symm) ▸ ha h)
  have hi : (A ∪ B) ∩ P.cell x = A := by
    ext z
    exact ⟨fun h => h.1.elim id (fun k => (hb z k h.2).elim),fun h => ⟨Or.inl h,ha h⟩⟩
  have hd : (A ∪ B) \ P.cell x = B := by
    ext z
    exact ⟨fun h => h.1.elim (fun k => (h.2 (ha k)).elim) id,fun h => ⟨Or.inr h,hb z h⟩⟩
  have hhom : P.slices.hom (x,B) (y,B) 1 := ⟨G.one_mem,(one_smul _ _).trans e.symm,one_smul _ _⟩
  have hcy := hc.send hhom A ha y hy hn
  simpa only [glue, he, e, hi, hd, ha', exterior, hb', ite_false,one_smul, Perm.one_apply] using hcy

private theorem slice_iso (hc : Coherent P.slices c)
    {σ : Perm V} (hm : P.Maps σ) (hs : KeepsBinary (glue s c) σ)
    (x : V) (B : Set V) (hb : Miss B (P.cell x)) (hb' : B ≠ ∅) :
    Iso (fun z : V × Set V => P.cell z.1) c (x,B) (σ x, σ • B) σ := by
  intro A ha y hy hn
  change A ⊆ P.cell x at ha
  change y ∈ P.cell x at hy
  by_cases h : A = ∅
  · subst A
    simp only [Set.smul_set_empty, hc.base]
  have hbσ : Miss (σ • B) (P.cell (σ x)) := by rw [← hm x,miss_to]; exact hb
  have k := hs (A ∪ B) y (fun hz => hz.elim hn (fun a => hb y a hy))
  rw [Set.smul_set_union] at k
  have hAσ : σ y ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr hn
  exact (glue_read_row s c hc _ _ hbσ (Set.smul_set_eq_empty.not.mpr hb') _
    (sub_to (hm x) ha) (Set.smul_set_eq_empty.not.mpr h) _ ((mem_to (hm x) _).mpr hy) hAσ).symm.trans
    (k.trans (glue_read_row s c hc x B hb hb' A ha h y hy hn))

private theorem read_link (hc : Coherent P.slices c)
    {σ : Perm V} (hm : P.Maps σ) (hs : KeepsBinary (glue s c) σ)
    (x : V) (B : Set V) (hb : Miss B (P.cell x)) (hl : P.Linked σ x B)
    (A : Set V) (ha : A ⊆ P.cell x) (hn : x ∉ A) :
    Agrees (G := G) σ (A ∪ B) x := by
  classical
  let E := exterior (P.cell x) B
  have hE (g : Perm V) (e : g • P.cell x = P.cell (σ x)) :
      g • E = σ • E ↔ g • B = σ • B := by
    by_cases he : B = ∅
    · simp [E,exterior,he,Set.smul_set_compl,e,hm x]
    simp [E,exterior,he]
  have h₀ : E ≠ ∅ := by
    by_cases he : B = ∅
    · simp [E,exterior,he,P.proper]
    simp [E,exterior,he]
  have hmiss : Miss E (P.cell x) := by
    by_cases he : B = ∅
    · simp only [E,exterior,he,ite_true]
      exact fun _ h => h
    simpa [E,exterior,he] using hb
  obtain ⟨g,hg,ed,eb⟩ := hl
  have k : P.slices.hom (x,E) (σ x,σ • E) g := ⟨hg,ed,(hE g ed).mpr eb⟩
  obtain ⟨t,⟨ht,et,htE⟩,hA,hx⟩ := hc.read (hm x) ⟨g,k⟩
    (slice_iso s c hc hm hs x E hmiss h₀) A ha x (P.own x) hn
  exact ⟨t,ht,by rw [Set.smul_set_union,Set.smul_set_union,hA,(hE t et).mp htE],hx⟩

/-- Glue all blocks at once, conditional only on the exterior rule. -/
theorem Signal.marked [Finite V] (ih : Smaller.{u} (Nat.card V))
    (hs : s.Complete) : Marked G s.mark := by
  obtain ⟨c,hc⟩ := coherent P.slices ih (fun z => by
    simpa using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr (P.proper z.1)))
  refine ⟨glue s c,⟨fun x => ?_,glue_send s c hc,?_⟩,glue_mark s c⟩
  · rw [glue_bit s c x ∅ (by rintro _ ⟨⟩)]
    exact s.zero x
  intro σ hσ A x hn
  have hm : P.Maps σ := s.recover σ fun y z h => by
    have he := hσ {z} y (by simpa using Ne.symm h)
    simpa only [Set.smul_set_singleton,Perm.smul_def,glue_mark] using he
  have ht : s.Keeps σ := by
    intro y B hb
    have hB : Miss (σ • B) (P.cell (σ y)) := by rw [← hm y,miss_to]; exact hb
    have he := hσ B y (fun h => hb y h (P.own y))
    rwa [glue_bit s c _ _ hB,glue_bit s c _ _ hb] at he
  have k := read_link s c hc hm hσ
  have hl := hs σ hm ht k
  have hd : Miss (A \ P.cell x) (P.cell x) := fun _ h => h.2
  have hr := k x _ hd (hl x _ hd) (A ∩ P.cell x) Set.inter_subset_right (fun h => hn h.1)
  rwa [Set.inter_union_sdiff] at hr

end Partition
end FPF
