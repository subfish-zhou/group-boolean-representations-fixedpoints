import FPF.BinaryCount
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Counting flips of identifiable parts of a coloring

Let the slots be independently switchable parts of a binary coloring.
Suppose an isomorphism preserves the slots and can be corrected by a
symmetry to preserve two sets D and E, fixing their complement pointwise.
The subgroup of switches induced by such permutations has order dividing
both the number of switches and |D|! |E|!. Legendre's bound gives the
desired number of classes. The two sets need not exhaust the ground set.
-/

open scoped Pointwise
open Equiv
namespace FPF.Flips

abbrev Bit := Multiplicative (ZMod 2)
local instance finiteBit : Finite Bit := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

abbrev Masks (I : Type*) := I → Bit

theorem bit_mul (a b : Bit) : a*b = 1 ↔ (a = 1 ↔ b = 1) :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ (x = 0 ↔ y = 0)) a b

theorem bit_eq (a b : Bit) : a = b ↔ (a = 1 ↔ b = 1) := by
  rw [← inv_mul_eq_one,bit_mul,inv_eq_one]

theorem size_masks (I : Type*) [Finite I] : Nat.card (Masks I) = 2 ^ Nat.card I := by
  rw [Nat.card_fun,Nat.card_congr (Multiplicative.toAdd : Bit ≃ ZMod 2),
    Nat.card_eq_fintype_card,ZMod.card]

variable {V I : Type*} {G : Subgroup (Perm V)} {σ τ : Perm V}

def read (t : Masks I) : Option I → Bit
  | none => 1
  | some i => t i

theorem read_mul (t u : Masks I) (i : Option I) :
    read (t*u) i = read t i * read u i := by cases i <;> simp [read]
theorem read_inv (t : Masks I) (i : Option I) :
    read t⁻¹ i = (read t i)⁻¹ := by cases i <;> simp [read]

abbrev Slot (V I : Type*) := Set V → V → Option I
abbrev Paint (V : Type*) := Set V → V → Prop

def tag (s : Slot V I) (c : Paint V) (t : Masks I) (A : Set V) (x : V) : Prop :=
  c A x ↔ read t (s A x) = 1

def Stable (s : Slot V I) (σ : Perm V) : Prop :=
  ∀ A : Set V, ∀ x ∉ A, s (σ • A) (σ x) = s A x

structure Frame (D E : Set V) (σ : Perm V) : Prop where
  left : ∀ y, σ y ∈ D ↔ y ∈ D
  right : ∀ y, σ y ∈ E ↔ y ∈ E
  rest : ∀ y, y ∉ D → y ∉ E → σ y = y

variable (D E : Set V) (s : Slot V I) (c : Paint V)

private def graph : Subgroup (Perm V × Masks I) where
  carrier := {p | Frame D E p.1 ∧ Stable s p.1 ∧
    ∀ A : Set V, ∀ x ∉ A, c (p.1 • A) (p.1 x) ↔ (c A x ↔ read p.2 (s A x) = 1)}
  one_mem' := by
    refine ⟨⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ _ => rfl⟩,?_,?_⟩
    · simp [Stable]
    · intro A x _
      cases h : s A x <;> simp [read]
  mul_mem' := by
    rintro ⟨g,t⟩ ⟨k,u⟩ ⟨hg,sg,cg⟩ ⟨hk,sk,ck⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_mul,Prod.snd_mul]
    refine ⟨⟨fun y => (hg.left _).trans (hk.left _),fun y => (hg.right _).trans (hk.right _),
      fun y hd he => by rw [Perm.mul_apply,hk.rest y hd he,hg.rest y hd he]⟩,?_,?_⟩
    · intro A x hx
      have hm : k x ∉ k • A := Set.smul_mem_smul_set_iff.not.mpr hx
      rw [mul_smul,Perm.mul_apply]
      exact (sg _ _ hm).trans (sk _ _ hx)
    · intro A x hx
      have hm : k x ∉ k • A := Set.smul_mem_smul_set_iff.not.mpr hx
      rw [mul_smul,Perm.mul_apply,cg _ _ hm,sk _ _ hx,ck _ _ hx,read_mul,bit_mul]
      tauto
  inv_mem' := by
    rintro ⟨g,t⟩ ⟨hg,sg,cg⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_inv,Prod.snd_inv]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro y
      simpa only [Perm.inv_def,apply_symm_apply] using (hg.left (g⁻¹ y)).symm
    · intro y
      simpa only [Perm.inv_def,apply_symm_apply] using (hg.right (g⁻¹ y)).symm
    · intro y hd he
      exact g.symm_apply_eq.mpr (hg.rest _ hd he).symm
    · intro A x hx
      have hn : g⁻¹ x ∉ g⁻¹ • A := Set.smul_mem_smul_set_iff.not.mpr hx
      have h := sg _ _ hn
      rw [smul_inv_smul,Perm.inv_def,apply_symm_apply] at h
      exact h.symm
    · intro A x hx
      have hn : g⁻¹ x ∉ g⁻¹ • A := Set.smul_mem_smul_set_iff.not.mpr hx
      have e := sg _ _ hn
      have h := cg _ _ hn
      rw [smul_inv_smul,Perm.inv_def,apply_symm_apply] at e h
      rw [read_inv,inv_eq_one,Perm.inv_def,e]
      tauto

private def project : graph D E s c →* Perm D × Perm E where
  toFun p :=
    (p.1.1.subtypePerm (p := fun x => x ∈ D) p.2.1.left,
     p.1.1.subtypePerm (p := fun x => x ∈ E) p.2.1.right)
  map_one' := rfl
  map_mul' _ _ := rfl

private def switches : graph D E s c →* Masks I :=
  (MonoidHom.snd _ _).comp (graph D E s c).subtype

def Used (s : Slot V I) : Prop := ∀ i, ∃ A : Set V, ∃ x ∉ A, s A x = some i

private theorem project_inj (hu : Used s) : Function.Injective (project D E s c) := by
  intro p q h
  have hσ : p.1.1 = q.1.1 := by
    apply Perm.ext
    intro x
    by_cases hd : x ∈ D
    · exact congrArg (fun r : Perm D × Perm E => (r.1 ⟨x,hd⟩ : V)) h
    by_cases he : x ∈ E
    · exact congrArg (fun r : Perm D × Perm E => (r.2 ⟨x,he⟩ : V)) h
    exact (p.2.1.rest x hd he).trans (q.2.1.rest x hd he).symm
  refine Subtype.ext (Prod.ext hσ ?_)
  funext i
  obtain ⟨A,x,hx,he⟩ := hu i
  have h₁ := p.2.2.2 A x hx
  have h₂ := q.2.2.2 A x hx
  rw [hσ,he,read] at h₁
  rw [he,read] at h₂
  exact (bit_eq _ _).mpr (RankBits.cancelLeft.mp (h₁.symm.trans h₂))

theorem card_perm (X : Type*) [Finite X] : Nat.card (Perm X) = (Nat.card X).factorial := by
  classical
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm]

private theorem divisors [Finite V] (hu : Used s) :
    Nat.card (switches D E s c).range ∣ D.ncard.factorial * E.ncard.factorial := by
  have h := Subgroup.card_dvd_of_injective _ (project_inj D E s c hu)
  rw [Nat.card_prod,card_perm,card_perm,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at h
  exact (Subgroup.card_range_dvd _).trans h

private theorem lower [Finite V] [Finite I] (hu : Used s) (hd : D.Nonempty) (he : E.Nonempty)
    (hs : Nat.card V + D.ncard + E.ncard ≤ Nat.card I + 2) :
    2 ^ Nat.card V ≤ Nat.card (Masks I ⧸ (switches D E s c).range) := by
  let H := (switches D E s c).range
  have h₁ := H.card_subgroup_dvd_card
  rw [size_masks] at h₁
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₁
  have h₂ : 2^k ∣ D.ncard.factorial * E.ncard.factorial := by
    rw [← hk]
    exact divisors D E s c hu
  have h₃ := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))).mp h₂
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h₃
  have h₄ := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 2 (((Set.ncard_pos (Set.toFinite _)).mpr hd).ne')
  have h₅ := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 2 (((Set.ncard_pos (Set.toFinite _)).mpr he).ne')
  have h₆ : Nat.card V + k ≤ Nat.card I := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  change _ ≤ Nat.card (Masks I ⧸ H) * Nat.card H
  rw [← H.index_eq_card,H.index_mul_card,hk,← pow_add,size_masks]
  exact Nat.pow_le_pow_right (by decide) h₆


theorem many [Finite V] [Finite I] (hu : Used s) (hd : D.Nonempty) (he : E.Nonempty)
    (hs : Nat.card V + D.ncard + E.ncard ≤ Nat.card I + 2)
    (hc : ∀ σ, KeepsBinary c σ ↔ σ ∈ G)
    (ins : ∀ g ∈ G, Stable s g)
    (recov : ∀ t u σ, BinaryIso σ (tag s c t) (tag s c u) →
      Stable s σ ∧ ∃ g ∈ G, Frame D E (g*σ)) : ManyBinary G (2 ^ Nat.card V) := by
  let H := (switches D E s c).range
  have ne : Function.Surjective (QuotientGroup.mk : Masks I → Masks I ⧸ H) :=
    QuotientGroup.mk_surjective
  choose rep hrep using ne
  apply manyBinary_of_family (lower D E s c hu hd he hs) (fun j => tag s c (rep j))
  · intro i σ
    rw [← hc]
    constructor
    · intro h A x hx
      have he := (recov _ _ σ h).1 A x hx
      have ht := h _ _ hx
      unfold tag at ht
      rw [he] at ht
      exact RankBits.cancelRight.mp ht
    · intro h A x hx
      unfold tag
      rw [ins σ ((hc σ).mp h) A x hx,h A x hx]
  intro i j σ h
  obtain ⟨st,g,hg,fr⟩ := recov _ _ σ h
  rw [← hrep i,← hrep j]
  apply QuotientGroup.eq.mpr
  suffices hk : (g*σ,(rep i)⁻¹*rep j) ∈ graph D E s c from ⟨⟨_,hk⟩,rfl⟩
  refine ⟨fr,?_,?_⟩
  · intro A x hx
    have hx' : σ x ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr hx
    change s ((g*σ) • A) ((g*σ) x) = _
    rw [mul_smul,Perm.mul_apply,ins g hg _ _ hx',st A x hx]
  · intro A x hx
    have hx' : σ x ∉ σ • A := Set.smul_mem_smul_set_iff.not.mpr hx
    change c ((g*σ) • A) ((g*σ) x) ↔ (c A x ↔ read ((rep i)⁻¹*rep j) (s A x) = 1)
    have ht := h A x hx
    change tag s c _ _ _ ↔ tag s c _ _ _ at ht
    unfold tag at ht
    rw [st _ _ hx] at ht
    rw [mul_smul,Perm.mul_apply,(hc g).mpr hg _ _ hx',read_mul,read_inv,bit_mul,inv_eq_one]
    tauto

end FPF.Flips
