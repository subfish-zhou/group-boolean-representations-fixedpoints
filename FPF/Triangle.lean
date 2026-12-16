import FPF.Parity
import FPF.BinaryCount

/-!
# The three-point alternating group

At a fixed root the two singleton tests must differ. Exchanging the
other two points interchanges them. The empty and full unmarked sets
supply precisely two independent bits.
-/

open scoped Pointwise
open Equiv Equiv.Perm

namespace FPF
namespace Triangle

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {a b d : V}
  (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (all : ∀ x, x = a ∨ x = b ∨ x = d)

omit [DecidableEq V] in
private theorem labels (hn : Fintype.card V = 3) :
    ∃ a b d : V, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ∀ x, x = a ∨ x = b ∨ x = d := by
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨e.symm 0,e.symm 1,e.symm 2,e.symm.injective.ne (by decide),
    e.symm.injective.ne (by decide),e.symm.injective.ne (by decide),fun x => ?_⟩
  obtain ⟨i,rfl⟩ := e.symm.surjective x
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi i with rfl | rfl | rfl <;> simp

include ab ad bd in
private theorem trans (x : V) : ∃ g ∈ (alternatingGroup V), g a = x := by
  by_cases ha : a = x
  · exact ⟨1,Subgroup.one_mem _,ha⟩
  refine ⟨swap a x * swap b d,mem_alternatingGroup.mpr ?_,?_⟩
  · rw [map_mul,sign_swap ha,sign_swap bd,Int.units_mul_self]
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne ab ad,swap_apply_left]

omit [Fintype V] [DecidableEq V] in
include all in
private theorem four (A : Set V) (ha : a ∉ A) :
    A = ∅ ∨ A = {b} ∨ A = {d} ∨ A = {a}ᶜ := by
  by_cases hb : b ∈ A
  · by_cases hd : d ∈ A
    · right; right; right
      ext x
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      specialize all x; grind
    right; left
    ext x
    simp only [Set.mem_singleton_iff]
    specialize all x; grind
  by_cases hd : d ∈ A
  · right; right; left
    ext x
    simp only [Set.mem_singleton_iff]
    specialize all x; grind
  left
  apply Set.eq_empty_of_forall_notMem
  intro x
  specialize all x; grind

variable {c f : Set V → V → Prop}
  (hc : ∀ σ, KeepsBinary c σ ↔ σ ∈ (alternatingGroup V)) (hf : ∀ σ, KeepsBinary f σ ↔ σ ∈ (alternatingGroup V))

include ab ad bd hc hf in
private theorem from_root (σ : Perm V) (hs : σ a = a)
    (h : ∀ A : Set V, a ∉ A → (c (σ • A) a ↔ f A a)) : BinaryIso σ c f := by
  intro A x hx
  obtain ⟨g,hg,rfl⟩ := trans ab ad bd x
  let B := g⁻¹ • A
  have e : g • B = A := smul_inv_smul _ _
  have ha : a ∉ B := fun hh => hx (e ▸ (Set.smul_mem_smul_set_iff.mpr hh : g a ∈ g • B))
  let k := σ*g*σ⁻¹
  have hk : k ∈ (alternatingGroup V) := (inferInstance : (alternatingGroup V).Normal).conj_mem g hg σ
  have he : σ*g = k*σ := by simp [k]
  have h₁ := (hc k).mpr hk (σ • B) (σ a) (Set.smul_mem_smul_set_iff.not.mpr ha)
  have h₂ := (hf g).mpr hg B a ha
  rw [← e,← mul_smul,← Perm.mul_apply,he,mul_smul,Perm.mul_apply]
  refine h₁.trans (Iff.trans ?_ h₂.symm)
  rw [hs]
  exact h B ha

include ab ad bd all hc in
private theorem opposite : ¬ (c {b} a ↔ c {d} a) := by
  intro h
  have h' : KeepsBinary c (swap b d) := by
    apply from_root ab ad bd hc hc _ (swap_apply_of_ne_of_ne ab ad)
    intro A ha
    rcases four all A ha with rfl|rfl|rfl|rfl
    · simp
    · simpa [Set.smul_set_singleton,Perm.smul_def] using h.symm
    · simpa [Set.smul_set_singleton,Perm.smul_def] using h
    · simp [Set.smul_set_compl,Set.smul_set_singleton,Perm.smul_def,swap_apply_of_ne_of_ne ab ad]
  have eq := mem_alternatingGroup.mp ((hc _).mp h')
  rw [sign_swap bd] at eq
  exact (by decide : (-1 : ℤˣ) ≠ 1) eq

include ab ad bd all hc hf in
private theorem compare (h₀ : c ∅ a ↔ f ∅ a) (h₂ : c {a}ᶜ a ↔ f {a}ᶜ a) :
    ∃ σ, BinaryIso σ c f := by
  have oc := opposite ab ad bd all hc
  have of' := opposite ab ad bd all hf
  by_cases h : c {b} a ↔ f {b} a
  · refine ⟨1,from_root ab ad bd hc hf _ rfl ?_⟩
    intro A ha
    rw [one_smul]
    rcases four all A ha with rfl|rfl|rfl|rfl <;> tauto
  refine ⟨swap b d,from_root ab ad bd hc hf _ (swap_apply_of_ne_of_ne ab ad) ?_⟩
  intro A ha
  rcases four all A ha with rfl|rfl|rfl|rfl <;>
    simp only [Set.smul_set_empty,Set.smul_set_compl,Set.smul_set_singleton,
      Perm.smul_def,swap_apply_of_ne_of_ne ab ad,swap_apply_right,swap_apply_left] <;> tauto

private theorem upper (hn : Fintype.card V = 3) {m : ℕ} (h : ManyBinary (alternatingGroup V) m) :
    m ≤ 4 := by
  obtain ⟨a,b,d,ab,ad,bd,all⟩ := labels hn
  obtain ⟨c,exactly,sep⟩ := h
  let key (i : Fin m) := (c i ∅ a,c i {a}ᶜ a)
  have hi : Function.Injective key := by
    intro i j he
    obtain ⟨σ,hσ⟩ := compare ab ad bd all (exactly i) (exactly j)
      (Iff.of_eq (congrArg Prod.fst he)) (Iff.of_eq (congrArg Prod.snd he))
    exact sep i j σ hσ
  simpa using Nat.card_le_card_of_injective key hi

private theorem lower (hn : Fintype.card V = 3) : ManyBinary (alternatingGroup V) 4 := by
  classical
  obtain ⟨a,b,d,ab,ad,bd,all⟩ := labels hn
  obtain ⟨c,hc⟩ := binary_alternating_small (by omega) a
  let color (p : Prop × Prop) (A : Set V) (x : V) :=
    if A = ∅ then p.1 else if A = {x}ᶜ then p.2 else c A x
  apply manyBinary_of_family (by simp) color
  · intro p σ
    rw [← hc]
    have h (A : Set V) (x : V) : σ • A = {σ x}ᶜ ↔ A = {x}ᶜ := by
      rw [show ({σ x}ᶜ : Set V) = σ • {x}ᶜ by simp [Set.smul_set_compl,Perm.smul_def],
        (MulAction.injective σ).eq_iff]
    constructor
    · intro e A x hx
      obtain ⟨g,hg,hg'⟩ := trans ab ad bd x
      obtain ⟨k,hk,hk'⟩ := trans ab ad bd (σ x)
      let t := k*g⁻¹
      have ht : t x = σ x := by
        rw [show t = k*g⁻¹ from rfl,Perm.mul_apply,Perm.inv_def,← hg',symm_apply_apply]
        rwa [hg']
      have he := (hc t).mpr ((alternatingGroup V).mul_mem hk
        ((alternatingGroup V).inv_mem hg)) A x hx
      rw [ht] at he
      by_cases h₀ : A = ∅
      · simpa [h₀] using he
      by_cases h₂ : A = {x}ᶜ
      · simpa [h₂,Set.smul_set_compl,Set.smul_set_singleton,Perm.smul_def,ht] using he
      simpa [color,h,h₀,h₂] using e _ _ hx
    · intro e A x hx
      simp [color,h,e _ _ hx]
  intro i j σ h
  have h₁ := h ∅ a (by simp)
  have h₂ := h {a}ᶜ a (by simp)
  have ne : ({a}ᶜ : Set V) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨b,ab.symm⟩
  have ne' : ({σ a}ᶜ : Set V) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨σ b,σ.injective.ne ab.symm⟩
  exact Prod.ext (propext (by simpa [color] using h₁))
    (propext (by simpa [color,Set.smul_set_compl,Set.smul_set_singleton,Perm.smul_def,ne,ne'] using h₂))

theorem count (hn : Fintype.card V = 3) (m : ℕ) : ManyBinary (alternatingGroup V) m ↔ m ≤ 4 :=
  ⟨upper hn,(lower hn).mono⟩

end Triangle
end FPF
