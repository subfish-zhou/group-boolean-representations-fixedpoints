import FPF.Flips
import FPF.Cut

/-!
# Counting in the intransitive case

Keep the singleton rank as the name of an invariant cut. At every
other rank we can switch the colors separately for marks on either side.
-/

open scoped Pointwise
open Equiv

namespace FPF.Cut
open Flips
variable {V : Type*} {G : Subgroup (Perm V)} {X : Set V}

private abbrev Indices (n : ℕ) := ↥((Finset.range n).erase 1) × Prop

private noncomputable def slot (X : Set V) : Slot V (Indices (Nat.card V)) :=
  fun A x => if h : A.ncard ∈ (Finset.range (Nat.card V)).erase 1 then
    some (⟨A.ncard,h⟩,x ∈ X) else none

private theorem stable {σ : Perm V} (h : ∀ y, σ y ∈ X ↔ y ∈ X) : Stable (slot X) σ := by
  intro A x _
  simp only [slot,rank_smul,h]

private theorem used [Finite V] (hd : X.Nonempty) (he : Xᶜ.Nonempty) : Used (slot X) := by
  classical
  rintro ⟨⟨j,hj⟩,b⟩
  have hl := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
  obtain ⟨x,dx⟩ : ∃ x, (x ∈ X) = b := by
    by_cases h : b
    · exact ⟨hd.choose,propext (iff_of_true hd.choose_spec h)⟩
    · exact ⟨he.choose,propext (iff_of_false he.choose_spec h)⟩
  have hs : j ≤ ({x}ᶜ : Set V).ncard := by rw [Set.ncard_compl,Set.ncard_singleton]; omega
  obtain ⟨A,ha,hA⟩ := Set.exists_subset_card_eq hs
  refine ⟨A,x,fun hx => ha hx (Set.mem_singleton x),?_⟩
  simp [slot,hA,dx,hj]

theorem many_of_marked [Finite V] (hn : X.Nonempty) (hp : X ≠ Set.univ)
    (hi : ∀ g ∈ G, g • X = X) (hc : Closed G) (hm : Marked G (fun _ y => y ∈ X)) :
    ManyBinary G (2 ^ Nat.card V) := by
  classical
  obtain ⟨c,det,cm⟩ := hm
  have he := Set.nonempty_compl.mpr hp
  apply Flips.many X Xᶜ (slot X) c (used hn he) hn he _ (det.exact hc)
  · intro g hg
    exact stable (Transport.mem_to (hi g hg))
  · intro t u σ hiso
    have h (y : V) : σ y ∈ X ↔ y ∈ X := by
      obtain ⟨x,hx⟩ := outside X hn hp y
      have hxy : x ≠ y := by rintro rfl; exact hx Iff.rfl
      have h' := hiso {y} x (by simpa using hxy)
      simpa [tag,slot,Set.smul_set_singleton,Perm.smul_def,Flips.read,cm] using h'
    refine ⟨stable h,1,G.one_mem,?_⟩
    rw [one_mul]
    exact ⟨h,fun y => (h y).not,fun y hy h' => (h' hy).elim⟩
  · have size : Nat.card (Indices (Nat.card V)) = (Nat.card V-1)*2 := by
      have h₁ := (Set.ncard_pos (Set.toFinite _)).mpr hn
      have h₂ := (Set.ncard_pos (Set.toFinite _)).mpr he
      rw [Set.ncard_compl] at h₂
      have h : 1 ∈ Finset.range (Nat.card V) := Finset.mem_range.mpr (by omega)
      rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_of_mem h,
        Finset.card_range]
      simp
    have hx := Set.ncard_le_card (s := X)
    rw [size, Set.ncard_compl]
    omega

end FPF.Cut
