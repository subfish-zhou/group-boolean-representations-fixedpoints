import FPF.Flips
import FPF.Blocks

/-!
# Counting in the transitive imprimitive case

A reversed singleton marker would turn membership in the same block
into membership in distinct blocks. This fails transitivity of the
equivalence relation. Every rank admits a flip. At ranks 2 to n−2
the parity of the number of occupied places in the marked block gives
a further independent flip.
-/

open scoped Pointwise
open Equiv MulAction
namespace FPF.Partition
open Flips

variable {V : Type*} {G : Subgroup (Perm V)} (P : Partition G)

private abbrev Idx (n : ℕ) := Fin n ⊕ Fin (n-3)

private noncomputable def idx (n k m : ℕ) : Option (Idx n) :=
  if h : 2 ≤ k ∧ k < n-1 ∧ m % 2 = 1 then some (.inr ⟨k-2,by omega⟩)
  else if h : k < n then some (.inl ⟨k,h⟩) else none

private noncomputable def slot : Slot V (Idx (Nat.card V)) :=
  fun A x => idx (Nat.card V) A.ncard (A ∩ P.cell x).ncard

private theorem stableSlot {σ : Perm V} (h : P.Maps σ) : Stable P.slot σ := by
  intro A x _
  simp only [slot,rank_smul,← h x,← Set.smul_set_inter]

variable (big : ∀ x, ∃ y ∈ P.cell x, y ≠ x)

include big in
private theorem both [Finite V] (x : V) (k : ℕ) (hk : 2 ≤ k) (hl : k < Nat.card V - 1)
    (b : ℕ) (hb : b ≤ 1) :
    ∃ A : Set V, x ∉ A ∧ A.ncard = k ∧ (A ∩ P.cell x).ncard % 2 = b := by
  obtain ⟨y,hy,hne⟩ := big x
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr (P.proper x)
  have hle : k-1 ≤ ({x,y,z}ᶜ : Set V).ncard := by
    rw [Set.ncard_compl]
    have h₁ := Set.ncard_insert_le (s := ({y,z} : Set V)) x
    have h₂ := Set.ncard_insert_le (s := ({z} : Set V)) y
    rw [Set.ncard_singleton] at h₂
    omega
  obtain ⟨B,hB,hc⟩ := Set.exists_subset_card_eq hle
  have hxB : x ∉ B := fun h => hB h (by simp)
  have hyB : y ∉ B := fun h => hB h (by simp)
  have hzB : z ∉ B := fun h => hB h (by simp)
  by_cases ht : (B ∩ P.cell x).ncard % 2 = b
  · refine ⟨insert z B,?_,by rw [Set.ncard_insert_of_notMem hzB,hc]; omega,?_⟩
    · have hzx : z ≠ x := fun he => hz (he ▸ P.own x)
      simp [Ne.symm hzx,hxB]
    have hi : insert z B ∩ P.cell x = B ∩ P.cell x := by
      ext
      simp only [Set.mem_inter_iff,Set.mem_insert_iff]
      grind
    rwa [hi]
  · refine ⟨insert y B,?_,by rw [Set.ncard_insert_of_notMem hyB,hc]; omega,?_⟩
    · simp [Ne.symm hne,hxB]
    have hi : insert y B ∩ P.cell x = insert y (B ∩ P.cell x) := by
      ext
      simp only [Set.mem_inter_iff,Set.mem_insert_iff]
      grind
    rw [hi, Set.ncard_insert_of_notMem (fun h => hyB h.1)]
    omega

include big in
private theorem used [Finite V] (x : V) : Used P.slot := by
  classical
  rintro (j|j)
  · by_cases h : 2 ≤ j.val ∧ j.val < Nat.card V - 1
    · obtain ⟨A,ha,hj,hb⟩ := P.both big x _ h.1 h.2 0 (by decide)
      exact ⟨A,x,ha,by simp [slot,hj,idx,hb,j.isLt]⟩
    obtain ⟨A,ha,y,hy⟩ := RankBits.exists_flag (V := V) j.isLt
    refine ⟨A,y,hy,?_⟩
    have hn : ¬(2 ≤ j.val ∧ j.val < Nat.card V - 1 ∧ (A ∩ P.cell y).ncard % 2 = 1) :=
      fun he => h ⟨he.1,he.2.1⟩
    simp [slot,ha,idx,hn,j.isLt]
  · obtain ⟨A,ha,hj,hb⟩ := P.both big x (j.val+2) (by omega) (by omega) 1 (by decide)
    refine ⟨A,x,ha,?_⟩
    have h : j.val+2 < Nat.card V - 1 := by omega
    simp [slot,hj,idx,hb,h]

include big in
private theorem no_reverse (a : V) (σ : Perm V)
    (h : ∀ x y, x ≠ y → (σ y ∈ P.cell (σ x) ↔ y ∉ P.cell x)) : False := by
  obtain ⟨b,hb,hb'⟩ := big a
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr (P.proper a)
  have hz' : z ∉ P.cell b := by rwa [(P.same a b).mp hb]
  have h₁ := (h a z (by rintro rfl; exact hz (P.own _))).mpr hz
  have h₂ := (h b z (by rintro rfl; exact hz' (P.own _))).mpr hz'
  have hc := ((P.same _ _).mp h₂).symm.trans ((P.same _ _).mp h₁)
  exact (h a b hb'.symm).mp ((P.same _ _).mpr hc) hb

include big in
private theorem recognize [Finite V] (a : V) (c : Paint V)
    (hm : ∀ x y, c {y} x ↔ y ∈ P.cell x) (t u : Masks (Idx (Nat.card V))) (σ : Perm V)
    (hiso : BinaryIso σ (tag P.slot c t) (tag P.slot c u)) : P.Maps σ := by
  let j := idx (Nat.card V) 1 0
  have one (x y : V) : P.slot {y} x = j := by simp [slot,j,idx]
  have k (x y : V) (hne : x ≠ y) :
      (σ y ∈ P.cell (σ x) ↔ Flips.read t j = 1) ↔ (y ∈ P.cell x ↔ Flips.read u j = 1) := by
    have q := hiso {y} x (by simpa using hne)
    simpa only [tag,Set.smul_set_singleton,Perm.smul_def,one,hm] using q
  have e : Flips.read t j = 1 ↔ Flips.read u j = 1 := by
    by_contra hn
    apply P.no_reverse big a σ
    intro x y hne
    have q := k x y hne
    tauto
  intro x
  ext y
  obtain ⟨z,rfl⟩ := σ.surjective y
  rw [show σ z ∈ σ • P.cell x ↔ z ∈ P.cell x from Set.smul_mem_smul_set_iff]
  by_cases hx : x = z
  · subst z
    exact iff_of_true (P.own x) (P.own (σ x))
  have q := k x z hx
  rw [e] at q
  exact (RankBits.cancelRight.mp q).symm

include big in
theorem many_of_marked [Finite V] [Nonempty V] [IsPretransitive G V] (hc : Closed G)
    (hm : Marked G (fun x y => y ∈ P.cell x)) : ManyBinary G (2 ^ Nat.card V) := by
  classical
  obtain ⟨c,det,cm⟩ := hm
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨y,hy,hy'⟩ := big a
  have hd : (P.cell a \ {a}).Nonempty := ⟨y,hy,hy'⟩
  have he := Set.nonempty_compl.mpr (P.proper a)
  apply Flips.many _ _ P.slot c (P.used big a) hd he _ (det.exact hc)
  · exact fun g hg => P.stableSlot (P.stable g hg)
  · intro t u σ iso
    have map := P.recognize big a c cm t u σ iso
    obtain ⟨g,hg⟩ := exists_smul_eq G (σ a) a
    refine ⟨P.stableSlot map,g,g.2,?_⟩
    let r := (g : Perm V)*σ
    have hr : r a = a := hg
    have hm' : r • P.cell a = P.cell a := by
      rw [show r = (g : Perm V)*σ from rfl,mul_smul,map,P.stable _ g.2]
      exact congrArg _ hr
    have hp := Transport.mem_to hm'
    have hh (x : V) : r x = a ↔ x = a :=
      ⟨fun h => r.injective (h.trans hr.symm),fun h => by rw [h,hr]⟩
    change Frame _ _ r
    refine ⟨?_,fun x => (hp x).not,?_⟩
    · intro x
      simp [hp,hh]
    intro x hx hx'
    have h : x = a := by
      by_contra hn
      exact hx ⟨not_not.mp hx',hn⟩
    rw [h,hr]
  · rw [Set.ncard_sdiff_singleton_of_mem (P.own a),Set.ncard_compl]
    simp only [Idx,Nat.card_sum,Nat.card_fin]
    have h := Set.ncard_le_card (s := P.cell a)
    have h' := (Set.ncard_pos (Set.toFinite _)).mpr (show (P.cell a).Nonempty from ⟨a,P.own a⟩)
    omega

end FPF.Partition
