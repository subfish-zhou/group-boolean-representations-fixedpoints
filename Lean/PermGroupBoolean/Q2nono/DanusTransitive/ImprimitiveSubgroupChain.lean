import PermGroupBoolean.Q2nono.DanusTransitive.ImprimitiveDGe4Family

/-!
# A genuine subgroup chain inside an imprimitive transitive group

The setwise stabilizer in `G` of a nontrivial minimal block is a proper,
nontrivial subgroup.  Thus the actual permutation group `G` contains a chain
with two strict inclusions.  This is used to retain the two chain steps that
are lost when selected-channel arguments only embed the block stabilizer in
the ambient symmetric group.
-/

open PermGroupBoolean
namespace BooleanQ2.DanusTransitive
open BooleanQ2.DanusIntransitive
open BoolSeq

variable {n d : Nat}

/-- The stabilizer in `G` of a genuine minimal block lies strictly between the
trivial subgroup and `G`. -/
theorem imprimitive_hasSubgroupChain_two
    (G : Subgroup (Equiv.Perm (Fin n))) (himp : ImprimitiveOn G)
    (hB2 : 2 ≤ (minimalBlock G himp).ncard) :
    HasSubgroupChain G 2 := by
  classical
  let B := minimalBlock G himp
  let K : Subgroup G := {
    carrier := {g | (g.1 : Fin n → Fin n) '' B = B}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change ((a.1 * b.1 : Equiv.Perm (Fin n)) : Fin n → Fin n) '' B = B
      rw [show ((a.1 * b.1 : Equiv.Perm (Fin n)) : Fin n → Fin n) '' B =
        (a.1 : Fin n → Fin n) '' ((b.1 : Fin n → Fin n) '' B) by
          rw [Set.image_image]; rfl, hb, ha]
    inv_mem' := by
      intro a ha
      change ((a.1⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n) '' B = B
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        have hyImage : y ∈ (a.1 : Fin n → Fin n) '' B := by
          rw [ha]
          exact hy
        obtain ⟨z,hz,haz⟩ := hyImage
        have hzy : z = (a.1⁻¹) y := by
          apply a.1.injective
          simpa using haz
        simpa [← hzy] using hz
      · intro hx
        have hax : a.1 x ∈ B := by rw [← ha]; exact ⟨x,hx,rfl⟩
        exact ⟨a.1 x,hax,by simp⟩ }
  have hB := minimalBlock_spec G himp
  have hKne : K ≠ ⊥ := by
    have hBcard : 1 < B.ncard := by
      dsimp [B]
      omega
    obtain ⟨a,b,ha,hb,hab⟩ := (Set.one_lt_ncard_iff (s := B)).1 hBcard
    obtain ⟨σ,hσG,hσab⟩ := himp.1 a b
    let g : G := ⟨σ,hσG⟩
    have himage : σ '' B = B := by
      rcases hB.2.2.1 σ hσG with heq | hdisj
      · exact heq
      · exfalso
        exact Set.disjoint_left.1 hdisj ⟨a,ha,hσab⟩ hb
    have hgK : g ∈ K := himage
    intro heq
    have hgBot : g ∈ (⊥ : Subgroup G) := heq ▸ hgK
    have hgOne : g = 1 := by simpa using hgBot
    have hσOne : σ = 1 := congrArg Subtype.val hgOne
    apply hab
    calc a = σ a := by simp [hσOne]
      _ = b := hσab
  have hKproper : K ≠ ⊤ := by
    obtain ⟨a,ha⟩ := hB.1
    have hnot : ∃ c, c ∉ B := by
      by_contra hn
      push_neg at hn
      apply hB.2.1
      exact Set.eq_univ_of_forall hn
    obtain ⟨c,hc⟩ := hnot
    obtain ⟨σ,hσG,hσac⟩ := himp.1 a c
    let g : G := ⟨σ,hσG⟩
    have hgnot : g ∉ K := by
      intro hg
      have himage : σ '' B = B := hg
      apply hc
      rw [← himage]
      exact ⟨a,ha,hσac⟩
    intro heq
    apply hgnot
    rw [heq]
    trivial
  let C : Fin 3 → Subgroup G :=
    Fin.cases ⊥ (Fin.cases K (fun _ => ⊤))
  refine ⟨C, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) i
  · change (⊥ : Subgroup G) < K
    exact lt_of_le_of_ne bot_le hKne.symm
  · change K < (⊤ : Subgroup G)
    exact lt_of_le_of_ne le_top hKproper

/-- If a strict chain in `H` starts at the image of `L`, a chain already
present in `L` can be prepended without losing any strict steps. -/
theorem subgroupChainLength_ge_add_of_suffix
    {L H : Type*} [Group L] [Fintype L] [Group H] [Fintype H]
    (f : L →* H) (hf : Function.Injective f) {r k : Nat}
    (hL : HasSubgroupChain L r)
    (C : Fin (k + 1) → Subgroup H)
    (hC : ∀ i : Fin k, C i.castSucc < C i.succ)
    (hzero : C ⟨0, Nat.zero_lt_succ k⟩ = (⊤ : Subgroup L).map f) :
    r + k ≤ subgroupChainLength H := by
  classical
  letI instCFintype (j : Fin (k + 1)) : Fintype (C j) := Fintype.ofFinite _
  have hbase : r ≤ subgroupChainLength (C ⟨0, Nat.zero_lt_succ k⟩) := by
    let f0 : L →* C ⟨0, Nat.zero_lt_succ k⟩ := {
      toFun := fun x => ⟨f x, by rw [hzero]; exact ⟨x, by simp, rfl⟩⟩
      map_one' := by ext; exact f.map_one
      map_mul' := by intro x y; ext; exact f.map_mul x y }
    have hf0 : Function.Injective f0 := fun x y h => hf (congrArg Subtype.val h)
    exact subgroup_chain_le_length _ (hasSubgroupChain_map f0 hf0 hL)
  have hprefix : ∀ j : Nat, (hj : j ≤ k) →
      r + j ≤ subgroupChainLength (C ⟨j, Nat.lt_succ_iff.mpr hj⟩) := by
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
        have hjk : j < k := Nat.lt_of_succ_le hj
        let i : Fin k := ⟨j, hjk⟩
        have hlt := subgroupChainLength_lt_of_lt
          (C i.castSucc) (C i.succ) (hC i)
        have hindices0 : i.castSucc = ⟨j, Nat.lt_succ_iff.mpr (Nat.le_of_lt hjk)⟩ :=
          Fin.ext rfl
        have hindices1 : i.succ = ⟨j + 1, Nat.lt_succ_iff.mpr hj⟩ := Fin.ext rfl
        rw [hindices0, hindices1] at hlt
        have hprev := ih (Nat.le_of_lt hjk)
        omega
  let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let incl : C last →* H := Subgroup.subtype (C last)
  have hincl : Function.Injective incl := Subgroup.subtype_injective (C last)
  have hend : subgroupChainLength (C last) ≤ subgroupChainLength H :=
    subgroupChainLength_mono_injective incl hincl
  exact (hprefix k le_rfl).trans hend

end BooleanQ2.DanusTransitive
