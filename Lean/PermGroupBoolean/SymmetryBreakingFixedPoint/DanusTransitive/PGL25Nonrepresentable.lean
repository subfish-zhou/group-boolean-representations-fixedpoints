import PermGroupBoolean.SymmetryBreakingFixedPoint.DanusTransitive.PGL25CrossRatio

open PermGroupBoolean

namespace BooleanFixedPointSymmetry.DanusTransitive

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem PGL25Natural_three_transitive
    (a b c u v w : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ g : Equiv.Perm (Fin 6), g ∈ PGL25Natural ∧
      g a = u ∧ g b = v ∧ g c = w := by
  let s : PGL25OrderedTriple := ⟨(a,b,c), hab, hac, hbc⟩
  let t : PGL25OrderedTriple := ⟨(u,v,w), huv, huw, hvw⟩
  obtain ⟨gs, hgs⟩ := ProjectivePGL.normalizes_ordered_triple pgl25LineEquivFin6 s
  obtain ⟨gt, hgt⟩ := ProjectivePGL.normalizes_ordered_triple pgl25LineEquivFin6 t
  let g := gt⁻¹ * gs
  refine ⟨g.1, g.2, ?_⟩
  have hmap : g • s = t := by
    dsimp [g]
    rw [mul_smul, hgs, ← hgt, inv_smul_smul]
  have hp := congrArg Subtype.val hmap
  change (g.1 a, g.1 b, g.1 c) = (u,v,w) at hp
  exact ⟨congrArg (fun q => q.1) hp,
    congrArg (fun q => q.2.1) hp, congrArg (fun q => q.2.2) hp⟩

private theorem exists_outside_pair (a b : Fin 6) (hab : a ≠ b) :
    ∃ c : Fin 6, c ≠ a ∧ c ≠ b := by
  by_contra h
  push_neg at h
  have hu : ({a,b} : Finset (Fin 6)) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun c => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hca : c = a
      · exact Or.inl hca
      · exact Or.inr (h c hca))
  have hc := congrArg Finset.card hu
  simp [hab] at hc

private theorem pgl25_maps_small_finset
    (S T : Finset (Fin 6)) (hcard : S.card = T.card) (hle : S.card ≤ 3) :
    ∃ g : Equiv.Perm (Fin 6), g ∈ PGL25Natural ∧
      ∀ i, i ∈ T ↔ g i ∈ S := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hzero | hpos
  · have hS : S = ∅ := Finset.card_eq_zero.mp hzero
    have hT : T = ∅ := Finset.card_eq_zero.mp (hcard ▸ hzero)
    exact ⟨1, PGL25Natural.one_mem, by simp [hS, hT]⟩
  have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨u, hT⟩ := Finset.card_eq_one.mp (hcard ▸ h1)
    subst T
    obtain ⟨g, hg, hgu⟩ := PGL25Natural_transitive u a
    refine ⟨g, hg, ?_⟩
    intro i
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact hgu
    · intro h
      exact g.injective (h.trans hgu.symm)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨u,v,huv,hT⟩ := Finset.card_eq_two.mp (hcard ▸ h2)
    subst T
    obtain ⟨c,hca,hcb⟩ := exists_outside_pair a b hab
    obtain ⟨w,hwu,hwv⟩ := exists_outside_pair u v huv
    obtain ⟨g,hg,hgu,hgv,_⟩ := PGL25Natural_three_transitive
      u v w a b c huv hwu.symm hwv.symm hab hca.symm hcb.symm
    refine ⟨g,hg,?_⟩
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl hgu
      · exact Or.inr hgv
    · rintro (hi | hi)
      · exact Or.inl (g.injective (hi.trans hgu.symm))
      · exact Or.inr (g.injective (hi.trans hgv.symm))
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h3
    obtain ⟨u,v,w,huv,huw,hvw,hT⟩ := Finset.card_eq_three.mp (hcard ▸ h3)
    subst T
    obtain ⟨g,hg,hgu,hgv,hgw⟩ := PGL25Natural_three_transitive
      u v w a b c huv huw hvw hab hac hbc
    refine ⟨g,hg,?_⟩
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl hgu
      · exact Or.inr (Or.inl hgv)
      · exact Or.inr (Or.inr hgw)
    · rintro (hi | hi | hi)
      · exact Or.inl (g.injective (hi.trans hgu.symm))
      · exact Or.inr (Or.inl (g.injective (hi.trans hgv.symm)))
      · exact Or.inr (Or.inr (g.injective (hi.trans hgw.symm)))

private theorem pgl25_maps_equipotent_finset
    (S T : Finset (Fin 6)) (hcard : S.card = T.card) :
    ∃ g : Equiv.Perm (Fin 6), g ∈ PGL25Natural ∧
      ∀ i, i ∈ T ↔ g i ∈ S := by
  classical
  by_cases hle : S.card ≤ 3
  · exact pgl25_maps_small_finset S T hcard hle
  · have hcompcard : Sᶜ.card = Tᶜ.card := by simp [Finset.card_compl, hcard]
    have hcomple : Sᶜ.card ≤ 3 := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨g,hg,hmap⟩ := pgl25_maps_small_finset Sᶜ Tᶜ hcompcard hcomple
    refine ⟨g,hg,?_⟩
    intro i
    have := hmap i
    simp only [Finset.mem_compl] at this
    tauto

private noncomputable def pgl25Reflect : Equiv.Perm (Fin 6) :=
  pgl25Relabel (pgl25Translation 1) *
    pgl25Relabel (pgl25Dilation (Units.mk0 (-1 : F5) (by norm_num)))

private theorem pgl25Reflect_mem : pgl25Reflect ∈ PGL25Natural :=
  PGL25Natural.mul_mem (PGL25Natural_translation_mem 1)
    (PGL25Natural_dilation_mem _)

private theorem pgl25Reflect_apply (a : F5) :
    pgl25Reflect (pgl25LineEquivFin6 (some a)) =
      pgl25LineEquivFin6 (some (1-a)) := by
  simp [pgl25Reflect, pgl25Relabel, ProjectivePGL.relabel,
    pgl25Translation, ProjectivePGL.translation,
    pgl25Dilation, ProjectivePGL.dilation]
  ring

private theorem pgl25Reflect_none :
    pgl25Reflect (pgl25LineEquivFin6 none) = pgl25LineEquivFin6 none := by
  simp [pgl25Reflect, pgl25Relabel, ProjectivePGL.relabel,
    pgl25Translation, ProjectivePGL.translation,
    pgl25Dilation, ProjectivePGL.dilation]

private def pgl25StandardTripleSet : Finset (Fin 6) :=
  {pgl25LineEquivFin6 none, pgl25LineEquivFin6 (some 0),
    pgl25LineEquivFin6 (some 1)}

private theorem pgl25Inv_two :
    pgl25Relabel pgl25Inversion (pgl25LineEquivFin6 (some (2:F5))) =
      pgl25LineEquivFin6 (some 3) := by
  simp only [pgl25Relabel, ProjectivePGL.relabel, Equiv.trans_apply,
    Equiv.symm_apply_apply, pgl25Inversion]
  rw [ProjectivePGL.inversion_some _ (by decide)]
  congr 1

private theorem pgl25Inv_three :
    pgl25Relabel pgl25Inversion (pgl25LineEquivFin6 (some (3:F5))) =
      pgl25LineEquivFin6 (some 2) := by
  simp only [pgl25Relabel, ProjectivePGL.relabel, Equiv.trans_apply,
    Equiv.symm_apply_apply, pgl25Inversion]
  rw [ProjectivePGL.inversion_some _ (by decide)]
  congr 1

private theorem pgl25Inv_four :
    pgl25Relabel pgl25Inversion (pgl25LineEquivFin6 (some (4:F5))) =
      pgl25LineEquivFin6 (some 4) := by
  simp only [pgl25Relabel, ProjectivePGL.relabel, Equiv.trans_apply,
    Equiv.symm_apply_apply, pgl25Inversion]
  rw [ProjectivePGL.inversion_some _ (by decide)]
  congr 1

private theorem pgl25Inv_preserves_standard (z : Fin 6) :
    z ∈ pgl25StandardTripleSet ↔
      pgl25Relabel pgl25Inversion z ∈ pgl25StandardTripleSet := by
  let q := pgl25LineEquivFin6.symm z
  have hz : pgl25LineEquivFin6 q = z := by simp [q]
  rcases q with _ | a
  · simp [pgl25StandardTripleSet, ← hz, pgl25Relabel, ProjectivePGL.relabel,
      pgl25Inversion, ProjectivePGL.inversion_none]
  · by_cases ha0 : a = 0
    · subst a
      simp [pgl25StandardTripleSet, ← hz, pgl25Relabel, ProjectivePGL.relabel,
        pgl25Inversion, ProjectivePGL.inversion_zero]
    · rw [← hz]
      rw [show pgl25Relabel pgl25Inversion (pgl25LineEquivFin6 (some a)) =
          pgl25LineEquivFin6 (some a⁻¹) by
        simp [pgl25Relabel, ProjectivePGL.relabel, pgl25Inversion,
          ProjectivePGL.inversion_some _ ha0]]
      simp only [pgl25StandardTripleSet, Finset.mem_insert, Finset.mem_singleton,
        pgl25LineEquivFin6.injective.eq_iff, Option.some.injEq,
        Option.some_ne_none, false_or]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (inv_zero)
        · exact Or.inr (inv_one)
      · rintro (h | h)
        · exact (inv_ne_zero ha0 h).elim
        · exact Or.inr (inv_eq_one.mp h)

private theorem pgl25Reflect_preserves_standard (z : Fin 6) :
    z ∈ pgl25StandardTripleSet ↔ pgl25Reflect z ∈ pgl25StandardTripleSet := by
  let q := pgl25LineEquivFin6.symm z
  have hz : pgl25LineEquivFin6 q = z := by simp [q]
  rcases q with _ | a
  · simp [pgl25StandardTripleSet, ← hz, pgl25Reflect_none]
  · rw [← hz, pgl25Reflect_apply]
    simp only [pgl25StandardTripleSet, Finset.mem_insert, Finset.mem_singleton,
      pgl25LineEquivFin6.injective.eq_iff, Option.some.injEq,
      Option.some_ne_none, false_or]
    constructor <;> intro h
    · rcases h with rfl | rfl <;> simp
    · rcases h with h | h
      · right
        exact (sub_eq_zero.mp h).symm
      · left
        exact sub_eq_self.mp h

private theorem zmod5_other_three (a : F5) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    a = 2 ∨ a = 3 ∨ a = 4 := by
  have hv0 : a.val ≠ 0 := fun h => ha0 ((ZMod.val_injective 5)
    (h.trans ZMod.val_zero.symm))
  have hv1 : a.val ≠ 1 := fun h => ha1 ((ZMod.val_injective 5)
    (h.trans (ZMod.val_one 5).symm))
  have hvlt : a.val < 5 := a.val_lt
  have hv : a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
  rcases hv with h | h | h
  · exact Or.inl ((ZMod.val_injective 5) (by simpa using h))
  · exact Or.inr (Or.inl ((ZMod.val_injective 5) (by simpa using h)))
  · exact Or.inr (Or.inr ((ZMod.val_injective 5) (by simpa using h)))

private theorem pgl25_standard_complement_transitive
    (i j : Fin 6) (hi : i ∉ pgl25StandardTripleSet)
    (hj : j ∉ pgl25StandardTripleSet) :
    ∃ r : Equiv.Perm (Fin 6), r ∈ PGL25Natural ∧
      (∀ z, z ∈ pgl25StandardTripleSet ↔ r z ∈ pgl25StandardTripleSet) ∧
      r i = j := by
  classical
  let x := pgl25LineEquivFin6.symm i
  let y := pgl25LineEquivFin6.symm j
  have hix : pgl25LineEquivFin6 x = i := by simp [x]
  have hjy : pgl25LineEquivFin6 y = j := by simp [y]
  rcases x with _ | a
  · exfalso; apply hi; simp [pgl25StandardTripleSet, ← hix]
  rcases y with _ | b
  · exfalso; apply hj; simp [pgl25StandardTripleSet, ← hjy]
  have ha0 : a ≠ 0 := by intro h; apply hi; subst a; simp [pgl25StandardTripleSet, ← hix]
  have ha1 : a ≠ 1 := by intro h; apply hi; subst a; simp [pgl25StandardTripleSet, ← hix]
  have hb0 : b ≠ 0 := by intro h; apply hj; subst b; simp [pgl25StandardTripleSet, ← hjy]
  have hb1 : b ≠ 1 := by intro h; apply hj; subst b; simp [pgl25StandardTripleSet, ← hjy]
  obtain (rfl | rfl | rfl) := zmod5_other_three a ha0 ha1
  all_goals obtain (rfl | rfl | rfl) := zmod5_other_three b hb0 hb1
  all_goals rw [← hix, ← hjy]
  · exact ⟨1, PGL25Natural.one_mem, by simp, rfl⟩
  · exact ⟨pgl25Relabel pgl25Inversion, PGL25Natural_inversion_mem,
      pgl25Inv_preserves_standard, pgl25Inv_two⟩
  · exact ⟨pgl25Reflect, pgl25Reflect_mem, pgl25Reflect_preserves_standard,
      by rw [pgl25Reflect_apply]; congr 2⟩
  · exact ⟨pgl25Relabel pgl25Inversion, PGL25Natural_inversion_mem,
      pgl25Inv_preserves_standard, pgl25Inv_three⟩
  · exact ⟨1, PGL25Natural.one_mem, by simp, rfl⟩
  · refine ⟨pgl25Reflect * pgl25Relabel pgl25Inversion,
      PGL25Natural.mul_mem pgl25Reflect_mem PGL25Natural_inversion_mem, ?_, ?_⟩
    · intro z
      exact (pgl25Inv_preserves_standard z).trans
        (pgl25Reflect_preserves_standard _)
    · rw [Equiv.Perm.mul_apply, pgl25Inv_three, pgl25Reflect_apply]
      congr 2
  · exact ⟨pgl25Reflect, pgl25Reflect_mem, pgl25Reflect_preserves_standard,
      by rw [pgl25Reflect_apply]; congr 2⟩
  · refine ⟨pgl25Relabel pgl25Inversion * pgl25Reflect,
      PGL25Natural.mul_mem PGL25Natural_inversion_mem pgl25Reflect_mem, ?_, ?_⟩
    · intro z
      exact (pgl25Reflect_preserves_standard z).trans
        (pgl25Inv_preserves_standard _)
    · rw [Equiv.Perm.mul_apply, pgl25Reflect_apply]
      have he : (1 - (4 : F5)) = 2 := by decide
      rw [he, pgl25Inv_two]
  · exact ⟨1, PGL25Natural.one_mem, by simp, rfl⟩

private theorem pgl25_small_set_inside_transitive
    (A : Finset (Fin 6)) (hcard : A.card ≤ 3)
    (i j : Fin 6) (hi : i ∈ A) (hj : j ∈ A) :
    ∃ r : Equiv.Perm (Fin 6), r ∈ PGL25Natural ∧
      (∀ z, z ∈ A ↔ r z ∈ A) ∧ r j = i := by
  classical
  by_cases hij : i = j
  · subst j
    exact ⟨1, PGL25Natural.one_mem, by simp, rfl⟩
  have hei : (A.erase i).card + 1 = A.card := by
    have hp : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega
  have hej : (A.erase j).card + 1 = A.card := by
    have hp : 0 < A.card := Finset.card_pos.mpr ⟨j, hj⟩
    rw [Finset.card_erase_of_mem hj]
    omega
  have hpos : 0 < (A.erase i).card := by
    by_contra h
    have hz : (A.erase i).card = 0 := Nat.eq_zero_of_not_pos h
    have hji : j = i := by
      by_contra hji
      have hm : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
      rw [Finset.card_eq_zero.mp hz] at hm
      simp at hm
    exact hij hji.symm
  have hc : (A.erase i).card = 1 ∨ (A.erase i).card = 2 := by omega
  rcases hc with hc1 | hc2
  · obtain ⟨a, hAi⟩ := Finset.card_eq_one.mp hc1
    have hc1j : (A.erase j).card = 1 := by omega
    obtain ⟨b, hAj⟩ := Finset.card_eq_one.mp hc1j
    have hma : a ∈ A.erase i := by rw [hAi]; simp
    have hmb : b ∈ A.erase j := by rw [hAj]; simp
    have haA : a ∈ A := (Finset.mem_erase.mp hma).2
    have hbA : b ∈ A := (Finset.mem_erase.mp hmb).2
    have hai : a ≠ i := (Finset.mem_erase.mp hma).1
    have hbj : b ≠ j := (Finset.mem_erase.mp hmb).1
    obtain ⟨c, hci, hca⟩ := exists_outside_pair i a hai.symm
    obtain ⟨d, hdj, hdb⟩ := exists_outside_pair j b hbj.symm
    obtain ⟨r, hr, hrj, hrb, _⟩ := PGL25Natural_three_transitive
      j b d i a c hbj.symm hdj.symm hdb.symm hai.symm hci.symm hca.symm
    refine ⟨r, hr, ?_, hrj⟩
    intro z
    have hAeq : A = {i, a} := by
      ext q
      by_cases hqi : q = i
      · subst q; simp [hi]
      · have : q ∈ A ↔ q ∈ A.erase i := by simp [hqi]
        simpa [hAi, hqi] using this
    have hAeqj : A = {j, b} := by
      ext q
      by_cases hqj : q = j
      · subst q; simp [hj]
      · have : q ∈ A ↔ q ∈ A.erase j := by simp [hqj]
        simpa [hAj, hqj] using this
    constructor
    · intro hz
      rw [hAeqj] at hz
      rw [hAeq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inl hrj
      · exact Or.inr hrb
    · intro h
      rw [hAeq] at h
      rw [hAeqj]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h
      · exact Or.inl (r.injective (h.trans hrj.symm))
      · exact Or.inr (r.injective (h.trans hrb.symm))
  · obtain ⟨a,b,hab,hAi⟩ := Finset.card_eq_two.mp hc2
    have hc2j : (A.erase j).card = 2 := by omega
    obtain ⟨c,d,hcd,hAj⟩ := Finset.card_eq_two.mp hc2j
    have hai : a ≠ i := by
      have : a ∈ A.erase i := by simp [hAi]
      exact (Finset.mem_erase.mp this).1
    have hbi : b ≠ i := by
      have : b ∈ A.erase i := by simp [hAi]
      exact (Finset.mem_erase.mp this).1
    have hcj : c ≠ j := by
      have : c ∈ A.erase j := by simp [hAj]
      exact (Finset.mem_erase.mp this).1
    have hdj : d ≠ j := by
      have : d ∈ A.erase j := by simp [hAj]
      exact (Finset.mem_erase.mp this).1
    obtain ⟨r, hr, hrj, hrc, hrd⟩ := PGL25Natural_three_transitive
      j c d i a b hcj.symm hdj.symm hcd hai.symm hbi.symm hab
    refine ⟨r, hr, ?_, hrj⟩
    intro z
    have hAeq : A = {i,a,b} := by
      ext q
      by_cases hqi : q = i
      · subst q; simp [hi]
      · have : q ∈ A ↔ q ∈ A.erase i := by simp [hqi]
        simpa [hAi, hqi] using this
    have hAeqj : A = {j,c,d} := by
      ext q
      by_cases hqj : q = j
      · subst q; simp [hj]
      · have : q ∈ A ↔ q ∈ A.erase j := by simp [hqj]
        simpa [hAj, hqj] using this
    constructor
    · intro hz
      rw [hAeqj] at hz
      rw [hAeq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl hrj
      · exact Or.inr (Or.inl hrc)
      · exact Or.inr (Or.inr hrd)
    · intro h
      rw [hAeq] at h
      rw [hAeqj]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · exact Or.inl (r.injective (h.trans hrj.symm))
      · exact Or.inr (Or.inl (r.injective (h.trans hrc.symm)))
      · exact Or.inr (Or.inr (r.injective (h.trans hrd.symm)))

private theorem pgl25_small_set_complement_transitive
    (A : Finset (Fin 6)) (hcard : A.card ≤ 3)
    (i j : Fin 6) (hi : i ∉ A) (hj : j ∉ A) :
    ∃ r : Equiv.Perm (Fin 6), r ∈ PGL25Natural ∧
      (∀ z, z ∈ A ↔ r z ∈ A) ∧ r j = i := by
  classical
  by_cases hij : i = j
  · subst j
    exact ⟨1, PGL25Natural.one_mem, by simp, rfl⟩
  have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hc with hc0 | hc1 | hc2 | hc3
  · have hA : A = ∅ := Finset.card_eq_zero.mp hc0
    obtain ⟨r, hr, hrji⟩ := PGL25Natural_transitive j i
    exact ⟨r, hr, by simp [hA], hrji⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    have hja : j ≠ a := by simpa using hj
    have hia : i ≠ a := by simpa using hi
    obtain ⟨d, hdj, hda⟩ := exists_outside_pair j a hja
    obtain ⟨c, hci, hca⟩ := exists_outside_pair i a hia
    obtain ⟨r, hr, hrj, hra, _⟩ := PGL25Natural_three_transitive
      j a d i a c hja hdj.symm hda.symm hia hci.symm hca.symm
    refine ⟨r, hr, ?_, hrj⟩
    intro z
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact hra
    · exact fun h => r.injective (h.trans hra.symm)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc2
    have hjab : j ≠ a ∧ j ≠ b := by simpa using hj
    have hiab : i ≠ a ∧ i ≠ b := by simpa using hi
    have hja : j ≠ a := hjab.1
    have hjb : j ≠ b := hjab.2
    have hia : i ≠ a := hiab.1
    have hib : i ≠ b := hiab.2
    obtain ⟨r, hr, hrj, hra, hrb⟩ := PGL25Natural_three_transitive
      j a b i a b hja hjb hab hia hib hab
    refine ⟨r, hr, ?_, hrj⟩
    intro z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl hra
      · exact Or.inr hrb
    · rintro (h | h)
      · exact Or.inl (r.injective (h.trans hra.symm))
      · exact Or.inr (r.injective (h.trans hrb.symm))
  · have hstd : pgl25StandardTripleSet.card = A.card := by
      rw [hc3]
      simp [pgl25StandardTripleSet]
    obtain ⟨g, hg, hmap⟩ :=
      pgl25_maps_equipotent_finset pgl25StandardTripleSet A hstd
    have hgi : g i ∉ pgl25StandardTripleSet := by
      intro h
      exact hi ((hmap i).2 h)
    have hgj : g j ∉ pgl25StandardTripleSet := by
      intro h
      exact hj ((hmap j).2 h)
    obtain ⟨s, hs, hpres, hsji⟩ :=
      pgl25_standard_complement_transitive (g j) (g i) hgj hgi
    let r := g⁻¹ * s * g
    refine ⟨r, PGL25Natural.mul_mem
      (PGL25Natural.mul_mem (PGL25Natural.inv_mem hg) hs) hg, ?_, ?_⟩
    · intro z
      change z ∈ A ↔ g⁻¹ (s (g z)) ∈ A
      rw [hmap z, hmap (g⁻¹ (s (g z)))]
      simpa using hpres (g z)
    · change g⁻¹ (s (g j)) = i
      rw [hsji]
      exact g.symm_apply_apply i

private theorem pgl25_set_stabilizer_transitive_on_fibers
    (S : Finset (Fin 6)) (i j : Fin 6)
    (hij : (i ∈ S ↔ j ∈ S)) :
    ∃ r : Equiv.Perm (Fin 6), r ∈ PGL25Natural ∧
      (∀ z, z ∈ S ↔ r z ∈ S) ∧ r j = i := by
  classical
  by_cases hs : S.card ≤ 3
  · by_cases hi : i ∈ S
    · exact pgl25_small_set_inside_transitive S hs i j hi (hij.mp hi)
    · exact pgl25_small_set_complement_transitive S hs i j hi
        (fun hj => hi (hij.mpr hj))
  · have hsc : Sᶜ.card ≤ 3 := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    have hic : i ∈ Sᶜ ↔ j ∈ Sᶜ := by simpa using not_congr hij
    by_cases hi : i ∈ Sᶜ
    · obtain ⟨r, hr, hpres, hrji⟩ :=
        pgl25_small_set_inside_transitive Sᶜ hsc i j hi (hic.mp hi)
      refine ⟨r, hr, ?_, hrji⟩
      intro z
      simpa using not_congr (hpres z)
    · obtain ⟨r, hr, hpres, hrji⟩ :=
        pgl25_small_set_complement_transitive Sᶜ hsc i j hi
          (fun hj => hi (hic.mpr hj))
      refine ⟨r, hr, ?_, hrji⟩
      intro z
      simpa using not_congr (hpres z)

private theorem pgl25_equivariant_image_eq_of_input_eq
    {f : BoolSeq 6 → BoolSeq 6} (hf : IsGMap PGL25Natural f)
    (x : BoolSeq 6) (i j : Fin 6) (hij : x i = x j) :
    f x i = f x j := by
  classical
  have hm : (i ∈ x.lambda ↔ j ∈ x.lambda) := by simp [hij]
  obtain ⟨r, hr, hpres, hrji⟩ :=
    pgl25_set_stabilizer_transitive_on_fibers x.lambda i j hm
  have hxr : x.rightAct r = x := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa using (hpres z).symm
  have heq := hf r hr x
  rw [hxr] at heq
  have hc := congrFun heq j
  change f x j = f x (r j) at hc
  rw [hrji] at hc
  exact hc.symm

/-- Every Boolean self-map equivariant for the natural `PGL(2,5)` action is
already equivariant for the full symmetric coordinate group. -/
theorem PGL25Natural_isGMap_implies_symmetric_isGMap
    {f : BoolSeq 6 → BoolSeq 6} (hf : IsGMap PGL25Natural f) :
    IsGMap (⊤ : Subgroup (Equiv.Perm (Fin 6))) f := by
  classical
  intro σ _ x
  let T := (x.rightAct σ).lambda
  have hcard : x.lambda.card = T.card := by
    dsimp [T]
    rw [BoolSeq.lambda_rightAct, Finset.card_map]
  obtain ⟨g, hg, hmap⟩ := pgl25_maps_equipotent_finset x.lambda T hcard
  have hxg : x.rightAct g = x.rightAct σ := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa [T] using (hmap z).symm
  have heq := hf g hg x
  rw [hxg] at heq
  funext z
  have hin : x (g z) = x (σ z) := congrFun hxg z
  have hout := pgl25_equivariant_image_eq_of_input_eq hf x (g z) (σ z) hin
  exact (congrFun heq z).trans hout

/-- The natural degree-six action of `PGL(2,5)` is not representable by a
Boolean transition function. -/
theorem not_representable_PGL25Natural : ¬ Representable PGL25Natural := by
  rintro ⟨f, hsym⟩
  have hf : IsGMap PGL25Natural f := by
    rw [← hsym]
    exact isGMap_Sym f
  have htop : Sym f = (⊤ : Subgroup (Equiv.Perm (Fin 6))) :=
    le_antisymm le_top
      (PGL25Natural_isGMap_implies_symmetric_isGMap hf).le_Sym
  have hpglTop : PGL25Natural = (⊤ : Subgroup (Equiv.Perm (Fin 6))) :=
    hsym.symm.trans htop
  exact PGL25Natural_ne_top hpglTop

end
end BooleanFixedPointSymmetry.DanusTransitive
